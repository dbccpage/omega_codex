import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.ThickWallTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests (Cox Sheaves)
open FormsAsCovers.Tests.Space (mem_div polar)
open FormsAsCovers.Near (NormOn)
open FormsAsCovers.Near.Copy (whole)
open Fibres (polars derive)
open Layers (limit)
open MvPolynomial (rename)
open FormsAsCovers.Summit.Robustness.Hodge (thinOf)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {b : Band P} {𝓖 : Filter (P → P)} {ε A B M N : ℝ} {u : P → ℝ} {H : (convex P).Convex}

def IsSmallOffCone (T : Sheaves P) (u : P → ℝ) (N ε B : ℝ) (π : Tests.Poly P) : Prop :=
  ∀ χ K, T.IsTest (fun _ => True) 1 χ → N * |T.op π χ K| ≤ ε * T.mass K + B * T.mass (T.cone u K)

open Classical in
def drift (ρ : P → P) : NNReal := if ρ = id then 0 else 1

def LinePolynomialData.StandsFor (x : LinePolynomialData d b) (π : ℕ → Tests.Poly P) (ρ : P → P) (M ε A B : ℝ) : Prop :=
  ∀ᶠ T in (whole P).rich, Exact.Fit (Exact.modelConstantsCost d) T → T.H - b.U ∈ T.Nef → T.H - b.U ∘ ρ ∈ T.Nef → ∀ N ≥ B, T.H - N • b.Z ∈ T.Nef →
    NormOn T (fun _ => True) (N • rename (· ∘ ρ) (π ⌈N⌉₊)) M ∧ ∀ᶠ j in atTop, IsSmallOffCone T (A • (x.υ ⊔ 0)) N ε (drift ρ * B) (x.θ j - rename (· ∘ ρ) (π ⌈N⌉₊))

def LinePolynomialData.HasPolynomialApproximation (x : LinePolynomialData d b) (𝓖 : Filter (P → P)) : Prop := ∀ᶠ M in atTop, ∀ ε > 0, ∃ π : ℕ → Tests.Poly P,
  (∀ n, π n ∈ MvPolynomial.supported ℝ (whole P).Div) ∧ ∃ A ≥ 0, ∀ᶠ B in atTop, ∀ᶠ ρ in 𝓖, x.StandsFor π ρ M ε A B

theorem IsSmallOffCone.le {T : Sheaves P} {π c χ} (h : IsSmallOffCone T u N ε B π) (N0 : 0 ≤ N) (p : 0 < c) (t : T.IsTest (fun _ => True) c χ) (K) :
    |T.op (N • π) χ K| ≤ c * (ε * T.mass K + B * T.mass (T.cone u K)) := by
  have := h _ K ((t.smul c⁻¹).of_le (by simp [abs_of_pos p, p.ne']))
  rw [← inv_mul_le_iff₀ p]; simpa [abs_of_pos p, abs_of_nonneg N0, mul_left_comm] using this

theorem Stage.cone_le {X : Summit.Model P d} {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {h g : Deg H} (S : Stage Y.all R h) {θ : ℝ}
    (nef : h ∈ (Y.all.rich H).nef) (p : 0 ≤ g.1) (dom : Dom (Y.all.rich H) (θ • h) g) (small : θ ≤ 1 / 2) {K E} (e : S.out K = Cox.ob E) :
    S.T.mass (S.T.cone g K) ≤ cost d 1 * ((1 + cost d 1) * thinOf h θ E) := by
  obtain ⟨z, mem, u⟩ := Y.exists_central (U := (θ • h - g : Deg H).1) (by exact dom.2)
  have i : Y.all.of (θ • h - g) z ∈ Transport.injective Y H := ⟨_, _, mem, u, rfl⟩
  refine (S.cone K (dom.of_le nef (by linarith))).trans (mul_le_mul_of_nonneg_left ?_ (cost_twist_constant_pos d 1).le)
  rw [e, (isSize_loss ..).iso (Cox.outIso _), show ((Y.all.cox H).form g).x = Y.all.of g 1 from ite_eq_left p]
  exact (loss_le_thin (U := Transport.injective Y H) ⟨g, 1, Y.all.one p, isUnit_one, rfl⟩ (Tests.Filtration.of_mem ..)).trans <|
    thin_mono nef (.of_le (x := 2 * θ) nef ((Dom.refl dom.nef).sub dom).congr (by linarith)) (Tests.Filtration.of_mem (θ • h - g) _)
      (fun _ j => ⟨mul_mem_injective i j, mul_mem_injective j i⟩) (add_sub_cancel ..) E

variable (k : List (LinePolynomialData d b))

def Approximates (π : ℕ → Tests.Poly P) (M ε B : ℝ) (ρ : P → P) (H : (convex P).Convex) : Prop :=
  ∀ ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃h : Deg H⦄ ⦃E : (Y.all.axes H).Mod R⦄, IsAmple (Y.all.rich H) h →
    IsConvex (h.1 - b.U) → IsConvex (h.1 - b.U ∘ ρ) → ∀ N ≥ B, IsConvex (h.1 - N • b.Z) → IsThickOnMajorant E →
      letI t := N ^ k.length * derive H (Cox.const d 0) (rename (· ∘ ρ) (π ⌈N⌉₊)) E.obj.chi 0
      |t| ≤ M * size h E ∧ ∀ θ ∈ Set.Icc (B / N) (1 / 2), |N ^ k.length * global k H E.obj.chi - t| ≤ ε * size h E + drift ρ * B * thinOf h θ E

variable {k} in
theorem Approximates.le {π} (a : Approximates k π M ε B id H) (one : 1 ≤ B) {X : Summit.Model P d} {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {h : Deg H}
    {E : (Y.all.axes H).Mod R} (am : IsAmple (Y.all.rich H) h) (u : IsConvex (h.1 - b.U)) (late : 2 * B ≤ N) (z : IsConvex (h.1 - N • b.Z)) (thick : IsThickOnMajorant E) :
    N ^ k.length * |global k H E.obj.chi - derive H (Cox.const d 0) (π ⌈N⌉₊) E.obj.chi 0| ≤ ε * size h E := by
  have p : 0 < N := by linarith
  simpa [drift, ← mul_sub, abs_of_pos p, ← Function.id_def] using (a am u u N (by linarith) z thick).2 _ ⟨(div_le_iff₀ p).2 (by linarith), le_rfl⟩

set_option maxHeartbeats 800000 in
theorem exists_approximates (pulls : ∀ᶠ ρ in 𝓖, Exact.Pulls ρ) (settles : ∀ x ∈ k, x.HasPolynomialApproximation 𝓖) :
    ∃ M ≥ 1, ∀ ε > 0, ∃ π : ℕ → Tests.Poly P, (∀ n, π n ∈ MvPolynomial.supported ℝ (whole P).Div) ∧
      ∃ B ≥ 1, ∀ᶠ ρ in 𝓖, ∀ᶠ H in polars P, Approximates k π M ε B ρ H := by
  obtain ⟨M, big, settles⟩ := ((eventually_ge_atTop b.B).and (k.finite_toSet.eventually_all.2 settles)).exists
  have M1 := b.one_le.trans big; have c0 := cost_twist_constant_pos d 1
  refine ⟨M ^ k.length, one_le_pow₀ M1, fun ε ε0 => ?_⟩
  obtain ⟨η, η0, small⟩ := (Hall.Angles.Ordinary.small_mul (M ^ k.length * k.length) ε0).exists_gt
  choose! π vars A A0 each using fun x m => settles x m η η0
  obtain ⟨C, C1, each⟩ := ((eventually_ge_atTop 1).and (k.finite_toSet.eventually_all.2 fun x m => (eventually_ge_atTop (A x)).and (each x m))).exists
  obtain ⟨B, l₁, l₂⟩ := exists_ge_ge C (M ^ k.length * k.length * (C * (cost d 1 * (1 + cost d 1))))
  refine ⟨fun n => (k.map (π · n)).prod, fun n => list_prod_mem (List.forall_mem_map.2 (vars · · n)), B, C1.trans l₁, ?_⟩
  filter_upwards [pulls, k.finite_toSet.eventually_all.2 fun x m => (each x m).2] with ρ pulls stands
  filter_upwards [eventually_stage (d := d) (k.finite_toSet.eventually_all.2 fun x m => (x.exact.mild b.convex.1 b.convex.2 (zero_le_one.trans b.one_le) le_rfl).and (stands x m)),
    k.finite_toSet.eventually_all.2 fun x _ => Fibres.polars_mem (mem_div (Y := whole P) x.convex)] with H all mem X Y R _ _ _ h E am u v N late z thick
  obtain ⟨S, all⟩ := all R am
  obtain ⟨K, e, mass, chi⟩ := S.exists_out thick
  have N1 := C1.trans (l₁.trans late); have N0 := one_pos.trans_le N1; have M0 := one_pos.trans_le M1
  have stand x m := (all x m).2 S.fit (S.above b.convex.1 u) (S.above (pulls b.convex.1) v) N (l₁.trans late) (S.above (b.convex.2.const_mul N0.le) z)
  let f (x : LinePolynomialData d b) := N • limit H (Cox.const d 0) x.θ; let g (x : LinePolynomialData d b) := N • limit H (Cox.const d 0) fun _ => rename (· ∘ ρ) (π x ⌈N⌉₊)
  have first x (m : x ∈ k) : Layers.Mild S.T (f x) M := (((all x m).1 S rfl u N N1 z).mono (b := M) (by simpa)).everywhere M0 fun _ _ => False.elim
  have second x (m : x ∈ k) : Layers.Mild S.T (g x) M := by
    simpa only [g, limit_const, map_smul] using S.broad (θ := fun _ => N • rename (· ∘ ρ) (π x ⌈N⌉₊)) (.of_forall fun _ _ _ t _ _ => (stand x m).1 t trivial) M0
  have value : (k.map g).prod E.obj.chi 0 = N ^ k.length * derive H (Cox.const d 0) (rename (· ∘ ρ) (k.map (π · ⌈N⌉₊)).prod) E.obj.chi 0 := by
    simp only [g, prod_smul, limit_const, map_list_prod, List.map_map]; rfl
  refine ⟨?_, fun θ ⟨lo, hi⟩ => ?_⟩
  · have := (Layers.Mild.prod second).within K one_pos (S.test fun _ => True)
    rwa [S.chi, mass, chi, value, one_mul] at this
  have near x (m : x ∈ k) : Layers.Within (f x - g x) K (η * size h E + drift ρ * C * (cost d 1 * ((1 + cost d 1) * thinOf h θ E))) := fun c χ p t => by
    have dom : Dom (Y.all.rich H) h (N • ⟨_, mem x m⟩) := ⟨IsConvex.add am.nef (x.convex.const_mul N0.le), (z.add (x.long.const_mul N0.le)).congr fun _ => by simp; ring⟩
    replace dom := dom.smul (div_nonneg (A0 x m) N0.le)
    rw [smul_smul, div_mul_cancel₀ _ N0.ne'] at dom
    have cone := S.cone_le (g := A x • ⟨_, mem x m⟩) am.nef (smul_nonneg (A0 x m) le_sup_right) (dom.of_le am.nef (le_trans (by gcongr; exact (each x m).1.trans l₁) lo)) hi e
    rw [show f x - g x = N • limit H S.T.C (x.θ - fun _ => rename (· ∘ ρ) (π x ⌈N⌉₊)) by rw [S.const, limit_sub]; unfold f g; module, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, abs_mul, abs_of_pos N0, ← le_div_iff₀' N0]
    refine (congrArg abs (Layers.limit_apply ..)).trans_le (Layers.abs_limit_le ((stand x m).2.mono fun j h => ?_))
    grw [Layers.derive_apply S.div, le_div_iff₀' N0, ← cone, ← mass]
    simpa [abs_of_pos N0] using h.le N0.le p t K
  have := Layers.Mild.change S.div M1 first second near one_pos (S.test fun _ => True)
  rw [S.chi, chi, LinearMap.sub_apply, Pi.sub_apply, value, prod_smul, List.map_const', List.sum_replicate, nsmul_eq_mul] at this
  exact this.trans (by linarith [mul_le_mul_of_nonneg_right small.le (size_nonneg h E), mul_le_mul_of_nonneg_right l₂ (mul_nonneg (drift ρ).coe_nonneg (show 0 ≤ thinOf h θ E from thin_nonneg ..))])

end FormsAsCovers.Summit.Far.Scales
