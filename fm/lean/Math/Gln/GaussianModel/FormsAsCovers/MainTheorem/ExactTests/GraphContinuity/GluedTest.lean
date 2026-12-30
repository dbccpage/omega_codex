import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Scaling

namespace FormsAsCovers.Summit.Exact
open Filter Topology FormsAsCovers.Near FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex units)
open MvPolynomial (rename)
variable {P Y : Type} {T : Sheaves Y} {z Q C u : Y → ℝ} {θ θ' ξ ξ' : Tests.Poly Y} {a b c : ℝ}

theorem NormNear.square (h : NormNear T Q C (θ - θ') a) (k : NormNear T Q C (ξ - ξ') b) (x : NormNear T Q Q ξ c) (y : NormNear T Q Q θ' c) :
    NormNear T Q C (θ * ξ - θ' * ξ') ((a + b) * c) := fun _ _ _ t n => by
  rw [show θ * ξ - θ' * ξ' = (θ - θ') * ξ + (ξ - ξ') * θ' by ring, map_add, LinearMap.add_apply, op_mul, op_mul]
  exact ((h (thick_top.exists_op t ξ).choose_spec (x t n)).add (k (thick_top.exists_op t θ').choose_spec (y t n))).of_le (by linarith)

variable [Divisors P] [Divisors Y]

theorem eventually_glued (cQ : IsConvex (-Q)) (cz : IsConvex z) (cu : IsConvex u) (low : Q ≤ z) : ∀ᶠ T in (whole Y).rich, ∀ {θ θ' : ℕ → _} {χ s t a c},
    T.IsTest (fun _ => True) c χ → IsGraph T z Q u (fun j => T.op (θ j) χ) s → IsGraph T z Q u (fun j => T.op (θ' j) χ) t →
    (∀ᶠ j in atTop, NormNear T Q (Q ⊓ ((3 : ℝ) • z - u)) (θ j - θ' j) a) → T.IsTest (T.LiesOn Q) (a * c * T.cost 1 ^ 2) (s - t) :=
  (eventually_halves cQ cz cu low).mono fun T halves θ θ' χ s t a c test x y h => by
    replace h := h.mono fun _ h => h test (test.mono (by simp))
    have pos := h.exists.choose_spec.nonneg
    refine halves pos (fun _ _ _ e i j k => by simp only [Pi.sub_apply, x.additive e i j k, y.additive e i j k]; ring) (fun M on => ?_) fun M on => ?_
    · exact le_of_tendsto ((x.inner on).sub (y.inner on)).abs ((h.filter_mono Nat.hyperfilter_le_atTop).mono fun _ h => by simpa using h.le on)
    simpa [x.outer on, y.outer on] using mul_nonneg pos (T.mass_nonneg M)

variable {n l d : ℕ} [Grand.HasField n] {pr : P → Graph.Pair n} {z V Q : P → ℝ} {graph : P → ℂ} {β : ℂ} {w ε : ℝ} {θ : ℕ → Tests.Poly (P × ℝ)} {H : P × ℝ → ℝ} {κ : TheoryConstantsCost}

theorem IsSteady.glued (h : IsSteady pr Q ({x | ‖graph x.1 - β‖ ≤ w ∧ l * z x.1 < V x.1} ∩ {x | x.2 < 3 * z x.1}) θ H κ d) (strip : IsStrip z V graph β w l Q)
    (unit : ∃ a ∈ units P, a ⊔ 0 = z) (same : ∀ p q, (pr p).det = (pr q).det → z p = z q ∧ Q p = Q q) (pε : 0 < ε) :
    ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → ∀ (Y : Type) [Divisors Y] (ρ σ : Y → P × ℝ), Pulls ρ → Pulls σ →
      (∀ y, (pr (σ y).1).chain = g • (pr (ρ y).1).chain ∧ (pr (σ y).1).det = (pr (ρ y).1).det ∧ (σ y).2 = (ρ y).2) →
      letI S y := Q (ρ y).1; letI Z y := z (ρ y).1; letI υ y := (ρ y).2
      ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ R ≥ (1 : ℝ), R • T.H - H ∘ ρ ∈ T.Nef → R • T.H - H ∘ σ ∈ T.Nef →
        (∀ᶠ j in atTop, NormNear T S (S ⊓ ((3 : ℝ) • Z - υ)) (rename (· ∘ ρ) (θ j) - rename (· ∘ σ) (θ j)) (ε * R ^ d)) ∧
        ∀ {χ s t c}, T.IsTest (fun _ => True) c χ → IsGraph T Z S υ (fun j => T.op (rename (· ∘ ρ) (θ j)) χ) s → IsGraph T Z S υ (fun j => T.op (rename (· ∘ σ) (θ j)) χ) t →
          T.IsTest (T.LiesOn S) (ε * R ^ d * c * T.cost 1 ^ 2) (s - t) := (h ε pε).mono fun g h mem Y _ ρ σ r s moved => by
  obtain ⟨a, unit, rfl⟩ := unit
  replace same y := same _ _ (moved y).2.1
  have f := Pulls.fst.comp r; have up := r (.of_unit Infinity.True.unit_snd)
  filter_upwards [eventually_glued (Q := fun y => Q (ρ y).1) (f strip.concave) (f ((IsConvex.of_unit unit).max .zero)) up fun _ => strip.le _,
    h mem Y ρ σ r s (fun y => ⟨(moved y).1, (moved y).2.1, (moved y).2.2, (same y).2⟩) (fun y => min (Q (ρ y).1) (3 * a (ρ y).1 - (ρ y).2))
      (((f strip.concave).max (((f (.of_unit (neg_mem unit))).const_mul zero_le_three).add up)).congr fun _ => by dsimp; simp only [← max_neg_neg]; ring_nf) fun y p => by
        simp only [lt_min_iff, sub_pos] at p
        have lt : (ρ y).2 < 3 * (a ⊔ 0) (ρ y).1 := p.2.trans_le (by gcongr; exact le_max_left ..)
        exact ⟨min_le_left .., ⟨strip.on p.1, lt⟩, strip.on ((same y).2 ▸ p.1), by rwa [← (same y).1, ← (moved y).2.2] at lt⟩] with T glued h fit R one x y
  refine and_iff_left_of_imp (fun k _ _ _ _ test a b => glued test a b k) |>.2 ((h fit R one x y).mono fun _ h _ _ _ t n => (h t n).mono fun M on => Objects.LiesOn.mono on fun y p => ?_)
  have : 0 < max (a (ρ y).1) 0 := (lt_min_iff.1 p).1.trans_le (strip.le _)
  dsimp; rw [max_eq_left (show 0 < a (ρ y).1 by simpa using this).le]

theorem factors_of_basic {k} {c : P → Grand.Chain k} {u} (h : Infinity.True.IsBasic c 0 u) : u.FactorsThrough c := fun p q e => by
  induction h with
  | @limit u v _ near ih =>
    refine eq_of_abs_sub_nonpos (Infinity.Norm.Setup.le_of_eps (f := fun ε => ε * Divisors.majorant p + ε * Divisors.majorant q) fun ε pos => ?_)
    grw [← near ε pos p, ← near ε pos q, ih ε pos, abs_sub_comm (u q)]; exact abs_sub_le ..
  | _ => simp_all

theorem scale_moved [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))] [NeZero n] {p q : Graph.Pair n} {g : GL (Fin n) Grand.𝔸} (L : ℝ) (c : q.chain = g • p.chain)
    (e : q.det = p.det) : (scale L q).chain = g • (scale L p).chain ∧ (scale L q).det = (scale L p).det := by
  refine ⟨?_, congrArg (fun c : Grand.Chain (Graph.base n) => shrink (Graph.base n) L • c) e⟩
  change (shrink n L).1 • q.chain = g • (shrink n L).1 • p.chain
  rw [c, smul_smul, smul_smul]
  exact congrArg (· • p.chain) (Commute.inv_left (a := Tests.Global.adelic _) (Units.ext (Matrix.ext fun i j => by
    ext1 <;> simp [Matrix.mul_apply, Prod.fst_sum, Prod.snd_sum, Tests.Global.adelic_apply, FormsAsCovers.Summit.Exact.scalar, Matrix.algebraMap_matrix_apply, Matrix.one_apply,
      apply_ite Subtype.val, mul_comm]))).eq

end FormsAsCovers.Summit.Exact
