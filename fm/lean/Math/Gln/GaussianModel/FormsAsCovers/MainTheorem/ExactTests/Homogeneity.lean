import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.AnalysisAtInfinity
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.Tower

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology NumberField FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Near.Copy FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Graph (Pair)
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Infinity.True (wider)
open MvPolynomial (X rename)
variable {P Q : Type} {T : Sheaves P} {κ : TheoryConstantsCost} {m : ℕ} {a b B B' R N : ℝ} {D V : P → ℝ} {ζ ξ : Class P}

theorem normOn_of_one {S θ} (h : ∀ χ, T.IsTest (fun _ => True) 1 χ → ∀ M, S M → |T.op θ χ M| ≤ a * T.mass M) : NormOn T S θ a := fun c χ t M on => by
  obtain rfl | p := t.nonneg.eq_or_lt
  · simp [show χ = 0 from funext fun M => by simpa using t.le (M := M) trivial]
  have := h _ ((t.smul c⁻¹).of_le (by simp [abs_of_pos p, p.ne'])) M on
  rwa [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos p, inv_mul_le_iff₀ p, ← mul_assoc, mul_comm c] at this

theorem Class.HasNorm.mono (h : ζ.HasNorm T D a) (l : a ≤ b) : ζ.HasNorm T D b := Eventually.mono h fun _ h => h.mono l

theorem Class.HasNorm.add (h : ζ.HasNorm T D a) (k : ξ.HasNorm T D b) : (ζ + ξ).HasNorm T D (a + b) := (Eventually.and h k).mono fun _ h c χ t M m => by
  grw [Class.add_poly, map_add, LinearMap.add_apply, Pi.add_apply, abs_add_le, h.1 t m, h.2 t m, add_mul, add_mul]

theorem Class.HasNorm.smul (h : ζ.HasNorm T D a) (b : ℝ) : (b • ζ).HasNorm T D (|b| * a) := Eventually.mono h fun _ h c χ t M m => by
  grw [Class.smul_poly, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, h t m]; simp only [mul_assoc, le_rfl]

variable [Divisors P] [Divisors Q] {ρ : Q → P} {H H' Z Z' : P × ℝ → ℝ}

theorem Pulls.map (h : Pulls ρ) : Pulls (Prod.map ρ (id : ℝ → ℝ)) := (h.comp .fst).line True.unit_snd

namespace Class.IsExact
variable (h : ζ.IsExact V H Z κ m B)
include h

theorem pull (k : Pulls ρ) : (ζ.pull ρ).IsExact (V ∘ ρ) (H ∘ Prod.map ρ id) (Z ∘ Prod.map ρ id) κ m B := fun Y _ σ s => by
  rw [pull_pull]; exact h Y _ (k.map.comp s)

theorem mono (x : IsConvex (H' - H)) (y : IsConvex (Z' - Z)) (le : B ≤ B') : ζ.IsExact V H' Z' κ m B' := fun Y _ σ s => by
  filter_upwards [h Y σ s, eventually_nef (Y := whole Y) (s x), eventually_nef (Y := whole Y) (s y)] with T h x y fit R one a N big b
  exact (h fit R one (by convert add_mem a x using 1; ext; simp) N big
    (by convert add_mem b (T.Nef.smul_mem (zero_le_one.trans big) y) using 1; ext; dsimp; ring)).mono (by gcongr)

theorem smul (c : ℝ) : (c • ζ).IsExact V H Z κ m (|c| * B) := fun Y _ σ s => (h Y σ s).mono fun T h fit R one a N big b =>
  pull_smul (ζ := ζ) ▸ ((h fit R one a N big b).smul c).mono (le_of_eq (by ring))

theorem add (k : ξ.IsExact V H Z κ m B') : (ζ + ξ).IsExact V H Z κ m (B + B') := fun Y _ σ s => ((h Y σ s).and (k Y σ s)).mono fun T h fit R one a N big b =>
  pull_add (ζ := ζ) ▸ ((h.1 fit R one a N big b).add (h.2 fit R one a N big b)).mono (le_of_eq (by ring))

end Class.IsExact

theorem Pulls.long (h : Pulls ρ) (F : Setup (whole (Inert P))) (dim : F.C = κ.C) {τ W D Z u : Inert P → ℝ} (dτ : τ ∈ (whole _).Div)
    (dom : ∀ v ∈ ({u, F.z, W ⊔ 0, D} : Set _), (whole _).Dominates Z v) {Φ : _ → Prop} (k : ∀ᶠ T in F.theories, Φ T) :
    ∀ᶠ T in (whole Q).rich, Fit κ T → ∀ (R : ℝ) (one : 1 ≤ R), R • T.H - (F.H ∘ Inert.of) ∘ ρ ∈ T.Nef → ∀ N ≥ (1 : ℝ), T.H - N • (Z ∘ Inert.of) ∘ ρ ∈ T.Nef →
      letI S := (Push.inert T ρ (inv_pos.2 (one_pos.trans_le one))).sheaves
      Φ S ∧ IsLong F τ W D (fun _ : Unit => u) κ.K S N⁻¹ := by
  obtain ⟨Z, cZ, rfl⟩ := (dom u (.inl rfl)).convex
  obtain ⟨H, -, eH⟩ := F.dom.convex
  filter_upwards [h.rich ((eventually_inf_principal.1 k).and (((eventually_div F.dom.div).and (eventually_eff dτ)).and
    ((Set.toFinite _).eventually_all.2 fun v m => (dom v m).eventually))), eventually_nef (Y := whole Q) (h cZ)] with T all nef fit R one a N big b
  have pR := inv_pos.2 (one_pos.trans_le one); have pN := inv_pos.2 (one_pos.trans_le big)
  obtain ⟨k, ⟨z, τ⟩, dom⟩ := all _ pR
  replace fit := (Push.inert T ρ pR).fit_directImage fit
  replace dom v m := dom v m N⁻¹ (by
    show (Push.inert T ρ pR).map _ ∈ T.Nef
    rw [map_sub, map_smul, Push.map_H]
    convert add_mem (T.Nef.smul_mem pN.le b) (T.Nef.smul_mem (sub_nonneg.2 (inv_le_one_of_one_le₀ one)) nef) using 1
    ext q; show N⁻¹ * T.H q - R⁻¹ * Z (ρ q) = N⁻¹ * (T.H q - N * Z (ρ q)) + (1 - R⁻¹) * Z (ρ q); field_simp; ring)
  refine ⟨k ⟨fit.rules.const.trans dim.symm, ?_, (fit.thick ⟨z, F.nonneg⟩).1⟩, dim ▸ fit.rules, (fit.thick τ).2, pN, inv_le_one_of_one_le₀ big, dom _ (by simp), dom _ (by simp), dom _ (by simp), fun _ => dom _ (by simp)⟩
  show (Push.inert T ρ pR).map _ ∈ T.Nef
  rw [map_sub, map_smul, Push.map_H]
  convert add_mem (T.Nef.smul_mem pR.le a) (T.Nef.smul_mem (sub_nonneg.2 F.one_le) T.nef) using 1
  rw [← eH]; ext q; show F.R * T.H q - R⁻¹ * H (ρ q) = R⁻¹ * (R * T.H q - H (ρ q)) + (F.R - 1) * T.H q; field_simp; ring

theorem Class.pull_down {ξ : Class (Up P)} (keep : ξ.pull (origin ∘ down) = ξ) : (ξ.pull origin).pull down = ξ := Class.pull_pull.trans keep

theorem Class.IsValid.push {σ : Q → P × ℝ} (v : ζ.IsValid m) (s : Pulls σ) {D} (d : D ∈ (whole (P × ℝ)).Div) (p : 0 ≤ D) : ∀ᶠ T in (whole Q).rich, ∀ j {c a χ} (pos : 0 < c),
    T.IsTest (fun _ => True) a χ → (Push.inert T σ pos).sheaves.op ((ζ.pull down).poly (D ∘ Inert.out) j) χ = c ^ (m + 1) • T.op ((ζ.pull (σ · |>.1)).poly (D ∘ σ) j) χ :=
  eventually_countable_forall.2 fun j => by
    filter_upwards [(eventually_all_finset _).2 fun u i => eventually_div (s.div (MvPolynomial.mem_supported.1 ((v.pull .fst).poly d p j) i))] with T div c a χ pos t
    rw [Push.op_homogeneous ((v.pull pulls_down).homogeneous _ j) (fun u i => ?_) t, ← pull_poly, pull_pull]; rfl
    rw [show ζ.pull down = (ζ.pull Prod.fst).pull Inert.out from pull_pull.symm, pull_poly] at i
    obtain ⟨v, m, rfl⟩ := MvPolynomial.mem_vars_rename _ _ i
    exact div v m

theorem isExact_of_near {F : Setup (whole (Up P))} {τ W Z u π} (near : IsNear F τ W (point (V ∘ down) coord) (fun _ : Unit => u) π κ.K B ((ζ.pull down).poly (point (V ∘ down) coord)))
    (dim : F.C = κ.C) (v : ζ.IsValid m) (dV : V ∈ (whole P).Div) (dτ : τ ∈ (whole _).Div) (dom : ∀ v ∈ ({u, F.z, W ⊔ 0, point (V ∘ down) coord} : Set _), (whole _).Dominates Z v) :
    ζ.IsExact V (F.H ∘ Inert.of) (Z ∘ Inert.of) κ m B := fun Y _ σ s => by
  filter_upwards [s.long F dim dτ dom near.isTest, v.push s (point_div (Pulls.fst.div dV) True.unit_snd) le_sup_right] with T h eq fit R one a N big b
  obtain ⟨test, long⟩ := h fit R one a N big b
  refine (test _ long).mono fun j h => normOn_of_one fun χ t M m => ?_
  have := (congrArg (|· M|) (eq j (inv_pos.2 (one_pos.trans_le one)) t)).ge.trans ((h χ (Push.isTest.2 t)).le m)
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, inv_pow, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)] at this
  exact this.trans_eq (by dsimp only; ring)

namespace TubeFamily
variable {n N o : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] {pr : P → Pair n} {ε : ℝ} {ψ : ℝ → ℝ} (A : TubeFamily N pr ε) (f : Parts n A.δ)

theorem patch_valid (i) : (patch (A.patches f) i).IsValid (frank n - 1) := by
  let π := A.tubes.copies f isWhole 0
  have copy : Pulls (π.φ i) := π.copy i
  have pos : 0 ≤ (A.patches f).e i := fun _ => (le_min_iff.1 (A.tubes.data.tube.edge.nonneg _)).1
  have de : (A.patches f).e i ∈ _ := copy.div A.tubes.data.tube.div.2
  obtain ⟨γ, eq⟩ := A.real.thom.exists_eq (Subtype.prop _) (Subtype.prop _)
  have v : (Term.mk ((A.patches f).w i) ((A.W ⊔ 0) ⊓ (A.patches f).e i) ((A.patches f).Θ i)).IsValid (frank n - 1) :=
    ⟨le_inf le_sup_right pos, ⟨1, fun _ => π.abs_le i _⟩, ⟨inf_div (sup_div (div_of_concave A.concave) (zero_mem _)) de, copy.div (π.div i)⟩,
      copy.supported (by rw [MvPolynomial.supported_eq_range_rename]; exact ⟨γ, eq⟩), (True.isHomogeneous_thom A.real.thom).rename_isHomogeneous⟩
  refine Term.IsValid.smul (t := ⟨(A.patches f).w i, (A.patches f).e i, (A.patches f).Θ i⟩) ⟨pos, v.2, ⟨de, v.mul_div (c := 3) de fun p => ?_⟩, v.4, v.5⟩ _
  obtain ⟨_, F, -, e⟩ := A.tubes.finds
  show |A.tubes.e (f.h i, p)| ≤ 3 * min (max (A.W p) 0) (A.tubes.e (f.h i, p))
  rw [e]; dsimp only [FormsAsCovers.Infinity.Pole.cutOff]; generalize A.W p = x, F _ = y; clear * - x y; grind

variable {A} (h : A.IsBand o ψ V)

theorem IsBand.patch_eq (i) : patch (h.patches f) i = (patch (A.patches f) i).pull down := by
  rw [patch, patch, Term.pull_smul]
  refine congrArg (fun Θ => f.c i • Term.mk _ _ Θ) ?_
  simp only [IsBand.patches, TubeFamily.patches, Copies.patches, polyOf_pull pulls_down A.u, MvPolynomial.rename_rename]; rfl

theorem IsBand.exists_class {F : Setup (whole (Up P))} {l : ℕ → ℕ} {θ : ℕ → _} (late : ∀ j, j ≤ l j) (eq : frank n = m + 2) (ez : F.z = fun x => (pr (down x)).chain.z)
    (built : ∀ j, True.IsTrimmed (l j) (Plain (F := F) (m := m + 1) (origin ∘ down)) (A.W ∘ down) (point (V ∘ down) coord) (h.patches f) (θ j)) :
    ∃ ζ : Class P, (ζ.pull down).poly (point (V ∘ down) coord) = (fun j => θ j + (h.patches f).upto (point (V ∘ down) coord) (2 * l j + 5)) ∧
      (ζ.pull down).IsLinear F.z (A.W ∘ down) l ∧ ζ.IsValid (frank n - 1) ∧ ζ.Extends (fun p => (pr p).chain.z) (patch (A.patches f)) := by
  replace eq : frank n - 1 = m + 1 := by omega
  obtain ⟨ξ, same, linear, valid, keep, ext⟩ := exists_terms late built (pulls_down.div (div_of_concave A.concave)) h.point_le (by rw [ez]; rfl) rfl fun i => by
    rw [h.patch_eq, Term.pull_pull]; exact ⟨eq ▸ (A.patch_valid f i).pull pulls_down, rfl⟩
  refine ⟨ξ.pull origin, by rwa [Class.pull_down keep], by rwa [Class.pull_down keep], eq ▸ valid.pull pulls_origin, fun j => ?_⟩
  obtain ⟨I, le, s, e, low⟩ := ext j
  refine ⟨I, le, s.map (·.pull origin), by simp [Class.pull, e, h.patch_eq, Term.pull_pull, show down ∘ origin = @id P from rfl],
    Multiset.forall_mem_map_iff.2 fun t i => (low t i).imp fun _ l p => (ez ▸ l) (origin p)⟩

end TubeFamily
end FormsAsCovers.Summit.Exact
