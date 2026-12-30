import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.CompactGroupLaw
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.LabelledFrobenius
import Gln.AutomorphicForms.GeneralLinear.Assembly.Lifts.UnitaryDiagonalisation

open NumberField Filter RamanujanSelberg Matrix Complex
open ModelCorollaries.Statement (Rep HasSharpMean Corresponds InHalfPlane fixed mat)
open Automorphic (IsChar)
open SteinbergRankThree.Full.Input (Mean)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.LFunctionPoles₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

theorem norm_expImaginary (u y : ℝ) : ‖expImaginary u y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem expImaginary_ne_zero (u y : ℝ) : expImaginary u y ≠ 0 := Complex.exp_ne_zero _
theorem expImaginary_add_right (u y y' : ℝ) : expImaginary u (y + y') = expImaginary u y * expImaginary u y' := by rw [expImaginary, expImaginary, expImaginary, ← Complex.exp_add]; congr 1; push_cast; ring
theorem expImaginary_add_left (u u' y : ℝ) : expImaginary (u + u') y = expImaginary u y * expImaginary u' y := by rw [expImaginary, expImaginary, expImaginary, ← Complex.exp_add]; congr 1; push_cast; ring
@[simp] theorem expImaginary_zero_left (y : ℝ) : expImaginary 0 y = 1 := by simp [expImaginary]
@[simp] theorem expImaginary_zero_right (u : ℝ) : expImaginary u 0 = 1 := by simp [expImaginary]
theorem expImaginary_neg_mul_self (u y : ℝ) : expImaginary (-u) y * expImaginary u y = 1 := by rw [← expImaginary_add_left]; simp
theorem conj_expImaginary (u y : ℝ) : conj (expImaginary u y) = expImaginary (-u) y := by rw [expImaginary, expImaginary, ← Complex.exp_conj]; congr 1; simp
theorem expImaginary_pow (u y : ℝ) (j : ℕ) : expImaginary u y ^ j = expImaginary u (j * y) := by rw [expImaginary, expImaginary, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
@[fun_prop] theorem continuous_expImaginary (u : ℝ) : Continuous (expImaginary u) := by unfold expImaginary; fun_prop
theorem wv_pi_div_eq_neg_one {u : ℝ} (h : u ≠ 0) : expImaginary u (Real.pi / u) = -1 := by rw [expImaginary, mul_div_cancel₀ _ h, Complex.exp_pi_mul_I]
theorem expImaginary_inj {u u' : ℝ} (h : ∀ y, expImaginary u y = expImaginary u' y) : u = u' := by
  by_contra ne
  have := wv_pi_div_eq_neg_one (sub_ne_zero.2 ne)
  rw [sub_eq_neg_add, expImaginary_add_left, h, expImaginary_neg_mul_self] at this
  norm_num at this

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {d : ℕ}
theorem isChar_expImaginary {p : Γ → ℝ} (c : Continuous p) (m : ∀ w w', p (w * w') = p w + p w') (u : ℝ) : IsChar 1 fun w => expImaginary u (p w) :=
  Automorphic.isChar_one_iff.2 ⟨(continuous_expImaginary u).comp c, fun _ => norm_expImaginary _ _, fun g h => by rw [m, expImaginary_add_right]⟩
theorem exists_twist {p : Γ → ℝ} (c : Continuous p) (m : ∀ w w', p (w * w') = p w + p w') (u : ℝ) (ρ : Rep Γ d) : ∃ σ : Rep Γ d, ∀ w, (σ w).1 = expImaginary u (p w) • (ρ w).1 :=
  ST.CompactGroupLaw.exists_smul ρ (isChar_expImaginary c m u)
theorem trace_eq_sum (U : unitaryGroup (Fin d) ℂ) : U.1.trace = U.1.charpoly.roots.sum := trace_eq_sum_roots_charpoly _
end

variable {K : Type} [Field K] [NumberField K] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow}
  {N : GaussianFoundations.Integers.Cover Θ Z} {Λ : LanglandsGroupTheory.Labels N K} {d : ℕ}

theorem tw_eq (a : Sys K) (t : ℝ) (v : Pl K) : ST.tw a t v = (a v).map (expImaginary (-t) (lg v) * ·) := by simp [ST.tw, expImaginary, lg]
theorem frob_pos {v : Pl K} {w : Λ.group} (h : Λ.IsFrob v w) : Z.pos w = lg v := h.pos
theorem isChar_pos (u : ℝ) : IsChar 1 fun w : Λ.group => expImaginary u (Z.pos w) := isChar_expImaginary (p := fun w : Λ.group => Z.pos w) (Z.continuous_pos.comp continuous_subtype_val) (fun _ _ => Z.pos_mul _ _) u

theorem corresponds_twist {ρ : Rep Λ.group d} {γ : Sys K} (h : Corresponds Λ ρ γ) (u : ℝ) :
    ∃ σ : Rep Λ.group d, (∀ w, (σ w).1 = expImaginary u (Z.pos w) • (ρ w).1) ∧ Corresponds Λ σ fun v => (γ v).map (expImaginary u (lg v) * ·) :=
  (ST.CompactGroupLaw.exists_smul ρ (isChar_pos u)).imp fun σ e => ⟨e, h.mono fun v k => ⟨k.1, fun w f => by rw [e, ST.roots_smul, k.2 w f, frob_pos f]⟩⟩

theorem corresponds_iff {ρ : Rep Λ.group d} {γ : Sys K} : Corresponds Λ ρ γ ↔ ∀ᶠ v in cofinite, ∀ w, Λ.IsFrob v w → ∀ j : ℕ, (ρ (w ^ j)).1.trace = FunctorialLifts₂.ps j (γ v) := by
  have e (w : Λ.group) (j : ℕ) : FunctorialLifts₂.ps j (ρ w).1.charpoly.roots = (ρ (w ^ j)).1.trace := (uni_pow _ j).trans (by rw [map_pow])
  exact ⟨fun h => h.mono fun v k w f j => by rw [← e, k.2 w f], fun h => (Λ.eventually_exists.and h).mono fun v k => ⟨k.1, fun w f => Mod.ps_inj fun j => (e w j).trans (k.2 w f j)⟩⟩
theorem exists_of_char {f : Λ.group → ℂ} (c : IsChar d f) {γ : Sys K} (h : ∀ᶠ v in cofinite, ∀ w, Λ.IsFrob v w → ∀ j : ℕ, f (w ^ j) = FunctorialLifts₂.ps j (γ v)) :
    ∃ ρ : Rep Λ.group d, (∀ w, (ρ w).1.trace = f w) ∧ Corresponds Λ ρ γ :=
  (ST.exists_rep c).imp fun ρ e => ⟨e, corresponds_iff.2 (by simpa only [e] using h)⟩

theorem s_rep (hA : LanglandsGroupTheory.IsAbsolute N) (γ : Sys K) (h : LanglandsGroupTheory.Represents Θ γ) : ∃ (d : ℕ) (ρ : Rep Λ.group d), Corresponds Λ ρ γ :=
  have ⟨d, ρ, k⟩ := (h.absolute hA).2 Λ
  ⟨d, ρ, Λ.eventually_exists.and k⟩

variable (Λ) in
theorem s_flow : St_flow Λ := by
  obtain ⟨Fr, fr, pos⟩ := ModelCorollaries.Primes.exists_choice Λ
  have cz : Continuous Z.real := (Isometry.of_dist_eq fun s t => (Z.dist_real s t).trans (Real.dist_eq s t).symm).continuous
  refine ⟨⟨⟨fun w => Z.pos w, Z.continuous_pos.comp continuous_subtype_val⟩, ⟨fun y => ⟨Z.real y, RayClassTheory.real_mem Λ.isOpen _⟩, cz.subtype_mk _⟩, Fr, fun _ _ => Z.pos_mul _ _,
    fun _ _ => Subtype.ext (Z.real_add _ _), fun _ => Z.pos_real _, fun y w => Subtype.ext (Z.real_comm _ _), pos, fun d ρ h => ?_⟩, fun _ => rfl, fun _ => rfl, fr⟩
  obtain ⟨α, k⟩ := ModelCorollaries.Statement.exists_corresponds (Λ := Λ) ρ
  exact ModelCorollaries.Statement.SatoTateLaw₂.sharp_congr (k.hasSharpMean fun u t e => (Subtype.ext e : u = ⟨_, _⟩) ▸ h t)
    ((ModelCorollaries.Primes.roots_eq k fr).mono fun v e => by rw [← e, trace_eq_sum])

end GeneralLinearForms.Link.LFunctionPoles₂
