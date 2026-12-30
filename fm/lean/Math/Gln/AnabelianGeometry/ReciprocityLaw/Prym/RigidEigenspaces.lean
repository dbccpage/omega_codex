import Gln.AnabelianGeometry.ReciprocityLaw.Prym.RigidAction
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Rigid
open Topology IntermediateField Module

section
variable {G C : Type} [Group G] [TopologicalSpace G] [Field C] [TopologicalSpace C] {O : Subgroup G}
  {θ χ l : G → C} {a : G}

theorem apply_conj_of_generator (hθ : IsCharacter O θ) (hl : IsAdditiveOn hθ.ker l) (ha : a ∈ O)
    (hgen : ∀ g ∈ O, ∃ n : ℕ, θ g = θ a ^ n) {i : ℕ}
    (heigen : ∀ x, θ x = 1 → l (a * x * a⁻¹) = θ a ^ i * l x) (g : G) (hg : g ∈ O) (x : G)
    (hx : θ x = 1) : l (g * x * g⁻¹) = θ g ^ i * l x := by
  obtain ⟨n, hn⟩ := hgen g hg
  induction n generalizing g with
  | zero =>
    rw [pow_zero] at hn
    rw [hl.map_conj hn hx, hn, one_pow, one_mul]
  | succ n ih =>
    obtain ⟨g, rfl⟩ := mul_left_surjective a g
    rw [O.mul_mem_cancel_left ha] at hg
    rw [hθ.map_mul_left ha] at hn ⊢
    rw [pow_succ', mul_right_inj' (hθ.ne_zero ha)] at hn
    rw [mul_pow, mul_assoc (θ a ^ i), ← ih g hg hn, ← heigen _ ((hθ.map_conj hg x).trans hx)]
    simp only [mul_inv_rev, mul_assoc]

variable [IsTopologicalRing C]

theorem indicator_mem_part (hχ : IsCharacter O χ) {c : G → C} (hcont : ContinuousOn c O)
    (hc : ∀ x ∈ O, ∀ y ∈ O, c (x * y) = χ x * c y + c x) : {x | χ x = 1}.indicator c ∈ part χ := by
  have hone (x) (hx : χ x = 1) : {x | χ x = 1}.indicator c x = c x := by simp [hx]
  have hzero (x) (hx : χ x ≠ 1) : {x | χ x = 1}.indicator c x = 0 := by simp [hx]
  refine ⟨hzero, ⟨(hcont.mono hχ.ker_le).congr hone, fun x (hx : χ x = 1) y hy => ?_⟩,
    fun g x hg => ?_⟩
  · rw [hone _ (hχ.ker.mul_mem hx hy), hone x hx, hone y hy, hc x (hχ.ker_le hx) y (hχ.ker_le hy),
      hx, one_mul, add_comm]
  rw [hχ.ne_zero_iff] at hg
  by_cases hx : χ x = 1
  · have hgx := (hχ.map_conj hg x).trans hx
    have := hc _ (hχ.ker_le hgx) g hg
    rw [inv_mul_cancel_right, hc g hg x (hχ.ker_le hx), hgx] at this
    rw [hone _ hgx, hone x hx]
    linear_combination -this
  · rw [hzero x hx, hzero _ (by rwa [hχ.map_conj hg]), mul_zero]

theorem exists_injective [IsTopologicalGroup G] {V : Type} [AddCommGroup V] [Module C V]
    (hθ : IsCharacter O θ) (hχ : IsCharacter O χ) (hle : ∀ x, θ x = 1 → χ x = 1) (ha : a ∈ O)
    (hχa : χ a ≠ 1) (Λ : V →ₗ[C] G → C) (hadd : ∀ v, IsAdditiveOn hθ.ker (Λ v))
    (hconj : ∀ v, ∀ g ∈ O, ∀ x, θ x = 1 → Λ v (g * x * g⁻¹) = χ g * Λ v x)
    (hinj : ∀ v, (∀ x, θ x = 1 → Λ v x = 0) → v = 0) :
    ∃ F : V →ₗ[C] part χ, Function.Injective F := by
  have hcomm (x) (hx : x ∈ O) : θ (x * a * x⁻¹ * a⁻¹) = 1 := by
    rw [hθ.map_mul_right _ (O.inv_mem ha), hθ.map_conj hx, hθ.map_inv, mul_inv_cancel₀ (hθ.ne_zero ha)]
  let F : V →ₗ[C] G → C :=
    { toFun v := {x | χ x = 1}.indicator fun x => Λ v (x * a * x⁻¹ * a⁻¹)
      map_add' v w := by ext x; by_cases hx : χ x = 1 <;> simp [hx]
      map_smul' c v := by ext x; by_cases hx : χ x = 1 <;> simp [hx] }
  have hF (v) : F v ∈ part χ := by
    refine indicator_mem_part hχ ((hadd v).continuousOn.comp' (by fun_prop) hcomm) fun x hx y hy => ?_
    rw [← hconj v x hx _ (hcomm y hy),
      ← (hadd v).map_mul _ ((hθ.map_conj hx _).trans (hcomm y hy)) _ (hcomm x hx)]
    simp [mul_assoc]
  refine ⟨F.codRestrict _ hF, (injective_iff_map_eq_zero _).2 fun v hv => hinj v fun x hx => ?_⟩
  have hzero : F v x = 0 := congrArg (·.1 x) hv
  replace hzero : Λ v (x * a * x⁻¹ * a⁻¹) = 0 := by simpa [F, hle x hx] using hzero
  have := (hadd v).map_mul _ (hcomm x (hθ.ker_le hx)) _ ((hθ.map_conj ha x).trans hx)
  rw [hzero, hconj v a ha x hx] at this
  exact eq_zero_of_mul_eq_self_left hχa (by simpa [mul_assoc] using this.symm)

theorem finrank_eigenspace_le_of_conj [IsTopologicalGroup G] {V : Type} [AddCommGroup V] [Module C V]
    (hθ : IsCharacter O θ) (ha : a ∈ O) (hgen : ∀ g ∈ O, ∃ n : ℕ, θ g = (θ a)⁻¹ ^ n) {i : ℕ}
    (hi : θ a ^ i ≠ 1) [FiniteDimensional C (part (θ ^ i))] (Λ : V →ₗ[C] G → C)
    (hadd : ∀ v, IsAdditiveOn hθ.ker (Λ v)) (hinj : ∀ v, (∀ x ∈ hθ.ker, Λ v x = 0) → v = 0)
    (τ : End C V) (hτ : ∀ v x, θ x = 1 → Λ v (a⁻¹ * x * a) = Λ (τ v) x) :
    finrank C (τ.eigenspace ((θ a)⁻¹ ^ i)) ≤ finrank C (part (θ ^ i)) := by
  rw [← hθ.map_inv] at hgen ⊢
  have hconj (v : τ.eigenspace (θ a⁻¹ ^ i)) :=
    apply_conj_of_generator hθ (hadd v) (O.inv_mem ha) hgen (i := i) fun x hx => by
      rw [inv_inv, hτ v x hx, End.mem_eigenspace_iff.1 v.2, map_smul, Pi.smul_apply, smul_eq_mul]
  obtain ⟨F, hF⟩ := exists_injective hθ (hθ.pow (n := i) (by rintro rfl; simp at hi))
    (fun x hx => by simp [hx]) ha hi (Λ ∘ₗ (τ.eigenspace (θ a⁻¹ ^ i)).subtype) (fun v => hadd v) hconj
    fun v hv => Subtype.ext (hinj v hv)
  exact LinearMap.finrank_le_finrank_of_injective hF

end

variable {K : Type} [Field K] {X : Extension K} {p : ℕ} [Fact p.Prime] {O S : Subgroup X.E}
  {θ : X.E → ℂ_[p]} {Y : LocalCurve X p} {C : IntermediateField (PadicAlgCl p) Y.Ω}

theorem exists_classes (hS : X.IsCover S) (hle : Y.M ≤ C)
    (hC : ∀ u, (Y.h u : X.E) ∈ S ↔ ∀ z ∈ C, u.1 z = z) :
    ∃ Λ : (ProPGrothendieck.AbsoluteGenusZero.CurveHomProduct p fun _ : Fin 1 => C) →ₗ[ℂ_[p]] X.E → ℂ_[p], (∀ v, IsAdditiveOn S (Λ v)) ∧
      (∀ v, (∀ x ∈ S, Λ v x = 0) → v = 0) ∧
      ∀ u, (Y.h u : X.E) ∈ S → ∃ s : ProPGrothendieck.Ge C, (∀ z, s.1 z = u.1 z) ∧ ∀ v, Λ v (Y.h u) = (v 0).1 s := by
  obtain ⟨T, hT⟩ := Y.group.1.1
  have hlibrary := fun h hgroup => ProPGrothendieck.MotivicMarkedExtensions.T1.E.ci_psi (p := p) (B := T) (h := h) (𝓘 := {{1}}) hgroup
    (Subgroup.inclusion hS.le_Δ) (.inclusion hS.le_Δ (Extension.isCover_iff.1 hS).2) C
  rw [hT, Subgroup.inclusion_range] at hlibrary
  obtain ⟨-, f, hf, hbij⟩ := hlibrary Y.h Y.group hle hC
  obtain ⟨Ψ, hΨ⟩ := ProPGrothendieck.AbsoluteGenusZero.exists_linearEquiv_curveHomProduct C _ f hbij
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (ProPGrothendieck.AbsoluteGenusZero.CurveHomProduct p fun _ : Fin 1 => C) →ₗ[ℂ_[p]] X.E → ℂ_[p],
      ∀ v (x : S), Λ v x = (Ψ.symm v).1 x :=
    ⟨Function.ExtendByZero.linearMap ℂ_[p] (Subtype.val : S → X.E) ∘ₗ Submodule.subtype _ ∘ₗ
      Ψ.symm.toLinearMap, fun v x => Subtype.val_injective.extend_apply _ _ x⟩
  refine ⟨Λ, fun v => ⟨?_, fun x hx y hy => ?_⟩, fun v hv => ?_, fun u hu => ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.2 ((Ψ.symm v).2.1.congr fun x => (hΛ v x).symm)
  · simpa only [← hΛ, Subgroup.coe_mul] using (Ψ.symm v).2.2.1 ⟨x, hx⟩ ⟨y, hy⟩
  · exact Ψ.symm.map_eq_zero_iff.1 (Subtype.ext (funext fun x => (hΛ v x).symm.trans (hv x x.2)))
  · let s : ProPGrothendieck.Ge C :=
      ⟨.ofRingEquiv (f := u.1.toRingEquiv) fun z => (hC u).1 hu z z.2, ProPGrothendieck.AbsoluteGenusZero.algEquiv_mem_geometricGroup _⟩
    refine ⟨s, fun _ => rfl, fun v => ?_⟩
    rw [hΨ, ← hΛ, ← hf s u fun _ => rfl, Subgroup.coe_inclusion]

theorem finrank_eigenspace_le (hO : X.IsCover O) (hθ : IsCharacter O θ) (hle : Y.M ≤ C)
    (hC : ∀ u, θ (Y.h u) = 1 ↔ ∀ z ∈ C, u.1 z = z) {d : ProPGrothendieck.Ge Y.M} (hd : (Y.h d : X.E) ∈ O)
    (hgen : ∀ x ∈ O, ∃ n : ℕ, θ x = (θ (Y.h d))⁻¹ ^ n) {g : PadicAlgCl p → PadicAlgCl p}
    {τ : End ℂ_[p] (ProPGrothendieck.AbsoluteGenusZero.CurveHomProduct p fun _ : Fin 1 => C)}
    (hτ : ProPGrothendieck.AbsoluteGenusZero.IsCurvePermutingAction (fun _ : Fin 1 => C) g 1 (fun _ => d.1.toRingEquiv) τ) {i : ℕ}
    (hi : θ (Y.h d) ^ i ≠ 1) [FiniteDimensional ℂ_[p] (part (θ ^ i))] :
    finrank ℂ_[p] (τ.eigenspace ((θ (Y.h d))⁻¹ ^ i)) ≤ finrank ℂ_[p] (part (θ ^ i)) := by
  obtain ⟨Λ, hadd, hinj, hΛ⟩ := exists_classes (hθ.isCover_ker hO) hle hC
  refine finrank_eigenspace_le_of_conj hθ hd hgen hi Λ hadd hinj τ fun v x hx => ?_
  obtain ⟨u, hu⟩ := Y.group.2.2.1 ⟨x, hO.le_Δ (hθ.mem_of_eq_one hx)⟩
  obtain rfl : (Y.h u : X.E) = x := congrArg Subtype.val hu
  have hconj : (Y.h d).1⁻¹ * Y.h u * Y.h d = Y.h (d⁻¹ * u * d) := by simp
  obtain ⟨t, ht, hΛt⟩ := hΛ u hx
  obtain ⟨s, hs, hΛs⟩ := hΛ (d⁻¹ * u * d) (by
    simpa only [inv_inv, hconj, hθ.mem_ker] using (hθ.map_conj (O.inv_mem hd) _).trans hx)
  have hst (z) : t.1 (d.1 z) = d.1 (s.1 z) := by simp [ht, hs]
  have hτv : (τ v 0).1 t = (v 0).1 s := (hτ 0).2.2 v s t hst
  exact ((congrArg (Λ v) hconj).trans (hΛs v)).trans ((hΛt (τ v)).trans hτv).symm

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Rigid
