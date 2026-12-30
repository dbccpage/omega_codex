import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugatePlaces.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugatePlaces.GaloisCase

noncomputable section

namespace PadicSections.G.HR

theorem valuationSubring_pow_mem_iff₄ {L : Type*} [Field L] (s : ValuationSubring L) (x : L) {m : ℕ}
    (hm : m ≠ 0) : x ^ m ∈ s ↔ x ∈ s := by
  rw [← s.valuation_le_one_iff, ← s.valuation_le_one_iff, map_pow]
  exact pow_le_one_iff_of_nonneg zero_le hm

theorem isUnit_comap_of_isUnit_map {K L : Type*} [Field K] [Field L] (f : K →+* L) (O : ValuationSubring L)
    (x : O.comap f) (h : IsUnit (⟨f x, x.2⟩ : O)) : IsUnit x := by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  have hu' : f x * u = 1 := congrArg Subtype.val hu
  have hx0 : (x : K) ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at hu'; exact zero_ne_one hu'
  have hinv : f (x : K)⁻¹ = u := by rw [map_inv₀]; exact inv_eq_of_mul_eq_one_right hu'
  have hm : (x : K)⁻¹ ∈ O.comap f := by
    rw [ValuationSubring.mem_comap, hinv]; exact u.2
  exact ⟨⟨x, ⟨_, hm⟩, Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩

theorem pow_expChar_pow_injective_of_hom (N A : Type*) [Field N] [Field A] (O : ValuationSubring N)
    (π : O →+* A) (q : ℕ) [hq : ExpChar N q] (n : ℕ) :
    Function.Injective (fun a : A => a ^ (q ^ n)) := by
  rcases hq with _ | ⟨hp⟩
  · intro a b h; simpa using h
  · have h0 : (q : A) = 0 := by
      have : ((q : O) : N) = 0 := by simp
      have h1 : (q : O) = 0 := Subtype.ext this
      rw [← map_natCast π, h1, map_zero]
    have : CharP A q := (CharP.charP_iff_prime_eq_zero hp).mpr h0
    have : ExpChar A q := ExpChar.prime hp
    intro a b h
    exact iterateFrobenius_inj A q n (by simpa [iterateFrobenius_def] using h)

set_option backward.isDefEq.respectTransparency.types false in
theorem placesConjugateInNormalExtension_holds : placesConjugateInNormalExtension := by
  intro F N A _ _ _ _ _ _ O₁ O₂ π₁ π₂ hl₁ hl₂ hmem hval
  let Ks := separableClosure F N
  let f : Ks →+* N := Ks.val.toRingHom
  let W₁ := O₁.comap f
  let W₂ := O₂.comap f
  let ι₁ : W₁ →+* O₁ :=
    { toFun := fun x => ⟨f x, x.2⟩, map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y => Subtype.ext (map_mul f (x : Ks) y)
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y => Subtype.ext (map_add f (x : Ks) y) }
  let ι₂ : W₂ →+* O₂ :=
    { toFun := fun x => ⟨f x, x.2⟩, map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y => Subtype.ext (map_mul f (x : Ks) y)
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y => Subtype.ext (map_add f (x : Ks) y) }
  let π₁' := π₁.comp ι₁
  let π₂' := π₂.comp ι₂
  have : IsLocalHom π₁' :=
    ⟨fun x hx => isUnit_comap_of_isUnit_map f O₁ x (IsLocalHom.map_nonunit (f := π₁) _ hx)⟩
  have : IsLocalHom π₂' :=
    ⟨fun x hx => isUnit_comap_of_isUnit_map f O₂ x (IsLocalHom.map_nonunit (f := π₂) _ hx)⟩
  have hcomm : ∀ a : F, f (algebraMap F Ks a) = algebraMap F N a := fun a => Ks.val.commutes a
  have htr : ∀ a : F, algebraMap F Ks a ∈ W₁ ↔ algebraMap F Ks a ∈ W₂ := by
    intro a
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, hcomm]
    exact hmem a
  have hval' : ∀ (a : F) (h₁ : algebraMap F Ks a ∈ W₁) (h₂ : algebraMap F Ks a ∈ W₂),
      π₁' ⟨_, h₁⟩ = π₂' ⟨_, h₂⟩ := by
    intro a h₁ h₂
    have h₁' : algebraMap F N a ∈ O₁ := by rw [← hcomm]; exact h₁
    have h₂' : algebraMap F N a ∈ O₂ := by rw [← hcomm]; exact h₂
    have e1 : (ι₁ ⟨_, h₁⟩ : O₁) = ⟨algebraMap F N a, h₁'⟩ := Subtype.ext (hcomm a)
    have e2 : (ι₂ ⟨_, h₂⟩ : O₂) = ⟨algebraMap F N a, h₂'⟩ := Subtype.ext (hcomm a)
    show π₁ (ι₁ _) = π₂ (ι₂ _)
    rw [e1, e2]
    exact hval a h₁' h₂'
  obtain ⟨h, hhW, hhπ⟩ := exists_algEquiv_conj_places F Ks A W₁ W₂ π₁' π₂' htr hval'
  let τ : N ≃ₐ[F] N := h.liftNormal N
  have hτ : ∀ y : Ks, τ (f y) = f (h y) := fun y => AlgEquiv.liftNormal_commutes h N y
  obtain ⟨q, hq⟩ := ExpChar.exists N
  have hq1 : q ≠ 0 := by
    rcases hq with _ | ⟨hp⟩
    · exact one_ne_zero
    · exact hp.ne_zero
  have hq0 : ∀ n, q ^ n ≠ 0 := fun n => pow_ne_zero _ hq1
  have key : ∀ x : N, ∃ n, ∃ y : Ks, f y = x ^ q ^ n := fun x => by
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem Ks q x
    exact ⟨n, y, hy⟩
  have hmemτ : ∀ x, x ∈ O₁ ↔ τ x ∈ O₂ := by
    intro x
    obtain ⟨n, y, hy⟩ := key x
    rw [← valuationSubring_pow_mem_iff₄ O₁ x (hq0 n), ← valuationSubring_pow_mem_iff₄ O₂ (τ x) (hq0 n), ← map_pow, ← hy, hτ]
    exact hhW y
  refine ⟨τ, hmemτ, fun x hx hx' => ?_⟩
  obtain ⟨n, y, hy⟩ := key x
  apply pow_expChar_pow_injective_of_hom N A O₁ π₁ q n
  show π₂ ⟨τ x, hx'⟩ ^ q ^ n = π₁ ⟨x, hx⟩ ^ q ^ n
  have hy1 : y ∈ W₁ := by
    show f y ∈ O₁
    rw [hy]; exact (valuationSubring_pow_mem_iff₄ O₁ x (hq0 n)).mpr hx
  have hy2 : h y ∈ W₂ := (hhW y).mp hy1
  have e1 : π₁ ⟨x, hx⟩ ^ q ^ n = π₁' ⟨y, hy1⟩ := by
    rw [← map_pow]
    show _ = π₁ (ι₁ _)
    congr 1
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow]
    exact hy.symm
  have e2 : π₂ ⟨τ x, hx'⟩ ^ q ^ n = π₂' ⟨h y, hy2⟩ := by
    rw [← map_pow]
    show _ = π₂ (ι₂ _)
    congr 1
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow]
    rw [← map_pow, ← hy, hτ]
    rfl
  rw [e1, e2]
  exact hhπ y hy1 hy2

end PadicSections.G.HR
