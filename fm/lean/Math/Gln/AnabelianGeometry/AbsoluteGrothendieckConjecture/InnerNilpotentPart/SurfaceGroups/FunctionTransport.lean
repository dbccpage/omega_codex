import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Statement

namespace AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
open AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section

theorem exists_continuous_transport_of_fibre_const {X X' D K : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace D] [TopologicalSpace K]
    [CompactSpace X] [T2Space D] (π : X → D) (π' : X' → D) (hπ : Continuous π) (hπ' : Continuous π')
    (hr : ∀ x' : X', ∃ x : X, π x = π' x') (f : X → K) (hf : Continuous f)
    (hc : ∀ x z : X, π x = π z → f x = f z) :
    ∃ f' : X' → K, Continuous f' ∧ ∀ (x : X) (x' : X'), π x = π' x' → f x = f' x' := by
  let q : X → Set.range π := fun x => ⟨π x, x, rfl⟩
  have hq : Function.Surjective q := by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩
  have hqc : Continuous q := hπ.subtype_mk _
  let g : Set.range π → K := fun z => f (Function.surjInv hq z)
  have hg : ∀ x, g (q x) = f x := fun x => hc _ _ (congrArg Subtype.val (Function.surjInv_eq hq (q x)))
  have hgc : Continuous g :=
    (hqc.isClosedMap.isQuotientMap hqc hq).continuous_iff.2 (hf.congr fun x => (hg x).symm)
  refine ⟨fun x' => g ⟨π' x', hr x'⟩, hgc.comp (hπ'.subtype_mk _), fun x x' h => ?_⟩
  rw [← hg]
  exact congrArg g (Subtype.ext h)

section
variable {A A' D K : Type} [Group A] [Group A'] [Group D] [AddCommGroup K] (π : A →* D) (π' : A' →* D)

theorem exists_list_dif_eq_of_same_image (hr : ∀ a' : A', ∃ a : A, π a = π' a') (l' : List A') :
    ∃ l : List A, l.length = l'.length ∧ ∀ (g : A → K) (g' : A' → K),
      (∀ (a : A) (a' : A'), π a = π' a' → g a = g' a') → dif l g = dif l' g' := by
  induction l' with
  | nil => exact ⟨[], rfl, fun g g' h => h 1 1 (by simp)⟩
  | cons v' l' ih =>
    obtain ⟨l, h1, h2⟩ := ih
    obtain ⟨v, hv⟩ := hr v'
    refine ⟨v :: l, by simp [h1], fun g g' h => h2 _ _ fun a a' e => ?_⟩
    rw [h a a' e, h (v * a) (v' * a') (by rw [map_mul, map_mul, hv, e])]

variable [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace D] [TopologicalSpace K] [CompactSpace A]
  [T2Space D]

theorem exists_additive_transport_of_same_image (hπ : Continuous π) (hπ' : Continuous π') (hr : ∀ a' : A', ∃ a : A, π a = π' a') (φ : A → K)
    (hc : Continuous φ) (ha : ∀ u v : A, φ (u * v) = φ u + φ v) (hk : ∀ u : A, π u = 1 → φ u = 0) :
    ∃ φ' : A' → K, Continuous φ' ∧ (∀ u v : A', φ' (u * v) = φ' u + φ' v) ∧ (∀ u : A', π' u = 1 → φ' u = 0) ∧
      ∀ (a : A) (a' : A'), π a = π' a' → φ a = φ' a' := by
  obtain ⟨φ', h1, h2⟩ := exists_continuous_transport_of_fibre_const π π' hπ hπ' hr φ hc fun x z h => by
    have := ha (x * z⁻¹) z
    rwa [inv_mul_cancel_right, hk (x * z⁻¹) (by simp [h]), zero_add] at this
  refine ⟨φ', h1, fun u v => ?_, fun u hu => ?_, h2⟩
  · obtain ⟨a, e⟩ := hr u
    obtain ⟨b, e'⟩ := hr v
    rw [← h2 a u e, ← h2 b v e', ← ha, h2 (a * b) (u * v) (by rw [map_mul, map_mul, e, e'])]
  · rw [← h2 1 u (by rw [map_one, hu]), hk 1 (map_one _)]

theorem exists_polynomial_transport_of_same_image (hπ : Continuous π) (hπ' : Continuous π') (hr : ∀ a' : A', ∃ a : A, π a = π' a') (f : A → K)
    (hc : Continuous f) (j : ℕ) (hd : ∀ l : List A, l.length = j → ∀ y : A, dif l (fun z => f (z * y)) = 0)
    (hk : ∀ y u : A, π u = 1 → f (y * u) = f y) :
    ∃ f' : A' → K, Continuous f' ∧
      (∀ l : List A', l.length = j → ∀ y : A', dif l (fun z => f' (z * y)) = 0) ∧
      (∀ y u : A', π' u = 1 → f' (y * u) = f' y) ∧ ∀ (a : A) (a' : A'), π a = π' a' → f a = f' a' := by
  obtain ⟨f', h1, h2⟩ := exists_continuous_transport_of_fibre_const π π' hπ hπ' hr f hc fun x z h => by
    have := hk z (z⁻¹ * x) (by simp [h])
    rwa [mul_inv_cancel_left] at this
  refine ⟨f', h1, fun l' hl y' => ?_, fun y u hu => ?_, h2⟩
  · obtain ⟨l, e1, e2⟩ := exists_list_dif_eq_of_same_image (K := K) π π' hr l'
    obtain ⟨y, hy⟩ := hr y'
    rw [← e2 (fun z => f (z * y)) _ fun a a' e => h2 _ _ (by rw [map_mul, map_mul, e, hy])]
    exact hd l (e1.trans hl) y
  · obtain ⟨a, e⟩ := hr y
    rw [← h2 a y e, ← h2 a (y * u) (by rw [map_mul, hu, mul_one, e])]
end
end
end AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
