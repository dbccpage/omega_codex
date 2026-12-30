import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.IntermediateStatements
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section

section
variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Monoid M]

theorem exists_map_inv_eq_pow_of_isLocallyConstant (Φ : G →* M) (hΦ : IsLocallyConstant Φ) (g : G) : ∃ k : ℕ, Φ g⁻¹ = Φ g ^ k := by
  obtain ⟨a, b, hab, h⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => Φ (g ^ k)) (fun k => Set.mem_range_self _) hΦ.range_finite
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
  refine ⟨c, ?_⟩
  have h' : Φ (g ^ a) = Φ (g ^ (a + c + 1)) := h
  calc Φ g⁻¹ = Φ (g⁻¹ * (g ^ a)⁻¹) * Φ (g ^ a) := by rw [← map_mul, inv_mul_cancel_right]
    _ = Φ (g⁻¹ * (g ^ a)⁻¹) * Φ (g ^ (a + c + 1)) := by rw [h']
    _ = Φ g ^ c := by
      rw [← map_mul, ← map_pow]
      congr 1
      group

def submonoidPreimageSubgroup (Φ : G →* M) (hΦ : IsLocallyConstant Φ) (Z : Submonoid M) : Subgroup G where
  carrier := {g : G | Φ g ∈ Z}
  one_mem' := by
    change Φ 1 ∈ Z
    rw [map_one]; exact one_mem _
  mul_mem' := fun {a b} ha hb => by
    change Φ (a * b) ∈ Z
    rw [map_mul]; exact mul_mem ha hb
  inv_mem' := fun {g} hg => by
    obtain ⟨k, hk⟩ := exists_map_inv_eq_pow_of_isLocallyConstant Φ hΦ g
    change Φ g⁻¹ ∈ Z
    rw [hk]; exact pow_mem hg k

theorem isClosed_submonoidPreimageSubgroup (Φ : G →* M) (hΦ : IsLocallyConstant Φ) (Z : Submonoid M) :
    IsClosed (submonoidPreimageSubgroup Φ hΦ Z : Set G) :=
  ⟨hΦ (Z : Set M)ᶜ⟩

theorem exists_mem_submonoid_map_eq_of_mem_der {R : Type} [Monoid R] (Φ : G →* M) (hΦ : IsLocallyConstant Φ) (π : R →* M)
    (Γ : Submonoid R) (A : G) (E : Set G) (hE : ∀ e ∈ E, e = A ∨ ∃ u ∈ Γ, Φ e = π u)
    (hd : (Subgroup.closure E).topologicalClosure = ⊤)
    (hA : ∀ u ∈ Γ, ∃ v ∈ Γ, Φ A * π u = π v * Φ A) : ∀ g ∈ Der G, ∃ u ∈ Γ, Φ g = π u := by
  have hi : ∀ i : ℕ, ∀ u ∈ Γ, ∃ v ∈ Γ, Φ A ^ i * π u = π v * Φ A ^ i := by
    intro i
    induction i with
    | zero => intro u hu; exact ⟨u, hu, by simp⟩
    | succ i ih =>
      intro u hu
      obtain ⟨v, hv, e⟩ := hA u hu
      obtain ⟨v', hv', e'⟩ := ih v hv
      exact ⟨v', hv', by rw [pow_succ, mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩
  have hm : ∀ (i j : ℕ), ∀ u ∈ Γ, ∀ v ∈ Γ, ∃ w ∈ Γ,
      π u * Φ A ^ i * (π v * Φ A ^ j) = π w * Φ A ^ (i + j) := by
    intro i j u hu v hv
    obtain ⟨w, hw, e⟩ := hi i v hv
    refine ⟨u * w, mul_mem hu hw, ?_⟩
    rw [map_mul, pow_add, mul_assoc, ← mul_assoc (Φ A ^ i), e]
    simp only [mul_assoc]
  let Z1 : Submonoid M :=
    { carrier := {m : M | ∃ u ∈ Γ, ∃ i : ℕ, m = π u * Φ A ^ i}
      one_mem' := ⟨1, one_mem _, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨u, hu, i, rfl⟩ ⟨v, hv, j, rfl⟩
        obtain ⟨w, hw, e⟩ := hm i j u hu v hv
        exact ⟨w, hw, i + j, e⟩ }
  have h1 : ∀ g : G, ∃ u ∈ Γ, ∃ i : ℕ, Φ g = π u * Φ A ^ i := by
    have h0 : (Subgroup.closure E).topologicalClosure ≤ submonoidPreimageSubgroup Φ hΦ Z1 := by
      refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
        (isClosed_submonoidPreimageSubgroup Φ hΦ Z1)
      intro e he
      rcases hE e he with h | ⟨u, hu, h⟩
      · exact ⟨1, one_mem _, 1, by simp [h]⟩
      · exact ⟨u, hu, 0, by simp [h]⟩
    rw [hd] at h0
    exact fun g => h0 (Subgroup.mem_top g)
  have h2 : ∀ (g : G) (k : ℕ), ∀ w ∈ Γ, Φ g = π w * Φ A ^ k →
      g * (A ^ k)⁻¹ ∈ submonoidPreimageSubgroup Φ hΦ (Γ.map π) := by
    intro g k w hw e
    refine ⟨w, hw, ?_⟩
    rw [map_mul, e, ← map_pow, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have h3 : Der G ≤ submonoidPreimageSubgroup Φ hΦ (Γ.map π) := by
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 ?_)
      (isClosed_submonoidPreimageSubgroup Φ hΦ _)
    intro g _ h _
    obtain ⟨u, hu, i, eg⟩ := h1 g
    obtain ⟨v, hv, j, eh⟩ := h1 h
    obtain ⟨w, hw, e⟩ := hm i j u hu v hv
    obtain ⟨w', hw', e'⟩ := hm j i v hv u hu
    have a1 := h2 (g * h) (i + j) w hw (by rw [map_mul, eg, eh, e])
    have a2 := h2 (h * g) (i + j) w' hw' (by rw [map_mul, eg, eh, e', add_comm])
    have a3 := mul_mem a1 (inv_mem a2)
    have e3 : g * h * (A ^ (i + j))⁻¹ * (h * g * (A ^ (i + j))⁻¹)⁻¹ = g * h * g⁻¹ * h⁻¹ := by
      group
    rw [e3] at a3
    rw [commutatorElement_def]
    exact a3
  intro g hg
  obtain ⟨u, hu, e⟩ := h3 hg
  exact ⟨u, hu, e.symm⟩

theorem map_mem_der_of_continuous (φ : G →* G) (hφ : Continuous φ) : ∀ g ∈ Der G, φ g ∈ Der G := by
  have h : Der G ≤ (Der G).comap φ := by
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 ?_)
      ((Subgroup.isClosed_topologicalClosure _).preimage hφ)
    intro g _ h _
    rw [Subgroup.mem_comap, map_commutatorElement]
    exact Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  exact fun g hg => h hg

theorem conj_mem_der (x : G) : ∀ g ∈ Der G, x * g * x⁻¹ ∈ Der G := fun g hg =>
  (Subgroup.is_normal_topologicalClosure (commutator G)).conj_mem g hg x
end

theorem exists_freeMonoid_word_lift_eq_of_pow_eq_one {X : Type} (m : ℕ) (hm : 1 ≤ m) (c : FreeGroup X) : ∃ w : FreeMonoid X,
    ∀ (P : Type) [Group P] (ξ : X → P), (∀ i : X, ξ i ^ m = 1) →
      FreeMonoid.lift ξ w = FreeGroup.lift ξ c := by
  induction c using CompatibilityTheory.FreeGroup.induction_on with
  | C1 => exact ⟨1, fun P _ ξ _ => by rw [map_one, map_one]⟩
  | of x => exact ⟨FreeMonoid.of x, fun P _ ξ _ => by simp⟩
  | inv_of x _ =>
    refine ⟨FreeMonoid.of x ^ (m - 1), fun P _ ξ h => ?_⟩
    rw [map_pow, map_inv, FreeMonoid.lift_eval_of, FreeGroup.lift_apply_of]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel hm, h]
  | mul a b ha hb =>
    obtain ⟨v, hv⟩ := ha
    obtain ⟨w, hw⟩ := hb
    exact ⟨v * w, fun P _ ξ h => by rw [map_mul, map_mul, hv P ξ h, hw P ξ h]⟩

theorem map_freeGroup_lift₂ {X P Q : Type} [Group P] [Group Q] (f : P →* Q) (ξ : X → P)
    (c : FreeGroup X) : f (FreeGroup.lift ξ c) = FreeGroup.lift (fun i : X => f (ξ i)) c :=
  FreeGroup.lift_unique (f.comp (FreeGroup.lift ξ)) (fun x => by simp)

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
