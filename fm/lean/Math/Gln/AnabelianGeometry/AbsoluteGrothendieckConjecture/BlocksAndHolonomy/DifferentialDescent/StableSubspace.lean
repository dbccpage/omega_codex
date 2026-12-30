import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialDescent.Restriction

namespace AbsoluteGrothendieck.HolonomyTower.Desc
open AbsoluteGrothendieck.HolonomyTower
noncomputable section
variable {k : Type} [Field k] {E : k → k} {Γ : Type} [Group Γ] {τ : Γ → (k ≃+* k)}

theorem exists_fixed_matrix_of_fixed_frame (hE : Der E) (hc : ∀ γ, Comm E (τ γ)) {R n : ℕ} (B : Matrix (Fin R) (Fin R) k)
    (hB : ∀ γ i j, τ γ (B i j) = B i j) (U : Submodule k (Fin R → k))
    (f : (Fin R → k) →ₗ[k] (Fin n → k)) (s : (Fin n → k) →ₗ[k] (Fin R → k))
    (hf : ∀ γ v, f (vectorMap (τ γ) v) = vectorMap (τ γ) (f v))
    (hs : ∀ γ x, s (vectorMap (τ γ) x) = vectorMap (τ γ) (s x))
    (hsU : ∀ x, s x ∈ U) (hfs : ∀ x, f (s x) = x)
    (hk : ∀ v ∈ U, f v = 0 → f (nb E B v) = 0) :
    ∃ M : Matrix (Fin n) (Fin n) k, (∀ γ i j, τ γ (M i j) = M i j) ∧
      ∀ v ∈ U, f (nb E B v) = nb E M (f v) := by
  let L : (Fin n → k) →ₗ[k] (Fin n → k) :=
    { toFun := fun x => f (nb E B (s x)) - fun i => E (x i)
      map_add' := fun x y => by
        funext i
        simp only [map_add, connection_add hE, Pi.sub_apply, Pi.add_apply, hE.1]
        ring
      map_smul' := fun a x => by
        funext i
        simp only [map_smul, map_add, connection_smul hE, hfs, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, hE.2, RingHom.id_apply]
        ring }
  have hL : ∀ x, L x = f (nb E B (s x)) - fun i => E (x i) := fun _ => rfl
  have hLt : ∀ γ x, L (vectorMap (τ γ) x) = vectorMap (τ γ) (L x) := by
    intro γ x
    rw [hL, hL, hs, connection_vectorMap (hc γ) (hB γ), hf, vectorMap_sub]
    congr 1
    funext i
    simp only [vectorMap_apply, hc γ (x i)]
  refine ⟨LinearMap.toMatrix' L, ?_, ?_⟩
  · intro γ i j
    rw [LinearMap.toMatrix'_apply]
    have h := congrFun (hLt γ (Pi.single j 1)) i
    rw [vectorMap_single_one] at h
    exact h.symm
  · intro v hv
    have h1 : v - s (f v) ∈ U := U.sub_mem hv (hsU _)
    have h2 : f (v - s (f v)) = 0 := by rw [map_sub, hfs, sub_self]
    have h3 := hk _ h1 h2
    rw [connection_sub hE, map_sub, sub_eq_zero] at h3
    rw [h3]
    funext i
    simp only [nb, LinearMap.toMatrix'_mulVec, hL, Pi.sub_apply]
    ring

variable {R : ℕ}

def graphSection₂ (W : Submodule k (Fin R → k)) {n : ℕ} (e : Fin n → Fin R) (h : Function.Bijective (coordinateRestriction W e)) :
    (Fin n → k) →ₗ[k] (Fin R → k) := W.subtype.comp (LinearEquiv.ofBijective (coordinateRestriction W e) h).symm.toLinearMap

theorem graphSection_mem (W : Submodule k (Fin R → k)) {n : ℕ} (e : Fin n → Fin R)
    (h : Function.Bijective (coordinateRestriction W e)) (x : Fin n → k) : graphSection₂ W e h x ∈ W := Subtype.property _

theorem funLeft_graphSection (W : Submodule k (Fin R → k)) {n : ℕ} (e : Fin n → Fin R)
    (h : Function.Bijective (coordinateRestriction W e)) (x : Fin n → k) : LinearMap.funLeft k k e (graphSection₂ W e h x) = x :=
  (LinearEquiv.ofBijective (coordinateRestriction W e) h).apply_symm_apply x

theorem eq_of_funLeft_eq_of_bijective_restriction (W : Submodule k (Fin R → k)) {n : ℕ} (e : Fin n → Fin R)
    (h : Function.Bijective (coordinateRestriction W e)) {v w : Fin R → k} (hv : v ∈ W) (hw : w ∈ W)
    (hvw : LinearMap.funLeft k k e v = LinearMap.funLeft k k e w) : v = w := by
  have h1 : (⟨v, hv⟩ : W) = ⟨w, hw⟩ := h.1 hvw
  exact congrArg Subtype.val h1

theorem graphSection_funLeft (W : Submodule k (Fin R → k)) {n : ℕ} (e : Fin n → Fin R)
    (h : Function.Bijective (coordinateRestriction W e)) {v : Fin R → k} (hv : v ∈ W) :
    graphSection₂ W e h (LinearMap.funLeft k k e v) = v :=
  eq_of_funLeft_eq_of_bijective_restriction W e h (graphSection_mem W e h _) hv (funLeft_graphSection W e h _)

theorem funLeft_vectorMap (σ : k ≃+* k) {n : ℕ} (e : Fin n → Fin R) (v : Fin R → k) :
    LinearMap.funLeft k k e (vectorMap σ v) = vectorMap σ (LinearMap.funLeft k k e v) := rfl

theorem section_vectorMap (W : Submodule k (Fin R → k)) (hG : isGroupStableSubspace τ W) {n : ℕ} (e : Fin n → Fin R)
    (h : Function.Bijective (coordinateRestriction W e)) (γ : Γ) (x : Fin n → k) :
    graphSection₂ W e h (vectorMap (τ γ) x) = vectorMap (τ γ) (graphSection₂ W e h x) := by
  apply eq_of_funLeft_eq_of_bijective_restriction W e h (graphSection_mem W e h _) (hG γ _ (graphSection_mem W e h _))
  rw [funLeft_graphSection, funLeft_vectorMap, funLeft_graphSection]

theorem exists_fixed_matrix_of_stable_subspace (hE : Der E) (hc : ∀ γ, Comm E (τ γ)) (B : Matrix (Fin R) (Fin R) k)
    (hB : ∀ γ i j, τ γ (B i j) = B i j) (W : Submodule k (Fin R → k)) (hG : isGroupStableSubspace τ W) (hW : W ≠ ⊤) :
    ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) k) (f : (Fin R → k) →ₗ[k] (Fin n → k)), n < R ∧
      (∀ γ i j, τ γ (M i j) = M i j) ∧ (∀ v ∈ W, f v = 0 → v = 0) ∧
      ∀ v ∈ W, f (nb E B v) = nb E M (f v) := by
  obtain ⟨n, e, -, h⟩ := exists_bijective_coordinateRestriction W _ (le_finrank_of_surjective_coordinateRestriction W)
  have hn : n < R := by
    have h1 := Submodule.finrank_lt hW
    rw [finrank_eq_of_bijective_coordinateRestriction W n e h] at h1
    simpa using h1
  have hz : ∀ v ∈ W, LinearMap.funLeft k k e v = 0 → v = 0 := fun v hv h0 =>
    eq_of_funLeft_eq_of_bijective_restriction W e h hv W.zero_mem (by rw [h0, map_zero])
  obtain ⟨M, hM, hM'⟩ := exists_fixed_matrix_of_fixed_frame hE hc B hB W (LinearMap.funLeft k k e) (graphSection₂ W e h)
    (fun γ v => funLeft_vectorMap _ e v) (section_vectorMap W hG e h) (graphSection_mem W e h) (funLeft_graphSection W e h)
    (fun v hv h0 => by rw [hz v hv h0, connection_zero hE, map_zero])
  exact ⟨n, M, _, hn, hM, hz, hM'⟩

end
end AbsoluteGrothendieck.HolonomyTower.Desc
