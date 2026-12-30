import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.LinearAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange

variable {R : Type} [CommRing R] {k : Type} [Field k] (x : R →+* k)

def Small {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) : Prop :=
  f ∈ RingHom.ker x • (⊤ : Submodule R (M →ₗ[R] N))

instance instIsPrimeKerRingHom : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x
instance instIsDomainQuotientIdealKerRingHom : IsDomain (R ⧸ RingHom.ker x) := Ideal.Quotient.isDomain _

abbrev K0 : Type := FractionRing (R ⧸ RingHom.ker x)

def ι : R →+* K0 x := (algebraMap (R ⧸ RingHom.ker x) (K0 x)).comp (Ideal.Quotient.mk _)

theorem ι_eq_zero (a : R) : ι x a = 0 ↔ x a = 0 := by
  simp only [ι, RingHom.comp_apply]
  rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]

def fractionFieldMap {a b : ℕ} (f : (Fin a → R) →ₗ[R] (Fin b → R)) : (Fin a → K0 x) →ₗ[K0 x] (Fin b → K0 x) :=
  Matrix.toLin' ((LinearMap.toMatrix' f).map (ι x))

variable {x}

theorem fractionFieldMap_comp {a b c : ℕ} (g : (Fin b → R) →ₗ[R] (Fin c → R)) (f : (Fin a → R) →ₗ[R] (Fin b → R)) :
    fractionFieldMap x (g ∘ₗ f) = fractionFieldMap x g ∘ₗ fractionFieldMap x f := by
  simp only [fractionFieldMap, LinearMap.toMatrix'_comp, Matrix.map_mul, Matrix.toLin'_mul]

theorem fractionFieldMap_add {a b : ℕ} (f g : (Fin a → R) →ₗ[R] (Fin b → R)) : fractionFieldMap x (f + g) = fractionFieldMap x f + fractionFieldMap x g := by
  simp only [fractionFieldMap, map_add]; rw [Matrix.map_add _ (map_add (ι x)), map_add]

theorem fractionFieldMap_sub {a b : ℕ} (f g : (Fin a → R) →ₗ[R] (Fin b → R)) : fractionFieldMap x (f - g) = fractionFieldMap x f - fractionFieldMap x g := by
  simp only [fractionFieldMap, map_sub]; rw [Matrix.map_sub _ (map_sub (ι x)), map_sub]

theorem fractionFieldMap_smul {a b : ℕ} (r : R) (f : (Fin a → R) →ₗ[R] (Fin b → R)) : fractionFieldMap x (r • f) = ι x r • fractionFieldMap x f := by
  simp only [fractionFieldMap, map_smul]
  have e : (r • LinearMap.toMatrix' f).map (ι x) = ι x r • (LinearMap.toMatrix' f).map (ι x) := by
    ext i j; simp [Matrix.map_apply]
  rw [e, map_smul]

theorem fractionFieldMap_id {a : ℕ} : fractionFieldMap x (LinearMap.id : (Fin a → R) →ₗ[R] (Fin a → R)) = LinearMap.id := by
  simp only [fractionFieldMap, LinearMap.toMatrix'_id, Matrix.map_one _ (map_zero _) (map_one _), Matrix.toLin'_one]

theorem small_iff {a b : ℕ} (f : (Fin a → R) →ₗ[R] (Fin b → R)) : Small x f ↔ fractionFieldMap x f = 0 := by
  constructor
  · intro h
    refine Submodule.smul_induction_on h (fun m hm g _ => ?_) (fun g g' hg hg' => ?_)
    · rw [fractionFieldMap_smul, (ι_eq_zero x m).2 hm, zero_smul]
    · rw [fractionFieldMap_add, hg, hg', add_zero]
  · intro h
    have hM : ∀ i j, x (LinearMap.toMatrix' f i j) = 0 := by
      intro i j
      have := congrArg (fun g => LinearMap.toMatrix' g i j) h
      simp only [fractionFieldMap, LinearMap.toMatrix'_toLin', Matrix.map_apply, map_zero, Matrix.zero_apply] at this
      exact (ι_eq_zero x _).1 this
    have e : f = ∑ i, ∑ j, LinearMap.toMatrix' f i j • Matrix.toLin' (Matrix.single i j (1 : R)) := by
      conv_lhs => rw [← Matrix.toLin'_toMatrix' f, Matrix.matrix_eq_sum_single (LinearMap.toMatrix' f)]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem_smul ((RingHom.mem_ker).2 (hM i j)) Submodule.mem_top

theorem lift_mat {a b : ℕ} (b0 : R ⧸ RingHom.ker x) (M : Matrix (Fin b) (Fin a) (K0 x))
    (hM : ∀ i j, IsLocalization.IsInteger (R ⧸ RingHom.ker x) (b0 • M i j)) (β : R) (hβ : Ideal.Quotient.mk _ β = b0) :
    ∃ MR : Matrix (Fin b) (Fin a) R, MR.map (ι x) = ι x β • M := by
  choose q hq using hM
  choose l hl using fun i j => Ideal.Quotient.mk_surjective (q i j)
  refine ⟨Matrix.of fun i j => l i j, ?_⟩
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  show (algebraMap (R ⧸ RingHom.ker x) (K0 x)) (Ideal.Quotient.mk (RingHom.ker x) (l i j)) =
    (algebraMap (R ⧸ RingHom.ker x) (K0 x)) (Ideal.Quotient.mk (RingHom.ker x) β) * M i j
  rw [hl, hq, hβ, Algebra.smul_def]

theorem fractionFieldMap_toLin {a b : ℕ} (MR : Matrix (Fin b) (Fin a) R) : fractionFieldMap x (Matrix.toLin' MR) = Matrix.toLin' (MR.map (ι x)) := by
  simp only [fractionFieldMap, LinearMap.toMatrix'_toLin']

set_option maxHeartbeats 800000 in
theorem lift_factor {r r' r'' : ℕ} (G : (Fin r' → R) →ₗ[R] (Fin r → R)) (H : (Fin r → R) →ₗ[R] (Fin r'' → R))
    (N : (Fin r → R) →ₗ[R] (Fin r → R)) (c : R) (hc : x c ≠ 0) (M1 : (Fin r'' → R) →ₗ[R] (Fin r'' → R))
    (M2 : (Fin r' → R) →ₗ[R] (Fin r' → R)) (X0 : (Fin r → R) →ₗ[R] (Fin r' → R)) (Y0 : (Fin r'' → R) →ₗ[R] (Fin r → R))
    (hHG : Small x (H ∘ₗ G)) (hHN : Small x (H ∘ₗ N - M1 ∘ₗ H)) (hNG : Small x (N ∘ₗ G - G ∘ₗ M2))
    (hN2 : Small x (N ∘ₗ N - c • N - G ∘ₗ X0 - Y0 ∘ₗ H)) :
    ∃ (m : ℕ) (U : (Fin r → R) →ₗ[R] (Fin m → R)) (V : (Fin m → R) →ₗ[R] (Fin r → R)) (X : (Fin r → R) →ₗ[R] (Fin r' → R))
      (Y : (Fin r'' → R) →ₗ[R] (Fin r → R)) (l : R), x l ≠ 0 ∧ Small x (U ∘ₗ G) ∧ Small x (H ∘ₗ V) ∧
      Small x (U ∘ₗ N ∘ₗ V - (l * c) • LinearMap.id) ∧ Small x (c • (V ∘ₗ U) - l • N - G ∘ₗ X - Y ∘ₗ H) := by
  rw [small_iff, fractionFieldMap_comp] at hHG
  rw [small_iff, fractionFieldMap_sub, fractionFieldMap_comp, fractionFieldMap_comp, sub_eq_zero] at hHN
  rw [small_iff, fractionFieldMap_sub, fractionFieldMap_comp, fractionFieldMap_comp, sub_eq_zero] at hNG
  rw [small_iff, fractionFieldMap_sub, fractionFieldMap_sub, fractionFieldMap_sub, fractionFieldMap_comp, fractionFieldMap_comp, fractionFieldMap_comp, fractionFieldMap_smul] at hN2
  have hck : ι x c ≠ 0 := fun h => hc ((ι_eq_zero x c).1 h)
  obtain ⟨m, U', V', hUG, hHV, hUNV, hdec⟩ := exists_factor (fractionFieldMap x G) (fractionFieldMap x H) (fractionFieldMap x N) (ι x c) hck
    (fun v => by rw [← LinearMap.comp_apply, hHG]; rfl)
    (fun v hv => by rw [← LinearMap.comp_apply, hHN, LinearMap.comp_apply, hv, map_zero])
    (fun v => by rw [← LinearMap.comp_apply, hNG, LinearMap.comp_apply]; exact LinearMap.mem_range_self _ _)
    (fun v hv => by
      have := congrArg (fun g => g v) hN2
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.zero_apply, hv, map_zero,
        sub_zero, sub_eq_zero] at this
      rw [this]; exact LinearMap.mem_range_self _ _)
  obtain ⟨X', Y', hXY⟩ := exists_decomp (fractionFieldMap x G) (fractionFieldMap x H) (ι x c • (V' ∘ₗ U') - fractionFieldMap x N) fun v hv => by
    simpa [LinearMap.sub_apply, LinearMap.smul_apply] using hdec v hv
  let f : (Fin m × Fin r) ⊕ (Fin r × Fin m) ⊕ (Fin r' × Fin r) ⊕ (Fin r × Fin r'') → K0 x := fun s => match s with
    | .inl p => LinearMap.toMatrix' U' p.1 p.2
    | .inr (.inl p) => LinearMap.toMatrix' V' p.1 p.2
    | .inr (.inr (.inl p)) => LinearMap.toMatrix' X' p.1 p.2
    | .inr (.inr (.inr p)) => LinearMap.toMatrix' Y' p.1 p.2
  obtain ⟨⟨b0, hb0⟩, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (R ⧸ RingHom.ker x)) Finset.univ f
  obtain ⟨β, hβ⟩ := Ideal.Quotient.mk_surjective b0
  obtain ⟨UR, hUR⟩ := lift_mat b0 (LinearMap.toMatrix' U') (fun i j => hb (.inl (i, j)) (Finset.mem_univ _)) β hβ
  obtain ⟨VR, hVR⟩ := lift_mat b0 (LinearMap.toMatrix' V') (fun i j => hb (.inr (.inl (i, j))) (Finset.mem_univ _)) β hβ
  obtain ⟨XR, hXR⟩ := lift_mat b0 (LinearMap.toMatrix' X') (fun i j => hb (.inr (.inr (.inl (i, j)))) (Finset.mem_univ _)) β hβ
  obtain ⟨YR, hYR⟩ := lift_mat b0 (LinearMap.toMatrix' Y') (fun i j => hb (.inr (.inr (.inr (i, j)))) (Finset.mem_univ _)) β hβ
  have eU : fractionFieldMap x (Matrix.toLin' UR) = ι x β • U' := by rw [fractionFieldMap_toLin, hUR, map_smul, Matrix.toLin'_toMatrix']
  have eV : fractionFieldMap x (Matrix.toLin' VR) = ι x β • V' := by rw [fractionFieldMap_toLin, hVR, map_smul, Matrix.toLin'_toMatrix']
  have eX : fractionFieldMap x (Matrix.toLin' (β • XR)) = (ι x β * ι x β) • X' := by
    have : (β • XR).map (ι x) = ι x β • XR.map (ι x) := by ext; simp
    rw [fractionFieldMap_toLin, this, hXR, smul_smul, map_smul, Matrix.toLin'_toMatrix']
  have eY : fractionFieldMap x (Matrix.toLin' (β • YR)) = (ι x β * ι x β) • Y' := by
    have : (β • YR).map (ι x) = ι x β • YR.map (ι x) := by ext; simp
    rw [fractionFieldMap_toLin, this, hYR, smul_smul, map_smul, Matrix.toLin'_toMatrix']
  have hβ0 : x β ≠ 0 := by
    intro h
    have : b0 = 0 := by rw [← hβ, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]; exact h
    exact nonZeroDivisors.ne_zero hb0 this
  refine ⟨m, Matrix.toLin' UR, Matrix.toLin' VR, Matrix.toLin' (β • XR), Matrix.toLin' (β • YR), β * β, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hβ0 hβ0
  · rw [small_iff, fractionFieldMap_comp, eU, LinearMap.smul_comp, hUG, smul_zero]
  · rw [small_iff, fractionFieldMap_comp, eV, LinearMap.comp_smul, hHV, smul_zero]
  · rw [small_iff, fractionFieldMap_sub, fractionFieldMap_comp, fractionFieldMap_comp, fractionFieldMap_smul, fractionFieldMap_id, eU, eV]
    simp only [LinearMap.smul_comp, LinearMap.comp_smul]
    rw [hUNV, smul_smul, smul_smul, map_mul, map_mul, mul_assoc, sub_self]
  · rw [small_iff, fractionFieldMap_sub, fractionFieldMap_sub, fractionFieldMap_sub, fractionFieldMap_smul, fractionFieldMap_smul, fractionFieldMap_comp, fractionFieldMap_comp, fractionFieldMap_comp, eU, eV, eX, eY]
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, map_mul]
    have e0 := hXY
    rw [← sub_eq_zero] at e0
    have e1 : ι x c • ι x β • ι x β • (V' ∘ₗ U') = (ι x β * ι x β) • (ι x c • (V' ∘ₗ U')) := by
      rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
    rw [e1, ← smul_sub, ← smul_sub, ← smul_sub, sub_sub _ (fractionFieldMap x G ∘ₗ X'), e0, smul_zero]

end ArtinAllFieldsProofs.StageRingChange
