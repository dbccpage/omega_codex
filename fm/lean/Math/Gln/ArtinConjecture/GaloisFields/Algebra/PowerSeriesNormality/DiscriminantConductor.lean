import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.TensorIntegrality

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.PowerSeriesExtensionFlat
open TensorProduct

theorem exists_algebraMap_eq_det_mul {S S' T : Type} [CommRing S] [CommRing S'] [IsDomain S'] [IsIntegrallyClosed S']
    [CommRing T] [Algebra S T] [Algebra S S'] [Module.Flat S S'] [Module.Finite S T]
    (hinj : Function.Injective (algebraMap S S'))
    {n : ℕ} (e : Fin n → T) (s0 : S) (C : T → Fin n → S) (m : Matrix (Fin n) (Fin n) S)
    (hs0 : s0 ≠ 0) (htf : ∀ t : T, s0 • t = 0 → t = 0)
    (hC : ∀ t, s0 • t = ∑ k, C t k • e k) (hli : ∀ a : Fin n → S, (∑ k, a k • e k) = 0 → a = 0)
    (hm : ∀ i j, s0 * m i j = ∑ l, C (e i * e j * e l) l)
    (y : FractionRing (T ⊗[S] S')) (hy : IsIntegral (T ⊗[S] S') y) :
    ∃ r : T ⊗[S] S', algebraMap (T ⊗[S] S') (FractionRing (T ⊗[S] S')) r =
      algebraMap (T ⊗[S] S') (FractionRing (T ⊗[S] S')) (algebraMap S (T ⊗[S] S') m.det) * y := by
  classical
  obtain ⟨hnzd, hind⟩ := bside_pre hinj e s0 C hs0 htf hC hli
  let K' := FractionRing S'
  let jB : T ⊗[S] S' →+* FractionRing (T ⊗[S] S') := algebraMap _ _
  have hjB : Function.Injective jB := IsLocalization.injective (FractionRing (T ⊗[S] S')) le_rfl
  let iS : S' →+* T ⊗[S] S' := Algebra.TensorProduct.includeRight.toRingHom
  have hiS : ∀ a, iS a = (1 : T) ⊗ₜ[S] a := fun a => rfl
  let ι' : K' →+* FractionRing (T ⊗[S] S') := IsLocalization.lift (M := nonZeroDivisors S') (S := K')
    (g := jB.comp iS) (fun s => IsLocalization.map_units (FractionRing (T ⊗[S] S'))
      (⟨iS s, hnzd s (nonZeroDivisors.ne_zero s.2)⟩ : nonZeroDivisors (T ⊗[S] S')))
  have hι' : ∀ a, ι' (algebraMap S' K' a) = jB (iS a) := fun a => IsLocalization.lift_eq _ _
  letI : Algebra K' (FractionRing (T ⊗[S] S')) := ι'.toAlgebra
  have hKR : ∀ x, algebraMap K' (FractionRing (T ⊗[S] S')) x = ι' x := fun x => rfl
  let ι0 : S →+* K' := (algebraMap S' K').comp (algebraMap S S')
  have hinjK : Function.Injective (algebraMap S' K') := IsFractionRing.injective S' K'
  have hι0s0 : ι0 s0 ≠ 0 := fun h0 => hs0 (hinj (hinjK (by rw [map_zero, map_zero]; exact h0)))
  let g : T →+* FractionRing (T ⊗[S] S') := jB.comp Algebra.TensorProduct.includeLeftRingHom
  have hg : ∀ t, g t = jB (t ⊗ₜ[S] (1 : S')) := fun t => rfl
  have hcompat : ∀ a : S, g (algebraMap S T a) = algebraMap K' (FractionRing (T ⊗[S] S')) (ι0 a) := by
    intro a
    rw [hg, hKR, RingHom.comp_apply, hι', hiS, tmul_alg]
  have hpure : ∀ (t : T) (a : S'), jB (t ⊗ₜ[S] a) = (algebraMap S' K' a) • g t := by
    intro t a
    rw [Algebra.smul_def, hKR, hι', hiS, hg, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have hlin : LinearIndependent K' (fun i => g (e i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    obtain ⟨⟨d, hd⟩, hdc⟩ := IsLocalization.exist_integer_multiples_of_finset (R := S')
      (nonZeroDivisors S') (Finset.univ.image c)
    have hex : ∀ i, ∃ a : S', algebraMap S' K' a = d • c i :=
      fun i => hdc _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    choose a ha using hex
    have h1 : jB (∑ k, e k ⊗ₜ[S] a k) = 0 := by
      rw [map_sum]
      simp only [hpure, ha, Algebra.smul_def d, mul_smul]
      rw [← Finset.smul_sum, hc, smul_zero]
    have h2 := hind a (hjB (by rw [h1, map_zero]))
    intro i
    have h3 := ha i
    rw [h2, Pi.zero_apply, map_zero, Algebra.smul_def] at h3
    have hd0 : algebraMap S' K' d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
    exact (mul_eq_zero.1 h3.symm).resolve_left hd0
  let V := Submodule.span K' (Set.range fun i => g (e i))
  have hgV : ∀ t, g t ∈ V := by
    intro t
    have h := congrArg g (hC t)
    rw [Algebra.smul_def, map_mul, hcompat, map_sum] at h
    have h1 : (ι0 s0) • g t ∈ V := by
      rw [Algebra.smul_def, h]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [Algebra.smul_def (C t k) (e k), map_mul, hcompat, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have h2 := Submodule.smul_mem V (ι0 s0)⁻¹ h1
    rwa [inv_smul_smul₀ hι0s0] at h2
  have hBV : ∀ b, jB b ∈ V := by
    intro b
    induction b using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact V.zero_mem
    | tmul t a => rw [hpure]; exact V.smul_mem _ (hgV t)
    | add x z hx hz => rw [map_add]; exact V.add_mem hx hz
  have hVmul : ∀ x ∈ V, ∀ z ∈ V, x * z ∈ V := by
    intro x hx z hz
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        rw [← map_mul]
        exact hgV _
      | zero => rw [mul_zero]; exact V.zero_mem
      | add z z' _ _ h h' => rw [mul_add]; exact V.add_mem h h'
      | smul c z _ h => rw [mul_smul_comm]; exact V.smul_mem c h
    | zero => rw [zero_mul]; exact V.zero_mem
    | add x x' _ _ h h' => rw [add_mul]; exact V.add_mem h h'
    | smul c x _ h => rw [smul_mul_assoc]; exact V.smul_mem c h
  have h1V : (1 : FractionRing (T ⊗[S] S')) ∈ V := by
    have := hBV 1
    rwa [map_one] at this
  have hunitV : ∀ u ∈ nonZeroDivisors (T ⊗[S] S'), ∃ v ∈ V, jB u * v = 1 := by
    intro u hu
    have hU : IsUnit (jB u) := IsLocalization.map_units (FractionRing (T ⊗[S] S')) ⟨u, hu⟩
    haveI : FiniteDimensional K' V := FiniteDimensional.span_of_finite K' (Set.finite_range _)
    let lu : V →ₗ[K'] V :=
      { toFun := fun v => ⟨jB u * v, hVmul _ (hBV u) _ v.2⟩
        map_add' := fun v w => by ext; simp [mul_add]
        map_smul' := fun c v => by ext; simp [mul_smul_comm] }
    have hinj' : Function.Injective lu := by
      intro v w hvw
      have := congrArg Subtype.val hvw
      exact Subtype.ext (hU.mul_left_cancel this)
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.1 hinj') ⟨1, h1V⟩
    exact ⟨v, v.2, congrArg Subtype.val hv⟩
  have hspan : ∀ r : FractionRing (T ⊗[S] S'), r ∈ V := by
    intro r
    obtain ⟨⟨b, u⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (T ⊗[S] S')) r
    obtain ⟨v, hv, huv⟩ := hunitV u u.2
    have : IsLocalization.mk' (FractionRing (T ⊗[S] S')) b u = jB b * v := by
      rw [IsLocalization.mk'_eq_iff_eq_mul]
      show jB b = jB b * v * jB u
      rw [mul_assoc, mul_comm v, huv, mul_one]
    show IsLocalization.mk' (FractionRing (T ⊗[S] S')) b u ∈ V
    rw [this]
    exact hVmul _ (hBV b) _ hv
  let bR : Module.Basis (Fin n) K' (FractionRing (T ⊗[S] S')) :=
    Module.Basis.mk hlin (fun r _ => hspan r)
  have hbR : ∀ i, bR i = g (e i) := fun i => Module.Basis.mk_apply _ _ _
  have htr : ∀ i j, Algebra.trace K' (FractionRing (T ⊗[S] S')) (g (e i) * g (e j)) = ι0 (m i j) := by
    intro i j
    rw [← map_mul, trace_formula bR g ι0 hcompat e hbR s0 hι0s0 C hC (e i * e j), ← hm, map_mul,
      mul_div_cancel_left₀ _ hι0s0]
  letI : Algebra S' (T ⊗[S] S') := Algebra.TensorProduct.rightAlgebra
  haveI : IsScalarTower S' K' (FractionRing (T ⊗[S] S')) := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply S' (T ⊗[S] S') (FractionRing (T ⊗[S] S')), hKR, hι']
    rfl
  haveI : Algebra.IsIntegral S' (T ⊗[S] S') := ⟨fun x => int_B x⟩
  have hyS : IsIntegral S' y := isIntegral_trans y hy
  have hw : ∀ j, ∃ w : S', algebraMap S' K' w = Algebra.trace K' _ (y * g (e j)) := by
    intro j
    have hgi : IsIntegral S' (g (e j)) := by
      rw [hg]
      exact (int_B (e j ⊗ₜ[S] (1 : S'))).algebraMap
    exact trace_integral bR _ (hyS.mul hgi)
  choose w hw using hw
  let c := bR.equivFun y
  have hyc : y = ∑ i, c i • g (e i) := by
    conv_lhs => rw [← bR.sum_equivFun y]
    simp only [hbR, c]
  have hv : ∀ j, Algebra.trace K' _ (y * g (e j)) = ∑ i, c i * ι0 (m i j) := by
    intro j
    rw [hyc, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, LinearMap.map_smul, htr, smul_eq_mul]
  let M : Matrix (Fin n) (Fin n) K' := ι0.mapMatrix m
  have hvec : Matrix.vecMul c M = fun j => algebraMap S' K' (w j) := by
    funext j
    rw [hw, hv]
    simp [Matrix.vecMul, dotProduct, M]
  have hdetc : M.det • c = Matrix.vecMul (Matrix.vecMul c M) M.adjugate := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  let z : Fin n → S' := fun i => ∑ j, w j * algebraMap S S' (m.adjugate j i)
  have hz : ∀ i, ι0 m.det * c i = algebraMap S' K' (z i) := by
    intro i
    have h1 := congrFun hdetc i
    rw [Pi.smul_apply, smul_eq_mul, hvec] at h1
    have hadj : M.adjugate = ι0.mapMatrix m.adjugate := (RingHom.map_adjugate ι0 m).symm
    rw [RingHom.map_det, h1, hadj]
    simp only [Matrix.vecMul, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, z, map_sum, map_mul]
    rfl
  refine ⟨∑ i, e i ⊗ₜ[S] z i, ?_⟩
  have hdet : jB (algebraMap S (T ⊗[S] S') m.det) = algebraMap K' _ (ι0 m.det) := by
    rw [Algebra.TensorProduct.algebraMap_apply, tmul_alg, hKR]
    exact (hι' _).symm
  show jB _ = jB _ * y
  rw [map_sum, hdet, ← Algebra.smul_def, hyc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hpure, smul_smul, hz i]

end ArtinGaloisProofs.PowerSeriesExtensionFlat
