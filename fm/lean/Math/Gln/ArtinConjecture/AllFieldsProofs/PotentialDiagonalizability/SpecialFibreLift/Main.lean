import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.SpecialFibreLift.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EmbeddingComponentsPointLift
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem red_natCast_prime_mul {E : PadicCoeffField p} (ψ : SpecialFibreComponents E) (k : ℕ) : PadicHodge.red ψ ((p * k : ℕ) : IntegersTensorAinf E) = 0 := by
  rw [map_natCast]
  exact (CharP.cast_eq_zero_iff (Fl p) p (p * k)).2 (dvd_mul_right p k)

set_option maxHeartbeats 800000 in
theorem liftPt_of (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (hs : Splits B.𝒦 E) (X : DistinguishedElementData B.𝒦 E)
    (hX : X.u = B.x) {n N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (z : (X.sf n st).Tp X.S) (hz : (X.sf n st).Sol z)
    (hlift : ∀ b : SpecialFibreComponents E → Fl p, (∀ ψ, b ψ ∈ X.S) → ∃ r ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u, ∀ ψ, PadicHodge.red ψ r = b ψ)
    (hunit : ∀ r ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u, (∀ ψ, IsUnit (PadicHodge.red ψ r)) → ∃ r' ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u, r * r' = 1) :
    ∃ h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E), X.ExactPositionPoint st h ∧ X.red st h = z := by
  obtain ⟨A, hA⟩ := breuilKisinCoeffSubmodule_alg (E := E) B
  have hA' : ∀ r, r ∈ A ↔ r ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u := by rw [hX]; exact hA
  have hC := (PadicHodge.bas p).C
  have hB := PadicHodge.bdRPlusProperties_holds p
  obtain ⟨f, -⟩ := hB.alg
  obtain ⟨_, _, hξ⟩ := hB.dom
  let _inst : Algebra ℚ (BdRPlus p) := (f.comp (algebraMap ℚ _)).toAlgebra
  choose L hL1 hL2 using fun (i : Fin (N + 1)) (a b : Fin n) =>
    hlift (fun ψ => ((z ψ i).val a b : Fl p)) (fun ψ => ((z ψ i).val a b).2)
  have fin := Set.finite_iUnion fun σ : Sg E => line_exact PadicHodge.smithF (thD p) _ hξ hB.ker
    (fun i => cSp hC σ (tensorAinfToDeRham (X.ξ (st i).1))) (fun i => (st i).2) (fun i => Lies σ (st i).1)
    (fun i => component_xi_associated hB hC hs X σ _) (fun i => (Matrix.of (L i)).map ((cSp hC σ).comp tensorAinfToDeRham))
    (liftLam (lamOfK n st) σ) fun l => liftLam_card st σ l
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (Set.infinite_range_of_injective (f := fun k : ℕ => p * k)
    (mul_right_injective₀ (Fact.out : p.Prime).ne_zero)).exists_notMem_finite fin
  replace hk := fun σ => not_not.1 (mt (fun h => Set.mem_iUnion.2 ⟨σ, h⟩) hk)
  let L' : Fin (N + 1) → Matrix (Fin n) (Fin n) A := fun i =>
    Matrix.of fun a b => ⟨L i a b, (hA' _).2 (hL1 i a b)⟩
  let M' : Fin (N + 1) → Matrix (Fin n) (Fin n) A := fun i => Matrix.of fun a b =>
    L' i a b + ((p * k : ℕ) : A) * ((1 : Matrix (Fin n) (Fin n) A) a b - L' i a b)
  have hM : ∀ i a b, ((M' i a b : A) : IntegersTensorAinf E) =
      L i a b + ((p * k : ℕ) : IntegersTensorAinf E) * ((1 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) a b - L i a b) := by
    intro i a b
    show (((L' i a b + ((p * k : ℕ) : A) * ((1 : Matrix (Fin n) (Fin n) A) a b - L' i a b) : A)) : IntegersTensorAinf E) = _
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [L']
  have hred : ∀ ψ i a b, PadicHodge.red ψ ((M' i a b : A) : IntegersTensorAinf E) = ((z ψ i).val a b : Fl p) := by
    intro ψ i a b
    have h0 := red_natCast_prime_mul ψ k
    have h1 := hM i a b
    rw [h1, map_add, map_mul, h0, zero_mul, add_zero, hL2]
  have hdet : ∀ i, IsUnit (M' i).det := by
    intro i
    have hd : (((M' i).det : A) : IntegersTensorAinf E) ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u := (hA' _).1 (M' i).det.2
    obtain ⟨r', hr'1, hr'2⟩ := hunit _ hd fun ψ => by
      let φ : A →+* Fl p := (PadicHodge.red ψ).toRingHom.comp A.val.toRingHom
      have e1 : PadicHodge.red ψ (((M' i).det : A) : IntegersTensorAinf E) = φ (M' i).det := rfl
      have e2 : (M' i).map φ = (Matrix.GeneralLinearGroup.map X.S.subtype (z ψ i)).val := by
        ext a b
        exact hred ψ i a b
      rw [e1, RingHom.map_det, RingHom.mapMatrix_apply, e2]
      exact (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)
    exact ⟨Units.mkOfMulEqOne _ ⟨r', (hA' _).2 hr'1⟩ (Subtype.ext hr'2), rfl⟩
  let G : Fin (N + 1) → GL (Fin n) A := fun i => ((Matrix.isUnit_iff_isUnit_det _).2 (hdet i)).unit
  let g : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E) := fun i => Matrix.GeneralLinearGroup.map A.val.toRingHom (G i)
  have hg : ∀ i, (g i).val = (M' i).map (fun x => (x : IntegersTensorAinf E)) := fun i => by
    show A.val.toRingHom.mapMatrix (G i).val = _
    rw [IsUnit.unit_spec]
    rfl
  have hgi : ∀ i, (g i)⁻¹.val = ((G i)⁻¹).val.map (fun x => (x : IntegersTensorAinf E)) := fun i => by
    rw [← map_inv]
    rfl
  have hredg : ∀ ψ i, (z ψ i).val.map X.S.subtype = (g i).val.map (PadicHodge.red ψ) := by
    intro ψ i
    ext a b
    simp only [Matrix.map_apply, hg]
    exact (hred ψ i a b).symm
  have hR : X.red st g = z := by
    funext ψ i
    have hs := Classical.epsilon_spec
      (p := fun g' : GL (Fin n) X.S => g'.val.map X.S.subtype = (g i).val.map (PadicHodge.red ψ)) ⟨z ψ i, hredg ψ i⟩
    apply Units.ext
    exact Matrix.map_injective Subtype.val_injective (hs.trans (hredg ψ i).symm)
  have hEx : Exact (liftLam (lamOfK n st)) (AlgHom.id ℤ_[p] (OE E)) ((X.mat st g).map (algebraMap _ _)) := by
    refine exact_of_cS hC _ _ fun σ => ?_
    obtain ⟨H, H', e⟩ := hk σ
    refine ⟨H, H', Eq.trans ?_ e⟩
    rw [DistinguishedElementData.mat, tupleProduct_map]
    congr 1
    · funext i
      rw [hg]
      ext a b
      simp only [Matrix.map_apply, hM, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
        Matrix.of_apply, map_add, map_mul, map_natCast, map_sub, Matrix.one_apply,
        apply_ite ((cSp hC σ).comp tensorAinfToDeRham), map_one, map_zero]
    · funext i
      rw [partialDiagonal_map]
      rfl
  refine ⟨g, ⟨fun i a b => ⟨?_, ?_⟩, by rw [hR]; exact hz, hEx⟩, hR⟩
  · rw [hg, Matrix.map_apply]
    exact (hA' _).1 (Subtype.mem _)
  · rw [hgi, Matrix.map_apply]
    exact (hA' _).1 (Subtype.mem _)

end ArtinAllFieldsProofs.EmbeddingComponentsPointLift
