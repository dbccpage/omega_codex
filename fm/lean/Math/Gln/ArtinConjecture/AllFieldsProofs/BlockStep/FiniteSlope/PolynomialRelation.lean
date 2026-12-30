import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.TensorKernel
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PerfectComplexes.RieszProjector
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteSlopeHomology
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing HomologicalComplex


open Polynomial in
theorem rel {𝔒 : Type} [CommRing 𝔒] [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] [ArtinSoluble.CA.IsCNL 𝔒] {c : 𝔒} (hc : c ≠ 0) {C : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)} (perf : Perf c ((ArtinAllFields.OperatorCalculus.tens MvPowerSeries.constantCoeff).cx.obj C)) (z : End C) :
    ∃ P : Polynomial 𝔒, P.Monic ∧ ∀ k, ∃ ε : 𝔒, ε ≠ 0 ∧ ∀ 𝔟 : Ideal (DiscRing₂ 𝔒), DiscRing₂.I 𝔒 ≤ 𝔟 → ∀ v ∈ cyc C 𝔟 k,
      (MvPowerSeries.C ε : DiscRing₂ 𝔒) • ((Polynomial.aeval z (P.map (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)) : End C).f k).hom v ∈ boundary₂ C 𝔟 k := by
  classical
  obtain ⟨r, hr⟩ := perf
  set φ : DiscRing₂ 𝔒 →+* 𝔒 := MvPowerSeries.constantCoeff with hφdef
  set C0 := (ArtinAllFields.OperatorCalculus.tens φ).cx.obj C
  set z0 : End C0 := (ArtinAllFields.OperatorCalculus.tens φ).cx.map z
  have hQ : ∀ k, ∃ (Q : Polynomial 𝔒) (m : ℕ), Q.Monic ∧ ArtinAllFields.OperatorCalculus.RankAt (RingHom.id 𝔒) (c ^ m • aeval z0 Q : End C0) k 0 :=
    fun k => hr.integral z0 k
  choose Q m hQm hQr using hQ
  let P := ∏ k ∈ r.support, Q k
  refine ⟨P, monic_prod_of_monic _ _ (fun k _ => hQm k), fun k => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ArtinAllFields.OperatorCalculus.RankAt (RingHom.id 𝔒) (c ^ N • aeval z0 P : End C0) k 0 := by
    by_cases hk : k ∈ r.support
    · refine ⟨m k, ?_⟩
      obtain ⟨R, hR⟩ : Q k ∣ P := Finset.dvd_prod_of_mem _ hk
      have : (c ^ m k • aeval z0 P : End C0) = aeval z0 R ≫ (c ^ m k • aeval z0 (Q k)) := by
        rw [hR, map_mul, End.mul_def, Linear.comp_smul]
      rw [this]; exact (hQr k).precomp _
    · have h0 : r k = 0 := Finsupp.notMem_support_iff.1 hk
      obtain ⟨N, hN⟩ := hr k
      rw [h0] at hN
      refine ⟨N, ?_⟩
      have : (c ^ N • aeval z0 P : End C0) = aeval z0 P ≫ (c ^ N • 𝟙 C0) := by simp
      rw [this]; exact hN.precomp _
  obtain ⟨a, b, s, t, e⟩ := ArtinAllFields.EF.Sh.PerfectComplexOperators.rankAt_id hN
  have st : s ≫ t = 0 := by
    ext x
    have : (s.hom x) = 0 := Subsingleton.elim _ _
    simp [this]
  rw [st, add_zero] at e
  refine ⟨c ^ N, pow_ne_zero _ hc, fun 𝔟 h𝔟 v hv => ?_⟩
  letI := φ.toAlgebra
  have hsurj : Function.Surjective φ := fun x => ⟨MvPowerSeries.C x, by simp [hφdef]⟩
  let π : ∀ i, C.X i →ₗ[DiscRing₂ 𝔒] TensorProduct (DiscRing₂ 𝔒) 𝔒 (C.X i) := fun i => TensorProduct.mk (DiscRing₂ 𝔒) 𝔒 (C.X i) 1
  have πsurj (i) : Function.Surjective (π i) := TensorProduct.mk_surjective (DiscRing₂ 𝔒) (C.X i) 𝔒 hsurj
  have πd (i j) (x : C.X i) : (C0.d i j).hom (π i x) = π j ((C.d i j).hom x) := by
    simp only [π, C0, ArtinAllFields.OperatorCalculus.tens, Functor.mapHomologicalComplex_obj_d, TensorProduct.mk_apply]
    erw [ModuleCat.hom_ofHom, LinearMap.baseChange_tmul]
  have πmap (f : End C) (i) (x : C.X i) : (((ArtinAllFields.OperatorCalculus.tens φ).cx.map f).f i).hom (π i x) = π i ((f.f i).hom x) := by
    simp only [π, ArtinAllFields.OperatorCalculus.tens, Functor.mapHomologicalComplex_map_f, TensorProduct.mk_apply]
    erw [ModuleCat.hom_ofHom, LinearMap.baseChange_tmul]
  have πsmul (i) (a : DiscRing₂ 𝔒) (x : C.X i) : π i (a • x) = φ a • π i x := by
    simp only [π, TensorProduct.mk_apply, TensorProduct.tmul_smul]
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    congr 1
  have πker (i) (x : C.X i) (h : π i x = 0) : x ∈ DiscRing₂.I 𝔒 • (⊤ : Submodule (DiscRing₂ 𝔒) (C.X i)) := tmul_eq_zero φ hsurj x h
  have hP : (ArtinAllFields.OperatorCalculus.tens φ).cx.map (aeval z (P.map (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒))) = aeval z0 P := by
    have := (ArtinAllFields.OperatorCalculus.Coeff.lift (ArtinAllFields.OperatorCalculus.tens φ) C).map_aeval z (P.map (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒))
    simp only [ArtinAllFields.OperatorCalculus.Lift.map, ArtinAllFields.OperatorCalculus.Coeff.lift] at this
    simpa [Polynomial.map_map, hφdef] using this
  set X := ((aeval z (P.map (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)) : End C).f k).hom v with hX
  have e' : ∀ u : C0.X k, ((c ^ N • aeval z0 P : End C0).f k).hom u =
      (C0.d (k - 1) k).hom (a.hom u) + b.hom ((C0.d k (k + 1)).hom u) := fun u => by rw [e]; rfl
  have h1 : ((c ^ N • aeval z0 P : End C0).f k).hom (π k v) = π k ((MvPowerSeries.C (c ^ N) : DiscRing₂ 𝔒) • X) := by
    rw [πsmul, hX, ← πmap, hP]
    simp only [hφdef, MvPowerSeries.constantCoeff_C]
    rfl
  obtain ⟨y, hy⟩ := πsurj (k - 1) (a.hom (π k v))
  have claim : ∀ w ∈ 𝔟 • (⊤ : Submodule (DiscRing₂ 𝔒) (C.X (k + 1))), ∃ x ∈ 𝔟 • (⊤ : Submodule (DiscRing₂ 𝔒) (C.X k)),
      π k x = b.hom (π (k + 1) w) := by
    intro w hw
    refine Submodule.smul_induction_on (p := fun w => ∃ x ∈ 𝔟 • (⊤ : Submodule (DiscRing₂ 𝔒) (C.X k)),
      π k x = b.hom (π (k + 1) w)) hw ?_ ?_
    · intro β hβ w _
      obtain ⟨w', hw'⟩ := πsurj k (b.hom (π (k + 1) w))
      refine ⟨MvPowerSeries.C (φ β) • w', Submodule.smul_mem_smul ?_ trivial, ?_⟩
      · have : (MvPowerSeries.C (φ β) : DiscRing₂ 𝔒) = β - (β - MvPowerSeries.C (φ β)) := by ring
        rw [this]
        exact sub_mem hβ (h𝔟 (by simp [DiscRing₂.I, RingHom.mem_ker, hφdef]))
      · have hφβ : φ (MvPowerSeries.C (φ β)) = φ β := by simp [hφdef]
        rw [πsmul, hw', πsmul, hφβ]
        exact (LinearMap.map_smul b.hom _ _).symm
    · intro w₁ w₂ ih₁ ih₂
      obtain ⟨x₁, h₁, e₁⟩ := ih₁
      obtain ⟨x₂, h₂, e₂⟩ := ih₂
      refine ⟨x₁ + x₂, add_mem h₁ h₂, ?_⟩
      rw [map_add, map_add, e₁, e₂]
      exact (LinearMap.map_add b.hom _ _).symm
  obtain ⟨x, hx, hxe⟩ := claim _ hv
  have t1 : π k ((C.d (k - 1) k).hom y) = (C0.d (k - 1) k).hom (a.hom (π k v)) := (πd (k - 1) k y).symm.trans (congrArg _ hy)
  have t2 : π k x = b.hom ((C0.d k (k + 1)).hom (π k v)) := hxe.trans (congrArg b.hom (πd k (k + 1) v).symm)
  have h2 : π k ((MvPowerSeries.C (c ^ N) : DiscRing₂ 𝔒) • X - (C.d (k - 1) k).hom y - x) = 0 := by
    rw [map_sub, map_sub, ← h1, t1, t2]
    exact (sub_sub _ _ _).trans (sub_eq_zero.2 (e' (π k v)))
  have h3 := πker k _ h2
  have h4 : (MvPowerSeries.C (c ^ N) : DiscRing₂ 𝔒) • X =
      (C.d (k - 1) k).hom y + (x + ((MvPowerSeries.C (c ^ N) : DiscRing₂ 𝔒) • X - (C.d (k - 1) k).hom y - x)) := by abel
  rw [h4]
  exact Submodule.add_mem_sup ⟨y, rfl⟩ (add_mem hx (Submodule.smul_mono_left h𝔟 h3))


end ArtinAllFieldsProofs.FiniteSlopeHomology
