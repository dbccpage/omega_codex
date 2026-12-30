import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DrinfeldLemma.ConjugatePoints
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DrinfeldLemma.FixedElements
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LocalSystems.Restriction
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterIndependence.FrobeniusElements
import Gln.AnabelianGeometry.Foundations.FreeProPGroup.IntegralExtensionHomomorphism
noncomputable section
open Classical MvPolynomial TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RigD
open SpecializationOpenStabilizer
theorem ext_ind {R C Ω σ : Type} [CommRing R] [CommRing C] [IsDomain C] [CommRing Ω] [Algebra R C] [Algebra.IsAlgebraic R C] (c : C →+* Ω) (s : σ → Ω)
    (h : Function.Injective (eval₂Hom (c.comp (algebraMap R C)) s)) : Function.Injective (eval₂Hom c s) := by
  let := c.toAlgebra
  let := (c.comp (algebraMap R C)).toAlgebra
  have : IsScalarTower R C Ω := .of_algebraMap_eq' rfl
  exact AlgebraicIndependent.extendScalars (R := R) (x := s) C h
theorem icm (C : Type) [CommRing C] [IsDomain C] [IsIntegrallyClosed C] (n : ℕ) : IsIntegrallyClosed (MvPolynomial (Fin n) C) := by
  induction n with
  | zero => exact .of_equiv (isEmptyRingEquiv C (Fin 0)).symm
  | succ n ih => exact .of_equiv (finSuccEquiv C n).symm.toRingEquiv
theorem exists_ne_zero_dvd_map_of_isIntegral {R S : Type} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S] (f : R →+* S) (hf : f.IsIntegral) (c : S) (hc : c ≠ 0) : ∃ r, r ≠ 0 ∧ c ∣ f r := by
  let := f.toAlgebra
  exact (IsIntegral.isAlgebraic (R := R) (hf c)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hc)
theorem bijective_of_fixes_integral_subring {R S K : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Field K] [Algebra S K] [IsFractionRing S K] (j : R →+* S) (j1 : Function.Injective j) (j2 : j.IsIntegral)
    (β : K →+* K) (h : ∀ r, β (algebraMap S K (j r)) = algebraMap S K (j r)) : Function.Bijective β := by
  let := j.toAlgebra
  let := ((algebraMap S K).comp j).toAlgebra
  have : IsScalarTower R S K := .of_algebraMap_eq' rfl
  have : Algebra.IsIntegral R S := ⟨j2⟩
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective _ _).2 ((IsFractionRing.injective S K).comp j1)
  have := IsLocalization.isAlgebraic K (nonZeroDivisors S)
  have := Algebra.IsAlgebraic.trans R S K
  exact Algebra.IsAlgebraic.algHom_bijective (K := R) ⟨β, h⟩
theorem exists_ringEquiv_lift_conj_hom {R S K F : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Field K] [IsAlgClosed K] [Algebra S K] [IsFractionRing S K]
    [Field F] (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p] (j : R →+* S) (j1 : Function.Injective j) (j2 : j.IsIntegral) (i : R ≃+* R) (χ χ' : S →+* F)
    (h : ∀ r, χ (j (i r)) = χ' (j r)) : ∃ g : K ≃+* K, (∀ r, g (algebraMap S K (j r)) = algebraMap S K (j (i r))) ∧ ∀ u v : S, g (algebraMap S K u) = algebraMap S K v → χ v = χ' u := by
  let := j.toAlgebra
  let := ((algebraMap S K).comp j).toAlgebra
  have : IsScalarTower R S K := .of_algebraMap_eq' rfl
  have : Algebra.IsIntegral R S := ⟨j2⟩
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective _ _).2 ((IsFractionRing.injective S K).comp j1)
  have := IsLocalization.isAlgebraic K (nonZeroDivisors S)
  have := Algebra.IsAlgebraic.trans R S K
  have : IsIntegralClosure S R K := .of_isIntegrallyClosed S R K
  let w := IsIntegralClosure.equiv R S K (integralClosure R K)
  obtain ⟨g, g1, g2⟩ := RigA.conj p i (χ.comp w.symm.toRingEquiv.toRingHom) (χ'.comp w.symm.toRingEquiv.toRingHom) fun r =>
    (congrArg χ (w.symm.commutes _)).trans ((h r).trans (congrArg χ' (w.symm.commutes _)).symm)
  have hw : ∀ u, (w u).1 = algebraMap S K u := IsIntegralClosure.algebraMap_equiv R S K (integralClosure R K)
  exact ⟨g, g1, fun u v e => by simpa using g2 (w u) (w v) (by rw [hw, hw, e])⟩
theorem exists_extension_comp_eq_of_isIntegral {R S K : Type} [CommRing R] [CommRing S] [Field K] [IsAlgClosed K] (j : R →+* S) (j1 : Function.Injective j) (j2 : j.IsIntegral) (φ : R →+* K) :
    ∃ ψ : S →+* K, ψ.comp j = φ := by
  let := j.toAlgebra
  have : Algebra.IsIntegral R S := ⟨j2⟩
  exact U.SpecExtA.SpecExtA_extend φ (((RingHom.injective_iff_ker_eq_bot _).1 j1).le.trans bot_le)
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} {A B D : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
  [CommRing D] [IsDomain D] [Algebra ka D]
def IsTensorProductOfAlgHoms (fA : A →ₐ[ka] D) (fB : B →ₐ[ka] D) : Prop := Function.Bijective (Algebra.TensorProduct.productMap fA fB)
def ExtendsAlgHomToClosure (f : A →ₐ[ka] D) (e : FractionFieldClosure A →+* FractionFieldClosure D) : Prop := ∀ x, e (algebraMap A _ x) = algebraMap D _ (f x)
variable {fA : A →ₐ[ka] D} {fB : B →ₐ[ka] D} {eA : FractionFieldClosure A →+* FractionFieldClosure D} {eB : FractionFieldClosure B →+* FractionFieldClosure D}
omit [IsDomain A] [IsDomain B] [IsDomain D] in
theorem IsTensorProductOfAlgHoms.symm (h : IsTensorProductOfAlgHoms fA fB) : IsTensorProductOfAlgHoms fB fA := by
  have : Algebra.TensorProduct.productMap fB fA = (Algebra.TensorProduct.productMap fA fB).comp (Algebra.TensorProduct.comm ka B A).toAlgHom := by
    ext <;> simp
  rw [IsTensorProductOfAlgHoms, this]; exact h.comp (Algebra.TensorProduct.comm ka B A).bijective
omit [IsDomain A] [IsDomain B] [IsDomain D] in
theorem IsTensorProductOfAlgHoms.ind (h : IsTensorProductOfAlgHoms fA fB) (T : Subring D) (h1 : ∀ x, fA x ∈ T) (h2 : ∀ x, fB x ∈ T) (d : D) : d ∈ T := by
  obtain ⟨u, rfl⟩ := h.2 d
  induction u with
  | zero => simp
  | tmul x y => exact mul_mem (h1 x) (h2 y)
  | add x y a b => rw [map_add]; exact add_mem a b
omit [IsDomain A] [IsDomain B] [IsDomain D] in
theorem IsTensorProductOfAlgHoms.inj (h : IsTensorProductOfAlgHoms fA fB) {σ : Type} (ν : MvPolynomial σ ka →ₐ[ka] B) (hν : Function.Injective ν) :
    Function.Injective (eval₂Hom (fA : A →+* D) fun i => fB (ν (X i))) := by
  have : (eval₂Hom (fA : A →+* D) fun i => fB (ν (X i))) = ((Algebra.TensorProduct.productMap fA fB).comp (Algebra.TensorProduct.map (AlgHom.id ka A) ν)).toRingHom.comp
      (algebraTensorAlgEquiv ka A).symm.toRingEquiv.toRingHom := by
    refine ringHom_ext (fun a => ?_) fun i => by simp
    have : (algebraTensorAlgEquiv (σ := σ) ka A).symm (C a) = a ⊗ₜ 1 := (algebraTensorAlgEquiv (σ := σ) ka A).symm.commutes a
    simp [this]
  rw [this]
  exact (h.1.comp (Module.Flat.lTensor_preserves_injective_linearMap (M := A) ν.toLinearMap hν)).comp (algebraTensorAlgEquiv ka A).symm.injective
omit [IsDomain A] [IsDomain B] [IsDomain D] in
theorem ev_comp {σ : Type} (ν : MvPolynomial σ ka →ₐ[ka] B) :
    (eval₂Hom (fA : A →+* D) fun i => fB (ν (X i))).comp (map (algebraMap ka A)) = (fB : B →+* D).comp ν :=
  ringHom_ext (fun a => by simp [← algebraMap_eq]) fun i => by simp
omit [IsDomain A] [IsDomain B] [IsDomain D] in
theorem IsTensorProductOfAlgHoms.int (h : IsTensorProductOfAlgHoms fA fB) {σ : Type} (ν : MvPolynomial σ ka →ₐ[ka] B) (hν : ν.IsIntegral) : (eval₂Hom (fA : A →+* D) fun i => fB (ν (X i))).IsIntegral := by
  let := (eval₂Hom (fA : A →+* D) fun i => fB (ν (X i))).toAlgebra
  let := ν.toRingHom.toAlgebra
  refine h.ind (integralClosure (MvPolynomial σ A) D).toSubring (fun x => ?_) fun x => IsIntegral.map_of_comp_eq _ (fB : B →+* D) (ev_comp ν) (hν x)
  have : fA x = algebraMap (MvPolynomial σ A) D (C x) := (eval₂Hom_C _ _ _).symm
  rw [this]; exact isIntegral_algebraMap
def ExtendsAlgHomToClosure.t (h : ExtendsAlgHomToClosure fA eA) : Ab A →+* Ab D := (eA.comp (Ab A).val.toRingHom).codRestrict (Ab D) fun x =>
  IsIntegral.map_of_comp_eq (fA : A →+* D) eA (RingHom.ext fun a => (h a).symm) x.2
theorem ExtendsAlgHomToClosure.t_alg (h : ExtendsAlgHomToClosure fA eA) (x : A) : h.t (algebraMap A _ x) = algebraMap D _ (fA x) := Subtype.ext (h x)
theorem fr : IsFractionRing (Ab A) (FractionFieldClosure A) := by
  have := isAlgebraic_fractionField_closure (A := A)
  exact integralClosure.isFractionRing_of_algebraic fun x h => inj (h.trans (map_zero _).symm)
def ab (g : FractionFieldGaloisGroup A) : Ab A ≃+* Ab A := ((g.restrictScalars A).mapIntegralClosure).toRingEquiv
omit [IsDomain A] in
theorem geo_fix [Finite ka] [Algebra.IsAlgebraic ka kb] (ι : kb →+* FractionFieldClosure B) {τ : FractionFieldGaloisGroup B} (h : Geo τ) (c : kb) : τ (ι c) = ι c := by
  by_cases hc : c = 0
  · simp [hc]
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ka) c)
  have : Finite (IntermediateField.adjoin ka {c}) := Module.finite_of_finite ka
  have := (Units.coeHom _).isOfFinOrder (isOfFinOrder_of_finite (Units.mk0 (IntermediateField.AdjoinSimple.gen ka c) fun e => hc (congrArg Subtype.val e)))
  exact h _ ((ι.comp (algebraMap (IntermediateField.adjoin ka {c}) kb)).toMonoidHom.isOfFinOrder this)

theorem lift (hb : Base ka kb l) (h : IsTensorProductOfAlgHoms fA fB) (hA : ExtendsAlgHomToClosure fA eA) (hB : ExtendsAlgHomToClosure fB eB) [Algebra.FiniteType ka B] (d : D) (hd : d ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ (x : A →ₐ[ka] kb) (ph : Ab A →+* kb), (∀ u, ph (algebraMap A _ u) = x u) → ∃ (χ : Ab D →+* FractionFieldClosure B) (ι : kb →+* FractionFieldClosure B),
      (∀ u, χ (hA.t u) = ι (ph u)) ∧ (∀ u, χ (hB.t u) = u) ∧ (x a ≠ 0 → χ (algebraMap D _ d) ≠ 0) ∧
      ∀ (i : FractionFieldGaloisGroup A) (τ : FractionFieldGaloisGroup B), (∀ u, ph (ab i u) = ph u) → Geo τ → ∃ g : FractionFieldGaloisGroup D, (∀ u, g (eA u) = eA (i u)) ∧ (∀ u, g (eB u) = eB (τ u)) ∧ ∀ u, χ (ab g u) = τ (χ u) := by
  obtain ⟨h1, h2, -⟩ := hb
  have := h2.isAlgebraic
  obtain ⟨p, _⟩ := CharP.exists ka
  have : Fact p.Prime := ⟨CharP.char_is_prime ka p⟩
  have : CharP (FractionFieldClosure B) p := charP_of_injective_algebraMap (algebraMap ka _).injective p
  have : CharP (FractionFieldClosure D) p := charP_of_injective_algebraMap (algebraMap ka _).injective p
  obtain ⟨n, ν, ν1, ν2⟩ := exists_integral_inj_algHom_of_fg ka B
  obtain ⟨μ, μ0, hμ⟩ := exists_ne_zero_dvd_map_of_isIntegral _ (h.int ν ν2) d hd
  obtain ⟨α, hα⟩ := exists_coeff_ne_zero μ0
  refine ⟨_, hα, fun x ph hph => ?_⟩
  let j : MvPolynomial (Fin n) (Ab A) →+* Ab D := eval₂Hom hA.t fun i => algebraMap D _ (fB (ν (X i)))
  have j0 : j.comp (map (algebraMap A _)) = (algebraMap D _).comp (eval₂Hom (fA : A →+* D) fun i => fB (ν (X i))) :=
    ringHom_ext (fun a => by simp [j, hA.t_alg]) fun i => by simp [j]
  have iD : Function.Injective (algebraMap D (Ab D)) := fun a b e => inj (congrArg Subtype.val e)
  have j1 : Function.Injective j := ext_ind (R := A) _ _ (by
    have := iD.comp (h.inj ν ν1)
    rwa [← RingHom.coe_comp, comp_eval₂Hom, ← RingHom.ext (f := hA.t.comp (algebraMap A _)) (g := (algebraMap D _).comp (fA : A →+* D)) hA.t_alg] at this)
  have j2 : j.IsIntegral := .tower_top (MvPolynomial.map (algebraMap A _)) j (j0 ▸ (h.int ν ν2).trans _ _ Algebra.IsIntegral.isIntegral)
  let ι0 : kb →ₐ[ka] FractionFieldClosure B := IsAlgClosed.lift
  obtain ⟨χ0, hχ⟩ := exists_extension_comp_eq_of_isIntegral j j1 j2 (eval₂Hom (ι0.toRingHom.comp ph) fun i => algebraMap B (FractionFieldClosure B) (ν (X i)))
  have c1 : ∀ u, χ0 (hA.t u) = ι0 (ph u) := fun u => by simpa [j] using DFunLike.congr_fun hχ (C u)
  have c2 : ∀ i, χ0 (algebraMap D _ (fB (ν (X i)))) = algebraMap B _ (ν (X i)) := fun i => by simpa [j] using DFunLike.congr_fun hχ (X i)
  have c3 : (χ0.comp hB.t).comp ((algebraMap B _).comp ν.toRingHom) = (algebraMap B _).comp ν.toRingHom := ringHom_ext (fun c => by
    have := c1 (algebraMap A _ (algebraMap ka A c))
    rw [hA.t_alg, hph, fA.commutes, x.commutes, ι0.commutes] at this
    simp [hB.t_alg, ← algebraMap_eq, this, ← IsScalarTower.algebraMap_apply ka B (FractionFieldClosure B)]) fun i => by simp [hB.t_alg, c2]
  have iν : Function.Injective ((algebraMap B (FractionFieldClosure B)).comp ν.toRingHom) := inj.comp ν1
  have ν3 : ((algebraMap B (Ab B)).comp ν.toRingHom).IsIntegral := ν2.trans _ _ Algebra.IsIntegral.isIntegral
  have c4 : Function.Injective (χ0.comp hB.t) := (injective_iff_map_eq_zero _).2 fun c hc => by
    by_contra c0
    obtain ⟨r, r0, w, hw⟩ := exists_ne_zero_dvd_map_of_isIntegral _ ν3 c c0
    have := DFunLike.congr_fun c3 r
    rw [RingHom.comp_apply, hw, map_mul, hc, zero_mul] at this
    exact r0 (iν (this.symm.trans (map_zero _).symm))
  have := fr (A := B)
  have := fr (A := A)
  have := fr (A := D)
  have bij : Function.Bijective (IsFractionRing.lift (K := FractionFieldClosure B) c4) := bijective_of_fixes_integral_subring _ (fun a b e => iν (congrArg Subtype.val e)) ν3 _ fun r =>
      (IsFractionRing.lift_algebraMap c4 (algebraMap B _ (ν r))).trans (DFunLike.congr_fun c3 r)
  let β := RingEquiv.ofBijective _ bij
  set χ := β.symm.toRingHom.comp χ0 with hχ'
  have d1 : ∀ u, χ (hA.t u) = (β.symm.toRingHom.comp ι0.toRingHom) (ph u) := fun u => congrArg β.symm (c1 u)
  have d2 : ∀ u, χ (hB.t u) = u := fun u => β.symm_apply_eq.2 (IsFractionRing.lift_algebraMap c4 u).symm
  refine ⟨χ, _, d1, d2, fun hx h0 => ?_, fun i τ hi hτ => ?_⟩
  · have h3 : Function.Injective (eval₂Hom ι0.toRingHom fun i => algebraMap B (FractionFieldClosure B) (ν (X i))) := ext_ind (R := ka) _ _ (by
      convert iν using 2
      exact ringHom_ext (fun c => by simp [← algebraMap_eq, ← IsScalarTower.algebraMap_apply ka B (FractionFieldClosure B)]) fun i => by simp)
    have h4 : (eval₂Hom ι0.toRingHom fun i => algebraMap B (FractionFieldClosure B) (ν (X i))).comp (map x.toRingHom) =
        (χ0.comp (algebraMap D _)).comp (eval₂Hom (fA : A →+* D) fun i => fB (ν (X i))) :=
      ringHom_ext (fun c => by simp [← hA.t_alg, c1, hph]) fun i => by simp [c2]
    obtain ⟨w, hw⟩ := hμ
    have h5 := DFunLike.congr_fun h4 μ
    have h0 : χ0 (algebraMap D _ d) = 0 := by simpa [hχ'] using h0
    simp only [RingHom.comp_apply, hw, map_mul, h0, zero_mul] at h5
    have := congrArg (coeff α) (h3 (h5.trans (map_zero _).symm))
    exact hx (by simpa [coeff_map] using this)
  · clear_value χ
    have : IsIntegrallyClosed (Ab D) := (isIntegrallyClosed_iff_isIntegrallyClosedIn (FractionFieldClosure D)).2 inferInstance
    have : IsIntegrallyClosed (Ab A) := (isIntegrallyClosed_iff_isIntegrallyClosedIn (FractionFieldClosure A)).2 inferInstance
    have := icm (Ab A) n
    obtain ⟨g, g1, g3⟩ := exists_ringEquiv_lift_conj_hom (K := FractionFieldClosure D) p j j1 j2 (mapEquiv _ (ab i)) χ ((τ : FractionFieldClosure B →+* FractionFieldClosure B).comp χ) (by
      have : (χ.comp j).comp (map (ab i)) = (τ : FractionFieldClosure B →+* FractionFieldClosure B).comp (χ.comp j) := ringHom_ext (fun u => by
        simp only [RingHom.comp_apply, map_C, j, eval₂Hom_C, d1]
        exact (congrArg (β.symm.toRingHom.comp ι0.toRingHom) (hi u)).trans (geo_fix (ka := ka) (β.symm.toRingHom.comp ι0.toRingHom) hτ _).symm) fun k => by
        simp only [RingHom.comp_apply, map_X, j, eval₂Hom_X', ← hB.t_alg, d2]
        exact (galois_apply_algebraMap τ _).symm
      exact DFunLike.congr_fun this)
    have gA : ∀ u, g (eA u) = eA (i u) := DFunLike.congr_fun (IsFractionRing.ringHom_ext (A := Ab A) (f1 := g.toRingHom.comp eA) (f2 := eA.comp i) fun u => by
      simpa [j] using! g1 (C u))
    have gP : (g.toRingHom.comp eB).comp ((algebraMap B (FractionFieldClosure B)).comp ν.toRingHom) = eB.comp ((algebraMap B (FractionFieldClosure B)).comp ν.toRingHom) := ringHom_ext (fun c => by
      have := gA (algebraMap A _ (algebraMap ka A c))
      rw [galois_apply_algebraMap, hA, fA.commutes] at this
      simpa [← algebraMap_eq, hB _] using this) fun k => by simpa [j, hB _] using g1 (X k)
    have gB : ∀ u, g (eB u) = eB (τ u) := DFunLike.congr_fun (IsFractionRing.ringHom_ext (A := Ab B) (f1 := g.toRingHom.comp eB) (f2 := eB.comp τ) fun u => by
      obtain ⟨f, f1, f2⟩ := ν3 u
      have f3 : f.eval₂ (eB.comp ((algebraMap B (FractionFieldClosure B)).comp ν.toRingHom)) (g (eB u)) = 0 := by
        have := congrArg ((g.toRingHom.comp eB).comp (algebraMap (Ab B) (FractionFieldClosure B))) f2
        rw [Polynomial.hom_eval₂, map_zero] at this
        rw [← gP]; exact this
      obtain ⟨y, hy⟩ := RigB.rng eB _ (f1.map _) (fun n => by rw [Polynomial.coeff_map]; exact ⟨_, rfl⟩) _ ((Polynomial.eval_map _ _).trans f3)
      rw [← hy, ← Polynomial.hom_eval₂, map_eq_zero, ← Polynomial.eval₂_map] at f3
      have := g3 (hB.t u) (hB.t ⟨y, _, f1.map _, f3⟩) hy.symm
      rw [RingHom.comp_apply, d2, d2] at this
      exact hy.symm.trans (congrArg eB this))
    obtain ⟨g', hg⟩ := GaloisGroupRestriction.mk g (h.ind ((g.toRingHom.comp (algebraMap D _)).eqLocus (algebraMap D _))
      (fun u => by change g (algebraMap D _ _) = _; rw [← hA, gA, galois_apply_algebraMap]) fun u => by change g (algebraMap D _ _) = _; rw [← hB, gB, galois_apply_algebraMap])
    exact ⟨g', fun u => (hg _).trans (gA u), fun u => (hg _).trans (gB u), fun u => g3 _ _ (hg _).symm⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RigD
