import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.RyserInterchange
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Units
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DiagonalPoint
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath.BreuilKisinFargues
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability Polynomial
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {n N : ℕ}

theorem one_mem_breuilKisinRing₂ (K : PadicCoeffField p) (v : Fl p) : (1 : Ainf p) ∈ Sfr K v := by
  refine ⟨fun i => if i = 0 then 1 else 0, fun i j => ?_, fun N => ?_⟩
  · have key : ∀ c : Fl p, (c = 0 ∨ c = 1) →
        (∃ f, 0 < f ∧ c ^ p ^ f = c) ∧ ∀ g ∈ K.fixingSubgroup, σF g c = c := by
      rintro c (rfl | rfl)
      · exact ⟨⟨1, one_pos, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩, fun g _ => map_zero _⟩
      · exact ⟨⟨1, one_pos, one_pow _⟩, fun g _ => map_one _⟩
    apply key
    dsimp only
    split_ifs
    · by_cases hj : j = 0
      · subst hj; right; exact WittVector.one_coeff_zero p _
      · left; exact WittVector.one_coeff_eq_of_pos p _ j (Nat.pos_of_ne_zero hj)
    · left; exact WittVector.zero_coeff p _ j
  · cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_range_succ']
      simp

theorem alg_mem_breuilKisinCoeffSubmodule (u : Fl p) (a : OE E) : algebraMap (OE E) (IntegersTensorAinf E) a ∈ BreuilKisinCoeffSubmodule 𝒦 E u := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    show a ⊗ₜ[ℤ_[p]] (1 : Ainf p) = a • ((1 : OE E) ⊗ₜ[ℤ_[p]] (1 : Ainf p)) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
  exact Submodule.smul_mem _ a (Submodule.subset_span ⟨1, one_mem_breuilKisinRing₂ 𝒦 u, rfl⟩)

theorem red_σ (X : DistinguishedElementData 𝒦 E) {g : Γ p} (hg : g ∈ 𝒦.fixingSubgroup) (hu : σF g X.u = X.u) (ψ : SpecialFibreComponents E) (r : IntegersTensorAinf E) :
    PadicHodge.red ψ (coeffTensorMap (OE E) (σA g) r) = σF g (PadicHodge.red ψ r) := by
  have hψ : ∀ a, σF g (ψ a) = ψ a := fun a => by
    have := X.fixS g hg hu _ (X.redS ψ _ (alg_mem_breuilKisinCoeffSubmodule X.u a))
    have e : PadicHodge.red ψ (algebraMap (OE E) (IntegersTensorAinf E) a) = ψ a := by
      simp [PadicHodge.red, Algebra.TensorProduct.algebraMap_apply]
    rwa [e] at this
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [coeffTensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, PadicHodge.red,
      Algebra.TensorProduct.productMap_apply_tmul, map_mul, hψ]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

theorem evalX_galois_equivariant {A : Type} [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A) (s : A) (g : Γ p) (f : (IntegersTensorAinf E)[X]) :
    (mσ A g).R (Mv.evX o s f) = Mv.evX o s (f.map (coeffTensorMap (OE E) (σA g)).toRingHom) := by
  have hR : ∀ r, (mσ A g).R (toR o r) = toR o (coeffTensorMap (OE E) (σA g) r) := fun r => by
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [toR, coeffTensorMap, Mor.R_tmul, mσ, mx]
    | add a b ha hb => simp only [map_add, ha, hb]
  exact RingHom.congr_fun (ringHom_ext (f := (mσ A g).R.comp (Mv.evX o s))
    (g := (Mv.evX o s).comp (mapRingHom (coeffTensorMap (OE E) (σA g)).toRingHom))
    (fun a => by simp [Mv.evalAtCoeff_C, hR]) (by simp [Mv.evalAtCoeff_X, Mor.morphism_map_coeff, mσ])) f

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem bkf_complete_coefficients_fixed_mod_uniformizer (X : DistinguishedElementData 𝒦 E) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A) (s : A)
    (hA : Coef p A) (ϖ : OE E) (hϖ : IsUnif E (ϖ : Qp p)) (st : Fin N → SgK 𝒦 E × ℕ)
    (Hf : (X.sf n st).Tp X.S[X]) (hs : (X.sf n st).SolX Hf)
    (t : Fin (N + 1) → Matrix (Fin n) (Fin n) (IntegersTensorAinf E)[X])
    (hr : ∀ i (ψ : SpecialFibreComponents E), (t i).map (mapRingHom (PadicHodge.red ψ).toRingHom) = (Hf ψ i).val.map (mapRingHom X.S.subtype)) :
    ∃ (Z Y ℬ : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) (k : ℕ),
      Z.map (mφ p A).R = Z * (tup t fun i => Dm n (C (X.ξ (st i).1)) (st i).2).map (Mv.evX o s) ∧
      Z * Y = iR p A (mu1 p) ^ k • (1 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) ∧
      (tup t fun i => Dm n (C (X.ξ (st i).1)) (st i).2).map (Mv.evX o s) * ℬ =
        iR p A (xi p) ^ k • (1 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) ∧
      ∀ g ∈ 𝒦.fixingSubgroup, σF g X.u = X.u → ∀ i j, aR p A (o ϖ) ∣ (Z.map (mσ A g).R - Z) i j := by
  have hT := coeffAinfFacts_holds p
  have := hT.fin E inferInstance
  have inj := Polynomial.map_injective _ (IsFractionRing.injective (Fl p) (Cfl p))
  set 𝒜 := tup t fun i => Dm n (C (X.ξ (st i).1)) (st i).2 with h𝒜
  obtain ⟨h, ℬ, e⟩ : 𝒜.map (Mv.evX o s) ∈ Mv.dvM n (iR p A (xi p)) := by
    rw [h𝒜, show Matrix.map _ (Mv.evX o s) = _ from
      Mv.sumCharTensor_map (T := IntegersTensorAinf E) (Mv.evX o s) _ _ _ (fun _ => rfl) fun _ => Mv.evalAtCoeff_C o s _]
    refine Mv.tup_mem_submonoid _ (fun i => Mv.mem_divisibility_set_of_isUnit _ _ (Mv.isUnit_map_evalAtCoeff (bas p) hT hA o s _
      (fun ψ => Matrix.GeneralLinearGroup.map (mapRingHom X.S.subtype) (Hf ψ i)) (hr i))) fun i => ?_
    refine Mv.Dm_mem_dvM_of_dvd _ ?_ _
    have hxi : toR o ((1 : OE E) ⊗ₜ[ℤ_[p]] xi p) = iR p A (xi p) := Mor.morphism_map_ainf _ _
    rw [← hxi]
    exact _root_.map_dvd (toR o) ((Finset.dvd_prod_of_mem _ (Finset.mem_univ _)).trans X.prod.dvd)
  obtain ⟨gS, hgS⟩ := hs
  let ι : FractionRing X.S →+* Cfl p := IsFractionRing.map (j := X.S.subtype) Subtype.val_injective
  have ι_alg : ∀ s : X.S, ι (algebraMap X.S (FractionRing X.S) s) = algebraMap (Fl p) (Cfl p) s.val := fun s => by
    simp [ι, IsFractionRing.map, IsLocalization.map_eq]
  have ι_φ : ι.comp (X.sf n st).φF = (frobenius (Cfl p) p).comp ι := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors X.S) (RingHom.ext fun s => ?_)
    simp only [RingHom.comp_apply, frobenius_def]
    rw [SpecialFibreDatum.φF, IsFractionRing.map, IsLocalization.map_eq, ι_alg, ι_alg, ← map_pow]
    rfl
  let g : SpecialFibreComponents E → GL (Fin n) (Cfl p)[X] := fun ψ => Matrix.GeneralLinearGroup.map (mapRingHom ι) (gS ψ)
  have red𝒜 : ∀ ψ : SpecialFibreComponents E, 𝒜.map (mapRingHom (PadicHodge.red ψ).toRingHom) =
      ((X.sf n st).familyFrobeniusMatrix Hf ψ).map (mapRingHom X.S.subtype) := fun ψ => by
    rw [h𝒜]
    have a1 := Mv.sumCharTensor_map (T := IntegersTensorAinf E) (mapRingHom (PadicHodge.red ψ).toRingHom) t (fun i => X.ξ (st i).1) (fun i => (st i).2)
      (h' := fun i => (Hf ψ i).val.map (mapRingHom X.S.subtype)) (d' := fun i => C (PadicHodge.red ψ (X.ξ (st i).1)))
      (fun i => hr i ψ) (fun i => Polynomial.map_C _)
    have a2 := Mv.sumCharTensor_map (T := X.S) (mapRingHom X.S.subtype) (fun i => (Hf ψ i).val)
      (fun i => (⟨PadicHodge.red ψ (X.ξ (st i).1), X.redS ψ _ (X.ξS _)⟩ : X.S)) (fun i => (st i).2)
      (h' := fun i => (Hf ψ i).val.map (mapRingHom X.S.subtype)) (d' := fun i => C (PadicHodge.red ψ (X.ξ (st i).1)))
      (fun i => rfl) (fun i => Polynomial.map_C _)
    exact a1.trans a2.symm
  have hg : ∀ ψ : SpecialFibreComponents E, (g (frobeniusInvComponent ψ)).val.map (mapRingHom (frobenius (Cfl p) p)) = (g ψ).val *
      (𝒜.map (mapRingHom (PadicHodge.red ψ).toRingHom)).map (mapRingHom (algebraMap (Fl p) (Cfl p))) := fun ψ => by
    have e := congrArg (·.map (mapRingHom ι)) (hgS ψ)
    simp only [Matrix.map_mul] at e
    rw [red𝒜]
    refine Eq.trans ?_ (e.trans ?_)
    · ext1 i j
      change ((gS (frobeniusInvComponent ψ)).val i j |>.map ι).map (frobenius (Cfl p) p) = (((gS (frobeniusInvComponent ψ)).val i j).map _).map ι
      rw [Polynomial.map_map, Polynomial.map_map, ← ι_φ]
    · congr 1
      ext1 i j
      change (((X.sf n st).familyFrobeniusMatrix Hf ψ i j).map (algebraMap X.S (FractionRing X.S))).map ι =
        (((X.sf n st).familyFrobeniusMatrix Hf ψ i j).map X.S.subtype).map (algebraMap (Fl p) (Cfl p))
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1
      exact RingHom.ext ι_alg
  obtain ⟨G, hG⟩ := Mv.polynomial_solution_integral fl1 frobeniusInvComponent frobeniusInvComponent_surjective (frobenius (Cfl p) p) (fun x => rfl)
    (fun ψ => (g ψ).val) _ hg
  obtain ⟨Nc, G', hG'⟩ := Mv.exists_clear_denominators_polynomial fl1 fun x : SpecialFibreComponents E × Fin n × Fin n => (g x.1)⁻¹.val x.2.1 x.2.2
  choose Z _ hZ' using fun i j => Mv.exists_nicePolynomial_lift hT fun ψ => G ψ i j
  choose Y _ hY using fun i j => Mv.exists_nicePolynomial_lift hT fun ψ => G' (ψ, i, j)
  obtain ⟨u1, k, u2⟩ := unif_dvd hϖ
  obtain ⟨Z₁, Y₁, h1, h2, h3⟩ := zlift _ hA n h Nc (o ϖ) _ ℬ ((Matrix.of Z).map (Mv.evX o s))
    ((Matrix.of Y).map (Mv.evX o s)) (by simpa using _root_.map_dvd o u1) ⟨k, by simpa using _root_.map_dvd o u2⟩ e
    (fun i j => by
      convert Mv.uniformizer_dvd_evalAtCoeff o s hT (ϖ := ϖ) hϖ
        (r := (Z i j).map (coeffTensorMap _ φA).toRingHom - (Matrix.of Z * 𝒜) i j) fun ψ => inj ?_ using 1
      · rw [Mv.evalAtCoeff_sub]; simp [Mv.evalAtCoeff_frobenius, Matrix.mul_apply]
      · have e1 : ((Z i j).map (coeffTensorMap _ φA).toRingHom).map (PadicHodge.red ψ).toRingHom =
            (G (frobeniusInvComponent ψ) i j).map (frobenius _ p) := by
          rw [← hZ']; ext k; simp [hT.red_φ, frobenius_def]
        have e2 : ((G (frobeniusInvComponent ψ) i j).map (frobenius _ p)).map (algebraMap _ (Cfl p)) =
            ((g (frobeniusInvComponent ψ)).val i j).map (frobenius (Cfl p) p) := by
          rw [← hG]; ext k; simp [frobenius_def]
        have e3 := congrFun (congrFun (hg ψ) i) j
        simp only [Matrix.map_apply, coe_mapRingHom, Matrix.mul_apply] at e3
        simp only [Polynomial.map_sub, e1, e2, e3, Matrix.mul_apply, Polynomial.map_sum,
          Polynomial.map_mul, Matrix.of_apply, hZ', hG, sub_self, Polynomial.map_zero])
    (fun i j => by
      convert Mv.uniformizer_dvd_evalAtCoeff o s hT (ϖ := ϖ) hϖ (r := (Matrix.of Z * Matrix.of Y) i j -
        C ((1 : OE E) ⊗ₜ tm (pb p)) ^ Nc * if i = j then 1 else 0) fun ψ => inj ?_ using 1
      · have : toR o ((1 : OE E) ⊗ₜ tm (pb p)) = iR p A (tm (pb p)) := Mor.morphism_map_ainf _ _
        rw [Mv.evalAtCoeff_sub]
        by_cases hij : i = j <;> simp [Matrix.mul_apply, hij, Mv.evalAtCoeff_C, this]
      · have := congrFun (congrFun (g ψ).mul_inv i) j
        rw [Matrix.mul_apply] at this
        simp only [Matrix.mul_apply, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
          Polynomial.map_pow, Matrix.of_apply, hZ', hY, hG, hG', mul_left_comm ((g ψ).val _ _),
          ← Finset.mul_sum]
        erw [this]
        by_cases hij : i = j <;> simp [hij, PadicHodge.red, Matrix.one_apply])
  refine ⟨Z₁, Y₁, ℬ, h, h1, h2, e, fun γ hγ hu i j => ?_⟩
  let σC : Cfl p →+* Cfl p := IsFractionRing.map (σF_injective γ)
  have σC_alg : ∀ x, σC (algebraMap (Fl p) (Cfl p) x) = algebraMap (Fl p) (Cfl p) (σF γ x) := fun x => by
    simp [σC, IsFractionRing.map, IsLocalization.map_eq]
  have σι : σC.comp ι = ι := IsLocalization.ringHom_ext (nonZeroDivisors X.S) (RingHom.ext fun s => by
    simp only [RingHom.comp_apply]; rw [ι_alg, σC_alg, X.fixS γ hγ hu _ s.2])
  have hGfix : ∀ ψ a b, (G ψ a b).map (σF γ) = G ψ a b := fun ψ a b => inj (by
    rw [Polynomial.map_map, show (algebraMap (Fl p) (Cfl p)).comp (σF γ) = σC.comp (algebraMap (Fl p) (Cfl p))
      from RingHom.ext fun x => (σC_alg x).symm, ← Polynomial.map_map, hG]
    change ((gS ψ).val a b |>.map ι).map σC = ((gS ψ).val a b).map ι
    rw [Polynomial.map_map, σι])
  obtain ⟨w, hw⟩ := h3 i j
  have d := Mv.uniformizer_dvd_evalAtCoeff o s hT (ϖ := ϖ) hϖ (r := (Z i j).map (coeffTensorMap (OE E) (σA γ)).toRingHom - Z i j) fun ψ => by
    rw [Polynomial.map_sub, Polynomial.map_map,
      show (PadicHodge.red ψ).toRingHom.comp (coeffTensorMap (OE E) (σA γ)).toRingHom = (σF γ : Fl p →+* Fl p).comp (PadicHodge.red ψ).toRingHom
        from RingHom.ext (red_σ X hγ hu ψ), ← Polynomial.map_map, hZ', hGfix, sub_self]
  obtain ⟨c, hc⟩ := d
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply] at hw ⊢
  rw [Mv.evalAtCoeff_sub, ← evalX_galois_equivariant] at hc
  refine ⟨c + ((mσ A γ).R w - w), ?_⟩
  have e2 : (mσ A γ).R (aR p A (o ϖ)) = aR p A (o ϖ) := Mor.morphism_map_coeff _ _
  rw [sub_eq_iff_eq_add.1 hw, map_add, map_mul, e2]
  linear_combination hc

end ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath.BreuilKisinFargues
