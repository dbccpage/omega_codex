import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.PointData.SmithForm
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Perturbation.GaloisTwist
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PointDatumIntegralLift
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem inc_refl (E : PadicCoeffField p) : inc (le_refl E) = AlgHom.id ℤ_[p] (OE E) := by
  ext x; rfl

theorem tensorMap_refl_eq_algebraMap {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (r : IntegersTensorAinf E) :
    toR (inc (le_refl E)) r = algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) r := by
  rw [inc_refl]; exact tensorAinfMap_id r

theorem fix_open (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] : IsOpen (K.fixingSubgroup : Set (Γ p)) :=
  IntermediateField.fixingSubgroup_isOpen K

theorem cmap_one_tmul_eq_one_tmul_map {E : PadicCoeffField p} (f : Ainf p →ₐ[ℤ_[p]] Ainf p) (x : Ainf p) :
    coeffTensorMap (OE E) f ((1 : OE E) ⊗ₜ[ℤ_[p]] x) = (1 : OE E) ⊗ₜ[ℤ_[p]] f x := by
  simp [coeffTensorMap]

section
variable {E : PadicCoeffField p} {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem galois_tensorMap (o : OE E →ₐ[ℤ_[p]] A) (g : Γ p) (r : IntegersTensorAinf E) :
    (mσ A g).R (toR o r) = toR o (coeffTensorMap _ (σA g) r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [toR, coeffTensorMap, Mor.R_tmul, mσ, mx]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem constantTerm_tensorMap (o : OE E →ₐ[ℤ_[p]] A) (r : IntegersTensorAinf E) :
    (mπ p A).R (toR o r) = toR o (coeffTensorMap _ (piA p) r) := by
  rw [O.mπ_eq A]
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [toR, coeffTensorMap, Mor.R_tmul, mx]
  | add a b ha hb => simp only [map_add, ha, hb]
end

theorem exists_piA_eq_of_mem_breuilKisinRing {K : PadicCoeffField p} {v : Fl p} (hv : nF v < 1) {x : Ainf p} (h : x ∈ Sfr K v) :
    ∃ a ∈ WittResidueFieldSet K, piA p x = a ∧ ∃ c, x = a + tm v * c := by
  obtain ⟨a, h1, h2⟩ := h
  obtain ⟨c, hc⟩ := h2 1
  simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hc
  have hx : x = a 0 + tm v * c := by rw [← hc]; ring
  refine ⟨a 0, h1 0, ?_, c, hx⟩
  rw [hx, map_add, map_mul, ainfProj_teichmuller_eq_zero fl1 hv, zero_mul, add_zero]
  exact WittVector.ext fun i => by
    obtain ⟨f, f1, f2⟩ := (h1 0 i).1
    exact (fl1.pi0_fix _ f f1 f2).1

theorem wittSubring_galois_fixed {K : PadicCoeffField p} {a : Ainf p} (ha : a ∈ WittResidueFieldSet K) {g : Γ p} (hg : g ∈ K.fixingSubgroup) : σA g a = a :=
  WittVector.ext fun i => by
    show (WittVector.map (σF g) a).coeff i = a.coeff i
    rw [WittVector.map_coeff]; exact (ha i).2 g hg

theorem nice_one_tmul_of_mem_breuilKisinRing {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {v : Fl p} (hv : nF v < 1) {s : Ainf p}
    (hs : s ∈ Sfr K v) : Nice ((1 : OE E) ⊗ₜ[ℤ_[p]] s) := by
  obtain ⟨a, ha, e, c, hc⟩ := exists_piA_eq_of_mem_breuilKisinRing hv hs
  refine ⟨⟨v, hv, ⟨(1 : OE E) ⊗ₜ[ℤ_[p]] c, ?_⟩⟩, ⟨K.fixingSubgroup, fix_open K, fun g hg => ?_⟩⟩
  · rw [cmap_one_tmul_eq_one_tmul_map, e, ← TensorProduct.tmul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hc,
      add_sub_cancel_left]
  · show coeffTensorMap _ _ (coeffTensorMap _ _ _) = coeffTensorMap _ _ _
    rw [cmap_one_tmul_eq_one_tmul_map, cmap_one_tmul_eq_one_tmul_map, e, wittSubring_galois_fixed ha hg]

theorem breuilKisinCoeffSubmodule_nice {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E] {v : Fl p}
    (hv : nF v < 1) {x : IntegersTensorAinf E} (hx : x ∈ BreuilKisinCoeffSubmodule K E v) : Nice x := by
  obtain ⟨S, hS, -⟩ := (coeffAinfFacts_holds p).nice E inferInstance
  have : BreuilKisinCoeffSubmodule K E v ≤ Subalgebra.toSubmodule S := Submodule.span_le.2 (by
    rintro _ ⟨s, hs, rfl⟩; exact (hS _).2 (nice_one_tmul_of_mem_breuilKisinRing hv hs))
  exact (hS x).1 (this hx)

theorem breuilKisinCoeffSubmodule_le_fixπ {K E : PadicCoeffField p} {v : Fl p} (hv : nF v < 1) {g : Γ p} (hg : g ∈ K.fixingSubgroup) :
    BreuilKisinCoeffSubmodule K E v ≤ Subalgebra.toSubmodule
      (AlgHom.equalizer ((coeffTensorMap (OE E) (σA g)).comp (coeffTensorMap (OE E) (piA p))) (coeffTensorMap (OE E) (piA p))) :=
  Submodule.span_le.2 (by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨a, ha, e, -⟩ := exists_piA_eq_of_mem_breuilKisinRing hv hs
    show (coeffTensorMap _ _).comp (coeffTensorMap _ _) _ = coeffTensorMap _ _ _
    rw [AlgHom.comp_apply, cmap_one_tmul_eq_one_tmul_map, cmap_one_tmul_eq_one_tmul_map, e, wittSubring_galois_fixed ha hg])

section
variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {n N : ℕ}

theorem mat_mem (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (hh : ∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u) (T : Subalgebra (OE E) (IntegersTensorAinf E))
    (hT : BreuilKisinCoeffSubmodule 𝒦 E X.u ≤ Subalgebra.toSubmodule T) (i j : Fin n) : X.mat st h i j ∈ T :=
  Mv.tup_mem_submonoid (Mv.entM n T.toSubring) (fun k a b => hT (hh k a b))
    (fun _ => Mv.Dm_mem_entM_of_mem _ (hT (X.ξS _)) _) i j

theorem a0_fix (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (hh : ∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u) {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (o : OE E →ₐ[ℤ_[p]] A) {g : Γ p} (hg : g ∈ 𝒦.fixingSubgroup) :
    (((X.mat st h).map (toR o)).map ((rB p A).comp ((mφ p A).R.comp (mπ p A).R))).map (mσ A g).B =
      ((X.mat st h).map (toR o)).map ((rB p A).comp ((mφ p A).R.comp (mπ p A).R)) := by
  ext i j
  have e := mat_mem X st h hh _ (breuilKisinCoeffSubmodule_le_fixπ X.u1 hg) i j
  change (coeffTensorMap _ _).comp (coeffTensorMap _ _) _ = coeffTensorMap _ _ _ at e
  rw [AlgHom.comp_apply] at e
  simp only [Matrix.map_apply, RingHom.comp_apply]
  rw [Mor.morphism_map_toBmax, σR_φR, constantTerm_tensorMap, galois_tensorMap, e]
end

section
variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {n N : ℕ}

theorem red_spec (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (hh : ∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u ∧ (h i)⁻¹.val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u) (ψ : SpecialFibreComponents E) (i : Fin (N + 1)) :
    (X.red st h ψ i).val.map X.S.subtype = (h i).val.map (PadicHodge.red ψ) := by
  have ex : ∃ g : GL (Fin n) X.S, g.val.map X.S.subtype = (h i).val.map (PadicHodge.red ψ) := by
    let M : Matrix (Fin n) (Fin n) X.S := Matrix.of fun a b => ⟨PadicHodge.red ψ ((h i).val a b), X.redS ψ _ (hh i a b).1⟩
    let M' : Matrix (Fin n) (Fin n) X.S :=
      Matrix.of fun a b => ⟨PadicHodge.red ψ ((h i)⁻¹.val a b), X.redS ψ _ (hh i a b).2⟩
    have e0 : M.map X.S.subtype = (h i).val.map (PadicHodge.red ψ) := by ext; rfl
    have e0' : M'.map X.S.subtype = (h i)⁻¹.val.map (PadicHodge.red ψ) := by ext; rfl
    have inj : Function.Injective fun Y : Matrix (Fin n) (Fin n) X.S => Y.map X.S.subtype :=
      Matrix.map_injective Subtype.val_injective
    have e1 : M * M' = 1 := inj (by
      simp only
      rw [Matrix.map_mul, e0, e0', ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_one _ (map_zero _) (map_one _)])
    have e2 : M' * M = 1 := inj (by
      simp only
      rw [Matrix.map_mul, e0, e0', ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_one _ (map_zero _) (map_one _)])
    exact ⟨⟨M, M', e1, e2⟩, e0⟩
  exact Classical.epsilon_spec ex

theorem stepDiagonal_map {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (d : T) (a : ℕ) :
    (Dm n d a).map f = Dm n (f d) a := by
  rw [Dm, Dm, Matrix.diagonal_map (map_zero f)]
  congr 1; funext l; split_ifs <;> simp

theorem mat_red_map (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (hh : ∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u ∧ (h i)⁻¹.val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u) (ψ : SpecialFibreComponents E) :
    ((X.sf n st).mat (X.red st h) ψ).map X.S.subtype = (X.mat st h).map (PadicHodge.red ψ) := by
  rw [show (X.sf n st).mat (X.red st h) ψ = tup (fun i => (X.red st h ψ i).val)
      (fun i => Dm n ((X.sf n st).d ψ i) ((X.sf n st).a i)) from rfl, tupleProduct_map, DistinguishedElementData.mat, show ((PadicHodge.red ψ : IntegersTensorAinf E →ₐ[ℤ_[p]] Fl p) : IntegersTensorAinf E → Fl p) = (PadicHodge.red ψ).toRingHom from rfl,
    tupleProduct_map]
  congr 1
  · funext i; exact red_spec X st h hh ψ i
  · funext i; rw [stepDiagonal_map, stepDiagonal_map]; rfl

theorem exists_integral_solution_tilt (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (hh : ∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u ∧ (h i)⁻¹.val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u)
    (hs : (X.sf n st).Sol (X.red st h)) :
    ∃ (gC : SpecialFibreComponents E → GL (Fin n) (Cfl p)) (G : SpecialFibreComponents E → Matrix (Fin n) (Fin n) (Fl p)),
      (∀ ψ i j, (gC (frobeniusInvComponent ψ)).val i j ^ p =
        ((gC ψ).val * ((X.mat st h).map (PadicHodge.red ψ)).map (algebraMap (Fl p) (Cfl p))) i j) ∧
      (∀ ψ, (G ψ).map (algebraMap (Fl p) (Cfl p)) = (gC ψ).val) ∧
      ∀ g : Γ p, (∀ y ∈ X.S, σF g y = y) → ∀ ψ i j, σF g (G ψ i j) = G ψ i j := by
  obtain ⟨gS, hg⟩ := hs
  let ι : FractionRing X.S →+* Cfl p := IsFractionRing.map (j := X.S.subtype) Subtype.val_injective
  have ι_alg : ∀ s : X.S, ι (algebraMap X.S (FractionRing X.S) s) = algebraMap (Fl p) (Cfl p) s.val := fun s => by
    simp [ι, IsFractionRing.map, IsLocalization.map_eq]
  have ι_φ : ∀ y, ι ((X.sf n st).φF y) = ι y ^ p := by
    have : ι.comp (X.sf n st).φF = (frobenius (Cfl p) p).comp ι := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors X.S) (RingHom.ext fun s => ?_)
      simp only [RingHom.comp_apply, frobenius_def]
      rw [SpecialFibreDatum.φF, IsFractionRing.map, IsLocalization.map_eq, ι_alg, ι_alg, ← map_pow]
      rfl
    exact fun y => by simpa [frobenius_def] using congrArg (fun f => f y) this
  let gC : SpecialFibreComponents E → GL (Fin n) (Cfl p) := fun ψ => Matrix.GeneralLinearGroup.map ι (gS ψ)
  have key : ∀ ψ i j, (gC (frobeniusInvComponent ψ)).val i j ^ p =
      ((gC ψ).val * ((X.mat st h).map (PadicHodge.red ψ)).map (algebraMap (Fl p) (Cfl p))) i j := by
    intro ψ i j
    have e := congrArg (fun M => ι (M i j)) (hg ψ)
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul] at e
    rw [← mat_red_map X st h hh ψ]
    change ι ((gS (frobeniusInvComponent ψ)).val i j) ^ p = _
    rw [← ι_φ]
    refine e.trans ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.map_apply]
    rw [ι_alg]; rfl
  obtain ⟨G, hG⟩ := sol_int fl1 frobeniusInvComponent frobeniusInvComponent_surjective (fun ψ => (gC ψ).val) (fun ψ => (X.mat st h).map (PadicHodge.red ψ)) key
  refine ⟨gC, G, key, hG, fun g hS ψ i j => ?_⟩
  let σC : Cfl p →+* Cfl p := IsFractionRing.map (σF_injective g)
  have σC_alg : ∀ x, σC (algebraMap (Fl p) (Cfl p) x) = algebraMap (Fl p) (Cfl p) (σF g x) := fun x => by
    simp [σC, IsFractionRing.map, IsLocalization.map_eq]
  have σι : σC.comp ι = ι := IsLocalization.ringHom_ext (nonZeroDivisors X.S) (RingHom.ext fun s => by
    simp only [RingHom.comp_apply]; rw [ι_alg, σC_alg, hS _ s.2])
  apply IsFractionRing.injective (Fl p) (Cfl p)
  have e1 := congrFun (congrFun (hG ψ) i) j
  simp only [Matrix.map_apply] at e1
  rw [← σC_alg, e1]
  exact congrFun (congrArg DFunLike.coe σι) _
end

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ}
theorem exists_lift_congr_mod_uniformizer {k : ℕ} (𝒜 ℬ : Matrix (Fin n) (Fin n) (IntegersTensorAinf E))
    (e : 𝒜 * ℬ = ((1 : OE E) ⊗ₜ[ℤ_[p]] (xi p ^ k)) • (1 : Matrix _ _ _))
    (g : SpecialFibreComponents E → GL (Fin n) (Cfl p)) (hg : ∀ ψ i j, (g (frobeniusInvComponent ψ)).val i j ^ p =
      ((g ψ).val * (𝒜.map (PadicHodge.red ψ)).map (algebraMap (Fl p) (Cfl p))) i j)
    (G : SpecialFibreComponents E → Matrix (Fin n) (Fin n) (Fl p)) (hG : ∀ ψ, (G ψ).map (algebraMap (Fl p) (Cfl p)) = (g ψ).val)
    (ϖ : OE E) (hϖ : IsUnif E ϖ) :
    ∃ (Z Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p (OE E))) (Z₀ : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)),
      Z.map (mφ p _).R = Z * 𝒜.map (algebraMap _ _) ∧
      Z * Y = iR p (OE E) (mu1 p) ^ k • (1 : Matrix (Fin n) (Fin n) _) ∧
      (∀ i j, aR p _ ϖ ∣ (Z - Z₀.map (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)))) i j) ∧
      ∀ ψ i j, PadicHodge.red ψ (Z₀ i j) = G ψ i j := by
  have hT := coeffAinfFacts_holds p
  have := hT.fin E inferInstance
  obtain ⟨hA, -, -⟩ := nat.fin E inferInstance
  have inj := IsFractionRing.injective (Fl p) (Cfl p)
  obtain ⟨Nc, G', hG'⟩ := clear_den fl1 fun x : SpecialFibreComponents E × Fin n × Fin n => (g x.1)⁻¹.val x.2.1 x.2.2
  choose Z _ hZ' using fun i j => hT.surj E inferInstance fun ψ => G ψ i j
  choose Y _ hY using fun i j => hT.surj E inferInstance fun ψ => G' (ψ, i, j)
  have dv : ∀ r : IntegersTensorAinf E, (∀ ψ, algebraMap _ (Cfl p) (PadicHodge.red ψ r) = 0) →
      aR p _ ϖ ∣ algebraMap _ (AinfWithCoefficients p (OE E)) r := fun r hr =>
    map_dvd (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E))) ((hT.ker E inferInstance ϖ r hϖ).1 fun ψ =>
      inj (by rw [hr, map_zero]))
  have gG : ∀ ψ i j, algebraMap _ _ (G ψ i j) = (g ψ).val i j := fun ψ i j =>
    congrFun (congrFun (hG ψ) i) j
  obtain ⟨Z₁, Y₁, h1, h2, h3⟩ := zlift _ hA n k Nc ϖ (𝒜.map (algebraMap _ _)) (ℬ.map (algebraMap _ _))
    ((Matrix.of Z).map (algebraMap _ _)) ((Matrix.of Y).map (algebraMap _ _)) (unif_dvd hϖ).1
    (unif_dvd hϖ).2 (by
      rw [← Matrix.map_mul, e, map_smul_one, Matrix.map_one _ (map_zero _) (map_one _), ← map_pow]; rfl)
    (fun i j => by
      convert dv (coeffTensorMap _ φA (Z i j) - (Matrix.of Z * 𝒜) i j) fun ψ => ?_ using 1
      · simp [← tensorAinfMap_id, tensorAinfMap_frobenius, Matrix.mul_apply]
      · simp [hT.red_φ, hZ', gG, hg, Matrix.mul_apply])
    (fun i j => by
      convert dv ((Matrix.of Z * Matrix.of Y) i j - ((1 : OE E) ⊗ₜ tm (pb p)) ^ Nc *
        (1 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) i j) fun ψ => ?_ using 1
      · rw [map_sub, map_mul, map_pow, ← Matrix.map_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply, Matrix.one_apply, apply_ite (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E))), map_one, map_zero]
        rfl
      · have := congrFun (congrFun (g ψ).mul_inv i) j
        rw [Matrix.mul_apply] at this
        simp only [Matrix.mul_apply, map_sub, map_sum, map_mul, map_pow, Matrix.of_apply, hZ', hY, gG,
          hG', mul_left_comm ((g ψ).val _ _), ← Finset.mul_sum, this]
        by_cases hij : i = j <;> simp [hij, PadicHodge.red, Matrix.one_apply])
  exact ⟨Z₁, Y₁, Matrix.of Z, h1, h2, h3, fun ψ i j => hZ' i j ψ⟩
end

theorem constantTerm_galois_ainf (g : Γ p) (a : Ainf p) : piA p (σA g a) = σA g (piA p a) :=
  WittVector.ext fun i => by
    show (WittVector.map (pi0 p) (WittVector.map (σF g) a)).coeff i =
      (WittVector.map (σF g) (WittVector.map (pi0 p) a)).coeff i
    simp only [WittVector.map_coeff]; exact fl1.pi0_σ g _

theorem σR_πR {A : Type} [CommRing A] [Algebra ℤ_[p] A] (g : Γ p) (y : AinfWithCoefficients p A) :
    (mσ A g).R ((mπ p A).R y) = (mπ p A).R ((mσ A g).R y) := by
  refine (Mor.sq (mπ p A) (mσ A g) (mσ A g) (mπ p A) (fun _ => ?_) (fun a => ?_)).1 y
  · rw [O.mπ_eq A]; rfl
  · rw [O.mπ_eq A]; exact (constantTerm_galois_ainf g a).symm

theorem tiltNorm_galois₄ (g : Γ p) (x : Fl p) : nF (σF g x) = nF x := by
  rw [nF, nF, untilt_σF]; exact norm_σC g _

theorem isX_σ {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A))
    (X : GL (Fin n) (BmaxPlusWithCoefficients p A)) (hX : IsFrobeniusGaugeMatrix 𝒜 X) (g : Γ p) (h𝒜 : 𝒜.map (mσ A g).R = 𝒜) :
    IsFrobeniusGaugeMatrix 𝒜 (Matrix.GeneralLinearGroup.map (mσ A g).B X) := by
  obtain ⟨⟨x, hx, hd⟩, e⟩ := hX
  have f1 : (𝒜.map ((rB p A).comp ((mφ p A).R.comp (mπ p A).R))).map (mσ A g).B =
      𝒜.map ((rB p A).comp ((mφ p A).R.comp (mπ p A).R)) := by
    ext i j; simp only [Matrix.map_apply, RingHom.comp_apply]
    rw [Mor.morphism_map_toBmax, σR_φR, σR_πR, show (mσ A g).R (𝒜 i j) = 𝒜 i j from congrFun (congrFun h𝒜 i) j]
  have f2 : (𝒜.map ((rB p A).comp (mφ p A).R)).map (mσ A g).B = 𝒜.map ((rB p A).comp (mφ p A).R) := by
    ext i j; simp only [Matrix.map_apply, RingHom.comp_apply]
    rw [Mor.morphism_map_toBmax, σR_φR, show (mσ A g).R (𝒜 i j) = 𝒜 i j from congrFun (congrFun h𝒜 i) j]
  have hv : (Matrix.GeneralLinearGroup.map (mσ A g).B X).val = X.val.map (mσ A g).B := rfl
  refine ⟨⟨σF g x, by rwa [tiltNorm_galois₄], fun i j => ?_⟩, ?_⟩
  · have := map_dvd (mσ A g).B (hd i j)
    rw [Mor.morphism_map_toBmax, Mor.morphism_map_ainf] at this
    have e1 : (mσ A g).f (tm x) = tm (σF g x) := WittVector.map_teichmuller p (σF g) x
    rw [e1] at this
    convert this using 1
    rw [hv, Matrix.sub_apply, Matrix.sub_apply, Matrix.map_apply, map_sub, Matrix.one_apply]
    split_ifs <;> simp
  · have := congrArg (Matrix.map · (mσ A g).B) e
    simp only [Matrix.map_mul] at this
    rw [f1, f2] at this
    rw [hv, this]
    congr 1
    ext i j; simp only [Matrix.map_apply]; exact σB_φB g _

theorem dwork_fix {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A))
    (X : GL (Fin n) (BmaxPlusWithCoefficients p A)) (hX : IsFrobeniusGaugeMatrix 𝒜 X) (hu : ∃! X, IsFrobeniusGaugeMatrix 𝒜 X) (g : Γ p) (h𝒜 : 𝒜.map (mσ A g).R = 𝒜) :
    X.val.map (mσ A g).B = X.val :=
  congrArg Units.val (hu.unique (isX_σ 𝒜 X hX g h𝒜) hX)

section
variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {n N : ℕ}
theorem mat_niceR (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (hh : ∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u) {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (o : OE E →ₐ[ℤ_[p]] A) (i j : Fin n) : IsNiceWithCoefficients (toR o (X.mat st h i j)) := by
  obtain ⟨S, hS, -, -, hR⟩ := (coeffAinfFacts_holds p).nice E inferInstance
  have le : BreuilKisinCoeffSubmodule 𝒦 E X.u ≤ Subalgebra.toSubmodule S := fun x hx => (hS x).2 (breuilKisinCoeffSubmodule_nice X.u1 hx)
  exact hR _ (mat_mem X st h hh S le i j) A o
end

theorem red_σ {E : PadicCoeffField p} (ψ : SpecialFibreComponents E) (g : Γ p) (hψ : ∀ a, σF g (ψ a) = ψ a) (r : IntegersTensorAinf E) :
    PadicHodge.red ψ (coeffTensorMap (OE E) (σA g) r) = σF g (PadicHodge.red ψ r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [coeffTensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, PadicHodge.red,
      Algebra.TensorProduct.productMap_apply_tmul, map_mul, hψ]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

theorem z_fix {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} (ϖ : OE E) (hϖ : IsUnif E ϖ)
    (Z : Matrix (Fin n) (Fin n) (AinfWithCoefficients p (OE E))) (Z₀ : Matrix (Fin n) (Fin n) (IntegersTensorAinf E))
    (hZ : ∀ i j, aR p _ ϖ ∣ (Z - Z₀.map (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)))) i j) (g : Γ p)
    (hψ : ∀ (ψ : SpecialFibreComponents E) a, σF g (ψ a) = ψ a) (h0 : ∀ ψ i j, σF g (PadicHodge.red ψ (Z₀ i j)) = PadicHodge.red ψ (Z₀ i j)) (i j : Fin n) :
    aR p _ ϖ ∣ (Z.map (mσ _ g).R - Z) i j := by
  obtain ⟨w, hw⟩ := hZ i j
  simp only [Matrix.sub_apply, Matrix.map_apply] at hw ⊢
  have hz : Z i j = algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) (Z₀ i j) + aR p _ ϖ * w := by rw [← hw]; ring
  have e1 : (mσ (OE E) g).R (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) (Z₀ i j)) =
      algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) (coeffTensorMap _ (σA g) (Z₀ i j)) := by
    rw [← tensorAinfMap_id, ← tensorAinfMap_id, galois_tensorMap]
  have e2 : (mσ (OE E) g).R (aR p _ ϖ) = aR p _ ϖ := Mor.morphism_map_coeff _ _
  have d : algebraMap (OE E) (IntegersTensorAinf E) ϖ ∣ coeffTensorMap _ (σA g) (Z₀ i j) - Z₀ i j :=
    ((coeffAinfFacts_holds p).ker E inferInstance ϖ _ hϖ).1 fun ψ => by rw [map_sub, red_σ ψ g (hψ ψ), h0, sub_self]
  obtain ⟨c, hc⟩ := d
  refine ⟨algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) c + ((mσ (OE E) g).R w - w), ?_⟩
  rw [hz, map_add, map_mul, e1, e2]
  have : algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) (coeffTensorMap _ (σA g) (Z₀ i j)) =
      algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) (Z₀ i j) + aR p _ ϖ * algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) c := by
    have hc' : coeffTensorMap _ (σA g) (Z₀ i j) = Z₀ i j + algebraMap (OE E) (IntegersTensorAinf E) ϖ * c := by rw [← hc]; ring
    rw [hc', map_add, map_mul]; rfl
  rw [this]; ring

theorem gl_map_inv_mul {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S) (a b : GL (Fin n) R) :
    (Matrix.GeneralLinearGroup.map f (a⁻¹ * b⁻¹)).val = (a⁻¹ * b⁻¹).val.map f := rfl

theorem mkDatZ {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hc : Coef p A) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
    {n : ℕ} {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A} (𝒜 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A))
    (hn : ∀ i j, IsNiceWithCoefficients (𝒜 i j)) (Z Y ℬ : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) (h : ℕ)
    (e1 : Z.map (mφ p A).R = Z * 𝒜) (e2 : Z * Y = iR p A (mu1 p) ^ h • (1 : Matrix _ _ _))
    (e3 : 𝒜 * ℬ = iR p A (xi p) ^ h • (1 : Matrix _ _ _)) (H H' : GL (Fin n) (BdRPlusWithCoefficients p A))
    (e4 : 𝒜.map (coeffAinfToBdRPlus p A) = H.val * Del lam o * H'.val) :
    ∃ (δ : Dat lam o) (X : GL (Fin n) (BmaxPlusWithCoefficients p A)), IsFrobeniusGaugeMatrix 𝒜 X ∧ (∃! X, IsFrobeniusGaugeMatrix 𝒜 X) ∧ IsDatOf 𝒜 δ ∧
      δ.P = (Z.map (mφ p A).R).map (rB p A) * X.val ∧
      δ.A0.val = 𝒜.map ((rB p A).comp ((mφ p A).R.comp (mπ p A).R)) ∧
      δ.γ = (Matrix.GeneralLinearGroup.map (ιH (drs A hc)) X)⁻¹ * H'⁻¹ := by
  have hM := PadicHodge.max A hc
  have hD := drs A hc
  obtain ⟨hu1, -⟩ := dworkA fl1 ai hM n h 𝒜 ℬ hn e3
  obtain ⟨X, hX, -⟩ := id hu1
  obtain ⟨-, b, hb⟩ := dwork_isUnit_frobenius fl1 ai hM e3
  obtain ⟨u, hu⟩ := hM.t_mu.symm
  obtain ⟨m, hm⟩ := hD.mu1.pow h
  let X' := Matrix.GeneralLinearGroup.map (ιH hD) X
  have hZ : Z.map (coeffAinfToBdRPlus p A) * (m⁻¹.val • Y.map (coeffAinfToBdRPlus p A)) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.map_mul, e2, map_smul_one, map_pow, ← hm, smul_smul,
      Matrix.map_one _ (map_zero _) (map_one _)]
    simp
  have kk : 𝒜.map (coeffAinfToBdRPlus p A) * X.val.map (iota p A) * (X'⁻¹ * H'⁻¹).val = H.val * Del lam o := by
    have : X.val.map (iota p A) = X'.val := by rw [← ιH_eq hD]; rfl
    rw [this, e4, Units.val_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left, Matrix.mul_assoc,
      Units.mul_inv, Matrix.mul_one]
  refine ⟨⟨(Z.map (mφ p A).R).map (rB p A) * X.val, u.val ^ h • (X⁻¹.val * (Y.map (mφ p A).R).map (rB p A)),
    h, ?_, b, ?_, fun i j => ?_, X'⁻¹ * H'⁻¹, ⟨_, _, hZ, mul_eq_one_comm.1 hZ⟩ * H, ?_⟩, X, hX, hu1,
    ⟨X, H, hX, hb, kk⟩, rfl, hb, rfl⟩
  · rw [Matrix.mul_smul, Matrix.mul_assoc, Units.mul_inv_cancel_left, ← Matrix.map_mul,
      ← Matrix.map_mul, e2, map_smul_one, map_smul_one, smul_smul, ← hu, map_pow, map_pow, Mor.morphism_map_ainf,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _), ← mul_pow,
      mul_comm]
    congr 5
    change φA (tm _ - 1) = _
    rw [map_sub, frobenius_teichmuller_ainf, map_one]; rfl
  · rw [Matrix.mul_assoc, hb, hX.2, Matrix.map_mul, ← Matrix.mul_assoc]
    congr 1
    conv_lhs => rw [e1, Matrix.map_mul, Matrix.map_mul]
    congr 1 <;> (ext i j; simp [Mor.morphism_map_toBmax])
  · obtain ⟨U, h1, h2⟩ := (hn i j).2
    refine ⟨U, h1, fun g hg => ?_⟩
    simp only [hb, Matrix.map_apply, RingHom.comp_apply, Mor.morphism_map_toBmax, σR_φR]
    exact congrArg _ (congrArg _ (h2 g hg))
  · rw [Units.val_mul (_ : GL _ _) H, Matrix.mul_assoc (Units.val _), ← kk, e1, ← ιH_eq hD, Matrix.map_mul,
      Matrix.map_mul, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
    congr 1
    · ext i j; exact deRhamEmbedding_toBmax hD _
    · congr 1; ext i j; exact deRhamEmbedding_toBmax hD _

theorem γ_fix {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hc : Coef p A) {n : ℕ} (X : GL (Fin n) (BmaxPlusWithCoefficients p A))
    (H' : GL (Fin n) (BdRPlusWithCoefficients p A)) (g : Γ p) (hX : X.val.map (mσ A g).B = X.val) (hH : H'.val.map (gD A g) = H'.val) :
    ((Matrix.GeneralLinearGroup.map (ιH (drs A hc)) X)⁻¹ * H'⁻¹).val.map (gD A g) =
      ((Matrix.GeneralLinearGroup.map (ιH (drs A hc)) X)⁻¹ * H'⁻¹).val := by
  have hD := drs A hc
  set F := Matrix.GeneralLinearGroup.map (n := Fin n) (gD A g)
  have fX : F (Matrix.GeneralLinearGroup.map (ιH hD) X) = Matrix.GeneralLinearGroup.map (ιH hD) X := by
    ext i j
    show gD A g (ιH hD (X.val i j)) = ιH hD (X.val i j)
    rw [ιH_eq, ← hD.iota_σ]
    exact congrArg (iota p A) (congrFun (congrFun hX i) j)
  have fH : F H' = H' := Units.ext hH
  show (F ((Matrix.GeneralLinearGroup.map (ιH hD) X)⁻¹ * H'⁻¹)).val = _
  rw [map_mul, map_inv, map_inv, fX, fH]

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem integers_dvd_of_norm_le {a b : OE E} (ha : (a : Qp p) ≠ 0) (h : ‖(b : Qp p)‖ ≤ ‖(a : Qp p)‖) : a ∣ b :=
  ⟨⟨b / a, div_mem b.2.1 a.2.1, by rwa [norm_div, div_le_one (norm_pos_iff.2 ha)]⟩,
    Subtype.ext (mul_div_cancel₀ _ ha).symm⟩

theorem integers_isUnit_of_norm_eq_one {a : OE E} (h : ‖(a : Qp p)‖ = 1) : IsUnit a := by
  have ha : (a : Qp p) ≠ 0 := fun e => by rw [e, norm_zero] at h; exact zero_ne_one h
  obtain ⟨b, hb⟩ := integers_dvd_of_norm_le (b := 1) ha (by rw [h]; simp)
  exact ⟨⟨a, b, hb.symm, by rw [mul_comm]; exact hb.symm⟩, rfl⟩

theorem unif_fact {ϖ : OE E} (hϖ : IsUnif E ϖ) (a : OE E) (ha : a ≠ 0) :
    ∃ (m : ℕ) (u : OE E), IsUnit u ∧ a = ϖ ^ m * u := by
  have h0 : (ϖ : Qp p) ≠ 0 := hϖ.2.1
  have hn : 0 < ‖(ϖ : Qp p)‖ := norm_pos_iff.2 h0
  suffices ∀ N : ℕ, ∀ a : OE E, a ≠ 0 → ‖(ϖ : Qp p)‖ ^ N < ‖(a : Qp p)‖ → ∃ (m : ℕ) (u : OE E), IsUnit u ∧ a = ϖ ^ m * u by
    have ha' : (a : Qp p) ≠ 0 := fun e => ha (Subtype.ext e)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 ha') hϖ.2.2.1
    exact this N a ha hN
  intro N
  induction N with
  | zero => intro a _ h; exact absurd a.2.2 (by rw [pow_zero] at h; exact not_le.2 h)
  | succ N ih =>
    intro a ha h
    have ha' : (a : Qp p) ≠ 0 := fun e => ha (Subtype.ext e)
    by_cases h1 : ‖(a : Qp p)‖ = 1
    · exact ⟨0, a, integers_isUnit_of_norm_eq_one h1, by simp⟩
    · have hl : ‖(a : Qp p)‖ < 1 := lt_of_le_of_ne a.2.2 h1
      obtain ⟨b, hb⟩ := integers_dvd_of_norm_le h0 (hϖ.2.2.2 _ a.2.1 hl)
      have hb0 : b ≠ 0 := by rintro rfl; exact ha (by rw [hb, mul_zero])
      have : ‖(ϖ : Qp p)‖ ^ N < ‖(b : Qp p)‖ := by
        have e : ‖(a : Qp p)‖ = ‖(ϖ : Qp p)‖ * ‖(b : Qp p)‖ := by rw [hb]; simp
        rw [pow_succ, e] at h
        nlinarith
      obtain ⟨m, u, hu, e⟩ := ih b hb0 this
      exact ⟨m + 1, u, hu, by rw [hb, e, pow_succ]; ring⟩

theorem psi_dvd {ϖ : OE E} (hϖ : IsUnif E ϖ) (ψ : SpecialFibreComponents E) (a : OE E) (h : ψ a = 0) : ϖ ∣ a := by
  by_cases ha : a = 0
  · rw [ha]; exact dvd_zero _
  obtain ⟨m, u, hu, e⟩ := unif_fact hϖ a ha
  cases m with
  | zero =>
    rw [pow_zero, one_mul] at e
    exact absurd (e ▸ h) (hu.map ψ).ne_zero
  | succ m => exact ⟨ϖ ^ m * u, by rw [e, pow_succ]; ring⟩
end

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
theorem coeffMap_eq_algebraMap (a : OE E) : aR p (OE E) a = algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) (algebraMap (OE E) (IntegersTensorAinf E) a) := rfl
theorem iR_eq_algebraMap_one_tmul (b : Ainf p) : iR p (OE E) b = algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) ((1 : OE E) ⊗ₜ[ℤ_[p]] b) := rfl

theorem red_alg (ψ : SpecialFibreComponents E) (a : OE E) : PadicHodge.red ψ (algebraMap (OE E) (IntegersTensorAinf E) a) = ψ a := by
  simp [PadicHodge.red, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.productMap_apply_tmul]

theorem mul_left_cancel_uniformiser {a : OE E} (ha : a ∣ (p : OE E)) {x y : AinfWithCoefficients p (OE E)} (h : aR p _ a * x = aR p _ a * y) : x = y := by
  have hc := (nat.fin E inferInstance).1
  have hM := PadicHodge.max (OE E) hc
  obtain ⟨w, hw⟩ := ha
  have hu : IsUnit (rB p (OE E) (aR p _ a)) := by
    have : IsUnit (rB p (OE E) (aR p _ a) * rB p (OE E) (aR p _ w)) := by
      rw [← map_mul, ← map_mul, ← hw, map_natCast, map_natCast]
      have := IsLocalization.Away.algebraMap_isUnit (S := BmaxPlusWithCoefficients p (OE E)) (p : AmaxWithCoefficients p (OE E))
      simpa using this
    exact isUnit_of_mul_isUnit_left this
  apply hM.inj
  have := congrArg (rB p (OE E)) h
  rw [map_mul, map_mul] at this
  exact hu.mul_left_cancel this

theorem ep_pow_p_sub_one_ne_zero : ep p ^ p - 1 ≠ 0 := by
  intro h
  have e : frobenius (Fl p) p (ep p) = frobenius (Fl p) p 1 := by
    rw [frobenius_def, frobenius_def, one_pow]; exact sub_eq_zero.1 h
  have := (frobeniusEquiv (Fl p) p).injective e
  exact fl1.ep.2 (by rw [this]; simp)

theorem mod_mu {ϖ : OE E} (hϖ : IsUnif E ϖ) (k : ℕ) (x : AinfWithCoefficients p (OE E)) (h : aR p _ ϖ ∣ x * iR p _ (mu p) ^ k) :
    aR p _ ϖ ∣ x := by
  have bij := (nat.fin E inferInstance).2.1
  obtain ⟨x0, rfl⟩ := bij.2 x
  obtain ⟨w, hw⟩ := h
  obtain ⟨w0, rfl⟩ := bij.2 w
  rw [coeffMap_eq_algebraMap, iR_eq_algebraMap_one_tmul, ← map_pow, ← map_mul, ← map_mul] at hw
  have d : algebraMap (OE E) (IntegersTensorAinf E) ϖ ∣ x0 * ((1 : OE E) ⊗ₜ[ℤ_[p]] mu p) ^ k := ⟨w0, bij.1 hw⟩
  have d2 := ((coeffAinfFacts_holds p).ker E inferInstance ϖ _ hϖ).2 d
  have : algebraMap (OE E) (IntegersTensorAinf E) ϖ ∣ x0 := ((coeffAinfFacts_holds p).ker E inferInstance ϖ _ hϖ).1 fun ψ => by
    have := d2 ψ
    rw [map_mul, map_pow] at this
    have hmu : PadicHodge.red ψ ((1 : OE E) ⊗ₜ[ℤ_[p]] mu p) = ep p ^ p - 1 := by
      rw [PadicHodge.red, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
      show WittVector.constantCoeff (tm (ep p ^ p) - 1) = _
      rw [map_sub, map_one]
      all_goals rfl
    rw [hmu] at this
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ ep_pow_p_sub_one_ne_zero)
  rw [coeffMap_eq_algebraMap]; exact map_dvd _ this

theorem mod_mu_pow {ϖ : OE E} (hϖ : IsUnif E ϖ) (k : ℕ) (m : ℕ) (x : AinfWithCoefficients p (OE E))
    (h : aR p _ ϖ ^ m ∣ x * iR p _ (mu p) ^ k) : aR p _ ϖ ^ m ∣ x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    obtain ⟨x1, rfl⟩ := mod_mu hϖ k x ((dvd_pow_self _ (Nat.succ_ne_zero m)).trans h)
    obtain ⟨w, hw⟩ := h
    have : x1 * iR p _ (mu p) ^ k = aR p _ ϖ ^ m * w := mul_left_cancel_uniformiser (unif_dvd hϖ).1 (by rw [← mul_assoc, hw, pow_succ]; ring)
    obtain ⟨v, hv⟩ := ih x1 ⟨w, this⟩
    exact ⟨v, by rw [hv, pow_succ]; ring⟩

theorem pow_dvd_of_aR_pow_dvd {ϖ : OE E} (hϖ : IsUnif E ϖ) (hJ : Nonempty (SpecialFibreComponents E)) (m : ℕ) (a : OE E)
    (h : aR p _ ϖ ^ m ∣ aR p _ a) : ϖ ^ m ∣ a := by
  obtain ⟨ψ⟩ := hJ
  have bij := (nat.fin E inferInstance).2.1
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    have h1 : aR p _ ϖ ∣ aR p _ a := (dvd_pow_self _ (Nat.succ_ne_zero m)).trans h
    obtain ⟨w, hw⟩ := h1
    obtain ⟨w0, rfl⟩ := bij.2 w
    rw [coeffMap_eq_algebraMap, coeffMap_eq_algebraMap, ← map_mul] at hw
    have d := ((coeffAinfFacts_holds p).ker E inferInstance ϖ _ hϖ).2 ⟨w0, bij.1 hw⟩ ψ
    rw [red_alg] at d
    obtain ⟨a1, rfl⟩ := psi_dvd hϖ ψ a d
    obtain ⟨v, hv⟩ := h
    have : aR p _ a1 = aR p _ ϖ ^ m * v := mul_left_cancel_uniformiser (unif_dvd hϖ).1 (by rw [← map_mul, hv, pow_succ]; ring)
    obtain ⟨b, hb⟩ := ih a1 ⟨v, this⟩
    exact ⟨b, by rw [hb, pow_succ]; ring⟩
end

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem p_unit_B : IsUnit ((p : BmaxPlusWithCoefficients p (OE E))) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := BmaxPlusWithCoefficients p (OE E)) (p : AmaxWithCoefficients p (OE E))
  simpa using this

theorem comm_of_mul {n : ℕ} (c c' : Matrix (Fin n) (Fin n) (OE E)) (s : OE E) (hs : s ≠ 0)
    (h : c * c' = s • (1 : Matrix (Fin n) (Fin n) (OE E))) : c' * c = s • (1 : Matrix (Fin n) (Fin n) (OE E)) := by
  let f : OE E →+* Qp p := (OE E).val.toRingHom
  have inj : Function.Injective f := Subtype.val_injective
  have hs' : f s ≠ 0 := fun e => hs (inj (by rw [e, map_zero]))
  have h1 := congrArg (Matrix.map · f) h
  simp only [Matrix.map_mul, map_smul_one, Matrix.map_one _ (map_zero f) (map_one f)] at h1
  have h2 : c.map f * ((f s)⁻¹ • c'.map f) = 1 := by
    rw [Matrix.mul_smul, h1, smul_smul, inv_mul_cancel₀ hs', one_smul]
  have h3 := mul_eq_one_comm.1 h2
  rw [Matrix.smul_mul] at h3
  apply Matrix.map_injective inj
  simp only [Matrix.map_mul, map_smul_one, Matrix.map_one _ (map_zero f) (map_one f)]
  have := congrArg (f s • ·) h3
  simp only [smul_smul, mul_inv_cancel₀ hs', one_smul] at this
  exact this

theorem psi_unif (ψ : SpecialFibreComponents E) {ϖ : OE E} (hϖ : IsUnif E ϖ) : ψ ϖ = 0 := by
  obtain ⟨k, hk⟩ := (unif_dvd hϖ).2
  obtain ⟨w, hw⟩ := hk
  have : ψ ϖ ^ k = 0 := by
    rw [← map_pow, hw, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  exact pow_eq_zero_iff'.1 this |>.1

theorem unit_one_add {ϖ : OE E} (hϖ : IsUnif E ϖ) (hJ : Nonempty (SpecialFibreComponents E)) {n : ℕ} (w : Matrix (Fin n) (Fin n) (OE E)) :
    IsUnit (1 + ϖ • w) := by
  obtain ⟨ψ⟩ := hJ
  rw [Matrix.isUnit_iff_isUnit_det]
  have h1 : ψ (1 + ϖ • w).det = 1 := by
    change ψ.toRingHom _ = 1
    rw [RingHom.map_det]
    have : (1 + ϖ • w).map ψ.toRingHom = 1 := by
      ext i j
      simp [Matrix.one_apply, apply_ite, psi_unif ψ hϖ]
    rw [RingHom.mapMatrix_apply, this, Matrix.det_one]
  by_contra hu
  have hne : (1 + ϖ • w).det ≠ 0 := fun e => by rw [e, map_zero] at h1; exact zero_ne_one h1
  obtain ⟨m, u, _, e⟩ := unif_fact hϖ _ hne
  cases m with
  | zero => rw [pow_zero, one_mul] at e; exact hu (e ▸ ‹IsUnit u›)
  | succ m =>
    rw [e, map_mul, map_pow, psi_unif ψ hϖ, zero_pow (Nat.succ_ne_zero m), zero_mul] at h1
    exact zero_ne_one h1
end

theorem unit_smul_cancel {R M : Type} [Monoid R] [MulAction R M] (u : Rˣ) {a b : M}
    (h : (u : R) • a = (u : R) • b) : a = b := by
  have := congrArg (u⁻¹ • ·) h
  simp only [← Units.smul_def, inv_smul_smul] at this
  exact this

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem frobenius_muRoot_eq_mu : (mφ p (OE E)).f (mu1 p) = mu p := by
  change φA (tm (ep p) - 1) = tm (ep p ^ p) - 1
  rw [map_sub, frobenius_teichmuller_ainf, map_one]

theorem res_of {ϖ : OE E} (hϖ : IsUnif E ϖ) (hJ : Nonempty (SpecialFibreComponents E)) {n : ℕ}
    (Z Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p (OE E))) (X : GL (Fin n) (BmaxPlusWithCoefficients p (OE E))) (k : ℕ)
    (hZY : Z * Y = iR p (OE E) (mu1 p) ^ k • (1 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p (OE E)))) (g : Γ p)
    (hX : X.val.map (mσ (OE E) g).B = X.val) (hZg : ∀ i j, aR p (OE E) ϖ ∣ (Z.map (mσ (OE E) g).R - Z) i j)
    (c c' : Matrix (Fin n) (Fin n) (OE E)) (kk : ℕ)
    (hcc : c * c' = (p : OE E) ^ (2 * kk) • (1 : Matrix (Fin n) (Fin n) (OE E)))
    (hc : (p : BmaxPlusWithCoefficients p (OE E)) ^ kk • ((Z.map (mφ p (OE E)).R).map (rB p (OE E)) * X.val) =
      c.map ((rB p (OE E)).comp (aR p (OE E))) *
        ((Z.map (mφ p (OE E)).R).map (rB p (OE E)) * X.val).map (mσ (OE E) g).B) :
    ∃ r : GL (Fin n) (OE E), (∀ i j, ϖ ∣ (r.val - 1) i j) ∧
      r.val.map ((rB p (OE E)).comp (aR p (OE E))) *
        ((Z.map (mφ p (OE E)).R).map (rB p (OE E)) * X.val).map (mσ (OE E) g).B =
        (Z.map (mφ p (OE E)).R).map (rB p (OE E)) * X.val := by
  have hc0 := (nat.fin E inferInstance).1
  have hM := PadicHodge.max (OE E) hc0
  set fB := (rB p (OE E)).comp (aR p (OE E)) with hfB
  set PX := (Z.map (mφ p (OE E)).R).map (rB p (OE E)) * X.val with hPX
  set Z' := Z.map (mσ (OE E) g).R with hZ'
  have fBp : ∀ m : ℕ, fB ((p : OE E) ^ m) = (p : BmaxPlusWithCoefficients p (OE E)) ^ m := fun m => by simp [hfB]
  obtain ⟨pu, hpu⟩ := (p_unit_B (E := E)).pow kk
  have gP : PX.map (mσ (OE E) g).B = (Z'.map (mφ p (OE E)).R).map (rB p (OE E)) * X.val := by
    rw [hPX, Matrix.map_mul, hX]; congr 1
    ext i j; simp only [Matrix.map_apply, hZ']; rw [Mor.morphism_map_toBmax, σR_φR]
  clear_value PX
  have hp0 : (p : OE E) ≠ 0 := fun e => by
    have := congrArg (fun x : OE E => (x : Qp p)) e
    simp only [ZeroMemClass.coe_zero] at this
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (by exact_mod_cast this)
  have c'c := comm_of_mul c c' _ (pow_ne_zero _ hp0) hcc
  have h2 : c'.map fB * PX = (p : BmaxPlusWithCoefficients p (OE E)) ^ kk • PX.map (mσ (OE E) g).B := by
    have e1 : c'.map fB * ((p : BmaxPlusWithCoefficients p (OE E)) ^ kk • PX) = c'.map fB * (c.map fB * PX.map (mσ (OE E) g).B) := by
      rw [hc]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.map_mul, c'c, map_smul_one, fBp,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.smul_mul, Matrix.one_mul] at e1
    apply unit_smul_cancel pu
    rw [hpu, e1, smul_smul, ← pow_add, two_mul]
  have h3 : c'.map (aR p (OE E)) * Z.map (mφ p (OE E)).R = ((p : AinfWithCoefficients p (OE E)) ^ kk) • Z'.map (mφ p (OE E)).R := by
    refine Matrix.map_injective hM.inj ?_
    dsimp only
    rw [Matrix.map_mul, map_smul_one, map_pow, map_natCast, Matrix.map_map]
    have e : (c'.map fB * (Z.map (mφ p (OE E)).R).map (rB p (OE E))) * X.val =
        ((p : BmaxPlusWithCoefficients p (OE E)) ^ kk • (Z'.map (mφ p (OE E)).R).map (rB p (OE E))) * X.val := by
      rw [Matrix.mul_assoc, ← hPX, h2, gP, Matrix.smul_mul]
    have e' := congrArg (· * X⁻¹.val) e
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at e'
    exact e'
  choose V hV using hZg
  have hZV : Z' = Z + aR p (OE E) ϖ • Matrix.of V := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [← hV i j, Matrix.sub_apply]; ring
  have φa : (mφ p (OE E)).R (aR p (OE E) ϖ) = aR p (OE E) ϖ := Mor.morphism_map_coeff _ _
  have hZφ : Z'.map (mφ p (OE E)).R =
      Z.map (mφ p (OE E)).R + aR p (OE E) ϖ • (Matrix.of V).map (mφ p (OE E)).R := by
    rw [hZV, Matrix.map_add _ (map_add _), map_smul_one, φa]
  have hYφ : Z.map (mφ p (OE E)).R * Y.map (mφ p (OE E)).R =
      iR p (OE E) (mu p) ^ k • (1 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p (OE E))) := by
    rw [← Matrix.map_mul, hZY, map_smul_one, map_pow, Mor.morphism_map_ainf, frobenius_muRoot_eq_mu,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have h4 : ∀ i j, aR p (OE E) ((c' - (p : OE E) ^ kk • (1 : Matrix (Fin n) (Fin n) (OE E))) i j) *
      iR p (OE E) (mu p) ^ k =
      aR p (OE E) ((p : OE E) ^ kk * ϖ) * ((Matrix.of V).map (mφ p (OE E)).R * Y.map (mφ p (OE E)).R) i j := by
    have e : c'.map (aR p (OE E)) * Z.map (mφ p (OE E)).R * Y.map (mφ p (OE E)).R =
        ((p : AinfWithCoefficients p (OE E)) ^ kk) • Z'.map (mφ p (OE E)).R * Y.map (mφ p (OE E)).R := by rw [h3]
    rw [Matrix.mul_assoc, hYφ, hZφ, Matrix.smul_mul, Matrix.add_mul, hYφ, Matrix.smul_mul] at e
    intro i j
    have e' := congrFun (congrFun e i) j
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.map_apply] at e'
    rw [Matrix.sub_apply, Matrix.smul_apply, map_sub, smul_eq_mul, map_mul, map_mul, map_pow, map_natCast]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq, map_one] at e' ⊢; linear_combination e'
    · simp only [Matrix.one_apply_ne hij, map_zero] at e' ⊢; linear_combination e'
  obtain ⟨e, u, hu, hpe⟩ := unif_fact hϖ _ hp0
  have hw : ∀ i j, ∃ w : OE E, (c' - (p : OE E) ^ kk • (1 : Matrix (Fin n) (Fin n) (OE E))) i j =
      (p : OE E) ^ kk * ϖ * w := fun i j => by
    have d1 : aR p (OE E) ϖ ^ (e * kk + 1) ∣
        aR p (OE E) ((c' - (p : OE E) ^ kk • (1 : Matrix (Fin n) (Fin n) (OE E))) i j) * iR p (OE E) (mu p) ^ k := by
      rw [h4, hpe]
      refine Dvd.dvd.mul_right ⟨aR p (OE E) (u ^ kk), ?_⟩ _
      rw [← map_pow (aR p (OE E)), ← map_mul]; congr 1; ring
    obtain ⟨t, ht⟩ := pow_dvd_of_aR_pow_dvd hϖ hJ _ _ (mod_mu_pow hϖ k _ _ d1)
    obtain ⟨v, hv⟩ := hu
    refine ⟨t * ↑v⁻¹ ^ kk, ?_⟩
    rw [ht, hpe, mul_pow, ← pow_mul, mul_comm e kk]
    have : (u : OE E) ^ kk * ↑v⁻¹ ^ kk = 1 := by rw [← hv, ← mul_pow, Units.mul_inv, one_pow]
    calc ϖ ^ (kk * e + 1) * t = ϖ ^ (kk * e) * ϖ * t * ((u : OE E) ^ kk * ↑v⁻¹ ^ kk) := by
          rw [this, pow_succ]; ring
      _ = _ := by ring
  choose w hw using hw
  set r' : Matrix (Fin n) (Fin n) (OE E) := 1 + ϖ • Matrix.of w with hr'
  have hc' : c' = (p : OE E) ^ kk • r' := Matrix.ext fun i j => by
    have := hw i j
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [hr', Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    linear_combination this
  obtain ⟨U, hU⟩ := unit_one_add hϖ hJ (Matrix.of w)
  refine ⟨U⁻¹, fun i j => ?_, ?_⟩
  · have e : U⁻¹.val - 1 = -(U⁻¹.val * (ϖ • Matrix.of w)) := by
      have : U⁻¹.val * U.val = 1 := Units.inv_mul U
      rw [hU, Matrix.mul_add, Matrix.mul_one] at this
      rw [← this]; abel
    rw [e, Matrix.mul_smul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    exact (dvd_mul_right _ _).neg_right
  · have e1 : r'.map fB * PX = PX.map (mσ (OE E) g).B := by
      rw [hc', map_smul_one, fBp, Matrix.smul_mul] at h2
      apply unit_smul_cancel pu
      rw [hpu]; exact h2
    rw [← e1, ← Matrix.mul_assoc, ← Matrix.map_mul, hr', ← hU, Units.inv_mul,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
end

theorem one_mem_breuilKisinRing (K : PadicCoeffField p) (v : Fl p) : (1 : Ainf p) ∈ Sfr K v := by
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

section
variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {n N : ℕ}

theorem alg_mem_breuilKisinCoeffSubmodule (u : Fl p) (a : OE E) : algebraMap (OE E) (IntegersTensorAinf E) a ∈ BreuilKisinCoeffSubmodule 𝒦 E u := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    show a ⊗ₜ[ℤ_[p]] (1 : Ainf p) = a • ((1 : OE E) ⊗ₜ[ℤ_[p]] (1 : Ainf p)) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
  exact Submodule.smul_mem _ a (Submodule.subset_span ⟨1, one_mem_breuilKisinRing 𝒦 u, rfl⟩)

theorem psi_fix (X : DistinguishedElementData 𝒦 E) {g : Γ p} (hg : g ∈ 𝒦.fixingSubgroup) (hu : σF g X.u = X.u) (ψ : SpecialFibreComponents E) (a : OE E) :
    σF g (ψ a) = ψ a := by
  have := X.fixS g hg hu _ (X.redS ψ _ (alg_mem_breuilKisinCoeffSubmodule X.u a))
  rwa [red_alg] at this

theorem mat_fix (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (hh : ∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u) {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (o : OE E →ₐ[ℤ_[p]] A) {g : Γ p} (hg : g ∈ 𝒦.fixingSubgroup) (hu : σF g X.u = X.u) :
    ((X.mat st h).map (toR o)).map (mσ A g).R = (X.mat st h).map (toR o) := by
  have le : BreuilKisinCoeffSubmodule 𝒦 E X.u ≤ Subalgebra.toSubmodule (AlgHom.equalizer (coeffTensorMap (OE E) (σA g)) (AlgHom.id (OE E) (IntegersTensorAinf E))) :=
    fun r hr => X.fixes_series_ring g hg hu r hr
  ext i j
  have e := mat_mem X st h hh _ le i j
  change coeffTensorMap _ _ _ = _ at e
  simp only [Matrix.map_apply]
  rw [galois_tensorMap, e]; rfl

theorem le_K_of_split (hs : ∀ s : 𝒦 →ₐ[ℚ_[p]] Qp p, ∀ b : 𝒦, s b ∈ E) : 𝒦 ≤ E :=
  fun x hx => hs 𝒦.val ⟨x, hx⟩
end

open ArtinAllFieldsProofs.PotentialDiagonalisability in
theorem ptDat_main {n : ℕ} (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ)
    (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (hP : X.ExactPositionPoint st h) :
    ∃ (δ : Dat (liftLam (lamOfK n st)) (inc (le_refl E))) (H : Subgroup (Γ p)),
      IsDatOf ((X.mat st h).map (toR (inc (le_refl E)))) δ ∧ Rational B.𝒦 B.M ϖ δ H := by
  obtain ⟨hh, hs, hx⟩ := hP
  have hϖ : IsUnif E ϖ := hE.unif
  have hc0 := (nat.fin E inferInstance).1
  have hJ : Nonempty (SpecialFibreComponents E) := ⟨X.j (IntermediateField.inclusion (le_K_of_split hE.split))⟩
  obtain ⟨k, ℬT, eB⟩ : X.mat st h ∈ Mv.dvM n ((1 : OE E) ⊗ₜ[ℤ_[p]] xi p) :=
    Mv.tup_mem_submonoid _ (fun i => Mv.mem_divisibility_set_of_isUnit _ _ (h i).isUnit) fun i =>
      Mv.Dm_mem_dvM_of_dvd _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ _)).trans X.prod.dvd) _
  rw [Algebra.TensorProduct.tmul_pow, one_pow] at eB
  obtain ⟨gC, G, hgC, hG, hGfix⟩ := exists_integral_solution_tilt X st h hh hs
  obtain ⟨Z, Y, Z₀, e1, e2, hZZ₀, hZ₀G⟩ := exists_lift_congr_mod_uniformizer (X.mat st h) ℬT eB gC hgC G hG ϖ hϖ
  set 𝒜 := (X.mat st h).map (toR (inc (le_refl E))) with h𝒜
  have h𝒜eq : 𝒜 = (X.mat st h).map (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E))) := by
    ext i j; exact tensorMap_refl_eq_algebraMap _
  have e1' : Z.map (mφ p (OE E)).R = Z * 𝒜 := by rw [h𝒜eq]; exact e1
  have e3 : 𝒜 * ℬT.map (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E))) =
      iR p (OE E) (xi p) ^ k • (1 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p (OE E))) := by
    rw [h𝒜eq, ← Matrix.map_mul, eB, map_smul_one, Matrix.map_one _ (map_zero _) (map_one _), ← map_pow]; rfl
  have hn : ∀ i j, IsNiceWithCoefficients (𝒜 i j) := fun i j => mat_niceR X st h (fun i a b => (hh i a b).1) _ i j
  obtain ⟨Hs, Hs', eS, hSfix⟩ := ptSmith B ϖ hE X hX st h ⟨hh, hs, hx⟩
  obtain ⟨δ, Xd, hXd, hu, hD, hδP, hδA0, hδγ⟩ := mkDatZ hc0 𝒜 hn Z Y _ k e1' e2 e3 Hs Hs' eS
  have leM : B.M.fixingSubgroup ≤ B.𝒦.fixingSubgroup := fun g hg =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (B.hM.le hx)
  have hufix : ∀ g ∈ B.M.fixingSubgroup, σF g X.u = X.u := fun g hg => by rw [hX]; exact B.hM.fix g hg
  have fixA0 : ∀ g ∈ B.𝒦.fixingSubgroup, δ.A0.val.map (mσ (OE E) g).B = δ.A0.val := fun g hg => by
    rw [hδA0]; exact a0_fix X st h (fun i a b => (hh i a b).1) _ hg
  have hXfix : ∀ g ∈ B.M.fixingSubgroup, Xd.val.map (mσ (OE E) g).B = Xd.val := fun g hg =>
    dwork_fix 𝒜 Xd hXd hu g (mat_fix X st h (fun i a b => (hh i a b).1) _ (leM hg) (hufix g hg))
  have fixγ : ∀ g ∈ B.M.fixingSubgroup, δ.γ.val.map (gD (OE E) g) = δ.γ.val := fun g hg => by
    rw [hδγ]; exact γ_fix hc0 Xd Hs' g (hXfix g hg) (hSfix g hg)
  refine ⟨δ, B.M.fixingSubgroup, hD, ⟨le_refl _, leM, fixA0, fixγ, fun g hg => ?_⟩⟩
  obtain ⟨c, c', kk, hcc, hc⟩ := l6Twist B (lamOfK n st) hc0 δ g (leM hg) (fixA0 g (leM hg)) (fixγ g hg)
  rw [hδP] at hc ⊢
  have hZg : ∀ i j, aR p (OE E) ϖ ∣ (Z.map (mσ (OE E) g).R - Z) i j :=
    z_fix ϖ hϖ Z Z₀ hZZ₀ g (psi_fix X (leM hg) (hufix g hg)) (fun ψ i j => by
      rw [hZ₀G]; exact hGfix g (X.fixS g (leM hg) (hufix g hg)) ψ i j)
  obtain ⟨r, hr1, hr2⟩ := res_of hϖ hJ Z Y Xd k e2 g (hXfix g hg) hZg c c' kk hcc hc
  exact ⟨r, fun i j => by rw [inc_refl]; exact hr1 i j, hr2⟩

end ArtinAllFieldsProofs.PointDatumIntegralLift
