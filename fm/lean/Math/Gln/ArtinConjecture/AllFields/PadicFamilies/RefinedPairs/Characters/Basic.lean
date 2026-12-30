import Gln.ArtinConjecture.AllFields.PadicFamilies.RefinedPairs.Characters.Lemmas
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.SuccessiveApproximation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.ResidueDegrees
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.CrystallineCharacters

open PadicHodge Polynomial
open PhiModuleTheory.T (IsSen lawSMain)
open scoped Topology Classical
noncomputable section
namespace ArtinAllFields.SL.Loc
variable {p n : ℕ} [Fact p.Prime] {F : Base p} {H : Subgroup (Γ p)}

namespace Ch

instance nontrivial_periodRing₂ : Nontrivial (EichlerShimuraIwahori.BQ p) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact not_isUnit_zero ((EichlerShimuraIwahori.laws_holds p).unit 1 ⊤ 1 1 0 ⟨1, fun _ _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩)

@[simp] theorem extend_coe {M : Type} [One M] (ρ : F.H → M) (g : F.H) : F.extend ρ g = ρ g := dif_pos g.2

@[simp] theorem charRep_apply (χ : F.H →ₜ* (Qp p)ˣ) (g : F.H) (i j) : (F.charRep χ g).val i j = χ g := by
  simp [Base.charRep, dgL, Subsingleton.elim i j]

@[simp] theorem inv_apply (χ : F.H →ₜ* (Qp p)ˣ) (g : F.H) : χ⁻¹ g = (χ g)⁻¹ := rfl

def mkChar (χ : F.H →* (Qp p)ˣ) (c : Continuous fun g => (χ g).val) : F.H →ₜ* (Qp p)ˣ :=
  ⟨χ, Units.continuous_iff.2 ⟨c, (c.comp continuous_inv).congr fun g => by simp⟩⟩

theorem isRepL_extend (ρ : F.H →ₜ* GL (Fin n) (Qp p)) : IsRepL F.H (F.extend ρ) := by
  refine ⟨F.isOpen, fun a ha b hb => ?_, continuousOn_iff_continuous_restrict.2 ?_⟩
  · lift a to F.H using ha
    lift b to F.H using hb
    simp only [← Subgroup.coe_mul, extend_coe, map_mul]
  · exact (Units.continuous_val.comp ρ.continuous).congr fun g => congrArg Units.val (extend_coe ρ g).symm

theorem isRepL_charRep (χ : F.H →ₜ* (Qp p)ˣ) : IsRepL F.H (F.charRep χ) := by
  refine isLocalRep_diagonal_iff.2 ⟨F.isOpen, fun _ => ⟨fun a ha b hb => ?_, continuousOn_iff_continuous_restrict.2 ?_⟩⟩
  · lift a to F.H using ha
    lift b to F.H using hb
    simp only [← Subgroup.coe_mul, extend_coe, map_mul]
  · exact (Units.continuous_val.comp χ.continuous).congr fun g => congrArg Units.val (extend_coe χ g).symm

theorem rd (F : Base p) : EichlerShimuraIwahori.ResidueFieldDegreeDivides F.H F.f := PeriodModule.UnitValueMap.residueDegree_of_frobenius F.frob.2 F.f_pos F.deg_frob

instance finite_quotient (F : Base p) : Finite (Γ p ⧸ F.H) := F.H.quotient_finite_of_isOpen F.isOpen

theorem sameK_iff (γ δ : Γ p) : Classicality.SameFixedFieldEmbedding F.H γ δ ↔ (γ : Γ p ⧸ F.H) = δ := by
  rw [QuotientGroup.eq]
  conv_rhs => rw [← PeriodModule.FrobeniusSlopePoint.fix_eq F.isOpen]
  simp only [IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixedField_iff]
  exact forall₂_congr fun a _ => eq_comm.trans γ.symm_apply_eq.symm

theorem exists_weight {χ : LRep p 1} (hc : Crys H χ) (γ : Γ p) :
    ∃ k : ℤ, PhiModuleTheory.T.DBs χ γ ![k] ∧ HasHT H χ γ {k} ∧ IsSen χ γ (X - C (k : Qp p)) := by
  obtain ⟨w, hw⟩ := (((PhiModuleTheory.T.deRhamBasis_laws p).dR _ _ _).1 ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ hc)).2 γ
  have hb := (PhiModuleTheory.T.deRhamBasis_laws p).hb _ _ _ _ hw
  refine ⟨w 0, ?_, by simpa using hb.has hc.1, by simpa [PhiModuleTheory.T.wPol] using (lawSMain p).isSen_of_hodgeBasis _ _ _ _ hb⟩
  rwa [show ![w 0] = w from funext fun i => by fin_cases i; rfl]

theorem filteredModule_diagonal {ρ : LRep p n} {f : ℕ} {d : H → Fin n → Qp p} {x : Fin n → Qp p} {y : Fin n → EichlerShimuraIwahori.BQ p}
    (e : ∀ g : H, (ρ g).val = Matrix.diagonal (d g)) (unit : ∀ i, IsUnit (y i))
    (gal : ∀ i (g : H), d g i • algClosureTensorMap (σB g.val) (y i) = y i) (phi : ∀ i, (algClosureTensorMap (φB (p := p)))^[f] (y i) = x i • y i) :
    EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f (Matrix.diagonal x) := by
  obtain ⟨W, hW⟩ : IsUnit (Matrix.diagonal y) := Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 unit)
  refine ⟨W, fun g hg => ?_, ?_⟩
  · rw [act, hW, e ⟨g, hg⟩, Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal]
    exact congrArg _ (funext fun i => (Algebra.smul_def _ _).symm.trans (gal i ⟨g, hg⟩))
  · rw [hW, Matrix.diagonal_map (iterate_map_zero _ _), Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal]
    exact congrArg _ (funext fun i => (phi i).trans ((Algebra.smul_def _ _).trans (mul_comm _ _)))

end Ch
open Ch

namespace Base
variable {χ ψ : F.H →ₜ* (Qp p)ˣ} {a b : Γ p → ℤ} {x y : Qp p}

theorem isSen_weight (χ : F.H →ₜ* (Qp p)ˣ) (γ : Γ p) : IsSen (F.charRep χ) γ (X - C (F.weight χ γ)) := by
  refine Classical.epsilon_spec (p := fun k => IsSen (F.charRep χ) γ (X - C k)) ?_
  obtain ⟨P, Θ, h, -⟩ := (lawSMain p).ex _ _ _ γ (isRepL_charRep χ)
  exact ⟨γ (-Θ 0 0), Θ, h, by simp [Matrix.charpoly]⟩

theorem weight_eq {γ : Γ p} (h : IsSen (F.charRep χ) γ (X - C x)) : F.weight χ γ = x := by
  simpa using (lawSMain p).uq _ _ _ _ _ (isSen_weight χ γ) h

theorem isSen_smul {ρ τ : LRep p n} {γ : Γ p} {P : (Qp p)[X]} (χ : F.H →ₜ* (Qp p)ˣ)
    (e : ∀ g : F.H, (τ g).val = (χ g).val • (ρ g).val) (h : IsSen ρ γ P) : IsSen τ γ (P.comp (X - C (F.weight χ γ))) :=
  isSen_twist F.isOpen (fun g hg => by rw [charRep_apply χ ⟨g, hg⟩]; exact e ⟨g, hg⟩) (isSen_weight χ γ) h

theorem weight_mul (χ ψ : F.H →ₜ* (Qp p)ˣ) (γ : Γ p) : F.weight (χ * ψ) γ = F.weight χ γ + F.weight ψ γ :=
  weight_eq (by simpa [sub_sub] using isSen_smul (τ := F.charRep (χ * ψ)) χ (fun g => by ext; simp) (isSen_weight ψ γ))

@[simp] theorem weight_one (γ : Γ p) : F.weight 1 γ = 0 := by simpa using weight_mul (F := F) 1 1 γ

theorem weight_inv (χ : F.H →ₜ* (Qp p)ˣ) (γ : Γ p) : F.weight χ⁻¹ γ = -F.weight χ γ := by
  rw [eq_neg_iff_add_eq_zero, ← weight_mul, inv_mul_cancel, weight_one]

theorem weight_coset (χ : F.H →ₜ* (Qp p)ˣ) (γ : Γ p) (g : F.H) : F.weight χ (γ * g) = F.weight χ γ :=
  weight_eq (((lawSMain p).dep _ _ _ _ _ (isRepL_charRep χ) g g.2).2 (isSen_weight χ γ))

theorem exists_of_crys {θ : Γ p → (Qp p)ˣ} (le : F.H ≤ H) (hc : Crys H (dgL fun _ : Fin 1 => θ))
    (wt : ∀ γ, HasHT H (dgL fun _ : Fin 1 => θ) γ {a γ}) : ∃ χ x, F.IsCrysChar χ a x ∧ ∀ g, χ g = θ g := by
  obtain ⟨m, c⟩ := (isLocalRep_diagonal_iff.1 hc.1).2 0
  let χ := mkChar (F := F) (.mk' (θ ·) fun g h => m g (le g.2) h (le h.2)) (c.comp_continuous continuous_subtype_val fun g => le g.2)
  have e : ∀ g ∈ F.H, F.charRep χ g = 1 * dgL (fun _ : Fin 1 => θ) (1⁻¹ * g * 1) * 1⁻¹ := fun g hg => by
    simp only [inv_one, one_mul, mul_one]
    ext i j
    rw [charRep_apply χ ⟨g, hg⟩, Subsingleton.elim i j]
    exact (Matrix.diagonal_apply_eq (fun _ => (θ g).val) j).symm
  obtain ⟨A, hA⟩ := (EichlerShimuraIwahori.laws_holds p).ex _ _ _ _ (rd F)
    (((PadicHodge.local_admissibility_laws p).res _ H _ _ _ 1 1 F.isOpen (fun g hg => by simpa using le hg) e).1 hc)
  refine ⟨χ, A 0 0, ⟨by rwa [← PeriodModule.UnramifiedPowerCharacter.m1_scal], fun γ => weight_eq ?_⟩, fun _ => rfl⟩
  obtain ⟨k, -, h1, h2⟩ := exists_weight hc γ
  obtain rfl : k = a γ := Multiset.singleton_inj.1 (Multiset.ext.2 fun i => (h1 i).trans (wt γ i).symm)
  exact (lawSMain p).res _ _ _ _ 1 1 _ _ F.isOpen e ⟨H, hc.1⟩ (by rwa [mul_one])

theorem isCrysChar_of_unramified (h : ∀ g : F.H, Deg g.val 0 0 → χ g = 1) : F.IsCrysChar χ 0 (χ F.frob) := by
  have u : ∀ g ∈ F.H, Deg g 0 0 → F.charRep χ g = 1 := fun g hg d => by
    ext i j
    rw [charRep_apply χ ⟨g, hg⟩, h ⟨g, hg⟩ d, Subsingleton.elim i j]
    simp
  obtain ⟨c, w⟩ := crystalline_weight_zero_of_unramified p _ _ _ (isRepL_charRep χ) u
  obtain ⟨χ', x, h', e⟩ := exists_of_crys (F := F) (a := 0) le_rfl c w
  obtain rfl : χ' = χ := ContinuousMonoidHom.ext fun g => by simp [e]
  have := (EichlerShimuraIwahori.laws_holds p).unr _ _ _ _ _ (rd F) c.1 u F.frob.2 F.deg_frob
  rw [PeriodModule.UnramifiedPowerCharacter.m1_scal (F.charRep χ' _).val, charRep_apply] at this
  exact ⟨this, h'.weight⟩

namespace IsCrysChar

theorem crys (h : F.IsCrysChar χ a x) : Crys F.H (F.charRep χ) := ⟨isRepL_charRep χ, h.root.imp fun _ => And.left⟩

theorem weights_charRep_of_isCrysChar (h : F.IsCrysChar χ a x) (γ : Γ p) : PhiModuleTheory.T.DBs (F.charRep χ) γ ![a γ] := by
  obtain ⟨k, h1, -, h2⟩ := exists_weight h.crys γ
  rwa [Int.cast_injective ((h.weight γ).symm.trans (weight_eq h2))]

theorem hasHodgeTateWeights_charRep_of_isCrysChar (h : F.IsCrysChar χ a x) (γ : Γ p) : HasHT F.H (F.charRep χ) γ {a γ} := by
  simpa using ((PhiModuleTheory.T.deRhamBasis_laws p).hb _ _ _ _ (h.weights_charRep_of_isCrysChar γ)).has h.crys.1

theorem coset (h : F.IsCrysChar χ a x) (γ : Γ p) (g : F.H) : a (γ * g) = a γ := by
  simpa [h.weight] using weight_coset χ γ g

theorem ne_zero (h : F.IsCrysChar χ a x) : x ≠ 0 := fun e => ((EichlerShimuraIwahori.laws_holds p).unit _ _ _ _ _ h.root).ne_zero (by rw [e, map_zero])

theorem one : F.IsCrysChar 1 0 1 := isCrysChar_of_unramified fun _ _ => rfl

theorem mul (hχ : F.IsCrysChar χ a x) (hψ : F.IsCrysChar ψ b y) : F.IsCrysChar (χ * ψ) (a + b) (x * y) := by
  refine ⟨?_, fun γ => by simp [weight_mul, hχ.weight, hψ.weight]⟩
  have := (EichlerShimuraIwahori.laws_holds p).tw _ _ _ (F.charRep (χ * ψ)) _ _ _ _ (fun g hg => by lift g to F.H using hg; ext; simp) hψ.root hχ.root
  rwa [PeriodModule.UnramifiedPowerCharacter.m1_scal (x • _)] at this

theorem unique (h : F.IsCrysChar χ a x) (h' : F.IsCrysChar χ b y) : a = b ∧ x = y :=
  ⟨funext fun γ => Int.cast_injective ((h.weight γ).symm.trans (h'.weight γ)),
    PeriodModule.NearTrivialCharacterContinuity.frobeniusMatrix_scalar_unique (EichlerShimuraIwahori.laws_holds p) F.isOpen (rd F) h.root h'.root⟩

theorem inv (hχ : F.IsCrysChar χ a x) : F.IsCrysChar χ⁻¹ (-a) x⁻¹ := by
  obtain ⟨A, hA⟩ := (EichlerShimuraIwahori.laws_holds p).ex _ _ _ _ (rd F) (((PadicHodge.local_admissibility_laws p).dual _ _ _ (F.charRep χ⁻¹) fun g (hg : g ∈ F.H) => by
    lift g to F.H using hg
    simp [charRep, dgL]).1 hχ.crys)
  have h : F.IsCrysChar χ⁻¹ (-a) (A 0 0) := ⟨by rwa [← PeriodModule.UnramifiedPowerCharacter.m1_scal], fun γ => by simp [weight_inv, hχ.weight]⟩
  have := h.mul hχ
  rw [inv_mul_cancel] at this
  rwa [eq_inv_of_mul_eq_one_left (this.unique one).2] at h

theorem div (hχ : F.IsCrysChar χ a x) (hψ : F.IsCrysChar ψ b y) : F.IsCrysChar (χ / ψ) (a - b) (x / y) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg]
  exact hχ.mul hψ.inv

theorem prod {ι : Type} (s : Finset ι) {χ : ι → F.H →ₜ* (Qp p)ˣ} {a : ι → Γ p → ℤ} {x : ι → Qp p}
    (h : ∀ i, F.IsCrysChar (χ i) (a i) (x i)) : F.IsCrysChar (∏ i ∈ s, χ i) (∑ i ∈ s, a i) (∏ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => exact one
  | cons i s _ ih => simpa only [Finset.prod_cons, Finset.sum_cons] using (h i).mul ih

theorem pow (h : F.IsCrysChar χ a x) (m : ℕ) : F.IsCrysChar (χ ^ m) (m • a) (x ^ m) := by
  simpa only [Finset.prod_const, Finset.sum_const, Finset.card_range] using prod (Finset.range m) fun _ => h

theorem zpow (h : F.IsCrysChar χ a x) (m : ℤ) : F.IsCrysChar (χ ^ m) (m • a) (x ^ m) := by
  obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using h.pow m
  · simpa using (h.pow m).inv

theorem unramified (h : F.IsCrysChar χ 0 x) (g : F.H) (d : Deg g.val 0 0) : χ g = 1 := by
  simpa using PhiModuleTheory.P.WeightZeroCharacterUnramified.unr_one h.crys h.hasHodgeTateWeights_charRep_of_isCrysChar g.2 d

theorem apply_frob (h : F.IsCrysChar χ 0 x) : (χ F.frob).val = x := ((isCrysChar_of_unramified h.unramified).unique h).2

theorem eq_of_frob (hχ : F.IsCrysChar χ a x) (hψ : F.IsCrysChar ψ a y) (e : χ F.frob = ψ F.frob) : χ = ψ := by
  have h := hχ.mul hψ.inv
  rw [add_neg_cancel] at h
  refine DFunLike.coe_injective ((map_continuous χ).ext_on F.dense_weil (map_continuous ψ) ?_)
  rintro _ ⟨i, m, d, rfl⟩
  simp only [map_mul, map_pow, e, show χ i = ψ i from mul_inv_eq_one.1 (h.unramified i d)]

theorem eq_iff (hχ : F.IsCrysChar χ a x) (hψ : F.IsCrysChar ψ b y) : χ = ψ ↔ a = b ∧ x = y := by
  refine ⟨fun e => hχ.unique (e ▸ hψ), ?_⟩
  rintro ⟨rfl, rfl⟩
  have h := hχ.mul hψ.inv
  rw [add_neg_cancel, mul_inv_cancel₀ hχ.ne_zero] at h
  exact hχ.eq_of_frob hψ (mul_inv_eq_one.1 (Units.ext h.apply_frob))

theorem norm (hχ : F.IsCrysChar χ a x) : ‖x‖ ^ F.d = ‖(p : Qp p)‖ ^ (F.f * ∑ᶠ τ : Γ p ⧸ F.H, a τ.out) := by
  let := Fintype.ofFinite (Γ p ⧸ F.H)
  have := PeriodModule.CharacterWeightSlope.slope_w (EichlerShimuraIwahori.slope1T p) F.isOpen (rd F) hχ.crys hχ.root
    (T := Finset.univ.map ⟨fun τ : Γ p ⧸ F.H => τ.out, Quotient.out_injective⟩) (fun δ => ?_) a (fun δ δ' e => ?_) hχ.weights_charRep_of_isCrysChar
  · rw [Finset.card_map, Finset.sum_map] at this
    rwa [finsum_eq_sum_of_fintype, d, Subgroup.index, Nat.card_eq_fintype_card]
  · refine ⟨(δ : Γ p ⧸ F.H).out, ⟨Finset.mem_map.2 ⟨δ, Finset.mem_univ _, rfl⟩, by simp [sameK_iff]⟩, fun γ ⟨h, e⟩ => ?_⟩
    obtain ⟨τ, -, rfl⟩ := Finset.mem_map.1 h
    simp [(sameK_iff _ _).1 e]
  · simpa using (hχ.coset δ ⟨_, QuotientGroup.eq.1 ((sameK_iff _ _).1 e)⟩).symm

theorem exists_period (h : F.IsCrysChar χ a x) : ∃ y : EichlerShimuraIwahori.BQ p, IsUnit y ∧ (∀ g : F.H, (χ g).val • algClosureTensorMap (σB g.val) y = y) ∧
    (algClosureTensorMap (φB (p := p)))^[F.f] y = x • y := by
  obtain ⟨W, h1, h2⟩ := h.root
  refine ⟨W.val 0 0, Matrix.det_fin_one W.val ▸ Matrix.isUnits_det_units W, fun g => ?_, ?_⟩
  · have := congrFun₂ (h1 g g.2) 0 0
    rwa [act, Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, charRep_apply, ← Algebra.smul_def] at this
  · have := congrFun₂ h2 0 0
    rwa [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.map_apply, mul_comm, ← Algebra.smul_def] at this

theorem phi_period (h : F.IsCrysChar χ a x) {y : EichlerShimuraIwahori.BQ p} (gal : ∀ g : F.H, (χ g).val • algClosureTensorMap (σB g.val) y = y) :
    (algClosureTensorMap (φB (p := p)))^[F.f] y = x • y := by
  obtain ⟨v, u, h1, h2⟩ := h.exists_period
  obtain ⟨c, rfl⟩ : v ∣ y := u.dvd
  have : (algClosureTensorMap (φB (p := p)))^[F.f] c = c := (EichlerShimuraIwahori.fixPhi p _ _ F.isOpen (rd F)).1 c fun g hg => u.mul_left_cancel (by
    have := gal ⟨g, hg⟩
    rwa [map_mul, ← smul_mul_assoc, h1] at this)
  rw [iterate_map_mul, h2, this, smul_mul_assoc]

theorem exists_period_plus (h : F.IsCrysChar χ a x) (pos : ∀ γ, 0 ≤ a γ) : ∃ y ∈ plus p, IsUnit y ∧
    (∀ g : F.H, (χ g).val • algClosureTensorMap (σB g.val) y = y) ∧ (algClosureTensorMap (φB (p := p)))^[F.f] y = x • y := by
  obtain ⟨y, m, u, gal⟩ := exists_unit_plus h.crys h.hasHodgeTateWeights_charRep_of_isCrysChar pos
  have gal (g : F.H) : (χ g).val • algClosureTensorMap (σB g.val) y = y := charRep_apply χ g 0 0 ▸ gal g g.2
  exact ⟨y, m, u, gal, h.phi_period gal⟩

end IsCrysChar

theorem exists_single (τ : Γ p ⧸ F.H) : ∃ χ x, F.IsCrysChar χ (fun γ => if (γ : Γ p ⧸ F.H) = τ then 1 else 0) x := by
  obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective τ
  let K := IntermediateField.fixedField F.H
  have : FiniteDimensional ℚ_[p] K := (InfiniteGalois.isOpen_iff_finite K).1 (by rw [PeriodModule.FrobeniusSlopePoint.fix_eq F.isOpen]; exact F.isOpen)
  obtain ⟨θ, c, -, w⟩ := PeriodModule.CharacterWeightSlope.wt1 (IntermediateField.normalClosure ℚ_[p] K (Qp p)) F.H F.isOpen
    (fun x hx γ => (γ.toAlgHom.comp K.val).fieldRange_le_normalClosure ⟨⟨x, fun g => hx g g.2⟩, rfl⟩) δ
  refine (exists_of_crys le_rfl c fun γ => ?_).imp fun _ => Exists.imp fun _ => And.left
  have := ((PhiModuleTheory.T.deRhamBasis_laws p).hb _ _ _ _ (w γ)).has c.1
  have e := sameK_iff (F := F) γ δ
  unfold Classicality.SameFixedFieldEmbedding at e
  simp only [e] at this
  simpa [PeriodModule.chL] using this

theorem eq_sum_single [Fintype (Γ p ⧸ F.H)] (ha : ∀ γ, ∀ g ∈ F.H, a (γ * g) = a γ) :
    a = ∑ τ : Γ p ⧸ F.H, a τ.out • fun γ : Γ p => if (γ : Γ p ⧸ F.H) = τ then (1 : ℤ) else 0 := by
  ext γ
  obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul F.H γ
  simp [e, ha]

theorem exists_isCrysChar (ha : ∀ γ, ∀ g ∈ F.H, a (γ * g) = a γ) : ∃ χ x, F.IsCrysChar χ a x := by
  let := Fintype.ofFinite (Γ p ⧸ F.H)
  choose χ x h using F.exists_single
  rw [eq_sum_single ha]
  exact ⟨_, _, .prod _ fun τ => (h τ).zpow _⟩

end Base
end ArtinAllFields.SL.Loc
