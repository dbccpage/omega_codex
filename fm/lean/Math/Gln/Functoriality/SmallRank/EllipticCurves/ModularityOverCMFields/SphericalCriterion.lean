import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.IntermediateStatements
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.AutomorphicInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.LocalFactors
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentParameters
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ModularityOverCMFields.SphericalOfUnramifiedCharacter₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

theorem nu_pt (x : Pt) (z : ℂ) : nu (ptV x.k x.v) z = nu x z := MonoidHom.ext fun a => Units.ext (by
  exact (E.coe_normQuasicharacter (x := ptV x.k x.v) z a).trans ((congrArg (· ^ _) ((SupportCharacterSeparation.qc (ptV x.k x.v)).trans (SupportCharacterSeparation.qc x).symm)).trans
    (E.coe_normQuasicharacter (x := x) z a).symm))

theorem map_character_nu_point_eq (x : Pt) (Y : Multiset ℂ) :
    (Y.map fun z => ch (nu (ptV x.k x.v) z) : Multiset (Cl (ptV x.k x.v))) = (Y.map fun z => ch (nu x z) : Multiset (Cl x)) :=
  Multiset.map_congr rfl fun z _ => congrArg (fun χ : Chr x => ch χ) (nu_pt x z)

theorem weilCharacter_map_nu_eq_sum (S : SupercuspidalCorrespondenceExists) (x : Pt) (Y : Multiset ℂ) :
    LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum x (Y.map fun z => ch (nu x z)) = (Y.map fun z => chQ x (nu x z)).sum := by
  obtain ⟨s, hs⟩ := S x
  rw [LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum, Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_ch_eq_chQ S hs (nu_cont z))

theorem weilCharacter_eq_cuspidalSupport (S : SupercuspidalCorrespondenceExists) (x : Pt) (A : Isob x.k) : LocalLanglandsCorrespondence.wI x A = LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum x (isobaricSupport A x.v) :=
  LocalLanglandsCorrespondence.rect.isobaricChar_eq_sum_isobaricSupport S AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds (LocalLanglandsCorrespondence.recS LocalLanglandsCorrespondence.galA) x A

theorem spherical_of_unramified_weilCharacter (S : SupercuspidalCorrespondenceExists) (x : Pt) (A : Isob x.k) (Y : Multiset ℂ) (hY : ∀ z ∈ Y, |z.re| < 1 / 2)
    (e : LocalLanglandsCorrespondence.wI x A = (Y.map fun z => chQ x (nu x z)).sum) :
    SphI A x.v ∧ satI A x.v = Y.map fun z => (SymplecticTransfer.qv x.v : ℂ) ^ (-z) := by
  refine BaseChangeAndInduction.TwistActionPoleCount.sph_of AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds x.v Y hY (Eq.trans ?_ (map_character_nu_point_eq x Y).symm)
  refine CMBaseChange.weilCharacter_injective LocalLanglandsCorrespondence.galA S (x := x) (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds A x.v) (fun a m => ?_) ?_
  · obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
    exact cuspidal_charClass (nu_cont z)
  · exact (weilCharacter_eq_cuspidalSupport S x A).symm.trans (e.trans (weilCharacter_map_nu_eq_sum S x Y).symm)

theorem exists_wI_eq_sum_chQ_of_spherical (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (x : Pt) (A : Isob x.k) (uA : AutomorphicTensorProduct.Unit A) (s : SphI A x.v) :
    ∃ Y : Multiset ℂ, (∀ z ∈ Y, |z.re| < 1 / 2) ∧ LocalLanglandsCorrespondence.wI x A = (Y.map fun z => chQ x (nu x z)).sum := by
  obtain ⟨Y, a, b⟩ := TotallyRealFunctoriality.exists_unramified_exponents_lt_half I.glob I.exp A x.v uA s
  exact ⟨Y, a, (weilCharacter_eq_cuspidalSupport S x A).trans ((congrArg (LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum x) (b.trans (map_character_nu_point_eq x Y))).trans (weilCharacter_map_nu_eq_sum S x Y))⟩

theorem res_nu {x y : Pt} (l : x.IsLocalExtension y) (Y : Multiset ℂ) :
    restrictConjCharacter y.W 1 (Y.map fun z => chQ x (nu x z)).sum = (Y.map fun z => chQ y (nu y z)).sum := by
  induction Y using Multiset.induction_on with
  | empty => funext g; simp [restrictConjCharacter, subgroupExtendByZero₃]
  | cons z Y ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ← ih, ← SupportCharacterSeparation.absValuePow_comp_localNorm l,
      ← LocalLanglandsCorrespondence.ga.restrict_reciprocityChar_eq_comp_norm l _ l.1]
    funext g; simp only [restrictConjCharacter, subgroupExtendByZero₃, Pi.add_apply]; split_ifs <;> simp

theorem sph_up (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) {A : Isob k} {A' : Isob K}
    (uA : AutomorphicTensorProduct.Unit A) (r : TotallyRealFunctoriality.IsWeilRestriction A A') (P hP) (s : SphI A (PolarisedDeformation.pt k P hP).v) : SphI A' (PolarisedDeformation.pt K P hP).v := by
  obtain ⟨Y, a, b⟩ := exists_wI_eq_sum_chQ_of_spherical I S (PolarisedDeformation.pt k P hP) A uA s
  refine (spherical_of_unramified_weilCharacter S (PolarisedDeformation.pt K P hP) A' Y a ?_).1
  rw [r P hP, b]
  exact res_nu (x := PolarisedDeformation.pt k P hP) (y := PolarisedDeformation.pt K P hP) ⟨h, rfl⟩ Y

theorem wI_eq_zero_of_notMem₂ (S : SupercuspidalCorrespondenceExists) (x : Pt) (A : Isob x.k) {g : G} (hg : g ∉ x.W) : LocalLanglandsCorrespondence.wI x A g = 0 := by
  obtain ⟨ρ, -, e⟩ := ((LocalLanglandsCorrespondence.recS LocalLanglandsCorrespondence.galA S x).2 (LocalLanglandsCorrespondence.parI x A) 0).2.2.2
  exact (congrFun e g).trans (dif_neg hg)

theorem sum_ap (Y : Multiset ℂ) (f : ℂ → G → ℂ) (g : G) : (Y.map f).sum g = (Y.map fun z => f z g).sum := by
  induction Y using Multiset.induction_on with
  | empty => rfl
  | cons z Y ih => simp [ih]

theorem sph_of_unit (S : SupercuspidalCorrespondenceExists) (x : Pt) (A : Isob x.k) (s : Multiset ℂ) (hs : ∀ α ∈ s, ‖α‖ = 1)
    (e : ∀ g ∈ x.W, LocalLanglandsCorrespondence.wI x A g = (s.map (· ^ (-deg x.k x.P g))).sum) : SphI A x.v ∧ satI A x.v = s := by
  have q1 := AutomorphicRepresentationsGL.Gl.one_lt_q x
  have l : (Real.log x.q : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos q1).ne'
  have q0 : (x.q : ℂ) ≠ 0 := by
    have : (x.q : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  let f : ℂ → ℂ := fun α => -(Complex.log α / (Real.log x.q : ℂ))
  have hf : ∀ α ∈ s, (x.q : ℂ) ^ (-f α) = α := fun α m => by
    have a0 : α ≠ 0 := fun z => by simpa [z] using hs α m
    rw [neg_neg, Complex.cpow_def_of_ne_zero q0, ← Complex.natCast_log, mul_div_cancel₀ _ l, Complex.exp_log a0]
  obtain ⟨a, b⟩ := spherical_of_unramified_weilCharacter S x A (s.map f) (fun z m => by
    obtain ⟨α, m', rfl⟩ := Multiset.mem_map.1 m
    rw [Complex.neg_re, Complex.div_ofReal_re, Complex.log_re, hs α m']; simp) (funext fun g => by
    rw [sum_ap, Multiset.map_map]
    by_cases hg : g ∈ x.W
    · rw [e g hg]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun α m => by
        rw [Function.comp, SolubleTowers.UnramifiedConstituents.character_normPow_eq_pow_neg_deg _ hg, hf α m])
    · rw [wI_eq_zero_of_notMem₂ S x A hg]
      exact (Multiset.sum_eq_zero fun c m => by
        obtain ⟨α, -, rfl⟩ := Multiset.mem_map.1 m
        exact dif_neg hg).symm)
  refine ⟨a, b.trans ?_⟩
  rw [Multiset.map_map]
  exact (Multiset.map_congr rfl fun α m => by rw [Function.comp, ← SupportCharacterSeparation.qc x, hf α m, id]).trans (Multiset.map_id s)
end ModularityOverCMFields.SphericalOfUnramifiedCharacter₂
end
end
section
open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ModularityOverCMFields
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct
open PolarisedDeformation (pt)

theorem exC (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (X : TotallyRealFunctoriality.X2) : SphericalBaseChangeExactCM := by
  intro k K _ _ _ _ h A A' uA uA' _ W P hP
  have up := SphericalOfUnramifiedCharacter₂.sph_up I S h uA ((X k K h (Or.inr inferInstance) (Or.inr inferInstance) A A' uA uA').1 W) P hP
  have dn := TotallyRealModularity.exS I S T X k K h A A' (Or.inr inferInstance) (Or.inr inferInstance) uA uA' W P hP
  exact ⟨up, fun l => ⟨fun s => (dn l s).1, fun s => (dn l (up s)).2.symm⟩⟩

theorem spherical_satake_of_unramified_weilCharacter (S : SupercuspidalCorrespondenceExists) {K : Fld} [NumberField K] (A : Isob K) (P : Ideal Zb) (hP : P.IsMaximal) (s : Multiset ℂ)
    (hs : ∀ α ∈ s, ‖α‖ = 1) (e : ∀ g ∈ (pt K P hP).W, LocalLanglandsCorrespondence.wI (pt K P hP) A g = (s.map (· ^ (-WeilDeligneTheory.deg K P g))).sum) :
    SphI A (pt K P hP).v ∧ satI A (pt K P hP).v = s := SphericalOfUnramifiedCharacter₂.sph_of_unit S (pt K P hP) A s hs e

theorem tempered_at_spherical_place_of_rank_le_five (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} (π : Cusp k (Fin n))
    (h0 : 0 < n) (h5 : n ≤ 5) (hu : π.Unitary) (v) (s : (π.loc v).Sph) : ∀ α ∈ sat (π.loc v), ‖α‖ = 1 := by
  obtain ⟨F₀, L, _, _, a, b, ss⟩ := SolubleTowers.Tw.adm_cm k inferInstance
  have T : TotallyRealAndCMFunctoriality.Tempered (⟨⟨n, π⟩, h0, hu⟩ : UC k) := C.c3b F₀ k L a b ss _ h5
  intro α m
  exact ((((TotallyRealFunctoriality.smf I S).2 k (cf π h0) v hu).2.2.2 s).1 (T.1 v)).2 α (Multiset.mem_bind.2 ⟨_, Multiset.mem_singleton_self _, m⟩)

theorem weightZeroTempered_of_supercuspidalCorrespondence (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (hC : TotallyRealAndCMFunctoriality.FunctorialityTheorems) : WeightZeroTempered := by
  rintro F _ _ π ⟨hu, -, hc⟩ P hP ⟨_, s⟩
  have t := tempered_at_spherical_place_of_rank_le_five I S hC π two_pos (by omega) hu _ s
  have p := PolarisedDeformation.kj.prod_sat I.glob π two_pos hc s
  obtain ⟨α, β, e⟩ := Multiset.card_eq_two.1 (BaseChangeAndInduction.UnitarityOfLifts.card_sat I.glob π two_pos _ s)
  have p1 : α * β = 1 := by
    have o : (Hecke.one F).loc (pt F P hP).v = 1 := by
      have := Classical.epsilon_spec (p := fun c : (AdelicSymplecticBasics.Fv F (pt F P hP).v)ˣ →* ℂˣ => ∀ x, c x = 1) ⟨1, fun _ => rfl⟩
      ext x
      simpa [Hecke.one, Hecke.loc] using this x
    rw [e, o] at p
    simpa using p
  have a1 : ‖α‖ = 1 := t α (by simp [e])
  have b : β = (starRingEnd ℂ) α := by
    rw [← Complex.inv_eq_conj a1]; exact (eq_inv_of_mul_eq_one_right p1)
  refine ⟨√(GaloisComparison.qq F P) * (2 * α.re), ?_, ?_⟩
  · rw [TotallyRealModularity.hp2, e, b]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
    have := Complex.add_conj α
    have k : ∀ a b : ℂ, ((X - C a) * (X - C b)).coeff 1 = -(a + b) := fun a b => by
      rw [show (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) by rw [C_add, C_mul]; ring]
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_one, coeff_C]; simp
    rw [k]
    push_cast at this ⊢
    linear_combination -((√(GaloisComparison.qq F P) : ℝ) : ℂ) * this
  · have r : α.re ^ 2 ≤ 1 := by
      have := Complex.abs_re_le_norm α
      rw [a1] at this
      exact (sq_le_one_iff_abs_le_one _).2 this
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [Nat.cast_nonneg (α := ℝ) (GaloisComparison.qq F P)]
end ModularityOverCMFields
end
end
