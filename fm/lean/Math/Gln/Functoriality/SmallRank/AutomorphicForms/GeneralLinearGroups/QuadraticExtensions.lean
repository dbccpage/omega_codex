import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.GlobalInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.QuadraticBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.GaloisModel
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Conjugation
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.DyadicPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.GaloisCharacters
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquarePoles
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AutomorphicInduction
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquareTempered
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.WhittakerComponents
import Gln.Functoriality.SmallRank.Assembly.GlobalComparison.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.PadicHodgeProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.ModelComparison.CasimirLaplacian
import Gln.Functoriality.SmallRank.Assembly.AnalyticHypotheses.FourierJacobiUniqueness
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.MetaplecticExistence
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.PoissonSummation
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.Main
import Gln.Functoriality.SmallRank.Assembly.MainTheorems.LogicalStructure
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc WeilDeligneTheory
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k} {n m : ℕ}
lemma Z_tr' {x y : Pt} {s : G} (e : y.P = s • x.P) (h : GaloisRepresentationBasics.Tr s x.k y.k) (φ : Par x) (t g) :
    Z y (resP x y s φ) t g = Z x φ t (s⁻¹ * g * s) := by
  by_cases hg : g ∈ y.W
  · exact GaloisRepresentationBasics.Z_tr e h φ t hg
  · rw [Z_not _ _ _ hg, Z_not _ _ _ fun x => hg ((GaloisRepresentationBasics.trW e h).2 x)]
lemma Z_res1 (h : k ≤ k') {Q} (hQ : Q.IsMaximal) (φ : Par (ptk k Q hQ)) (t) {g} (hg : g ∈ Gal k') :
    Z (ptk k' Q hQ) (resP (ptk k Q hQ) (ptk k' Q hQ) 1 φ) t g = Z (ptk k Q hQ) φ t g := by
  have o : Ov (ptk k Q hQ) (ptk k' Q hQ) 1 := ⟨h, one_mem _, (one_smul _ _).symm⟩
  refine (Z_res weil o φ t g).trans ?_
  by_cases x : g ∈ (ptk k' Q hQ).W
  · rw [restrictConjCharacter_of_mem x]; simp
  · rw [restrictConjCharacter_of_not_mem x, Z_not _ _ _ fun y => x ?_]
    rw [o.eqW weil]; exact ⟨y, hg⟩
lemma Z_chi (x : Pt) (χ : Gal x.k →* ℂˣ) {N : Fld} (fN : FiniteDimensional ℚ N)
    (h : ∀ g : Gal x.k, (g : G) ∈ Gal N → χ g = 1) (t) {g} (hg : g ∈ x.W) :
    Z x (parameterOfCharacter x (restrictConjCharacter x.W 1 (subgroupExtendByZero₃ fun g => (χ g : ℂ)))) t g = χ ⟨g, ((weil.le _).2 hg).2⟩ := by
  let ψ : x.W →* ℂ := (Units.coeHom ℂ).comp (χ.comp (Subgroup.inclusion fun g hg => ((weil.le _).2 hg).2))
  have h1 : ∀ g : x.W, (g : G) ∈ Gal N → ψ g = 1 := fun g hg => congrArg Units.val (h ⟨g, _⟩ hg)
  have e : restrictConjCharacter x.W 1 (subgroupExtendByZero₃ fun g => (χ g : ℂ)) = subgroupExtendByZero₃ ψ := by
    unfold restrictConjCharacter; congr 1; funext g
    rw [inv_one, one_mul, mul_one]; exact subgroupExtendByZero_of_mem₂ _ ((weil.le _).2 g.2).2
  have b : IsSmoothCharacterBounded False x.k x.P 1 (subgroupExtendByZero₃ ψ) := ⟨twR ψ 1, ⟨N, fN, fun g _ hg => by simp [twistRep_apply₅, h1 g hg]⟩,
    False.elim, by unfold ch; congr 1; funext g; simp [twistRep_apply₅]⟩
  rw [e, invariant_parameterOfCharacter weil _ b, subgroupExtendByZero_of_mem₂ _ hg]; rfl
variable (C : CycExt k k' 2 s σ η)
include C
lemma mul_mem2 {a b : G} (ha : a ∈ Gal k) (hb : b ∈ Gal k) : a * b ∈ Gal k' ↔ (a ∈ Gal k' ↔ b ∈ Gal k') := by
  obtain ⟨ξ, h, -⟩ := C.hom
  refine (h (⟨a, ha⟩ * ⟨b, hb⟩)).symm.trans ?_
  rw [← h ⟨a, ha⟩, ← h ⟨b, hb⟩, map_mul]
  generalize ξ _ = x, ξ _ = y
  revert x y; decide
lemma s_not : s ∉ Gal k' := fun x => by
  obtain ⟨ξ, h, h'⟩ := C.hom
  rw [(h ⟨s, C.mem⟩).2 x] at h'; revert h'; decide
lemma reps_one_pair : Reps (Gal k) (Gal k') ![1, s] where
  mem t := by fin_cases t <;> simp [C.mem]
  ex g hg := by
    by_cases x : g ∈ Gal k'
    · exact ⟨0, by simpa using x⟩
    · exact ⟨1, (mul_mem2 C (inv_mem C.mem) hg).2 (by simp [x, s_not C])⟩
  inj a b x := by fin_cases a <;> fin_cases b <;> simp_all [s_not C]
lemma tr2 {u : G} (hu : u ∈ Gal k) : GaloisRepresentationBasics.Tr u k' k' := fun g => by
  by_cases hg : g ∈ Gal k
  · rw [mul_mem2 C (mul_mem hu hg) (inv_mem hu), mul_mem2 C hu hg, inv_mem_iff]; tauto
  · exact iff_of_false (fun x => hg (Gal_anti C.le x)) fun x => hg (by
      simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hu) (Gal_anti C.le x)) hu)
lemma Tg_indFin_quadratic (φ : Fam k') (t) {Q} (hQ : Q.IsMaximal) (g) : TransportedLocalInvariant (indFin C.le φ) t Q g =
    if g ∈ Gal k' then TransportedLocalInvariant φ t Q g + TransportedLocalInvariant φ t (s⁻¹ • Q) (s⁻¹ * g * s) else 0 := by
  rw [Tg_indFin_eq_sum_reps _ _ _ hQ (reps_one_pair C), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, one_smul, one_mul, mul_one]
  split_ifs with x
  · rfl
  · rw [Tg_eq_zero_of_not_mem_gal _ _ hQ x, Tg_eq_zero_of_not_mem_gal _ _ (WeilDeligneTheory.max_smul _ hQ) fun y => x ((tr2 C (inv_mem C.mem) g).2 (by simpa using y)),
      add_zero]
lemma eta_spec (hA : T.ArtinFiniteOrderGaloisToHeckeCharacter) : η.cusp.Unitary ∧ ∃ χ : Gal k →* ℂˣ,
    (∀ g : Gal k, (χ g : ℂ) = if (g : G) ∈ Gal k' then 1 else -1) ∧
    (∀ P hP, parameterOfQuasicharacter (ptk k P hP) (η.loc (ptk k P hP).v) =
      parameterOfCharacter (ptk k P hP) (restrictConjCharacter (WW k P) 1 (subgroupExtendByZero₃ fun g => (χ g : ℂ)))) ∧
    ∀ (w : RP k) (c : Gal k), IsConjAt k w.1 c → η.re w (-1) = χ c ∧ ∀ y : ℝˣ, 0 < (y : ℝ) → η.re w y = 1 := by
  obtain ⟨χ, h1, h2⟩ := C.eta
  obtain ⟨η', a1, ⟨m, m0, a2⟩, -, a3, a4⟩ := hA.2 k χ k' inferInstance fun g => (h1 g).2
  obtain rfl : η = η' := Hecke.ext' fun x => by rw [h2 x, a1 x]
  refine ⟨η.unitary_fin m0 a2, χ, fun g => ?_, a3, a4⟩
  split_ifs with x
  · rw [(h1 g).2 x]; rfl
  · have : (χ g : ℂ) * χ g = 1 := by
      rw [← Units.val_mul, ← map_mul, (h1 _).2 ((mul_mem2 C g.2 g.2).2 Iff.rfl)]; rfl
    exact (mul_self_eq_one_iff.1 this).resolve_left fun e => x ((h1 g).1 (Units.ext e))
variable (O : T.ParOps) (hA : T.ArtinFiniteOrderGaloisToHeckeCharacter)
include O hA
lemma Tg_fam_tw_quadratic (π : Cusp k (Fin n)) (t) {Q} (hQ : Q.IsMaximal) (g) : TransportedLocalInvariant (fam (π.tw η)) t Q g =
    if g ∈ Gal k' then TransportedLocalInvariant (fam π) t Q g else -TransportedLocalInvariant (fam π) t Q g := by
  obtain ⟨-, χ, h1, h2, -⟩ := eta_spec C hA
  rw [Tg_fam_eq_Z_par O _ _ hQ, Tg_fam_eq_Z_par O _ _ hQ, (O n (ptk k Q hQ) π).2.1, z_tenP weil, h2]
  by_cases hg : g ∈ (ptk k Q hQ).W
  · refine (congrArg _ ((Z_chi (ptk k Q hQ) χ (N := k') inferInstance
      (fun g x => Units.ext ((h1 g).trans (if_pos x))) t hg).trans (h1 _))).trans ?_
    split_ifs <;> simp
  · simp [Z_not _ _ _ hg]
lemma Tg_fam_eq_of_isStrongBaseChange {π : Cusp k (Fin n)} {π' : Cusp k' (Fin n)} (S : IsStrongBaseChange C.le π π') (t) {Q} (hQ : Q.IsMaximal) {g}
    (hg : g ∈ Gal k') : TransportedLocalInvariant (fam π') t Q g = TransportedLocalInvariant (fam π) t Q g := by
  rw [Tg_fam_eq_Z_par O _ _ hQ, Tg_fam_eq_Z_par O _ _ hQ, S.1, Z_res1 C.le hQ _ _ hg]
lemma fam_add_tw_eq_indFin_of_isStrongBaseChange {π : Cusp k (Fin n)} {π' : Cusp k' (Fin n)} (S : IsStrongBaseChange C.le π π') :
    fam π + fam (π.tw η) = indFin C.le (fam π') := fam_ext_of_Tg_eq fun t Q hQ g => by
  rw [Tg_add_fam, Tg_fam_tw_quadratic C O hA _ _ hQ, Tg_indFin_quadratic C _ _ hQ]
  split_ifs with x
  · rw [Tg_fam_eq_of_isStrongBaseChange C O hA S t hQ x, Tg_fam_eq_of_isStrongBaseChange C O hA S t (WeilDeligneTheory.max_smul _ hQ)
      (by simpa using (tr2 C (inv_mem C.mem) g).1 x), transportedLocalInvariant_conj _ _ hQ C.mem]
  · simp
omit hA in
lemma Tg_fam_of_isStrongAutomorphicInduction {π : Cusp k (Fin n)} {π' : Cusp k' (Fin m)} (S : IsStrongAutomorphicInduction C.le 2 s σ π' π) (t) {Q} (hQ : Q.IsMaximal)
    {g} (hg : g ∈ Gal k') : TransportedLocalInvariant (fam π) t Q g = TransportedLocalInvariant (fam π') t Q g + TransportedLocalInvariant (fam π') t (s⁻¹ • Q) (s⁻¹ * g * s) := by
  have hQ' : ∀ j : ℕ, ((s ^ j)⁻¹ • Q).IsMaximal := fun j => WeilDeligneTheory.max_smul _ hQ
  have e : ∀ j : ℕ, Z (ptk k' Q hQ) (resP (ptk k' _ (hQ' j)) (ptk k' Q hQ) (s ^ j) (π'.par (ptk k' _ (hQ' j)))) t g =
      TransportedLocalInvariant (fam π') t ((s ^ j)⁻¹ • Q) ((s ^ j)⁻¹ * g * s ^ j) := fun j => by
    rw [Tg_fam_eq_Z_par O _ _ (hQ' j)]
    exact Z_tr' (x := ptk k' _ (hQ' j)) (y := ptk k' Q hQ) (smul_inv_smul _ _).symm (tr2 C (pow_mem C.mem j)) _ t g
  rw [Tg_fam_eq_Z_par O _ _ hQ, ← Z_res1 C.le hQ _ _ hg, S.1 Q hQ hQ', Finset.sum_range_succ, Finset.sum_range_one, map_add,
    Pi.add_apply, Pi.add_apply, e, e]
  simp
lemma fam_eq_indFin_of_isStrongAutomorphicInduction {π : Cusp k (Fin n)} {π' : Cusp k' (Fin m)} (S : IsStrongAutomorphicInduction C.le 2 s σ π' π) (e : π.tw η = π) :
    fam π = indFin C.le (fam π') := fam_ext_of_Tg_eq fun t Q hQ g => by
  rw [Tg_indFin_quadratic C _ _ hQ]
  split_ifs with x
  · exact Tg_fam_of_isStrongAutomorphicInduction C O S t hQ x
  · have := Tg_fam_tw_quadratic C O hA π t hQ g
    rw [e, if_neg x] at this
    linear_combination this / 2
end AutomorphicRepresentationsGL.CM
end
end
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc WeilDeligneTheory NumberField
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k} {n m : ℕ}
abbrev sgn (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Multiset (SymmetricPowerDeduction.RI × ℝ) := tenP (l := locR) φ {(.inl (true, 0), 0)}
lemma weilInductionComplexReal_add (a b) : weilInductionComplexReal (a + b) = weilInductionComplexReal a + weilInductionComplexReal b := Multiset.add_bind ..
lemma weilInductionComplexReal_res (φ) : weilInductionComplexReal (restrictRealParameterToComplex φ) = φ + sgn φ := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a φ ih =>
    have : weilInductionComplexReal (restrictRealParameterToComplex {a}) = {a} + sgn {a} := by
      obtain ⟨⟨e, t⟩ | ⟨j, t⟩, x⟩ := a
      · cases e <;> simp [weilInductionComplexReal, restrictRealParameterToComplex, tenP, locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition, SymmetricPowerDeduction.RI.D]
        exact Multiset.pair_comm ..
      · simp [weilInductionComplexReal, restrictRealParameterToComplex, tenP, locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition, D_pos]
    rw [← Multiset.singleton_add, show restrictRealParameterToComplex ({a} + φ) = restrictRealParameterToComplex {a} + restrictRealParameterToComplex φ from Multiset.add_bind .., weilInductionComplexReal_add,
      ih, this, show sgn ({a} + φ) = sgn {a} + sgn φ from Multiset.add_bind ..]
    abel
lemma weilInductionComplexReal_map_neg (φ : Multiset (ℤ × ℂ)) : weilInductionComplexReal (φ.map fun a => (-a.1, a.2)) = weilInductionComplexReal φ := by
  simp [weilInductionComplexReal, Multiset.bind_map]
lemma two_cancel {α : Type} {a b : Multiset α} (h : a + a = b + b) : a = b := by
  ext x; have := congrArg (Multiset.count x) h; simp only [Multiset.count_add] at this; omega
variable [IsTotallyReal k] [IsTotallyComplex k'] (C : CycExt k k' 2 s σ η)
include C
lemma emb_sigma (φ : k' →+* ℂ) : φ.comp σ.toRingHom = GaloisRepresentationBasics.conjugateEmbedding₄ φ := by
  obtain ⟨j, hj⟩ := AutomorphicRepresentationsGL.exists_ext k' φ
  obtain ⟨c, hc⟩ := exists_conj j
  obtain ⟨a, b⟩ := WeilDeligneTheory.A.conj_mem_gal_and_not_mem (K := k) (L := k') hc
  have x := (mul_mem2 C (inv_mem C.mem) a).2 (by simp [b, s_not C])
  refine RingHom.ext fun y => ?_
  have e : s y = c y := by conv_lhs => rw [← mem_Gal.1 x y y.2]
                           simp
  subst hj
  exact (congrArg j ((C.res y).trans e)).trans (hc y)
lemma over_uniq (v : InfinitePlace k) : ∃ w : CP k', Finset.univ.filter (fun w : CP k' => w.1.comap (incl C.le) = v) = {w} := by
  obtain ⟨j, hj⟩ := AutomorphicRepresentationsGL.exists_ext k v.embedding
  refine ⟨⟨.mk (j.comp (algebraMap k' Qb)), IsTotallyComplex.isComplex _⟩, Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (congrArg InfinitePlace.mk hj).trans v.mk_embedding⟩, fun w hw => Subtype.ext ?_⟩⟩
  obtain ⟨j', hj'⟩ := AutomorphicRepresentationsGL.exists_ext k' w.1.embedding
  obtain ⟨g, hg⟩ := emb_rel j j'
  have e : InfinitePlace.mk (w.1.embedding.comp (incl C.le)) = .mk v.embedding := by
    rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding, InfinitePlace.mk_embedding]
    exact (Finset.mem_filter.1 hw).2
  rw [InfinitePlace.mk_eq_iff, ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal _), or_self,
    ← hj, ← hj'] at e
  have g1 : g ∈ Gal k := mem_Gal.2 fun x hx => j.injective ((hg x).trans (RingHom.congr_fun e ⟨x, hx⟩))
  rw [← w.1.mk_embedding, ← hj']
  by_cases x : g ∈ Gal k'
  · exact congrArg _ (RingHom.ext fun y => (hg y).symm.trans (congrArg j (mem_Gal.1 x y y.2)))
  · have x := (mul_mem2 C (inv_mem C.mem) g1).2 (by simp [x, s_not C])
    rw [← InfinitePlace.mk_conjugate_eq (j.comp _)]
    refine congrArg _ (Eq.trans (RingHom.ext fun y => (hg y).symm.trans (congrArg j ?_)) (emb_sigma C _))
    refine Eq.trans ?_ (C.res y).symm
    conv_rhs => rw [← mem_Gal.1 x y y.2]
    simp
omit C in
lemma parE_eq_resRC_parR₂ (π : Cusp k (Fin n)) (φ : k →+* ℂ) (v : RP k) (h : .mk φ = v.1) : π.parameterAtEmbedding φ = restrictRealParameterToComplex (π.parR v) := by
  rw [Cusp.parameterAtEmbedding, dif_pos (h ▸ v.2)]; exact congrArg (fun v => restrictRealParameterToComplex (π.parR v)) (Subtype.ext h)
lemma parR_eta (B : T.LocInf) (hA : T.ArtinFiniteOrderGaloisToHeckeCharacter) (π : Cusp k (Fin n)) (v : RP k) : (π.tw η).parR v = sgn (π.parR v) := by
  obtain ⟨-, χ, h1, -, h2⟩ := eta_spec C hA
  obtain ⟨j, hj⟩ := AutomorphicRepresentationsGL.exists_ext k v.1.embedding
  obtain ⟨c, hc⟩ := exists_conj j
  obtain ⟨a, b⟩ := WeilDeligneTheory.A.conj_mem_gal_and_not_mem (K := k) (L := k') hc
  obtain ⟨p, q⟩ := h2 v ⟨c, a⟩ ⟨j, (congrArg _ hj).trans v.1.mk_embedding, hc⟩
  refine ((B k n π).1 v).2.2.2.1 η true 0 0 fun y => ?_
  rw [hecke_det_realInclusion, chR]
  rcases y.ne_zero.lt_or_gt with h | h
  · rw [show η.re v y = η.re v (-1) * η.re v (-y) by rw [← map_mul]; simp, q (-y) (by simpa using h), p,
      mul_one, h1, if_neg b, sign_neg h]
    simp
  · rw [q y h, sign_pos h]; simp
variable (B : T.LocInf) (hA : T.ArtinFiniteOrderGaloisToHeckeCharacter)
include B hA
lemma parR_add_tw_of_isStrongBaseChange {π : Cusp k (Fin n)} {π' : Cusp k' (Fin n)} (S : IsStrongBaseChange C.le π π') (v : RP k) :
    π.parR v + (π.tw η).parR v = ∑ w : CP k' with w.1.comap (incl C.le) = v.1, weilInductionComplexReal (π'.parC w) := by
  obtain ⟨w, hw⟩ := over_uniq C v.1
  have o := (Finset.mem_filter.1 (hw.ge (Finset.mem_singleton_self w))).2
  rw [hw, Finset.sum_singleton, ← GaloisRepresentationBasics.embeddingParam_complex, S.2.1, parE_eq_resRC_parR₂ π _ v (by
    rw [← InfinitePlace.comap_mk, ← o]; exact congrArg (InfinitePlace.comap · _) w.1.mk_embedding), weilInductionComplexReal_res, parR_eta C B hA]
lemma parR_of_isStrongAutomorphicInduction {π : Cusp k (Fin n)} {π' : Cusp k' (Fin m)} (S : IsStrongAutomorphicInduction C.le 2 s σ π' π) (e : π.tw η = π) (v : RP k) :
    π.parR v = ∑ w : CP k' with w.1.comap (incl C.le) = v.1, weilInductionComplexReal (π'.parC w) := by
  obtain ⟨w, hw⟩ := over_uniq C v.1
  have o := (Finset.mem_filter.1 (hw.ge (Finset.mem_singleton_self w))).2
  have h := congrArg weilInductionComplexReal (S.2.1 (coE w))
  rw [parE_eq_resRC_parR₂ π _ v (by rw [← InfinitePlace.comap_mk, ← o]; exact congrArg (InfinitePlace.comap · _) w.1.mk_embedding), weilInductionComplexReal_res,
    ← parR_eta C B hA, e, Finset.sum_range_succ, Finset.sum_range_one, pow_one, emb_sigma C, GaloisRepresentationBasics.embeddingParam_conj_complex, weilInductionComplexReal_add,
    weilInductionComplexReal_map_neg, show (coE w).comp _ = coE w from rfl, GaloisRepresentationBasics.embeddingParam_complex] at h
  rw [hw, Finset.sum_singleton]
  exact two_cancel h
end AutomorphicRepresentationsGL.CM
end
end
section
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction AutomorphicComparison
theorem langC_of_flath_langlands (F : FlathTheorem) (L : Langlands) : ArchimedeanLanglandsClassification := ⟨(locAll F L).2.1, (locAll F L).2.2.1⟩
theorem bas (W : WeilGroupTheorems) (F : FlathTheorem) (L : ArchimedeanLanglandsClassification) (P : LocalGLRepresentationTheorems) : Bas :=
  ⟨inv, cusps, heckeAbs, conj, gl1, cc, locF_of_flath F inv cusps heckeAbs, L.1, L.2, locConj F inv cusps heckeAbs, recX W P⟩
structure SymplecticHypotheses : Prop where
  ck : Sp.CKPSSGenericSymplecticFunctoriality
  hs : Sp.HechtSchmidLeadingExponents
  an : ∀ {R : LLC W0} {K n lam v₀} (G : Glob R K n lam v₀), 1 ≤ n → SymplecticTransfer.IsEps G.C G.M G.ε →
    LocalHarmonicAnalysis.FunctorialLiftHypotheses G.ψ G.m G.σ0 G.ℒ G.l → (∀ φ : SymplecticTransfer.Datum K.K {v₀} n (1 / 2), TemperedForms.IsTemperedDatum φ → TemperedForms.InSym G.ψ φ) → G.Inputs
  alg : WeilDeligneTheory.LocAlg
structure All : Prop where
  O : PadicHodgeAndWeilGroupHypotheses
  G : GlobalGLTheorems
  P : GalP
  S : SymplecticHypotheses
namespace All
variable (A : All)
include A
theorem B : Bas := bas A.O.weilGroupTheorems_of_hypotheses A.G.flath A.G.lang A.G.loc
theorem hk : T.ArtinFiniteOrderGaloisToHeckeCharacter ∧ T.CycOf ∧ T.HeckeCM ∧ T.DyadicQuadraticCharacter := hka A.O.cft A.O.weilGroupTheorems_of_hypotheses A.B A.G
theorem X : Ctx := A.O.ctx A.P A.G A.B A.hk.1 A.hk.2.1
theorem eps : WeilDeligneTheory.T.EpsLoc := (WeilDeligneTheory.mainEps A.O.cft A.O.d41 A.O.deligneEpsilonTheorem).2.1
theorem af : AutFacts W0 := autFacts A.O.weilGroupTheorems_of_hypotheses A.B A.G A.X.K.parOps A.eps A.hk.1 A.hk.2.1
  (heckeF A.O.weilGroupTheorems_of_hypotheses A.B A.G.loc.ht A.hk.1 A.hk.2.2.2) galoisHodgeTateData₂
theorem lf : LocalFacts W0 := (WeilDeligneTheory.mainLoc A.O.cft A.O.d41 A.O.deligneEpsilonTheorem _).1
def R : LLC W0 := localLanglandsCorrespondence₂ A.O.weilGroupTheorems_of_hypotheses A.G.loc galoisHodgeTateData₂
theorem gh : GlobalComparisonHypotheses A.R := ⟨A.S.ck, A.S.hs, A.lf, A.af, (WeilDeligneTheory.mainLoc A.O.cft A.O.d41 A.O.deligneEpsilonTheorem _).2.1,
  ⟨fun _ _ _ _ _ _ => rfl, localLanglandsCorrespondence₂_squareIntegrableParameterBounded _ _ _⟩, fun _ _ _ ψ m h => LocalHarmonicAnalysis.inFlath h ψ m⟩
theorem gd : T.GlobalizationDataExist := gdEx' A.S.ck A.S.hs A.G.loc.ht
  (SymmetricSquarePoles.l11 A.O.weilGroupTheorems_of_hypotheses A.B A.G A.hk.1 A.hk.2.1 A.hk.2.2.2 A.af A.lf)
  (SymmetricSquarePoles.l13 A.O.weilGroupTheorems_of_hypotheses A.B A.G A.X.K A.hk.1 A.hk.2.1 A.hk.2.2.1 A.af A.lf)
omit A in
def aux (K : TotallyRealSubfield) (v₀ : TotallyRealFieldFinitePlace K) (ψ : SymplecticTransfer.GlobalAddCharacter K.K {v₀}) (n : ℕ) : Aux ψ n :=
  ⟨(LocalHarmonicAnalysis.WeilRepresentationPresentation.mps ψ n).some, (LocalHarmonicAnalysis.nonempty_CovR ψ n).some, (LocalHarmonicAnalysis.nonempty_LM _ _ _).some, (LocalHarmonicAnalysis.exists_eps _ _).choose⟩
def D : AutomorphicDictionary W0 := dict A.gh A.gd
  (fun K v₀ => cuspFormDictionary₂ A.G.flath cusps heckeAbs A.G.loc.ht A.B.locF A.R (fun _ _ _ _ _ _ => rfl) K {v₀}) aux
theorem inputs : A.D.Inputs := fun K n lam v₀ a b c =>
  A.S.an _ (one_le_of a) (LocalHarmonicAnalysis.exists_eps _ _).choose_spec
    (functorialLiftHypotheses_of_eq_dict_glob A.gh LocalHarmonicAnalysis.casselman_shalika_symplectic A.O.weilGroupTheorems_of_hypotheses A.B A.G A.X.K.parOps A.eps A.gd _ _ K n lam v₀ a b c _ rfl)
    (fun φ => inSym A.O.weilGroupTheorems_of_hypotheses A.B A.G A.X.K.parOps A.eps (llc A.O.weilGroupTheorems_of_hypotheses A.G.loc) K _ _ n _ φ)
def model (J : ℕ → ℕ) : TensorProductLifting.Model where
  W := W0
  D := A.D
  W9 m _ _ := automorphicGaloisModel m
  J := J
  Q _ _ := 0
  C9 _ h h2 := automorphicGaloisCompatibility A.X.K (h.odd_of_ne_two h2) A.P
  X m _ _ := ext m
theorem core (J : ℕ → ℕ) (w2 : ∀ m, m.Prime → m ≠ 2 → ∃ s n, TensorProductLifting.AlgebraicModularFormInputs (automorphicGaloisModel m) (ext m) s n)
    (p63 : ∀ m, m.Prime → m ≠ 2 → TensorProductLifting.UnitaryHeckeAlgebraExistsOverRank (automorphicGaloisModel m))
    (p92 : ∀ m, m.Prime → m ≠ 2 → TensorProductLifting.ResidualImageStructure (automorphicGaloisModel m) (J m)) : LogicalSkeleton.Core phD (A.model J) where
  laws := PadicHodge.laws A.O.hL
  kisinCrystallineQuotientRing := A.O.b14
  is _ _ _ := is9 A.O
  nt := A.O.nt
  lf := A.lf
  af := A.af
  gf := galFacts' A.X A.O.hL A.af
  serre := WeilDeligneTheory.serre A.O.cft (WeilDeligneTheory.chebotarev A.O.cheb) A.S.alg (fun _ _ => PadicHodge.tate) PadicHodge.trans A.O.hL hodgeTate_laws
  inputs := A.inputs
  l11 := lem11
  nine _ h h2 := compatibilityLocalInputs_holds A.O A.X h h2
  nineT _ h h2 := automorphyLiftingInputs_holds A.O A.X h h2
  own m h h2 := potentialDiagonalizabilityInputs_holds A.O A.X h h2 A.hk.2.2.1 (AutomorphicRepresentationsGL.norm A.O.weilGroupTheorems_of_hypotheses A.B A.G.loc.ht) (w2 m h h2) (p63 m h h2) (p92 m h h2)
  vol _ := LocalHarmonicAnalysis.symplectic_finite_volume _ _
  flath _ := LocalHarmonicAnalysis.flathGL2_holds _ _
  spec _ := LocalHarmonicAnalysis.spec2 _ _
  disc _ := LocalHarmonicAnalysis.discrete_GL2_holds _ _
  sq := A.gh.r.2
  real := realVec' A.G.flath cusps heckeAbs A.G.loc.ht A.B.locF A.B.locInf A.D (fun _ _ _ _ _ _ => rfl) fun _ => rfl
end All
end AutomorphicRepresentationsGL
end
end
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc WeilDeligneTheory NumberField SymmetricPowerDeduction.AutomorphicData
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
namespace CM
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k} {n m : ℕ}
theorem unitary_of_isStrongAutomorphicInduction (X : Ctx) (C : CycExt k k' 2 s σ η) {π : Cusp k (Fin n)} {π' : Cusp k' (Fin m)} (hn : 0 < n)
    (hm : 0 < m) (S : IsStrongAutomorphicInduction C.le 2 s σ π' π) (u : π'.Unitary) : π.Unitary := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have K := X.K; have W := X.W; have B := X.B; have H := X.G.loc.ht
  obtain ⟨x, u₀⟩ := π.exists_unitary
  obtain ⟨P, hP, a, b⟩ := ArthurClozelStrongLifting.ae_ex ((K.satGal.1 n ⟨k, inferInstance, π⟩).and (ForAlmostAllPrimes₂.all (Finset.range 2) fun j : ℕ =>
    (K.satGal.1 m ⟨k', inferInstance, π'⟩).smul (s ^ j)⁻¹))
  have hQ : ∀ j : ℕ, ((s ^ j)⁻¹ • P).IsMaximal := fun j => WeilDeligneTheory.max_smul _ hP
  have a1 : Unr (π.par (ptk k P hP)) := (K.parOps n (ptk k P hP) π).2.2.2.2.2.1.1 (a hP).1
  have e1 : ∀ j ∈ Finset.range 2, ‖(sat (resP (ptk k' _ (hQ j)) (ptk k' P hP) (s ^ j)
      (π'.par (ptk k' _ (hQ j))))).prod‖ = 1 := fun j hj => by
    have b1 : Unr (π'.par (ptk k' _ (hQ j))) := (K.parOps m (ptk k' _ (hQ j)) π').2.2.2.2.2.1.1 (b j hj (hQ j)).1
    rw [(GaloisRepresentationBasics.unr_tr (x := ptk k' _ (hQ j)) (y := ptk k' P hP) (smul_inv_smul _ _).symm (tr2 C (pow_mem C.mem j)) b1).2]
    exact ArthurClozelStrongLifting.nrm_sat B H W (ptk k' _ (hQ j)) u b1
  have e0 := (K.parOps n (ptk k P hP) π).2.2.1 x
  have e2 := ArthurClozelStrongLifting.nrm_sat B H W (ptk k P hP) u₀ ((congrArg Unr e0).mpr (unr_shift.2 a1))
  have q := (W.weil.phi (ptk k P hP)).2.2.1
  have c := (a hP).2.2.1
  rw [FC.sat, dif_pos hP, twistedParam_eq_shift K, sat_shift' W.weil, Multiset.card_map] at c
  obtain ⟨-, f, f0, e3, -⟩ := W.weil.sub (ptk k P hP) (ptk k' P hP) ⟨C.le, rfl⟩
  have hf : 0 < relativeResidueDegree₂ k k' P := by
    rwa [relativeResidueDegree₂, show GaloisComparison.qq k' P = GaloisComparison.qq k P ^ f from e3, Nat.log_pow (show 1 < GaloisComparison.qq k P from q)]
  have e4 := (congrArg sat (S.1 P hP hQ)).symm.trans ((satRes W).1 (ptk k P hP) (ptk k' P hP) _ ⟨C.le, rfl⟩ a1).2
  have e5 := (congrArg sat e0).trans (sat_shift' W.weil x _)
  have := ArthurClozelStrongLifting.aux2 q (c.trans_ne hn.ne') (ArthurClozelStrongLifting.aux1 hf ((congrArg (fun T => ‖T.prod‖) e4).symm.trans (by
    rw [Finset.sum_range_succ, Finset.sum_range_one, sat, Multiset.map_add, Multiset.prod_add, norm_mul]
    exact (congrArg₂ (· * ·) (e1 0 (by simp)) (e1 1 (by simp))).trans (one_mul _))))
    ((congrArg (fun T => ‖T.prod‖) e5).symm.trans e2)
  rwa [this, Complex.ofReal_zero, ArthurClozelStrongLifting.tw_zero] at u₀
end
theorem cyc_two (hC : T.CycOf) {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k')
    (i : (Gal k').relIndex (Gal k) = 2) : ∃ s σ η, CycExt k k' 2 s σ η := by
  obtain ⟨s, hs⟩ : ∃ s : Gal k, s ∉ (Gal k').subgroupOf (Gal k) := by
    by_contra! c
    rw [Subgroup.relIndex, (Subgroup.eq_top_iff' _).2 c] at i; simp at i
  refine ⟨s, hC _ _ 2 (fun g => if g ∈ Gal k' then 1 else Multiplicative.ofAdd 1) s Nat.prime_two h
    (fun a ha b hb => ?_) (fun g _ => ?_) s.2 (if_neg hs)⟩
  · have : a * b ∈ Gal k' ↔ (a ∈ Gal k' ↔ b ∈ Gal k') :=
      Subgroup.mul_mem_iff_of_index_two i (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    by_cases p : a ∈ Gal k' <;> by_cases q : b ∈ Gal k' <;> simp only [this, p, q] <;> simp
    decide
  · split_ifs with p <;> simp [p]
theorem exists_plus (K : Fld) [NumberField K] [IsCMField K] : ∃ E : SymmetricPowerDeduction.TotallyRealSubfield, E.K ≤ K ∧
    (Gal K).relIndex (Gal E.K) = 2 ∧ ∀ F : SymmetricPowerDeduction.TotallyRealSubfield, F.K ≤ K → F ≤ E := by
  let R : IntermediateField ℚ K := (maximalRealSubfield K).toIntermediateField fun x φ => by simp
  let e := IntermediateField.equivMap R K.val
  have tr : IsTotallyReal R := inferInstanceAs (IsTotallyReal (maximalRealSubfield K))
  have le : R.map K.val ≤ K := by rintro _ ⟨x, -, rfl⟩; exact x.2
  refine ⟨⟨R.map K.val, e.toLinearEquiv.finiteDimensional, IsTotallyReal.ofRingEquiv e.toRingEquiv⟩, le, ?_,
    fun F h x hx => ⟨⟨x, h hx⟩, fun φ => ?_, rfl⟩⟩
  · have := Subgroup.relIndex_mul_index (Gal_anti le)
    rw [gal_index, gal_index, ← e.toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank ℚ R K,
      show Module.finrank R K = 2 from Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield K) K,
      mul_comm] at this
    exact mul_left_cancel₀ Module.finrank_pos.ne' this
  · have := F.tr
    exact RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal (φ.comp (incl h))) ⟨x, hx⟩
lemma shift0 {l : SymmetricPowerDeduction.Loc} (φ : l.Par) : shift 0 φ = φ := by simp [SymmetricPowerDeduction.Loc.shift]
theorem quad (X : Ctx) {E : SymmetricPowerDeduction.TotallyRealSubfield} {K : Fld} [NumberField K] [IsTotallyComplex K] (h : E.K ≤ K)
    (i : (Gal K).relIndex (Gal E.K) = 2) {N : ℕ} (π : Cusp K (Fin N)) (hN : 0 < N) (u : π.Unitary) :
    ∃ S : W0.IsobaricSumRealShifts E, Unitary S ∧ (∀ v, isobaricParameter S (.inl v) = indFin h (fam π) v) ∧
      ∀ v, reP (isobaricParameter S) v = ∑ w : CP K with w.1.comap (incl h) = v, weilInductionComplexReal (π.parC w) := by
  have := E.tr
  obtain ⟨s, σ, η, C⟩ := cyc_two X.cyc h i
  have A := X.G.ac _ _ 2 s σ η C Nat.prime_two
  have r : ∀ (φ : W0.Fam E) v, reP φ v = φ (.inr v) := fun φ v => Multiset.map_id' _
  by_cases e : π.cj σ = π
  · obtain ⟨ρ, S⟩ := (A.2.1 N π hN e).1
    have u' := ArthurClozelStrongLifting.unitary_of_isStrongBaseChange X.K X.B X.G.loc.ht X.W hN S u
    refine ⟨{(⟨⟨N, ρ⟩, hN, u'⟩, 0), (⟨⟨N, ρ.tw η⟩, hN, u'.tw (eta_spec C X.art).1⟩, 0)}, by simp [Unitary],
      fun v => ?_, fun v => ?_⟩
    · rw [← fam_add_tw_eq_indFin_of_isStrongBaseChange C X.K.parOps X.art S]; simp [isobaricParameter, shift0]; rfl
    · rw [r, ← parR_add_tw_of_isStrongBaseChange C X.B.locInf X.art S ⟨v, E.tr.isReal v⟩]; simp [isobaricParameter, shift0]; rfl
  · obtain ⟨ρ, S, t⟩ := A.2.2 N π hN e
    have p : 0 < N * 2 := by omega
    refine ⟨{(⟨⟨_, ρ⟩, p, unitary_of_isStrongAutomorphicInduction X C p hN S u⟩, 0)}, by simp [Unitary], fun v => ?_, fun v => ?_⟩
    · rw [← fam_eq_indFin_of_isStrongAutomorphicInduction C X.K.parOps X.art S t]; simp [isobaricParameter, shift0]; rfl
    · rw [r, ← parR_of_isStrongAutomorphicInduction C X.B.locInf X.art S t ⟨v, E.tr.isReal v⟩]; simp [isobaricParameter, shift0]; rfl
theorem exists_unitary_isobaric_parI_eq_IndF {W : SymmetricPowerDeduction.AutomorphicData} (c : SymmetricPowerDeduction.C1 W) {F K : SymmetricPowerDeduction.TotallyRealSubfield} (h : F ≤ K) (S : W.IsobaricSumRealShifts K) (u : Unitary S) :
    ∃ S' : W.IsobaricSumRealShifts F, Unitary S' ∧ isobaricParameter S' = InduceFamily h (isobaricParameter S) := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, by simp [Unitary], funext fun v => by simp [isobaricParameter, InduceFamily, SymmetricPowerDeduction.AutomorphicData.induceParameter]⟩
  | cons a S ih =>
    obtain ⟨A, a1, a2⟩ := c h a.1
    obtain ⟨B, b1, b2⟩ := ih fun p hp => u p (Multiset.mem_cons_of_mem hp)
    refine ⟨A + B, fun p hp => (Multiset.mem_add.1 hp).elim (a1 p) (b1 p), funext fun v => ?_⟩
    rw [show isobaricParameter (A + B) v = isobaricParameter A v + isobaricParameter B v from Multiset.add_bind .., a2, b2]
    simp [isobaricParameter, InduceFamily, SymmetricPowerDeduction.AutomorphicData.induceParameter, u a (Multiset.mem_cons_self ..), shift0, Finset.sum_add_distrib]
theorem reP_IndF_eq_sum {F K : SymmetricPowerDeduction.TotallyRealSubfield} (h : F ≤ K) (φ : W0.Fam K) (v : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace F) :
    reP (InduceFamily h φ) v = ∑ u : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K with u.comap (SymmetricPowerDeduction.incl h) = v, reP φ u := by
  have r : ∀ {E} (φ : W0.Fam E) v, reP φ v = φ (.inr v) := fun φ v => Multiset.map_id' _
  simp only [r]
  symm
  refine Finset.sum_bij (fun w _ => .inr w) (fun w hw => ?_) (fun _ _ _ _ e => Sum.inr.inj e)
    (fun w hw => ?_) fun _ _ => (induceParameter_real h _ _ _).symm
  · simpa [SymmetricPowerDeduction.above, SymmetricPowerDeduction.below] using hw
  · rcases w with w | w
    · simp [SymmetricPowerDeduction.above, SymmetricPowerDeduction.below] at hw
    · exact ⟨w, by simpa [SymmetricPowerDeduction.above, SymmetricPowerDeduction.below] using hw, rfl⟩
theorem automorphicInductionCM_of_C1 (X : Ctx) (c : SymmetricPowerDeduction.C1 W0) : AutomorphicInductionCM := fun F K _ _ h N π hN u => by
  obtain ⟨E, h', i, le⟩ := exists_plus K
  obtain ⟨S, s1, s2, s3⟩ := quad X h' i π hN u
  obtain ⟨S', t1, t2⟩ := exists_unitary_isobaric_parI_eq_IndF c (le F h) S s1
  refine ⟨S', t1, fun v => ?_, fun v => ?_⟩
  · rw [t2, globalInduction_finite_eq, funext s2, indFin_trans]
  · rw [t2, reP_IndF_eq_sum]
    simp only [s3]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun w : CP K => w.1.comap (incl h) = v)
      (t := Finset.univ.filter fun u : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace E => u.comap (SymmetricPowerDeduction.incl (le F h)) = v)
      (g := fun w => w.1.comap (incl h')) fun w hw => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2⟩]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr (Finset.ext fun w => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨fun e => ⟨by rw [← hu, ← e]; rfl, e⟩, And.right⟩
end CM
theorem All.automorphicInductionCM_of_hypotheses (A : All) (H : SymmetricPowerDeduction.Hyp W0) : AutomorphicInductionCM := CM.automorphicInductionCM_of_C1 A.X (SymmetricPowerDeduction.main_C1 H)
end AutomorphicRepresentationsGL
end
end
