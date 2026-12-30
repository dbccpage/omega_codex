import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardData
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ArtinMap
noncomputable section
open Filter Topology NumberField
namespace ArtinSoluble.X.PlacesAboveP₂.DoubleCosetPlaces
open PadicHodge (Γ Qp)
open ArtinGalois.Z (FiniteAdeles₈ auxiliaryObject₂)
open Z.K (embOf padicEmb)
variable {p : ℕ} [hp : Fact p.Prime] {B : Z.Base p} {K : IntermediateField ℚ Qb} [NumberField K] {x y : GQ}

theorem exists_base (hB : B.IsStd) (seven : 7 ≤ p) : ∃ A : L.Base p, A.toZ = B := by
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
  let e := ZMod.chineseRemainder (m := 8) (((Nat.coprime_primes Nat.prime_two hp.out).2 B.odd.symm).pow_left 3)
  have u : IsUnit ((-1, -a) : ZMod 8 × ZMod p) := Prod.isUnit_iff.2 ⟨isUnit_one.neg, (Ne.isUnit (by rintro rfl; simp at ha)).neg⟩
  obtain ⟨q, q0, pr, h⟩ := Nat.forall_exists_prime_gt_and_eq_mod (u.map e.symm) 0
  rw [e.eq_symm_apply, map_natCast, Prod.ext_iff] at h
  obtain ⟨r, sq, im⟩ : ∃ r : Qb, r ^ 2 = -q ∧ 0 < (Qb.toC r).im := by
    obtain ⟨r, e⟩ := IsAlgClosed.exists_pow_nat_eq (-q : Qb) two_pos
    rcases lt_trichotomy (Qb.toC r).im 0 with k | k | k
    · exact ⟨-r, by simpa, by simpa⟩
    · have := congrArg (Qb.toC · |>.re) e
      simp [sq, k] at this
      nlinarith [mul_self_nonneg (Qb.toC r).re, (Nat.cast_pos (α := ℝ)).2 q0]
    · exact ⟨r, e, k⟩
  obtain ⟨j, hj⟩ := B.exists_emb
  exact ⟨⟨B, seven, j, hj, hB.range, q, pr.squarefree, (ZMod.natCast_eq_natCast_iff' q 7 8).1 h.1, r, sq, im,
    by rwa [show (q : ZMod p) = -a from h.2, neg_neg]⟩, rfl⟩

theorem embOf_eq : embOf K x = embOf K y ↔ x⁻¹ * y ∈ K.fixingSubgroup :=
  RingHom.ext_iff.trans (forall_congr' fun _ => Qb.toC.injective.eq_iff.trans (eq_comm.trans x.symm_apply_eq.symm))

theorem embOf_surj (σ : K →+* ℂ) : ∃ x, embOf K x = σ := by
  obtain ⟨x, h⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) Qb.toC (ComplexEmbedding.lift Qb σ) (Subsingleton.elim _ _)
  exact ⟨x.symm, RingHom.ext fun a => (RingHom.congr_fun h a).trans (ComplexEmbedding.lift_algebraMap_apply Qb σ a)⟩

theorem complex (le : K.fixingSubgroup ≤ B.E) : IsTotallyComplex K := ⟨fun w => InfinitePlace.isComplex_iff.2 fun r => by
  obtain ⟨x, e⟩ := embOf_surj w.embedding
  rw [← e] at r
  have := le ((embOf_eq (x := x) (y := Qb.conj * x)).1 (RingHom.ext fun a => ((Qb.toComplex_conj _).trans (RingHom.congr_fun r a)).symm))
  exact B.imaginary (by simpa using (Subgroup.normal_of_index_eq_two B.index).mem_comm this)⟩

variable (B K) in
def pl (x : GQ) : RamanujanSelberg.Pl K := C.Zeta.pl K (B.inducedPlace x)

theorem induces : Z.K.Induces B.ι (embOf K x) (pl B K x) := fun a => (B.ind_inducedPlace x _).trans <| by
  rw [← PadicComplex.norm_extends, B.coe_emb]; rfl

theorem mul_loc (s) : x * B.loc x s = B.loc 1 s * x := by
  have := B.loc_mul_left 1 x s
  rw [one_mul] at this
  rw [this]; group

theorem place_eq_iff_doubleCoset : pl B K x = pl B K y ↔ ∃ s, ∃ h ∈ K.fixingSubgroup, x = B.loc 1 s * y * h := by
  have : pl B K x = pl B K y ↔ ∃ h ∈ K.fixingSubgroup, h • B.inducedPlace x = B.inducedPlace y := C.Zeta.place_eq_iff_exists_smul K
  rw [this, exists_comm]
  refine exists_congr fun h => ?_
  rw [show h • B.inducedPlace x = _ from (B.inducedPlace_mul x h⁻¹).symm, B.inducedPlace_eq_iff]
  simp only [mul_loc, mul_inv_eq_iff_eq_mul, exists_and_left]

theorem places_eq_image (X : Set GQ) : auxiliaryObject₂ K (Z.placesOf B.ι X) = pl B K '' X := by
  ext w; simp [auxiliaryObject₂, B.placesOf_eq, L.Op.CentralCharacterReciprocity.under_iff, pl]

variable {𝒦 : IntermediateField ℚ_[p] (Qp p)} [FiniteDimensional ℚ_[p] 𝒦]

theorem closedEmb {F : Type} [NormedField F] [CompleteSpace F] {e : F →+* ℂ_[p]} (c : Continuous e) (h : ∀ a b, ‖e a‖ ≤ ‖e b‖ ↔ ‖a‖ ≤ ‖b‖) :
    IsClosedEmbedding e := by
  refine (Metric.isUniformEmbedding_iff.2 ⟨e.injective, uniformContinuous_addMonoidHom_of_continuous c, fun ε ε0 => ?_⟩).isClosedEmbedding
  have : ‖(p : F)‖ < 1 := by
    rw [← norm_one (α := F), ← not_le, ← h, map_natCast, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', map_one, norm_one, not_le]
    exact Padic.norm_p_lt_one
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ε0 this
  refine ⟨‖e (p ^ n)‖, norm_pos_iff.2 (by simp [hp.out.ne_zero]), fun {a b} k => ?_⟩
  rw [dist_eq_norm] at k ⊢
  rw [← map_sub] at k
  exact ((h _ _).1 k.le).trans_lt (by rwa [norm_pow])

structure IsCompletionIso (E : (pl B K x).adicCompletion K ≃+* 𝒦) : Prop where
  homeo : IsHomeomorph E
  eq : ∀ a : K, (E (algebraMap K _ a) : Qp p) = B.emb x a
  le : ∀ a, ‖(E a : Qp p)‖ ≤ 1 ↔ ‖a‖ ≤ 1

theorem exists_completionIso (fix : ∀ s, s ∈ 𝒦.fixingSubgroup ↔ B.loc x s ∈ K.fixingSubgroup) : ∃ E : (pl B K x).adicCompletion K ≃+* 𝒦, IsCompletionIso E := by
  replace fix (s) : s ∈ 𝒦.fixingSubgroup ↔ ∀ a : K, s (B.emb x a) = B.emb x a :=
    (fix s).trans (forall_congr' fun a => by rw [← B.emb_loc]; exact (B.emb x).injective.eq_iff.symm)
  obtain ⟨e, c, he, le, -⟩ := Z.K.padicEmb_spec (induces (B := B) (K := K) (x := x))
  replace le (a b) := (le a b).trans Valued.toNormedField.norm_le_iff.symm
  replace he (a : K) := (he a).trans (B.coe_emb x a).symm
  have ce := closedEmb c le
  let i : 𝒦 →+* ℂ_[p] := (algebraMap (Qp p) _).comp 𝒦.val.toRingHom
  have := FiniteDimensional.complete ℚ_[p] 𝒦
  have ci : IsClosedEmbedding i := (AddMonoidHomClass.isometry_of_norm i fun a => PadicComplex.norm_extends p a.1).isClosedEmbedding
  have eq : e.fieldRange = i.fieldRange := by
    refine le_antisymm ?_ ?_ <;> rintro _ ⟨a, rfl⟩
    · exact ((pl B K x).denseRange_algebraMap K).induction_on a (ci.isClosed_range.preimage c) fun a =>
        ⟨⟨B.emb x a, (InfiniteGalois.fixedField_fixingSubgroup 𝒦).le fun s => (fix s).1 s.2 a⟩, (he a).symm⟩
    let F : IntermediateField ℚ_[p] (Qp p) := (e.fieldRange.comap (algebraMap (Qp p) _)).toIntermediateField fun q =>
      (Padic.denseRange_ratCast p).induction_on q (ce.isClosed_range.preimage (continuous_algebraMap ℚ_[p] ℂ_[p])) fun q => by
        rw [map_ratCast]; exact SubfieldClass.ratCast_mem _ _
    exact (InfiniteGalois.fixedField_fixingSubgroup F).le (x := a.1) fun s => (fix s).2 (fun b => s.2 ⟨_, _, he b⟩) a
  obtain ⟨E, hE⟩ : ∃ E : _ ≃+* 𝒦, ∀ a, i (E a) = e a := ⟨(e.rangeRestrictFieldEquiv.trans (.subfieldCongr eq)).trans i.rangeRestrictFieldEquiv.symm,
    fun a => i.rangeRestrictFieldEquiv_apply_symm_apply _⟩
  refine ⟨E, isHomeomorph_iff_isEmbedding_surjective.2 ⟨ci.1.of_comp_iff.1 ((funext hE : i ∘ E = e) ▸ ce.1), E.surjective⟩,
    fun a => (algebraMap (Qp p) ℂ_[p]).injective ((hE _).trans (he a)), fun a => ?_⟩
  have : ‖e a‖ ≤ ‖e 1‖ ↔ ‖a‖ ≤ ‖(1 : (pl B K x).adicCompletion K)‖ := le a 1
  rw [map_one, norm_one, norm_one, ← hE] at this
  rwa [← PadicComplex.norm_extends]

variable {E : (pl B K x).adicCompletion K ≃+* 𝒦}

theorem IsCompletionIso.padicEmb (h : IsCompletionIso E) (s : Γ p) (a : FiniteAdeles₈ K) : padicEmb B.ι (embOf K (B.loc 1 s * x)) a = (s (E (a (pl B K x))) : Qp p) := by
  have i := induces (B := B) (K := K) (x := B.loc 1 s * x)
  rw [(place_eq_iff_doubleCoset (y := x)).2 ⟨s, 1, one_mem _, (mul_one _).symm⟩] at i
  obtain ⟨e, c, he, -, k⟩ := Z.K.padicEmb_spec i
  refine (k a).trans (congrFun (((pl B K x).denseRange_algebraMap K).equalizer c (h := fun a => ((s (E a) : Qp p) : ℂ_[p]))
    ((continuous_algebraMap (Qp p) ℂ_[p]).comp ((s.toAlgHom.comp 𝒦.val).toLinearMap.continuous_of_finiteDimensional.comp h.homeo.continuous))
    (funext fun b => ?_)) _)
  rw [Function.comp, Function.comp, he, h.eq, ← B.emb_loc, B.coe_emb, ← mul_loc]; rfl

theorem IsCompletionIso.recip (h : IsCompletionIso E) (hB : B.IsStd) (seven : 7 ≤ p) (fix : ∀ s ∈ 𝒦.fixingSubgroup, B.loc x s ∈ K.fixingSubgroup) {χ : GQ → ℂ_[p]} {χ'}
    (ch : Z.IsChar K.fixingSubgroup .univ χ) (i : L.Op.IsIdelic (K := K) χ χ') {u : 𝒦ˣ} {s : 𝒦.fixingSubgroup} (e : L.artin 𝒦 u = QuotientGroup.mk s) :
    (χ' (L.Op.idele _ (u.map E.symm.toMonoidHom))).1 = χ (B.loc x s) := by
  obtain ⟨F, hF⟩ := L.Op.CentralCharacterReciprocity.exists_lift (G := 𝒦.fixingSubgroup) ⟨⟨fun s => χ (B.locHom x s), (congrArg χ (map_one _)).trans ch.one⟩,
    fun a b => (congrArg χ (map_mul _ a.1 b.1)).trans (ch.mul _ (fix _ a.2) _ (fix _ b.2))⟩
    (ch.cont.comp_continuous ((map_continuous (B.locHom x)).comp continuous_subtype_val) fun a => fix _ a.2)
  obtain ⟨A, rfl⟩ := exists_base hB seven
  rw [i.loc p A x 𝒦 _ E h.homeo fun a => (h.eq a).trans ((algebraMap (Qp p) ℂ_[p]).injective ((A.toZ.coe_emb _ _).trans (A.coe_j _).symm)),
    L.Fam.decompositionEmbedding₂, ← L.Op.CentralCharacterReciprocity.loc_eq]
  exact (hF _).symm.trans ((congrArg (F · |>.1) ((L.mk_art_eq_artin 𝒦 u).trans e)).trans (hF s))

theorem cyc_loc {u : 𝒦ˣ} {s : 𝒦.fixingSubgroup} (h : L.artin 𝒦 u = QuotientGroup.mk s) (n : ‖u.1‖ = 1) :
    ((cyclotomicCharacter Qb p (B.loc x s).toRingEquiv).1 : ℚ_[p]) = Algebra.norm ℚ_[p] u.1 := by
  have e : ‖Algebra.norm ℚ_[p] u.1‖ = 1 := by
    rw [← norm_algebraMap' (PadicAlgCl p), Algebra.norm_eq_prod_embeddings, norm_prod]; exact Finset.prod_eq_one fun σ _ => (L.LocalCharacterWeights.norm_emb σ _).trans n
  rw [Padic.norm_eq_zpow_neg_valuation (norm_ne_zero_iff.1 (ne_zero_of_eq_one e)), zpow_eq_one_iff_right₀ p.cast_nonneg (by simp [hp.out.ne_one])] at e
  rw [← B.toAbsoluteGalois_decomposition_eq_local]
  change ((eps p (B.dec x s)).1 : ℚ_[p]) = _
  rw [B.eps_dec, L.ClassFieldTheory₃.cyclotomic h, e, zpow_zero, mul_one]

end ArtinSoluble.X.PlacesAboveP₂.DoubleCosetPlaces
