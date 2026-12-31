import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.NormCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

theorem places : Places := by
  intro k k' _ _ d s σ η C hd v
  refine ⟨fun w => mem_placesOver₅, splitIn_iff C hd v, not_splitIn_iff C hd v, unrIn_iff C hd v, loc_pow C v,
    fun w e => ⟨?_, fun χ _ => cN_eq_one_iff_eq_loc_pow C hd v w e χ, fun z => nu_comp_norm C.le v w e z, fun hs => inertiaDegree_eq_one_and_completion_equiv_of_split C hd v w e hs⟩,
    fun w => placeBelow_conjPlace C.le w⟩
  subst e
  unfold SymplecticTransfer.qv
  rw [(absNorm_eq_absNorm_placeUnder_pow C.le w).1]
  push_cast; rfl

end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

theorem isArt_res {k k₁ : Fld} [NumberField k] [NumberField k₁] (h : k ≤ k₁) {χ : Gal k →* ℂˣ}
    (hc : Continuous χ) {η : Hecke k} (a : IsArt χ η) :
    IsArt (χ.comp (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti h))) (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) := by
  have hc' : Continuous (χ.comp (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti h))) :=
    hc.comp (continuous_inclusion (CharactersWithLocalConditions.Gal_anti h))
  obtain ⟨η', a'⟩ := AutomorphicRepresentationsGL.exists_artin_heckeCharacter ClassFieldsTheory.classFieldTheory_of_reciprocity hc'
  suffices e : LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η = η' by rw [e]; exact a'
  refine LocalCoefficients.BaseChangeRankOne.strong_multiplicity_one_heckeChar (Filter.Eventually.of_forall fun w => ?_)
  obtain ⟨P, hP, ho⟩ : ∃ (P : Ideal Zb) (hP : P.IsMaximal), P.under (𝓞 k₁) = w.asIdeal :=
    ⟨(ptV k₁ w).P, (ptV k₁ w).max, (ptV k₁ w).ov⟩
  have ey : (AutomorphicRepresentationsGL.ptk k₁ P hP).v = w := HeightOneSpectrum.ext ho
  subst ey
  rw [LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_loc h η P hP]
  refine MonoidHom.ext fun b => ?_
  obtain ⟨w', rfl⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity _ b
  have l := LocalCoefficients.BaseChangeRankOne.lePt h P hP
  have hw : (w' : G) ∈ (AutomorphicRepresentationsGL.ptk k P hP).W := ((LocalCoefficients.wlf.weil.sub _ _ l).1.le w'.2).1
  have n1 : LocalCoefficients.BaseChangeRankOne.nmP (AutomorphicRepresentationsGL.ptk k P hP) (AutomorphicRepresentationsGL.ptk k₁ P hP) h (weilReciprocityMap _ w') = weilReciprocityMap (AutomorphicRepresentationsGL.ptk k P hP) ⟨w', hw⟩ :=
    Units.ext ((LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm l _).trans (LocalCoefficients.wlf.rc.norm _ _ l ⟨w', hw⟩ w' rfl).symm)
  rw [MonoidHom.comp_apply]
  refine (congrArg (fun z => η.loc (AutomorphicRepresentationsGL.ptk k P hP).v z) n1).trans ?_
  have L : η.loc (AutomorphicRepresentationsGL.ptk k P hP).v (weilReciprocityMap _ ⟨w', hw⟩) = χ ⟨w', (WeilDeligneTheory.weilGroup_le_loc hw).2⟩ :=
    ((η.loc_apply _ _).trans (a _)).trans
      (WeilDeligneTheory.F.hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity hc _ P hP rfl ⟨w', hw⟩ ⟨w', (WeilDeligneTheory.weilGroup_le_loc hw).2⟩ _ rfl (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion _ _))
  have R : η'.loc (AutomorphicRepresentationsGL.ptk k₁ P hP).v (weilReciprocityMap _ w') =
      (χ.comp (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti h))) ⟨w', (WeilDeligneTheory.weilGroup_le_loc w'.2).2⟩ :=
    ((η'.loc_apply _ _).trans (a' _)).trans
      (WeilDeligneTheory.F.hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity hc' _ P hP rfl w' ⟨w', (WeilDeligneTheory.weilGroup_le_loc w'.2).2⟩ _ rfl (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion _ _))
  exact L.trans R.symm

end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

section
variable {k M k₁ L : Fld} [NumberField k] [NumberField M] [NumberField k₁] [NumberField L]
  {d d₁ : ℕ} {s s₁ : G} {σ : M ≃+* M} {σ₁ : k₁ ≃+* k₁} {η η₁ : Hecke k}

theorem galOver_of_cyc (C : CycExt k M d s σ η) : GalOver k M := by
  obtain ⟨ξ, hξ, -⟩ := C.hom
  refine ⟨C.le, fun g hg h hh => ?_⟩
  have : ξ (⟨g, hg⟩ * ⟨h, CharactersWithLocalConditions.Gal_anti C.le hh⟩ * (⟨g, hg⟩ : Gal k)⁻¹) = 1 := by
    rw [map_mul, map_mul, (hξ ⟨h, CharactersWithLocalConditions.Gal_anti C.le hh⟩).2 hh, mul_one, map_inv, mul_inv_cancel]
  exact (hξ _).1 this

theorem cyc_up (C : CycExt k M d s σ η) (C₁ : CycExt k k₁ d₁ s₁ σ₁ η₁) (hd : d.Prime) (hd₁ : d₁.Prime)
    (hne : d ≠ d₁) (hL : Gal L = Gal M ⊓ Gal k₁) (hk₁L : k₁ ≤ L) :
    ∃ (t : G) (τ : L ≃+* L), CycExt k₁ L d t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C₁.le η) ∧ ∀ x ∈ M, t x = s x := by
  obtain ⟨ξ, hξ, hs⟩ := C.hom
  obtain ⟨ξ₁, hξ₁, -⟩ := C₁.hom
  obtain ⟨χ, hχ, hη⟩ := C.eta
  have : Fact d.Prime := ⟨hd⟩
  have hd₁0 : (d₁ : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdv
    exact hne ((Nat.prime_dvd_prime_iff_eq hd hd₁).1 hdv)
  set u : ℕ := ((d₁ : ZMod d)⁻¹).val
  have hu : ((d₁ * u : ℕ) : ZMod d) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hd₁0]
  have hpos : 1 ≤ d₁ * u := by
    rcases Nat.eq_zero_or_pos (d₁ * u) with h0 | h0
    · rw [h0, Nat.cast_zero] at hu; exact absurd hu zero_ne_one
    · exact h0
  set t : G := s ^ (d₁ * u)
  have htk : t ∈ Gal k := pow_mem C.mem _
  have ξpow : ∀ n : ℕ, ξ (⟨s, C.mem⟩ ^ n) = Multiplicative.ofAdd (n : ZMod d) := fun n => by
    rw [map_pow, hs, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  have ht1 : t ∈ Gal k₁ := by
    have pw1 : ∀ x : Multiplicative (ZMod d₁), x ^ d₁ = 1 := fun x => by
      rw [← ofAdd_toAdd x, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl
    have : ξ₁ (⟨s, C.mem⟩ ^ (d₁ * u)) = 1 := by
      rw [pow_mul, map_pow, map_pow, pw1, one_pow]
    exact (hξ₁ _).1 this
  have htM : ∀ x ∈ M, t x = s x := fun x hx => by
    have : ξ (⟨s, C.mem⟩ ^ (d₁ * u - 1)) = 1 := by
      rw [ξpow, Nat.cast_sub hpos, hu, Nat.cast_one, sub_self]; rfl
    have m := (hξ _).1 this
    have e : t = s * s ^ (d₁ * u - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    rw [e, AlgEquiv.mul_apply]
    congr 1
    exact CharactersWithLocalConditions.mem_Gal.1 (by simpa using m) x hx
  have hG : GalOver k L := by
    have g1 := galOver_of_cyc C
    have g2 := galOver_of_cyc C₁
    refine ⟨C₁.le.trans hk₁L, fun g hg h hh => ?_⟩
    rw [hL] at hh ⊢
    exact ⟨g1.2 g hg h hh.1, g2.2 g hg h hh.2⟩
  let τ : L ≃+* L :=
    { toFun := fun a => ⟨t a, ClassFieldsTheory.I.map_mem hG ⟨t, htk⟩ a⟩
      invFun := fun a => ⟨t⁻¹ a, ClassFieldsTheory.I.map_mem hG ⟨t, htk⟩⁻¹ a⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun a => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have inc := CharactersWithLocalConditions.Gal_anti C₁.le
  refine ⟨t, τ, ⟨hk₁L, ht1, fun a => rfl, ⟨ξ.comp (Subgroup.inclusion inc), fun g => ?_, ?_⟩,
    ⟨χ.comp (Subgroup.inclusion inc), fun g => ?_, isArt_res C₁.le (chi_cont hχ) hη⟩⟩, htM⟩
  · rw [MonoidHom.comp_apply, hξ, hL]
    exact ⟨fun h => ⟨h, g.2⟩, fun h => h.1⟩
  · show ξ ⟨t, htk⟩ = _
    rw [show (⟨t, htk⟩ : Gal k) = ⟨s, C.mem⟩ ^ (d₁ * u) from rfl, ξpow, hu]
  · rw [MonoidHom.comp_apply, hχ, hL]
    exact ⟨fun h => ⟨h, g.2⟩, fun h => h.1⟩

end
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain NumberField.ComplexEmbedding
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

theorem isCMField_of_isConj (K : Type) [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K} (hσ1 : σ ≠ 1)
    (hσ : ∀ φ : K →+* ℂ, IsConj φ σ) : IsCMField K := by
  have : IsTotallyComplex K := ⟨fun w => by
    rw [InfinitePlace.isComplex_iff]; exact (isConj_ne_one_iff (hσ w.embedding)).1 hσ1⟩
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  have hσ' : Nat.card (Subgroup.zpowers σ) = 2 := by
    rw [Nat.card_zpowers, orderOf_isConj_two_of_ne_one (hσ φ) hσ1]
  have : Finite (Subgroup.zpowers σ) := Nat.finite_of_card_ne_zero (by rw [hσ']; norm_num)
  let L := FixedPoints.subfield (Subgroup.zpowers σ) K
  have : IsTotallyReal L := ⟨fun w ↦ by
    obtain ⟨W, rfl⟩ := w.comap_surjective (K := K)
    dsimp only
    rw [← InfinitePlace.mk_embedding W, InfinitePlace.comap_mk, InfinitePlace.isReal_mk_iff]
    exact ComplexEmbedding.IsConj.isReal_comp
     (σ := IsGaloisGroup.mulEquivAlgEquiv (Subgroup.zpowers σ) L K ⟨σ, Subgroup.mem_zpowers σ⟩)
      (hσ W.embedding)⟩
  have : Algebra.IsQuadraticExtension L K := ⟨by
    rw [← IsGaloisGroup.card_eq_finrank (Subgroup.zpowers σ) L K, hσ']⟩
  exact IsCMField.ofCMExtension L K

theorem conj_of (φ : Qb →+* ℂ) (c : G) (hc : ∀ x, φ (c x) = starRingEnd ℂ (φ x)) (K : Fld) [NumberField K]
    [IsCMField K] (x : K) : c (x : Qb) = ((IsCMField.complexConj K x : K) : Qb) := by
  apply φ.injective
  rw [hc]
  exact (IsCMField.complexEmbedding_complexConj (K := K) (φ.comp (algebraMap K Qb)) x).symm

theorem isCMField_sup (M k₁ : Fld) [NumberField M] [NumberField k₁] [IsCMField M] [IsCMField k₁]
    [NumberField (M ⊔ k₁ : Fld)] : IsCMField (M ⊔ k₁ : Fld) := by
  obtain ⟨φ, -⟩ := CharactersWithLocalConditions.exists_ext M (Classical.choice inferInstance)
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have cc : ∀ x, c (c x) = x := fun x => φ.injective (by rw [hc, hc, Complex.conj_conj])
  have memL : (M ⊔ k₁ : Fld) ≤ (M ⊔ k₁ : Fld).comap c.toAlgHom := sup_le
    (fun x hx => by
      show c x ∈ (M ⊔ k₁ : Fld)
      rw [show x = ((⟨x, hx⟩ : M) : Qb) from rfl, conj_of φ c hc M]
      exact (le_sup_left : M ≤ M ⊔ k₁) (SetLike.coe_mem _))
    (fun x hx => by
      show c x ∈ (M ⊔ k₁ : Fld)
      rw [show x = ((⟨x, hx⟩ : k₁) : Qb) from rfl, conj_of φ c hc k₁]
      exact (le_sup_right : k₁ ≤ M ⊔ k₁) (SetLike.coe_mem _))
  let σ : (M ⊔ k₁ : Fld) ≃ₐ[ℚ] (M ⊔ k₁ : Fld) :=
    { toFun := fun a => ⟨c a, memL a.2⟩
      invFun := fun a => ⟨c a, memL a.2⟩
      left_inv := fun a => Subtype.ext (cc a)
      right_inv := fun a => Subtype.ext (cc a)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp)
      commutes' := fun q => Subtype.ext (by simp) }
  refine isCMField_of_isConj _ (σ := σ) ?_ ?_
  · intro h
    apply IsCMField.complexConj_ne_one (K := M)
    ext y
    have := congrArg (fun f : (M ⊔ k₁ : Fld) ≃ₐ[ℚ] (M ⊔ k₁ : Fld) => ((f ⟨y, (le_sup_left : M ≤ M ⊔ k₁) y.2⟩ : (M ⊔ k₁ : Fld)) : Qb)) h
    simp only [AlgEquiv.one_apply] at this
    rw [← conj_of φ c hc M]
    exact this
  · intro ψ
    obtain ⟨ψ', hψ'⟩ := CharactersWithLocalConditions.exists_ext (M ⊔ k₁) ψ
    obtain ⟨c', hc'⟩ := CharactersWithLocalConditions.exists_conj ψ'
    have e : c⁻¹ * c' ∈ Gal (M ⊔ k₁ : Fld) := by
      rw [CharactersWithLocalConditions.Gal_sup]
      refine Subgroup.mem_inf.2 ⟨CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_, CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_⟩
      · rw [AlgEquiv.mul_apply, show x = ((⟨x, hx⟩ : M) : Qb) from rfl, conj_of ψ' c' hc' M, ← conj_of φ c hc M]
        exact c.symm_apply_apply _
      · rw [AlgEquiv.mul_apply, show x = ((⟨x, hx⟩ : k₁) : Qb) from rfl, conj_of ψ' c' hc' k₁, ← conj_of φ c hc k₁]
        exact c.symm_apply_apply _
    refine RingHom.ext fun x => ?_
    have e1 : c' (x : Qb) = c x := by
      have := CharactersWithLocalConditions.mem_Gal.1 e x x.2
      rw [AlgEquiv.mul_apply] at this
      have := congrArg c this
      rwa [show c (c⁻¹ (c' x)) = c' x from c.apply_symm_apply _] at this
    show starRingEnd ℂ (ψ x) = ψ (σ x)
    rw [← hψ', ← hψ', ← hc', e1]
    rfl

end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

theorem unr_iff_e (K : Fld) [NumberField K] [IsCMField K] (w : Pl K) :
    Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield K)) w.asIdeal ↔
      w.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield K)) = 1 :=
  Algebra.isUnramifiedAt_iff_of_isDedekindDomain

def maximalRealSubfieldAlgebra (K : Fld) : Algebra (maximalRealSubfield K) Qb :=
  ((algebraMap K Qb).comp (algebraMap (maximalRealSubfield K) K)).toAlgebra
attribute [local instance] maximalRealSubfieldAlgebra
theorem towerP (K : Fld) : IsScalarTower (maximalRealSubfield K) K Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
attribute [local instance] towerP

theorem ramificationIdx_eq_one_iff_inertia_le (K : Fld) [NumberField K] [IsCMField K] (P : Ideal Zb) [P.IsMaximal] :
    (P.under (𝓞 K)).ramificationIdx (𝓞 (maximalRealSubfield K)) = 1 ↔
      Ine P ⊓ GaloisFixingSubgroupOfAlgebra (maximalRealSubfield K) ≤ GaloisFixingSubgroupOfAlgebra K := by
  exact (@CharactersWithLocalConditions.dict (maximalRealSubfield K) K _ _ _ _ _ (maximalRealSubfieldAlgebra K) _ (towerP K) P _).1

section
variable {k L : Fld} [NumberField k] [NumberField L] [IsCMField k] [IsCMField L]

theorem mem_gal_maximalRealSubfield_of_le (h : k ≤ L) {g : G} (hg : g ∈ GaloisFixingSubgroupOfAlgebra (maximalRealSubfield L)) : g ∈ GaloisFixingSubgroupOfAlgebra (maximalRealSubfield k) := by
  intro x
  have hz : incl h (x : k) ∈ maximalRealSubfield L := by
    rw [← IsCMField.complexConj_eq_self_iff, conj_incl, IsCMField.complexConj_apply_eq_self]
  exact hg ⟨incl h (x : k), hz⟩

theorem gal_of_plus (h : k ≤ L) {g : G} (hg : g ∈ GaloisFixingSubgroupOfAlgebra (maximalRealSubfield L)) (hk : g ∈ Gal k) : g ∈ Gal L := by
  rw [CharactersWithLocalConditions.mem_Gal]
  intro x hx
  have fixP : ∀ a : L, a ∈ maximalRealSubfield L → g (a : Qb) = a := fun a ha => hg ⟨a, ha⟩
  obtain ⟨y, hy⟩ : ∃ y : k, IsCMField.complexConj k y ≠ y := by
    by_contra hc
    push Not at hc
    exact IsCMField.complexConj_ne_one (K := k) (AlgEquiv.ext hc)
  have hβ0 : incl h (y - IsCMField.complexConj k y) ≠ 0 := by
    rw [map_ne_zero]; exact sub_ne_zero.2 hy.symm
  have cβ : IsCMField.complexConj L (incl h (y - IsCMField.complexConj k y)) =
      -incl h (y - IsCMField.complexConj k y) := by
    rw [conj_incl, map_sub, IsCMField.complexConj_apply_apply, ← map_neg, neg_sub]
  set β := incl h (y - IsCMField.complexConj k y) with hβ
  set z : L := ⟨x, hx⟩
  set cz := IsCMField.complexConj L z
  have ccz : IsCMField.complexConj L cz = z := IsCMField.complexConj_apply_apply _ z
  have ha : (z + cz) / 2 ∈ maximalRealSubfield L := by
    rw [← IsCMField.complexConj_eq_self_iff, map_div₀, map_add, ccz, add_comm]
    congr 1; exact map_ofNat _ 2
  have hq : (z - cz) / (2 * β) ∈ maximalRealSubfield L := by
    rw [← IsCMField.complexConj_eq_self_iff, map_div₀, map_sub, map_mul, ccz, cβ, map_ofNat]
    rw [div_eq_div_iff (by simpa using hβ0) (by simpa using hβ0)]
    ring
  have dec : z = (z + cz) / 2 + (z - cz) / (2 * β) * β := by
    field_simp
    ring
  have gβ : g (β : Qb) = β := CharactersWithLocalConditions.mem_Gal.1 hk _ (SetLike.coe_mem (y - IsCMField.complexConj k y))
  have ex : x = (((z + cz) / 2 : L) : Qb) + (((z - cz) / (2 * β) : L) : Qb) * (β : Qb) := by
    have := congrArg (fun t : L => (t : Qb)) dec
    simpa using this
  rw [ex, map_add, map_mul, fixP _ ha, fixP _ hq, gβ]

theorem isUnramifiedCMField_mono (h : k ≤ L) (hk : IsUnramifiedCMField k) : IsUnramifiedCMField L := by
  intro w
  rw [unr_iff_e]
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over L w
  haveI := hP
  rw [← e, ramificationIdx_eq_one_iff_inertia_le L P, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal]
  rintro g ⟨gI, gP⟩
  let v : Pl k := ⟨P.under (𝓞 k), inferInstance, CharactersWithLocalConditions.under_ne_bot k P⟩
  have hv : (P.under (𝓞 k)).ramificationIdx (𝓞 (maximalRealSubfield k)) = 1 := (unr_iff_e k v).1 (hk v)
  have := (ramificationIdx_eq_one_iff_inertia_le k P).1 hv ⟨gI, mem_gal_maximalRealSubfield_of_le h gP⟩
  rw [CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal] at this
  exact gal_of_plus h gP this

end
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

theorem od_nmP_eq_fdeg_mul_od {x y : Pt} (l : x.IsLocalExtension y) (b : y.Kˣ) :
    WeilDeligneTheory.F.od (LocalCoefficients.BaseChangeRankOne.nmP x y l.1 b) = AutomorphicRepresentationsGL.relativeResidueDegree₂ x.k y.k x.P * WeilDeligneTheory.F.od b := by
  have n1 : ‖b.val‖ = SymplecticTransfer.qv y.v ^ (-WeilDeligneTheory.F.od b) := SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ b)
  have n2 := LocalCoefficients.BaseChangeRankOne.norm_nmP_eq_qv_zpow l n1
  have n3 : ‖(LocalCoefficients.BaseChangeRankOne.nmP x y l.1 b).val‖ = SymplecticTransfer.qv x.v ^ (-WeilDeligneTheory.F.od (LocalCoefficients.BaseChangeRankOne.nmP x y l.1 b)) :=
    SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ _)
  rw [n3, zpow_right_inj₀ (SymplecticTransfer.residueCard_pos₃ _) (SymplecticTransfer.one_lt_residueCard₇ _).ne'] at n2
  linarith

section
variable {k M k₁ L : Fld} [NumberField k] [NumberField M] [NumberField k₁] [NumberField L]
  [IsCMField k] [IsCMField M] [IsCMField k₁] [IsCMField L]
  {d : ℕ} {s t : G} {σ : M ≃+* M} {τ : L ≃+* L} {η : Hecke k}

theorem condition_ascends_to_extension (C : CycExt k M d s σ η) (hd : d.Prime) (h₁ : k ≤ k₁) (hk : IsUnramifiedCMField k) (hok : Ok C.le)
    (D : CycExt k₁ L d t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h₁ η)) : Ok D.le := by
  refine ⟨isUnramifiedCMField_mono (h₁.trans D.le) hk, fun v => ?_⟩
  by_cases hs : Split v
  · exact Or.inl hs
  right
  obtain ⟨P, hP, ho⟩ : ∃ (P : Ideal Zb) (hP : P.IsMaximal), P.under (𝓞 k₁) = v.asIdeal :=
    ⟨(ptV k₁ v).P, (ptV k₁ v).max, (ptV k₁ v).ov⟩
  have ey : (AutomorphicRepresentationsGL.ptk k₁ P hP).v = v := HeightOneSpectrum.ext ho
  subst ey
  have eu : (AutomorphicRepresentationsGL.ptk k P hP).v = und h₁ (AutomorphicRepresentationsGL.ptk k₁ P hP).v :=
    HeightOneSpectrum.ext (under_eq_placeUnder_of_under (h := h₁) (w := (AutomorphicRepresentationsGL.ptk k₁ P hP).v) rfl)
  have hu : UnrIn C.le (AutomorphicRepresentationsGL.ptk k P hP).v := by
    rcases hok.2 (AutomorphicRepresentationsGL.ptk k P hP).v with h | h
    · exact absurd (split_of_split_placeBelow h₁ _ (eu ▸ h)) hs
    · exact h
  have u1 := (ClassFieldsTheory.D.cond_zero (Hecke.loc_cont η _)).1 ((unrIn_iff C hd _).1 hu)
  refine (unrIn_iff D hd _).2 ((ClassFieldsTheory.D.cond_zero (Hecke.loc_cont _ _)).2 fun x hx => ?_)
  refine (DFunLike.congr_fun (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_loc h₁ η P hP) x).trans ?_
  have hmem : LocalCoefficients.BaseChangeRankOne.nmP (AutomorphicRepresentationsGL.ptk k P hP) (AutomorphicRepresentationsGL.ptk k₁ P hP) h₁ x ∈ WeilDeligneTheory.F.CompletionUnits (AutomorphicRepresentationsGL.ptk k P hP).v := by
    refine WeilDeligneTheory.F.mem_completionUnits_iff_ord.2 ?_
    rw [od_nmP_eq_fdeg_mul_od (LocalCoefficients.BaseChangeRankOne.lePt h₁ P hP), WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 hx, mul_zero]
  exact u1 _ hmem

end
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

theorem comp : Comp := by
  intro k M k₁ _ _ _ _ _ _ d d₁ s σ η s₁ σ₁ η₁ C C₁ hd hd₁ hne hk hok hok₁
  have nfL : NumberField (M ⊔ k₁ : Fld) := CharactersWithLocalConditions.nf _
  have cmL : IsCMField (M ⊔ k₁ : Fld) := isCMField_sup M k₁
  obtain ⟨t, τ, D, hD⟩ := cyc_up (L := M ⊔ k₁) C C₁ hd hd₁ hne (CharactersWithLocalConditions.Gal_sup M k₁) le_sup_right
  obtain ⟨t₁, τ₁, D₁, -⟩ := cyc_up (L := M ⊔ k₁) C₁ C hd₁ hd hne.symm (by rw [CharactersWithLocalConditions.Gal_sup, inf_comm])
    le_sup_left
  refine ⟨nfL, cmL, t, t₁, τ, τ₁, D, D₁, condition_ascends_to_extension C hd C₁.le hk hok D, condition_ascends_to_extension C₁ hd₁ C.le hk hok₁ D₁, fun a => ?_⟩
  apply Subtype.ext
  rw [D.res]
  exact (hD _ a.2).trans (C.res a).symm

end AutomorphicTensorProduct
end
end
