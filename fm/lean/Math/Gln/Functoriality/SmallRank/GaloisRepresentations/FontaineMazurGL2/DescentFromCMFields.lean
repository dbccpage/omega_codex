import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.CommonInductionMember
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CyclicDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly apM)
open AutomorphicTensorProduct (Isob CF cf satI WBC)
open BaseChangeAndInduction (isobaricInfinitesimalCharacter)
open CMBaseChange (IsTemperedAlmostEverywhere₃ Tp)
open GaloisComparison (qq)
open AutomorphyLifting.E (IsAttachedHalfExponent hp)
open TotallyRealModularity.PairingOfInductions (ae_and ae_up ae_mono unit_s)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.DescentFromCMFields
open TotallyRealModularity.G
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] {R : Rep 2 (Ol l)} {ι : Ql l ≃+* ℂ}

lemma natCast_cpow_half_ne_zero {Q : ℕ} (hQ : 0 < Q) (w : ℤ) : (Q : ℂ) ^ ((w : ℂ) / 2) ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => hQ.ne' (by exact_mod_cast h.1)

lemma hw_roots_map_div_eq_of_monic {Q : ℕ} (hQ : 0 < Q) (w : ℤ) {f : ℂ[X]} (hf : f.Monic) :
    hw Q w (f.roots.map fun z => z / (Q : ℂ) ^ ((w : ℂ) / 2)) = f := by
  have s0 := natCast_cpow_half_ne_zero hQ w
  have e := (IsAlgClosed.splits f).eq_prod_roots_of_monic hf
  have c : ((fun α : ℂ => X - C ((Q : ℂ) ^ ((w : ℂ) / 2) * α)) ∘ fun z : ℂ => z / (Q : ℂ) ^ ((w : ℂ) / 2)) =
      fun z => X - C z := funext fun z => by simp only [Function.comp]; rw [mul_div_cancel₀ z s0]
  rw [hw, Multiset.map_map, c]
  exact e.symm

lemma eq_of_hw_eq_hw {Q : ℕ} (hQ : 0 < Q) (w : ℤ) {s t : Multiset ℂ} (e : hw Q w s = hw Q w t) : s = t := by
  have r : ∀ u : Multiset ℂ, (hw Q w u).roots = u.map ((Q : ℂ) ^ ((w : ℂ) / 2) * ·) := fun u => by
    have : hw Q w u = ((u.map ((Q : ℂ) ^ ((w : ℂ) / 2) * ·)).map fun a => X - C a).prod := by
      rw [hw, Multiset.map_map]; rfl
    rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  have := congrArg roots e
  rw [r, r] at this
  exact Multiset.map_injective (mul_right_injective₀ (natCast_cpow_half_ne_zero hQ w)) this

def sW (ι : Ql l ≃+* ℂ) (w : ℤ) (F : Fld) [NumberField F] (R : Rep 2 (Ol l)) (v : Pl F) : Multiset ℂ :=
  ((gen R (Classical.epsilon (IsFrob F (WeilDeligneTheory.ptV F v).P))⁻¹).val.charpoly.map ι.toRingHom).roots.map
    fun z => z / (q v : ℂ) ^ ((w : ℂ) / 2)

theorem frobH_sW_of_unramified (w : ℤ) (hR : IsHom (Gal F) R) {P : Ideal Zb} (hP : P.IsMaximal) (u : Unram F P R) :
    UnramifiedWithFrobeniusCharpoly ι F P R (hw (qq F P) w (sW ι w F R (pl F P hP))) := by
  refine ⟨u, fun φ hφ => ?_⟩
  have hQ := (WeilDeligneTheory.ptV F (pl F P hP)).max
  have := hQ
  have sm : Same F (WeilDeligneTheory.ptV F (pl F P hP)).P P :=
    (Se.place_eq_iff_same hQ hP).1 (IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV F (pl F P hP)).ov)
  have f0 : IsFrob F (WeilDeligneTheory.ptV F (pl F P hP)).P (Classical.epsilon (IsFrob F (WeilDeligneTheory.ptV F (pl F P hP)).P)) :=
    Classical.epsilon_spec (WeilDeligneTheory.ex_frob F _)
  rw [sW, ModularityQuadraticParameters.q_pl_eq_qq, TwoFieldGluing.charpoly_frobenius_eq_of_same_place hR hP sm u f0 hφ]
  exact (hw_roots_map_div_eq_of_monic (ModularityQuadraticParameters.residueNorm_pos P hP) w ((Matrix.charpoly_monic _).map _)).symm

theorem hp_eq_hw_satake {K : Fld} [NumberField K] (π : Cusp K (Fin 2)) (w : ℤ) (P : Ideal Zb) (hP : P.IsMaximal) :
    hp π w P hP = hw (qq K P) w (AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)) := rfl

theorem sphericalWithParameterAt_of_frobH_hw {w : ℤ} {K₀ : Fld} [NumberField K₀] (hF : F ≤ K₀) {P : Ideal Zb} (hP : P.IsMaximal) (hd : loc F P ≤ Gal K₀)
    {s : Pl F → Multiset ℂ} {π : Cusp K₀ (Fin 2)} (hS : Sph π P) (h₀ : UnramifiedWithFrobeniusCharpoly ι K₀ P R (hp π w P hP))
    (hf : UnramifiedWithFrobeniusCharpoly ι F P R (hw (qq F P) w (s (pl F P hP)))) : SphericalWithParameterAt F s π P hP := by
  refine ⟨hS, ?_⟩
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have hq : qq K₀ P = qq F P := PolarisedDeformation.mh1.residueCard_eq_of_split₂ hF hP hd
  have hK : IsFrob K₀ P φ := ((UnitarySimilitudeShimura.FromSplitPrimes.frob_iff hF hP hd).2 φ).2 hφ
  have h1 := h₀.2 φ hK
  rw [hf.2 φ hφ, hp_eq_hw_satake, hq] at h1
  exact (eq_of_hw_eq_hw (ModularityQuadraticParameters.residueNorm_pos P hP) w h1).symm

theorem isTemperedCuspidalWitness_of_attached₂ (H : RamanujanSelberg.TemperedSatakeParameter.H) (C : TotallyRealFunctoriality.C3T) {w : ℤ} {L : Fld} [NumberField L] [IsCMField L] (h : F ≤ L)
    {s : Pl F → Multiset ℂ} {π : Cusp L (Fin 2)} (u : π.Unitary) (a : IsAttachedHalfExponent π ι w R) {S : Finset ℕ}
    (fr : ∀ P hP, Off S P → UnramifiedWithFrobeniusCharpoly ι F P R (hw (qq F P) w (s (pl F P hP)))) : IsTemperedCuspidalWitness F s π := by
  refine ⟨u, CommonInductionMemberProof.tempered_ae_of_unitary_isCMField H C u, ?_⟩
  obtain ⟨-, B, hB⟩ := a
  refine ⟨B ∪ S, fun P hP o d => ?_⟩
  obtain ⟨sp, f⟩ := hB P hP (PotentialModularityFields₂.off_mono Finset.subset_union_left o)
  exact sphericalWithParameterAt_of_frobH_hw h hP (inf_le_left.trans d) sp f (fr P hP (PotentialModularityFields₂.off_mono Finset.subset_union_right o))

theorem exists_embedding_extension_algClosure {K : Fld} (τ : K →+* ℂ) : ∃ φ : Qb →+* ℂ, φ.comp (algebraMap K Qb) = τ := by
  let _ := τ.toAlgebra
  have : Algebra.IsAlgebraic K Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  exact ⟨(IsAlgClosed.lift : Qb →ₐ[K] ℂ).toRingHom, RingHom.ext fun x => AlgHom.commutes (IsAlgClosed.lift : Qb →ₐ[K] ℂ) x⟩

theorem pw_inf_of_hw {K : Fld} [NumberField K] {w : ℤ} {h : HodgeTateWeightFamily l} (hh : IsRegularPureWeight w h) {π : Cusp K (Fin 2)}
    (e : ∀ φ : Qb →+* ℂ, π.inf (φ.comp (algebraMap K Qb)) = (h (ι.symm.toRingHom.comp φ)).map fun x : ℤ => (w : ℂ) / 2 - x)
    (τ : K →+* ℂ) : IsSymmetricWeightPairOfParity w (π.inf τ) := by
  obtain ⟨φ, rfl⟩ := exists_embedding_extension_algClosure τ
  obtain ⟨a, b, lt, sm, hj⟩ := hh (ι.symm.toRingHom.comp φ)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = b - a := ⟨(b - a).toNat, by omega⟩
  have ck : (k : ℂ) = b - a := by exact_mod_cast hk
  have cw : (w : ℂ) = a + b := by exact_mod_cast sm.symm
  refine ⟨k, by omega, ⟨-a, by omega⟩, ?_⟩
  rw [e, hj, PolarisedDeformation.apM]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  simp [Multiset.range_succ, ck, cw]
  rw [show ((a : ℂ) + b) / 2 - a = (b - a) * (1 - (2 - 1) / 2) by ring,
    show ((a : ℂ) + b) / 2 - b = -((b - a) * ((2 - 1) / 2)) by ring]

theorem inf_dn (ib : InfinitesimalCharWeakBaseChange) {k K : Fld} [NumberField k] [NumberField K] (tk : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) (tK : TotallyRealFunctoriality.IsTotallyRealOrCM₂ K) (h : k ≤ K)
    {ρ : Cusp k (Fin 2)} {π : Cusp K (Fin 2)} (uρ : ρ.Unitary) (uπ : π.Unitary) (b : WBC h {cf ρ two_pos} {cf π two_pos})
    (φ : Qb →+* ℂ) : ρ.inf (φ.comp (algebraMap k Qb)) = π.inf (φ.comp (algebraMap K Qb)) := by
  have e := ib k K h _ _ tk tK (unit_s uρ) (unit_s uπ) b (φ.comp (algebraMap K Qb))
  have e1 : BaseChangeAndInduction.isobaricInfinitesimalCharacter ({cf π two_pos} : Isob K) (φ.comp (algebraMap K Qb)) = π.inf (φ.comp (algebraMap K Qb)) :=
    Multiset.singleton_bind _ _
  have e2 : BaseChangeAndInduction.isobaricInfinitesimalCharacter ({cf ρ two_pos} : Isob k) (φ.comp (algebraMap k Qb)) = ρ.inf (φ.comp (algebraMap k Qb)) :=
    Multiset.singleton_bind _ _
  have e3 : (φ.comp (algebraMap K Qb)).comp (AutomorphicRepresentationsGL.incl h) = φ.comp (algebraMap k Qb) := RingHom.ext fun _ => rfl
  rw [e3, e2, e1] at e
  exact e.symm

theorem exists_isTemperedCuspidalWitness_regularWeight (hU : CuspidalityRegularWeight) (hI : InfinitesimalCharWeakBaseChange) (hB : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hF : CyclicBaseChange.BcF) (Tb : BaseChangeInductionTraces) {w : ℤ} {L K : Fld}
    [NumberField L] [IsCMField L] [NumberField K] [IsCMField K] (hL : F ≤ L) (h : L ≤ K) {s : Pl F → Multiset ℂ}
    {π₁ : Cusp L (Fin 2)} (wt : IsTemperedCuspidalWitness F s π₁) (pw : ∀ τ, IsSymmetricWeightPairOfParity w (π₁.inf τ)) (hR : IsRep (Gal F) R) (hi : Irr (Gal K) (red R))
    {S : Finset ℕ} (fr : ∀ P hP, Off S P → UnramifiedWithFrobeniusCharpoly ι F P R (hw (qq F P) w (s (pl F P hP)))) :
    ∃ π : Cusp K (Fin 2), IsTemperedCuspidalWitness F s π := by
  have hFK := hL.trans h
  obtain ⟨A, uA, bA⟩ := hB L K h (Or.inr inferInstance) (Or.inr inferInstance) {cf π₁ two_pos} (unit_s wt.1)
  have rk : AutomorphicTensorProduct.rank A = 2 := ((hF L K h).1 _ _ bA).trans (by simp [AutomorphicTensorProduct.rank])
  have inf : ∀ φ, IsSymmetricWeightPairOfParity w (isobaricInfinitesimalCharacter A φ) := fun φ => by
    rw [hI L K h _ A (Or.inr inferInstance) (Or.inr inferInstance) (unit_s wt.1) uA bA φ]
    simpa [isobaricInfinitesimalCharacter] using pw _
  obtain ⟨tA, sA⟩ := (Tb L K h {cf π₁ two_pos} A).1 bA
  have m : AlmostAllDegreeOnePlaces K fun P hP => sI A P hP = s (pl F P hP) := ae_mono (ae_and sA (ae_up h wt.2.2)) fun P hP _ e => by
    rw [e.1]
    simpa [sI, satI] using e.2.2
  have f : AlmostAllDegreeOnePlaces K fun P hP => UnramifiedWithFrobeniusCharpoly ι K P R (hw (qq K P) w (sI A P hP)) := by
    obtain ⟨B, hB'⟩ := m
    refine ⟨B ∪ S, fun P hP o d => ?_⟩
    have ld : loc F P ≤ Gal K := inf_le_left.trans d
    show UnramifiedWithFrobeniusCharpoly ι K P R (hw (qq K P) w (sI A P hP))
    rw [hB' P hP (PotentialModularityFields₂.off_mono Finset.subset_union_left o) d, PolarisedDeformation.mh1.residueCard_eq_of_split₂ hFK hP ld]
    have f0 := fr P hP (PotentialModularityFields₂.off_mono Finset.subset_union_right o)
    exact ⟨fun g hg => f0.1 g ⟨hg.1, Gal_anti hFK hg.2⟩,
      fun φ hφ => f0.2 φ (((UnitarySimilitudeShimura.FromSplitPrimes.frob_iff hFK hP ld).2 φ).1 hφ)⟩
  obtain ⟨π, rfl⟩ := hU l w K ι A R uA rk inf (CommonInductionMemberProof.res hFK hR) hi f
  obtain ⟨B, hB'⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (TwoFieldGluing.sph_ev π)
  refine ⟨π, uA _ (Multiset.mem_singleton_self _), tA wt.2.1, ae_mono (ae_and m ⟨B, fun P hP o _ => hB' P hP o⟩) fun P hP _ e => ?_⟩
  exact ⟨⟨hP, e.2⟩, by simpa [sI, satI] using e.1⟩

theorem iso_of_degree_one_places {w : ℤ} {L : Fld} [NumberField L] (h : F ≤ L) {R' : Rep 2 (Ol l)} {ρ : Cusp F (Fin 2)} {s : Pl F → Multiset ℂ}
    (hR : IsRep (Gal F) R) (hR' : IsRep (Gal F) R') (i : Irr (Gal L) (red R)) {S : Finset ℕ}
    (fr : ∀ P hP, Off S P → UnramifiedWithFrobeniusCharpoly ι F P R (hw (qq F P) w (s (pl F P hP))))
    (f' : ∀ P (hP : P.IsMaximal), (l : Zb) ∉ P → Sph ρ P → UnramifiedWithFrobeniusCharpoly ι F P R' (hp ρ w P hP))
    (m : AlmostAllDegreeOnePlaces L fun P hP => Sph ρ P ∧ AutomorphicTensorProduct.sat (ρ.loc (pt F P hP).v) = s (pl F P hP)) : Iso (Gal L) (gen R) (gen R') := by
  obtain ⟨B, hB⟩ := m
  refine TwoFieldGluing.iso_on (CommonInductionMemberProof.res h hR) (CommonInductionMemberProof.res h hR') i (B ∪ S ∪ {l}) fun P hP o d φ hφ => ?_
  have oB : Off B P := PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o
  have oS : Off S P := PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o
  have hl : (l : Zb) ∉ P := o l (by simp) Fact.out
  have hF : IsFrob F P φ := ((UnitarySimilitudeShimura.FromSplitPrimes.frob_iff h hP (inf_le_left.trans d)).2 φ).1 hφ
  obtain ⟨sp, e⟩ := hB P hP oB d
  have a := (f' P hP hl sp).2 φ hF
  have b := (fr P hP oS).2 φ hF
  have c : hp ρ w P hP = hw (qq F P) w (s (pl F P hP)) := by rw [← e]; rfl
  exact Polynomial.map_injective _ ι.injective (b.trans (c.symm.trans a.symm))

theorem egW (H : RamanujanSelberg.TemperedSatakeParameter.H) : DisjointCMDescentRegularImplication := by
  intro gl com cu hI bw c3 hF tb l w _ B L₁ L₂ _ _ _ _ _ ι h R π₁ π₂ hh tB g₁ g₂ dj hR ⟨S, hS⟩ irr a₁ a₂
  have := tB.2
  have n₃ : NumberField (L₁ ⊔ L₂ : Fld) := CharactersWithLocalConditions.nf _
  have c₃ : IsCMField (L₁ ⊔ L₂ : Fld) := AutomorphicTensorProduct.isCMField_sup _ _
  have l₁ : Gal (L₁ ⊔ L₂) ≤ Gal L₁ := Gal_anti le_sup_left
  have l₂ : Gal (L₁ ⊔ L₂) ≤ Gal L₂ := Gal_anti le_sup_right
  have fr : ∀ P hP, Off S P → UnramifiedWithFrobeniusCharpoly ι B P R (hw (qq B P) w (sW ι w B R (pl B P hP))) :=
    fun P hP o => frobH_sW_of_unramified w hR.1 hP (hS P hP o)
  have W₁ := isTemperedCuspidalWitness_of_attached₂ H c3 g₁.1 a₁.1 a₁.2.2 fr
  have W₂ := isTemperedCuspidalWitness_of_attached₂ H c3 g₂.1 a₂.1 a₂.2.2 fr
  obtain ⟨σ, W⟩ := exists_isTemperedCuspidalWitness_regularWeight (K := L₁ ⊔ L₂) cu hI bw hF tb g₁.1 le_sup_left W₁ (pw_inf_of_hw hh a₁.2.1) hR irr fr
  obtain ⟨ρ, uρ, b₁, b₂⟩ := com B L₁ L₂ _ _ g₁ g₂ π₁ π₂ σ rfl dj W₁ W₂ W
  have dn : ∀ φ : Qb →+* ℂ, ρ.inf (φ.comp (algebraMap B Qb)) =
      (h (ι.symm.toRingHom.comp φ)).map fun x : ℤ => (w : ℂ) / 2 - x := fun φ =>
    (inf_dn hI (.inl inferInstance) (.inr inferInstance) g₁.1 uρ a₁.1 b₁ φ).trans (a₁.2.1 φ)
  obtain ⟨R', hR', -, f'⟩ := gl w B ρ l ι uρ (pw_inf_of_hw hh dn)
  have f'' : ∀ P (hP : P.IsMaximal), (l : Zb) ∉ P → Sph ρ P → UnramifiedWithFrobeniusCharpoly ι B P R' (hp ρ w P hP) := f'
  have i₁ := iso_of_degree_one_places g₁.1 hR hR' (irr.mono l₁) fr f'' (CommonInductionMemberProof.match0 tb g₁.1 b₁ W₁)
  have i₂ := iso_of_degree_one_places g₂.1 hR hR' (irr.mono l₂) fr f'' (CommonInductionMemberProof.match0 tb g₂.1 b₂ W₂)
  obtain ⟨X, hX⟩ := TwoFieldGluing.iso_glue (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen hR.1) (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen hR'.1) (Gal_anti g₁.1) (Gal_anti g₂.1)
    ((TensorProductLifting.irr_gen irr).mono (le_inf l₁ l₂)) i₁ i₂ dj
  have cp : ∀ P (hP : P.IsMaximal) φ, (l : Zb) ∉ P → Sph ρ P → IsFrob B P φ →
      (gen R φ⁻¹).val.charpoly.map ι.toRingHom = hp ρ w P hP := fun P hP φ hl sp h => by
    have e := (f' P hP hl sp).2 φ h
    rw [hX _ (inv_mem h.1), Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj] at e
    exact e
  obtain ⟨C, hC⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (TwoFieldGluing.sph_ev ρ)
  refine ⟨ρ, uρ, dn, hR, insert l (C ∪ S), fun P hP o => ?_⟩
  have oC : Off C P := PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o
  have oS : Off S P := PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o
  have hl : (l : Zb) ∉ P := o l (by simp) Fact.out
  exact ⟨⟨hP, hC P hP oC⟩, hS P hP oS, fun φ h => cp P hP φ hl ⟨hP, hC P hP oC⟩ h⟩
end TotallyRealModularity.DescentFromCMFields
end
end
section
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp UC Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction und fd)
open AutomorphyLifting.E (IsAttachedHalfExponent hp)
open AutomorphyLifting.E.HalfExponentBaseChange (sq tF isAttachedHalfExponent_iff baseChange_iff_isAttachedHalfExponent)
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.DescentFromCMFields
open PrimeCyclicDescent G CyclicDescentNormLemmas
variable {l : ℕ} [Fact l.Prime] {k K : Fld} [NumberField k] [NumberField K]
def tt (ι : Ql l ≃+* ℂ) (w : ℤ) (k : Fld) [NumberField k] (r : Rep 2 (Ql l)) (P : Ideal Zb) : ℂ :=
  nt ι k r P * ((√(GaloisComparison.qq k P) : ℝ) : ℂ) / sq k P w

theorem tt_inv (ι : Ql l ≃+* ℂ) (w : ℤ) {r : Rep 2 (Ql l)} (hr : IsHom (Gal k) r) {x : G} (hx : x ∈ Gal k) (P : Ideal Zb) :
    tt ι w k r (x • P) = tt ι w k r P := by
  have q : GaloisComparison.qq k (x • P) = GaloisComparison.qq k P := by
    simp only [GaloisComparison.qq]; rw [← Same.under ⟨x, hx, rfl⟩]
  simp only [tt, AutomorphyLifting.E.HalfExponentBaseChange.sq, nt_smul ι hr hx P, q]

theorem tt_top (ι : Ql l ≃+* ℂ) (w : ℤ) {r : Rep 2 (Ql l)} {P : Ideal Zb} (le : k ≤ K) (hr : IsHom (Gal k) r)
    (hP : P.IsMaximal) (u : Unram k P r) (hd : Dec P ≤ Gal K) {s : Multiset ℂ}
    (e : ∀ φ, IsFrob K P φ → (r φ⁻¹).val.charpoly.map ι.toRingHom = (s.map fun α : ℂ => X - C (sq K P w * α)).prod) :
    s.sum = tt ι w k r P := by
  have := hP
  obtain ⟨φ, f⟩ := WeilDeligneTheory.ex_frob k P
  obtain ⟨q, f'⟩ := frob_top le hP f (hd (BaseChangeAndInduction.Ch.frob_dec f))
  have t := tr_of ι _ s _ (e φ f')
  have e1 : sq K P w = sq k P w := by simp only [AutomorphyLifting.E.HalfExponentBaseChange.sq, q]
  have n1 := AutomorphyLifting.E.HalfExponentBaseChange.sq_ne k hP w
  have n2 := PrimeCyclicDescent.sq_ne k P
  rw [tt, nt_eq_trace_div_sqrt ι hr hP u f, t, e1]
  field_simp

theorem hasFr_twist_regularWeight {N : Fld} (fN : FiniteDimensional ℚ N) (ι : Ql l ≃+* ℂ) {w : ℤ} {T : Rep 2 (Ql l)} {χ : Gal k →* ℂˣ} {η : Hecke k}
    (tr : ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) (a : AutomorphicRepresentationsGL.IsArt χ η) (rT : AutomorphicRepresentationsGL.IsRepQ (Gal k) T) {ρ : Cusp k (Fin 2)}
    (f : AutomorphicRepresentationsGL.HasFr k ι T (tF ρ w)) : AutomorphicRepresentationsGL.HasFr k ι (AutomorphicRepresentationsGL.twF ι T χ) (tF (ρ.tw η) w) := by
  refine (AutomorphicRepresentationsGL.characterTwist_spec fN ι tr rT).2.2.2 _ _ f ?_
  have hc := AutomorphicRepresentationsGL.cont_fin (N := N) fN tr
  refine (((AutomorphicRepresentationsGL.ae_Ine_le_gal fN).and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.eta_unr_ae η))).and
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ))).mono fun P hP H φ hφ => ?_
  obtain ⟨⟨i, u⟩, s⟩ := H
  have u := u hP
  have s := s hP
  have := hP
  obtain ⟨hw, hi⟩ := AutomorphicRepresentationsGL.frob_phi WeilDeligneTheory.weil inferInstance hP hφ
  have e1 := PolarisedDeformation.hv.artin_local_uniformizer_eq_frobenius hc a hP u hw
  have e2 : χ φ⁻¹ = χ ⟨_, hw⟩ := by
    have : χ (φ * ⟨_, hw⟩) = 1 := tr _ (i hi.1)
    rw [map_mul] at this
    rw [map_inv]
    exact inv_eq_of_mul_eq_one_right this
  have s' : ((ρ.tw η).loc (pt k P hP).v).Sph := QuadraticExtensionCharacter.sph_tw u s
  rw [tF, tF, dif_pos hP, dif_pos hP, BaseChangeAndInduction.SupportCharacterSeparation.sat_tw AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds ρ two_pos η s s']
  rw [Multiset.map_map, Multiset.map_map, e2, e1]
  refine Multiset.map_congr rfl fun α _ => ?_
  simp only [Function.comp, mul_assoc]

theorem attached_descent_prime_degree [IsTotallyReal k] [IsTotallyReal K] (gw : GaloisRepRegularParitiousWeight) (cy : CyclicPrimeDegreeUnitaryDescent) (ib : InfinitesimalCharWeakBaseChange) (ι : Ql l ≃+* ℂ) {w : ℤ} {h : HodgeTateWeightFamily l}
    (hh : IsRegularPureWeight w h) {R : Rep 2 (Ol l)} (g : GalOver k K) (hd : (k.relfinrank K).Prime) (rep : IsRep (Gal k) R)
    (un : AutomorphyLifting.UnrAe k R) (irr : Irr (Gal K) (red R)) (m : ∃ π : Cusp K (Fin 2), IsAttachedUnitaryOfWeight ι w h R π) :
    ∃ π : Cusp k (Fin 2), IsAttachedUnitaryOfWeight ι w h R π := by
  obtain ⟨π, uπ, iπ, aπ⟩ := m
  obtain ⟨S, hS⟩ := un
  have rQ := AutomorphicRepresentationsGL.isRep_genericFibre rep
  have rK := PolarisedDeformation.hv.isRepQ_mono_subgroup (Gal_anti g.1) rQ
  obtain ⟨-, B, hB⟩ := id aπ
  have hs : AlmostAllDegreeOnePlaces K fun P hP => (sI ({cf π two_pos} : Isob K) P hP).sum = tt ι w k (gen R) P :=
    ⟨B ∪ S, fun P hP o hd => by
      have oB : Off B P := fun p m => o p (Finset.mem_union_left _ m)
      have oS : Off S P := fun p m => o p (Finset.mem_union_right _ m)
      have e : sI ({cf π two_pos} : Isob K) P hP = AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) := Bx.satI_singleton₂ _ _ _
      show (sI ({cf π two_pos} : Isob K) P hP).sum = tt ι w k (gen R) P
      rw [e]
      exact tt_top ι w g.1 rQ.1 hP (unr_gen (hS P hP oS)) hd fun φ f => (hB P hP oB).2.2 φ f⟩
  obtain ⟨ρ, uρ, b⟩ := cy k K g π (tt ι w k (gen R)) hd uπ (fun x hx P => tt_inv ι w rQ.1 hx P) hs
  have dn := fun φ => (inf_dn ib (.inl ‹_›) (.inl ‹_›) g.1 uρ uπ b φ).trans (iπ φ)
  obtain ⟨R', rep', ss', fr'⟩ := gw w k ρ l ι uρ (pw_inf_of_hw hh dn)
  have rQ' := AutomorphicRepresentationsGL.isRep_genericFibre rep'
  obtain ⟨C, hC⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ)
  have aρ : IsAttachedHalfExponent ρ ι w R' := ⟨rep', C ∪ {l}, fun P hP o => by
    have oC : Off C P := fun p m => o p (Finset.mem_union_left _ m)
    have hl : (l : Zb) ∉ P := o l (Finset.mem_union_right _ (Finset.mem_singleton_self _)) Fact.out
    exact ⟨⟨hP, hC P hP oC⟩, fr' P hP hl ⟨hP, hC P hP oC⟩⟩⟩
  have aR' : IsAttachedHalfExponent π ι w R' := (baseChange_iff_isAttachedHalfExponent two_pos aρ π g.1).1 ⟨g.1, two_pos, b⟩
  obtain ⟨-, -, f'⟩ := isAttachedHalfExponent_iff.1 aR'
  obtain ⟨-, -, f⟩ := isAttachedHalfExponent_iff.1 aπ
  obtain ⟨-, -, fρ⟩ := isAttachedHalfExponent_iff.1 aρ
  have iG : Irr (Gal K) (gen R) := TensorProductLifting.irr_gen irr
  have cheb := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨Y, hY⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev cheb 2 l K ι (gen R) (gen R') (tF π w) inferInstance rK
    (PolarisedDeformation.hv.isRepQ_mono_subgroup (Gal_anti g.1) rQ') (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ iG)
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff 2 l k K (gen R') inferInstance g.1 rQ'.1 ss') f f'
  obtain ⟨ψ, p1, p2⟩ := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_of_res two_pos ι g rQ.1 rQ'.1 iG Y hY
  have p3 : ∀ g : Gal k, (g : G) ∈ Gal K → ψ⁻¹ g = 1 := fun g hg => by simp [p1 g hg]
  obtain ⟨η, uη, hcη, a⟩ := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.ex_h (L := K) ψ⁻¹ p3
  have F : AutomorphicRepresentationsGL.HasFr k ι (gen R) (tF (ρ.tw η) w) :=
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps 2 l k ι _ _ inferInstance (AutomorphicRepresentationsGL.characterTwist_spec inferInstance ι p3 rQ').1 (hasFr_twist_regularWeight inferInstance ι p3 a rQ' fρ)).1 _
      (Iso.symm ⟨Y, fun g hg => Units.ext ?_⟩)
  · have uτ : (ρ.tw η).Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricTwist uη (PairingOfInductions.unit_s uρ) (cf (ρ.tw η) two_pos)
      (Multiset.mem_map.2 ⟨_, Multiset.mem_singleton_self _, rfl⟩)
    have aτ : IsAttachedHalfExponent (ρ.tw η) ι w R := isAttachedHalfExponent_iff.2 ⟨rep, PolarisedDeformation.ka.sph_AE _, F⟩
    obtain ⟨_, _, bτ⟩ := (baseChange_iff_isAttachedHalfExponent two_pos aτ π g.1).2 aπ
    exact ⟨ρ.tw η, uτ, fun φ => (inf_dn ib (.inl ‹_›) (.inl ‹_›) g.1 uτ uπ bτ φ).trans (iπ φ), aτ⟩
  · rw [AutomorphicRepresentationsGL.characterTwist_val _ _ _ hg, p2 g hg, Units.val_mul, Units.val_mul, AutomorphicRepresentationsGL.characterTwist_val _ _ _ hg, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, ← map_mul]
    simp

theorem attached_descent_soluble (gw : GaloisRepRegularParitiousWeight) (cy : CyclicPrimeDegreeUnitaryDescent) (ib : InfinitesimalCharWeakBaseChange) {B : Fld} [NumberField B] (ι : Ql l ≃+* ℂ) {w : ℤ} {h : HodgeTateWeightFamily l}
    (hh : IsRegularPureWeight w h) {R : Rep 2 (Ol l)} (tB : TR B) (irr : Irr (Gal B) (red R)) (m : ∃ π : Cusp B (Fin 2), IsAttachedUnitaryOfWeight ι w h R π) (n : ℕ) :
    ∀ (F : Fld) [NumberField F], F.relfinrank B = n → TR F → SolStep F B → IsRep (Gal F) R → AutomorphyLifting.UnrAe F R →
      ∃ π : Cusp F (Fin 2), IsAttachedUnitaryOfWeight ι w h R π := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F _ e tF' ss rep un
    by_cases hFB : F = B
    · subst hFB
      exact m
    obtain ⟨k₁, nf, d, s, σ, η, hd, C, s1, lt⟩ := SolubleTowers.Tw.first_step F B ss hFB
    have := tB.2
    have := tF'.2
    have t₁ : IsTotallyReal k₁ := tr_sub s1.1
    have hr : (F.relfinrank k₁).Prime := (AutomorphicTensorProduct.relfinrank_cyc C hd).symm ▸ hd
    obtain ⟨χ₀, c, -⟩ := C.eta
    have go : GalOver F k₁ := ⟨C.le, AutomorphicRepresentationsGL.ker_norm χ₀ c (Gal_anti C.le)⟩
    obtain ⟨S, hS⟩ := un
    refine attached_descent_prime_degree gw cy ib ι hh go hr rep ⟨S, hS⟩ (Irr.mono irr (Gal_anti s1.1))
      (ih _ (e ▸ lt) k₁ rfl ⟨inferInstance, t₁⟩ s1 ⟨rep.1.mono (Gal_anti C.le), rep.2.mono (Gal_anti C.le)⟩
        ⟨S, fun P hP o g hg => hS P hP o g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, Gal_anti C.le (Subgroup.mem_inf.1 hg).2⟩)⟩)
end TotallyRealModularity.DescentFromCMFields
namespace TotallyRealModularity.G
theorem disjointCMDescentRegularImplication_holds (H : RamanujanSelberg.TemperedSatakeParameter.H) : DisjointCMDescentRegularImplication := DescentFromCMFields.egW H
theorem solWOf : SolWOf := fun gw ib AC C f T Tb _ _ _ F _ _ _ ι _ _ hh tF tB ss rep un irr m =>
  DescentFromCMFields.attached_descent_soluble gw (CyclicDescentNormLemmas.cyclicPrimeDegreeUnitaryDescent_of_traces ⟨AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of LocalLanglandsCorrespondence.Top.coh, LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal⟩ AC C f T Tb) ib ι hh tB irr m _ F rfl tF ss rep un
end TotallyRealModularity.G
end
end
