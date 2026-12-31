import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.MackeyRestriction
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalLanglandsCorrespondence (UnitaryHeckeCharacterOver)
variable {k K : Fld} [NumberField k] [NumberField K]

theorem isCMField_conjugateField (hF : F0) [IsCMField k] (bk : Base k) (c : UnitaryHeckeCharacterOver k) (cm : IsCMField c.K) {s : G} (hs : s ∈ Gal k) :
    IsCMField (LocalLanglandsCorrespondence.mr.cf s c.K) := by
  obtain ⟨-, -, ⟨L, nL, cL, le, g⟩, -⟩ := hF k bk c.K c.le
  have l1 : k ≤ LocalLanglandsCorrespondence.mr.cf s c.K := fun x hx => ⟨x, c.le hx, mem_Gal.1 hs x hx⟩
  have l2 : LocalLanglandsCorrespondence.mr.cf s c.K ≤ L := by
    rintro _ ⟨y, hy, rfl⟩
    refine mem_of_fixed fun t ht => ?_
    have m := mem_Gal.1 (Gal_anti le (g.2 s⁻¹ (inv_mem hs) t ht)) y hy
    have m2 := congrArg s m
    simpa [AlgEquiv.mul_apply] using m2
  exact (hF k bk L g.1).2.1 _ l1 l2

theorem realizes_add {A B : Isob K} {Θ Θ' : Ideal Zb → G → ℂ} (a : LocalLanglandsCorrespondence.Real A Θ) (b : LocalLanglandsCorrespondence.Real B Θ') :
    LocalLanglandsCorrespondence.Real (A + B) fun P => Θ P + Θ' P := by
  obtain ⟨ua, Ba, ha⟩ := a
  obtain ⟨ub, Bb, hb⟩ := b
  refine ⟨fun π m => (Multiset.mem_add.1 m).elim (ua π) (ub π), Ba ∪ Bb, fun P hP o g hg => ?_⟩
  show Θ P g + Θ' P g = _
  rw [ha P hP (fun p m => o p (Finset.mem_union_left _ m)) g hg, hb P hP (fun p m => o p (Finset.mem_union_right _ m)) g hg]
  simp [satI, Multiset.map_add, Multiset.sum_add]

theorem exists_realizes_multiset_sum (F : Multiset (UnitaryHeckeCharacterOver K)) (h : ∀ c ∈ F, ∃ T : Isob K, LocalLanglandsCorrespondence.Real T c.R) : ∃ T : Isob K, LocalLanglandsCorrespondence.Real T (LocalLanglandsCorrespondence.RR F) := by
  induction F using Multiset.induction_on with
  | empty => exact ⟨0, fun π m => absurd m (Multiset.notMem_zero _), ∅, fun P hP _ g _ => by simp [LocalLanglandsCorrespondence.RR, satI]⟩
  | cons c F ih =>
    obtain ⟨T, hT⟩ := h c (Multiset.mem_cons_self _ _)
    obtain ⟨T', hT'⟩ := ih fun c' m => h c' (Multiset.mem_cons_of_mem m)
    have e : LocalLanglandsCorrespondence.RR (c ::ₘ F) = fun P => c.R P + LocalLanglandsCorrespondence.RR F P := funext fun P => by simp [LocalLanglandsCorrespondence.RR]
    exact ⟨T + T', e ▸ realizes_add hT hT'⟩

theorem weakBaseChange_of_realizes_res (h : k ≤ K) {T : Isob k} {T' : Isob K} {Θ Θ' : Ideal Zb → G → ℂ} (R : LocalLanglandsCorrespondence.Real T Θ) (R' : LocalLanglandsCorrespondence.Real T' Θ')
    (e : ∀ P hP, Θ' P = restrictConjCharacter (PolarisedDeformation.pt K P hP).W 1 (Θ P)) : WBC h T T' := by
  obtain ⟨-, B, hB⟩ := R
  obtain ⟨-, B', hB'⟩ := R'
  show ∀ᶠ w in cofinite, satI T' w = (satI T (und h w)).map (· ^ fd h w)
  refine LocalLanglandsCorrespondence.pg.ev_of_off (B := B ∪ B') fun P hP o => ?_
  have r := hB P hP (fun p m => o p (Finset.mem_union_left _ m))
  have r' := hB' P hP fun p m => o p (Finset.mem_union_right _ m)
  have sb := LocalCoefficients.Loc.WeilGroupRankOne.weil.sub (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt K P hP) ⟨h, rfl⟩
  obtain ⟨-, f, f0, q, d, -⟩ := sb
  have fdv : fd h (PolarisedDeformation.pt K P hP).v = f := by
    have p1 := (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi (PolarisedDeformation.pt k P hP)).2.2
    have p2 := (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi (PolarisedDeformation.pt K P hP)).2.2
    rw [fd, PolarisedDeformation.ka.under_place_point h P hP]
    exact (congrArg₂ Nat.log p1.2.symm p2.2.symm).trans (by rw [q]; exact Nat.log_pow p1.1 f)
  rw [PolarisedDeformation.ka.under_place_point h P hP, fdv]
  refine AutomorphicRepresentationsGL.psum_inj fun m => ?_
  have := hP
  obtain ⟨g, hg⟩ := ClassFieldsTheory.K.ex_deg K P (-(m : ℤ))
  have gW : (g : G) ∈ (PolarisedDeformation.pt K P hP).W := (LocalCoefficients.Loc.WeilGroupRankOne.weil.mem (PolarisedDeformation.pt K P hP) g).2 ⟨_, hg⟩
  have dg : deg K P g = -(m : ℤ) := LocalCoefficients.Loc.WeilGroupRankOne.weil.uniq (PolarisedDeformation.pt K P hP) g _ hg
  have ev : Θ' P g = Θ P g := by
    rw [e P hP]
    simp [restrictConjCharacter, subgroupExtendByZero₃, gW]
  have gk : (g : G) ∈ (PolarisedDeformation.pt k P hP).W :=
    ((LocalCoefficients.Loc.WeilGroupRankOne.weil.sub (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt K P hP) ⟨h, rfl⟩).1.symm ▸ gW |>.1)
  have a2 : Θ P g = ((satI T' (PolarisedDeformation.pt K P hP).v).map (· ^ m)).sum := by
    rw [← ev, r' g gW, dg]
    simp
  have b2 : Θ P g = (((satI T (PolarisedDeformation.pt k P hP).v).map (· ^ f)).map (· ^ m)).sum := by
    rw [r g gk, show deg k P g = f * deg K P g from d g gW, dg, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
    simp only [Function.comp]
    rw [← pow_mul, ← zpow_natCast]
    congr 1
    push_cast
    ring
  exact a2.symm.trans b2

theorem baseChange_induced_heckeCharacter (H : LocalLanglandsInputs₂) (hF : F0) : MonomialBaseChangeExists := by
  intro hA k _ _ bk K _ _ h c T ⟨cmc, uT, W⟩
  have me := LocalLanglandsCorrespondence.mEul LocalLanglandsCorrespondence.galA
  have RT : LocalLanglandsCorrespondence.Real T c.R := LocalLanglandsCorrespondence.real_of_weakAutInduction H.I me c uT W
  obtain ⟨F, hK, hR⟩ := mackey_restriction_family c h
  have bK := (hF k bk K h).1
  have rF : ∀ c' ∈ F, ∃ T', LocalLanglandsCorrespondence.Real T' c'.R := fun c' m => by
    obtain ⟨s, hs, e⟩ := hK c' m
    have := isCMField_conjugateField hF bk c cmc hs
    have : IsCMField c'.K := by
      rw [e]
      exact AutomorphicTensorProduct.isCMField_sup K _
    have u1 : Unit (heckeCharIsobaric c'.χ) := fun π m => by
      rw [heckeCharIsobaric, Multiset.mem_singleton] at m
      subst m
      exact (Hecke.unitary_iff _).2 c'.u
    obtain ⟨A, uA, wA⟩ := hA K bK c'.K c'.le (heckeCharIsobaric c'.χ) u1
    exact ⟨A, LocalLanglandsCorrespondence.real_of_weakAutInduction H.I me c' uA wA⟩
  obtain ⟨T', RT'⟩ := exists_realizes_multiset_sum F rF
  exact ⟨T', F, weakBaseChange_of_realizes_res h RT RT' hR, RT', hR⟩
end CMBaseChange
