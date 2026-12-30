import Gln.Functoriality.SmallRank.LinearAlgebra.CommutingMatrices.CommonEigenvectors
import Gln.Functoriality.SmallRank.NumberFields.CMFields.CMChainDegree
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.Defs
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.SubquotientExistence
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.LocalLevels
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.IwahoriCharacter
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open NumberField
open scoped Classical
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH.DegreeShiftingLevels
open _root_.ArithmeticGroupCohomology
open _root_.ArithmeticGroupCohomology.DegreeShiftingLevels
variable {F : CharactersWithLocalConditions.Fld} [NumberField F]
theorem not_dvd_relIndex_iwahori {l : ℕ} (hl : l.Prime) {w : Pl F} (hd : DegOne l w) : ¬ l ∣ (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2).relIndex (TameTaylorWilesSystems.Kx w 2) := by
  obtain ⟨-, h1, h2⟩ := hd
  have h0 : (l : Fv w) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact WithZero.zero_ne_coe h2
  have hp : TameTaylorWilesSystems.Unif (Units.mk0 (l : Fv w) h0) := h2
  have hc := DerivedPatching.UOperatorInvertibility.card_iwahori_double_coset_eq_absNorm hp
  have hq : Ideal.absNorm w.asIdeal = l ^ commonResidueDegree F l := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact h1
  rw [hq] at hc
  have : Finite (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 ⧸ DerivedPatching.UOperatorInvertibility.ConjugateIntersectionSubgroup₂ (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2) DerivedPatching.UOperatorInvertibility.swapMatrix₄ (DerivedPatching.UOperatorInvertibility.om (Units.mk0 (l : Fv w) h0))) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact (pow_pos hl.pos _).ne')
  have e : (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2).relIndex (TameTaylorWilesSystems.Kx w 2) = l ^ commonResidueDegree F l + 1 := by
    have := Nat.card_congr (Equiv.ofBijective _ (DerivedPatching.UOperatorInvertibility.bm_bijective (DerivedPatching.UOperatorInvertibility.bn hp)))
    rw [Finite.card_option, hc] at this
    exact this.symm
  rw [e]
  intro h
  exact hl.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_pow_self l (commonResidueDegree_pos (F := F) l).ne')).1 h))
end VH.DegreeShiftingLevels

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open NumberField
open scoped Classical
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH.DegreeShiftingLevels
open _root_.ArithmeticGroupCohomology
open _root_.ArithmeticGroupCohomology.DegreeShiftingLevels
export _root_.ArithmeticGroupCohomology.DegreeShiftingLevels (detOneModLevel detOneModLevel_det detOneModLevel_le detOneModLevel_normal detOneModLevel_open iwahori_le_maximalCompact₆ localLevel_eq_maximalCompact_of_notMem maximalCompact_le_integralGL₂)
variable {F : CharactersWithLocalConditions.Fld} [NumberField F]
theorem levels (hFS : FintzenShinPairExists) (l m : ℕ) (hl : l.Prime) (hm : 0 < m) (S X Y : Finset (Pl F)) (I : Set (Pl F))
    (hS : ∀ w ∈ S, DegOne l w) (hSX : ∀ w ∈ S, w ∉ X) (hSY : ∀ w ∈ S, w ∉ Y) (hXY : ∀ w ∈ X, w ∉ Y)
    (hSI : ∀ w ∈ I, w ∉ S) :
    ∃ J J₁ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2), (∀ w ∈ S, IsIwahoriCongruenceSubgroup w m (J w)) ∧ (∀ w ∈ X, IsDet1 w (J w)) ∧
      (∀ w, w ∉ S → w ∉ X → J w = DerivedPatching.IwahoriLevelOn Y w) ∧ IsLev J ∧ Small Y I J ∧ Small Y I J₁ ∧ (∀ w ∈ I, J₁ w = DerivedPatching.IwahoriLevelOn Y w) ∧
      ∀ w, J w ≤ J₁ w ∧ ((J w).subgroupOf (J₁ w)).Normal ∧ ¬ l ∣ (J₁ w).relIndex (DerivedPatching.IwahoriLevelOn Y w) := by
  have ch : ∀ w : Pl F, ∃ K : Subgroup (TameTaylorWilesSystems.Gv w 2), w ∈ S → IsIwahoriCongruenceSubgroup w m K ∧ IsOpen (K : Set (TameTaylorWilesSystems.Gv w 2)) ∧
      K ≤ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 ∧ (K.subgroupOf (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2)).Normal := fun w => by
    by_cases h : w ∈ S
    · obtain ⟨K, hK⟩ := (hFS F w l m hl hm (hS w h)).2
      exact ⟨K, fun _ => hK⟩
    · exact ⟨⊥, fun h' => absurd h' h⟩
  choose Jm hJm using ch
  let J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2) := fun w => if w ∈ S then Jm w else if w ∈ X then detOneModLevel w else DerivedPatching.IwahoriLevelOn Y w
  let J₁ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2) := fun w => if w ∈ S then TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 else DerivedPatching.IwahoriLevelOn Y w
  have eS : ∀ w ∈ S, J w = Jm w := fun w h => if_pos h
  have eX : ∀ w, w ∉ S → w ∈ X → J w = detOneModLevel w := fun w h h' => (if_neg h).trans (if_pos h')
  have eO : ∀ w, w ∉ S → w ∉ X → J w = DerivedPatching.IwahoriLevelOn Y w := fun w h h' => (if_neg h).trans (if_neg h')
  have fS : ∀ w ∈ S, J₁ w = TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 := fun w h => if_pos h
  have fO : ∀ w, w ∉ S → J₁ w = DerivedPatching.IwahoriLevelOn Y w := fun w h => if_neg h
  have lJw := LocallySymmetricDeRham.HeckeIwahoriComparison.lev_J Y
  have hopen : ∀ w, IsOpen (J w : Set (TameTaylorWilesSystems.Gv w 2)) ∧ J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := fun w => by
    by_cases h : w ∈ S
    · rw [eS w h]
      exact ⟨(hJm w h).2.1, ((hJm w h).2.2.1.trans (iwahori_le_maximalCompact₆ w)).trans (maximalCompact_le_integralGL₂ w)⟩
    · by_cases h' : w ∈ X
      · rw [eX w h h']; exact ⟨detOneModLevel_open w, (detOneModLevel_le w).trans (maximalCompact_le_integralGL₂ w)⟩
      · rw [eO w h h']; exact lJw.1 w
  have hfin : Set.Finite {w | J w ≠ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)} :=
    (lJw.2.union ((S.finite_toSet).union X.finite_toSet)).subset fun w hw => by
      by_contra hn
      simp only [Set.mem_union, not_or, Finset.mem_coe] at hn
      exact hw ((eO w hn.2.1 hn.2.2).trans (by_contra hn.1))
  have hopen₁ : ∀ w, IsOpen (J₁ w : Set (TameTaylorWilesSystems.Gv w 2)) ∧ J₁ w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := fun w => by
    by_cases h : w ∈ S
    · rw [fS w h]; exact ⟨TameTaylorWilesSystems.A2.par_open _, (iwahori_le_maximalCompact₆ w).trans (maximalCompact_le_integralGL₂ w)⟩
    · rw [fO w h]; exact lJw.1 w
  have hfin₁ : Set.Finite {w | J₁ w ≠ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)} :=
    (lJw.2.union S.finite_toSet).subset fun w hw => by
      by_contra hn
      simp only [Set.mem_union, not_or, Finset.mem_coe] at hn
      exact hw ((fO w hn.2).trans (by_contra hn.1))
  have hY : ∀ w ∈ Y, w ∉ S ∧ w ∉ X := fun w h => ⟨fun h' => hSY w h' h, fun h' => hXY w h' h⟩
  have hle : ∀ w, J w ≤ J₁ w := fun w => by
    by_cases h : w ∈ S
    · rw [eS w h, fS w h]; exact (hJm w h).2.2.1
    · rw [fO w h]
      by_cases h' : w ∈ X
      · rw [eX w h h', localLevel_eq_maximalCompact_of_notMem (hXY w h')]; exact detOneModLevel_le w
      · rw [eO w h h']
  have hle₁ : ∀ w, J₁ w ≤ DerivedPatching.IwahoriLevelOn Y w := fun w => by
    by_cases h : w ∈ S
    · rw [fS w h, localLevel_eq_maximalCompact_of_notMem (hSY w h)]; exact iwahori_le_maximalCompact₆ w
    · rw [fO w h]
  refine ⟨J, J₁, fun w h => ?_, fun w h => ?_, eO, ⟨hopen, hfin⟩, ⟨⟨hopen, hfin⟩, fun w => (hle w).trans (hle₁ w),
    fun w h => eO w (hY w h).1 (hY w h).2, fun w h => ?_⟩, ⟨⟨hopen₁, hfin₁⟩, hle₁, fun w h => fO w (hY w h).1,
    fun w h => Or.inl (fO w (hSI w h))⟩, fun w h => fO w (hSI w h), fun w => ⟨hle w, ?_, ?_⟩⟩
  · rw [eS w h]; exact (hJm w h).1
  · have hs : w ∉ S := fun h' => hSX w h' h
    rw [eX w hs h]; exact detOneModLevel_det w
  · have hs := hSI w h
    by_cases h' : w ∈ X
    · refine Or.inr ⟨hXY w h', ?_⟩
      rw [eX w hs h']; exact detOneModLevel_det w
    · exact Or.inl (eO w hs h')
  · by_cases h : w ∈ S
    · rw [eS w h, fS w h]; exact (hJm w h).2.2.2
    · rw [fO w h]
      by_cases h' : w ∈ X
      · rw [eX w h h', localLevel_eq_maximalCompact_of_notMem (hXY w h')]; exact detOneModLevel_normal w
      · rw [eO w h h', Subgroup.subgroupOf_self]; infer_instance
  · by_cases h : w ∈ S
    · rw [fS w h, localLevel_eq_maximalCompact_of_notMem (hSY w h)]; exact not_dvd_relIndex_iwahori hl (hS w h)
    · rw [fO w h, Subgroup.relIndex_self]
      exact fun hh => hl.one_lt.ne' (Nat.dvd_one.1 hh)
end VH.DegreeShiftingLevels

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (coh rationalToAdelicPGL groupRingToCoefficients)
open _root_.MiddleDegreeVanishing.VH.DegreeShiftingLevels in
open _root_.ArithmeticGroupCohomology.DegreeShiftingLevels hiding ann_of desc not_dvd_relIndex_iwahori₂ levels in
theorem degreeShiftingUniformUnramified_of (hP : VH.PieceEx) (hD : VH.LevelCoefficientDescent) (hS : ArithmeticGroupCohomology.SiegelSystemExists) (hF : VH.FiniteAndVanishingAboveDim) (hC : ArithmeticGroupCohomology.ChevalleySplitModuli) (hPs : VH.PsiEx2)
    (hL : ArithmeticGroupCohomology.LamEx) (hLr : VH.LargePrimePlacesUnramified) (hFS : VH.FintzenShinPairExists) (hJ : VH.StablePlaceSetExistsUnramified) : LocalGlobalTorsion.DegreeShiftingUniformUnramified := by
  obtain ⟨C₀, hP⟩ := hP
  refine ⟨max C₀ 5, fun F _ _ => ⟨3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1, ?_⟩⟩
  intro l _ ι E q N m Y Yu B c ϖ a u Z ρb hBs hU hLg hOk ha w₀ hw₀ Av E₁ hE₁ hfd
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨E₁, ∅, Empty, inferInstance, fun i => i.elim, le_rfl, hfd, Finset.disjoint_empty_left _, by simp, ?_,
      fun i => i.elim⟩
    rw [ann_top]; exact le_top
  have hLg' : LargeUnramifiedPrimes.Lrg (max C₀ 5) l F := LargeUnramifiedPrimes.large_iff_largeUnramifiedSplitPrime.2 hLg
  have hsplit := hLr (max C₀ 5) l F Fact.out hLg'
  have hL5 : LargeUnramifiedPrimes.Lrg 5 l F := ⟨lt_of_le_of_lt (le_max_right _ _) hLg'.1, hLg'.2⟩
  have hLC : LargeUnramifiedPrimes.Lrg C₀ l F := ⟨lt_of_le_of_lt (le_max_left _ _) hLg'.1, hLg'.2⟩
  have hlp : l.Prime := Fact.out
  obtain ⟨hYuY, hYB, hoB⟩ : Yu ⊆ Y ∧ Y ⊆ B ∧ UnitaryTraceFormula.ovP F l ⊆ B := hOk.sub
  have hYo : ∀ w ∈ Y, w ∉ UnitaryTraceFormula.ovP F l := fun w hw => (hOk.cj.2 w hw).2.2
  obtain ⟨X, hXd, hXc, hXu⟩ := hC F (Av ∪ B) (l ^ m * (l - 1)) (Nat.mul_pos (pow_pos hlp.pos m) (Nat.sub_pos_of_lt hlp.one_lt))
  have hXB : ∀ w ∈ X, w ∉ B := fun w hw h => Finset.disjoint_left.1 hXd hw (Finset.mem_union_right _ h)
  obtain ⟨E', hE', hfd', hA⟩ := hPs l F E₁ m X hfd (fun w hw => (hsplit w hw).1)
    (fun w hw h => hXB w hw (hoB h)) hXu
  have hEE' : E ≤ E' := le_trans hE₁ hE'
  obtain ⟨C, hCo⟩ := hL l E E' q N m hEE' hfd' hm
  letI : Algebra (OE E') C.L := ((groupRingToCoefficients E' q N m C.L).comp (algebraMap (OE E') (PolarisedDeformation.DiamondGroupRing E' q N))).toAlgebra
  obtain ⟨hfrm, ⟨cyc, hcv, hc1, hc2⟩, hψ⟩ := hA C.L hCo.pow
  have hw₀c : cP (E := F) w₀ ∈ UnitaryTraceFormula.ovP F l := UnitaryTraceFormula.AttachedGaloisRepresentation.conjPlace_mem_placesOver₆ hw₀
  have hSo : ∀ w ∈ ({w₀, cP (E := F) w₀} : Finset (Pl F)), w ∈ UnitaryTraceFormula.ovP F l := fun w hw => by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hw₀
    · rw [Finset.mem_singleton.1 hw]; exact hw₀c
  have hIS : ∀ w ∈ LocalGlobalTorsion.opI Yu B, w ∉ ({w₀, cP (E := F) w₀} : Finset (Pl F)) := fun w hw hs => by
    rcases hw with hw | hw
    · exact hw.1 (hoB (hSo w hs))
    · exact hYo w (hYuY hw) (hSo w hs)
  obtain ⟨J, J₁, hJm, hJ1, hJo, hlev, hsm, hsm₁, hI₁, hidx⟩ := levels hFS l m hlp hm {w₀, cP (E := F) w₀} X Y (LocalGlobalTorsion.opI Yu B)
    (fun w hw => (hsplit w (hSo w hw)).1) (fun w hw h => hXB w h (hoB (hSo w hw))) (fun w hw h => hYo w h (hSo w hw))
    (fun w hw h => hXB w hw (hYB h)) hIS
  have hT := tm_of_hkOf_ok hOk
  obtain ⟨Z'⟩ := hS F C.L Y _ (LocalGlobalTorsion.opI Yu B) ϖ J (tm_map_ringHom ((groupRingToCoefficients E' q N m C.L).comp C.g) hT) hsm
  have hfin : ∀ n, Finite (coh Z'.a C.L (rationalToAdelicPGL F) n) := fun n =>
    (hF l F C.L _ Z'.L Z'.a C.L n hlp hL5 (lev_of hlev Z'.hK) hCo.fin
      ⟨m, fun x => by rw [nsmul_eq_mul, Nat.cast_pow, hCo.pow, zero_mul]⟩).1
  have hw₀m : w₀ ∈ ({w₀, cP (E := F) w₀} : Finset (Pl F)) := Finset.mem_insert_self _ _
  have hw₀cm : cP (E := F) w₀ ∈ ({w₀, cP (E := F) w₀} : Finset (Pl F)) := by simp
  have hpc : ∀ n, n ≤ 3 * Fintype.card (AutomorphicRepresentationsGL.CP F) → DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom C.e
      fun w => C.e (groupRingToCoefficients E' q N m C.L (C.g (algebraMap _ _ (a w)))))) (coh Z'.a C.L (rationalToAdelicPGL F) n) ≠ ⊥ →
      ∃ pc : LocalGlobalTorsion.Pc (LocalGlobalTorsion.heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B c ϖ u) E', pc.IsUnramifiedTwistPiece ρb w₀ X ∧
        (∀ θ R, LocalGlobalTorsion.Adm pc X θ R → LocalGlobalTorsion.IsLimitOfGL4CuspForms ι pc w₀ X θ R) ∧
        ∀ f ∈ RingHom.ker pc.ev, ∀ x ∈ DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom C.e
          fun w => C.e (groupRingToCoefficients E' q N m C.L (C.g (algebraMap _ _ (a w)))))) (coh Z'.a C.L (rationalToAdelicPGL F) n),
          (MvPolynomial.map ((groupRingToCoefficients E' q N m C.L).comp C.g)
            (rename (Set.inclusion (Set.subset_union_left : {w : Pl F | w ∉ B ∧ cP (E := F) w ≠ w} ⊆ LocalGlobalTorsion.opI Yu B)) f) :
            MvPolynomial (LocalGlobalTorsion.opI Yu B) C.L) • x = 0 := fun n hn hne => by
    obtain ⟨Js, b, hb, hcard, hjs⟩ := hJ l F w₀ n hlp hsplit hw₀ hn
    obtain ⟨ψ, hψv, hψ1, hψ2, hψ3⟩ := hψ {w | w ∈ UnitaryTraceFormula.ovP F l ∧ w ∉ Js} fun w h => h.1
    refine hP l F ι E E' q N m Y Yu B X c ϖ a u ρb w₀ C J Z' ψ cyc n b Js hBs hU hLC hL5.1.le hsplit hOk ha hfrm hEE' hfd' hm hCo hw₀
      (fun w hw => ⟨(hXc w hw).1, (hXc w hw).2, hXB w hw⟩)
      ⟨hlev, hJ1, fun w hw h0 h1 => hJo w (by simp [h0, h1]) hw⟩ (hJm _ hw₀m) (hJm _ hw₀cm) hψv hcv hc1 hc2
      (fun w hw h => hψ1 w hw (fun h' => by
        rcases h with h | h
        · exact h h'.1
        · exact h'.2 h)) hψ2 (fun w hw hj y k hy hk => hψ3 w ⟨hw, hj⟩ y k hy hk) hb hcard hjs (hfin n) hne
  choose pcs hpcs using hpc
  let Ix := {n : Fin (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1) // DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom C.e
      fun w => C.e (groupRingToCoefficients E' q N m C.L (C.g (algebraMap _ _ (a w)))))) (coh Z'.a C.L (rationalToAdelicPGL F) n.1) ≠ ⊥}
  refine ⟨E', X, Ix, inferInstance, fun i => pcs i.1.1 (Nat.lt_succ_iff.1 i.1.2) i.2, hE', hfd', Finset.disjoint_of_subset_right Finset.subset_union_left hXd,
    fun w h => (hXc w h).1, ?_, fun i => ?_⟩
  · refine ann_of hD hL5 a Z C hCo J J₁ hT hsm hsm₁ hI₁ hidx Z' _ fun f hf n hn x hx => ?_
    by_cases h0 : DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom C.e fun w => C.e (groupRingToCoefficients E' q N m C.L (C.g (algebraMap _ _ (a w))))))
        (coh Z'.a C.L (rationalToAdelicPGL F) n) = ⊥
    · rw [h0, Submodule.mem_bot] at hx
      rw [hx, smul_zero]
    · exact (hpcs n hn h0).2.2 f (Ideal.mem_iInf.1 hf ⟨⟨n, Nat.lt_succ_iff.2 hn⟩, h0⟩) x hx
  · exact ⟨(hpcs _ _ i.2).1, (hpcs _ _ i.2).2.1⟩
end VH

end
end
end MiddleDegreeVanishing
end
end
