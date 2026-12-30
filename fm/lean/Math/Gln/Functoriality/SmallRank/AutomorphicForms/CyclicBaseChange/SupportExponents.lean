import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.PrimeDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ExactLiftsOfSums
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.TemperednessDescent
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open BaseChangeAndInduction.LocalBaseChange₃
namespace PrimeDegreeInduction
section loc
variable {x y : Pt}
theorem ex_inj {c : Cl x} (h0 : 0 < dm c) {t t' : ℝ} (h : Ex c t) (h' : Ex c t') : t = t' := by
  have e := (h (SymplecticTransfer.unif x.v)).symm.trans (h' (SymplecticTransfer.unif x.v))
  have n1 : ‖((SymplecticTransfer.unif x.v : x.Kˣ) : x.K)‖ < 1 := LocalHarmonicAnalysis.Sph.norm_unif_lt_one
  have n0 : 0 < ‖((SymplecticTransfer.unif x.v : x.Kˣ) : x.K)‖ := norm_pos_iff.2 (Units.ne_zero _)
  have e2 := (Real.rpow_right_inj n0 n1.ne).1 e
  have d0 : (dm c : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  exact mul_left_cancel₀ d0 e2
theorem exponentCondition_iff {X : Multiset (Cl x)} {Y : Multiset (Cl y)} (cX : ∀ a ∈ X, Cu a) (cY : ∀ c ∈ Y, Cu c)
    (h1 : ∀ c ∈ Y, ∃ a ∈ X, ∀ t, Ex a t → Ex c t) (h2 : ∀ a ∈ X, ∃ c ∈ Y, ∀ t, Ex a t → Ex c t) :
    (∀ a ∈ X, ∃ m : ℤ, Ex a (m / 2)) ↔ ∀ c ∈ Y, ∃ m : ℤ, Ex c (m / 2) := by
  constructor
  · intro H c hc
    obtain ⟨a, ha, h⟩ := h1 c hc
    obtain ⟨m, hm⟩ := H a ha
    exact ⟨m, h _ hm⟩
  · intro H a ha
    obtain ⟨c, hc, h⟩ := h2 a ha
    obtain ⟨m, hm⟩ := H c hc
    obtain ⟨t, ht⟩ := BaseChangeAndInduction.Bx.exists_exponent_of_cuspidal (cX a ha)
    have := ex_inj (cY c hc).pos (h t ht) hm
    exact ⟨m, this ▸ ht⟩
end loc
section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem exponent_localBaseChange (LG : GammaComparisonOverExtensions) (hgl : Glob) (hP : P1) (WO : WeakLiftFormalProperties) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime)
    {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w}) {πa za Aa} (H : ∀ a, Cu a → IsGlobalisationWithWeakLift C.le v πa za Aa a)
    (hG' : ∀ c : Cl (ptV k' w), Cu c → ∃ (τ : CF k') (z : ℂ), τ.f.Unitary ∧ localComponentClass τ.f w = tw (nu _ z) c)
    (hAI : ∀ τ : CF k', τ.f.Unitary → ∃ Sg : Isob k, AutomorphicTensorProduct.Unit Sg ∧ IsWeakAutomorphicInduction C.le {τ} Sg)
    {a : Cl (ptV k v)} (ha : Cu a) {t : ℝ} (ht : Ex a t) : ∀ b ∈ LocalBaseChangeSupport w za Aa a, Ex b t := by
  have hwv : und C.le w = v := BaseChangeAndInduction.mem_placesOver₆.1 (hw ▸ Finset.mem_singleton_self w)
  set a0 := tw (nu (ptV k v) (-(t : ℂ))) a with ha0
  have c0 : Cu a0 := ha.tw (nu_cont _)
  have e0 : Ex a0 (t + -t) := AutomorphicTensorProduct.TensorLocalData.ex_tw (nu_cont _) ha.pos ht fun u => by
    rw [AutomorphicTensorProduct.TensorLocalData.norm_nu]; simp
  have hu : ∀ u, ‖((cc a0 u : ℂˣ) : ℂ)‖ = 1 := fun u => by
    rw [e0 u]; simp
  have hback : tw (nu (ptV k v) (t : ℂ)) a0 = a := by
    rw [ha0, tw_tw, ← nu_add, add_neg_cancel, BaseChangeAndInduction.nu_zero, BaseChangeAndInduction.tw_one]
  have un := norm_centralChar_eq_one_of_mem_localLift LG hgl hP WO C dp hw H c0 hu hG' hAI
  have htw := localLift_twist LG hgl hP WO C dp hw (nu _ (t : ℂ)) (nu_cont _) (H a0 c0) (H _ (c0.tw (nu_cont _))) c0
  rw [hback, BaseChangeAndInduction.characterCompNorm_nu hwv] at htw
  intro b hb
  rw [htw] at hb
  obtain ⟨b0, hb0, rfl⟩ := Multiset.mem_map.1 hb
  have cb0 : Cu b0 := cuspidal_localLift hgl w za Aa a0 b0 hb0
  have e1 : Ex b0 0 := fun u => by rw [un b0 hb0 u]; simp
  have := AutomorphicTensorProduct.TensorLocalData.ex_tw (r := t) (nu_cont (x := ptV k' w) (t : ℂ)) cb0.pos e1 fun u => by
    rw [AutomorphicTensorProduct.TensorLocalData.norm_nu]; simp
  rwa [zero_add] at this
end
end PrimeDegreeInduction
open PrimeDegreeInduction
theorem locEx : LocEx := by
  intro k k' _ _ d s σ η C dp tk hAI hBC A A' uA uA' hW w
  have tk' : IsTotallyComplex k' := by
    let _ := (incl C.le).toAlgebra
    exact CMBaseChange.isTotallyComplex_of_extension tk
  have hgl := BaseChangeAndInduction.Main.glob
  have LG := BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds
  have hP := BaseChangeAndInduction.Main.p1
  have WO := BaseChangeAndInduction.Main.wOps
  have hBCs := BaseChangeAndInduction.TwistActionPoleCount.hasBaseChange_of_unitary_of_cusp WO C.le hBC
  set v := und C.le w with hv
  have cA := BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global hgl A v
  have cA' := BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global hgl A' w
  by_cases hs : SplitIn C.le v
  · obtain ⟨-, e, he⟩ := AutomorphicTensorProduct.inertiaDegree_eq_one_and_completion_equiv_of_split C dp v w rfl hs
    have ex := BaseChangeAndInduction.TwistActionPoleCount.exactBaseChange_of_weakBaseChange BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ C hBCs uA uA' hW v w e he
    have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e := BaseChangeAndInduction.splE_incl he (BaseChangeAndInduction.SplitPlaceTransport.residueDegree_eq_one_of_localIso he)
    refine exponentCondition_iff cA cA' (fun c hc => ?_) fun a ha => ?_
    · rw [ex] at hc
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hc
      exact ⟨a, ha, fun t ht => TotallyRealFunctoriality.TemperednessDescent.ex_pull tp.symm (cA a ha).pos ht⟩
    · exact ⟨_, by rw [ex]; exact Multiset.mem_map_of_mem _ ha, fun t ht => TotallyRealFunctoriality.TemperednessDescent.ex_pull tp.symm (cA a ha).pos ht⟩
  · obtain ⟨w', hw'⟩ := ((AutomorphicTensorProduct.places k k' d s σ η C dp v).2.2.1).1 hs
    have hw : ov C.le v = {w} := by
      have : w ∈ ov C.le v := BaseChangeAndInduction.mem_placesOver₆.2 rfl
      rw [hw'] at this
      rw [hw', Finset.mem_singleton.1 this]
    have gl1 : ∀ a : Cl (ptV k v), Cu a → ∃ (π : CF k) (z : ℂ), π.f.Unitary ∧ localComponentClass π.f v = tw (nu _ z) a :=
      fun a ha => BaseChangeAndInduction.Main.supercuspidalGlobalisation_holds₃ k v a ha
    choose πa' za' hπ using gl1
    let πa : Cl (ptV k v) → CF k := fun a => if h : Cu a then πa' a h else trivialCuspForm k
    let za : Cl (ptV k v) → ℂ := fun a => if h : Cu a then za' a h else 0
    have hπe : ∀ a (h : Cu a), πa a = πa' a h := fun a h => dif_pos h
    have hze : ∀ a (h : Cu a), za a = za' a h := fun a h => dif_pos h
    have bc1 : ∀ a (h : Cu a), ∃ A' : Isob k', AutomorphicTensorProduct.Unit A' ∧ WBC C.le {πa a} A' := fun a h => by
      obtain ⟨A', u, hw', -⟩ := hBC (πa a) (by rw [hπe a h]; exact (hπ a h).1)
      exact ⟨A', u, hw'⟩
    choose Aa' hAa using bc1
    let Aa : Cl (ptV k v) → Isob k' := fun a => if h : Cu a then Aa' a h else 0
    have hAe : ∀ a (h : Cu a), Aa a = Aa' a h := fun a h => dif_pos h
    have H : ∀ a, Cu a → LocalBaseChange₃.IsGlobalisationWithWeakLift C.le v πa za Aa a := fun a h =>
      ⟨by rw [hπe a h]; exact (hπ a h).1, by rw [hπe a h, hze a h]; exact (hπ a h).2,
        by rw [hAe a h]; exact (hAa a h).1, by rw [hAe a h]; exact (hAa a h).2⟩
    have hG' : ∀ c : Cl (ptV k' w), Cu c → ∃ (τ : CF k') (z : ℂ), τ.f.Unitary ∧ localComponentClass τ.f w = tw (nu _ z) c :=
      fun c hc => BaseChangeAndInduction.Main.supercuspidalGlobalisation_holds₃ k' w c hc
    have hAI' : ∀ τ : CF k', τ.f.Unitary → ∃ Sg : Isob k, AutomorphicTensorProduct.Unit Sg ∧ IsWeakAutomorphicInduction C.le {τ} Sg := fun τ uτ => by
      obtain ⟨A, u, hA, -⟩ := hAI τ uτ
      exact ⟨A, u, hA⟩
    have hsum := isobaricSupport_eq_bind_localLift LG hgl hP WO C dp hw H uA uA' hW
    have hE := fun a ha t ht => exponent_localBaseChange LG hgl hP WO C dp hw H hG' hAI' (a := a) ha (t := t) ht
    refine exponentCondition_iff cA cA' (fun c hc => ?_) fun a ha => ?_
    · rw [hsum] at hc
      obtain ⟨a, ha, hc⟩ := Multiset.mem_bind.1 hc
      exact ⟨a, ha, fun t ht => hE a (cA a ha) t ht c hc⟩
    · have hr := rank_localLift hgl WO (w := w) (H a (cA a ha))
      obtain ⟨c, hc⟩ : ∃ c, c ∈ LocalBaseChangeSupport w za Aa a := by
        by_contra hne
        have h0 : LocalBaseChangeSupport w za Aa a = 0 := Multiset.eq_zero_of_forall_notMem fun c hc => hne ⟨c, hc⟩
        rw [h0] at hr
        have := (cA a ha).pos
        simp [rk] at hr
        omega
      exact ⟨c, by rw [hsum]; exact Multiset.mem_bind.2 ⟨a, ha, hc⟩, fun t ht => hE a (cA a ha) t ht c hc⟩
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
