import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.UnlinkedIrreducible
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix Filter
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
noncomputable section
namespace ArtinGaloisProofs.GenericPrincipalSeriesReduction.ModelPointCharacters
variable {x : WeilDeligneTheory.Pt} {n : ℕ}

theorem exists_borelBlock_det_eq (i : Fin n) (z : x.Kˣ) : ∃ g : GLv ((borel n).B i) x.v, GeneralLinearGroup.det g = z := by
  obtain ⟨g, hg⟩ := det_onto (card_blk i) z
  exact ⟨Lc.rx (Fintype.equivFin _).symm g, (Units.ext (Lc.det_reindexGL₂ _ g)).trans hg⟩

theorem prec_iff (a b : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P) (s t : ℝ) :
    SymmetricPowerDeduction.Loc.ZelevinskySegmentPrecedes (l := WeilDeligneTheory.locOf x) ((a, 0), s) ((b, 0), t) ↔ a = b ∧ t = s + 1 := by
  constructor
  · rintro ⟨h, k, k1, k2, h3, -⟩
    simp [WeilDeligneTheory.locOf] at h k2 h3
    obtain rfl : k = 1 := by omega
    exact ⟨h, by simpa using h3⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, 1, le_rfl, by simp [WeilDeligneTheory.locOf], by simp [WeilDeligneTheory.locOf], by simp [WeilDeligneTheory.locOf]⟩

set_option maxHeartbeats 800000 in
theorem unl {χ : Fin n → (x.Kˣ →* ℂˣ)} (hχ : ∀ i, Continuous (χ i))
    (hord : ∀ k l : Fin n, k < l → ¬ ∀ z : x.Kˣ, (χ k z : ℂ) = (χ l z : ℂ) * ((‖(z : x.K)‖ : ℝ) : ℂ))
    {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (he : AutomorphicRepresentationsGL.Lc.Emb (ParabolicInducedSpace (borel n) (chR χ) 0) ρ)
    {ψ : AddChar x.K Circle} (gψ : WeilDeligneTheory.GoodPsi x ψ) (hgen : AutomorphicRepresentationsGL.Generic ρ ψ) : IsUnlinked₂ χ := by
  have H : AutomorphicRepresentationsGL.LocalLanglandsGL := AutomorphyLifting.MonodromyCompatibility.JordanTypeOfParameter.htMain
  have P : LocalHarmonicAnalysis.BernsteinZelevinskyTheory.Rc x (AutomorphicRepresentationsGL.rec' x) := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.rc_of LocalCoefficients.wlf (AutomorphicRepresentationsGL.Lc.isRec H x)
  have gi := characterRep_good hχ
  have hs : ∀ i : Fin n, ∃ a t, AutomorphicRepresentationsGL.rec' x _ (chR χ i) = {((a, 0), t)} := fun i =>
    (P.sc _ (chR χ i) ⟨⟨i, rfl⟩⟩ (gi i)).1 fun c ⟨b, e⟩ =>
      absurd (Subtype.ext (c.2.trans b.2.symm)) e.ne
  choose a t ha using hs
  choose π' g' d using fun i => AutomorphicRepresentationsGL.Red.exists_dual (gi i)
  obtain ⟨ρ', gρ', dρ, q⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.emb_dual gi g' d g he
  let a' : Fin n → WeilDeligneTheory.IrrF x × ℝ := fun i => ((WeilDeligneTheory.locOf x).dual (a i, 0), -t i)
  have ha' : ∀ i, AutomorphicRepresentationsGL.rec' x _ (π' i) = {a' i} := fun i => by
    rw [P.dual _ _ _ (gi i) (g' i) (d i), ha i]; rfl
  have back : ∀ i, AutomorphicRepresentationsGL.rec' x _ (chR χ i) = SymmetricPowerDeduction.Loc.dualP (l := WeilDeligneTheory.locOf x) {a' i} := fun i =>
    (P.dual _ _ _ (g' i) (gi i) (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.dual_symm (d i))).trans (congrArg _ (ha' i))
  have char_of : ∀ k l : Fin n, a k = a l → t k = t l + 1 →
      ∀ z : x.Kˣ, (χ k z : ℂ) = (χ l z : ℂ) * ((‖(z : x.K)‖ : ℝ) : ℂ) := by
    intro k l e1 e2 z
    let f : (borel n).B k ≃ (borel n).B l := Fintype.equivOfCardEq ((card_blk k).trans (card_blk l).symm)
    have gl : ((chR χ l).tw ((1 : ℝ) : ℂ)).Good := AutomorphicRepresentationsGL.Lc.good_tw (gi l) _
    obtain ⟨T, hT⟩ := P.inj _ (AutomorphicRepresentationsGL.reidx f ((chR χ l).tw ((1 : ℝ) : ℂ))) (chR χ k)
      (AutomorphicRepresentationsGL.Lc.good_reidx f gl) (gi k) (by
        rw [P.rx f gl, P.twr _ _ _ (gi l), ha l, ha k, e1, e2]; rfl)
    obtain ⟨u, hu⟩ := exists_borelBlock_det_eq (x := x) k z
    let y0 : (AutomorphicRepresentationsGL.reidx f ((chR χ l).tw ((1 : ℝ) : ℂ))).Y := (1 : ℂ)
    have h := hT u y0
    have du : GeneralLinearGroup.det (AutomorphicRepresentationsGL.Lc.rx f u) = z := (Units.ext (AutomorphicRepresentationsGL.Lc.det_reindexGL₂ f u)).trans hu
    have hl : (AutomorphicRepresentationsGL.reidx f ((chR χ l).tw ((1 : ℝ) : ℂ))).π u y0 =
        ((χ l z : ℂ) * ((‖(z : x.K)‖ : ℝ) : ℂ)) • y0 := by
      show (‖((GeneralLinearGroup.det (AutomorphicRepresentationsGL.Lc.rx f u) : x.Kˣ) : x.K)‖ : ℂ) ^ ((1 : ℝ) : ℂ) •
        ((χ l (GeneralLinearGroup.det (AutomorphicRepresentationsGL.Lc.rx f u)) : ℂ) • y0) = _
      rw [du, smul_smul]; simp [mul_comm]
    have hr : (chR χ k).π u (T y0) = (χ k z : ℂ) • T y0 := by
      show (χ k (GeneralLinearGroup.det u) : ℂ) • T y0 = _
      rw [hu]
    rw [hr, hl, map_smul] at h
    exact (smul_left_injective ℂ (T.map_ne_zero_iff.2 (one_ne_zero : (1 : ℂ) ≠ 0)) h).symm
  have hL : AutomorphicRepresentationsGL.rec' x _ ρ' = ∑ i, {a' i} :=
    P.lang n (borel n) π' a' ρ' (fun i => ⟨g' i, ha' i⟩) (fun i j hij hp => by
      obtain ⟨e1, e2⟩ := (prec_iff _ _ _ _).1 hp
      have e3 : a i = a j := by
        have r : ∀ i, a i = ((WeilDeligneTheory.locOf x).dual (a' i).1).1 := fun i =>
          congrArg (fun b => b.1.1) (Multiset.singleton_inj.1 ((ha i).symm.trans (back i)))
        rw [r i, r j]
        exact congrArg (fun b => ((WeilDeligneTheory.locOf x).dual (b, 0)).1) e1
      exact hord i j hij (char_of i j e3 (by linarith))) gρ' q
  have hρ : AutomorphicRepresentationsGL.rec' x _ ρ = ∑ i, {((a i, 0), t i)} := by
    rw [P.dual _ _ _ gρ' g (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.dual_symm dρ), hL]
    show (∑ i, {a' i} : WeilDeligneTheory.Par x).map _ = _
    rw [← Multiset.coe_mapAddMonoidHom, map_sum]
    exact Finset.sum_congr rfl fun i _ => ((back i).symm.trans (ha i))
  have hu : SymmetricPowerDeduction.Loc.Unlinked (l := WeilDeligneTheory.locOf x) (AutomorphicRepresentationsGL.rec' x _ ρ) :=
    (LocalHarmonicAnalysis.zelevinskyGenericUnlinked_of_localLanglandsGL LocalCoefficients.wlf H x n ρ ψ g gψ).1 hgen
  intro k l hkl hc
  let f : (borel n).B k ≃ (borel n).B l := Fintype.equivOfCardEq ((card_blk k).trans (card_blk l).symm)
  have gl : ((chR χ l).tw ((1 : ℝ) : ℂ)).Good := AutomorphicRepresentationsGL.Lc.good_tw (gi l) _
  have iso : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.reidx f ((chR χ l).tw ((1 : ℝ) : ℂ))) (chR χ k) :=
    ⟨LinearEquiv.refl ℂ ℂ, fun u y => by
      have du : GeneralLinearGroup.det (AutomorphicRepresentationsGL.Lc.rx f u) = GeneralLinearGroup.det u := Units.ext (AutomorphicRepresentationsGL.Lc.det_reindexGL₂ f u)
      show (‖((GeneralLinearGroup.det (AutomorphicRepresentationsGL.Lc.rx f u) : x.Kˣ) : x.K)‖ : ℂ) ^ ((1 : ℝ) : ℂ) •
        ((χ l (GeneralLinearGroup.det (AutomorphicRepresentationsGL.Lc.rx f u)) : ℂ) • y) = (χ k (GeneralLinearGroup.det u) : ℂ) • y
      rw [du, hc, smul_smul]; simp [mul_comm]⟩
  have e := (P.iso _ _ f _ _ gl iso).symm
  rw [P.twr _ _ _ (gi l), ha l, ha k] at e
  simp [SymmetricPowerDeduction.Loc.shift] at e
  refine hu ((a l, 0), t l) ?_ ((a k, 0), t k) ?_ ((prec_iff _ _ _ _).2 ⟨e.1.symm, e.2⟩) <;>
    rw [hρ, Multiset.mem_sum] <;> exact ⟨_, Finset.mem_univ _, Multiset.mem_singleton_self _⟩
end ArtinGaloisProofs.GenericPrincipalSeriesReduction.ModelPointCharacters
