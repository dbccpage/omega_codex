import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.ComponentEigenvectors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.ComponentEigenvectors
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.MonodromyDefs
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnitaryComponents
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.LocalFactors
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFields.GaloisLifts.TameLevel.Lo
open WeilDeligneTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (G Zb IsFrob)
open DworkFamily.St (Ql)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)
open PhiModuleTheory.N (rkP)
variable {x : WeilDeligneTheory.Pt} {n p : ℕ} [Fact p.Prime]

theorem parameterCharacter_shift (c : ℝ) (φ : WeilDeligneTheory.Par x) (g : G) : chP x (shift c φ) g = chP x φ g * nrm x.k x.P c g := by
  suffices chP x (shift c φ) = chP x φ * nrm x.k x.P c from congrFun this g
  rw [chP, chP, SymmetricPowerDeduction.Loc.shift, Multiset.map_map, ← Multiset.sum_map_mul_right]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp, WeilDeligneTheory.seg, mul_assoc, Finset.sum_mul, ← nrm_add weil x]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  push_cast; ring

theorem eq_shift {φ ψ : WeilDeligneTheory.Par x} {c : ℝ} (u : Unlinked ψ) (ch : ∀ g ∈ x.W, chP x φ g = chP x ψ g * nrm x.k x.P c g)
    (rk : ∀ k, rkP _ k ψ ≤ rkP _ k φ) : φ = shift c ψ := by
  have L := LocalCorrespondence.LocalFieldBasicFacts.laws x
  have zero (φ : WeilDeligneTheory.Par x) {g} (h : g ∉ x.W) : chP x φ g = 0 := by
    obtain ⟨V, e⟩ := LocalCoefficients.Det.ex_wd φ rfl
    exact (congrFun ((congrArg _ e.symm).trans (WeilDeligneTheory.P.character_par V)) g).trans (dif_neg h)
  have h := PhiModuleTheory.N.l10 (locOf x) φ (shift c ψ) L (fun a b e f => Prod.ext (congrArg Prod.fst e :) (Nat.succ_injective f))
    (fun a => (L.len_pos _).trans (L.len_le _)) ((LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq _ _).1 (funext fun g => by
      by_cases h : g ∈ x.W
      · rw [parameterCharacter_shift, ch g h]
      · rw [zero _ h, zero _ h])) (by
    rintro _ m _ m' ⟨e, k, a, b, f, d⟩
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 m'
    exact u s hs t ht ⟨e, k, a, b, by dsimp only at f; linarith, d⟩)
  exact h.2 fun k => (h.1 k).antisymm (le_trans (by rw [rkP, SymmetricPowerDeduction.Loc.shift, Multiset.map_map]; rfl) (rk k))

theorem galois_par (ι : Ql p ≃+* ℂ) {r : DworkFamily.St.Rep p n} (hr : AutomorphicRepresentationsGL.IsRepQ x.D r) (hp : (p : Zb) ∉ x.P) (unip : ∀ g ∈ LocalInertiaGroup x.k x.P, IsNilpotent ((r g).val - 1))
    {φ : G} (hφ : IsFrob x.k x.P φ⁻¹) {u : Fin n → Ql p} (hu : (r φ).val.charpoly = ∏ i, (.X - .C (u i))) :
    (∀ g ∈ x.W, chP x (wdPar x ι fun g => (r g).val) g = ∑ i, ι (u i) ^ (-deg x.k x.P g)) ∧
      ∀ τ ∈ LocalInertiaGroup x.k x.P, ∀ k, (((r τ).val - 1) ^ k).rank ≤ rkP _ k (wdPar x ι fun g => (r g).val) := by
  let V := wd x.k x.P fun g => (r g).val
  have tr (g : x.W) : chP x (wdPar x ι fun g => (r g).val) g = ι (V.ρ g).trace := by
    rw [wdPar, WeilDeligneTheory.P.character_par, WeilDeligneTheory.ch, subgroupExtendByZero_coe]
    exact (AddMonoidHom.map_trace ι (V.ρ g)).symm
  have triv (g : x.W) (m : g.1 ∈ LocalInertiaGroup x.k x.P) : V.ρ g = 1 := by
    obtain ⟨X, h⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.conj_I (x := x) (n := n) (E := Ql p) (ρ' := 1) V.smooth ⟨⊥, inferInstance, fun _ _ _ => rfl⟩ fun g m => by
      rw [← ι.injective ((AutomorphicRepresentationsGL.PotentialAutomorphySpecializations.tr_of_par hp hr g.2).trans (tr g)), ← sub_eq_zero, ← Matrix.trace_sub]
      exact (Matrix.isNilpotent_trace_of_isNilpotent (unip g m)).eq_zero
    exact X.isUnit.mul_left_cancel (by simpa using h g m)
  constructor
  · intro g m
    obtain ⟨mφ, -, d⟩ := RegularReciprocity.WeilDeligneComparison₂.degFr x φ hφ
    let R : x.W →* GL (Fin n) ℂ := (Matrix.GeneralLinearGroup.map ι.toRingHom).comp
      (.mk' (fun g => r g) fun a b => hr.1 _ ((weil.le x).2 a.2) _ ((weil.le x).2 b.2))
    let w : x.W := ⟨φ, mφ⟩ ^ (-deg x.k x.P g)
    have e : deg x.k x.P w = deg x.k x.P g := by simpa [w] using d (-deg x.k x.P g) 1 (one_mem _)
    have : V.ρ ⟨g, m⟩ = V.ρ w := by rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.rho_eq (x := x) V.ρ triv w, e]; exact AutomorphicRepresentationsGL.GaloisRepresentationBasics.rho_eq (x := x) V.ρ triv _
    rw [tr ⟨g, m⟩, this, ← tr, ← AutomorphicRepresentationsGL.PotentialAutomorphySpecializations.tr_of_par hp hr w.2, AddMonoidHom.map_trace]
    change (R (⟨φ, mφ⟩ ^ (-deg x.k x.P g))).val.trace = _
    rw [map_zpow, AutomorphicRepresentationsGL.GaloisRepresentationBasics.tr_zpow (M := Finset.univ.val.map fun i => ι (u i)), Multiset.map_map]
    · rfl
    refine (Matrix.charpoly_map (r φ).val ι.toRingHom).trans ?_
    rw [hu, Polynomial.map_prod, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map]
    exact Finset.prod_congr rfl fun i _ => by simp
  · intro τ m k
    obtain ⟨F, t, -, -, h⟩ := AutomorphicRepresentationsGL.Wf.wd_spec hp hr
    have : (r τ).val = V.ρ ⟨τ, (weil.le x).1 m⟩ * IsNilpotent.exp (t τ • V.N) := h 0 τ m ⟨τ, (weil.le x).1 m⟩ (by simp)
    rw [← PhiModuleTheory.N.WeilDeligneRankBaseChange.rank_wd, this, triv _ m, one_mul]
    exact (AutomorphyLifting.MonodromyCompatibility.JordanTypePartSums.exp_rank V.nil _ k).1

variable {ρ : Rp (GLv (Fin n) x.v)}

theorem rec_char (h : ρ.Good) {z : Fin n → ℂ} (s : supp (cl ρ) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x (z i))) {g : G} (m : g ∈ x.W) :
    chP x (AutomorphicRepresentationsGL.rec' x _ ρ) g = ∑ i, ((x.q : ℂ) ^ (-z i)) ^ (-deg x.k x.P g) := by
  have S := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  rw [LocalLanglandsCorrespondence.recs.paramChar_rec_eq_sum_support S h, s, Multiset.map_map, ← Finset.sum_eq_multiset_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (congrFun (LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_ch_eq_chQ S (S x).choose_spec (WeilDeligneTheory.E.continuous_normQuasicharacter _)) g).trans (SolubleTowers.UnramifiedConstituents.character_normPow_eq_pow_neg_deg _ m)

theorem unlinked_rec_and_rkP_le_sum (good : ρ.Good) {M} (s : AutomorphicTensorProduct.IsUnlinkedSegmentProduct (cl ρ) M) (card : (supp (cl ρ)).card = n) :
    Unlinked (AutomorphicRepresentationsGL.rec' x _ ρ) ∧ ∀ k, rkP _ k (AutomorphicRepresentationsGL.rec' x _ ρ) ≤ (M.map fun p => p.2 + 1 - k).sum := by
  have S := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have R := (LocalCoefficients.recs S).1 x
  obtain ⟨u, e⟩ : Unlinked (AutomorphicRepresentationsGL.rec' x _ ρ) ∧ M.map (·.2) = Multiset.map (fun a : IrrF x × ℝ => a.1.2) (AutomorphicRepresentationsGL.rec' x _ ρ) := by
    obtain ⟨n0, ρ', β, π, Δ, g, c, q, u, ⟨f, hf⟩, rfl⟩ := s
    obtain ⟨b, h1, h2⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.seg_par (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.rc_of LocalCoefficients.wlf (AutomorphicRepresentationsGL.Lc.isRec (LocalCoefficients.ht S) x)) q
    have uN := (AutomorphicRepresentationsGL.Lt.not_linked_iff_unlinked LocalCoefficients.wlf (LocalCoefficients.ht S) h2).1 u
    have e0 : AutomorphicRepresentationsGL.rec' x _ ρ' = ∑ i, ({b i} : WeilDeligneTheory.Par x) := R.lang n0 β π b ρ' h1
      (fun i j _ => uN _ (AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩) _ (AutomorphicComparison.mem_sum_sing.2 ⟨j, rfl⟩)) g (AutomorphicComparison.quo_of _ f.toLinearMap f.surjective hf)
    obtain ⟨e, he⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 c
    rw [(R.iso _ _ e ρ' ρ g he).symm.trans e0]
    refine ⟨uN, ?_⟩
    rw [AutomorphicComparison.sum_sing, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => by simp only [Function.comp]; rw [(h2 i).1]
  have sums (k : ℕ) : (M.map fun p => p.2 + 1 - k).sum = (Multiset.map (fun a => (locOf x).len a.1 - k) (AutomorphicRepresentationsGL.rec' x _ ρ)).sum := by
    have := congrArg (fun m => (m.map (· + 1 - k)).sum) e
    simp only [Multiset.map_map] at this
    exact this
  have total : (M.map fun p => p.2 + 1 - 0).sum = parameterDim (AutomorphicRepresentationsGL.rec' x _ ρ) := by
    rw [R.dim _ ρ good, Fintype.card_fin]
    simpa [s.supp, AutomorphicTensorProduct.str, add_comm] using card
  refine ⟨u, fun k => Nat.le_of_add_le_add_right (b := parameterDim (AutomorphicRepresentationsGL.rec' x _ ρ)) ?_⟩
  nth_rw 1 [← total]
  rw [sums, sums, rkP, parameterDim, ← Multiset.sum_map_add, ← Multiset.sum_map_add]
  refine Multiset.sum_map_le_sum_map _ _ fun a _ => ?_
  have L := LocalCorrespondence.LocalFieldBasicFacts.laws x
  have pos : 0 < (locOf x).dim ((locOf x).cu a.1) := (L.len_pos _).trans (L.len_le _)
  rw [show (locOf x).dim a.1 = (locOf x).dim ((locOf x).cu a.1) * (locOf x).len a.1 by simp [locOf], Nat.sub_zero]
  nlinarith [Nat.sub_le ((locOf x).len a.1) k]
end ArtinAllFields.GaloisLifts.TameLevel.Lo
