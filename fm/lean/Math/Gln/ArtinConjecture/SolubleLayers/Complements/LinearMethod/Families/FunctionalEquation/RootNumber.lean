import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.EpsilonFactorTwist
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam.FamilyFunctionalEquation
open Filter Topology
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k l : GQ → ℤ}
  {K : IntermediateField ℚ Qb} [NumberField K] {π : Form} {v : QPlace} {χ ξ ν : GQ → ℂ_[p]} {M : ℕ} {η α : AutomorphicRepresentationsGL.Hecke K}
open WeilDeligneTheory.F (CompletionUnits od)
open C.Zeta.FunctionalEquation₂ (lo)

section
open Z.Form Z.Form.FC
variable {w : RamanujanSelberg.Pl π.K} {μ : Fin π.f.n → (WeilDeligneTheory.ptV π.K w).Kˣ →* ℂˣ} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε r)
  {V : LocalCorrespondence.WD (LocalCorrespondence.lf w) π.f.n} (hV : π.IsPar w V) (h : Sum (x := WeilDeligneTheory.ptV π.K w) a V π.x μ)
include L hV h

theorem gamma_eq (tc : ArtinGalois.Z.IsOverTotallyComplexField π) {b z} (hb : b ∈ CompletionUnits w) (ne : z ≠ 1) (e : ∀ i, μ i b = z) : π.gamma w = epsF π w := by
  obtain ⟨U, U', Φ, hU, d, -, -, -, -, g, -⟩ := Partner.locWell.1 π w tc
  have o (s) : U.WeilDeligneLFactorInv Φ s = 1 ∧ U'.WeilDeligneLFactorInv Φ s = 1 := (h.iso (hV.unique hU)).linv L.1 hb ne e d Φ s
  ext s
  rw [g, (o _).1, (o _).2, div_one, mul_one]

set_option maxHeartbeats 1000000 in
open Polynomial in
theorem twist_par (le : π.G ≤ B.E) (e : w = π.pl v) (wt : HasWt B π.G χ k) {η : AutomorphicRepresentationsGL.Hecke π.K} (av : IsPadicAvatar₂ B.ι η χ) :
    epsF (twist B π χ) (Z.Form.pl _ v) 0 = ∏ i, ep (lo η w * μ i) ∧
    ∀ b ∈ CompletionUnits w, lo η w b ≠ 1 → (∀ i, μ i b = 1) → (twist B π χ).gamma (Z.Form.pl _ v) = epsF (twist B π χ) (Z.Form.pl _ v) := by
  obtain ⟨_, n, al, av'⟩ := exists_hecke (K := π.K) wt
  obtain rfl := av.unique av'
  obtain ⟨P, hP⟩ := π.exists_isCusp
  obtain ⟨y, hy⟩ := ((AutomorphicRepresentationsGL.heckeAbs π.K).2 η).1
  have u := hP.unitary.tw ((unitary_iff _ _).2 hy)
  have inf (σ) : (P.tw (unit η y)).inf σ = ((π.weights σ).image (· + n σ)).val.map fun k : ℤ => (k : ℂ) - (π.x + y : ℝ) := by
    rw [inf_tw P (z := n σ - y) (by simp [unit_inf, alg_iff.1 al]), hP.inf,
      Finset.image_val_of_injOn (add_left_injective _).injOn, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun _ _ => by simp; ring
  let π' := ofCusp _ u π.odd _ _ inf
  have tw : π.IsTwist B.ι χ π' := by
    refine ⟨rfl, (Aut.isTwist wt).alg, ?_⟩
    filter_upwards [Z.PadicHeckeCharacter.tendsto_place_cofinite₃.eventually (LocalCoefficients.BaseChangeRankOne.unr_ae η), (eventually_ne_atTop p).comap QPlace.char] with v (un : η.Unr (π.pl v)) ne φ hφ
    obtain ⟨_, hϖ⟩ := Z.PadicHeckeCharacter.frob_recip (K := π.K) hφ
    generalize Z.PadicHeckeCharacter.recip π.K v _ = ϖ at hϖ
    obtain ⟨Φ, hΦ⟩ := exists_frob (LocalCorrespondence.lf (π.pl v))
    obtain ⟨V, U, Y, hV, hU, hN, hX⟩ := par_tw L hP _ u _ _ inf (π.pl v)
    rw [av.frob ne un hφ hϖ, H, H, ← map_C, ← map_X B.ι, ← Polynomial.map_mul, ← Polynomial.map_comp]
    refine congrArg _ (Polynomial.funext fun t => (hU.eval_euler hΦ t).trans ((det_tw Y hN hX (fun z hz => ?_) rfl _).trans ?_))
    · have := (L.1 _).2.1 z
      rw [hz, zpow_zero] at this
      rw [unit_loc, un _ this, this]; simp
    rw [eval_comp, hV.eval_euler hΦ, eval_mul, eval_C, eval_X]
    refine congrArg (fun z : ℂ => LinearMap.det (1 - z • frob V Φ)) (Eq.trans ?_ (congrArg (· * t * _) (unit_frob un y L.1 hΦ hϖ)))
    change t * ((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-((π.x + y : ℝ) : ℂ)) * _ = _ * t * _
    rw [Complex.ofReal_add, neg_add, Complex.cpow_add _ _ (q_ne _)]; ring
  have tc : ArtinGalois.Z.IsOverTotallyComplexField π' := Aut.tc le
  obtain ⟨-, e1, e2, -⟩ := (Partner.locWell.2.2.2 _ _ 1 tc (Z.PartialLFunctionIdentity.isConj tw (Aut.isTwist wt) ⟨by simp, by simp⟩ (by simp))).2.2 v
  rw [one_smul, show π'.pl v = w from e.symm] at e1 e2
  obtain ⟨V', U, X, hV', hU, hN, hX⟩ := par_tw L hP _ u _ _ inf w
  have s := (h.iso (hV.unique hV')).tw X hN hX (θ := lo η w) (η.loc_cont w) (s := (π.x + y : ℝ)) fun g : (LocalCorrespondence.lf w).W => by
    change LocalCorrespondence.LF.nrm _ g * _ = η.loc w (a (LocalCorrespondence.lf w) g) * LocalCorrespondence.LF.nrm _ g
    have : ‖(show (AdelicSymplecticBasics.Fv π.K w)ˣ from a (LocalCorrespondence.lf w) g).1‖ = _ := (L.1 _).2.1 g
    rw [unit_loc, this, mul_left_comm, ← Real.rpow_intCast, ← Complex.cpow_mul_ofReal_nonneg (by positivity), LocalCorrespondence.LF.nrm, LocalCorrespondence.LF.nrm,
      Complex.ofReal_natCast, ← Complex.cpow_add _ _ (q_ne _)]
    congr 2; push_cast; ring
  rw [e1, e2]
  exact ⟨epsF_eq_prod_ep (π := π') L hU s, fun b hb ne e => gamma_eq (π := π') L hU s tc hb ne fun i => mul_eq_left.2 (e i)⟩
end

theorem Stable.spec (h : Stable B K π v χ ξ) (e : π.G = grp K) (le : π.G ≤ B.E) (hχ : HasWt B (grp K) χ k) (hξ : HasWt B (grp K) ξ 0) (av : IsPadicAvatar₂ B.ι η χ) :
    (v.char = p → (twist B π (χ * ξ)).gamma (Z.Form.pl _ v) = epsF (twist B π (χ * ξ)) (Z.Form.pl _ v)) ∧
    ∀ ν g, HasWt B (grp K) ν 0 → (∀ i ∈ grp K, i ∈ v.I → ν i = 1) →
      od (Z.PadicHeckeCharacter.recip K v g) = WeilDeligneTheory.cond _ (lo η (pl K v)) + C.Zeta.TateFactors.dif (WeilDeligneTheory.ptV K (pl K v)) →
      B.ι (epsF (twist B π (χ * ξ * ν)) (Z.Form.pl _ v) 0) = ν g ^ π.N * B.ι (epsF (twist B π (χ * ξ)) (Z.Form.pl _ v) 0) := by
  obtain rfl := K_eq e
  obtain ⟨M, M0, ⟨V, hV, nil, d, o⟩, pow, atP, off⟩ := h
  obtain ⟨a, ε, r, L⟩ := Z.Form.FC.llc.2.2.1
  obtain ⟨μ, s⟩ := exists_sum (x := WeilDeligneTheory.ptV π.K (pl π.K v)) L nil d π.x
  obtain ⟨α, _, -, b⟩ := exists_hecke hξ
  have o := s.pow L.1 o
  have pow := (pow_iff hξ b v M).2 fun g h _ => pow g h
  have atP (h : v.char = p) : ∃ u ∈ CompletionUnits (pl π.K v), lo η (pl π.K v) u ^ big p (Module.finrank ℚ π.K) M ≠ 1 := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index]
    by_contra! n; exact atP h ⟨η, av, n⟩
  have T := twist_par (w := pl π.K v) (v := v) L hV s le rfl (hχ.mul le hξ) (av.mul b)
  refine ⟨fun h => ?_, fun ν g hν un hg => ?_⟩
  · obtain ⟨u, hu, ne⟩ := atP h
    refine T.2 _ (pow_mem hu M) (fun e => ne ?_) fun i => ((μ i).map_pow u M).trans (o i u hu)
    rw [lo_mul] at e
    have e : (lo η (pl π.K v) u * lo α (pl π.K v) u) ^ M = 1 := ((lo η (pl π.K v) * lo α _).map_pow u M).symm.trans e
    rw [mul_pow, pow u hu, mul_one] at e
    rw [big, pow_mul, e, one_pow]
  have c (i) : WeilDeligneTheory.cond _ (lo (η.mul α) (pl π.K v) * μ i) = WeilDeligneTheory.cond _ (lo η (pl π.K v)) := by
    rw [lo_mul, mul_rotate]
    by_cases h : v.char = p
    · obtain ⟨u, hu, ne⟩ := atP h
      refine cond_stable hp.1.ne_zero M0 (Ideal.mem_comap.2 ?_) (η.loc_cont _) ((α.loc_cont _).mul (s.cont i))
        (fun u hu => by rw [MonoidHom.mul_apply, mul_pow, pow u hu, o i u hu, one_mul]) hu fun e => ne ?_
      · change algebraMap (NumberField.RingOfIntegers π.K) AlgebraicIntegers₃ p ∈ _
        rw [map_natCast, ← h]; exact v.char_mem
      · rw [big, pow_mul']; exact (congrArg (· ^ M) e).trans (one_pow _)
    obtain ⟨⟨U, hU, -, top⟩, un⟩ := off h
    have o := (s.iso (hV.unique hU)).pow L.1 (e := 1) (fun u d => (pow_one _).trans (Matrix.ext_iff_mulVec.2 fun y =>
      (Z.Form.FC.mem_inv.1 (top.ge trivial) u d).trans (Matrix.one_mulVec y).symm)) i
    have un := (pow_iff hξ b v 1).2 (by simpa only [pow_one])
    simp only [pow_one] at o un
    refine congrArg sInf (Set.ext fun m => forall₂_congr fun u h => ?_)
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, o u (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 h), un u (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 h), one_mul, one_mul]
  obtain ⟨β, _, -, b'⟩ := exists_hecke hν
  have un := (pow_iff hν b' v 1).2 (by simpa only [pow_one])
  simp only [pow_one] at un
  rw [T.1, (twist_par (w := pl π.K v) (v := v) L hV s le rfl ((hχ.mul le hξ).mul le hν) ((av.mul b).mul b')).1, recip_eq hν b',
    ← B.ι.map_pow, ← B.ι.map_mul, Z.Form.N, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  rw [lo_mul, mul_assoc, mul_left_comm]
  exact ep_mul_of_unramified un (by rw [c]; exact hg)

theorem exists_root (hχ : HasWt B (grp K) χ k) (T : Set QPlace) : ∃ g ∈ grp K, ∀ (π : Form) ξ ν r r', π.G = grp K → π.G ≤ B.E →
    HasWt B (grp K) ξ 0 → HasWt B (grp K) ν 0 → (∀ v ∉ T, Stable B K π v χ ξ) → (∀ v ∉ T, ∀ i ∈ grp K, i ∈ v.I → ν i = 1) →
    HasRoot B K (twist B π (χ * ξ)) T r → HasRoot B K (twist B π (χ * ξ * ν)) T r' → r' = ν g ^ π.N * r := by
  classical
  obtain ⟨η, _, -, av⟩ := exists_hecke hχ
  obtain ⟨n, hn⟩ : ∃ n : RamanujanSelberg.Pl K → ℤ, ∀ w, n w = WeilDeligneTheory.cond _ (lo η w) + C.Zeta.TateFactors.dif (WeilDeligneTheory.ptV K w) := ⟨_, fun _ => rfl⟩
  have fin : {w | n w ≠ 0}.Finite := eventually_cofinite.1 (by
    filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae η, (Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := NumberField.RingOfIntegers K))).compl_mem_cofinite] with w a b
    rw [hn, C.Zeta.TateFactors.dif_eq, ← Nat.cast_add, Nat.cast_eq_zero, add_eq_zero]
    exact ⟨(ClassFieldsTheory.H.cond_zero (x := WeilDeligneTheory.ptV K w) (η.loc_cont w)).2 ((C.Zeta.TateFactors.unr_iff _ _).1 a), multiplicity_eq_zero_of_not_dvd b⟩)
  have ex (w) : ∃ g, od (Z.PadicHeckeCharacter.recip K (lft w) g) = n w ∧ (n w = 0 → g = 1) := by
    obtain ⟨g, e⟩ := Z.PadicHeckeCharacter.recip_surj (K := K) (v := lft w) (SymplecticTransfer.unif _)
    refine ⟨g ^ n w, ?_, fun h => by rw [h, zpow_zero]⟩
    rw [map_zpow, WeilDeligneTheory.F.completion_ord_zpow, e]
    exact (congrArg (n w * ·) (LocalCoefficients.Loc.od_uniformizer (WeilDeligneTheory.ptV K _))).trans (mul_one _)
  choose g g1 g2 using ex
  obtain ⟨x, hx, e⟩ := Finset.prod_induction (s := fin.toFinset) (fun w (ν : GQ → ℂ_[p]) => if lft w ∈ T then 1 else ν (g w))
    (fun f => ∃ x ∈ grp K, ∀ ν, Z.IsChar (grp K) .univ ν → ν x = f ν)
    (fun _ _ ⟨x, a, b⟩ ⟨y, c, d⟩ => ⟨_, mul_mem a c, fun ν h => by rw [h.mul x a y c, b ν h, d ν h, Pi.mul_apply]⟩)
    ⟨1, one_mem _, fun _ h => h.one⟩ fun w _ => by
      split_ifs
      exacts [⟨1, one_mem _, fun _ h => h.one⟩, ⟨_, Z.PadicHeckeCharacter.mem_grp _, fun _ _ => rfl⟩]
  refine ⟨x, hx, fun π ξ ν r r' eG le hξ hν st un a b => ?_⟩
  obtain ⟨s, rfl, rfl, sub⟩ := (a.and (b.and (eventually_ge_atTop fin.toFinset))).exists
  rw [e ν hν.isChar, Finset.prod_apply, Finset.prod_subset sub fun w _ h => ?_, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun w _ => ?_
    split_ifs with h
    · rw [one_pow, one_mul]
    · exact ((st _ h).spec eG le hχ hξ av).2 ν _ hν (un _ h) (by rw [g1, ← hn, place_liftedPlace])
  · rw [g2 w (by simpa using h), OneMemClass.coe_one, hν.isChar.one, ite_self]

end ArtinSoluble.L.Fam.FamilyFunctionalEquation
