import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.SegmentsOfCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LFactorSpecial
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.CasselmanUnramified
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.JacquetModules
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.PrincipalSeriesSegments
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Ld
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open Lc SymmetricPowerDeduction.Loc Topology
open Red (th du rv rπ rf quo_th good_dual₂ du_tw_eq_tw_neg du_reidx_comm twistParameter_real_eq_shift)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso iso_of transf seg_iso seg_congr seg_self one_quo quo_congr)
open WeilDeligneTheory hiding shift
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {ψ : AddChar x.K Circle} {χ χ' : x.Kˣ →* ℂˣ}
variable [Fact WeilGroupTheorems]
theorem par_single (V : WeilDeligneRep₂ x.k x.P ℂ (n + 1)) (hN : V.N ^ n ≠ 0) : ∃ a z, V.par = {((a, n), z)} := by
  obtain ⟨m, hm⟩ := P.isSmoothCharacterBounded_prim V n
  obtain ⟨c, hc⟩ : ∃ c, c ∈ dec x.k x.P (V.prim n) := Multiset.exists_mem_of_ne_zero fun h =>
    hN ((P.prim_one V).1 (by rw [← hm.dec weil, h]; rfl))
  obtain ⟨φ, hφ⟩ := Multiset.exists_cons_of_mem (s := V.par) (a := ((c.1, n), c.2 - (n : ℝ) / 2))
    (Multiset.mem_sum.2 ⟨n, by simp, Multiset.mem_map_of_mem _ hc⟩)
  have pos : ∀ a : IrrF x, a.2 + 1 ≤ (locOf x).dim a := fun a => by
    obtain ⟨k, hk, h⟩ := a.1.isB (b := False)
    change _ ≤ ⌊(a.1.1 1).re⌋₊ * (a.2 + 1)
    rw [h.one]; simpa using Nat.succ_le_of_lt hk
  have hd := P.par_dim V
  rw [hφ] at hd
  replace hd : (Multiset.map (fun a : IrrF x × ℝ => (locOf x).dim a.1) (_ ::ₘ φ)).sum = _ := hd
  rw [Multiset.map_cons, Multiset.sum_cons] at hd
  have := pos (c.1, n)
  have h0 : φ = 0 := by
    by_contra h
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero h
    have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _
      (Multiset.mem_map_of_mem (fun a : IrrF x × ℝ => (locOf x).dim a.1) hb)
    have := pos b.1
    simp only at *; omega
  exact ⟨c.1, _, by rw [hφ, h0]; rfl⟩
theorem seg_ne (k g) : seg x k 0 g ≠ 0 := fun e => by
  have q : (0 : ℝ) < x.q := by have := (weil.phi x).2.2.1; exact_mod_cast (by omega : 0 < x.q)
  have : seg x k 0 g = ((∑ i ∈ Finset.range (k + 1), (x.q : ℝ) ^ (deg x.k x.P g * (k / 2 - i : ℝ)) : ℝ) : ℂ) := by
    rw [seg, Finset.sum_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_cpow q.le, nrm]; push_cast; congr 2; ring
  rw [this, Complex.ofReal_eq_zero] at e
  exact (Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos q _) ⟨0, by simp⟩).ne' e
theorem specialWeilDeligneParameter_principalSeries : SpecialWeilDeligneParameter := fun x χ k c => by
  refine ⟨?_, fun V ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨τ, ⟨N, fd, sm⟩, e⟩ := (weilGroupTheorems_of_fact.rc.ch1 x _).2 ⟨χ, c, rfl⟩
    refine ⟨⟨⟨⟨fun w => diagonal fun j : Fin (k + 1) => (χ (weilReciprocityMap x w) : ℂ) * nrm x.k x.P ((k : ℂ) / 2 - (j : ℕ)) w, ?_⟩,
      fun a b => ?_⟩, JordanBlock₄ (k + 1) ℂ, ⟨N, fd, fun g a b => ?_⟩, ⟨_, jordanBlock_pow_eq_zero⟩, fun w => ?_⟩, fun _ => rfl, rfl⟩
    · simp [nrm, deg_one weil]
    · rw [diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun j => ?_)
      have := (weilNormHom weil x ((k : ℂ) / 2 - (j : ℕ))).map_mul a b
      change nrm _ _ _ _ = nrm _ _ _ _ * nrm _ _ _ _ at this
      rw [map_mul, map_mul, Units.val_mul, this]; ring
    · have := congrFun e g
      rw [chQ, ch, subgroupExtendByZero_coe, subgroupExtendByZero_coe, sm g a b] at this
      simp at this
      simp [this, nrm_I weil x _ a]
    · ext i j
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply, smul_eq_mul]
      split_ifs with h
      · rw [h, show (k : ℂ) / 2 - (i : ℕ) = 1 + ((k : ℂ) / 2 - (i + 1 : ℕ)) by push_cast; ring, nrm_add weil, Pi.mul_apply, show nrm x.k x.P 1 w = _ from
          (congrArg _ (mul_one _)).trans (Complex.cpow_intCast _ _)]; ring
      · simp
  · obtain ⟨b, z, e⟩ := par_single V fun h => by
      have := congrFun (congrFun (h2 ▸ h) 0) (Fin.last k)
      rw [jordanBlock_pow_apply] at this; simp at this
    obtain ⟨a, t, p⟩ := ZelevinskyClassification.exists_parQ_eq_singleton weilGroupTheorems_of_fact c
    have : (b, z) = (a, t) := (li0 weil x).injective (funext fun g => by
      by_cases hg : g ∈ x.W
      · lift g to x.W using hg
        have e1 := congrFun (P.character_par V) g
        rw [e, ch, subgroupExtendByZero_coe, h1, trace_diagonal, ← Finset.mul_sum, ← par_val c p] at e1
        replace e1 : ({b.1 * seg x k z} : Multiset (CharactersWithLocalConditions.G → ℂ)).sum g = _ := e1
        rw [Multiset.sum_singleton, E.seg_tw] at e1
        refine mul_right_cancel₀ (seg_ne (x := x) k g) ?_
        simp only [Pi.mul_apply] at e1 ⊢
        rw [mul_right_comm, mul_assoc, e1, seg, Finset.sum_apply, Finset.sum_range, zero_add]
      · simp [BoundedIrreducibleWeilCharacter.not_mem _ hg])
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 this
    rw [e, spQ, p]; rfl
variable (H : LocalLanglandsGL)
include H
theorem recTwistedSteinberg_holds : RecTwistedSteinberg := fun x n k χ ρ c h => ⟨(specialWeilDeligneParameter_principalSeries x χ k c).1, fun V v =>
  (psRec x _ (isRec H x) n ρ _ (std_seg c h)).trans ((specialWeilDeligneParameter_principalSeries x χ k c).2 V v).symm⟩
theorem recUnramifiedTwistSteinberg_holds : RecUnramifiedTwistSteinberg := fun x k z ρ g q => by
  obtain ⟨⟨V, v⟩, h⟩ := recTwistedSteinberg_holds H x _ k _ ρ (E.continuous_normQuasicharacter z) (st_seg k.succ_pos g q)
  refine ⟨V, fun w => (v.1 w).trans ?_, v.2, h V v⟩
  congr 1; funext j
  have := congrFun (E.character_mul_normQuasicharacter weilGroupTheorems_of_fact.rc (1 : x.Kˣ →* ℂˣ) z) w
  rw [chQ, Pi.mul_apply, chQ, subgroupExtendByZero_coe, subgroupExtendByZero_coe, MonoidHom.mul_apply, MonoidHom.one_apply, one_mul] at this
  rw [this, add_sub_assoc, nrm_add weil]; simp
theorem rec_sph {ρ : Rp (GLv (Fin n) x.v)} {z : Fin n → ℂ} (g : ρ.Good) (s : ρ.Sph)
    (q : IsSubquotientRep (ParabolicInducedSpace (borel n) (fun _ => AutomorphicRepresentationsGL.triv _) z) ρ) : rec' x _ ρ = ∑ a, {un x (z a)} := by
  rw [← sup_unr (Red.sph_unr weilGroupTheorems_of_fact H (LocalHarmonicAnalysis.zelevinskySegmentProducts_of_localLanglandsGL weilGroupTheorems_of_fact H) (LocalHarmonicAnalysis.zelevinskyGenericUnlinked_of_localLanglandsGL weilGroupTheorems_of_fact H) g s),
    Red.supp weilGroupTheorems_of_fact H (LocalHarmonicAnalysis.zelevinskySegmentProducts_of_localLanglandsGL weilGroupTheorems_of_fact H) bernsteinZelevinsky_cuspidal_support _ _ _ ρ (fun _ => good_triv) g q]
  simp only [Red.rec_nu weilGroupTheorems_of_fact H (card_borel _)]
  exact sup_unr (AutomorphicComparison.unr_sum.2 fun i a ha => Multiset.mem_singleton.1 ha ▸ unramified_unramifiedPoint _)
omit H in
theorem character_sum_unramified_eq_sum_norm (z : Fin n → ℂ) (w : x.W) : chP x (∑ a, {un x (z a)}) w = ∑ a, nrm x.k x.P (z a) w := by
  rw [AutomorphicComparison.sum_sing, chP, Multiset.map_map, multiset_map_sum_apply₃]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Function.comp, un, tw1, twI, seg, zero_add, Finset.range_one, Finset.sum_singleton, mul_assoc, ← nrm_add weil]
  rw [Pi.mul_apply, trivialIrreducibleWeilCharacter_apply w.2, one_mul]
  congr 1
  conv_rhs => rw [← Complex.re_add_im (z a)]
  push_cast; ring
theorem hecke_recUnramifiedFrobenius_holds : HeckeRecUnramifiedFrobenius := fun x n ρ α g ⟨s, z, q, e⟩ => by
  obtain rfl := funext e
  rw [rec_sph H g s q]
  refine ⟨AutomorphicComparison.unr_sum.2 fun i a ha => Multiset.mem_singleton.1 ha ▸ unramified_unramifiedPoint _, by rw [sat_sum, q_eq]; simp, fun w => ?_, fun s => ?_⟩
  · rw [character_sum_unramified_eq_sum_norm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [nrm, q_eq, ← Complex.cpow_int_mul]; congr 1; push_cast; ring
  · rw [L_sum]
    refine Finset.prod_congr rfl fun a _ => ?_
    have := satake_unramifiedPoint (x := x) (z a)
    simp only [ParameterLFactorInv, Multiset.map_singleton, Multiset.prod_singleton, locOf, if_pos (unramified_unramifiedPoint _).2] at this ⊢
    rw [q_eq, Complex.ofReal_natCast] at *
    rw [← this, mul_assoc, ← Complex.cpow_add _ _ (q_ne weil x)]
    congr 3; simp [un, tw1]
theorem recAbsDet_holds : RecAbsDet := fun x n s => by
  have g := good_tw (good_triv (ι := Fin n) (x := x)) s
  have := rec_sph H g (sph_tw ⟨(1 : ℂ), one_ne_zero (α := ℂ), fun _ _ => rfl⟩ s) (HasBorelExponent.emb (w := fun _ => s) g rho_borel
    ⟨LinearMap.id, fun e => one_ne_zero (α := ℂ) (LinearMap.congr_fun e (1 : ℂ)), fun b hb (y : ℂ) => by
      show (‖b.val.det‖ : ℂ) ^ s * y = _ * y
      rw [hb.det, norm_prod, Complex.ofReal_prod]
      congr 1
      classical induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert a S h ih => rw [Finset.prod_insert h, Finset.prod_insert h, ← ih, ← Complex.ofReal_prod,
          Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)]⟩).subquotient_of_embedding
  rw [this]
  refine ⟨AutomorphicComparison.unr_sum.2 fun i a ha => Multiset.mem_singleton.1 ha ▸ unramified_unramifiedPoint _, character_sum_unramified_eq_sum_norm _, ?_⟩
  rw [tw_eq, (isRec H x).gl1 _ (E.continuous_normQuasicharacter s), parameter_normCharacter_eq]
end LocalCoefficients.PrincipalSeriesSegments
