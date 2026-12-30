import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Selmer.StalkDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Stalk.BarResolution
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.ComplexPair
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Stalk
namespace ArtinSoluble.L.Rep
open ArtinSoluble.R Glue StalkComplexes Probing
variable {R S P G : Type} [CommRing R] [CommRing S] [Algebra R S] [Group G] {u : R} {f : Fin 5 → R} {F : Frame G}
  [IsDirectedOrder F.ι] [IsAddTorsionFree S] {Pr : Probing F.ι} {p : ℕ} [Fact p.Prime] {D : Glue.Family P G Pr.Stage u f}
  (h : D.Hyp p) (hS : RingHyp p (algebraMap R S u)) (hM : D.ModelsXY S)
include h hS hM

theorem prodInj (L) : ProdInj (D.tri (.hat u f S)).X.strict.bar L := by
  have Q : Pr.Good L := default
  obtain ⟨B, hb⟩ := h.exists_bot L
  obtain ⟨b, k, e, rfl⟩ := h.stage (a := st Q) hb
  have := h.normal
  have : (F.grp L).FiniteIndex := h.N_eq (st Q) ▸ (h.split none (st Q) hb (.of 0)).finiteIndex
  have ov := h.isOver hS none k e hb
  let X := D.sys (.hat u f S) none
  obtain ⟨-, -, Y, _, _, _, _, -⟩ := lift_invariants (N := (F.grp L).subgroupOf (F.grp b.L))
    (QuotientGroup.forall_mk.2 fun g => (h.pow_mem hb g g.2).imp fun n hn => (QuotientGroup.eq_one_iff (g ^ p ^ n)).2 hn) hS (X.map k 1).cech
    ((D.change (Coeff.red u f S) none).app b).cech (fun n => ((X.term n).ρ (st Q)).comp (F.grp b.L).subtype) (fun n g => (X.map le_rfl g.1).cech.comm n)
    ov.ind_cech ov.desc_cech (fun n g => Cech.cech_tri (ov.fix' g)) (red_cech (Family.Hyp.red_change none b)) (hM.1 b (h.bot_bot hb))
    ((X.cocycles.ρ (st Q)).comp (F.grp b.L).subtype) fun _ _ => rfl
  exact prodInj_of (h.raw_triangle_X hS hM) L Q Y

theorem stalk (t) (a : Pr.Stage) (i) :
    Stalk ((D.tri (.hat u f S)).loc t).strict.bar a.L (D.W none) (D.W (some t)) (D.N a) (D.Q a i) (.powers (f i)) := by
  obtain ⟨L, Q, rfl⟩ : ∃ (L : _) (Q : Pr.Good L), st Q = a := ⟨a.L, ⟨a.Q, a.good⟩, rfl⟩
  intro E _ _ _ _ m lives
  have raw := h.raw_triangle_X hS hM
  have raw_triangle_Y := h.raw_triangle_Y hS hM t
  have red := (h.liftedX hS hM).isRed
  have redY := (h.liftedQuot hS hM t).isRed
  letI N := D.tri (.hat u f S)
  obtain ⟨h0, h1, h2⟩ := computes_ho hS raw red lives Q
  refine ⟨inj_of_bij _ (bij_ho raw L _) h0, inj_of_bij _ (bij_ho raw_triangle_Y L _) (computes_Y hS h raw_triangle_Y redY lives Q).1, fun v mem s => ?_⟩
  obtain ⟨y, c, hy⟩ := h2 v mem s
  refine ⟨bm (N.X.toStrict L) y, bm_mem_coc _ c, fun g σ fix => ?_, fun E' _ _ _ _ lives φ => ⟨fun L' l b => ?_, fun mem => ?_⟩⟩
  · refine cob_ρ L σ g ((h1 _ (sub_mem (bm_mem_coc _ (lTensor_mem_coc σ c)) c)).1 ?_)
    rw [LinearMap.map_sub, sec_same (e := (N.X.diag L).π Q) i le_rfl g (fun _ => rfl) rfl, sec_l i σ hy, hy]
    exact sub_eq_zero.2 (congrArg (ArtinSoluble.R.Bundle.push (TensorProduct.tmul S (unit S u f i))) fix)
  · have Q' : Pr.Good L' := default
    have b := ((computes_ho hS raw red lives Q').2.1 _ (bm_mem_coc _ (lTensor_mem_coc φ c))).2 (cob_res raw L l φ c b)
    have b := ((computes_ho hS raw red lives ((Pr.down l).1 Q')).2.1 _ (lTensor_mem_coc φ c)).1 (sec_inj i (D.datum_mono none (down_le l Q')) 1 (fun _ => rfl) b)
    have b := (sec_l i φ hy).symm.trans (((computes_ho hS raw red lives Q).2.1 _ (lTensor_mem_coc φ c)).2 b)
    exact funext₂ fun k g => (hat_tensor (lives_up (S := S) lives)).1 ((congrFun₂ b k g).trans (TensorProduct.tmul_zero _ _).symm)
  · exact cob_Y (N.loc t) L φ ((computes_Y hS h raw_triangle_Y redY lives Q).2 _ (lTensor_mem_coc φ c) mem (sec_l i φ hy))

end ArtinSoluble.L.Rep
