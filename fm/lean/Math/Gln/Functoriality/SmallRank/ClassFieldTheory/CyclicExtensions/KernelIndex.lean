import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.CountingPlaces
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

section
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem fd_eq_fdeg_ptV (h : k ≤ k') (w : Pl k') : fd h w = AutomorphicRepresentationsGL.relativeResidueDegree₂ k k' (ptV k' w).P := by
  have e1 : (ptV k' w).P.under (𝓞 k) = (und h w).asIdeal := under_eq_placeUnder_of_under (ptV k' w).ov
  have e2 : (ptV k' w).P.under (𝓞 k') = w.asIdeal := (ptV k' w).ov
  show _ = Nat.log (Nat.card (𝓞 k ⧸ (ptV k' w).P.under (𝓞 k))) (Nat.card (𝓞 k' ⧸ (ptV k' w).P.under (𝓞 k')))
  rw [e1, e2, fd, absNorm_eq_card, absNorm_eq_card]

theorem fd_pos (h : k ≤ k') (w : Pl k') : 0 < fd h w := by
  obtain ⟨a, o⟩ := absNorm_eq_absNorm_placeUnder_pow h w
  refine Nat.pos_of_ne_zero fun h0 => w.isPrime.ne_top ?_
  rw [h0, pow_zero] at a
  exact Ideal.absNorm_eq_one_iff.1 a

theorem order_localNorm_eq_inertiaDegree_mul (h : k ≤ k') (v : Pl k) (w : Pl k') (e : und h w = v) (b : (ptV k' w).Kˣ) :
    WeilDeligneTheory.F.od (LocalCoefficients.BaseChangeRankOne.nmP (xv h v w e) (ptV k' w) h b) = fd h w * WeilDeligneTheory.F.od b := by
  have l := xv_le_ptV h v w e
  have n1 : ‖b.val‖ = SymplecticTransfer.qv (ptV k' w).v ^ (-WeilDeligneTheory.F.od b) := SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ b)
  have n2 := LocalCoefficients.BaseChangeRankOne.norm_nmP_eq_qv_zpow l n1
  have n3 : ‖(LocalCoefficients.BaseChangeRankOne.nmP (xv h v w e) (ptV k' w) h b).val‖ =
      SymplecticTransfer.qv (xv h v w e).v ^ (-WeilDeligneTheory.F.od (LocalCoefficients.BaseChangeRankOne.nmP (xv h v w e) (ptV k' w) h b)) := SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ _)
  rw [n3, zpow_right_inj₀ (SymplecticTransfer.residueCard_pos₃ _) (SymplecticTransfer.one_lt_residueCard₇ _).ne'] at n2
  have : AutomorphicRepresentationsGL.relativeResidueDegree₂ (xv h v w e).k (ptV k' w).k (xv h v w e).P = fd h w := (fd_eq_fdeg_ptV h w).symm
  rw [this] at n2
  linarith

theorem mem_ker_iff (C : CycExt k k' d s σ η) (hd : d.Prime) (v : Pl k) (w : Pl k') (e : und C.le w = v)
    (a : (ptV k v).Kˣ) : a ∈ (η.loc v).ker ↔ ∃ b, a = LocalCoefficients.BaseChangeRankOne.nmP (xv C.le v w e) (ptV k' w) C.le b := by
  refine MonoidHom.mem_ker.trans ((loc_eq_one_iff C hd v w e a).trans ?_)
  constructor
  · rintro ⟨b, hb⟩; exact ⟨b, Units.ext (hb.trans (LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm (xv_le_ptV C.le v w e) b).symm)⟩
  · rintro ⟨b, rfl⟩; exact ⟨b, LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm (xv_le_ptV C.le v w e) b⟩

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

section
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem order_one_eq_zero (v : Pl k) : WeilDeligneTheory.F.od (1 : (ptV k v).Kˣ) = 0 := by
  have := WeilDeligneTheory.F.completion_ord_mul (1 : (ptV k v).Kˣ) 1
  rw [mul_one] at this; linarith

def odH (v : Pl k) (f : ℕ) : (ptV k v).Kˣ →* Multiplicative (ZMod f) where
  toFun a := Multiplicative.ofAdd ((WeilDeligneTheory.F.od a : ℤ) : ZMod f)
  map_one' := by rw [order_one_eq_zero, Int.cast_zero]; rfl
  map_mul' a b := by rw [WeilDeligneTheory.F.completion_ord_mul, Int.cast_add]; rfl

theorem idx_eq (C : CycExt k k' d s σ η) (hd : d.Prime) (v : Pl k) (w : Pl k') (e : und C.le w = v) :
    ∃ r, r ≠ 0 ∧ (η.loc v).ker.index = r * fd C.le w ∧ (r = 1 ↔ ∀ u ∈ WeilDeligneTheory.F.CompletionUnits v, η.loc v u = 1) := by
  have f0 := fd_pos C.le w
  haveI : NeZero (fd C.le w) := ⟨f0.ne'⟩
  have hHM : (η.loc v).ker ≤ (odH v (fd C.le w)).ker := fun a ha => by
    obtain ⟨b, rfl⟩ := (mem_ker_iff C hd v w e a).1 ha
    rw [MonoidHom.mem_ker]
    show Multiplicative.ofAdd _ = 1
    rw [order_localNorm_eq_inertiaDegree_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]; rfl
  obtain ⟨πv, hπv⟩ := WeilDeligneTheory.F.ex_pi v
  obtain ⟨πw, hπw⟩ := WeilDeligneTheory.F.ex_pi w
  obtain ⟨h0, hh0⟩ : ∃ h0 : (ptV k v).Kˣ, h0 = LocalCoefficients.BaseChangeRankOne.nmP (xv C.le v w e) (ptV k' w) C.le πw := ⟨_, rfl⟩
  have h0H : h0 ∈ (η.loc v).ker := (mem_ker_iff C hd v w e _).2 ⟨πw, hh0⟩
  have h0od : WeilDeligneTheory.F.od h0 = fd C.le w := by rw [hh0, order_localNorm_eq_inertiaDegree_mul, hπw, mul_one]
  have surj : Function.Surjective (odH v (fd C.le w)) := fun z => ⟨πv ^ (z.toAdd.val : ℤ), by
    show Multiplicative.ofAdd _ = z
    rw [WeilDeligneTheory.F.completion_ord_zpow, hπv, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]; rfl⟩
  have iM : (odH v (fd C.le w)).ker.index = fd C.le w := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 surj, Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  refine ⟨(η.loc v).ker.relIndex (odH v (fd C.le w)).ker, ?_, ?_, ?_⟩
  · intro h
    have := index_pos C hd v
    rw [← Subgroup.relIndex_mul_index hHM, h, zero_mul] at this
    exact this rfl
  · rw [← Subgroup.relIndex_mul_index hHM, iM]
  · rw [Subgroup.relIndex_eq_one]
    constructor
    · intro hM u hu
      have : u ∈ (odH v (fd C.le w)).ker := by
        rw [MonoidHom.mem_ker]
        show Multiplicative.ofAdd _ = 1
        rw [(WeilDeligneTheory.F.mem_completionUnits_iff_ord).1 hu, Int.cast_zero]; rfl
      exact hM this
    · intro hU a ha
      rw [MonoidHom.mem_ker] at ha
      have ha' : ((WeilDeligneTheory.F.od a : ℤ) : ZMod (fd C.le w)) = 0 := ha
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ha'
      have hu : a * (show (AdelicSymplecticBasics.Fv k v)ˣ from h0) ^ (-t) ∈ WeilDeligneTheory.F.CompletionUnits v :=
        WeilDeligneTheory.F.mem_completionUnits_iff_ord.2 (by rw [WeilDeligneTheory.F.completion_ord_mul, WeilDeligneTheory.F.completion_ord_zpow, h0od, ht]; ring)
      have := (η.loc v).ker.mul_mem (hU _ hu) ((η.loc v).ker.zpow_mem h0H t)
      simpa using this

theorem unrIn_iff (C : CycExt k k' d s σ η) (hd : d.Prime) (v : Pl k) :
    UnrIn C.le v ↔ WeilDeligneTheory.cond (ptV k v) (η.loc v) = 0 := by
  refine Iff.trans ?_ (ClassFieldsTheory.D.cond_zero (Hecke.loc_cont η v)).symm
  unfold UnrIn
  have S : {w | und C.le w = v} = ((BaseChangeAndInduction.ov C.le v : Finset (Pl k')) : Set (Pl k')) := by
    ext w; simp [mem_placesOver₅]
  rw [S, finsum_mem_coe_finset, relfinrank_cyc C hd]
  have cm := card_mul C hd v
  have key : ∀ w ∈ BaseChangeAndInduction.ov C.le v, fd C.le w ≤ (η.loc v).ker.index ∧
      (fd C.le w = (η.loc v).ker.index ↔ ∀ u ∈ WeilDeligneTheory.F.CompletionUnits v, η.loc v u = 1) := by
    intro w hw
    obtain ⟨r, r0, hn, hr⟩ := idx_eq C hd v w (mem_placesOver₅.1 hw)
    have f0 := fd_pos C.le w
    refine ⟨hn ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero r0), ?_⟩
    rw [← hr, hn]
    constructor
    · intro h; exact Nat.eq_of_mul_eq_mul_right f0 (h.symm.trans (one_mul _).symm)
    · rintro rfl; exact (one_mul _).symm
  have sumn : ∑ w ∈ BaseChangeAndInduction.ov C.le v, (η.loc v).ker.index = d := by rw [Finset.sum_const, smul_eq_mul, cm]
  constructor
  · intro hs
    obtain ⟨w, hw⟩ := exists_placeUnder_eq C.le v
    have hw' : w ∈ BaseChangeAndInduction.ov C.le v := mem_placesOver₅.2 hw
    have := (Finset.sum_eq_sum_iff_of_le (fun w hw => (key w hw).1)).1 (hs.trans sumn.symm) w hw'
    exact (key w hw').2.1 this
  · intro hU
    exact (Finset.sum_congr rfl fun w hw => (key w hw).2.2 hU).trans sumn

end
end AutomorphicTensorProduct
end
end
