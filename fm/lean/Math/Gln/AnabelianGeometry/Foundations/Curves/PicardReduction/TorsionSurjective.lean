import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.ReductionToClasses
import Gln.AnabelianGeometry.Foundations.Curves.DivisorLifting.ClassLifting

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem divisorReduction_eq_mapDomain (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (hall : AllDegOne E F)
    (D : HDiv E F) : G.redDiv2 h D = Finsupp.mapDomain (fun V => G.redPt2 h V (hall V)) D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, Finsupp.mapDomain_add]
  | single V n =>
    simp only [GoodRed.redDiv2, Finsupp.liftAddHom_apply_single, Finsupp.mapDomain_single]
    rw [dif_pos (hall V)]
    rfl

theorem deg_divisorReduction (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (hall : AllDegOne E F)
    (hallb : AllDegOne (IsLocalRing.ResidueField O) Fb) (D : HDiv E F) :
    HDiv.deg (G.redDiv2 h D) = HDiv.deg D := by
  rw [divisorReduction_eq_mapDomain G h hall]
  exact divisor_deg_mapDomain hallb hall _ D

theorem redDiv2_mem_div0 (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (hall : AllDegOne E F)
    (hallb : AllDegOne (IsLocalRing.ResidueField O) Fb) :
    ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb := by
  intro D hD
  change HDiv.deg (G.redDiv2 h D) = 0
  rw [deg_divisorReduction G h hall hallb]
  exact hD

theorem exists_divisorReduction_eq_deg_eq (hDisc : Api_Disc5G.{0}) (hset : IsClosedEquicharRankOneValuedField E O) (G : GoodRed E O F Fb)
    (nd : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (hall : AllDegOne E F)
    (Db : HDiv (IsLocalRing.ResidueField O) Fb) :
    ∃ D : HDiv E F, G.redDiv2 h D = Db ∧ HDiv.deg D = HDiv.deg Db := by
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  have hBk := CBaseT_base (IsLocalRing.ResidueField O) Fb G.isFunField_reduction
  choose σ hσ using fun W => exists_redAt_of_noDefect hDisc hset G nd W
  exact ⟨Finsupp.mapDomain σ Db, redDiv2_mapDomain_of_redAt G h σ (fun W => hall _) hσ Db,
    divisor_deg_mapDomain hall hBk.2.2.2.2.2.1 σ Db⟩

theorem torsionReduction_div (hCl : PrincipalReductionClassLifting) (hset : IsClosedEquicharRankOneValuedField E O) (hall : AllDegOne E F)
    (G : GoodRed E O F Fb) (nd : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (l : ℕ) (hl : l.Prime)
    (hlk : (l : IsLocalRing.ResidueField O) ≠ 0) :
    ∀ c : ℕ, ∀ D : HDiv E F, D ∈ DegreeZeroDivisors E F → G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb →
      ∃ E2 : HDiv E F, E2 ∈ DegreeZeroDivisors E F ∧ G.redDiv2 h E2 ∈ Prin (IsLocalRing.ResidueField O) Fb ∧
        D - (l ^ c) • E2 ∈ Prin E F
  | 0 => fun D hD hDb => ⟨D, hD, hDb, by simp [(Prin E F).zero_mem]⟩
  | c + 1 => fun D hD hDb => by
    obtain ⟨E1, hE1, hE1b, hDE1⟩ := torsionReduction_div hCl hset hall G nd h l hl hlk c D hD hDb
    obtain ⟨E2, hE12, hE2b⟩ := hCl E O F Fb hset hall G nd h l hl hlk E1 hE1 hE1b
    have : IsAlgClosed E := hset.1
    have hdeg0 : HDiv.deg (E1 - l • E2) = 0 := PadicSections.K.deg_principal_eq_zero _ _ G.fun_F _ hE12
    have hE2 : E2 ∈ DegreeZeroDivisors E F := by
      change HDiv.deg E2 = 0
      have h1 : HDiv.deg E1 = 0 := hE1
      have h2 : HDiv.deg (E1 - l • E2) = HDiv.deg E1 - (l : ℤ) * HDiv.deg E2 := by
        have := (map_sub (degHom E F) E1 (l • E2)).trans
          (congrArg (fun u => degHom E F E1 - u) (map_nsmul (degHom E F) l E2))
        rw [nsmul_eq_mul] at this
        exact this
      rw [h2, h1, zero_sub, neg_eq_zero] at hdeg0
      rcases mul_eq_zero.1 hdeg0 with h3 | h3
      · exact absurd (by exact_mod_cast h3) hl.ne_zero
      · exact h3
    refine ⟨E2, hE2, hE2b, ?_⟩
    have := (Prin E F).add_mem hDE1 ((Prin E F).nsmul_mem hE12 (l ^ c))
    convert this using 1
    rw [smul_sub, ← mul_nsmul, ← pow_succ']
    abel

theorem pic0Reduction_torsion_surjective (hCl : PrincipalReductionClassLifting) (hDisc : Api_Disc5G.{0}) (hset : IsClosedEquicharRankOneValuedField E O)
    (hall : AllDegOne E F) (G : GoodRed E O F Fb) (nd : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (hd : ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
    (hp : ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb)
    (l : ℕ) (hl : l.Prime) (hlk : (l : IsLocalRing.ResidueField O) ≠ 0) (c : ℕ) :
    ∀ y ∈ Pic0Tors (IsLocalRing.ResidueField O) Fb (l ^ c),
      ∃ x ∈ Pic0Tors E F (l ^ c), G.pic0Red2 h hd hp x = y := by
  intro y hy
  obtain ⟨Y, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨D, hDY, hdeg⟩ := exists_divisorReduction_eq_deg_eq hDisc hset G nd h hall Y.1
  have hD : D ∈ DegreeZeroDivisors E F := by
    change HDiv.deg D = 0
    rw [hdeg]; exact Y.2
  have hY : ((l ^ c) • Y.1 : HDiv _ Fb) ∈ Prin (IsLocalRing.ResidueField O) Fb := by
    have h0 : (QuotientAddGroup.mk ((l ^ c) • Y) : PicardZero (IsLocalRing.ResidueField O) Fb) = 0 := by
      rw [QuotientAddGroup.mk_nsmul]; exact hy
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    simpa using h0
  have hND : (l ^ c) • D ∈ DegreeZeroDivisors E F := (DegreeZeroDivisors E F).nsmul_mem hD _
  have hNDb : G.redDiv2 h ((l ^ c) • D) ∈ Prin (IsLocalRing.ResidueField O) Fb := by
    rw [map_nsmul, hDY]; exact hY
  obtain ⟨E2, hE2, hE2b, hDE⟩ := torsionReduction_div hCl hset hall G nd h l hl hlk c _ hND hNDb
  refine ⟨QuotientAddGroup.mk ⟨D - E2, (DegreeZeroDivisors E F).sub_mem hD hE2⟩, ?_, ?_⟩
  · change (l ^ c) • (QuotientAddGroup.mk _ : PicardZero E F) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    simpa [smul_sub] using hDE
  · simp only [GoodRed.pic0Red2, QuotientAddGroup.map_mk]
    rw [pic0_mk_eq_mk_iff]
    change Y.1 - G.redDiv2 h (D - E2) ∈ _
    rw [map_sub, hDY, sub_sub_cancel]
    exact hE2b

end G
end PadicSections
