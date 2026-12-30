import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

noncomputable section

open Classical

namespace PadicSections.G.Mv

def PCt : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k F : Type) [Field k] [Field F] [Algebra k F] [CharP k p],
    IsAlgClosed k → l ≠ p → B.IsFunField k F → ∀ g : ℕ, B.IsGenus k F g →
    Nat.card {x : B.Pic k F // l • x = 0} = l ^ (2 * g) ∧
    ∀ n : ℤ, n ≠ 0 → ∀ x ∈ AddCommGroup.primaryComponent (B.Pic k F) l,
      ∃ y ∈ AddCommGroup.primaryComponent (B.Pic k F) l, n • y = x

namespace TorsionCardDivisibility

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def iota : PicardZero k F →+ Pic k F :=
  QuotientAddGroup.map ((Prin k F).addSubgroupOf (DegreeZeroDivisors k F)) (Prin k F) (DegreeZeroDivisors k F).subtype
    (fun _ h => h)

theorem iota_mk (D : DegreeZeroDivisors k F) : iota (QuotientAddGroup.mk D : PicardZero k F) = QuotientAddGroup.mk (D : HDiv k F) :=
  rfl

theorem iota_inj : Function.Injective (iota : PicardZero k F →+ Pic k F) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    rw [iota_mk, QuotientAddGroup.eq_zero_iff] at hx
    exact (QuotientAddGroup.eq_zero_iff _).2 hx


theorem deg_zero_of_tors [IsAlgClosed k] (hF : IsFunField k F) {D : HDiv k F} {n : ℕ} (hn : n ≠ 0)
    (h : n • D ∈ Prin k F) : HDiv.deg D = 0 := by
  have h0 := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed k F hF _ h
  have h1 : HDiv.deg (n • D) = (n : ℤ) * HDiv.deg D := by
    change degHom k F (n • D) = (n : ℤ) * degHom k F D
    rw [map_nsmul, nsmul_eq_mul]
  rw [h1] at h0
  rcases mul_eq_zero.1 h0 with h2 | h2
  · exact absurd (by exact_mod_cast h2) hn
  · exact h2

theorem mem_range_of_tors [IsAlgClosed k] (hF : IsFunField k F) (x : Pic k F) {n : ℕ} (hn : n ≠ 0)
    (hx : n • x = 0) : ∃ y : PicardZero k F, iota y = x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hx
    have hD : D ∈ DegreeZeroDivisors k F := (degHom k F).mem_ker.2 (deg_zero_of_tors hF hn hx)
    exact ⟨QuotientAddGroup.mk ⟨D, hD⟩, rfl⟩

theorem card_tors [IsAlgClosed k] (hF : IsFunField k F) (l : ℕ) (hl : l ≠ 0) :
    Nat.card {x : Pic k F // l • x = 0} = Nat.card (Pic0Tors k F l) := by
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun y : Pic0Tors k F l => (⟨iota (y : PicardZero k F), by rw [← map_nsmul]; rw [show l • (y : PicardZero k F) = 0 from y.2, map_zero]⟩ :
      {x : Pic k F // l • x = 0})) ⟨?_, ?_⟩)
  · intro a b hab
    exact Subtype.ext (iota_inj (congrArg Subtype.val hab))
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := mem_range_of_tors hF x hl hx
    refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
    change l • y = 0
    apply iota_inj
    rw [map_nsmul, hy, hx, map_zero]

theorem div_l [IsAlgClosed k] (hF : IsFunField k F) (hP : PicHyp k F) (l : ℕ) (hl : l.Prime) (n : ℤ)
    (hn : n ≠ 0) (x : Pic k F) (hx : x ∈ AddCommGroup.primaryComponent (Pic k F) l) :
    ∃ y ∈ AddCommGroup.primaryComponent (Pic k F) l, n • y = x := by
  obtain ⟨m, hm⟩ := AddCommGroup.mem_primaryComponent.1 hx
  obtain ⟨x0, hx0⟩ := mem_range_of_tors hF x (pow_ne_zero m hl.ne_zero) hm
  have hN : 1 ≤ n.natAbs := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hn)
  obtain ⟨y0, hy0⟩ := hP.div n.natAbs hN x0
  set Y := iota y0 with hYdef
  have hY : n.natAbs • Y = x := by rw [hYdef, ← map_nsmul, hy0, hx0]
  obtain ⟨a, r, hr, hNar⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 hn) l hl.one_lt.ne'
  have hcop : Nat.Coprime (l ^ (m + a)) r := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hl).2 hr)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have hkill : ((l ^ (m + a) * r : ℕ) : ℤ) • Y = 0 := by
    rw [natCast_zsmul, show l ^ (m + a) * r = n.natAbs * l ^ m by rw [hNar, pow_add]; ring, mul_nsmul, hY, hm]
  have hxm : ((l ^ (m + a) : ℕ) : ℤ) • x = 0 := by
    rw [natCast_zsmul, pow_add, mul_nsmul, hm, nsmul_zero]
  have hmem : (v * (r : ℤ)) • Y ∈ AddCommGroup.primaryComponent (Pic k F) l := by
    refine AddCommGroup.mem_primaryComponent.2 ⟨m + a, ?_⟩
    rw [← natCast_zsmul, smul_smul,
      show ((l ^ (m + a) : ℕ) : ℤ) * (v * (r : ℤ)) = v * ((l ^ (m + a) * r : ℕ) : ℤ) by push_cast; ring,
      mul_smul, hkill, smul_zero]
  have hyl : (n.natAbs : ℤ) • ((v * (r : ℤ)) • Y) = x := by
    rw [smul_smul, show (n.natAbs : ℤ) * (v * (r : ℤ)) = v * (r : ℤ) * (n.natAbs : ℤ) by ring, mul_smul,
      natCast_zsmul, hY]
    have hx1 : x = (u * ((l ^ (m + a) : ℕ) : ℤ) + v * (r : ℤ)) • x := by rw [huv, one_smul]
    conv_rhs => rw [hx1]
    rw [add_smul, mul_smul, mul_smul, hxm, smul_zero, zero_add]
  rcases Int.natAbs_eq n with h | h
  · refine ⟨_, hmem, ?_⟩
    nth_rewrite 1 [h]
    exact hyl
  · refine ⟨_, neg_mem hmem, ?_⟩
    nth_rewrite 1 [h]
    rw [neg_smul, smul_neg, neg_neg]
    exact hyl

end TorsionCardDivisibility

theorem pCt : PCt := by
  intro p l _ _ k F _ _ _ _ hk hlp hF g hg
  have hPA := (PicardTorsionClosedField.picAll PicardCountableClosedField.picAny) k F p l (g : ℤ) hk (Fact.out) inferInstance (Fact.out) hlp hF hg
  have hk' := hk
  refine ⟨?_, fun n hn x hx => TorsionCardDivisibility.div_l hF hPA.1 l Fact.out n hn x hx⟩
  rw [TorsionCardDivisibility.card_tors hF l (Fact.out : l.Prime).ne_zero, hPA.2, Int.toNat_natCast]


end PadicSections.G.Mv
