import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGroupCount.Main
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

noncomputable section

namespace PadicSections
namespace G

open B


def genRigCofPic (k : Type) [Field k] : Prop :=
  ∀ (F : Type) [Field F] [Algebra k F], IsFunField k F →
    (∀ N : ℕ, 1 ≤ N → ∀ x : PicardZero k F, ∃ y : PicardZero k F, N • y = x) ∧
    ∀ g : ℕ, IsGenus k F g → ∀ N : ℕ, N.Prime → (N : k) ≠ 0 →
      Nat.card (Pic0Tors k F N) = N ^ (2 * g)

theorem genRigCofPic_of {k : Type} [Field k] (hk : IsAlgClosed k) {p : ℕ} (hp : p.Prime)
    (hc : CharP k p) (hP : UltralimitFunctionField.PicAll) : genRigCofPic k := by
  intro F _ _ hF
  obtain ⟨g, hg⟩ := PadicSections.K.exists_isGenus_of_isFunField k F hF
  obtain ⟨q, hpq, hq⟩ := Nat.exists_infinite_primes (p + 1)
  refine ⟨fun N hN x => (hP k F p q g hk hp hc hq (by omega) hF hg).1.1 N hN x, ?_⟩
  intro g' hg' N hN hNk
  have hNp : N ≠ p := by
    rintro rfl
    exact hNk (CharP.cast_eq_zero k N)
  have := (hP k F p N g' hk hp hc hN hNp hF hg').2
  simpa using this

theorem genRigCof_s2Count (k F : Type) [Field k] [Field F] [Algebra k F] (S : Finset (HPlace k F))
    (g n : ℕ) (hyp : twHyp k F g n) (hFb : genRigCofPic k) (hnp : n.Prime) :
    Finite (twU k F S n ⧸ (twPow F n).subgroupOf (twU k F S n)) ∧
    Nat.card (twU k F S n ⧸ (twPow F n).subgroupOf (twU k F S n)) = n ^ (2 * g + (S.card - 1)) := by
  obtain ⟨hk, hF, hg, hn, hnk⟩ := hyp
  have := hk
  obtain ⟨-, hU, hD, hL, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hdp : ∀ D ∈ Prin k F, HDiv.deg D = 0 := PadicSections.K.deg_principal_eq_zero k F hF
  have hcst : ∀ f : F, IsDivOf k F f 0 → ∃ c : k, f = algebraMap k F c :=
    fun f hf => PadicSections.V.exists_eq_const_of_isDivOf_zero hL hf
  have hdiv := (hFb F hF).1 n hn
  have hcount := (hFb F hF).2 g hg n hnp hnk
  have hPK : (twPow F n).subgroupOf (twU k F S n) ≤ orderResidueKernel k F hU hD S n := fun x hx => by
    show orderResidueHom k F hU hD S n x.1 = 1
    apply Multiplicative.toAdd.injective
    funext V
    rw [orderResidueHom_apply, toAdd_one, Pi.zero_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 (dvd_unitDivisor_of_nth_power hU hD hx V)
  have h1 := Subgroup.relIndex_mul_index hPK
  have h2 : ((twPow F n).subgroupOf (twU k F S n)).relIndex (orderResidueKernel k F hU hD S n) =
      n ^ (2 * g) := by
    show (((twPow F n).subgroupOf (twU k F S n)).subgroupOf (orderResidueKernel k F hU hD S n)).index = _
    rw [← toPicZeroTorsion_ker hU hD hdp hk hcst hn, Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr (toPicZeroTorsion_surj hU hD hdp hn), Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd]
    exact hcount
  have h3 : (orderResidueKernel k F hU hD S n).index = n ^ (S.card - 1) := by
    show (((orderResidueHom k F hU hD S n).comp (twU k F S n).subtype).ker).index = _
    rw [Subgroup.index_ker]
    have e : ((orderResidueHom k F hU hD S n).comp (twU k F S n).subtype).range ≃
        (coordinateSumHom S n).ker :=
      Equiv.subtypeEquiv Multiplicative.toAdd (fun z => by
        rw [MonoidHom.mem_range]
        constructor
        · rintro ⟨f, rfl⟩
          exact orderResidueHom_mem_ker_coordinateSumHom hU hD hdeg1 hdp f.2
        · intro hz
          obtain ⟨f, hf, hfz⟩ := exists_orderResidueHom_eq_of_sum_eq_zero hU hD hdeg1 hdiv hn _ hz
          exact ⟨⟨f, hf⟩, Multiplicative.toAdd.injective hfz⟩)
    rw [Nat.card_congr e, card_ker_coordinateSumHom _ _ hn, Fintype.card_coe]
  have hidx : ((twPow F n).subgroupOf (twU k F S n)).index = n ^ (2 * g + (S.card - 1)) := by
    rw [← h1, h2, h3, pow_add]
  refine ⟨?_, hidx⟩
  apply Subgroup.index_ne_zero_iff_finite.mp
  rw [hidx]
  exact pow_ne_zero _ (by omega)


variable {k F : Type} [Field k] [Field F] [Algebra k F]


theorem exists_unit_divisor_prescribed_mod [IsAlgClosed k] (hFb : genRigCofPic k) (hF : IsFunField k F) {l : ℕ}
    (hl : 1 ≤ l) (hlk : (l : k) ≠ 0) (S' : Finset (HPlace k F)) (w : HPlace k F → ZMod l)
    (hw : ∑ V ∈ S', w V = 0) :
    ∃ f ∈ twU k F S' l, ∃ D : HDiv k F, IsDivOf k F (f : F) D ∧
      (∀ V ∈ S', ((D V : ℤ) : ZMod l) = w V) ∧
      ((∃ V ∈ S', w V ≠ 0) → f ∉ twPow F l) := by
  obtain ⟨-, hU, hD, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hdiv := (hFb F hF).1 l hl
  let v : S' → ZMod l := fun V => w V.1
  have hv : v ∈ (coordinateSumHom S' l).ker := by
    rw [AddMonoidHom.mem_ker, coordinateSumHom_apply]
    rw [← hw]
    exact Finset.sum_coe_sort S' w
  obtain ⟨f, hf, hfv⟩ := exists_orderResidueHom_eq_of_sum_eq_zero hU hD hdeg1 hdiv hl v hv
  have hval : ∀ V ∈ S', ((unitDivisor k F hD f V : ℤ) : ZMod l) = w V := by
    intro V hV
    have := congrFun hfv ⟨V, hV⟩
    rw [orderResidueHom_apply] at this
    exact this
  refine ⟨f, hf, unitDivisor k F hD f, unitDivisor_spec hD f, hval, ?_⟩
  rintro ⟨V, hV, hne⟩ hp
  apply hne
  rw [← hval V hV]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 (dvd_unitDivisor_of_nth_power hU hD hp V)

theorem genRigCofF_filter {l : ℕ} (S' : Finset (HPlace k F)) (w : HPlace k F → ZMod l)
    (D : HDiv k F) (h : ∀ V ∈ S', ((D V : ℤ) : ZMod l) = w V) :
    S'.filter (fun V => ¬ (l : ℤ) ∣ D V) = S'.filter (fun V => w V ≠ 0) := by
  ext V
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hV, hd⟩
    refine ⟨hV, fun h0 => hd ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, h V hV, h0]
  · rintro ⟨hV, hd⟩
    refine ⟨hV, fun h0 => hd ?_⟩
    rw [← h V hV]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 h0

theorem genRigCofF_unr [IsAlgClosed k] (hFb : genRigCofPic k) (hF : IsFunField k F) {l : ℕ}
    (hl : 2 ≤ l) (hlk : (l : k) ≠ 0) (hlP : l.Prime) (g : ℕ) (hg : IsGenus k F (g : ℤ)) (hg1 : 1 ≤ g)
    (S' : Finset (HPlace k F)) :
    ∃ f ∈ twU k F S' l, f ∉ twPow F l ∧ ∃ D : HDiv k F, IsDivOf k F (f : F) D ∧
      S'.filter (fun V => ¬ (l : ℤ) ∣ D V) = ∅ := by
  have hyp : twHyp k F g l := ⟨inferInstance, hF, hg, by omega, hlk⟩
  obtain ⟨hfin, hcard⟩ := genRigCof_s2Count k F ∅ g l hyp hFb hlP
  have hgt : 1 < Nat.card (twU k F ∅ l ⧸ (twPow F l).subgroupOf (twU k F ∅ l)) := by
    rw [hcard]
    exact Nat.one_lt_pow (by omega) (by omega)
  obtain ⟨x, hx⟩ : ∃ x : twU k F ∅ l, x ∉ (twPow F l).subgroupOf (twU k F ∅ l) := by
    by_contra hne
    push_neg at hne
    have htop : (twPow F l).subgroupOf (twU k F ∅ l) = ⊤ := eq_top_iff.2 fun x _ => hne x
    rw [htop] at hgt
    simp at hgt
  obtain ⟨D, hD, hdv⟩ := x.2
  refine ⟨x, ⟨D, hD, fun V _ => hdv V (Finset.notMem_empty V)⟩, fun hp => hx hp, D, hD, ?_⟩
  ext V
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
  exact fun _ => hdv V (Finset.notMem_empty V)

end G
end PadicSections

end
