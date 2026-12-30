import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGroupCount.Main

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_mem_twU_with_prescribed_orders [IsAlgClosed k] (hFb : PadicSections.V.IsAlgebraicOverFiniteField k) (hF : IsFunField k F) {l : ℕ}
    (hl : 1 ≤ l) (hlk : (l : k) ≠ 0) (S' : Finset (HPlace k F)) (w : HPlace k F → ZMod l)
    (hw : ∑ V ∈ S', w V = 0) :
    ∃ f ∈ twU k F S' l, ∃ D : HDiv k F, IsDivOf k F (f : F) D ∧
      (∀ V ∈ S', ((D V : ℤ) : ZMod l) = w V) ∧
      ((∃ V ∈ S', w V ≠ 0) → f ∉ twPow F l) := by
  obtain ⟨-, hU, hD, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hdiv := PadicSections.K.picZero_divisible_finiteField_closure k F hFb hF l hl hlk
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

theorem ptTwBigF_filter {l : ℕ} (S' : Finset (HPlace k F)) (w : HPlace k F → ZMod l)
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

theorem ptTwBigF_unr [IsAlgClosed k] (hFb : PadicSections.V.IsAlgebraicOverFiniteField k) (hF : IsFunField k F) {l : ℕ}
    (hl : 2 ≤ l) (hlk : (l : k) ≠ 0) (g : ℕ) (hg : IsGenus k F (g : ℤ)) (hg1 : 1 ≤ g)
    (S' : Finset (HPlace k F)) :
    ∃ f ∈ twU k F S' l, f ∉ twPow F l ∧ ∃ D : HDiv k F, IsDivOf k F (f : F) D ∧
      S'.filter (fun V => ¬ (l : ℤ) ∣ D V) = ∅ := by
  have hyp : twHyp k F g l := ⟨inferInstance, hF, hg, by omega, hlk⟩
  obtain ⟨hfin, hcard⟩ := twS2Count k F ∅ g l hyp hFb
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
