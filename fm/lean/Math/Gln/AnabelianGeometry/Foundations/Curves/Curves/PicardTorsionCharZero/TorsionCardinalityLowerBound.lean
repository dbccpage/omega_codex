import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.IndependentClasses

namespace PadicSections
namespace K

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem RC0LowC_card [CharZero k] [IsAlgClosed k] (h : B.IsFunField k F) (p : ℕ) (hp : p.Prime)
    [Fact p.Prime] {r : ℕ} (f : Fin r → F) (hInd : AbsoluteGrothendieck.ClassGroupPTorsion.Ind p f)
    (hdiv : ∀ (i : Fin r) (w : B.HPlace k F), (p : ℤ) ∣ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord w (f i)) :
    p ^ r ≤ Nat.card (B.Pic0Tors k F p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hd := placesDiscreteOfDegreeOne_of_isFunField V.CBaseT_base h
  choose E hE using fun i => hd.2.1 (f i) (hInd.1 i)
  have hEV : ∀ i (w : B.HPlace k F), (p : ℤ) ∣ E i w := fun i w =>
    (ord_eq_divisor_apply hd (hE i) w) ▸ hdiv i w
  let D : Fin r → B.HDiv k F := fun i => Finsupp.mapRange (fun n : ℤ => n / (p : ℤ)) (by simp) (E i)
  have hpD : ∀ i, p • D i = E i := by
    intro i
    ext w
    rw [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
    exact Int.mul_ediv_cancel' (hEV i w)
  have hdeg : V.PrincipalDivisorDegreeZero₄.{0} := V.principalDegreeZeroOfBaseFacts_holds V.CBaseT_base riemannRoch_algClosed
  have hE0 : ∀ i, E i ∈ B.Prin k F := fun i => ⟨f i, hInd.1 i, hE i⟩
  have hD0 : ∀ i, D i ∈ B.DegreeZeroDivisors k F := by
    intro i
    have h1 := hdeg k F h (E i) (hE0 i)
    rw [← hpD i] at h1
    show D i ∈ (B.degHom k F).ker
    rw [AddMonoidHom.mem_ker]
    have h2 : B.degHom k F (p • D i) = 0 := h1
    rw [map_nsmul, nsmul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast hp.ne_zero)
  let x : Fin r → B.PicardZero k F := fun i => QuotientAddGroup.mk (⟨D i, hD0 i⟩ : B.DegreeZeroDivisors k F)
  have hx : ∀ i, x i ∈ B.Pic0Tors k F p := by
    intro i
    show p • x i = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    show p • D i ∈ B.Prin k F
    rw [hpD i]
    exact hE0 i
  have hK : ∀ a : Fin r → ℕ, ∑ i, a i • x i = 0 → ∀ i, p ∣ a i := by
    intro a ha
    apply RC0LowB_kill h p hp f hInd E D hE hpD a
    have e1 : (∑ i, a i • x i) = QuotientAddGroup.mk' ((B.Prin k F).addSubgroupOf (B.DegreeZeroDivisors k F))
        (∑ i, a i • (⟨D i, hD0 i⟩ : B.DegreeZeroDivisors k F)) := by
      rw [map_sum]; simp only [map_nsmul]; rfl
    rw [e1, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at ha
    have e2 : ((∑ i, a i • (⟨D i, hD0 i⟩ : B.DegreeZeroDivisors k F) : B.DegreeZeroDivisors k F) : B.HDiv k F) =
        ∑ i, a i • D i := by
      show (B.DegreeZeroDivisors k F).subtype (∑ i, a i • (⟨D i, hD0 i⟩ : B.DegreeZeroDivisors k F)) = _
      rw [map_sum]; simp only [map_nsmul]; rfl
    rwa [e2] at ha
  have hmem : ∀ a : Fin r → ZMod p, ∑ i, (a i).val • x i ∈ B.Pic0Tors k F p := fun a =>
    AddSubgroup.sum_mem _ fun i _ => AddSubgroup.nsmul_mem _ (hx i) _
  let g : (Fin r → ZMod p) → B.Pic0Tors k F p := fun a => ⟨∑ i, (a i).val • x i, hmem a⟩
  have hinj : Function.Injective g := by
    intro a b hab
    have hab' : ∑ i, (a i).val • x i = ∑ i, (b i).val • x i := congrArg Subtype.val hab
    have hb : p • ∑ i, (b i).val • x i = 0 := hmem b
    have h0 : ∑ i, ((a i).val + (p - 1) * (b i).val) • x i = 0 := by
      have e3 : ∑ i, ((a i).val + (p - 1) * (b i).val) • x i =
          ∑ i, (a i).val • x i + (p - 1) • ∑ i, (b i).val • x i := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_smul, mul_smul]
      rw [e3, hab']
      calc ∑ i, (b i).val • x i + (p - 1) • ∑ i, (b i).val • x i
          = ((p - 1) + 1) • ∑ i, (b i).val • x i := by rw [succ_nsmul, add_comm]
        _ = p • ∑ i, (b i).val • x i := by rw [Nat.sub_add_cancel hp.one_lt.le]
        _ = 0 := hb
    funext i
    have hz : (((a i).val + (p - 1) * (b i).val : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (hK _ h0 i)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_self, Nat.cast_one] at hz
    linear_combination hz
  have := ClTorA_fin0 h p hp.one_lt.le
  have hc := Nat.card_le_card_of_injective g hinj
  rwa [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at hc

end

end K
end PadicSections
