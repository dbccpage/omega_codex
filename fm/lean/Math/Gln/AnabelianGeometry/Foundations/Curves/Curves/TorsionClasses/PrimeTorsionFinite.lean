import Gln.AnabelianGeometry.Foundations.Curves.Curves.TorsionClasses.KummerRoots

noncomputable section

namespace PadicSections
namespace K

section
variable {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
  [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]

theorem picTorsionBy_rank_le_two_mul_genus (p : ℕ) [Fact p.Prime] {r : ℕ} (z : Fin r → PicTorsionBy k F p)
    (hz : ∀ a : Fin r → ℕ, ∑ i, a i • z i = 0 → ∀ i, p ∣ a i) :
    r ≤ 2 * AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k F := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hD : ∀ i, ∃ D : B.HDiv k F, (QuotientAddGroup.mk D : B.Pic k F) = z i :=
    fun i => QuotientAddGroup.mk_surjective _
  choose D hD using hD
  have hf : ∀ i, ∃ f : F, f ≠ 0 ∧ B.IsDivOf k F f (p • D i) := by
    intro i
    have h : (p • D i) ∈ B.Prin k F := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, hD i]; exact (z i).2
    exact h
  choose f hf0 hf using hf
  apply AbsoluteGrothendieck.ClassGroupPTorsion.picardClassesAndDivisors_holds p k F r f
  · refine ⟨hf0, fun a ⟨g, hg⟩ => hz a ?_⟩
    have hprod : B.IsDivOf k F (∏ i, f i ^ a i) (∑ i, a i • p • D i) :=
      isDivOf_prod₄ _ _ fun i => isDivOf_pow_of_isDivOf (hf i) (a i)
    have hsum : (∑ i, a i • p • D i) = p • ∑ i, a i • D i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm (a i) p (D i)
    rw [hsum, hg] at hprod
    have hg0 : g ≠ 0 := by
      rintro rfl
      have hne : (∏ i, f i ^ a i) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hf0 i)
      rw [hg, zero_pow hp0] at hne
      exact hne rfl
    have hE : (∑ i, a i • D i) ∈ B.Prin k F := ⟨g, hg0, isDivOf_of_pow_smul hp0 hprod⟩
    apply Subtype.ext
    have hmk : (QuotientAddGroup.mk (∑ i, a i • D i) : B.Pic k F) =
        ∑ i, a i • (z i : B.Pic k F) := by
      rw [← QuotientAddGroup.mk'_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_nsmul, QuotientAddGroup.mk'_apply, hD i]
    rw [AddSubgroup.val_finsetSum]
    simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
    rw [← hmk]
    exact (QuotientAddGroup.eq_zero_iff _).2 hE
  · intro i V
    exact dvd_ord_of_divisor_smul (p : ℤ) (D i) (f i) (by rw [natCast_zsmul]; exact hf i) V

theorem picTorsionBy_prime_finite (p : ℕ) [Fact p.Prime] :
    ((PicTorsionBy k F p : AddSubgroup (B.Pic k F)) : Set (B.Pic k F)).Finite := by
  letI : Module (ZMod p) (PicTorsionBy k F p) := AddCommGroup.zmodModule fun x =>
    Subtype.ext (by rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact x.2)
  have hr : Module.rank (ZMod p) (PicTorsionBy k F p) ≤ (2 * AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k F : ℕ) := by
    apply rank_le
    intro s hs
    let e := s.equivFin
    have hl := hs.comp e.symm e.symm.injective
    apply picTorsionBy_rank_le_two_mul_genus p (fun j => (e.symm j : PicTorsionBy k F p))
    intro a ha j
    have h1 := (Fintype.linearIndependent_iff.1 hl) (fun j => (a j : ZMod p)) (by
      simp only [Function.comp_apply, Nat.cast_smul_eq_nsmul]; exact ha) j
    exact (ZMod.natCast_eq_zero_iff _ _).1 h1
  have hb := Module.Basis.finite_ofVectorSpaceIndex_of_rank_lt_aleph0
    (hr.trans_lt Cardinal.natCast_lt_aleph0)
  have := hb.to_subtype
  have hfin : Module.Finite (ZMod p) (PicTorsionBy k F p) :=
    Module.Finite.of_basis (Module.Basis.ofVectorSpace (ZMod p) (PicTorsionBy k F p))
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite (PicTorsionBy k F p) :=
    Finite.of_equiv _ ((Module.Basis.ofVectorSpace (ZMod p) (PicTorsionBy k F p)).repr.toEquiv.trans
      Finsupp.equivFunOnFinite).symm
  exact Set.finite_coe_iff.1 this

end

end K
end PadicSections

end
