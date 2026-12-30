import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CommutatorPairing.Statement
import Gln.AnabelianGeometry.Foundations.GroupTheory.FreeTorsionModule.Main

noncomputable section

namespace PadicSections
namespace G
namespace KummerSubcoverDuality

open B V K UnramifiedGaloisCover FrobeniusTraceConstantExtension

private lemma dp_one {M A : Type} [Monoid M] [AddCommGroup A] (f : M → A)
    (hf : ∀ a b, f (a * b) = f a + f b) : f 1 = 0 := by
  have h := hf 1 1
  rw [mul_one] at h
  exact left_eq_add.mp h

private lemma dp_pow {M A : Type} [Monoid M] [AddCommGroup A] (f : M → A)
    (hf : ∀ a b, f (a * b) = f a + f b) (x : M) (m : ℕ) : f (x ^ m) = m • f x := by
  induction m with
  | zero => simp [dp_one f hf]
  | succ m ih => rw [pow_succ, hf, ih, succ_nsmul]

private lemma dp_list {M A : Type} [Monoid M] [AddCommGroup A] (f : M → A)
    (hf : ∀ a b, f (a * b) = f a + f b) (L : List M) : f L.prod = (L.map f).sum := by
  induction L with
  | nil => simp [dp_one f hf]
  | cons x L ih => rw [List.prod_cons, hf, ih, List.map_cons, List.sum_cons]

private lemma dp_ofFn {M A : Type} [Monoid M] [AddCommGroup A] (f : M → A)
    (hf : ∀ a b, f (a * b) = f a + f b) {b : ℕ} (g : Fin b → M) :
    f (List.ofFn g).prod = ∑ i, f (g i) := by
  rw [dp_list f hf, List.map_ofFn, List.sum_ofFn]
  rfl

theorem dual_holds : PicTorsionDualBasis := by
  intro k K F' _ _ _ _ _ _ _ _ hFb hK _ l c hl hc hlk Om _ _ _ ζ kp j rs hT0
  obtain ⟨_, _, hadd, hsurj, hker, _, _, hrs, _⟩ := hT0
  have _ : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨b, ⟨e⟩⟩ := UnramifiedCoverNorm.free_holds k K hFb hK l c hl hc hlk
  let D : Fin b → Pic0Tors k K (l ^ c) := fun i => e.symm (Pi.single i 1)
  let κ : Fin b → (Pic0Tors k K (l ^ c) →+ ZMod (l ^ c)) := fun i =>
    (Pi.evalAddMonoidHom (fun _ => ZMod (l ^ c)) i).comp e.toAddMonoidHom
  choose σ hσ using fun i => hsurj (κ i)
  have hκ : ∀ i x, kp (σ i) x = e x i := fun i x => by rw [hσ i]; rfl
  have hj : Function.Injective j := (j : F' →+* Om).injective
  have hcoord : ∀ x : Pic0Tors k K (l ^ c), x = ∑ i, (kp (σ i) x).val • D i := by
    intro x
    apply e.injective
    rw [map_sum]
    funext i'
    simp only [map_nsmul, D, AddEquiv.apply_symm_apply, hκ, Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, if_true, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hrsm : ∀ ρ ρ', rs (ρ * ρ') = rs ρ * rs ρ' := by
    intro ρ ρ'
    ext x
    apply hj
    rw [← hrs, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hrs, hrs]
  refine ⟨b, D, σ, ?_, hcoord, hrsm, ?_⟩
  · intro i i'
    rw [hκ]
    simp only [D, AddEquiv.apply_symm_apply, Pi.single_apply]
  · intro G _ T hT ρ
    let a : Fin b → ℕ := fun i => (kp ρ (D i)).val
    let ρ' : Om ≃ₐ[K] Om := (List.ofFn fun i => σ i ^ a i).prod
    have hkp' : kp ρ' = ∑ i, a i • kp (σ i) := by
      rw [dp_ofFn kp hadd]
      exact Finset.sum_congr rfl fun i _ => dp_pow kp hadd _ _
    have heq : kp ρ' = kp ρ := by
      ext x
      have h1 := congrArg (kp ρ) (hcoord x)
      rw [h1, hkp', map_sum]
      simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.nsmul_apply, map_nsmul, a,
        nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
    have hinv : kp ρ'⁻¹ = - kp ρ' := by
      have h := hadd ρ'⁻¹ ρ'
      rw [inv_mul_cancel, dp_one kp hadd] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have h0 : kp (ρ'⁻¹ * ρ) = 0 := by rw [hadd, hinv, heq, neg_add_cancel]
    have hfix := (hker _).mp h0
    have hr1 : rs (ρ'⁻¹ * ρ) = 1 := by
      ext x
      apply hj
      rw [← hrs, hfix]
      rfl
    have hr : rs ρ = rs ρ' := by
      rw [← mul_inv_cancel_left ρ' ρ, hrsm, hr1, mul_one]
    have hf : ∀ x y, (T ∘ rs) (x * y) = (T ∘ rs) x + (T ∘ rs) y := by
      intro x y
      simp only [Function.comp_apply, hrsm, hT]
    have h2 := dp_ofFn (T ∘ rs) hf (fun i => σ i ^ a i)
    rw [hr]
    change (T ∘ rs) ρ' = _
    rw [h2]
    exact Finset.sum_congr rfl fun i _ => dp_pow (T ∘ rs) hf _ _

end KummerSubcoverDuality
end G
end PadicSections
