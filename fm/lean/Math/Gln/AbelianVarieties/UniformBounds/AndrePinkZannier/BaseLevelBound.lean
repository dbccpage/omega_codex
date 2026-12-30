import Gln.ZilberPink.SiegelEffective.UniformBounds.Main

set_option autoImplicit false
namespace SiegelEffective.U
open SiegelZilberPink

theorem Few0.few (key : KEY) (lv : LevelChangeOfLocus) (par : GenericTupleParameters) (down : FibrePowerRelationDescent) (tre : ConeIdealTreeStatement) (fth : FrameAndPassageToGroup) :
    ∀ g M, 0 < M → lev g ∣ M → IsAdmissibleLevel₃ g M ∧ ∀ δ, FewThetaPointsBound Set.univ g M δ (ack 8 (δ + M)) := by
  intro g M hM hd
  obtain ⟨bM, gM⟩ := lev_big hM hd
  obtain ⟨l0, eq, -⟩ := fth.1 g M 0 hM hd
  have b1 : E 1 M ≤ kap M := (E_le 1 M).trans (ack_le_ack le_rfl (by omega))
  have t := tre g M _ (fun e => ack 6 (e + M + 40)) l0 eq ((bM.E 1).mono b1)
    ((step0 bM (Le.pow (Le.atom le_rfl) (Le.mul Le.num (Le.atom gM)))).trans b1)
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (pink key lv par down fth hM hd)
  refine ⟨l0, fun δ V hV => ?_⟩
  have n : ((fun e => E 1 (ack 6 (e + M + 40)))^[kap M + 2] (δ + kap M + 1)) ^ 2 ≤ ack 8 (δ + M) := by
    have mk : M ≤ kap M := (le_E 1 M).trans b1
    have it : ∀ y, Big y → M ≤ y → ∀ n, A 1 y (5 * n) ((fun e => E 1 (ack 6 (e + M + 40)))^[n] y) := fun y by' my n => by
      induction n with
      | zero => exact A.atom le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact A.E1 by' (A.el by' (Le.add (Le.add (Le.atom ih) (Le.atom (A.atom my))) Le.num)).ack
    have my : M ≤ δ + kap M + 1 := mk.trans ((Nat.le_add_left _ δ).trans (Nat.le_succ _))
    have h1 := A.el (bM.mono my) (Le.pow (Le.atom (it _ (bM.mono my) my (kap M + 2))) (Le.num (a := 2)))
    refine h1.trans ?_
    have bx : Big (δ + M) := bM.mono (Nat.le_add_left _ _)
    have xκ : A 0 (δ + M) 3 (kap M) := (A.el bx (Le.add (Le.atom (A.atom (Nat.le_add_left M δ))) Le.num)).ack
    have h2 : A 0 (δ + M) 5 (δ + kap M + 1 + (5 * (kap M + 2) + 2)) :=
      A.el bx (Le.add (Le.add (Le.add (Le.atom (A.atom (Nat.le_add_right δ M))) (Le.atom xκ)) Le.num)
        (Le.add (Le.mul Le.num (Le.add (Le.atom xκ) Le.num)) Le.num))
    generalize δ + kap M + 1 + (5 * (kap M + 2) + 2) = z at h2 ⊢
    obtain ⟨w, hw⟩ : ∃ w, δ + M = w + 1 + 1 := ⟨δ + M - 2, by have : 65536 ≤ δ + M := bx; omega⟩
    rw [hw] at h2 ⊢
    refine ack_step 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (ack_step 7 ?_)))
    exact le_trans (by omega) (add_lt_ack (7 + 1) w).le
  have n' := (Nat.le_self_pow two_ne_zero _).trans n
  obtain ⟨a, b, c⟩ := t δ V hV
  exact ⟨a, b.trans n', fun W hW x => let ⟨e', P, p1, p2⟩ := c W hW x; ⟨e', P, p1.trans (Nat.cast_le.2 n'), p2⟩⟩

end SiegelEffective.U
