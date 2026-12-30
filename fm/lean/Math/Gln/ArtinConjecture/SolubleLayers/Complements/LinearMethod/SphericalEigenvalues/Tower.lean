import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Tower
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.BaseChange.Limits
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.PatchedFamilies.SliceLimitForms
open Fam Fam.LimitFormBaseChange Filter
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {π π₁ : ℕ → Z.Form} {K L : LimitField p} {f e : ℕ}

theorem generic_up [IsIso B] [B.Over K.toSubgroup] {S O} (h : IsLim B W K π S O) (r : Purity₂.Reach K.toSubgroup L.toSubgroup)
    (u : IsUp π L.toSubgroup π₁) (hf : ∀ g, g ^ f ∈ L) (gen : Fam.Generic B W K π (f * e)) : Fam.Generic B W L π₁ e := fun v hv => by
  have k : Keeps (cen B K π) f L.toSubgroup := fun w _ g _ _ => ⟨1, one_mem _, map_one _, L.toSubgroup.mul_mem (one_mem _) (hf g)⟩
  obtain ⟨d, α, deg, t, ne, q⟩ := gen v hv
  obtain ⟨n, ⟨c, ef⟩, pw⟩ : ∃ n, n ∣ f ∧ ∀ᶠ m in NatHyperfilter, n ≠ 0 ∧ Z.RootsPow n ((π m).H B.ι (v m)) ((π₁ m).H B.ι (v m)) ∧
      ((π m).H B.ι (v m)).coeff 0 = 1 ∧ ((π m).H B.ι (v m)).natDegree = d := by
    refine ⟨_, Lim.deg_dvd k r.le hv, ?_⟩
    filter_upwards [h.field.resDeg v, u.field.resDeg v, u.rootsPow h r (of_mul gen) k hv, u.bc, h.basic, deg] with m a b c x y z
    rw [← a, ← b]; exact ⟨x.deg_ne_zero _, c, y.coeff_zero _, z⟩
  refine ⟨d, (α · ^ n), pw.mono fun m ⟨a, b, c, e⟩ => (Lim.deg_eq b c a).trans e, ?_, fun i j x l y => ne x (l * c) ?_,
    q.imp_right (And.imp_right fun ⟨g, i, n⟩ => ⟨⟨_, hf g⟩, pow_mem i f, ?_⟩)⟩
  · have := Lim.tendsto (a := Finset.univ.val.map fun j => (α j).1) pw.exists.choose_spec.1 (pw.mono fun _ => And.right)
    simp only [Z.ofRoots, Multiset.map_map] at this
    exact this t
  · rw [ef, mul_right_comm]
    simpa [pow_mul, zpow_mul, mul_pow] using congrArg (· ^ c) y
  · rw [pow_mul, ← map_pow] at n
    rw [u.cen_eq h r]; exact n

variable {D : Setting p} [IsIso D.B] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] (X : Z.Family D.B.toZ D.K Λ)

theorem exists_tower (base : IsLayer X X) (up : ∀ L, Z.Reached D.toR L → ∃ Y, IsLayer (L := L) X Y)
    (lims : ∃ d ∈ nonZeroDivisors Λ, ∀ x ∈ X.pts, x d ≠ 0 → ∃ y : Pt p Λ, y.x = x ∧ IsLim D.B D.basic D.K (X.π x) D.pR y.C)
    (gen : ∀ f > 0, ∃ d ∈ nonZeroDivisors Λ, ∀ x ∈ X.pts, x d ≠ 0 → Fam.Generic D.B D.basic D.K (X.π x) f) :
    ∃ T : Tower D Λ, T.fam _ (Z.reached_K _) = X := by
  have k (L) (h : Z.Reached D.toR L) : ∃ Y, IsLayer (L := L) X Y ∧ Y.pts ⊆ X.pts ∧ (L = D.K → HEq Y X) := by
    by_cases e : L = D.K
    · subst e; exact ⟨X, base, subset_rfl, fun _ => .rfl⟩
    · exact (up L h).imp fun _ h => ⟨h, h.sub, fun k => (e k).elim⟩
  choose Y hY sub eK using k
  have eK := eq_of_heq (eK _ (Z.reached_K _) rfl)
  obtain ⟨a, ha, lims⟩ := lims
  refine ⟨⟨Y, fun L h => (hY L h).rank, fun L h => (hY L h).level, fun L h => eK.symm ▸ (hY L h).bc, fun L h => eK.symm ▸ (hY L h).roots,
    fun L h => (hY L h).polarised, fun L h => ?_, fun L h => (hY L h).interpolates ?_, fun L h e he => ?_⟩, eK⟩ <;> obtain ⟨d, hd, bc⟩ := (hY L h).bc
  · refine ⟨_, mul_mem ha hd, fun x hx n => ?_⟩
    rw [map_mul, mul_ne_zero_iff] at n
    obtain ⟨y, e, l⟩ := lims x (sub L h hx) n.1
    exact ⟨y, e, (hY L h).level ▸ IsUp.isLim l (reach h.1) ⟨(Y L h).field x hx, (bc x (sub L h hx) n.2).2⟩⟩
  · obtain ⟨x, hx, n⟩ : ∃ x ∈ X.pts, x a ≠ 0 ∧ x d ≠ 0 := by simpa using mt (X.dense _) (nonZeroDivisors.ne_zero (mul_mem ha hd))
    obtain ⟨y, -, l⟩ := lims x hx n.1
    obtain ⟨m, bc⟩ := bc x hx n.2
    exact ⟨x, m, (IsUp.isLim l (reach h.1) ⟨(Y L h).field x m, bc⟩).basic.mono fun _ b => b.wt⟩
  · obtain ⟨b, hb, gen⟩ := gen _ (Nat.mul_pos (Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := L.toSubgroup.normalCore))) he)
    refine ⟨_, mul_mem (mul_mem ha hd) hb, fun x hx n => ?_⟩
    simp only [map_mul, mul_ne_zero_iff] at n
    obtain ⟨y, -, l⟩ := lims x (sub L h hx) n.1.1
    exact generic_up l (reach h.1) ⟨(Y L h).field x hx, (bc x (sub L h hx) n.1.2).2⟩
      (fun g => Subgroup.normalCore_le _ (Subgroup.pow_index_mem _ g)) (gen x (sub L h hx) n.2)

end ArtinSoluble.L.PatchedFamilies.SliceLimitForms
