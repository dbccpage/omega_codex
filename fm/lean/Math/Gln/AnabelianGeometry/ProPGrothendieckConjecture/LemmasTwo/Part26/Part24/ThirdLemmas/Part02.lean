import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.ThirdLemmas.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open scoped commutatorElement
theorem q2_of (q1 : Q1) : Q2 := by
  classical
  rintro G _ L _ g α β rfl h ab ge re
  have r : ∀ (x : G) (y : L), ⁅x, y.1⁆ ∈ Subgroup.center G := fun x y => h (Subgroup.commutator_mem_commutator trivial y.2)
  have z : ∀ x ∈ L, ∀ y : L, ⁅x, y.1⁆ = 1 := fun x m y => ab.le (Subgroup.commutator_mem_commutator m y.2)
  obtain ⟨c, hc⟩ : ∃ c : G →* L →* Subgroup.center G, ∀ x y, (c x y).1 = ⁅x, y.1⁆ := ⟨.mk' (fun x => .mk' (fun y => ⟨_, r x y⟩) fun a b => Subtype.ext (q1_r a.1 (r x b)))
    fun a b => MonoidHom.ext fun y => Subtype.ext (q1_l a (r b y)), fun _ _ => rfl⟩
  let Φ : (Fin g → L) × (Fin g → L) →* Subgroup.center G := .mk' (fun k => ∏ i, c (α i) (k.2 i) * (c (β i) (k.1 i))⁻¹) fun a b => by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, mul_inv, mul_mul_mul_comm]
  have hΦ : ∀ k, Φ k = ∏ i, c (α i) (k.2 i) * (c (β i) (k.1 i))⁻¹ := fun _ => rfl
  have on : ⁅(⊤ : Subgroup G), L⁆ ≤ Φ.range.map (Subgroup.center G).subtype := Subgroup.commutator_le.2 fun x m y o => by
    have : ⊤ ≤ Φ.range.comap (c.flip ⟨y, o⟩) := ge ▸ sup_le ((Subgroup.closure_le _).2 (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨(1, Pi.mulSingle i ⟨y, o⟩), by rw [hΦ, Finset.prod_eq_single i (fun j _ n => by simp [n]) (by simp)]; simp⟩
      · exact ⟨(Pi.mulSingle i ⟨y, o⟩⁻¹, 1), by rw [hΦ, Finset.prod_eq_single i (fun j _ n => by simp [n]) (by simp)]; simp only [Pi.mulSingle_eq_same, map_inv]; simp⟩))
      fun u n => ⟨1, (map_one Φ).trans (Subtype.ext ((hc _ _).trans (z u n ⟨y, o⟩)).symm)⟩
    exact ⟨_, this m, hc _ _⟩
  obtain ⟨_, ⟨k, rfl⟩, e⟩ := on (inv_mem re)
  refine ⟨fun i => k.1 i, fun i => k.2 i, fun i => ⟨(k.1 i).2, (k.2 i).2⟩, ?_⟩
  rw [q1 G L g α β _ _ h fun i => ⟨(k.1 i).2, (k.2 i).2⟩, mul_eq_one_iff_inv_eq, ← e]
  show (Subgroup.center G).subtype (∏ i, _) = _
  rw [← List.prod_ofFn, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  rw [z _ (k.1 i).2, mul_one, ← commutatorElement_inv (β i), ← hc, ← hc]
  rfl
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
