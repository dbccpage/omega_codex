import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.Retraction
namespace ArtinSoluble.R.Local
open DiscreteCohomology
variable {G : Type} [Group G] [TopologicalSpace G] {K D D' : Subgroup G} {R : Type} [CommRing R]
  {V M Q : Type} [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
  {ρV : Representation R K V} {ρM : Representation R K M} {ρQ : Representation R K Q}
  {i : V →ₗ[R] M} {π : M →ₗ[R] Q}

theorem Short.lift_cyclic (S : Short ρV ρM ρQ i π) {p : ℕ} [NeZero p] (hp : ∀ m : M, p • m = 0)
    (hV : TrivialOn ρV D) {ν : K → ZMod (p ^ 2)} (hν : ν ∈ Z1 (triv K (p ^ 2)) D) {t : K} (ht : (t : G) ∈ D)
    (ht1 : ν t = 1) (hker : ∀ g : K, (g : G) ∈ D → ν g = 0 → (g : G) ∈ D') (htp : ((t ^ p : K) : G) ∈ D')
    {x : K → Q} (hx : x ∈ Z1 ρQ D) (hx0 : ∀ g : K, (g : G) ∈ D' → x g = 0) {m : M} (hm : π m = x t)
    (hfix : m ∈ Z0 ρM D') : ∃ y ∈ Z1 ρM D, ∀ g : K, (g : G) ∈ D → π (y g) = x g := by
  have htk : ∀ k, ((t ^ k : K) : G) ∈ D := fun k : ℕ => D.pow_mem ht k
  have hadd : ∀ a b : K, (a : G) ∈ D → (b : G) ∈ D → ν (a * b) = ν a + ν b := hν.2
  have hνk : ∀ k : ℕ, ν (t ^ k) = k := fun k => by
    induction k with
    | zero => simpa using Z1.map_one hν
    | succ k ih => rw [pow_succ t, hadd _ _ (htk k) ht, ih, ht1, Nat.cast_succ]
  have hcongr : ∀ a b : K, (a : G) ∈ D → (b : G) ∈ D → ν a = ν b → ρM a m = ρM b m ∧ x a = x b := by
    intro a b ha hb e
    obtain ⟨d, rfl⟩ := mul_left_surjective a b
    have hd : (d : G) ∈ D := (D.mul_mem_cancel_left ha).1 hb
    have hd' := hker d hd (by simpa [hadd a d ha hd] using e)
    simp [hfix d hd', hx.2 a d ha hd, hx0 d hd']
  let s : ℕ → M := fun k => ∑ j ∈ Finset.range k, ρM (t ^ j) m
  have hs : ∀ k l, s (k + l) = s k + ρM (t ^ k) (s l) := fun k l => by
    simp only [s, Finset.sum_range_add, map_sum, pow_add, map_mul, Module.End.mul_apply]
  have hπ : ∀ k, π (s k) = x (t ^ k) := fun k => by
    induction k with
    | zero => simp [s, Z1.map_one hx]
    | succ k ih => rw [hs, map_add, ih, pow_succ t, hx.2 _ _ (htk k) ht, S.π_comm, ← hm]; simp [s]
  obtain ⟨v, hv⟩ := (S.exact (s p)).1 ((hπ p).trans (hx0 _ htp))
  have hmul : ∀ k, s (k * p) = k • s p := fun k => by
    induction k with
    | zero => simp [s]
    | succ k ih => rw [Nat.succ_mul, hs, ih, succ_nsmul, ← hv, ← S.i_comm, hV _ (htk _)]
  have hper : Function.Periodic s (p ^ 2) := fun k => by rw [hs, sq, hmul, hp, map_zero, add_zero]
  refine ⟨fun g => s (ν g).val, ⟨hν.1.comp₂ hν.1 fun a _ => s a.val, fun a b ha hb => ?_⟩, fun g hg => ?_⟩
  · dsimp only
    rw [hadd a b ha hb, ZMod.val_add, hper.map_mod_nat, hs]
    congr 1
    simp only [s, map_sum, ← Module.End.mul_apply, ← map_mul]
    refine Finset.sum_congr rfl fun j _ => (hcongr (t ^ _ * t ^ j) (a * t ^ j) (D.mul_mem (htk _) (htk _))
      (D.mul_mem ha (htk _)) ?_).1
    rw [hadd _ _ (htk _) (htk _), hadd _ _ ha (htk _), hνk, ZMod.natCast_zmod_val]
  · rw [hπ]; exact (hcongr _ _ (htk _) hg (by rw [hνk, ZMod.natCast_zmod_val])).2

end ArtinSoluble.R.Local
