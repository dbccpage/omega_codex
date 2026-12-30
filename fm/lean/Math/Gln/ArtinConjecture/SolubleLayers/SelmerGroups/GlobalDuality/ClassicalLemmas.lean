import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.LevelsWithRealPlaces
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.RelaxedConditions
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GlobalDuality.UnramifiedCocycles
namespace ArtinSoluble.PoitouTate₃
variable {p : ℕ} [Fact p.Prime] {U : Subgroup GQ} {ι M M' A : Type} [Fintype ι] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]

theorem Unram.exists_ker_eps (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∃ N : OpenNormalSubgroup GQ, ∀ g, g ∈ N ↔ PadicInt.toZModPow n (ratCyclotomicCharacter p g : ℤ_[p]) = 1 := by
  have o : IsOpen {x : ℤ_[p] | PadicInt.toZModPow n x = 1} := by
    convert IsUltrametricDist.isOpen_closedBall (1 : ℤ_[p])
      (zpow_ne_zero (-n : ℤ) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℝ) ≠ 0)) using 1
    ext x
    rw [mem_closedBall_iff_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]
    simp [sub_eq_zero]
  let χ := ((PadicInt.toZModPow n).toMonoidHom.comp (Units.coeHom ℤ_[p])).comp (ratCyclotomicCharacter p)
  exact ⟨⟨⟨χ.ker, o.preimage (Units.continuous_val.comp (Cheb.padicCyclotomicCharacter₂ p).continuous)⟩, χ.normal_ker⟩, fun _ => .rfl⟩

theorem IsBrauer.sum_level {inv} (b : IsBrauer p inv) {v : ι → QPlace} (hv : ALevel p U v) (t : IsTorsionKilledByPow p A) {c}
    (z : Z2 (tw (ratCyclotomicCharacter p) A) U c) (l : IsRightInvariantTwoCochainOn U (InertiaOutsidePlaces U v) c) : ∑ i, inv U (v i) A c = 0 := by
  refine b.sum_any hv.isOpen hv.complex t z v hv.inj fun w hw => ((b.loc U hv.isOpen w).eq_zero t (z.mono inf_le_right)).2 ?_
  have hp : w.char ≠ p := fun e => let ⟨i, g, hg, h⟩ := hv.over_p w e; hw i g hg h
  obtain ⟨n, hn⟩ := t
  obtain ⟨φ, h⟩ := Unram.exists_isZhat w hv.isOpen
  refine h.bd2 ?_ (fun a _ j hj => ?_) (pow_ne_zero n (Fact.out : p.Prime).ne_zero) hn (z.mono inf_le_right)
    fun a ha b hb j hj => l a ha.2 b hb.2 j ⟨hj.2, w, hw, hj.1⟩
  · obtain ⟨N, hN⟩ := Unram.exists_ker_eps p n
    exact ⟨N, fun a j hj => AddMonoidHom.ext fun x => by simp only [tw, pmul_eq hn, map_mul, Units.val_mul, (hN j).1 hj, mul_one]⟩
  · rw [tw, map_mul, show ratCyclotomicCharacter p j = 1 from Cheb.padicCyclotomicCharacter_inertia hp hj.1, mul_one, tw]

theorem exists_local_degree (p : ℕ) [Fact p.Prime] (hU : IsOpen (U : Set GQ)) (v : QPlace) :
    ∃ W : Subgroup GQ, IsOpen (W : Set GQ) ∧ (∀ w : QPlace, w.char ≠ p → w.I ≤ W) ∧
      ∃ g ∈ v.D ⊓ U, ∀ k : ℕ, g ^ k ∈ W → p ∣ k := by
  have hp : p.Prime := Fact.out
  have unit (x : ℤ_[p]) (h : PadicInt.toZMod x ≠ 0) : IsUnit x := by
    by_contra k; exact h (PadicInt.ker_toZMod.ge k)
  obtain ⟨g, hg, l, hl, e⟩ : ∃ g ∈ v.D, ∃ l : ℕ, 1 < l ∧ (ratCyclotomicCharacter p g : ℤ_[p]) = l := by
    by_cases h : v.char = p
    · obtain ⟨u, hu⟩ := unit (p + 1 : ℕ) (by simp)
      obtain ⟨g, hg, rfl⟩ := Cheb.padicCyclotomicCharacter_surjOn_inertia h u
      exact ⟨g, v.I_le_D hg, p + 1, Nat.succ_lt_succ hp.pos, hu⟩
    · obtain ⟨f, hf⟩ := v.exists_isFrob
      exact ⟨f⁻¹, inv_mem hf.mem_D, _, v.char_prime.one_lt, by
        rw [map_inv]; exact Units.inv_eq_of_mul_eq_one_right (Cheb.padicCyclotomicCharacter_frobenius h hf)⟩
  obtain ⟨m, m0, hm⟩ := Unram.exists_pow_mem hU g
  obtain ⟨a, ha, h1, ne⟩ : ∃ a ∈ v.D ⊓ U, PadicInt.toZMod (ratCyclotomicCharacter p a : ℤ_[p]) = 1 ∧ (ratCyclotomicCharacter p a : ℤ_[p]) ≠ 1 := by
    refine ⟨(g ^ m) ^ (p - 1), Subgroup.pow_mem _ (Subgroup.mem_inf.2 ⟨pow_mem hg m, hm⟩) _, ?_, ?_⟩
    · rw [map_pow, Units.val_pow_eq_pow_val, map_pow]
      exact ZMod.pow_card_sub_one_eq_one ((Units.isUnit _).map _).ne_zero
    · simp only [map_pow, Units.val_pow_eq_pow_val, e]
      exact_mod_cast (Nat.one_lt_pow (Nat.sub_ne_zero_of_lt hp.one_lt) (Nat.one_lt_pow m0 hl)).ne'
  obtain ⟨n, hn⟩ := not_forall.1 (mt PadicInt.ext_of_toZModPow.1 ne)
  obtain ⟨N, hN⟩ := Unram.exists_ker_eps p n
  refine ⟨N.toSubgroup, N.isOpen, fun w hw j hj => (hN j).2 (by simp [show ratCyclotomicCharacter p j = 1 from Cheb.padicCyclotomicCharacter_inertia hw hj]), a, ha,
    fun k hk => by_contra fun h => hn ?_⟩
  have u := (unit (∑ i ∈ .range k, (ratCyclotomicCharacter p a : ℤ_[p]) ^ i) (by simpa [h1, ZMod.natCast_eq_zero_iff])).map (PadicInt.toZModPow n)
  rw [← sub_eq_zero, ← u.mul_right_eq_zero, ← map_sub, ← map_mul, geom_sum_mul]
  simpa [sub_eq_zero] using (hN _).1 hk

theorem two_of_dual {D : ι → Subgroup GQ} {inv : ι → InvMap GQ} {J : Set GQ} (l : ∀ i, LocalDuality (ratCyclotomicCharacter p) (D i) (inv i))
    (le : ∀ i, D i ≤ U) {ρ ρ'} {B : M →+ M' →+ A} (d : IsDual (ratCyclotomicCharacter p) U ρ ρ' B)
    (h : ∀ z : ι → M', (∀ i, z i ∈ H0 ρ' (D i)) →
      (∀ c, Z2 ρ U c → IsRightInvariantTwoCochainOn U J c → ∑ i, inv i A (fun a b => B (c a b) (z i)) = 0) → ∃ y ∈ H0 ρ' U, ∀ i, z i = y)
    (x : ι → GQ → GQ → M) (hx : ∀ i, Z2 ρ (D i) (x i)) (h0 : ∀ y ∈ H0 ρ' U, ∑ i, inv i A (fun a b => B (x i a b) y) = 0) :
    ∃ c, Z2 ρ U c ∧ IsRightInvariantTwoCochainOn U J c ∧ ∀ i, IsContinuousCoboundary2 ρ (D i) (c - x i) := by
  classical
  have := d.finiteA; have := d.cyclic; have := d.right.finite
  let X : AddSubgroup (ι → M') := .ofSub {z | ∀ i, z i ∈ H0 ρ' (D i)} ⟨0, fun _ _ _ => map_zero _⟩
    fun z hz w hw i a ha => by simp [hz i a ha, hw i a ha]
  let L : AddSubgroup (ι → GQ → GQ → M) := .ofSub {c | ∀ i, Z2 ρ (D i) (c i)} ⟨0, fun _ => .zero⟩
    fun z hz w hw i => (hz i).add (hw i).neg
  let Y : AddSubgroup (GQ → GQ → M) := .ofSub {c | Z2 ρ U c ∧ IsRightInvariantTwoCochainOn U J c} ⟨0, .zero, by simp [IsRightInvariantTwoCochainOn]⟩
    fun z hz w hw => ⟨hz.1.add hw.1.neg, fun a ha b hb j hj => by simp [hz.2 a ha b hb j hj, hw.2 a ha b hb j hj]⟩
  have z2 (c : L) (z : X) (i) := (d.mono (le i)).z2 (z.2 i) (c.2 i)
  obtain ⟨P, hP⟩ : ∃ P : L →+ X →+ A, ∀ c z, P c z = ∑ i, inv i A fun a b => B (c.1 i a b) (z.1 i) := by
    refine ⟨.mk' (fun c => .mk' (fun z => ∑ i, inv i A fun a b => B (c.1 i a b) (z.1 i)) fun z w => ?_)
      fun c e => AddMonoidHom.ext fun z => ?_, fun _ _ => rfl⟩ <;>
      refine (Finset.sum_congr rfl fun i _ => ?_).trans Finset.sum_add_distrib <;>
      rw [← (l i).toIsInv.add d.tors (z2 _ _ i) (z2 _ _ i)] <;> exact congrArg _ (funext₂ fun a b => by simp)
  let r : Y →+ L := .mk' (fun c => ⟨fun _ => c.1, fun i => c.2.1.mono (le i)⟩) fun _ _ => rfl
  obtain ⟨c, hc⟩ := exists_of_ker (P.comp r) (P ⟨x, hx⟩) fun z hz => by
    obtain ⟨y, hy, e⟩ := h z z.2 fun c a b => (hP (r ⟨c, a, b⟩) z).symm.trans (hz _)
    rw [hP]; simpa only [e] using h0 y hy
  refine ⟨c, c.2.1, c.2.2, fun i => (l i).two (d.mono (le i)) ((c.2.1.mono (le i)).sub (hx i)) fun y hy => ?_⟩
  have key (e : L) (he : P e = 0) : (inv i A fun a b => B (e.1 i a b) y) = 0 := by
    have := hP e ⟨Pi.single i y, fun j => by obtain rfl | h := eq_or_ne j i; simpa; simp [h, H0]⟩
    rw [he, Fintype.sum_eq_single i fun j hj => by
      simp only [Pi.single_eq_of_ne hj, map_zero]; exact (l j).toIsInv.zero d.tors] at this
    simpa using this.symm
  exact key (r c - ⟨x, hx⟩) ((P.map_sub _ _).trans (sub_eq_zero.2 hc))

end ArtinSoluble.PoitouTate₃
