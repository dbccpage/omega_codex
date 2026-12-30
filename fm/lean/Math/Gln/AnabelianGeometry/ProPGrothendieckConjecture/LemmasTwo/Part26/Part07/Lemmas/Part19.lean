import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open Filter Topology
theorem tw_cop {A : Type} [Group A] {H : Subgroup A} {x : A} {a b : ℕ} (h : a.Coprime b) (ha : x ^ a ∈ H) (hb : x ^ b ∈ H) : x ∈ H := by
  have e := Nat.gcd_eq_gcd_ab a b
  rw [h] at e
  have : x = (x ^ a) ^ (a.gcdA b) * (x ^ b) ^ (a.gcdB b) := by rw [← zpow_natCast x a, ← zpow_natCast x b, ← zpow_mul, ← zpow_mul, ← zpow_add, ← e]; simp
  rw [this]
  exact H.mul_mem (H.zpow_mem ha _) (H.zpow_mem hb _)
section
variable {P : Type} [Group P] [TopologicalSpace P] {U : Subgroup P} {q : ℕ}
theorem tw_pro {r : ℕ} (hq : q.Prime) (hr : r.Prime) (ne : q ≠ r) {Q : Subgroup U} (h : IsOpenNormalOfPrimePowerIndex q Q) {x : U} (t : Tendsto (fun k => x ^ r ^ k) atTop (𝓝 1)) : x ∈ Q := by
  obtain ⟨o, n, e, i⟩ := h
  obtain ⟨k, hk⟩ := (t.eventually (o.mem_nhds Q.one_mem)).exists
  exact tw_cop (Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hr).2 ne)) (i ▸ Q.pow_index_mem x) hk
variable (q) in
def tw_Q (W : Subgroup U) (S : Set U) : Subgroup U := sInf {L | IsOpenNormalOfPrimePowerIndex q L ∧ W ≤ L ∧ S ⊆ L}
variable {W L : Subgroup U} {S : Set U}
theorem tw_le (h : IsOpenNormalOfPrimePowerIndex q L) (w : W ≤ L) (s : S ⊆ L) : tw_Q q W S ≤ L := sInf_le ⟨h, w, s⟩
theorem tw_sub : S ⊆ tw_Q q W S := fun _ m => Subgroup.mem_sInf.2 fun _ h => h.2.2 m
theorem tw_st [Fact q.Prime] (κ : U →* U) (c : Continuous κ) (w : ∀ d ∈ W, κ d ∈ W) (s : ∀ d ∈ S, κ d ∈ S) : ∀ d ∈ tw_Q q W S, κ d ∈ tw_Q q W S := fun _ m =>
  Subgroup.mem_sInf.2 fun L h => Subgroup.mem_sInf.1 m (L.comap κ) ⟨M.mk_lq κ c h.1, fun y a => h.2.1 (w y a), fun y a => h.2.2 (s y a)⟩
theorem tw_lq [IsTopologicalGroup P] (hq : q.Prime) (o : IsOpen (W : Set U)) (f : W.index ≠ 0) : IsOpenNormalOfPrimePowerIndex q (tw_Q q W S) := by
  have le : W ≤ tw_Q q W S := le_sInf fun L h => h.2.1
  have nm : (tw_Q q W S).Normal := ⟨fun y m g => Subgroup.mem_sInf.2 fun L h => h.1.2.1.conj_mem y (Subgroup.mem_sInf.1 m L h) g⟩
  have i0 : (tw_Q q W S).FiniteIndex := ⟨fun z => f (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le le))⟩
  have := Fact.mk hq
  refine ⟨Subgroup.isOpen_mono le o, nm, IsPGroup.iff_card.1 fun g => ?_⟩
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
  refine ⟨W.index, (QuotientGroup.eq_one_iff (u ^ q ^ W.index)).2 (Subgroup.mem_sInf.2 fun L h => ?_)⟩
  obtain ⟨-, n, e, i⟩ := h.1
  have d : q ^ e ∣ W.index := i ▸ Subgroup.index_dvd_of_le h.2.1
  have : e ≤ W.index := (Nat.lt_pow_self hq.one_lt).le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero f) d)
  obtain ⟨c, hc⟩ := pow_dvd_pow q this
  rw [hc, pow_mul, ← i]
  exact L.pow_mem (L.pow_index_mem u) c
end
variable {q : ℕ} [hq : Fact q.Prime] {G : Type} [Group G] [Finite G]
theorem tw_fr (g : IsPGroup q G) (c : MulAut G) (h : ∀ (f : G →* Multiplicative (ZMod q)) y, f (c y) = f y) : ∃ a, orderOf c = q ^ a := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos c).ne' fun {r} r1 r2 => by_contra fun ne => ?_⟩
  have := Fact.mk r1
  have o := orderOf_pow_orderOf_div (orderOf_pos c).ne' r2
  generalize orderOf c / r = n at o
  obtain ⟨f, f1, f2⟩ := SO.C.exists_surjective_zmod_le_ker_of_isPGroup g (H := (c ^ n).toMonoidHom.eqLocus (.id _)) fun t => r1.ne_one (o.symm.trans (orderOf_eq_one_iff.2 (MulEquiv.ext fun y => t.ge (Subgroup.mem_top y))))
  have i : ∀ (m : ℕ) y, f ((c ^ m) y) = f y := fun m => m.rec (fun _ => rfl) fun m k y => by rw [pow_succ]; exact (k (c y)).trans (h f y)
  obtain ⟨y, hy⟩ := f1 (.ofAdd 1)
  let σ : Function.End f.ker := fun z => ⟨y⁻¹ * (c ^ n) (y * z), by simp [MonoidHom.mem_ker, i, show f z = 1 from z.2]⟩
  have w : ∀ (j : ℕ) z, ((σ ^ j) z).1 = y⁻¹ * ((c ^ n) ^ j) (y * z) := fun j => j.rec (by simp [Function.End.one_def]) fun j k z => by rw [pow_succ, pow_succ]; exact (k _).trans (by simp [σ])
  classical
  have := Fintype.ofFinite f.ker
  have u := Equiv.Perm.card_fixedPoints_modEq (f := σ) (p := r) (n := 1) (funext fun z => Subtype.ext (by rw [w, pow_one, ← o, pow_orderOf_eq_one]; simp [Function.End.one_def]))
  obtain ⟨a, t⟩ := IsPGroup.iff_card.1 (g.to_subgroup f.ker)
  obtain ⟨z, m⟩ : Nonempty (Function.fixedPoints σ) := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun k => ne ((Nat.prime_dvd_prime_iff_eq r1 hq.1).1 (r1.dvd_of_dvd_pow (n := a) (by rw [← t, Nat.card_eq_fintype_card]; exact Nat.modEq_zero_iff_dvd.1 (k ▸ u)))))
  have := f2 (show y * z ∈ _ from inv_mul_eq_iff_eq_mul.1 (congrArg Subtype.val m))
  rw [MonoidHom.mem_ker, map_mul, hy, show f z = 1 from z.2, mul_one] at this
  exact one_ne_zero (α := ZMod q) this
theorem tw_out (g : IsPGroup q G) (c : MulAut G) (h : ∀ (f : G →* Multiplicative (ZMod q)) y, f (c y) = f y) {m : ℕ} (nm : c ^ m ∉ (MulAut.conj : G →* MulAut G).range) {i : ℕ}
    (hi : c ^ i ∈ (MulAut.conj : G →* MulAut G).range) {j : ℕ} (d : q ^ j ∣ q * m) : q ^ j ∣ i := by
  have nr : (MulAut.conj : G →* MulAut G).range.Normal := ⟨by rintro _ ⟨y, rfl⟩ φ; exact ⟨φ y, MulEquiv.ext fun x => by simp⟩⟩
  obtain ⟨a, ha⟩ := tw_fr g c h
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hq.out).1 (ha ▸ orderOf_map_dvd (QuotientGroup.mk' (MulAut.conj : G →* MulAut G).range) c)
  have e : ∀ k : ℕ, c ^ k ∈ (MulAut.conj : G →* MulAut G).range ↔ q ^ b ∣ k := fun k => by
    rw [← hb, orderOf_dvd_iff_pow_eq_one, ← map_pow]; exact (QuotientGroup.eq_one_iff _).symm
  rw [e] at nm hi
  refine (pow_dvd_pow q (not_lt.1 fun lt => ?_)).trans hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [pow_succ'] at d
  exact nm ((pow_dvd_pow q (by omega)).trans (Nat.dvd_of_mul_dvd_mul_left hq.out.pos d))
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
