import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bundles.Enlargement

set_option linter.unusedSectionVars false

namespace ArtinSoluble.R.Bundle

variable {R : Type} [CommRing R] {P G : Type} [Group G] {u : R}

structure Shape (B : Subgroup G) (Q : Finset P) (Z : P ⊕ P → G → Prop) : Prop where
  inv : ∀ i g, ∀ b ∈ B, Z i g → Z i (b * g)
  inl : ∀ q ∉ Q, ∀ g, Z (.inl q) g
  inr : ∀ q ∉ Q, ∀ g, ¬ Z (.inr q) g

structure Rigid (W : Bundle u P G) (Q : Finset P) (Z : P ⊕ P → G → Prop) : Prop where
  inj : ∀ m, ∀ w ∈ W.lat Q m, (∀ i g, Z i g → u ^ m ∣ w i g) → ∀ i g, u ^ m ∣ w i g
  supp : ∀ m, ∀ w ∈ W.lat Q m, ∀ i ∉ Q.disjSum Q, ∀ g, u ^ m ∣ w i g

def reached (A : Submodule R (P ⊕ P → G → R)) (Z : P ⊕ P → G → Prop) (T : Submonoid R) :
    Submodule R (P ⊕ P → G → R) where
  carrier := {v | ∃ t ∈ T, ∃ w ∈ A, ∀ i g, Z i g → w i g = t * v i g}
  zero_mem' := ⟨1, one_mem _, 0, zero_mem _, by simp⟩
  add_mem' := fun ⟨s, hs, a, a1, a2⟩ ⟨t, ht, b, b1, b2⟩ => ⟨s * t, mul_mem hs ht, t • a + s • b,
    add_mem (A.smul_mem _ a1) (A.smul_mem _ b1), fun i g h => by simp [a2 i g h, b2 i g h]; ring⟩
  smul_mem' := fun r _ ⟨s, hs, a, a1, a2⟩ => ⟨s, hs, r • a, A.smul_mem _ a1,
    fun i g h => by simp [a2 i g h]; ring⟩

def both (W : Bundle u P G) (Q Q' : Finset P) (m : ℕ) : Submodule R (P ⊕ P → G → R) where
  carrier := {w | w ∈ W.lat Q' m ∧ cut (Q.disjSum Q) w ∈ W.lat Q m}
  zero_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, by rw [cut_add]; exact add_mem a.2 b.2⟩
  smul_mem' r _ a := ⟨Submodule.smul_mem _ r a.1, by rw [cut_smul]; exact Submodule.smul_mem _ r a.2⟩

theorem exists_normalForm (c : R) :
    ∃ nf : R → R, nf 0 = 0 ∧ (∀ a, c ∣ nf a - a) ∧ ∀ a b, c ∣ a - b → nf a = nf b := by
  obtain ⟨s, hs⟩ := (Ideal.Quotient.mk_surjective (I := Ideal.span {c})).hasRightInverse
  refine ⟨fun a => s a - s 0, by simp, fun a => ?_, fun a b h => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_dvd]; simp [hs _]
  · simp only [Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)]

variable {W : Bundle u P G} {B N : Subgroup G} {Q Q' : Finset P} {T : Submonoid R} {m : ℕ}
variable {Z : P ⊕ P → G → Prop} {v w w' : P ⊕ P → G → R}

theorem mem_lat_of_cong (hw : w ∈ W.lat Q m) (h : ∀ i g, u ^ m ∣ w' i g - w i g) : w' ∈ W.lat Q m := by
  choose d hd using h
  convert add_mem hw (W.pow_mem Q m d)
  funext i g; simp [← hd]

theorem Rigid.cong (h : W.Rigid Q Z) (hw : w ∈ W.lat Q m) (hw' : w' ∈ W.lat Q m)
    (e : ∀ i g, Z i g → w i g = w' i g) (i g) : u ^ m ∣ w i g - w' i g :=
  h.inj m _ (sub_mem hw hw') (fun i g z => by simp [e i g z]) i g

theorem Rigid.isFn (h : W.Rigid Q' Z) (hZ : Shape B Q Z) [hn : N.Normal] (hN : N ≤ B) {nf : R → R}
    (n0 : nf 0 = 0) (n2 : ∀ a b, u ^ m ∣ a - b → nf a = nf b) (hw : w ∈ W.lat Q' m)
    (hv : IsFn N (Q'.disjSum Q') v) (e : ∀ i g, Z i g → w i g = v i g) :
    IsFn N (Q'.disjSum Q') (push nf w) := by
  refine IsFn.of_act_eq (N := ⊥) ⟨fun i hi g => (n2 _ 0 (by simpa using h.supp m w hw i hi g)).trans n0,
    by simp⟩ fun n hn => funext₂ fun i g => n2 _ _ (h.cong (W.act_mem _ _ n w hw) hw (fun i g z => ?_) i g)
  rw [act_apply, e i g z, e _ _ (hZ.inv _ _ _ (hN (inv_mem hn)) z)]
  exact congrFun₂ (hv.act_eq hn) i g

theorem Rigid.adjust (h : W.Rigid Q' Z) (hZ : Shape B Q Z) [N.Normal] (hN : N ≤ B) (hw : w ∈ W.lat Q' m)
    (hv : IsFn N (Q'.disjSum Q') v) (e : ∀ i g, Z i g → w i g = v i g) :
    ∃ w' ∈ W.lat Q' m, IsFn N (Q'.disjSum Q') w' ∧ ∀ i g, u ^ m ∣ w i g - v i g → w' i g = v i g := by
  obtain ⟨nf, n0, n1, n2⟩ := exists_normalForm (u ^ m)
  refine ⟨push nf w - push nf v + v, mem_lat_of_cong hw fun i g => ?_,
    ((h.isFn hZ hN n0 n2 hw hv e).sub (hv.push n0)).add hv, fun i g hd => by simp [n2 _ _ hd]⟩
  refine (dvd_sub (n1 (w i g)) (n1 (v i g))).trans (dvd_of_eq ?_)
  simp; ring

theorem act_delta {I : Type} {Q : Finset I} (g : G) (a : Q × G ⧸ N) :
    act g (delta R a) = delta R (a.1, g • a.2) := by
  classical
  funext i h
  simp only [act_apply, delta]
  refine if_congr (and_congr_right fun _ => ?_) rfl rfl
  rw [smul_eq_iff_eq_inv_smul]; rfl

theorem Rigid.splitOn (h : W.Rigid Q' Z) (hZ : Shape B Q Z) [N.Normal] [N.FiniteIndex] (hN : N ≤ B)
    (H : ∀ m, fn R N (Q'.disjSum Q') R ≤ reached (W.lat Q' m) Z T) : W.SplitOn B N Q' T := by
  refine ⟨‹_›, fun m => ?_⟩
  have := Fintype.ofFinite (G ⧸ N)
  obtain ⟨nf, n0, n1, n2⟩ := exists_normalForm (u ^ m)
  obtain ⟨t, ht, H⟩ := common_denom (T := T)
    (C := fun a t => ∃ w ∈ W.lat Q' m, ∀ i g, Z i g → w i g = t * delta R a i g)
    (fun a : (Q'.disjSum Q') × G ⧸ N => H m (isFn_delta a)) fun _ _ r ⟨a, a1, a2⟩ =>
      ⟨r • a, Submodule.smul_mem _ r a1, fun i g z => by simp [a2 i g z, mul_assoc]⟩
  choose κ k1 k2 using H
  have hm : ∀ w : P ⊕ P → G → R, op (fun a => push nf (κ a)) w ∈ W.lat Q' m := fun w =>
    sum_mem fun a _ => by
      rw [tens_eq_smul]; exact Submodule.smul_mem _ _ (mem_lat_of_cong (k1 a) fun _ _ => n1 _)
  refine ⟨t, ht, op fun a => push nf (κ a), fun w => ?_, hm, fun w hw g hg => ?_, fun k hk w h1 h2 => ?_⟩
  · exact (fn R N _ R).sum_mem fun a _ => (h.isFn hZ hN n0 n2 (k1 a) ((isFn_delta a).smul t) (k2 a)).tens _
  · funext i x
    simp only [op_apply, Finset.sum_apply, act_apply, tens_apply, push_apply]
    refine (Fintype.sum_equiv (Equiv.prodCongr (.refl _) (MulAction.toPerm g)) _ _ fun a => ?_).symm
    change _ = nf (κ (a.1, g • a.2) i x) • w a.1 (g⁻¹ * (g • a.2).out)
    congr 1
    · refine n2 _ _ (h.cong (W.act_mem _ _ g _ (k1 a)) (k1 _) (fun i x z => ?_) i x)
      rw [k2 _ i x z, ← act_delta, act_apply, k2 _ _ _ (hZ.inv _ _ _ (inv_mem hg) z)]; rfl
    · rw [← hw.out _ (g⁻¹ * _)]
      congr 2
      exact ((MulAction.Quotient.mk_smul_out N g⁻¹ (g • a.2)).trans (inv_smul_smul _ _)).symm
  · refine h.inj k (op (fun a => push nf (κ a)) w - t • w)
      (sub_mem (W.anti _ hk (hm w)) (Submodule.smul_mem _ _ h1)) fun i g z => ?_
    have e := congrFun₂ (h2.sum_delta (R := R)) i g
    simp only [Pi.sub_apply, Pi.smul_apply, op_apply]
    rw [← e]
    simp only [Finset.sum_apply, tens_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun a _ => ?_
    rw [← mul_assoc, ← k2 a i g z, ← sub_mul]
    exact (pow_dvd_pow u hk).trans ((n1 _).mul_right _)

theorem Rigid.enlargeOn (h : W.Rigid Q Z) (h' : W.Rigid Q' Z) (hZ : Shape B Q Z) (hQ : Q ⊆ Q') [N.Normal]
    (hN : N ≤ B) (hs : W.SplitOn B N Q T) (sat : ∀ m, ∀ t ∈ T, ∀ w, t • w ∈ W.lat Q m → w ∈ W.lat Q m)
    (H' : ∀ m, fn R N (Q'.disjSum Q') R ≤ reached (W.lat Q' m) Z T)
    (H : ∀ m, fn R N (Q.disjSum Q) R ≤ reached (W.both Q Q' m) Z T) : W.EnlargeOn N Q Q' T := by
  have hQ2 := Finset.disjSum_mono hQ hQ
  have cz : ∀ w : P ⊕ P → G → R, (∀ q ∉ Q, ∀ g, w (.inl q) g = 0) →
      ∀ i g, Z i g → cut (Q.disjSum Q) w i g = w i g := fun w hw i g z => by
    by_cases hi : i ∈ Q.disjSum Q
    · exact cut_of_mem hi g
    · rw [cut_of_notMem hi]
      rcases i with q | q
      · exact (hw q (by simpa using hi) g).symm
      · exact (hZ.inr q (by simpa using hi) g z).elim
  refine ⟨hQ, hs.mono bot_le le_rfl, fun m φ hφ => ?_, fun m v v1 v2 => ?_, fun m v v1 v2 v3 => ?_,
    fun m v v1 _ v3 v4 => h'.inj m v v1 fun i g z => ?_⟩
  · have hv : IsFn N (Q'.disjSum Q') (Sum.elim φ φ) :=
      ⟨by rintro (i | i) hi <;> exact hφ.supp i (by simpa using hi), by rintro (i | i) <;> exact hφ.inv i⟩
    obtain ⟨t, ht, w, w1, w2⟩ := H' m hv
    obtain ⟨w', a1, a2, a3⟩ := h'.adjust hZ hN w1 (hv.smul t) w2
    exact ⟨t, ht, w', a1, a2, fun q hq g => a3 _ _ (by simp [w2 _ _ (hZ.inl q hq g)])⟩
  · obtain ⟨t, ht, w, w1, w2⟩ := H m v2
    obtain ⟨w', a1, a2, a3⟩ := h'.adjust hZ hN w1.1 ((v2.mono le_rfl hQ2).smul t) w2
    have s0 : ∀ q ∉ Q, ∀ g, v (.inl q) g = 0 := v2.inl.supp
    refine ⟨t, ht, w', a1, a2, fun q hq g => ?_, funext₂ fun i g => ?_⟩
    · rw [a3 _ _ (by simp [w2 _ _ (hZ.inl q hq g)])]; simp [s0 q hq]
    · by_cases hi : i ∈ Q.disjSum Q
      · rw [cut_of_mem hi]
        refine a3 i g ?_
        rw [← cut_of_mem (v := w) hi]
        exact h.cong w1.2 (Submodule.smul_mem _ t v1) (fun i g z =>
          (cz w (fun q hq g => by simp [w2 _ _ (hZ.inl q hq g), s0 q hq]) i g z).trans (w2 i g z)) i g
      · simp [cut_of_notMem hi, v2.supp i hi]
  · obtain ⟨t, ht, w, w1, w2⟩ := H m (v2.cut (Q := Q.disjSum Q))
    refine sat m t ht _ (mem_lat_of_cong w1.2 fun i g => ?_)
    by_cases hi : i ∈ Q.disjSum Q
    · simpa [cut_of_mem hi] using h'.cong (Submodule.smul_mem _ t v1) w1.1
        (fun i g z => by rw [w2 i g z, cz v v3 i g z]; rfl) i g
    · simp [cut_of_notMem hi]
  · by_cases hi : i ∈ Q.disjSum Q
    · exact v4 i hi g
    · rw [← cz v v3 i g z, cut_of_notMem hi]; exact dvd_zero _

end ArtinSoluble.R.Bundle
