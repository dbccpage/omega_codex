import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bundles.Splitting

set_option linter.unusedSectionVars false

namespace ArtinSoluble.R.Bundle

variable {R : Type} [CommRing R] {S : Type} [Semiring S] {P G : Type} [Group G] {u : R}
variable {M M' : Type} [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']
variable {W W' : Bundle u P G} {N N' : Subgroup G} {Q Q' Q'' : Finset P} {T T' T'' : Submonoid R} {m m' : ℕ}
variable {v v' : P ⊕ P → G → M}

theorem common_denom {ι : Type} [Finite ι] {C : ι → R → Prop} (h : ∀ a, ∃ t ∈ T, C a t)
    (hC : ∀ a t r, C a t → C a (r * t)) : ∃ t ∈ T, ∀ a, C a t := by
  classical
  have := Fintype.ofFinite ι
  choose t ht H using h
  exact ⟨∏ a, t a, prod_mem fun a _ => ht a, fun a => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]; exact hC _ _ _ (H a)⟩

namespace EnlargeOn

theorem mono (h : W.EnlargeOn N Q Q' T) (hT : T ≤ T') : W.EnlargeOn N Q Q' T' :=
  ⟨h.subset, h.split.mono le_rfl hT, fun m φ hφ => (h.onto m φ hφ).imp fun _ x => ⟨hT x.1, x.2⟩,
    fun m w a b => (h.lift m w a b).imp fun _ x => ⟨hT x.1, x.2⟩, h.cut_mem, h.inj⟩

theorem of_local (y₀ : Ideal R) [y₀.IsPrime] (hu : u ∈ y₀) (hT : T ≤ y₀.primeCompl)
    (h : ∀ (y : Ideal R) [y.IsPrime], u ∈ y → T ≤ y.primeCompl → W.EnlargeOn N Q Q' y.primeCompl) :
    W.EnlargeOn N Q Q' T := by
  have h0 := h y₀ hu hT
  have := h0.split.finiteIndex
  have hQ := Finset.disjSum_mono h0.subset h0.subset
  refine ⟨h0.subset, .of_local fun y _ a b => (h y a b).split, fun m φ hφ => ?_, fun m w hw hf => ?_,
    h0.cut_mem, h0.inj⟩
  · let J : Ideal R :=
      { carrier := {t | ∃ w ∈ W.lat Q' m, IsFn N (Q'.disjSum Q') w ∧ ∀ q ∉ Q, ∀ g, w (.inl q) g = t * φ q g}
        zero_mem' := ⟨0, zero_mem _, .zero, by simp⟩
        add_mem' := fun ⟨a, a1, a2, a3⟩ ⟨b, b1, b2, b3⟩ =>
          ⟨a + b, add_mem a1 b1, a2.add b2, fun q hq g => by simp [a3 q hq, b3 q hq, add_mul]⟩
        smul_mem' := fun r _ ⟨a, a1, a2, a3⟩ =>
          ⟨r • a, Submodule.smul_mem _ r a1, a2.smul r, fun q hq g => by simp [a3 q hq, mul_assoc]⟩ }
    refine exists_mem_of_local (u := u) (m := m) J ⟨u ^ m • Sum.elim φ φ, W.pow_mem _ _ _,
      IsFn.smul ⟨?_, ?_⟩ _, by simp⟩ fun y _ a b => (h y a b).onto m φ hφ
    · rintro (i | i) hi <;> exact hφ.supp i (by simpa using hi)
    · rintro (i | i) <;> exact hφ.inv i
  · let J : Ideal R :=
      { carrier := {t | ∃ w' ∈ W.lat Q' m, IsFn N (Q'.disjSum Q') w' ∧ (∀ q ∉ Q, ∀ g, w' (.inl q) g = 0) ∧
          cut (Q.disjSum Q) w' = t • w}
        zero_mem' := ⟨0, zero_mem _, .zero, by simp, by simp⟩
        add_mem' := fun ⟨a, a1, a2, a3, a4⟩ ⟨b, b1, b2, b3, b4⟩ =>
          ⟨a + b, add_mem a1 b1, a2.add b2, fun q hq g => by simp [a3 q hq, b3 q hq], by
            rw [cut_add, a4, b4, add_smul]⟩
        smul_mem' := fun r _ ⟨a, a1, a2, a3, a4⟩ =>
          ⟨r • a, Submodule.smul_mem _ r a1, a2.smul r, fun q hq g => by simp [a3 q hq], by
            rw [cut_smul, a4, smul_assoc]⟩ }
    exact exists_mem_of_local (u := u) (m := m) J ⟨u ^ m • w, W.pow_mem _ _ _,
      (hf.smul _).mono le_rfl hQ, (hf.smul (u ^ m)).inl.supp, (hf.smul _).cut_eq⟩
      fun y _ a b => (h y a b).lift m w hw hf

variable (h : W.EnlargeOn N Q Q' T) (hM : Lives u m T M)
include h hM

theorem exists_s {φ : P → G → M} (hφ : IsFn N Q' φ) :
    ∃ v, W.Mem N Q' v ∧ ∀ q ∉ Q, ∀ g, v (.inl q) g = φ q g := by
  have := h.split.finiteIndex
  refine hφ.induction R (C := fun φ => ∃ v, W.Mem N Q' v ∧ ∀ q ∉ Q, ∀ g, v (.inl q) g = φ q g)
    ⟨0, .zero, by simp⟩ (fun _ _ ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ =>
      ⟨a + b, a1.add b1, fun q hq g => by simp [a2 q hq, b2 q hq]⟩) fun φ x hφ => ?_
  obtain ⟨t, ht, w, h1, h2, h3⟩ := h.onto m φ hφ
  exact ⟨tens w (hM.div ht x), .tens h1 h2 (hM.kill _), fun q hq g => by
    simp [h3 q hq, mul_comm t, mul_smul]⟩

theorem exists_lift (hv : W.Mem N Q v) :
    ∃ v', W.Mem N Q' v' ∧ (∀ q ∉ Q, ∀ g, v' (.inl q) g = 0) ∧ cut (Q.disjSum Q) v' = v := by
  induction hv with
  | zero => exact ⟨0, .zero, by simp, by simp⟩
  | add _ _ ha hb =>
    obtain ⟨a, a1, a2, rfl⟩ := ha
    obtain ⟨b, b1, b2, rfl⟩ := hb
    exact ⟨a + b, a1.add b1, fun q hq g => by simp [a2 q hq, b2 q hq], cut_add⟩
  | @tens k w x h1 h2 h3 =>
    obtain ⟨t, ht, w', a1, a2, a3, a4⟩ := h.lift k w h1 h2
    refine ⟨tens w' (hM.div ht x), .tens a1 a2 (by rw [← map_smul, h3, map_zero]),
      fun q hq g => by simp [a3 q hq], ?_⟩
    rw [cut_tens, a4]; funext i g; simp [mul_comm t, mul_smul]

theorem ker_induction {C : (P ⊕ P → G → M) → Prop} (hv : W.Mem N Q' v)
    (hs : ∀ q ∉ Q, ∀ g, v (.inl q) g = 0) (h0 : C 0) (ha : ∀ a b, C a → C b → C (a + b))
    (hC : ∀ k ≤ m, ∀ w ∈ W.lat Q' k, IsFn N (Q'.disjSum Q') w → (∀ q ∉ Q, ∀ g, w (.inl q) g = 0) →
      ∀ x : M, u ^ k • x = 0 → C (tens w x)) : C v := by
  classical
  have := h.split.finiteIndex
  have := Fintype.ofFinite (G ⧸ N)
  obtain ⟨t, ht, H⟩ := common_denom (fun a : (Q' \ Q : Finset P) × G ⧸ N =>
    h.onto m (delta R a) ((isFn_delta a).mono le_rfl Finset.sdiff_subset)) fun _ _ r ⟨a, a1, a2, a3⟩ =>
      ⟨r • a, Submodule.smul_mem _ r a1, a2.smul r, fun q hq g => by simp [a3 q hq, mul_assoc]⟩
  choose κ k1 k2 k3 using H
  have key : ∀ v : P ⊕ P → G → M, W.Mem N Q' v → C (t • v - op κ (v ∘ Sum.inl)) := by
    intro v hv
    induction hv with
    | zero => simpa using h0
    | add _ _ a b => convert ha _ _ a b using 1; rw [Pi.add_comp, map_add, smul_add]; abel
    | @tens k w x h1 h2 h3 =>
      have hx : u ^ min k m • x = 0 := by rcases min_choice k m with h | h <;> simp [h, h3, hM.kill]
      convert hC _ (min_le_right k m) (t • w - op κ (w ∘ Sum.inl)) ?_ ?_ ?_ x hx using 1
      · change _ - op κ (tens (w ∘ Sum.inl) x) = _
        rw [op_tens]; funext i g; simp [sub_smul, mul_smul]
      · refine sub_mem (W.anti _ (min_le_left k m) (Submodule.smul_mem _ _ h1))
          (W.anti _ (min_le_right k m) (sum_mem fun a _ => ?_))
        rw [tens_eq_smul]; exact Submodule.smul_mem _ _ (k1 a)
      · exact (h2.smul t).sub ((fn R N _ R).sum_mem fun a _ => (k2 a).tens _)
      · intro q hq g
        have e := congrFun₂ ((h2.inl.cut (Q := Q' \ Q)).sum_delta (R := R)) q g
        have e' : cut (Q' \ Q) (w ∘ Sum.inl) q g = w (.inl q) g := by
          by_cases hq' : q ∈ Q'
          · exact cut_of_mem (Finset.mem_sdiff.2 ⟨hq', hq⟩) g
          · rw [cut_of_notMem (by simp [hq'])]; exact (h2.inl.supp q hq' g).symm
        simp only [Finset.sum_apply, tens_apply, cut_of_mem (Finset.coe_mem _), e'] at e
        simp [op_apply, k3 _ q hq, ← e, Finset.mul_sum, mul_assoc]
  convert key _ (hv.push (hM.div ht)) using 1
  funext i g
  simp [op_apply, fun a : (Q' \ Q : Finset P) => hs a (Finset.mem_sdiff.1 a.2).2]

theorem mem_cut (hv : W.Mem N Q' v) (hs : ∀ q ∉ Q, ∀ g, v (.inl q) g = 0) :
    W.Mem N Q (cut (Q.disjSum Q) v) :=
  h.ker_induction hM (C := fun v => W.Mem N Q (cut (Q.disjSum Q) v)) hv hs (by simpa using .zero)
    (fun a b ha hb => by rw [cut_add]; exact ha.add hb) fun k _ w h1 h2 h3 x hx => by
      rw [cut_tens]; exact .tens (h.cut_mem k w h1 h2 h3) h2.cut hx

theorem eq_zero (hv : W.Mem N Q' v) (hs : ∀ q ∉ Q, ∀ g, v (.inl q) g = 0)
    (hc : cut (Q.disjSum Q) v = 0) : v = 0 := by
  have := h.split.finiteIndex
  have := Fintype.ofFinite (G ⧸ N)
  obtain ⟨t, ht, E, hE⟩ := h.split.out m
  obtain ⟨t', ht', H⟩ := common_denom (fun a : (Q.disjSum Q) × G ⧸ N =>
    h.lift m (E (delta R a)) (hE.mem _) (hE.isFn _)) fun _ _ r ⟨a, a1, a2, a3, a4⟩ =>
      ⟨r • a, Submodule.smul_mem _ r a1, a2.smul r, fun q hq g => by simp [a3 q hq], by
        rw [cut_smul, a4, mul_smul]⟩
  choose κ k1 k2 k3 k4 using H
  have key : op κ (cut (Q.disjSum Q) v) = (t' * t) • v := by
    refine h.ker_induction hM (C := fun v => op κ (cut (Q.disjSum Q) v) = (t' * t) • v) hv hs (by simp)
      (fun a b ha hb => by rw [cut_add, map_add, ha, hb, smul_add]) fun k hk w h1 h2 h3 x hx => ?_
    have := h.inj k (op κ (cut (Q.disjSum Q) w) - (t' * t) • w)
      (sub_mem (W.anti _ hk (sum_mem fun a _ => by rw [tens_eq_smul]; exact Submodule.smul_mem _ _ (k1 a)))
        (Submodule.smul_mem _ _ h1))
      (IsFn.sub ((fn R N _ R).sum_mem fun a _ => (k2 a).tens _) (h2.smul _))
      (fun q hq g => by simp [op_apply, k3 _ q hq, h3 q hq]) fun i hi g => by
        refine ((hE.fix k hk _ (h.cut_mem k w h1 h2 h3) h2.cut i g).mul_left t').trans (dvd_of_eq ?_)
        have e : ∀ a, κ a i g = t' * E (delta R a) i g := fun a => by
          simpa [cut_of_mem hi] using congrFun₂ (k4 a) i g
        rw [← op_delta E (h2.cut (Q := Q.disjSum Q))]
        simp [op_apply, e, mul_sub, Finset.mul_sum, mul_assoc, cut_of_mem hi]
    rw [cut_tens, op_tens]
    funext i g
    simpa [mul_smul] using smul_eq_of_dvd (this i g) hx
  rw [hc, map_zero] at key
  funext i g
  exact (hM.bij _ (mul_mem ht' ht)).1 (by simpa using (congrFun₂ key i g).symm)

end EnlargeOn

noncomputable def extend (W : Bundle u P G) (N : Subgroup G) (Q Q' : Finset P) (v : P ⊕ P → G → M) :
    P ⊕ P → G → M :=
  Classical.epsilon fun v' => W.Mem N Q' v' ∧ (∀ q ∉ Q, ∀ g, v' (.inl q) g = 0) ∧ cut (Q.disjSum Q) v' = v

namespace EnlargeOn

variable (h : W.EnlargeOn N Q Q' T) (hM : Lives u m T M)
include h hM

theorem extend_mem (hv : W.Mem N Q v) : W.Mem N Q' (W.extend N Q Q' v) :=
  (Classical.epsilon_spec (h.exists_lift hM hv)).1

theorem extend_off (hv : W.Mem N Q v) : ∀ q ∉ Q, ∀ g, W.extend N Q Q' v (.inl q) g = 0 :=
  (Classical.epsilon_spec (h.exists_lift hM hv)).2.1

theorem cut_extend (hv : W.Mem N Q v) : cut (Q.disjSum Q) (W.extend N Q Q' v) = v :=
  (Classical.epsilon_spec (h.exists_lift hM hv)).2.2

theorem extend_inl (hv : W.Mem N Q v) (q g) : W.extend N Q Q' v (.inl q) g = v (.inl q) g := by
  by_cases hq : q ∈ Q
  · rw [← cut_of_mem (v := W.extend N Q Q' v) (Q := Q.disjSum Q) (by simpa), h.cut_extend hM hv]
  · rw [h.extend_off hM hv q hq]; exact (hv.isFn.inl.supp q hq g).symm

theorem extend_eq (hv : W.Mem N Q' v') (hs : ∀ q ∉ Q, ∀ g, v' (.inl q) g = 0)
    (hc : cut (Q.disjSum Q) v' = v) : W.extend N Q Q' v = v' := by
  have H : W.Mem N Q v := hc ▸ h.mem_cut hM hv hs
  exact sub_eq_zero.1 (h.eq_zero hM ((h.extend_mem hM H).sub hv)
    (fun q hq g => by simp [hs q hq, h.extend_off hM H q hq]) (by
      rw [cut_sub, h.cut_extend hM H, hc, sub_self]))

theorem extend_add (hv : W.Mem N Q v) (hv' : W.Mem N Q v') :
    W.extend N Q Q' (v + v') = W.extend N Q Q' v + W.extend N Q Q' v' :=
  h.extend_eq hM ((h.extend_mem hM hv).add (h.extend_mem hM hv'))
    (fun q hq g => by simp [h.extend_off hM hv q hq, h.extend_off hM hv' q hq])
    (by rw [cut_add, h.cut_extend hM hv, h.cut_extend hM hv'])

theorem extend_act (hv : W.Mem N Q v) (g : G) : W.extend N Q Q' (act g v) = act g (W.extend N Q Q' v) :=
  h.extend_eq hM ((h.extend_mem hM hv).act g) (fun q hq _ => h.extend_off hM hv q hq _)
    (by rw [cut_act, h.cut_extend hM hv])

theorem extend_push (h' : W'.EnlargeOn N' Q Q' T') (hM' : Lives u m' T' M') (hW : W ≤ W') (hN : N' ≤ N)
    (φ : M →ₗ[R] M') (hv : W.Mem N Q v) : W'.extend N' Q Q' (push φ v) = push φ (W.extend N Q Q' v) :=
  h'.extend_eq hM' (((h.extend_mem hM hv).push φ).mono hW hN)
    (fun q hq _ => by simp [h.extend_off hM hv q hq]) (by rw [cut_push φ.map_zero, h.cut_extend hM hv])

theorem extend_extend (h' : W.EnlargeOn N Q' Q'' T) (h'' : W.EnlargeOn N Q Q'' T) (hv : W.Mem N Q v) :
    W.extend N Q' Q'' (W.extend N Q Q' v) = W.extend N Q Q'' v := by
  have H := h.extend_mem hM hv
  refine (h''.extend_eq hM (h'.extend_mem hM H)
    (fun q hq g => by rw [h'.extend_inl hM H, h.extend_off hM hv q hq]) ?_).symm
  rw [← cut_cut (Finset.disjSum_mono h.subset h.subset), h'.cut_extend hM H, h.cut_extend hM hv]

@[simps] noncomputable def map (S : Type) [Semiring S] [Module S M] [SMulCommClass S R M] :
    W.sec S N Q M →ₗ[S] W.sec S N Q' M where
  toFun v := ⟨W.extend N Q Q' v, h.extend_mem hM v.2⟩
  map_add' a b := Subtype.ext (h.extend_add hM a.2 b.2)
  map_smul' s a := Subtype.ext (h.extend_push hM h hM le_rfl le_rfl (DistribSMul.toLinearMap R M s) a.2)

omit h in
theorem extend_self (h : W.EnlargeOn N Q Q T) (hv : W.Mem N Q v) : W.extend N Q Q v = v :=
  h.extend_eq hM hv hv.isFn.inl.supp hv.isFn.cut_eq

end EnlargeOn

end ArtinSoluble.R.Bundle
