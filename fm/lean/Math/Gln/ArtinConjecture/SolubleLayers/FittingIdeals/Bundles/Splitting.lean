import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bundles.Basic

set_option linter.unusedSectionVars false

namespace ArtinSoluble.R.Bundle

variable {R : Type} [CommRing R] {S : Type} [Semiring S] {P G : Type} [Group G] {u : R}
variable {M M' : Type} [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']
variable {W : Bundle u P G} {B B' N N' : Subgroup G} {Q : Finset P} {T T' : Submonoid R} {m : ℕ}
variable {v : P ⊕ P → G → M}

theorem SplitOn.mono (h : W.SplitOn B N Q T) (hB : B' ≤ B) (hT : T ≤ T') : W.SplitOn B' N Q T' :=
  ⟨h.finiteIndex, fun m => by
    obtain ⟨t, ht, E, hE⟩ := h.out m
    exact ⟨t, hT ht, E, hE.isFn, hE.mem, fun w hw g hg => hE.equiv w hw g (hB hg), hE.fix⟩⟩

theorem SplitOn.of_local [N.FiniteIndex]
    (h : ∀ (y : Ideal R) [y.IsPrime], u ∈ y → T ≤ y.primeCompl → W.SplitOn B N Q y.primeCompl) :
    W.SplitOn B N Q T := by
  refine ⟨‹_›, fun m => ?_⟩
  let J : Ideal R :=
    { carrier := {t | ∃ E, W.IsProj B N Q m t E}
      zero_mem' := ⟨0, fun _ => .zero, fun _ => zero_mem _, fun _ _ _ _ => rfl, by simp⟩
      add_mem' := by
        rintro a b ⟨E, hE⟩ ⟨F, hF⟩
        refine ⟨E + F, fun w => (hE.isFn w).add (hF.isFn w), fun w => add_mem (hE.mem w) (hF.mem w),
          fun w hw g hg => congrArg₂ (· + ·) (hE.equiv w hw g hg) (hF.equiv w hw g hg),
          fun k hk w h1 h2 i g => ?_⟩
        refine (dvd_add (hE.fix k hk w h1 h2 i g) (hF.fix k hk w h1 h2 i g)).trans (dvd_of_eq ?_)
        simp; ring
      smul_mem' := by
        rintro r a ⟨E, hE⟩
        refine ⟨r • E, fun w => (hE.isFn w).smul r, fun w => Submodule.smul_mem _ r (hE.mem w),
          fun w hw g hg => congrArg (r • ·) (hE.equiv w hw g hg), fun k hk w h1 h2 i g => ?_⟩
        refine ((hE.fix k hk w h1 h2 i g).mul_left r).trans (dvd_of_eq ?_)
        simp; ring }
  refine exists_mem_of_local (u := u) (m := m) J
    ⟨0, fun _ => .zero, fun _ => zero_mem _, fun _ _ _ _ => rfl, fun k hk w _ _ i g => ?_⟩
    fun y _ h1 h2 => (h y h1 h2).out m
  simpa using (pow_dvd_pow u hk).mul_right _

structure Projector (W : Bundle u P G) (B N : Subgroup G) (Q : Finset P) (T : Submonoid R) (m : ℕ) where
  e : ∀ {M : Type} [AddCommGroup M] [Module R M], Lives u m T M → Module.End R (P ⊕ P → G → M)
  mem : ∀ {M : Type} [AddCommGroup M] [Module R M] (hM : Lives u m T M) v, W.Mem N Q (e hM v)
  fix : ∀ {M : Type} [AddCommGroup M] [Module R M] (hM : Lives u m T M) {v}, W.Mem N Q v → e hM v = v
  equiv : ∀ {M : Type} [AddCommGroup M] [Module R M] (hM : Lives u m T M) {v},
    IsFn N (Q.disjSum Q) v → ∀ g ∈ B, e hM (act g v) = act g (e hM v)
  natural : ∀ {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (hM : Lives u m T M) (hM' : Lives u m T M') (φ : M →ₗ[R] M') v, e hM' (push φ v) = push φ (e hM v)

def Projector.lin (π : W.Projector B N Q T m) (S : Type) [Semiring S] [Module S M] [SMulCommClass S R M]
    (hM : Lives u m T M) : Module.End S (P ⊕ P → G → M) where
  toFun := π.e hM
  map_add' := map_add _
  map_smul' s v := π.natural hM hM (DistribSMul.toLinearMap R M s) v

theorem IsProj.op_eq [Fintype (G ⧸ N)] {t E} (hE : W.IsProj B N Q m t E) (hM : ∀ x : M, u ^ m • x = 0)
    (hv : W.Mem N Q v) : op (fun a : (Q.disjSum Q) × G ⧸ N => E (delta R a)) v = t • v := by
  induction hv with
  | zero => simp
  | add _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | @tens k w x h1 h2 h3 =>
    rw [op_tens, op_delta E h2]
    funext i g
    have hx : u ^ min k m • x = 0 := by rcases min_choice k m with h | h <;> simp [h, h3, hM]
    simpa [mul_smul] using
      smul_eq_of_dvd (hE.fix _ (min_le_right k m) w (W.anti Q (min_le_left k m) h1) h2 i g) hx

theorem SplitOn.projector (h : W.SplitOn B N Q T) (m : ℕ) : Nonempty (W.Projector B N Q T m) := by
  have := h.finiteIndex
  have := Fintype.ofFinite (G ⧸ N)
  obtain ⟨t, ht, E, hE⟩ := h.out m
  let k := fun a : (Q.disjSum Q) × G ⧸ N => E (delta R a)
  refine ⟨⟨fun hM => ((hM.div ht).compLeft G).compLeft _ ∘ₗ op k, ?_, ?_, ?_, ?_⟩⟩
  · intro M _ _ hM v
    refine Mem.push (v := op k v) ?_ (hM.div ht)
    exact (W.sec R N Q M).sum_mem fun a _ => .tens (hE.mem _) (hE.isFn _) (hM.kill _)
  · intro M _ _ hM v hv
    change push (hM.div ht) (op k v) = v
    rw [hE.op_eq hM.kill hv]
    funext i g; simp
  · intro M _ _ hM v hv g hg
    change push (hM.div ht) (op k (rep R _ G M g v)) = push (hM.div ht) (rep R _ G M g (op k v))
    congr 1
    refine hv.induction R (C := fun v => op k (rep R _ G M g v) = rep R _ G M g (op k v))
      (by simp only [map_zero]) (fun a b ha hb => by simp only [map_add, ha, hb]) fun w x hw => ?_
    change op k (tens (act g w) x) = _
    rw [op_tens, op_tens, op_delta E hw, op_delta E (hw.act g), hE.equiv w hw g hg]; rfl
  · intro M M' _ _ _ _ hM hM' φ v
    change push (hM'.div ht) (op k (push φ v)) = push φ (push (hM.div ht) (op k v))
    rw [op_push]; funext i g
    exact (hM.map_div hM' ht φ _).symm

theorem SplitOn.exists_push (h : W.SplitOn B N Q T) (hM : Lives u m T M) (hM' : Lives u m T M')
    (φ : M →ₗ[R] M') {v' : P ⊕ P → G → M'} (hv : W.Mem N Q v') (H : ∀ i g, v' i g ∈ Set.range φ) :
    ∃ v, W.Mem N Q v ∧ push φ v = v' := by
  obtain ⟨π⟩ := h.projector m
  choose v hv' using H
  obtain rfl : push φ v = v' := funext₂ hv'
  exact ⟨_, π.mem hM v, by rw [← π.natural hM hM', π.fix _ hv]⟩

theorem SplitOn.mem_of_push (h : W.SplitOn B N Q T) (hM : Lives u m T M) (hM' : Lives u m T M')
    (φ : M →ₗ[R] M') (hφ : Function.Injective φ) (hv : W.Mem N Q (push φ v)) : W.Mem N Q v := by
  obtain ⟨v', h1, h2⟩ := h.exists_push hM hM' φ hv fun i g => ⟨_, rfl⟩
  obtain rfl : v' = v := funext₂ fun i g => hφ (congrFun₂ h2 i g)
  exact h1

theorem SplitOn.mem_of_isFn (h : W.SplitOn B N Q T) (hM : Lives u m T M) [N'.Normal] (hN : N ≤ N')
    (hB : N' ≤ B) (hv : W.Mem N Q v) (hi : IsFn N' (Q.disjSum Q) v) : W.Mem N' Q v := by
  have := h.finiteIndex
  have := Subgroup.finiteIndex_of_le hN
  have := Fintype.ofFinite (G ⧸ N)
  obtain ⟨t, ht, E, hE⟩ := h.out m
  let k := fun a : (Q.disjSum Q) × G ⧸ N => E (delta R a)
  have H : W.Mem N' Q (op k v) := by
    refine hi.induction R (C := fun v => W.Mem N' Q (op k v)) (by rw [map_zero]; exact .zero)
      (fun a b ha hb => by rw [map_add]; exact ha.add hb) fun w x hw => ?_
    have hw' := hw.mono hN le_rfl
    rw [op_tens, op_delta E hw']
    exact .tens (hE.mem w) ((hE.isFn w).of_act_eq fun n hn => by
      rw [← hE.equiv w hw' n (hB hn), hw.act_eq hn]) (hM.kill _)
  rw [hE.op_eq hM.kill hv] at H
  convert H.push (hM.div ht)
  funext i g; simp

theorem Mem.induction_algebra (A : Type) [CommRing A] [Algebra R A] [Module A M] [IsScalarTower R A M]
    (hu : algebraMap R A (u ^ m) = 0) {C : (P ⊕ P → G → M) → Prop} (h : W.Mem N Q v) (h0 : C 0)
    (ha : ∀ a b, C a → C b → C (a + b)) (hW : W.SplitOn B N Q T) (hT : ∀ t ∈ T, IsUnit (algebraMap R A t))
    (ht : ∀ (w : P ⊕ P → G → A) (x : M), W.Mem N Q w → C (Bundle.tens w x)) : C v := by
  have := hW.finiteIndex
  obtain ⟨π⟩ := hW.projector m
  have hM : Lives u m T M := .of_algebra A hu hT
  have hA : Lives u m T A := .of_algebra A hu hT
  rw [← π.fix hM h]
  refine h.isFn.induction A (C := fun v => C (π.e hM v)) (by rwa [map_zero])
    (fun a b h1 h2 => by rw [map_add]; exact ha _ _ h1 h2) fun w x _ => ?_
  have := π.natural hA hM ((LinearMap.toSpanSingleton A M x).restrictScalars R) w
  exact (congrArg C this).mpr (ht _ x (π.mem hA w))

end ArtinSoluble.R.Bundle
