import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bundles.Enlargement
noncomputable section
namespace ArtinSoluble.R.Bundle
open Function
variable {R : Type} [CommRing R] {P G : Type} [Group G] {u : R}
variable {M M' : Type} [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']
variable {W W' : Bundle u P G} {N N' : Subgroup G} {Q Q' : Finset P} {T T' : Submonoid R} {m : ℕ}
variable {v v' v'' : P ⊕ P → G → M}

variable (u M) in
abbrev modPow (m : ℕ) := (Ideal.span {u} ^ m • ⊤ : Submodule R M).mkQ

theorem mem_pow_smul {x : M} : x ∈ (Ideal.span {u} ^ m • ⊤ : Submodule R M) ↔ ∃ y, u ^ m • y = x := by
  simp [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]

theorem modPow_eq_zero {x : M} : modPow u M m x = 0 ↔ ∃ y, u ^ m • y = x :=
  (Submodule.Quotient.mk_eq_zero _).trans mem_pow_smul

theorem modPow_kill (x : M ⧸ (Ideal.span {u} ^ m • ⊤ : Submodule R M)) : u ^ m • x = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  exact modPow_eq_zero.2 ⟨x, rfl⟩

variable (u T M) in
structure CLives : Prop where
  complete : IsAdicComplete (Ideal.span {u}) M
  bij : ∀ t ∈ T, Bijective fun x : M => t • x

theorem CLives.mono (h : CLives u M T) (hT : T' ≤ T) : CLives u M T' := ⟨h.1, fun t ht => h.2 t (hT ht)⟩

theorem Lives.completeLives_of_lives (h : Lives u m T M) : CLives u M T := by
  have e : (Ideal.span {u} ^ m • ⊤ : Submodule R M) = ⊥ := eq_bot_iff.2 fun x hx => by
    obtain ⟨y, rfl⟩ := mem_pow_smul.1 hx; exact h.kill y
  refine ⟨{ haus' := fun x hx => by simpa [e] using hx m, prec' := fun x hx => ⟨x m, fun n => ?_⟩ }, h.bij⟩
  rcases le_total n m with k | k
  · exact hx k
  · rw [show x m = x n by simpa [e] using hx k]

theorem CLives.quot (h : CLives u M T) (m) : Lives u m T (M ⧸ (Ideal.span {u} ^ m • ⊤ : Submodule R M)) := by
  refine ⟨modPow_kill, fun t ht => ⟨(injective_iff_map_eq_zero (LinearMap.lsmul R _ t)).2 fun x hx => ?_, fun x => ?_⟩⟩
  all_goals obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  · obtain ⟨y, hy⟩ := (modPow_eq_zero (x := t • x)).1 hx
    obtain ⟨y, rfl⟩ := (h.bij t ht).2 y
    exact modPow_eq_zero.2 ⟨y, (h.bij t ht).1 ((smul_comm ..).trans hy)⟩
  · obtain ⟨y, rfl⟩ := (h.bij t ht).2 x
    exact ⟨modPow u M m y, rfl⟩

theorem CLives.ext (h : CLives u M T) {x y : M} (e : ∀ m, modPow u M m x = modPow u M m y) : x = y :=
  have := h.complete
  (IsHausdorff.eq_iff_smodEq (I := Ideal.span {u})).2 e

variable (W N Q v) in
structure IsAdicSection : Prop where
  isFn : IsFn N (Q.disjSum Q) v
  mem : ∀ m, W.Mem N Q (push (modPow u M m) v)

theorem IsAdicSection.mem_push (h : W.IsAdicSection N Q v) (φ : M →ₗ[R] M') (k : ∀ x : M', u ^ m • x = 0) : W.Mem N Q (push φ v) :=
  (h.mem m).push (Submodule.liftQ _ φ fun x hx => by obtain ⟨y, rfl⟩ := mem_pow_smul.1 hx; simp [k])

theorem Mem.cmem (h : W.Mem N Q v) : W.IsAdicSection N Q v := ⟨h.isFn, fun _ => h.push _⟩

theorem isAdicSection_iff_mem_of_pow_smul_zero (k : ∀ x : M, u ^ m • x = 0) : W.IsAdicSection N Q v ↔ W.Mem N Q v := ⟨fun h => h.mem_push .id k, Mem.cmem⟩

protected theorem IsAdicSection.push (h : W.IsAdicSection N Q v) (φ : M →ₗ[R] M') : W.IsAdicSection N Q (push φ v) :=
  ⟨h.isFn.push (map_zero φ), fun m => h.mem_push (modPow u M' m ∘ₗ φ) modPow_kill⟩

protected theorem IsAdicSection.act (h : W.IsAdicSection N Q v) (g : G) : W.IsAdicSection N Q (act g v) := ⟨h.isFn.act g, fun m => (h.mem m).act g⟩

theorem IsAdicSection.mono (h : W.IsAdicSection N Q v) (hW : W ≤ W') (hN : N' ≤ N) : W'.IsAdicSection N' Q v :=
  ⟨h.isFn.mono hN subset_rfl, fun m => (h.mem m).mono hW hN⟩

def completeSections (W : Bundle u P G) (S : Type) [Semiring S] (N : Subgroup G) (Q : Finset P) (M : Type) [AddCommGroup M]
    [Module R M] [Module S M] [SMulCommClass S R M] : Submodule S (P ⊕ P → G → M) where
  carrier := {v | W.IsAdicSection N Q v}
  zero_mem' := Mem.zero.cmem
  add_mem' a b := ⟨a.isFn.add b.isFn, fun m => (a.mem m).add (b.mem m)⟩
  smul_mem' s _ h := IsAdicSection.push h (DistribSMul.toLinearMap R M s)

variable (Q v v') in
structure Agree : Prop where
  inl : ∀ q g, v' (.inl q) g = v (.inl q) g
  inr : ∀ q ∈ Q, ∀ g, v' (.inr q) g = v (.inr q) g

omit [Group G] [AddCommGroup M] in
theorem Agree.trans (h : Agree Q v v') (h' : Agree Q' v' v'') (hQ : Q ⊆ Q') : Agree Q v v'' :=
  ⟨fun q g => (h'.inl q g).trans (h.inl q g), fun q hq g => (h'.inr q (hQ hq) g).trans (h.inr q hq g)⟩

omit [Group G] [AddCommGroup M] [AddCommGroup M'] in
protected theorem Agree.push (h : Agree Q v v') (φ : M → M') : Agree Q (push φ v) (push φ v') :=
  ⟨fun q g => congrArg φ (h.inl q g), fun q hq g => congrArg φ (h.inr q hq g)⟩

omit [AddCommGroup M] in
protected theorem Agree.act (h : Agree Q v v') (g : G) : Agree Q (act g v) (act g v') :=
  ⟨fun q _ => h.inl q _, fun q hq _ => h.inr q hq _⟩

theorem EnlargeOn.agree_unique (h : W.EnlargeOn N Q Q' T) (hM : CLives u M T) (h' : W.IsAdicSection N Q' v')
    (h'' : W.IsAdicSection N Q' v'') (a' : Agree Q v v') (a'' : Agree Q v v'') : v' = v'' := by
  refine funext₂ fun i g => hM.ext fun m => congrFun₂ (sub_eq_zero.1
    (h.eq_zero (hM.quot m) ((h'.mem m).sub (h''.mem m)) (fun q _ g => by simp [a'.inl, a''.inl]) ?_)) i g
  funext i g
  rcases i with q | q
  · simp [cut, a'.inl, a''.inl]
  · simp +contextual [cut, a'.inr, a''.inr]

theorem EnlargeOn.agree_extend (h : W.EnlargeOn N Q Q' T) (hM : Lives u m T M) (hv : W.Mem N Q v) :
    Agree Q v (W.extend N Q Q' v) :=
  ⟨h.extend_inl hM hv, fun q hq g => by simpa [cut, hq] using congrFun₂ (h.cut_extend hM hv) (.inr q) g⟩

theorem EnlargeOn.exists_agree (h : W.EnlargeOn N Q Q' T) (hM : CLives u M T) (hv : W.IsAdicSection N Q v) :
    ∃ v', W.IsAdicSection N Q' v' ∧ Agree Q v v' := by
  have := hM.complete
  let w m := W.extend N Q Q' (push (modPow u M m) v)
  have hw m : W.Mem N Q' (w m) := h.extend_mem (hM.quot m) (hv.mem m)
  have aw m : Agree Q _ (w m) := h.agree_extend (hM.quot m) (hv.mem m)
  have key i g : ∃ x, ∀ m, modPow u M m x = w m i g := by
    obtain ⟨x, hx⟩ := AdicCompletion.of_surjective (Ideal.span {u}) M ⟨fun m => w m i g, fun {m n} k =>
      congrFun₂ (h.agree_unique (hM.quot m).completeLives_of_lives ((hw n).push (AdicCompletion.transitionMap _ M k)).cmem
        (hw m).cmem ((aw n).push _) (aw m)) i g⟩
    exact ⟨x, fun m => congrArg (·.1 m) hx⟩
  choose x hx using key
  refine ⟨x, ⟨⟨fun i hi g => hM.ext fun m => ?_, fun i g n hn => hM.ext fun m => ?_⟩, fun m => ?_⟩,
    fun q g => hM.ext fun m => (hx ..).trans ((aw m).inl q g),
    fun q hq g => hM.ext fun m => (hx ..).trans ((aw m).inr q hq g)⟩
  · exact (hx ..).trans ((hw m).isFn.supp i hi g)
  · rw [hx, hx, (hw m).isFn.inv i g n hn]
  · convert hw m using 1; exact funext₂ fun i g => hx i g m

end ArtinSoluble.R.Bundle
