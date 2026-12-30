import Gln.GaussianModel.ArthurParameters.Degeneration.Stack.Pullback

noncomputable section
namespace ArthurParameters.Cut.Special
open RamanujanBound Variety Function CategoryTheory
variable {k : Type} [Field k] {X : Variety k} [IsNoetherianRing X.A] {B : Type*} [AddCommGroup B] {l l' : X.Mod → B}

omit [IsNoetherianRing X.A] in
theorem injOn_smul {S : Set X.Point} {V : X.Mod} (flat : X.FlatOn S V) {a : X.A} (h : Injective (a * ·)) : X.InjOn S (LinearMap.lsmul X.A V a) :=
  (injOn_congr (a := (TensorProduct.lid X.A V).toLinearMap) (b := (TensorProduct.lid X.A V).toLinearMap) (.of_bijective (LinearEquiv.bijective _))
    (.of_injective (LinearEquiv.injective _)) (TensorProduct.ext' fun b m => by simp [mul_smul, smul_comm a b])).1
    (flat.injOn_rTensor (f := LinearMap.lsmul X.A X.A a) (.of_injective h))

theorem eq_of_flat [Algebra.FiniteType k X.A] {I : Ideal X.A} (s : X.SmoothAlong I) (a : IsAdditive .univ l) (a' : IsAdditive .univ l')
    (h : ∀ V : X.Mod, Module.Finite X.A V → X.FlatOn (X.zeros I) V → l V = l' V) (V : X.Mod) [fin : Module.Finite X.A V] : l V = l' V := by
  obtain ⟨n, d⟩ := Stack.exists_projDimLE s
  specialize d V
  induction n generalizing V with
  | zero => exact h V fin (projDimLE_zero_iff.1 d)
  | succ n ih =>
    obtain ⟨m, e, u, onto⟩ := V.exists_finite_free
    have x := (Tor.short_ker onto).isExt
    rw [← add_right_inj (l (Mod.ker u)), ← a.ext (.of_finite (Set.subset_univ _)) x, h _ inferInstance flatOn_of_flat, a'.ext (.of_finite (Set.subset_univ _)) x,
      ih (Mod.ker u) ((ProjDimLE.succ_iff onto).1 d)]

theorem exists_fibre (a : IsAdditive .univ l) {P : X.Mod} (τ : P ⟶ P) (S : Submodule X.A P) [P.Homog S] (fg : S.FG)
    (gen : ∀ Q : Submodule X.A P, S ≤ Q → (∀ p ∈ Q, τ p ∈ Q) → ∀ (x : X.Point) (p : P), ∃ s ∉ x.ideal, s • p ∈ Q) :
    ∃ b, ∀ (σ : P ⟶ P) (c : X.A), (∀ p, σ p = τ p - c • p) → X.InjOn .univ σ.hom → l (Mod.coker σ) = b := by
  obtain ⟨F, zero, succ⟩ : ∃ F : ℕ → Submodule X.A P, F 0 = ⊥ ∧ ∀ n, F (n + 1) = S ⊔ (F n).map τ.hom := ⟨Nat.rec ⊥ fun _ Q => S ⊔ Q.map τ.hom, rfl, fun _ => rfl⟩
  have homog n : P.Homog (F n) := by induction n <;> simp only [zero, succ] <;> infer_instance
  have fin n : (F n).FG := by induction n <;> simp only [zero, succ]; exacts [Submodule.fg_bot, fg.sup (.map _ ‹_›)]
  have last n : F (n + 1) = F n ⊔ S.map (τ.hom ^ n) := by
    induction n with
    | zero => simp [succ, zero, Module.End.one_eq_id]
    | succ n ih => conv_lhs => rw [succ, ih, Submodule.map_sup, ← sup_assoc, ← succ, ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_succ']
  have mono : Monotone F := monotone_nat_of_le_succ fun n => last n ▸ le_sup_left
  have step {n p} (h : p ∈ F n) : τ p ∈ F (n + 1) := succ n ▸ Submodule.mem_sup_right ⟨p, h, rfl⟩
  have := isNoetherian_of_fg_of_noetherian S fg
  obtain ⟨N, stable⟩ := monotone_stabilizes_iff_noetherian.2 this ⟨fun n => (F n).comap ((τ.hom ^ n) ∘ₗ S.subtype), monotone_nat_of_le_succ fun n s h => by
    simpa [pow_succ'] using step h⟩
  have down {n p} (le : N ≤ n) (h : p ∈ F (n + 1)) (h' : τ p ∈ F (n + 1)) : p ∈ F n := by
    obtain ⟨q, m, _, ⟨s, hs, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (last n ▸ h)
    refine add_mem m (((stable _ (le.trans n.le_succ)).symm.trans (stable n le)).le (x := ⟨s, hs⟩) ?_)
    simpa [pow_succ', (F _).add_mem_iff_right (step m)] using h'
  have all (x : X.Point) (p : P) : ∃ s ∉ x.ideal, ∃ n, s • p ∈ F n := by
    have e {p} := Submodule.mem_iSup_of_directed F mono.directed_le (x := p)
    simpa only [e] using gen (⨆ n, F n) (le_iSup_of_le 1 (succ 0 ▸ le_sup_left)) (fun p h => (e.1 h).elim fun n h => e.2 ⟨_, step h⟩) x p
  refine ⟨l (P.sub (F (N + 1))) - l (P.sub (F N)), fun σ c e inj => eq_sub_of_add_eq' (Eq.symm ?_)⟩
  have back n p (h : p ∈ F n) (h' : σ p ∈ F (N + 1)) : p ∈ F N := by
    induction n with
    | zero => exact mono N.zero_le h
    | succ n ih =>
      obtain l | l := lt_or_ge n N
      exacts [mono l h, ih (down l h (by simpa [e] using add_mem (mono (Nat.succ_le_succ l) h') ((F _).smul_mem c h)))]
  have := Module.Finite.of_fg (fin (N + 1))
  let u : P.sub (F N) ⟶ P.sub (F (N + 1)) := ⟨σ.hom.restrict fun p h => e p ▸ sub_mem (step h) (mono N.le_succ ((F N).smul_mem c h)), σ.map_mem⟩
  refine a.of_exactOn (.of_finite (Set.subset_univ _)) u (P.incl _ ≫ P.toQuot _) (injOn_iff.2 fun x m p z => ?_)
    ((exactOn_iff fun p => by exact (Submodule.Quotient.mk_eq_zero _).2 ⟨p.1, rfl⟩).2 fun x _ p z => ?_) (surjOn_iff.2 fun x _ => (Submodule.mkQ_surjective _).forall.2 fun p => ?_)
  · exact (injOn_iff.1 inj x m p.1 (congrArg Subtype.val z)).imp fun _ => .imp_right Subtype.ext
  · obtain ⟨q, z : σ q = p.1⟩ := (Submodule.Quotient.mk_eq_zero _).1 z
    obtain ⟨s, ne, n, m⟩ := all x q
    have z : σ (s • q) = s • p.1 := by rw [map_smul, z]
    exact ⟨s, ne, ⟨_, back n _ m (z ▸ (F _).smul_mem s p.2)⟩, Subtype.ext z⟩
  obtain ⟨s, ne, m⟩ := gen (F (N + 1) ⊔ σ.hom.range) (le_sup_of_le_left (succ N ▸ le_sup_left))
    (fun p h => by simpa [e] using add_mem (Submodule.mem_sup_right (σ.hom.mem_range_self p)) (Submodule.smul_mem _ c h)) x p
  obtain ⟨q, m, r, m', z⟩ := Submodule.mem_sup.1 m
  exact ⟨s, ne, ⟨q, m⟩, (Submodule.Quotient.eq σ.hom.range (x := q) (y := s • p)).2 (by simpa only [← z, sub_add_cancel_left] using neg_mem m')⟩

end ArthurParameters.Cut.Special
