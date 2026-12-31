import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.PlaneStatements

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.A
open Module Function TensorProduct ProPGrothendieck.AbsoluteGenusZero.N
theorem a2_kf (kf : TwoFormsOfSimpleModule) {C M : Type} [Field C] [IsAlgClosed C] [AddCommGroup M] [Module C M] (R : Subfield C) (D : Submodule C M) [FiniteDimensional C D] (S : Set (End C M)) {s s' : Set M}
    (si : ∀ W ≤ D, (∀ f ∈ W, ∀ T ∈ S, T f ∈ W) → W = ⊥ ∨ finrank C W = finrank C D)
    (h : ∀ u ∈ ({s, s'} : Set _), finrank R (Submodule.span R u) = finrank C D ∧ Submodule.span C u = D ∧ ∀ T ∈ S, ∀ f ∈ u, T f ∈ u) : ∃ c : Cˣ, ∀ f ∈ s', c • f ∈ Submodule.span R s := by
  have st : ∀ T ∈ S, ∀ f ∈ D, T f ∈ D := fun T m => by
    rw [← (h s (.inl rfl)).2.1]
    exact fun f u => (Submodule.map_span_le T s _).2 (fun x v => Submodule.subset_span ((h s (.inl rfl)).2.2 T m x v)) ⟨f, u, rfl⟩
  let ι := D.subtype.restrictScalars R
  have k : ∀ u ∈ ({s, s'} : Set _), finrank R ((Submodule.span R u).comap ι) = finrank C D ∧ Submodule.span C ((Submodule.span R u).comap ι : Set D) = ⊤ ∧
      ∀ f ∈ {T : End C D | ∃ T' ∈ S, ∀ x, (T x).1 = T' x}, ∀ v ∈ (Submodule.span R u).comap ι, f v ∈ (Submodule.span R u).comap ι := fun u m => by
    obtain ⟨h1, h2, h3⟩ := h u m
    have le : ∀ x ∈ u, x ∈ D := fun x v => h2.le (Submodule.subset_span v)
    refine ⟨?_, Submodule.map_injective_of_injective D.injective_subtype (le_antisymm (Submodule.map_mono le_top) ?_), fun T ⟨T', a, b⟩ v n => ?_⟩
    · rw [(Submodule.equivMapOfInjective ι D.injective_subtype _).finrank_eq, Submodule.map_comap_eq_self (Submodule.span_le.2 fun x v => ⟨⟨x, le x v⟩, rfl⟩), h1]
    · rw [Submodule.map_subtype_top]
      exact h2.ge.trans (Submodule.span_le.2 fun x v => ⟨⟨x, le x v⟩, Submodule.subset_span (Submodule.subset_span (R := R) v), rfl⟩)
    · exact (Submodule.map_span_le (T'.restrictScalars R) u _).2 (fun x v => Submodule.subset_span (h3 T' a x v)) ⟨_, n, (b v).symm⟩
  obtain ⟨c, c0, e⟩ := kf C D R {T | ∃ T' ∈ S, ∀ x, (T x).1 = T' x} ((Submodule.span R s).comap ι) ((Submodule.span R s').comap ι) (fun W w => (si _ (D.map_subtype_le W) (by
      rintro _ ⟨f, m, rfl⟩ T u
      exact ⟨_, w (T.restrict (st T u)) ⟨T, u, fun _ => rfl⟩ ⟨f, m, rfl⟩, rfl⟩)).imp (fun e => Submodule.map_injective_of_injective D.injective_subtype (e.trans (Submodule.map_bot _).symm))
    fun e => Submodule.eq_top_of_finrank_eq ((Submodule.finrank_map_subtype_eq D W).symm.trans e)) (by
      rintro _ (rfl | rfl)
      exacts [k s (.inl rfl), k s' (.inr rfl)])
  exact ⟨.mk0 c c0, fun f m => e ⟨f, (h s' (.inr rfl)).2.1.le (Submodule.subset_span m)⟩ (Submodule.subset_span (R := R) m)⟩
variable {l : ℕ} [Fact l.Prime] {w : ℕ} {G Z : Type} [Group G] [AddCommGroup Z] [Module ℚ_[l] Z] {C : Cy l G Z} {g : G → End ℚ_[l] (Fin w → ℚ_[l])} {E : Subfield ℂ_[l]} {a : E →ₙ+* End ℚ_[l] (Fin w → ℚ_[l])}
  {U : Submodule ℚ_[l] (Fin w → ℚ_[l])} {L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] Z)}
theorem a2_mem {v} : v ∈ pl a ↔ ∀ e, (a e).baseChange ℂ_[l] v = e.1 • v := by simp only [pl, Submodule.mem_iInf, End.mem_eigenspace_iff]
theorem a2_cm {B : End ℚ_[l] (Fin w → ℚ_[l])} (h : ∀ e, Commute B (a e)) (e v) : (a e).baseChange ℂ_[l] (B.baseChange ℂ_[l] v) = B.baseChange ℂ_[l] ((a e).baseChange ℂ_[l] v) := by
  rw [← End.mul_apply, ← LinearMap.baseChange_mul, ← (h e).eq, LinearMap.baseChange_mul, End.mul_apply]
theorem exists_actsOnPlaneAs_of_commute {B : End ℚ_[l] (Fin w → ℚ_[l])} (h : ∀ e, Commute B (a e)) : ∃ A, ActsOnPlaneAs a B A :=
  ⟨(B.baseChange ℂ_[l]).restrict fun v m => a2_mem.2 fun e => by rw [a2_cm h, a2_mem.1 m, map_smul], fun _ => rfl⟩
theorem exists_equivariant_projection_to_plane [NumberField E] : ∃ P : _ →ₗ[ℂ_[l]] pl a, (∀ v : pl a, P v.1 = v) ∧ ∀ B A, (∀ e, Commute B (a e)) → ActsOnPlaneAs a B A → ∀ v, P (B.baseChange ℂ_[l] v) = A (P v) := by
  obtain ⟨t, t1, t2⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := ℚ) (S := E)).1 (.of_isSeparable ℚ E)
  let b : E →+ End ℂ_[l] (ℂ_[l] ⊗[ℚ_[l]] (Fin w → ℚ_[l])) := .mk' (fun e => (a e).baseChange ℂ_[l]) fun x y => by rw [map_add, LinearMap.baseChange_add]
  let μ := TensorProduct.liftAddHom (R := ℚ) (.mk' (fun x : E => x.1 • b) fun x y => add_smul x.1 y.1 b) fun r x y => by
    show (r • x).1 • b y = x.1 • b (r • y)
    rw [show b (r • y) = _ from map_ratCast_smul b ℚ ℂ_[l] r y, smul_smul, mul_comm, Rat.smul_def]
    simp
  have e : ∀ x y v, μ (x ⊗ₜ y) v = x.1 • (a y).baseChange ℂ_[l] v := fun _ _ _ => rfl
  have k : ∀ t v, (∀ s : E, μ (1 ⊗ₜ s * t) v = (a s).baseChange ℂ_[l] (μ t v) ∧ μ (s ⊗ₜ 1 * t) v = s.1 • μ t v) ∧ (v ∈ pl a → μ t v = (Algebra.TensorProduct.lmul' ℚ t).1 • v) ∧
      ∀ B : End ℚ_[l] _, (∀ e, Commute B (a e)) → μ t (B.baseChange ℂ_[l] v) = B.baseChange ℂ_[l] (μ t v) := fun t v => by
    induction t with
    | zero => simp
    | tmul x y => exact ⟨fun s => by simp [e, LinearMap.baseChange_mul, mul_smul], fun m => by simp [e, a2_mem.1 m, mul_smul], fun B h => by rw [e, e, a2_cm h, map_smul]⟩
    | add x y p q => exact ⟨fun s => by simp [mul_add, p.1 s, q.1 s], fun m => by simp [p.2.1 m, q.2.1 m, add_smul], fun B h => by simp [p.2.2 B h, q.2.2 B h]⟩
  refine ⟨(μ t).codRestrict _ fun v => a2_mem.2 fun s => ?_, fun v => Subtype.ext (by simpa [t2] using (k t v).2.1 v.2), fun B A h p v => Subtype.ext ((p _).trans ((k t v).2.2 B h).symm).symm⟩
  rw [← ((k t v).1 s).1, ← ((k t v).1 s).2, sub_eq_zero.1 ((sub_mul ..).symm.trans (t1 s))]
theorem a2_lp (h : IsEndomorphismLatticeOnPart C g a L) {f} (m : f ∈ lp a L) : (∀ i, (C.q i).baseChange ℂ_[l] ∘ₗ f ∈ lp a L) ∧ (∀ σ ∈ C.H, ∀ A, ActsOnPlaneAs a (g σ) A → f ∘ₗ A = (C.t σ).baseChange ℂ_[l] ∘ₗ f) ∧
    ∀ σ ∈ C.I, ∀ A, ActsOnPlaneAs a (g σ) A → (C.t σ⁻¹).baseChange ℂ_[l] ∘ₗ f ∘ₗ A ∈ lp a L := by
  obtain ⟨u, j, m, rfl⟩ := m
  obtain ⟨h1, -, h2, h3⟩ := h.2.2.2.2 j m
  have i : ∀ x, a 1 (a 1 x) = a 1 x := fun x => by rw [← End.mul_apply, ← map_mul, mul_one]
  have c : ∀ σ ∈ (C.H : Set G) ∪ C.I, ∀ x, a 1 (g σ x) = g σ (a 1 x) := fun σ n x => (LinearMap.congr_fun ((h.2.2.2.1 σ n).2.2 1).eq x).symm
  have k : ∀ σ A, ActsOnPlaneAs a (g σ) A → ((j ∘ₗ (a 1).codRestrict U u).baseChange ℂ_[l] ∘ₗ (pl a).subtype) ∘ₗ A = ((j ∘ₗ (a 1).codRestrict U u) ∘ₗ g σ).baseChange ℂ_[l] ∘ₗ (pl a).subtype := fun σ A p =>
    LinearMap.ext fun v => by rw [LinearMap.baseChange_comp (g σ)]; exact congrArg _ (p v)
  refine ⟨fun i => ⟨u, _, h1 i, by simp only [LinearMap.baseChange_comp, LinearMap.comp_assoc]⟩, fun σ n A p => ?_, fun σ n A p => ?_⟩
  · rw [k σ A p, ← LinearMap.comp_assoc, ← LinearMap.baseChange_comp]
    congr 2
    exact LinearMap.ext fun x => h2 σ n _ _ (i x) (c σ (.inl n) x)
  · obtain ⟨j', m', e⟩ := h3 σ n
    refine ⟨u, j', m', ?_⟩
    rw [k σ A p, ← LinearMap.comp_assoc, ← LinearMap.baseChange_comp]
    congr 2
    exact LinearMap.ext fun x => (e _ _ (i x) (c σ (.inr n) x)).symm
def a2_co {K F : Type} [Field K] [Field F] [Algebra K F] (r : Dual K F) (M : Type) [AddCommGroup M] [Module K M] : F ⊗[K] M →ₗ[K] M := (TensorProduct.lid K M).toLinearMap ∘ₗ r.rTensor M
theorem a2_nat {K F M N : Type} [Field K] [Field F] [Algebra K F] (r : Dual K F) [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (x) : f (a2_co r M x) = a2_co r N (f.baseChange F x) := by
  induction x with
  | zero => simp
  | tmul x y => simp [a2_co]
  | add x y p q => simp only [map_add, p, q]
theorem a2_sep {K F : Type} [Field K] [Field F] [Algebra K F] {x : F ⊗[K] (Fin w → K)} (h : ∀ r, a2_co r _ x = 0) : x = 0 := by
  have k : ∀ (r : Dual K F) i x, r (piScalarRight K F F (Fin w) x i) = a2_co r _ x i := fun r i x => by
    induction x with
    | zero => simp
    | tmul x y => simp [a2_co, mul_comm]
    | add x y p q => simp only [map_add, Pi.add_apply, p, q]
  exact (piScalarRight K F F (Fin w)).map_eq_zero_iff.1 (funext fun i => (forall_dual_apply_eq_zero_iff K _).1 fun r => by rw [k, h]; rfl)
theorem a2_nz {w' : ℕ} {g'} {E' : Subfield ℂ_[l]} {a' : E' →ₙ+* End ℚ_[l] (Fin w' → ℚ_[l])} {U' : Submodule ℚ_[l] (Fin w' → ℚ_[l])} {L' : Submodule (RationalSubfieldOfPadics l) (U' →ₗ[ℚ_[l]] Z)} {ψ : pl a ≃ₗ[ℂ_[l]] pl a'}
    (la : IsEndomorphismLatticeOnPart C g a L) (la' : IsEndomorphismLatticeOnPart C g' a' L') {g₀ : G → End ℚ_[l] (a 1).range} (g0 : ∀ σ ∈ C.H, ∀ v, (g₀ σ v).1 = g σ v)
    (inj : ∀ φ : (a 1).range →ₗ[ℚ_[l]] U', (∀ x, a' 1 (φ x) = φ x ∧ ∀ σ ∈ C.H, (φ (g₀ σ x)).1 = g' σ (φ x)) → (∀ j ∈ L', j ∘ₗ φ = 0) → φ = 0)
    (cj : ∀ σ ∈ (C.H : Set G) ∪ C.I, ∀ A, ActsOnPlaneAs a (g σ) A → ActsOnPlaneAs a' (g' σ) (ψ.conj A)) (z : Submodule.span ℂ_[l] (lp a' L') = ⊥) : Subsingleton (pl a) := by
  have := la.1.1
  obtain ⟨P, p1, p2⟩ := exists_equivariant_projection_to_plane (a := a)
  have u : ∀ x, a' 1 x ∈ U' := fun x => la'.2.2.1 ⟨x, rfl⟩
  have o : ∀ (r) (v : pl a'), a' 1 (a2_co r _ v.1) = a2_co r _ v.1 := fun r v => by rw [a2_nat, a2_mem.1 v.2]; simp
  have k : ∀ x, P (1 ⊗ₜ a 1 x) = 0 := fun x => ψ.map_eq_zero_iff.1 (Subtype.ext (a2_sep fun r => (o r _).symm.trans (congrArg Subtype.val (LinearMap.congr_fun
    (inj ((a' 1).codRestrict U' u ∘ₗ a2_co r _ ∘ₗ ((pl a').subtype ∘ₗ ψ.toLinearMap ∘ₗ P).restrictScalars ℚ_[l] ∘ₗ mk ℚ_[l] ℂ_[l] _ 1 ∘ₗ (a 1).range.subtype)
      (fun y => ⟨congrArg (a' 1) (o r _), fun σ n => by
        obtain ⟨A, p⟩ := exists_actsOnPlaneAs_of_commute (la.2.2.2.1 σ (.inl n)).2.2
        show a' 1 (a2_co r _ (ψ (P (1 ⊗ₜ (g₀ σ y).1))).1) = g' σ (a' 1 (a2_co r _ (ψ (P (1 ⊗ₜ y.1))).1))
        rw [o, o, a2_nat, ← cj σ (.inl n) A p, g0 σ n, ← LinearMap.baseChange_tmul, p2 _ A (la.2.2.2.1 σ (.inl n)).2.2 p]
        simp⟩)
      fun j m => LinearMap.ext fun y => (a2_nat r (j ∘ₗ (a' 1).codRestrict U' u) _).trans ((congrArg _ (LinearMap.congr_fun (Submodule.span_eq_bot.1 z _ ⟨u, j, m, rfl⟩) _)).trans (map_zero _))) ⟨_, x, rfl⟩))))
  have k' : ∀ v, P ((a 1).baseChange ℂ_[l] v) = 0 := fun v => by
    induction v with
    | zero => simp
    | tmul c x => rw [LinearMap.baseChange_tmul, ← mul_one c, ← smul_eq_mul, ← smul_tmul', map_smul, k]; exact Subtype.ext (smul_zero c)
    | add x y p q => simp only [map_add, p, q, add_zero]
  exact subsingleton_of_forall_eq 0 fun v => by simpa [a2_mem.1 v.2, p1] using k' v
theorem a2_of (kf : TwoFormsOfSimpleModule) (a0 : A0) : A2 := by
  intro l _ w G Z _ _ _ C g E a U L la fs w' g' E' a' U' L' ψ la' inj cj
  obtain ⟨⟨g₀, fu, g0⟩, rk, eq⟩ := a0 l w G Z C g E a U L la fs
  let Θ : (pl a' →ₗ[ℂ_[l]] ℂ_[l] ⊗[ℚ_[l]] Z) ≃ₗ[ℂ_[l]] _ := ψ.symm.arrowCongr (.refl ℂ_[l] _)
  have θ : ∀ f, Θ f = f ∘ₗ ψ.toLinearMap := fun _ => rfl
  have tc : ∀ f (A : End ℂ_[l] (pl a)), Θ f ∘ₗ A = Θ (f ∘ₗ ψ.conj A) := fun f A => LinearMap.ext fun v => by simp [θ]
  have : FiniteDimensional ℂ_[l] (Submodule.span ℂ_[l] (lp a L)) := .of_finrank_eq_succ fs.1
  have le : (Submodule.span ℂ_[l] (lp a' L')).map Θ.toLinearMap ≤ Submodule.span ℂ_[l] (lp a L) := (Submodule.map_span_le _ _ _).2 fun f m => (eq _).2 fun σ n A p =>
    (tc f A).trans (congrArg Θ ((a2_lp la' m).2.1 σ n _ (cj σ (.inl n) A p)))
  have si : ∀ D ≤ Submodule.span ℂ_[l] (lp a' L'), (∀ f ∈ D, (∀ i, (C.q i).baseChange ℂ_[l] ∘ₗ f ∈ D) ∧ ∀ σ ∈ C.I, ∀ A, ActsOnPlaneAs a' (g' σ) A → (C.t σ⁻¹).baseChange ℂ_[l] ∘ₗ f ∘ₗ A ∈ D) → D = ⊥ ∨ finrank ℂ_[l] D = 4 := fun D d h =>
    (fs.2 _ ((Submodule.map_mono d).trans le) (by
      rintro _ ⟨f, m, rfl⟩
      exact ⟨fun i => ⟨_, (h f m).1 i, rfl⟩, fun σ n A p => ⟨_, (h f m).2 σ n _ (cj σ (.inr n) A p), congrArg ((C.t σ⁻¹).baseChange ℂ_[l] ∘ₗ ·) (tc f A).symm⟩⟩)).imp
        Submodule.map_eq_bot_iff.1 (Θ.finrank_map_eq D).symm.trans
  have r4 : finrank ℂ_[l] (Submodule.span ℂ_[l] (lp a' L')) = 4 := (si _ le_rfl fun f m => ⟨fun i => (Submodule.map_span_le (LinearMap.llcomp ℂ_[l] _ _ _ ((C.q i).baseChange ℂ_[l])) _ _).2 (fun f m => Submodule.subset_span ((a2_lp la' m).1 i)) ⟨f, m, rfl⟩,
      fun σ n A p => (Submodule.map_span_le (LinearMap.llcomp ℂ_[l] _ _ _ ((C.t σ⁻¹).baseChange ℂ_[l]) ∘ₗ LinearMap.lcomp ℂ_[l] _ A) _ _).2 (fun f m => Submodule.subset_span ((a2_lp la' m).2.2 σ n A p)) ⟨f, m, rfl⟩⟩).resolve_left fun z => by
    have := a2_nz la la' g0 (inj g₀ · fu) cj z
    simpa [finrank_zero_of_subsingleton] using fs.1
  refine ⟨⟨r4, si⟩, fun R e e' => (a2_kf kf R (Submodule.span ℂ_[l] (lp a L)) {T | (∃ i, ∀ f, T f = (C.q i).baseChange ℂ_[l] ∘ₗ f) ∨ ∃ σ ∈ C.I, ∃ A, ActsOnPlaneAs a (g σ) A ∧ ∀ f, T f = (C.t σ⁻¹).baseChange ℂ_[l] ∘ₗ f ∘ₗ A}
    (s' := Θ '' lp a' L') (fun W d h => fs.1.symm ▸ fs.2 W d fun f m => ⟨fun i => h f m (LinearMap.llcomp ℂ_[l] _ _ _ ((C.q i).baseChange ℂ_[l])) (.inl ⟨i, fun _ => rfl⟩),
      fun σ n A p => h f m (LinearMap.llcomp ℂ_[l] _ _ _ ((C.t σ⁻¹).baseChange ℂ_[l]) ∘ₗ LinearMap.lcomp ℂ_[l] _ A) (.inr ⟨σ, n, A, p, fun _ => rfl⟩)⟩) ?_).imp fun s h f m => h _ ⟨f, m, rfl⟩⟩
  rintro _ (rfl | rfl)
  · refine ⟨(rk R e).trans fs.1.symm, rfl, ?_⟩
    rintro T (⟨i, h⟩ | ⟨σ, n, A, p, h⟩) f m <;> rw [h]
    exacts [(a2_lp la m).1 i, (a2_lp la m).2.2 σ n A p]
  refine ⟨?_, (Submodule.map_span Θ.toLinearMap _).symm.trans (Submodule.eq_of_le_of_finrank_eq le ((Θ.finrank_map_eq _).trans (r4.trans fs.1.symm))), ?_⟩
  · rw [fs.1, ← (a0 l w' G Z C g' E' a' U' L' la' ⟨r4, si⟩).2.1 R e', ← (Θ.restrictScalars R).finrank_map_eq, Submodule.map_span]
    rfl
  · rintro T (⟨i, h⟩ | ⟨σ, n, A, p, h⟩) _ ⟨f, m, rfl⟩ <;> rw [h]
    exacts [⟨_, (a2_lp la' m).1 i, rfl⟩, ⟨_, (a2_lp la' m).2.2 σ n _ (cj σ (.inr n) A p), congrArg ((C.t σ⁻¹).baseChange ℂ_[l] ∘ₗ ·) (tc f A).symm⟩]
end ProPGrothendieck.FourPuncturedLine.A
