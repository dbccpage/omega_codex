import Gln.GaussianModel.FormsAsCovers.HallTheorem.PigeonholePrinciple

namespace FormsAsCovers.Hall.Leibniz

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois RamanujanBound Maass Lin.Sub Set

variable {C ι : Type} [Finite ι] (e : Site × C ≃ Site) {L K : Lin} {S : Set Site}

def column (x : Site) : Site := (e.symm x).1

@[simp] theorem column_apply (p) : column e (e p) = p.1 := by simp [column]

def shift (G : C → Laurent.Sym) : Laurent.Sym := e.permCongr (.prodCongrLeft G)

@[simp] theorem shift_apply (G s c) : shift e G (e (s, c)) = e (G c s, c) := by simp [shift]

def PermutesColumns [Sited K] [Sited L] (i : Emb K L) : Prop := ∀ {ι : Type} [Finite ι] (g) (X : K.Sub ι), i (perm g X) = perm (shift e fun _ => g) (i X)

variable {e} in
theorem PermutesColumns.on_iff [Sited K] [Sited L] {i : Emb K L} (h : PermutesColumns e i) {X : K.Sub ι} : On (column e ⁻¹' S) (i X) ↔ On S X := by
  refine ⟨fun ⟨T, l, c, f⟩ => ⟨_, image_subset_iff.2 l, c.image _, fun g k => i.eq_iff.1 ((h g X).trans (f _ (e.surjective.forall.2 fun ⟨s, c⟩ m => ?_)))⟩,
    fun ⟨T, l, c, f⟩ => ?_⟩
  · simpa using k _ ⟨_, m, rfl⟩
  obtain ⟨A, a, o⟩ := exists_on (i X)
  obtain ⟨g, k, d⟩ := GaussianFoundations.exists_copy (T := column e '' A \ T) c ((a.image _).mono sdiff_le) (a.image (column e)) disjoint_sdiff_right
  have := On.image o (shift e fun _ => g)
  rw [← h, f g k] at this
  refine On.mono (On.inter o this) ?_
  rintro _ ⟨m, x, n, rfl⟩
  obtain ⟨⟨s, c⟩, rfl⟩ := e.surjective x
  have : s ∈ T := by_contra fun t => disjoint_left.1 d ⟨_, m, rfl⟩ ⟨s, ⟨⟨_, n, by simp⟩, t⟩, by simp⟩
  simpa [k s this] using l this

variable [Tensor L] [Complete L]

variable (L) in
theorem exists_regroup : ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (i : Emb K L) (j : Emb L K), PermutesColumns e i ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), i (j X) = X := by
  obtain ⟨K, s, c, i, j, h, k⟩ : ∃ (K : Lin) (_ : Sited K) (_ : Complete K) (i : Emb K L) (j : Emb L K), PermutesColumns e i ∧
      ∀ {ι : Type} [Finite ι] (X : L.Sub ι), i (j X) = X := by
    refine ⟨L, @Sited.mk L inferInstance (fun g => perm (shift e fun _ => g)) (fun X => ?_) (fun g h X => ?_) fun X => ?_, ‹_›, .id L, .id L,
      fun _ _ => rfl, fun _ => rfl⟩
    · exact On.fixed (on_univ X) (e.surjective.forall.2 (by simp))
    · rw [← perm_mul]; exact On.congr (on_univ X) (e.surjective.forall.2 (by simp))
    obtain ⟨A, a, o⟩ := exists_on X
    exact ⟨_, a.image (column e), fun g k => On.fixed o (e.surjective.forall.2 fun ⟨s, c⟩ m => by simpa using k _ ⟨_, m, rfl⟩)⟩
  refine ⟨K, @Tensor.mk K s fun x y => ?_, c, i, j, h, k⟩
  have := Tensor.rk_tens (h.on_iff.2 x) (h.on_iff.2 y)
  rwa [tens, ← Lax.map_left, ← Lax.map_right, ← Hom.map_inf, i.rk_eq, i.rk_eq, i.rk_eq] at this

def SwapsColumns (P : Class L) : Prop := ∀ (g : Laurent.Sym) (T : Set Site), T.Countable → (∀ s ∈ T, g s = s) → ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, P X →
  ∃ θ : Op L, P θ.graph ∧ IsUnit θ ∧ Lies (column e ⁻¹' Tᶜ) θ ∧ turn θ.graph X = perm (shift e fun _ => g) X

variable {e} {P : Class L} [IsRich L]

theorem SwapsColumns.exists_field (h : SwapsColumns e P) (m : Emb L L) (mem : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), P (m X)) :
    ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (_ : IsRich K) (i : Emb K L) (_ : Emb L K), PermutesColumns e i ∧
      ∀ {ι : Type} [Finite ι] (X : L.Sub ι), P.closure X ↔ ∃ Y, i Y = X := by
  obtain ⟨K, _, _, i, j, r, k⟩ : ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (i : Emb K L) (_ : Emb L K), PermutesColumns e i ∧
      ∀ {ι : Type} [Finite ι] (X : L.Sub ι), P.closure X ↔ ∃ Y, i Y = X := by
    obtain ⟨K, _, _, i, j, r, k⟩ := exists_regroup e L
    let F : SubField K := ⟨P.closure.preimage i.toHom, P.closed_closure.preimage i, fun g X x => show P.closure (i (perm g X)) from
      r g X ▸ map_mem_closure (perm _).continuous x fun Y y => by
        obtain ⟨θ, p, -, -, t⟩ := h g ∅ countable_empty (by simp) y
        change P _ at y ⊢
        rw [← t]; unfold turn pack packAlong; in_class⟩
    refine ⟨F.lin, _, inferInstance, i.comp F.incl.toEmb, F.toLin.compEmb (j.comp m) fun _ _ X => show P.closure (i (j (m X))) by
      rw [k]; exact P.le_closure (mem X), fun g X => by simp [r g], fun X => ⟨fun x => ?_, fun ⟨Y, y⟩ => y ▸ F.incl_mem Y⟩⟩
    exact (F.exists_incl (X := j X) (show P.closure (i (j X)) by rwa [k])).imp fun Y y => by simp [y, k]
  refine ⟨K, _, ‹_›, ⟨fun ι _ _ => ?_, fun g T c f ι _ X _ ε pos => ?_⟩, i, j, r, k⟩
  · obtain ⟨Φ, p, -⟩ := (IsRich.out (k := L)).packings ι
    exact ⟨j Φ, ⟨p.source.elim fun Q e => ⟨j Q, by simpa using congrArg (j ·) e⟩, by simpa using congrArg (j ·) p.target,
      by simpa using congrArg (j ·) p.functional, by simpa using congrArg (j ·) p.injective⟩, trivial⟩
  obtain ⟨Y, y, d⟩ := Class.closure_iff.1 ((k _).2 ⟨X, rfl⟩) _ (half_pos pos)
  obtain ⟨θ, p, u, o, t⟩ := h g T c f y
  obtain ⟨Θ, q⟩ := (k _).1 (P.le_closure p)
  refine ⟨Θ, trivial, r.on_iff.1 (q ▸ Op.lies_iff.1 o), ?_, ?_⟩
  · have := Op.isPacking_iff.1 (Op.isPacking_graph.2 u)
    exact Op.isPacking_iff.2 ⟨⟨⊤, i.eq_iff.1 (by ext; simp [q])⟩, i.eq_iff.1 (by simp [q, this]), i.eq_iff.1 (by simp [q]), i.eq_iff.1 (by simp [q, this])⟩
  have := dist_triangle (Op.turnEmb u (i X)) (Op.turnEmb u Y) (perm (shift e fun _ => g) (i X))
  rw [Emb.dist_eq, Op.turnEmb_apply, Op.turnEmb_apply, t, Emb.dist_eq, dist_comm Y] at this
  rw [← i.dist_eq, map_turn, q, r]; linarith

theorem exists_relation_in [hard : IsHard L] (J : Type) [Finite J] {η : ℝ} (pos : 0 < η) : ∃ n : ℕ, ∀ {C : Type} {e : Site × C ≃ Site} {P : Class L},
    SwapsColumns e P → ∀ m : Emb L L, (∀ {ι : Type} [Finite ι] (X : L.Sub ι), P (m X)) → ∀ u : J → Fin n → Op L, (∀ l a, P (u l a).graph) → ∀ s,
      ∃ r : Relation (column e ⁻¹' {s}) u η, (∀ s a, P.closure (r.q s a).graph) ∧ ∀ s, P.closure (r.Φ s).graph := by
  obtain ⟨k, hard⟩ := hard.out
  refine (exists_relation k J pos).imp fun n main C e P h m mem u p s => ?_
  obtain ⟨K, _, _, _, i, j, reg, k⟩ := h.exists_field m mem
  have this (l a) : ∃ x, Op.mapHom i.toHom x = u l a := by
    obtain ⟨Γ, q⟩ := (k _).1 (P.le_closure (p l a))
    obtain ⟨x, rfl⟩ := (Op.exists_graph (Γ := Γ)).2 ⟨i.eq_iff.1 (by simp [q]), i.eq_iff.1 (by simp [q])⟩
    exact ⟨x, Op.graph_inj.1 (by simpa)⟩
  choose v q using this
  obtain ⟨r⟩ := main (hard.map j) (by simp) (countable_singleton s) v
  have norm (x) : ‖Op.mapHom i.toHom x‖ = ‖x‖ := by simp [← Op.rk_range]
  have mem (x) : P.closure (Op.mapHom i.toHom x).graph := (k _).2 ⟨x.graph, by simp⟩
  refine ⟨⟨r.side, fun s a => Op.mapHom i.toHom (r.q s a), fun s => Op.mapHom i.toHom (r.Φ s), fun s => by exact (r.idem s).map (Op.mapHom i.toHom),
    fun s a => Op.lies_iff.2 (by simpa using reg.on_iff.2 (Op.lies_iff.1 (r.lies s a))), fun d => by rw [r.zero d, map_zero], ?_, ?_, ?_⟩,
    fun _ _ => mem _, fun _ => mem _⟩ <;> simp only [← q, ← map_mul, ← map_sum, ← map_sub, norm, r.corner, r.inverse, r.comm, implies_true]

end FormsAsCovers.Hall.Leibniz
