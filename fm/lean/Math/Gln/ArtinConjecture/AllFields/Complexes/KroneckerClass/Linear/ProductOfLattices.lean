import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Linear.SubspaceLattice
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.Kron.Lin
open ArtinSoluble.Z.K (cob prism cob_cons cob_mul cob_map cob_sub)
open Set
variable {V X L I Γ V' X' L' I' Γ' A M : Type} [TopologicalSpace X] [CompleteLattice L] [Group Γ] [TopologicalSpace X'] [CompleteLattice L'] [Group Γ']
  [CommRing A] [AddCommGroup M] {S : Site V X A} {S' : Site V' X' A} {ker : I → L} {ker' : I' → L'} {n n' : ℕ}

theorem prism_swap {f g : V → V} (h : ∀ v, f (g v) = g (f v)) (c : List V → M) (s) : prism f id (prism g id c) s = -prism g id (prism f id c) s := by
  induction s generalizing c with
  | nil => simp [prism]
  | cons v s ih => simp only [prism, List.map_id, id_eq, ArtinSoluble.Z.K.prism_sub, h, ih]; abel

theorem lattice_cube_eq_zero_of_perm {t t' : List I} (h : t.Perm t') (c : List L → M) (z : kernelCubeValue ker c t' = 0) : kernelCubeValue ker c t = 0 := by
  induction h generalizing c with
  | nil => exact z
  | cons _ _ ih => exact ih _ z
  | swap ξ η t =>
    rw [kernelCubeValue, kernelCubeValue, funext (prism_swap (inf_left_comm (ker ξ) (ker η)) c)]
    exact (addMonoidHom_map_cube ker (-AddMonoidHom.id M) _ t).symm.trans (neg_eq_zero.2 z)
  | trans _ _ a b => exact a c (b c z)

def join (t : List I) (t' : List I') : List (I ⊕ I') := t.map .inl ++ t'.map .inr

theorem exists_join (r : List (I ⊕ I')) : ∃ t t', r.Perm (join t t') := by
  induction r with
  | nil => exact ⟨[], [], .nil⟩
  | cons ξ r ih =>
    obtain ⟨t, t', h⟩ := ih
    rcases ξ with ξ | ξ
    exacts [⟨ξ :: t, t', h.cons _⟩, ⟨t, ξ :: t', (h.cons _).trans List.perm_middle.symm⟩]

variable (ker ker') in
def kerP : I ⊕ I' → L × L' := Sum.elim (fun ξ => (ker ξ, ⊤)) fun ξ => (⊤, ker' ξ)

theorem iInf_kerP (Q : I ⊕ I' → Prop) : ⨅ (ξ) (_ : Q ξ), kerP ker ker' ξ = (⨅ (ξ) (_ : Q (.inl ξ)), ker ξ, ⨅ (ξ) (_ : Q (.inr ξ)), ker' ξ) :=
  eq_of_forall_le_iff fun ⟨F, F'⟩ => by simp [kerP]

theorem exists_join_bot {r : List (I ⊕ I')} (h : ⨅ ξ ∈ r, kerP ker ker' ξ = ⊥) :
    ∃ t t', r.Perm (join t t') ∧ r.length = t.length + t'.length ∧ ⨅ ξ ∈ t, ker ξ = ⊥ ∧ ⨅ ξ ∈ t', ker' ξ = ⊥ := by
  obtain ⟨t, t', p⟩ := exists_join r
  rw [iInf_kerP] at h
  exact ⟨t, t', p, by simp [p.length_eq, join], by simpa [p.mem_iff, join, Prod.ext_iff] using h⟩

def Pos.prod (p : Pos ker) (q : Pos ker') : Pos (kerP ker ker') where
  core := Prod.map p.core q.core
  ok := Sum.elim p.ok q.ok
  mono := p.mono.prodMap q.mono
  le _ := ⟨p.le _, q.le _⟩
  idem _ := Prod.ext (p.idem _) (q.idem _)
  proper := by
    rintro (ξ | ξ) h e
    exacts [p.proper ξ h (congrArg Prod.fst e), q.proper ξ h (congrArg Prod.snd e)]
  cone := by
    rintro W (η | η) good ok le
    · obtain ⟨𝓕, ne, a, b⟩ := p.cone W.1 η (congrArg Prod.fst good) ok le.1
      exact ⟨𝓕.map .inl, inferInstance, Filter.eventually_map.2 (a.mono fun _ h => ⟨h.1, h.2, le_top⟩), fun F g l => Filter.eventually_map.2
        ((b F.1 (congrArg Prod.fst g) l.1).mono fun _ h => Prod.ext h (by simpa [kerP] using congrArg Prod.snd g))⟩
    · obtain ⟨𝓕, ne, a, b⟩ := q.cone W.2 η (congrArg Prod.snd good) ok le.2
      exact ⟨𝓕.map .inr, inferInstance, Filter.eventually_map.2 (a.mono fun _ h => ⟨h.1, le_top, h.2⟩), fun F g l => Filter.eventually_map.2
        ((b F.2 (congrArg Prod.snd g) l.2).mono fun _ h => Prod.ext (by simpa [kerP] using congrArg Prod.fst g) h)⟩

theorem Pos.null_prod (p : Pos ker) (q : Pos ker') (s : List (L × L')) : (p.prod q).Null s ↔ p.Null (s.map Prod.fst) ∨ q.Null (s.map Prod.snd) := by
  have a : (p.prod q).base s = (p.base (s.map Prod.fst), q.base (s.map Prod.snd)) := by
    refine Prod.ext (congrArg p.core (a₁ := (⨅ F ∈ s, F).1) ?_) (congrArg q.core (a₁ := (⨅ F ∈ s, F).2) ?_) <;>
      exact eq_of_forall_le_iff fun F => by simp only [Prod.fst_iInf, Prod.snd_iInf, le_iInf_iff, List.forall_mem_map]
  have b : (p.prod q).Low s ↔ p.Low (s.map Prod.fst) ∨ q.Low (s.map Prod.snd) := by
    simp only [Low, List.forall_mem_map]; simp [prod, kerP]
  simp only [Null, a, b, Ne, Prod.ext_iff, Prod.fst_bot, Prod.snd_bot]; tauto

def Geom.prod (g : Geom S ker n) (g' : Geom S' ker' n') : Geom (S.prod S') (kerP ker ker') (n + n') where
  sub := Prod.map g.sub g'.sub
  vx := Prod.map g.vx g'.vx
  pos y := (g.pos y.1).prod (g'.pos y.2)
  sub_vertex _ := Prod.ext (g.sub_vertex _) (g'.sub_vertex _)
  rank r h := by
    obtain ⟨t, t', -, l, a, b⟩ := exists_join_bot h
    exact l ▸ add_le_add (g.rank t a) (g'.rank t' b)
  allowed _ := ⟨g.allowed _, g'.allowed _⟩
  isOpen := g.isOpen.prod g'.isOpen
  isClosed _ := (g.isClosed _).prod (g'.isClosed _)
  punct _ h := ⟨Prod.ext (g.punct _ h.1).1 (g'.punct _ h.2).1, (g.punct _ h.1).2.elim fun ξ h => ⟨.inl ξ, h⟩⟩
  null y s := by
    refine .trans ?_ ((or_congr (g.null y.1 (s.map Prod.fst)) (g'.null y.2 (s.map Prod.snd))).trans not_and_or.symm)
    simp only [Pos.null_prod, List.map_map]; rfl
  isOpen_admissible := by
    rintro (ξ | ξ)
    exacts [(g.isOpen_admissible ξ).preimage continuous_fst, (g'.isOpen_admissible ξ).preimage continuous_snd]
  open_good F := by simp only [Prod.ext_iff]; exact (g.open_good F.1).prod (g'.open_good F.2)

def Action.Full (α : Action Γ S) : Prop := ∀ γ, (α.v γ, α.x γ, α.χ γ) ∈ S.sym

def Action.prod (α : Action Γ S) (β : Action Γ' S') (a : α.Full) (b : β.Full) : Action (Γ × Γ') (S.prod S') where
  v γ := Prod.map (α.v γ.1) (β.v γ.2)
  x γ := Prod.map (α.x γ.1) (β.x γ.2)
  χ := α.χ.coprod β.χ
  v_one _ := Prod.ext (α.v_one _) (β.v_one _)
  v_mul _ _ _ := Prod.ext (α.v_mul ..) (β.v_mul ..)
  x_one _ := Prod.ext (α.x_one _) (β.x_one _)
  x_mul _ _ _ := Prod.ext (α.x_mul ..) (β.x_mul ..)
  free _ _ h := Prod.ext (α.free _ _ (congrArg Prod.fst h)) (β.free _ _ (congrArg Prod.snd h))
  cont _ := (α.cont _).prodMap (β.cont _)
  dom _ := (α.dom _).prodMap (β.dom _)
  supp γ s y := by
    refine .trans ?_ (and_congr (α.supp γ.1 (s.map Prod.fst) y.1) (β.supp γ.2 (s.map Prod.snd) y.2))
    simp only [Site.prod, List.map_map]; rfl
  sub := by
    rintro _ (⟨g, h, rfl⟩ | ⟨g, h, rfl⟩)
    · obtain ⟨γ, rfl⟩ := α.sub g h
      exact ⟨(γ, 1), by simp [funext_iff, β.v_one, β.x_one]⟩
    · obtain ⟨γ, rfl⟩ := β.sub g h
      exact ⟨(1, γ), by simp [funext_iff, α.v_one, α.x_one]⟩
  gen γ := ⟨(γ.1, 1), (1, γ.2), by simp, .inl ⟨_, a γ.1, by simp [funext_iff, β.v_one, β.x_one]⟩, .inr ⟨_, b γ.2, by simp [funext_iff, α.v_one, α.x_one]⟩⟩

variable {g : Geom S ker n} {g' : Geom S' ker' n'} {α : Action Γ S} {β : Action Γ' S'} (k : Compat g α) (k' : Compat g' β)

def Compat.prod (a : α.Full) (b : β.Full) : Compat (g.prod g') (α.prod β a b) where
  e γ := ⟨(k.e γ.1).toEquiv.prodCongr (k'.e γ.2).toEquiv, and_congr (k.e γ.1).le_iff_le (k'.e γ.2).le_iff_le⟩
  a γ := Sum.map (k.a γ.1) (k'.a γ.2)
  sub _ _ := Prod.ext (k.sub ..) (k'.sub ..)
  ker_a γ := by
    rintro (ξ | ξ)
    exacts [Prod.ext (k.ker_a ..) (k'.e γ.2).map_top.symm, Prod.ext (k.e γ.1).map_top.symm (k'.ker_a ..)]
  ok γ y := by
    rintro (ξ | ξ)
    exacts [k.ok _ _ ξ, k'.ok _ _ ξ]
  core _ _ _ := Prod.ext (k.core ..) (k'.core ..)

theorem gen_join (t t') : (g.prod g').gen (join t t') ⊆ g.gen t ×ˢ g'.gen t' := fun y h => by
  refine ⟨⟨fun ξ m => h.1 (.inl ξ) (by simpa [join]), fun T s => ?_⟩, fun ξ m => h.1 (.inr ξ) (by simpa [join]), fun T s => ?_⟩
  · have := h.2 (.inl '' T) (by simpa [join] using s)
    simp only [iInf_kerP, Sum.inl_injective.mem_set_image] at this
    exact congrArg Prod.fst this
  · have := h.2 (.inr '' T) (by simpa [join] using s)
    simp only [iInf_kerP, Sum.inr_injective.mem_set_image] at this
    exact congrArg Prod.snd this

theorem cob_cup (a b : List V → A) (hb : ∀ s, cob b s = 0) (s : List V) (l : n + 2 ≤ s.length) :
    cob (fun s => a (s.take (n + 1)) * b (s.drop n)) s = cob a (s.take (n + 2)) * b (s.drop (n + 1)) := by
  induction n generalizing a s with
  | zero =>
    obtain _ | ⟨x, _ | ⟨y, s⟩⟩ := s <;> simp at l
    have := sub_eq_zero.1 (cob_cons.symm.trans (hb (x :: y :: s)))
    rw [cob_cons]
    simp only [List.take_succ_cons, List.take_zero, List.drop_zero, cob_mul, ← this]
    simp [cob_cons, sub_mul]
  | succ n ih =>
    obtain _ | ⟨x, s⟩ := s
    · simp at l
    simp only [cob_cons, List.take_succ_cons, List.drop_succ_cons, ih (fun t => a (x :: t)) s (by simpa using l), sub_mul]

theorem isCocycle_comb {c c'} (h : S.IsCocycle n c) (h' : S.IsCocycle n c') (u : A) : S.IsCocycle n fun s U => c s U - u * c' s U where
  nil := by ext; simp [h.nil, h'.nil]
  dist s a := (h.dist s a).sub ((h'.dist s a).const_mul u)
  supp s U a t d := by simp [h.supp s U a t d, h'.supp s U a t d]
  sym g m s U a t := by linear_combination h.sym g m s U a t - u * h'.sym g m s U a t
  deg s l := by ext; simp [h.deg s l, h'.deg s l]
  closed s U a t := by simp [cob_sub, cob_mul, h.closed s U a t, h'.closed s U a t]

variable [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [T2Space X'] [LocallyCompactSpace X'] [TotallyDisconnectedSpace X']

theorem Compat.isExact_prod (a : α.Full) (b : β.Full) {t₀ t₀'} (tr : ∀ t : List I, t.length = n → ⨅ ξ ∈ t, ker ξ = ⊥ → ∃ γ, t.map (k.a γ) = t₀)
    (tr' : ∀ t : List I', t.length = n' → ⨅ ξ ∈ t, ker' ξ = ⊥ → ∃ γ, t.map (k'.a γ) = t₀') {c} (h : (S.prod S').IsCocycle (n + n') c)
    (z : ∀ U U', IsTest (S.dom ∩ g.gen t₀) U → IsTest (S'.dom ∩ g'.gen t₀') U' → (g.prod g').cu c (join t₀ t₀') (U ×ˢ U') = 0) :
    (S.prod S').IsExact c := by
  refine (g.prod g').isExact (α.prod β a b) le_rfl h fun _ r W l bot w s => ?_
  obtain ⟨t, t', p, l', b₁, b₂⟩ := exists_join_bot bot
  have := g.rank t b₁
  have := g'.rank t' b₂
  obtain ⟨γ, e⟩ := tr t (by omega) b₁
  obtain ⟨δ, e'⟩ := tr' t' (by omega) b₂
  have s : W ⊆ (g.prod g').gen (join t t') := fun y m => Pos.Gen.anti (s m) p.symm.subset
  have mp : (join t t').map ((k.prod k' a b).a (γ, δ)) = join t₀ t₀' := by simp only [← e, ← e', join, List.map_append, List.map_map]; rfl
  have s' := (k.prod k' a b).gen (γ, δ) s
  have key := (k.prod k' a b).cube_twist (γ, δ) ((g.prod g').raw h) (p.length_eq ▸ l) w s
  have w' := (α.prod β a b).test (γ, δ) w
  rw [mp] at s' key
  rw [IsDist.ext_prod (((g.prod g').isDist_cube₂ (fun s => (((g.prod g').raw h).mem s).1) _).mono (Set.prod_mono inter_subset_left inter_subset_left))
    .zero (w'.of_sub ((subset_inter w'.3 (s'.trans (gen_join _ _))).trans prod_inter_prod.subset)) fun U U' u u' _ => z U U' u u', mul_zero] at key
  rw [Geom.geom_cube_apply] at key ⊢
  simp only [(g.prod g').tw_eq _ h _ _ _ w] at key
  exact lattice_cube_eq_zero_of_perm p _ key

variable (g g') in
include g g' in
theorem exists_cup (a : α.Full) (b : β.Full) {m m' c c'} (h : S.IsCocycle m c) (h' : S'.IsCocycle m' c') :
    ∃ p, (S.prod S').IsCocycle (m + m') p ∧ ∀ s U U', IsTest S.dom U → IsTest S'.dom U' →
      p s (U ×ˢ U') = c ((s.take (m + 1)).map Prod.fst) U * c' ((s.drop m).map Prod.snd) U' := by
  have (s : List (V × V')) : ∃ p : Set (X × X') → A, (s.length ≠ m + m' + 1 → p = 0) ∧ IsDist (S.dom ×ˢ S'.dom) p ∧
      ∀ U U', IsTest S.dom U → IsTest S'.dom U' → p (U ×ˢ U') = c ((s.take (m + 1)).map Prod.fst) U * c' ((s.drop m).map Prod.snd) U' := by
    by_cases l : s.length = m + m' + 1
    · exact ((h.dist _ (g.allowed _)).exists_prod (h'.dist _ (g'.allowed _))).imp fun p k => ⟨fun k => (k l).elim, k⟩
    · exact ⟨0, fun _ => rfl, IsDist.zero, by rw [h'.deg _ (by simp; omega)]; simp⟩
  choose p deg dist val using this
  refine ⟨p, ⟨⟨deg _ (by simp), fun s _ => dist s, fun s W _ w d => (dist s).ext_prod .zero w fun U U' u u' sub => ?_, fun σ hσ s W _ w => ?_⟩,
    deg, fun s W _ w => ?_⟩, val⟩
  · rw [val s U U' u u']
    rcases Set.disjoint_prod.1 (d.mono_left sub) with d | d
    · exact mul_eq_zero_of_left (h.supp _ U (g.allowed _) u (d.mono_right (g.supp_mono (List.map_subset _ (List.take_subset _ _))))) _
    · exact mul_eq_zero_of_right _ (h'.supp _ U' (g'.allowed _) u' (d.mono_right (g'.supp_mono (List.map_subset _ (List.drop_subset _ _)))))
  · obtain ⟨γ, rfl⟩ := (α.prod β a b).sub σ hσ
    refine (((dist _).image ((α.prod β a b).homeo γ) ((α.prod β a b).dom γ)).const_mul _).ext_prod (dist s) w fun U U' u u' _ => ?_
    change α.χ γ.1 * β.χ γ.2 * p (s.map (Prod.map (α.v γ.1) (β.v γ.2))) (Prod.map (α.x γ.1) (β.x γ.2) '' _) = _
    rw [prodMap_image_prod, val _ _ _ (α.test _ u) (β.test _ u'), val s U U' u u', ← g.tw_eq α h γ.1 _ U u, ← g'.tw_eq β h' γ.2 _ U' u']
    simp [Action.tw, Function.comp_def]; ring
  rcases ne_or_eq s.length (m + m' + 2) with l | l
  · exact cob_eq_zero fun t _ _ => congrFun (deg t (by omega)) W
  refine (IsDist.cob fun t _ => dist t).ext_prod .zero w fun U U' u u' _ => ?_
  simp only [val _ U U' u u']
  rw [cob_cup (fun s => c (s.map Prod.fst) U) (fun s => c' (s.map Prod.snd) U')
    (fun s => (cob_map _ (c' · U') s).symm.trans (h'.closed _ _ (g'.allowed _) u')) s (by omega),
    ← cob_map _ (c · U), h.closed _ _ (g.allowed _) u, zero_mul]

end ArtinAllFields.Kron.Lin
