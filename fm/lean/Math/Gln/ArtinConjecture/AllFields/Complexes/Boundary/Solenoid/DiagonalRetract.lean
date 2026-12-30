import Gln.ArtinConjecture.AllFields.Chains.Cuts.Flags
noncomputable section
open Function
namespace ArtinAllFields.Bd.Sol
open Ch Ch.Cut
variable {G G' G'' I J J' : Type} [Group G] [Group G'] [Group G'']

def pb (𝔉 : Fib G I) (𝔊 : Fib G' J) (q : G → G') : Fib G (I × J) :=
  ⟨fun γ v => (𝔉.act γ v.1, 𝔊.act (q γ) v.2), fun r => 𝔊.ok (r.map Prod.snd), fun r => 𝔊.bd (r.map Prod.snd)⟩

structure Retr (𝔉 : Fib G I) (𝔊 : Fib G' J) (q : G → G') (π : I → J) : Prop where
  mor : Mor 𝔉 𝔊 q π
  back : ∃ σ, Mor (pb 𝔉 𝔊 q) 𝔉 id σ ∧ ∀ s, 𝔉.ok s → 𝔉.ok (s.map (fun i => σ (i, π i)) ++ s) ∧ (𝔉.bd s → 𝔉.bd (s.map (fun i => σ (i, π i)) ++ s))

theorem Retr.swap {𝔉 : Fib G I} {𝔊 : Fib G' J} {ℌ : Fib G'' J'} {q π} (h : Retr 𝔉 (𝔊.prod ℌ) q π) :
    Retr 𝔉 (ℌ.prod 𝔊) (fun γ => (q γ).swap) fun i => (π i).swap := by
  obtain ⟨m, σ, k, n⟩ := h
  refine ⟨⟨fun γ i => congrArg Prod.swap (m.act γ i), fun s a b => ?_, fun s a b c => ?_⟩, fun v => σ (v.1, v.2.swap),
    ⟨fun γ v => k.act γ (v.1, v.2.swap), fun s => ?_, fun s => ?_⟩, n⟩
  · simpa [comp_def, and_comm] using m.ok s a b
  · simpa [comp_def, or_comm] using m.bd s a b c
  · simpa [pb, comp_def, and_comm, -and_imp] using k.ok (s.map fun v => (v.1, v.2.swap))
  · simpa [pb, comp_def, and_comm, or_comm, -and_imp] using k.bd (s.map fun v => (v.1, v.2.swap))

variable {K : Type} [Field K] {N a c : ℕ}

structure Part {F : CoordSubspace K N} (A B : CoordSubspace K N) (q : par F → GeneralLinearOver K a) (φ : CoordSubspace K N →o CoordSubspace K a) : Prop where
  le : ∀ {E E'}, E ∈ Set.Icc A B → E' ∈ Set.Icc A B → φ E ≤ φ E' → E ≤ E'
  surj : ∀ E', ∃ E ∈ Set.Icc A B, φ E = E'
  eqv : ∀ (γ : par F) E, φ (CoordSubspace.move γ.1 E) = CoordSubspace.move (q γ) (φ E)

theorem Part.ends {F A B E : CoordSubspace K N} {q : par F → GeneralLinearOver K a} {φ} (h : Part A B q φ) (m : E ∈ Set.Icc A B) : (φ E = ⊥ ↔ E = A) ∧ (φ E = ⊤ ↔ E = B) := by
  obtain ⟨x, i, b⟩ := h.surj ⊥
  obtain ⟨y, j, t⟩ := h.surj ⊤
  exact ⟨⟨fun e => (h.le m ⟨le_rfl, m.1.trans m.2⟩ (by simp [e])).antisymm m.1, fun e => eq_bot_mono (φ.mono (e.trans_le i.1)) b⟩,
    fun e => m.2.antisymm (h.le ⟨m.1.trans m.2, le_rfl⟩ m (by simp [e])), fun e => eq_top_mono (φ.mono (j.2.trans e.ge)) t⟩

theorem move_bij (γ : GeneralLinearOver K N) : Bijective (CoordSubspace.move γ) := (Submodule.orderIsoMapComap γ.toLin.toLinearEquiv).bijective

theorem mem_smul {γ : GeneralLinearOver K N} {v : FibreVertex₂ K N} {E i} : (CoordSubspace.move γ E, i) ∈ (γ • v).fl ↔ (E, i) ∈ v.fl :=
  ((move_bij γ).1.prodMap injective_id).mem_set_image (a := (E, i))

theorem retr {F : CoordSubspace K N} {q₁ : par F → GeneralLinearOver K a} {q₂ : par F → GeneralLinearOver K c} {φ₁ φ₂} (h₁ : Part ⊥ F q₁ φ₁) (h₂ : Part F ⊤ q₂ φ₂) (a0 : 0 < a) (c0 : 0 < c)
    (sum : N = a + c) (w₁ w₂ : ℕ →o ℕ) (e₁ : ∀ i, w₁ i = min i a) (e₂ : ∀ i, w₂ i = min (i - a) (c + 1)) (g₁ : GeneralLinearOver K N → GeneralLinearOver K a) (g₂ : GeneralLinearOver K N → GeneralLinearOver K c)
    (f₁ : ∀ (γ : par F) g, g₁ (γ.1 * g) = q₁ γ * g₁ g) (f₂ : ∀ (γ : par F) g, g₂ (γ.1 * g) = q₂ γ * g₂ g) :
    Retr (cut N F a) ((fib K a a).prod (fib K c c)) (fun γ => (q₁ γ, q₂ γ)) fun v => (v.map g₁ (φ₁.prodMap w₁), v.map g₂ (φ₂.prodMap w₂)) := by
  have act {a : ℕ} {A B} {q : par F → GeneralLinearOver K a} {φ} (h : Part A B q φ) {g : GeneralLinearOver K N → GeneralLinearOver K a} (f : ∀ (γ : par F) x, g (γ.1 * x) = q γ * g x) (w : ℕ →o ℕ) (γ : par F)
      (v : FibreVertex₂ K N) : (γ.1 • v).map g (φ.prodMap w) = q γ • v.map g (φ.prodMap w) := Vx.ext (f γ _) (Set.image_comm fun x => Prod.ext (h.eqv γ _) rfl)
  let π (v : FibreVertex₂ K N) : FibreVertex₂ K a × FibreVertex₂ K c := (v.map g₁ (φ₁.prodMap w₁), v.map g₂ (φ₂.prodMap w₂))
  have d₁ {s : List (FibreVertex₂ K N)} {E i j} (h : Shares s (E, i)) (e : min i a = j) : Shares ((s.map π).map Prod.fst) (φ₁ E, j) :=
    List.forall_mem_map.2 (List.forall_mem_map.2 fun v m => ⟨_, h v m, Prod.ext rfl ((e₁ i).trans e)⟩)
  have d₂ {s : List (FibreVertex₂ K N)} {E i j} (h : Shares s (E, i)) (e : min (i - a) (c + 1) = j) : Shares ((s.map π).map Prod.snd) (φ₂ E, j) :=
    List.forall_mem_map.2 (List.forall_mem_map.2 fun v m => ⟨_, h v m, Prod.ext rfl ((e₂ i).trans e)⟩)
  refine ⟨⟨fun γ v => Prod.ext (act h₁ f₁ _ γ v) (act h₂ f₂ _ γ v), fun s _ o => ⟨fun i l u => ?_, fun i l u => ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨E, h⟩ := o.1 i l (by omega); exact ⟨_, d₁ h (by omega)⟩
  · obtain ⟨E, h⟩ := o.1 (a + i) (by omega) (by omega); exact ⟨_, d₂ h (by omega)⟩
  · rintro s n o ⟨⟨E, i⟩, h, k : i = 0 ∨ i = a ∨ i = N, x, y, z⟩
    obtain ⟨l, u : i ≤ a⟩ | ⟨l, u : a ≤ i⟩ := (s.head n).chain.total (h _ (s.head_mem n)) (o.2 _ (s.head_mem n))
    · have e := h₁.ends ⟨bot_le, l⟩
      exact .inl ⟨φ₁ E, (show i = 0 ∨ i = a by omega).imp (fun j => ⟨fun t => x (Prod.ext (e.1.1 t) j), d₁ h (by omega)⟩)
        fun j => ⟨fun t => y (Prod.ext (e.2.1 t) j), d₁ h (by omega)⟩⟩
    · have e := h₂.ends ⟨l, le_top⟩
      exact .inr ⟨φ₂ E, (show i = a ∨ i = N by omega).imp (fun j => ⟨fun t => y (Prod.ext (e.1.1 t) j), d₂ h (by omega)⟩)
        fun j => ⟨fun t => z (Prod.ext (e.2.1 t) j), d₂ h (by omega)⟩⟩
  obtain ⟨σ, σg, σf⟩ : ∃ σ : FibreVertex₂ K N × FibreVertex₂ K a × FibreVertex₂ K c → FibreVertex₂ K N, (∀ v, (σ v).g = v.1.g) ∧ ∀ {v E i}, (E, i) ∈ (σ v).fl ↔
      (E, i) = (F, a) ∨ (E, i) ≤ (F, a) ∧ (φ₁ E, i) ∈ v.2.1.fl ∨ (F, a) ≤ (E, i) ∧ (φ₂ E, i - a) ∈ v.2.2.fl := by
    refine ⟨fun v => ⟨v.1.g, {x | x = (F, a) ∨ x ≤ (F, a) ∧ (φ₁ x.1, x.2) ∈ v.2.1.fl ∨ (F, a) ≤ x ∧ (φ₂ x.1, x.2 - a) ∈ v.2.2.fl}, ?_⟩, fun _ => rfl, Iff.rfl⟩
    rintro x (rfl | ⟨i, j⟩ | ⟨i, j⟩) y (rfl | ⟨k, l⟩ | ⟨k, l⟩) -
    exacts [.inl le_rfl, .inr k, .inl k, .inl i,
      (v.2.1.chain.total j l).imp (fun h => ⟨h₁.le ⟨bot_le, i.1⟩ ⟨bot_le, k.1⟩ h.1, h.2⟩) fun h => ⟨h₁.le ⟨bot_le, k.1⟩ ⟨bot_le, i.1⟩ h.1, h.2⟩,
      .inl (i.trans k), .inr i, .inr (k.trans i), (v.2.2.chain.total j l).imp (fun h => ⟨h₂.le ⟨i.1, le_top⟩ ⟨k.1, le_top⟩ h.1,
        (Nat.sub_le_sub_iff_right k.2).1 h.2⟩) fun h => ⟨h₂.le ⟨k.1, le_top⟩ ⟨i.1, le_top⟩ h.1, (Nat.sub_le_sub_iff_right i.2).1 h.2⟩]
  have u₁ {s : List (FibreVertex₂ K N × FibreVertex₂ K a × FibreVertex₂ K c)} {E' i} (h : Shares ((s.map Prod.snd).map Prod.fst) (E', i)) (l : i ≤ a) :
      ∃ E, Shares (s.map σ) (E, i) ∧ (E' = ⊥ ↔ E = ⊥) ∧ (E' = ⊤ ↔ E = F) := by
    obtain ⟨E, m, rfl⟩ := h₁.surj E'
    exact ⟨E, List.forall_mem_map.2 fun v j => σf.2 (.inr (.inl ⟨⟨m.2, l⟩, h _ (List.mem_map_of_mem (List.mem_map_of_mem j))⟩)), h₁.ends m⟩
  have u₂ {s : List (FibreVertex₂ K N × FibreVertex₂ K a × FibreVertex₂ K c)} {E' j} (h : Shares ((s.map Prod.snd).map Prod.snd) (E', j)) (i : ℕ) (l : i = a + j) :
      ∃ E, Shares (s.map σ) (E, i) ∧ (E' = ⊥ ↔ E = F) ∧ (E' = ⊤ ↔ E = ⊤) := by
    obtain ⟨E, m, rfl⟩ := h₂.surj E'
    obtain ⟨le, rfl⟩ : a ≤ i ∧ j = i - a := by omega
    exact ⟨E, List.forall_mem_map.2 fun v j => σf.2 (.inr (.inr ⟨⟨m.1, le⟩, h _ (List.mem_map_of_mem (List.mem_map_of_mem j))⟩)), h₂.ends m⟩
  refine ⟨σ, ⟨fun γ v => ?_, fun s _ o => ⟨fun i l u => ?_, List.forall_mem_map.2 fun _ _ => σf.2 (.inl rfl)⟩, ?_⟩, fun s o => ?_⟩
  · change σ (γ.1 • v.1, q₁ γ • v.2.1, q₂ γ • v.2.2) = γ.1 • σ v
    refine Vx.ext ((σg _).trans (congrArg (γ.1 * ·) (σg v).symm)) (Set.ext fun ⟨E, i⟩ => ?_)
    obtain ⟨E, rfl⟩ := (move_bij γ.1).2 E
    have le (A B : CoordSubspace K N) : CoordSubspace.move γ.1 A ≤ CoordSubspace.move γ.1 B ↔ A ≤ B := (Submodule.orderIsoMapComap γ.1.toLin.toLinearEquiv).le_iff_le
    have x := le E F; have y := le F E
    rw [show CoordSubspace.move γ.1 F = F from γ.2] at x y
    simp only [mem_smul, σf, h₁.eqv, h₂.eqv, le_antisymm_iff, Prod.mk_le_mk, x, y]
  · obtain k | rfl | k := lt_trichotomy i a
    · obtain ⟨E, h⟩ := o.1 i l k; exact (u₁ h k.le).imp fun _ => And.left
    · exact ⟨F, List.forall_mem_map.2 fun _ _ => σf.2 (.inl rfl)⟩
    · obtain ⟨E, h⟩ := o.2 (i - a) (by omega) (by omega); exact (u₂ h i (by omega)).imp fun _ => And.left
  · rintro s - - (⟨E', ⟨n, h⟩ | ⟨n, h⟩⟩ | ⟨E', ⟨n, h⟩ | ⟨n, h⟩⟩) <;>
      [obtain ⟨E, k, e⟩ := u₁ h a0.le; obtain ⟨E, k, e⟩ := u₁ h le_rfl; obtain ⟨E, k, e⟩ := u₂ h a rfl; obtain ⟨E, k, e⟩ := u₂ h N sum] <;>
      exact ⟨_, k, by clear * - n e a0 c0 sum; grind⟩
  have keep {x : CoordSubspace K N × ℕ} (h : Shares s x) (l : x.2 ≤ N) : Shares (s.map (fun i => σ (i, π i)) ++ s) x :=
    shares_append.2 ⟨List.forall_mem_map.2 fun v m => σf.2 (.inr ((v.chain.total (h v m) (o.2 v m)).imp
      (fun k => ⟨k, x, h v m, Prod.ext rfl ((e₁ _).trans (min_eq_left k.2))⟩) fun k => ⟨k, x, h v m, Prod.ext rfl ((e₂ _).trans (min_eq_left (by omega)))⟩)), h⟩
  exact ⟨⟨fun i l u => (o.1 i l u).imp fun E h => keep h u.le, keep o.2 (by dsimp only; omega)⟩, fun ⟨x, h, k, r⟩ => ⟨x, keep h (by omega), k, r⟩⟩

end ArtinAllFields.Bd.Sol
