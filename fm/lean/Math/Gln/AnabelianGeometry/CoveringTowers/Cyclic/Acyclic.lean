import Gln.AnabelianGeometry.CoveringTowers.Cyclic.QuasiRegular

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Acyclic

variable {A U V W X : Type} [CommRing A] [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup X] [Module A X]

theorem mem_iff_repr {ι : Type} (e : Module.Basis ι A W) {I : Ideal A} {w : W} :
    w ∈ I • (⊤ : Submodule A W) ↔ ∀ i, e.repr w i ∈ I := by
  refine ⟨fun h i => by simpa using map_mem_smul_top (e.coord i) h, fun h => ?_⟩
  rw [← e.linearCombination_repr w]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (h i) trivial

theorem exists_lift [Module.Projective A W] (g : U →ₗ[A] V) (k : W →ₗ[A] V) (h : ∀ w, ∃ u, g u = k w) :
    ∃ l : W →ₗ[A] U, ∀ w, g (l w) = k w := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g.rangeRestrict
    (k.codRestrict (LinearMap.range g) h) g.surjective_rangeRestrict
  exact ⟨l, fun w => congrArg Subtype.val (LinearMap.congr_fun hl w)⟩

def Kills (I : Ideal A) (g : U →ₗ[A] V) (h : V →ₗ[A] W) (ψ : V → V) : Prop :=
  ∀ y, h y ∈ I • (⊤ : Submodule A W) → ∃ u, ψ y - g u ∈ I • (⊤ : Submodule A V)

def IsSplit (s : A) (h : V →ₗ[A] W) : Prop := ∃ k : W →ₗ[A] V, ∀ y, h (k (h y)) = s • h y

variable {I : Ideal A} {g : U →ₗ[A] V} {h : V →ₗ[A] W} {k : W →ₗ[A] X} {f s : A}

theorem kills_bot {ψ : V → V} : Kills ⊥ g h ψ ↔ ∀ y, h y = 0 → ∃ u, g u = ψ y := by
  simp [Kills, sub_eq_zero, eq_comm (a := g _)]

theorem IsSplit.down [Module.Projective A V] {n : ℕ} (hs : IsSplit (f ^ n) h) (hg : ∀ u, h (g u) = 0)
    (hf : ∀ y, h y = 0 → ∃ u, g u = f • y) :
    IsSplit (f ^ (n + 1)) g ∧ ∀ m, n < m → ∀ I, Kills I g h (f ^ m • ·) := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := exists_lift g (f • (f ^ n • LinearMap.id - k ∘ₗ h)) fun y =>
    hf (f ^ n • y - k (h y)) (by simp [hk])
  refine ⟨⟨l, fun u => by simp [hl, hg, pow_succ', mul_smul]⟩, fun m hm I y hy => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hm
  refine ⟨f ^ m • l y, ?_⟩
  convert Submodule.smul_mem _ (f ^ m * f) (map_mem_smul_top k hy) using 1
  simp only [map_smul, hl, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply]
  module

theorem Kills.bockstein [Module.Free A W] {ψ : V → V} {ψ' : W →ₗ[A] W}
    (H : Kills (Ideal.span {f} ⊔ I) g h ψ) (hg : ∀ u, h (g u) = 0) (hψ : ∀ y, ψ' (h y) = h (ψ y))
    (hf : ∀ a, f * a ∈ I → a ∈ I) {z : W} {y : V} (hz : f • z - h y ∈ I • (⊤ : Submodule A W)) :
    ∃ y', ψ' z - h y' ∈ I • (⊤ : Submodule A W) := by
  obtain ⟨u, hu⟩ := H y (by
    rw [Submodule.sup_smul, ← sub_sub_cancel (f • z) (h y)]
    exact Submodule.sub_mem_sup (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self f) trivial) hz)
  rw [Submodule.sup_smul, Submodule.ideal_span_singleton_smul] at hu
  obtain ⟨_, ⟨y', -, rfl⟩, w, hw, e⟩ := Submodule.mem_sup.1 hu
  have e : h (ψ y) = f • h y' + h w := by simpa [hg] using (congrArg h e).symm
  have : f • (ψ' z - h y') ∈ I • (⊤ : Submodule A W) := by
    convert add_mem (map_mem_smul_top ψ' hz) (map_mem_smul_top h hw) using 1
    rw [map_sub, hψ, e, map_smul]
    module
  refine ⟨y', ?_⟩
  rw [mem_iff_repr (Module.Free.chooseBasis A W)] at this ⊢
  exact fun i => hf _ (by simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using this i)

def IsDeep {ι : Type} (f : ι → A) : ℕ → Ideal A → Prop
  | 0, _ => True
  | n + 1, I => ∃ i, (∀ a, f i * a ∈ I → a ∈ I) ∧ IsDeep f n (Ideal.span {f i} ⊔ I)

theorem isDeep_span {ι : Type} [DecidableEq ι] {x : Option ι → A} (hx : IsRegularFamily A x)
    (t : Finset ι) (s : Finset (Option ι)) (hs : ∀ i ∈ t, some i ∉ s) :
    IsDeep (fun i => x (some i)) t.card (Ideal.span (x '' s)) := by
  induction t using Finset.induction_on generalizing s with
  | empty => trivial
  | insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    refine ⟨i, isRegularFamily_self_iff.1 hx s _ (hs i (by simp)), ?_⟩
    simpa [Set.image_insert_eq, Ideal.span_insert] using ih (insert (some i) s) (by grind)

theorem kills_succ [Module.Free A W] {ι : Type} {f : ι → A} {n : ℕ} {ψ : V → V} (ψ' : W →ₗ[A] W)
    (H : ∀ I, IsDeep f n I → Kills I g h ψ) (hg : ∀ u, h (g u) = 0) (hψ : ∀ y, ψ' (h y) = h (ψ y))
    (hf : ∀ i I, Kills I h k (f i • ·)) (I : Ideal A) (hI : IsDeep f (n + 1) I) : Kills I h k ψ' := by
  obtain ⟨i, hi, hI⟩ := hI
  intro z hz
  obtain ⟨y, hy⟩ := hf i I z hz
  exact (H _ hI).bockstein hg hψ hi hy

theorem acyclic {Y : Type} [AddCommGroup Y] [Module A Y] [Module.Free A U] [Module.Free A V]
    [Module.Free A W] [Module.Free A X] {p : A} {f : Fin 4 → A}
    (hf : IsRegularFamily A fun o : Option _ => o.elim p f) (d₀ : A →ₗ[A] U) (d₁ : U →ₗ[A] V)
    (d₂ : V →ₗ[A] W) (d₃ : W →ₗ[A] X) (d₄ : X →ₗ[A] Y) (c₁ : ∀ y, d₁ (d₀ y) = 0)
    (c₂ : ∀ y, d₂ (d₁ y) = 0) (c₃ : ∀ y, d₃ (d₂ y) = 0) (c₄ : ∀ y, d₄ (d₃ y) = 0)
    (t₀ : ∀ y, d₀ y = 0 → y = 0) (t₁ : ∀ y, d₁ y = 0 → ∃ u, d₀ u = y)
    (t₂ : ∀ i y, d₂ y = 0 → ∃ u, d₁ u = f i • y) (t₃ : ∀ i y, d₃ y = 0 → ∃ u, d₂ u = f i • y)
    (t₄ : ∀ i y, d₄ y = 0 → ∃ u, d₃ u = f i • y) (hs : ∀ i, IsSplit (f i) d₄) :
    (∀ y, d₂ y = 0 → ∃ u, d₁ u = y) ∧ (∀ y, d₃ y = 0 → ∃ u, d₂ u = y) ∧
      (∀ z y, d₃ y = p • z → ∃ y', d₃ y' = z) ∧
      ∀ (Φ₃ : Module.End A W) (Φ₄ : Module.End A X), (∀ y, Φ₄ (d₃ y) = d₃ (Φ₃ y)) →
        ∃ β : A, ∀ z, d₄ z = 0 → ∃ y, d₃ y = Φ₄ z - β • z := by
  have s₄ i := IsSplit.down (n := 1) (by simpa using hs i) c₄ (t₄ i)
  have s₃ i := (s₄ i).1.down c₃ (t₃ i)
  have s₂ i := (s₃ i).1.down c₂ (t₂ i)
  have s₁ i := (s₂ i).1.down c₁ fun y hy => t₁ _ (by simp [hy])
  have s₀ i := (s₁ i).1.down (g := (0 : Unit →ₗ[A] A)) (by simp) fun y hy => ⟨0, by simp [t₀ y hy]⟩
  have k₀ i := (s₀ i).2 6 (by norm_num)
  have k₁ i := (s₁ i).2 6 (by norm_num)
  have k₂ i := (s₂ i).2 6 (by norm_num)
  have k₃ i := (s₃ i).2 6 (by norm_num)
  have k₄ i := (s₄ i).2 6 (by norm_num)
  have deep := isDeep_span (hf.pow fun o => o.elim 1 fun _ => 6)
  have deep₃ : IsDeep (fun i => f i ^ 6) 3 ⊥ := by simpa using deep {0, 1, 2} ∅ (by simp)
  have deep₄ : IsDeep (fun i => f i ^ 6) 4 ⊥ := by simpa using deep .univ ∅ (by simp)
  have deep₅ : IsDeep (fun i => f i ^ 6) 4 (Ideal.span {p} ⊔ ⊥) := by
    simpa using deep .univ {none} (by simp)
  have e₀ := kills_succ (n := 0) (g := (.id : Unit →ₗ[A] Unit)) (h := (0 : Unit →ₗ[A] A))
    (ψ := id) .id (fun _ _ y _ => ⟨y, zero_mem _⟩) (fun _ => rfl) (fun _ => rfl) k₀
  have e₁ := kills_succ .id e₀ (by simp) (fun _ => rfl) k₁
  have e₂ := kills_succ .id e₁ c₁ (fun _ => rfl) k₂
  have e₃ := kills_succ .id e₂ c₂ (fun _ => rfl) k₃
  have x₂ := kills_bot.1 (e₂ _ deep₃)
  have x₃ := kills_bot.1 (e₃ _ deep₄)
  refine ⟨x₂, x₃, fun z y hy => ?_, fun Φ₃ Φ₄ h₃ => ?_⟩
  · obtain ⟨y', hy'⟩ := (e₃ _ deep₅).bockstein (ψ' := .id) c₃ (fun _ => rfl)
      (by simpa using isRegularFamily_self_iff.1 hf ∅ none) (z := z) (y := y) (by simp [hy])
    exact ⟨y', Eq.symm (by simpa [sub_eq_zero] using hy')⟩
  obtain ⟨Φ₂, h₂⟩ := exists_lift d₂ (Φ₃ ∘ₗ d₂) fun y => x₃ _ (by simp [← h₃, c₃])
  obtain ⟨Φ₁, h₁⟩ := exists_lift d₁ (Φ₂ ∘ₗ d₁) fun y => x₂ _ (by simp [h₂, c₂])
  obtain ⟨β, h₀⟩ := t₁ (Φ₁ (d₀ 1)) (by simp [h₁, c₁])
  have lin (y : A) : d₀ y = y • d₀ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  have m₁ := kills_succ (n := 0) (g := (0 : Unit →ₗ[A] A)) (h := d₀) (ψ := 0) (Φ₁ - β • .id)
    (fun _ _ _ _ => ⟨0, by simp⟩) (by simp) (fun y => by rw [lin y, map_smul]; simp [← h₀, lin β]) k₁
  have m₂ := kills_succ (Φ₂ - β • .id) m₁ c₁ (fun y => by simp [h₁]) k₂
  have m₃ := kills_succ (Φ₃ - β • .id) m₂ c₂ (fun y => by simp [h₂]) k₃
  have m₄ := kills_succ (Φ₄ - β • .id) m₃ c₃ (fun y => by simp [h₃]) k₄
  exact ⟨β, kills_bot.1 (m₄ _ deep₄)⟩

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Acyclic
