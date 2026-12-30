import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.Devissage
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GlobalDuality.Cover
namespace ArtinSoluble.PoitouTate₃.GreenbergWiles₃.Glob
open Function
set_option linter.unusedSectionVars false
variable {Γ Δ ι X Y W M N Q M' N' Q' A : Type} [Group Γ] [Group Δ] [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q]
  [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup Q'] [AddCommGroup A] {p n : ℕ} {d : Arch Γ} [Fact p.Prime] [Fintype ι]
  {𝓕 : Filter Γ} {D : ι → Subgroup Γ} {ρ : Γ → M →+ M} {σ : Γ → N →+ N} {τ : Γ → Q →+ Q} {ρ' : Γ → M' →+ M'}
  {σ' : Γ → N' →+ N'} {τ' : Γ → Q' →+ Q'} {α : Γ → A →+ A} {i : M →+ N} {π : N →+ Q} {B : M →+ M' →+ A}
  {B₁ : N →+ N' →+ A} {B₂ : Q →+ Q' →+ A}

variable (𝓕) in
def IsLevelCochain1 (f : Γ → X) : Prop := ∀ᶠ j in 𝓕, ∀ a, f (a * j) = f a
variable (𝓕) in
def IsLevelCochain2 (c : Γ → Γ → X) : Prop := ∀ᶠ j in 𝓕, ∀ a b, c (a * j) b = c a b ∧ c a (b * j) = c a b

section
variable {f : Γ → X} {c : Γ → Γ → X} {e : Γ → Γ → Y}
theorem IsLevelCochain1.comp₂ {g : Γ → Y} (h : IsLevelCochain1 𝓕 f) (h' : IsLevelCochain1 𝓕 g) (F : X → Y → W) : IsLevelCochain1 𝓕 fun a => F (f a) (g a) :=
  (Filter.Eventually.and h h').mono fun j h => by simp [h]
theorem IsLevelCochain1.comp (h : IsLevelCochain1 𝓕 f) (F : X → Y) : IsLevelCochain1 𝓕 fun a => F (f a) := h.comp₂ h fun _ => F
theorem IsLevelCochain2.comp₂ (h : IsLevelCochain2 𝓕 c) (h' : IsLevelCochain2 𝓕 e) (F : X → Y → W) : IsLevelCochain2 𝓕 fun a b => F (c a b) (e a b) :=
  (Filter.Eventually.and h h').mono fun j h => by simp [h]
theorem IsLevelCochain2.comp (h : IsLevelCochain2 𝓕 c) (F : X → Y) : IsLevelCochain2 𝓕 fun a b => F (c a b) := h.comp₂ h fun _ => F
theorem IsLevelCochain1.fst (h : IsLevelCochain1 𝓕 f) : IsLevelCochain2 𝓕 fun a _ => f a := Filter.Eventually.mono h fun j h => by simp [h]
theorem IsLevelCochain1.snd (h : IsLevelCochain1 𝓕 f) : IsLevelCochain2 𝓕 fun _ b => f b := Filter.Eventually.mono h fun j h => by simp [h]
theorem IsLevelCochain1.mul (h : IsLevelCochain1 𝓕 f) (R : Arith p 𝓕 D) : IsLevelCochain2 𝓕 fun a b => f (a * b) := by
  obtain ⟨Δ, _, _, φ, F, -, h1, hF⟩ := R.factor f h
  exact h1.mono fun j h => by simp [← hF, h]
theorem isLevelCochain1_of_mod (m : Mod 𝓕 n ρ) : IsLevelCochain1 𝓕 ρ := m.triv.mono fun j h a => by ext; simp [m.mul, h]
theorem isLevelCochain1_of_mem_cocycles {h} (z : h ∈ Z 𝓕 ρ) : IsLevelCochain1 𝓕 h := Z.lev ⟨h, z⟩
theorem IsLevelCochain1.act {u : Γ → M} (h : IsLevelCochain1 𝓕 u) (m : Mod 𝓕 n ρ) : IsLevelCochain2 𝓕 fun a b => ρ a (u b) :=
  (isLevelCochain1_of_mod m).fst.comp₂ h.snd fun r x => r x
end

variable (𝓕 ρ) in
def LevelTwoCocycles (H : Subgroup Γ) : AddSubgroup (Γ → Γ → M) where
  carrier := {c | IsLevelCochain2 𝓕 c ∧ IsTwoCocycleOn ρ H c}
  zero_mem' := by simp [IsLevelCochain2, IsTwoCocycleOn, d2]
  add_mem' x y := ⟨x.1.comp₂ y.1 (· + ·), fun a ha b hb e he => by
    have h := x.2 a ha b hb e he; have h' := y.2 a ha b hb e he
    simp only [d2, Pi.add_apply, map_add] at h h' ⊢
    linear_combination (norm := abel) h + h'⟩
  neg_mem' x := ⟨x.1.comp (-·), fun a ha b hb e he => by
    have h := x.2 a ha b hb e he
    simp only [d2, Pi.neg_apply, map_neg] at h ⊢
    linear_combination (norm := abel) -h⟩

theorem pairing_mem_levelTwoCocycles (du : Dual 𝓕 α ρ ρ' B) {c} (hc : c ∈ LevelTwoCocycles 𝓕 ρ ⊤) {H : Subgroup Γ} {z} (hz : z ∈ H0 ρ' H) :
    (fun a b => B (c a b) z) ∈ LevelTwoCocycles 𝓕 α H := ⟨hc.1.comp (B · z), fun a ha b _ e _ => by
  simpa [d2, ← du.equiv, hz a ha] using congrArg (B · z) (hc.2 a trivial b trivial e trivial)⟩

variable (d 𝓕 D ρ ρ') in
def Ineq : Prop := Nat.card (TrivialisedCocycles 𝓕 D ρ) * d ρ' ≤ Nat.card (Z 𝓕 ρ')

variable (d 𝓕 D α) in
structure Recip (inv : ι → (Γ → Γ → A) → A) : Prop where
  add : ∀ v, ∀ c ∈ LevelTwoCocycles 𝓕 α (D v), ∀ e ∈ LevelTwoCocycles 𝓕 α (D v), inv v (c + e) = inv v c + inv v e
  eq : ∀ v, ∀ c ∈ LevelTwoCocycles 𝓕 α (D v), ∀ e ∈ LevelTwoCocycles 𝓕 α (D v), ∀ u, IsLevelCochain1 𝓕 u → (∀ a ∈ D v, ∀ b ∈ D v, c a b - e a b = d1 α u a b) →
    inv v c = inv v e
  sum : ∀ c ∈ LevelTwoCocycles 𝓕 α ⊤, ∑ v, inv v c = 0
  one : ∀ {M M' : Type} [AddCommGroup M] [AddCommGroup M'] {ρ ρ'} {B : M →+ M' →+ A}, Dual 𝓕 α ρ ρ' B →
    Ineq d 𝓕 D ρ ρ' → Ineq d 𝓕 D ρ' ρ → ∀ x : ι → Γ → M, (∀ v, IsLevelCochain1 𝓕 (x v)) → (∀ v, IsOneCocycleOn ρ (D v) (x v)) →
    (∀ h' ∈ Z 𝓕 ρ', ∑ v, inv v (fun a b => B (x v a) (ρ' a (h' b))) = 0) → ∃ h ∈ Z 𝓕 ρ, ∀ v, OneCoboundary ρ (D v) (h - x v)

theorem exists_delta (R : Arith p 𝓕 D) (s : Short ρ σ τ i π) (m : Mod 𝓕 n σ) (h : Z 𝓕 τ) :
    ∃ u c, IsLevelCochain1 𝓕 u ∧ c ∈ LevelTwoCocycles 𝓕 ρ ⊤ ∧ (∀ a, π (u a) = h.1 a) ∧ ∀ a b, i (c a b) = d1 σ u a b := by
  choose l hl using s.surj
  have lu := (isLevelCochain1_of_mem_cocycles h.2).comp l
  have e (a b) := invFun_eq ((s.exact (d1 σ (fun g => l (h.1 g)) a b)).1 (by simp [d1, s.right, hl, h.2.1]))
  refine ⟨_, fun a b => invFun i (d1 σ (fun g => l (h.1 g)) a b), lu,
    ⟨((lu.act m).comp₂ (lu.mul R) (· - ·)).comp₂ lu.fst fun x y => invFun i (x + y), fun a _ b _ c _ => s.inj ?_⟩, fun _ => hl _, e⟩
  simp only [d2, map_sub, map_add, map_zero, s.left, e]
  simp only [d1, map_sub, map_add, m.mul, mul_assoc]; abel

variable [Finite A] [IsAddCyclic A]

theorem short_dual (s : Short ρ σ τ i π) (d₀ : Dual 𝓕 α ρ ρ' B) (d₁ : Dual 𝓕 α σ σ' B₁) (d₂ : Dual 𝓕 α τ τ' B₂) :
    ∃ k j, Short τ' σ' ρ' k j ∧ (∀ x y, B₁ x (k y) = B₂ (π x) y) ∧ ∀ x y, B x (j y) = B₁ (i x) y := by
  obtain ⟨j, ej, aj, -⟩ := d₀.exists_adjoint d₁ s.left
  obtain ⟨k, ek, ak, inj⟩ := d₁.exists_adjoint d₂ s.right
  refine ⟨k, j, ⟨ek, ej, inj s.surj, fun y => ⟨fun e => ?_, ?_⟩, fun y => ?_⟩, ak, aj⟩
  · obtain ⟨z, hz⟩ := d₂.surj (π.liftOfSurjective s.surj ⟨B₁.flip y, fun x hx => by
      obtain ⟨x, rfl⟩ := (s.exact x).1 hx; simp [← aj, e]⟩)
    exact ⟨z, d₁.ext fun x => by rw [ak, hz]; exact π.liftOfRightInverse_comp_apply _ _ _ x⟩
  · rintro ⟨z, rfl⟩; exact d₀.sepRight _ (by simp [aj, ak, s.exact.apply_apply_eq_zero])
  · have := d₀.left.finite
    obtain ⟨z, hz⟩ := surjective_of_sep (B₁.comp i).flip (fun x h => s.inj ((d₁.sepLeft _ h).trans i.map_zero.symm)) (B.flip y)
    exact ⟨z, d₀.ext fun x => (aj x z).trans (DFunLike.congr_fun hz x)⟩

variable (𝓕 D ρ) in
def CompactSupportH1 (v₀ : ι) : AddSubgroup ((Γ → M) × (ι → M)) where
  carrier := {x | x ∈ TrivialisedCocycles 𝓕 D ρ ∧ x.2 v₀ = 0}
  zero_mem' := ⟨⟨zero_mem _, by simp⟩, rfl⟩
  add_mem' x y := ⟨⟨add_mem x.1.1 y.1.1, fun v g h => by simp [x.1.2 v g h, y.1.2 v g h]; abel⟩, by simp [x.2, y.2]⟩
  neg_mem' x := ⟨⟨neg_mem x.1.1, fun v g h => by simp [x.1.2 v g h]; abel⟩, by simp [x.2]⟩

instance [Finite (Z 𝓕 ρ)] [Finite M] (v₀ : ι) : Finite (CompactSupportH1 𝓕 D ρ v₀) :=
  Finite.Set.subset (TrivialisedCocycles 𝓕 D ρ) (t := CompactSupportH1 𝓕 D ρ v₀) fun _ h => h.1

theorem card_Hc (m : Mod 𝓕 n ρ) (v₀ : ι) : Nat.card (TrivialisedCocycles 𝓕 D ρ) = Nat.card (CompactSupportH1 𝓕 D ρ v₀) * Nat.card M := by
  rw [← Nat.card_prod]
  exact Nat.card_congr ⟨fun x => (⟨_, add_coboundary_mem_trivialisedCocycles m x.2 (-x.1.2 v₀), by simp⟩, x.1.2 v₀), fun x => ⟨_, add_coboundary_mem_trivialisedCocycles m x.1.2.1 x.2⟩,
    fun x => by ext <;> simp <;> abel, fun x => by ext <;> simp [x.1.2.2] <;> abel⟩

variable [Nonempty ι] {inv : ι → (Γ → Γ → A) → A} (C : Ctx p d 𝓕 D α) (R : Arith p 𝓕 D) (I : Recip d 𝓕 D α inv)
include C R I

theorem two_of {q : ℕ} (gw : ∀ {M M' : Type} [AddCommGroup M] [AddCommGroup M'] {ρ ρ'} {B : M →+ M' →+ A},
      Dual 𝓕 α ρ ρ' B → (∀ x : M, q • x = 0) → Ineq d 𝓕 D ρ ρ')
    (du : Dual 𝓕 α ρ ρ' B) (hq : ∀ x : M', q • x = 0) (z : ι → M') (hz : ∀ v, z v ∈ H0 ρ' (D v))
    (orth : ∀ c ∈ LevelTwoCocycles 𝓕 ρ ⊤, ∑ v, inv v (fun a b => B (c a b) (z v)) = 0) : ∃ y, (∀ g, ρ' g y = y) ∧ ∀ v, z v = y := by
  obtain ⟨E, _, σ, π, c, H⟩ := R.cover du.right (C.pTors du.right)
  obtain ⟨O, _, ω, i, m, s⟩ : ∃ (O : Type) (_ : AddCommGroup O) (ω : Γ → O →+ O) (i : O →+ E),
      Mod 𝓕 (Nat.card A) ω ∧ Short ω σ ρ' i π := by
    obtain ⟨ω, _, m, -, s⟩ := c.mod.exists_short π.ker fun g x (hx : π x = 0) => by simp [c.equiv, hx]
    exact ⟨_, _, ω, _, m, s.left, c.equiv, s.inj, fun x => by simp, c.surj⟩
  obtain ⟨ω', B₀, d₀⟩ : ∃ ω', ∃ B₀ : O →+ (O →+ A) →+ A, Dual 𝓕 α ω ω' B₀ := (m.exists_dual C.twist).imp fun _ h => ⟨_, h⟩
  obtain ⟨σ', B₁, d₁⟩ : ∃ σ', ∃ B₁ : E →+ (E →+ A) →+ A, Dual 𝓕 α σ σ' B₁ := (c.mod.exists_dual C.twist).imp fun _ h => ⟨_, h⟩
  obtain ⟨k, j, s', ak, aj⟩ := short_dual s d₀ d₁ du.flip
  choose t ht using fun v => s.surj (z v)
  obtain ⟨x, lx, hx⟩ : ∃ x : ι → Γ → O, (∀ v, IsLevelCochain1 𝓕 (x v)) ∧ ∀ v, ∀ g ∈ D v, i (x v g) = σ g (t v) - t v :=
    ⟨fun v g => invFun i (σ g (t v) - t v), fun v => (isLevelCochain1_of_mod c.mod).comp fun r => invFun i (r (t v) - t v),
      fun v g hg => invFun_eq ((s.exact _).1 (by simp [s.right, ht, hz v g hg]))⟩
  have cx : ∀ v, IsOneCocycleOn ω (D v) (x v) := fun v a ha b hb => s.inj (by
    simp [s.left, hx v _ ha, hx v _ hb, hx v _ (mul_mem ha hb), c.mod.mul])
  have tO : ∀ x : O, q • x = 0 := fun x => s.inj (by simp [c.tors q hq])
  obtain ⟨h, hh, bd⟩ := I.one d₀ (gw d₀ tO) (gw d₀.flip (d₀.tors tO)) x lx cx fun h' hh' => by
    obtain ⟨u, e, lu, he, ju, ke⟩ := exists_delta R s' d₁.right ⟨-h', neg_mem hh'⟩
    refine (Finset.sum_congr rfl fun v _ => Eq.symm ?_).trans (orth e he)
    refine I.eq v _ (pairing_mem_levelTwoCocycles du he (hz v)) _ ⟨(lx v).fst.comp₂ ((isLevelCochain1_of_mem_cocycles hh').act d₀.right) (B₀ · ·), fun a ha b hb g _ => by
      simp only [d2, ← d₀.equiv, cx v a ha b hb, hh'.1, d₀.right.mul, map_add, AddMonoidHom.add_apply]; abel⟩
      _ (lu.comp (B₁ (t v))) fun a ha b _ => ?_
    rw [← ht, ← B.flip_apply, ← ak, ke, show h' b = -j (u b) by simp [ju], map_neg, map_neg, ← s'.right, aj, hx v a ha]
    simp only [d1, ← d₁.equiv, map_add, map_sub, AddMonoidHom.sub_apply]; abel
  choose w hw using bd
  obtain ⟨y, y₁, y₂⟩ := H (fun g => i (h g)) (fun v => t v + i (w v)) ⟨(cocycleMap₂ 𝓕 s.left ⟨h, hh⟩).2, fun v g hg => by
    have := congrArg i (hw v g hg)
    simp only [Pi.sub_apply, map_sub, map_add, hx v g hg, s.left] at this ⊢
    linear_combination (norm := abel) this⟩
  exact ⟨y, fun g => sub_eq_zero.1 ((y₁ g).symm.trans (s.exact.apply_apply_eq_zero _)),
    by simpa [ht, s.exact.apply_apply_eq_zero] using y₂⟩

theorem pairing_zero (d₁ : Dual 𝓕 α σ σ' B₁) (d₂ : Dual 𝓕 α τ τ' B₂) {j : N' →+ Q'} (ej : ∀ g x, τ' g (j x) = j (σ' g x))
    {c u} (hc : c ∈ LevelTwoCocycles 𝓕 τ ⊤) (lu : IsLevelCochain1 𝓕 u) (e : ∀ a b y, B₂ (c a b) (j y) = B₁ (d1 σ u a b) y)
    {h t} (z : (h, t) ∈ TrivialisedCocycles 𝓕 D σ') {m : Q'} (hm : ∀ g, τ' g m = m - j (h g)) :
    ∑ v, inv v (fun a b => B₂ (c a b) (j (t v) + m)) = 0 := by
  obtain ⟨hh, loc⟩ := z
  dsimp only at hh loc
  have glob : ∀ H, (fun a b => B₂ (c a b) (τ' (a * b) m) + B₁ (u a) (σ' a (h b))) ∈ LevelTwoCocycles 𝓕 α H := fun H =>
    ⟨(hc.1.comp₂ ((isLevelCochain1_of_mod d₂.right).mul R) fun x r => B₂ x (r m)).comp₂ (lu.fst.comp₂ ((isLevelCochain1_of_mem_cocycles hh).act d₁.right) (B₁ · ·)) (· + ·),
      fun a _ b _ g _ => by
        have h₁ := congrArg (B₂ · (τ' a (τ' b (τ' g m)))) (hc.2 a trivial b trivial g trivial)
        have h₂ := congrArg (fun x => B₂ (c a b) (τ' a (τ' b x))) (hm g)
        simp only [d2, d1, map_add, map_sub, map_zero, ← d₁.equiv, ← d₂.equiv, ej, e, hh.1, d₁.right.mul, d₂.right.mul,
          AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.zero_apply] at h₁ h₂ ⊢
        linear_combination (norm := abel) h₁ + h₂⟩
  refine (Finset.sum_congr rfl fun v _ => ?_).trans (I.sum _ (glob ⊤))
  refine I.eq v _ (pairing_mem_levelTwoCocycles d₂ hc fun g hg => by simp only [map_add, map_sub, ej, hm, loc v g hg]; abel) _ (glob _) _
    (lu.comp₂ (isLevelCochain1_of_mod d₁.right) fun x r => B₁ x (r (t v))) fun a ha b hb => ?_
  simp only [hm, loc v _ hb, loc v _ (mul_mem ha hb), d1, map_add, map_sub, ← d₁.equiv, e, d₁.right.mul,
    AddMonoidHom.add_apply, AddMonoidHom.sub_apply]
  abel

theorem exists_classes (s : Short ρ σ τ i π) (d₀ : Dual 𝓕 α ρ ρ' B) (d₁ : Dual 𝓕 α σ σ' B₁) (d₂ : Dual 𝓕 α τ τ' B₂)
    (tors : ∀ x : M, p • x = 0) (v₀ : ι) : ∃ (X : Type) (_ : Finite X) (c : X → Γ → Γ → M), (∀ x, c x ∈ LevelTwoCocycles 𝓕 ρ ⊤) ∧
      (∀ x y u, IsLevelCochain1 𝓕 u → (∀ a b, i (c x a b - c y a b) = d1 σ u a b) → x = y) ∧
      Nat.card (CompactSupportH1 𝓕 D σ' v₀) ≤ Nat.card (CompactSupportH1 𝓕 D τ' v₀) * Nat.card X := by
  obtain ⟨k, j, s', -, aj⟩ := short_dual s d₀ d₁ d₂
  obtain ⟨E, _, ε, e, w, m, tE, ee, ie, hw⟩ : ∃ (E : Type) (_ : AddCommGroup E) (ε : Γ → E →+ E) (e : M' →+ E)
      (w : Z 𝓕 ρ' →+ E), Mod 𝓕 (Nat.card A) ε ∧ (∀ x : E, p • x = 0) ∧ (∀ g x, e (ρ' g x) = ε g (e x)) ∧ Injective e ∧
      ∀ h g, ε g (w h) = w h - e (h.1 g) := by
    have m := d₀.right; have := m.finite; have := C.fin m
    have t : ∀ q : ℕ, (∀ x : M', q • x = 0) → ∀ x : M' × Z 𝓕 ρ', q • x = 0 := fun q h x => by ext <;> exact h _
    refine ⟨M' × Z 𝓕 ρ', inferInstance, fun g => .mk' (fun x => (ρ' g x.1 - x.2.1 g, x.2)) fun a b => by simp; abel, .inl _ _, .inr _ _,
      ⟨inferInstance, t _ m.tors, fun x => Prod.ext (by simpa [m.one] using x.2.2.1 1 1) rfl,
        fun a b x => by simp [m.mul, x.2.2.1]; abel, ?_⟩, t _ (d₀.tors tors), by simp, Prod.mk_left_injective 0, by simp⟩
    filter_upwards [m.triv, Filter.eventually_all.2 fun t : Z 𝓕 ρ' => t.2.2] with j h h' x; simp [h, h']
  obtain ⟨P, _, κ, B₃, d₃⟩ : ∃ (P : Type) (_ : AddCommGroup P) (κ : Γ → P →+ P) (B₃ : P →+ E →+ A), Dual 𝓕 α κ ε B₃ :=
    (m.exists_dual C.twist).elim fun _ h => ⟨_, _, _, _, h.flip⟩
  obtain ⟨q, eq, aq, -⟩ := d₀.flip.exists_adjoint d₃.flip ee
  simp only [AddMonoidHom.flip_apply] at aq
  obtain ⟨μ, hμ⟩ : ∃ μ : CompactSupportH1 𝓕 D σ' v₀ →+ E, ∀ x g, ε g (μ x) = μ x - e (j (x.1.1 g)) :=
    ⟨(w.comp (cocycleMap₂ 𝓕 s'.right)).comp (.mk' (fun x => ⟨x.1.1, x.2.1.1⟩) fun _ _ => rfl), fun _ => hw _⟩
  have hz (x : CompactSupportH1 𝓕 D σ' v₀) (v) : e (j (x.1.2 v)) + μ x ∈ H0 ε (D v) := fun g hg => by
    simp only [map_add, map_sub, hμ, x.2.1.2 v g hg, s'.right, ee]; abel
  obtain ⟨β, hβ⟩ : ∃ β : LevelTwoCocycles 𝓕 κ ⊤ →+ CompactSupportH1 𝓕 D σ' v₀ →+ A, ∀ c x, β c x = ∑ v, inv v fun a b => B₃ (c.1 a b) (e (j (x.1.2 v)) + μ x) := by
    have add (c c' : LevelTwoCocycles 𝓕 κ ⊤) (x y v) := I.add v _ (pairing_mem_levelTwoCocycles d₃ c.2 (hz x v)) _ (pairing_mem_levelTwoCocycles d₃ c'.2 (hz y v))
    refine ⟨.mk' (fun c => .mk' (fun x => ∑ v, inv v fun a b => B₃ (c.1 a b) (e (j (x.1.2 v)) + μ x)) fun x y => ?_)
      fun c c' => AddMonoidHom.ext fun x => ?_, fun _ _ => rfl⟩
    all_goals
      simp only [AddMonoidHom.add_apply, AddMonoidHom.mk'_apply, ← Finset.sum_add_distrib, ← add]
      refine Finset.sum_congr rfl fun v _ => congrArg _ (funext₂ fun a b => ?_)
      simp only [AddSubgroup.coe_add, Prod.snd_add, Pi.add_apply, map_add, AddMonoidHom.add_apply]
      try abel
  have := d₁.right.finite; have := C.fin d₁.right; have := d₂.right.finite; have := C.fin d₂.right
  have : Finite (CompactSupportH1 𝓕 D σ' v₀ →+ A) := DFunLike.finite _
  have : Finite (β.range →+ A) := DFunLike.finite _
  choose c hc using fun x : β.range => x.2
  refine ⟨β.range, inferInstance, fun x a b => q ((c x).1 a b), fun x => ⟨(c x).2.1.comp q, fun a ha b hb g hg => by
    simpa [d2, eq] using congrArg q ((c x).2.2 a ha b hb g hg)⟩, fun x y u lu h => ?_, ?_⟩
  · ext ξ
    rw [← hc, ← hc, ← sub_eq_zero, ← AddMonoidHom.sub_apply, ← map_sub, hβ]
    exact pairing_zero C R I d₁ d₃ (j := e.comp j) (by simp [s'.right, ee]) (c x - c y).2 lu (by simp [← h, ← aq, aj]) ξ.2.1 (hμ ξ)
  let f := β.range.subtype.flip
  rw [← f.ker.card_mul_index, AddSubgroup.index_ker]
  refine Nat.mul_le_mul ?_ (f.range.card_le_card_addGroup.trans card_hom_le)
  have : ∀ x : f.ker, ∃ y : CompactSupportH1 𝓕 D τ' v₀, x.1.1 = (fun g => k (y.1.1 g), fun v => k (y.1.2 v)) := by
    rintro ⟨x, hx⟩
    obtain ⟨y, y₁, y₂⟩ := two_of C R I (fun du t => (C.eq du t).le) d₃ tE _ (hz x) fun c hc =>
      (hβ ⟨c, hc⟩ x).symm.trans (DFunLike.congr_fun (show f x = 0 from hx) ⟨_, _, rfl⟩)
    obtain rfl : μ x = y := by simpa [x.2.2] using y₂ v₀
    choose h hh using fun g => (s'.exact (x.1.1 g)).1 (ie (by simpa [hμ] using y₁ g))
    choose t ht using fun v => (s'.exact (x.1.2 v)).1 (ie (by simpa using y₂ v))
    exact ⟨⟨(h, t), ⟨⟨fun a b => s'.inj (by simp [s'.left, hh, x.2.1.1.1]), x.2.1.1.2.mono fun g z => s'.inj (by simp [hh, z])⟩,
      fun v g hg => s'.inj (by simp [s'.left, hh, ht, x.2.1.2 v g hg])⟩, s'.inj (by simp [ht, x.2.2])⟩, by simp [hh, ht]⟩
  choose y hy using this
  exact Nat.card_le_card_of_injective y fun a b h => Subtype.ext (Subtype.ext (by rw [hy, hy, h]))

theorem ineq_step (s : Short ρ σ τ i π) (d₀ : Dual 𝓕 α ρ ρ' B) (d₁ : Dual 𝓕 α σ σ' B₁) (d₂ : Dual 𝓕 α τ τ' B₂)
    (tors : ∀ x : M, p • x = 0) (ih : Ineq d 𝓕 D τ' τ) : Ineq d 𝓕 D σ' σ := by
  obtain ⟨v₀⟩ := ‹Nonempty ι›
  obtain ⟨X, _, c, hc, inj, le⟩ := exists_classes C R I s d₀ d₁ d₂ tors v₀
  choose l δ ll hδ πl iδ using exists_delta R s d₁.left
  have := C.fin d₂.left
  have bound := C.card_le d₀.left (X := X × (Z 𝓕 τ ⧸ (cocycleMap₂ 𝓕 s.right).range)) (c := fun x => c x.1 + δ x.2.out)
    ⟨fun x a b e => (add_mem (hc x.1) (hδ _)).2 a trivial b trivial e trivial, fun x => (add_mem (hc x.1) (hδ _)).1, by
      rintro ⟨x, h⟩ ⟨y, h'⟩ u lu e
      obtain ⟨k, lk, hk⟩ : ∃ k, IsLevelCochain1 𝓕 k ∧ ∀ g, k g = i (u g) - (l h.out g - l h'.out g) :=
        ⟨_, IsLevelCochain1.comp₂ lu ((ll h.out).comp₂ (ll h'.out) (· - ·)) (i · - ·), fun _ => rfl⟩
      have dk (a b) : i (c x a b - c y a b) = d1 σ k a b := by
        have := congrArg i (e a b)
        simp only [hk, Pi.add_apply, map_sub, map_add, iδ, d1, s.left] at this ⊢
        linear_combination (norm := abel) this
      obtain rfl := inj x y k lk dk
      simp only [sub_self, map_zero, d1] at dk
      have mul (a b) : k (a * b) = k a + σ a (k b) := by linear_combination (norm := abel) dk a b
      rw [← h.out_eq', ← h'.out_eq']
      refine congrArg _ (QuotientAddGroup.eq_iff_sub_mem.2 ?_).symm
      exact ⟨⟨k, mul, Filter.Eventually.mono lk fun j h => by rw [← one_mul j, h]; simpa [d₁.left.one] using mul 1 1⟩,
        by ext; simp [cocycleMap₂, hk, πl, s.exact.apply_apply_eq_zero]⟩⟩
  have card {M M' : Type} [AddCommGroup M] [AddCommGroup M'] {ρ ρ'} {B : M →+ M' →+ A} (h : Dual 𝓕 α ρ ρ' B) :
      Nat.card M' ≤ Nat.card M :=
    have := h.left.finite; have : Finite (M →+ A) := DFunLike.finite _
    (Nat.card_le_card_of_injective B.flip fun _ _ e => h.ext (DFunLike.congr_fun e)).trans card_hom_le
  rw [Nat.card_prod, ← AddSubgroup.index] at bound
  rw [Ineq, card_Hc d₂.right v₀, (card d₂).antisymm (card d₂.flip), ← (cocycleMap₂ 𝓕 s.right).range.card_mul_index] at ih
  rw [Ineq, card_Hc d₁.right v₀, (card d₁).antisymm (card d₁.flip), s.card, C.mul s d₁.left, ← card_cocycles_mul_card_range_zmap s.left s.right s.inj s.exact]
  grw [le, ← bound]
  exact le_of_eq_of_le (by ring) ((Nat.mul_le_mul_right (Nat.card X * (d ρ * Nat.card M)) ih).trans_eq (by ring))

theorem ineq (du : Dual 𝓕 α σ σ' B₁) : Ineq d 𝓕 D σ' σ := by
  induction hn : Nat.card N using Nat.strong_induction_on generalizing N N' with | _ n ih => ?_
  subst hn
  by_cases h0 : (⊤ : AddSubgroup N) = ⊥
  · exact (C.eq du.flip (du.tors fun x => h0.le trivial)).le
  obtain ⟨S, -, t, lt, ρ, τ, m, m', s⟩ := du.left.exists_step (C.pTors du.left) ⊤ (fun _ _ _ => trivial) h0
  obtain ⟨ρ', d₀⟩ := m.exists_dual C.twist
  obtain ⟨τ', d₂⟩ := m'.exists_dual C.twist
  exact ineq_step C R I s d₀ du d₂ t (ih _ lt d₂ rfl)

theorem two (du : Dual 𝓕 α ρ ρ' B) (z : ι → M') (hz : ∀ v, z v ∈ H0 ρ' (D v))
    (orth : ∀ c ∈ LevelTwoCocycles 𝓕 ρ ⊤, ∑ v, inv v (fun a b => B (c a b) (z v)) = 0) : ∃ y, (∀ g, ρ' g y = y) ∧ ∀ v, z v = y :=
  two_of C R I (fun du _ => ineq C R I du.flip) du du.right.tors z hz orth

end ArtinSoluble.PoitouTate₃.GreenbergWiles₃.Glob
