import Mathlib

noncomputable section
open Function

namespace ArtinSoluble.L.Crys.PositionCondition
open Module LinearMap

variable {k P V V' Y : Type} [Field k] [DecidableEq P] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  [AddCommGroup Y] [Module k Y] {Ok : Finset P → Prop} {J : Finset P} {q : P} {h : V}

theorem wedge_eq_zero {n} (ω : V [⋀^Fin n]→ₗ[k] k) (B : Dual k V) (h : ∀ u, (∀ i, B (u i) = 0) → ω u = 0) (u : Fin (n + 1) → V) :
    ∑ i : Fin (n + 1), (-1) ^ i.1 * (B (u i) * ω (i.removeNth u)) = 0 := by
  obtain z | ⟨i, hi⟩ := forall_or_exists_not fun i => B (u i) = 0
  · simp [z]
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : V [⋀^Fin (n + 1)]→ₗ[k] k, ∀ u, Ω u = ∑ i : Fin (n + 1), (-1) ^ i.1 * (B (u i) * ω (i.removeNth u)) :=
    ⟨.alternatizeUncurryFin (B.smulRight ω), by simp [AlternatingMap.alternatizeUncurryFin_apply]⟩
  suffices ∀ (s : Finset _) u, B (u i) ≠ 0 → (∀ j ∉ s, j ≠ i → B (u j) = 0) → Ω u = 0 from hΩ u ▸ this .univ u hi (by simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    refine fun u _ z => (hΩ u).trans (Finset.sum_eq_zero fun j _ => ?_)
    by_cases e : j = i
    · simp [e, h (i.removeNth u) fun j => z _ (by simp) (i.succAbove_ne j)]
    · simp [z j (by simp) e]
  | insert j s _ ih =>
    intro u hi z
    by_cases e : j = i
    · exact ih u hi (by grind)
    simpa [Ω.map_update_self _ e] using ih (update u j (u j - (B (u j) / B (u i)) • u i)) (by simpa [Ne.symm e]) fun l a b => by
      by_cases c : l = j <;> simp [c, hi, z, a, b]

variable (k V Ok) in
structure Side where
  H : Finset P → Submodule k V
  s : P → Dual k V
  f : P → Dual k V
  r : ℕ
  pos : 0 < r
  drop : ∀ {J q h}, q ∉ J → Ok (insert q J) → (h ∈ H J ↔ h ∈ H (insert q J) ∧ s q h = 0)
  rank : ∀ {J}, Ok J → r + J.card ≤ finrank k (H J)

theorem finrank_cut (U : Submodule k V) [FiniteDimensional k U] (f : V →ₗ[k] Y) : finrank k (U.map f) + finrank k ↥(U ⊓ ker f) = finrank k U := by
  rw [← finrank_range_add_finrank_ker (f ∘ₗ U.subtype), range_comp, U.range_subtype, ker_comp, ← U.finrank_map_subtype_eq, U.map_comap_subtype]

namespace Side
variable (a : Side k V Ok)

def sel (J : Finset P) := a.H J ⊓ ker (.pi fun q : J => a.f q)
theorem mem_selmer_iff₂ : h ∈ a.sel J ↔ h ∈ a.H J ∧ ∀ q ∈ J, a.f q h = 0 := by simp [sel, funext_iff]

theorem le_finrank_sel (o : Ok J) : a.r ≤ finrank k (a.sel J) := by
  have h := a.rank o
  have := FiniteDimensional.of_finrank_pos ((Nat.add_pos_left a.pos _).trans_le h)
  have e : _ + finrank k (a.sel J) = _ := finrank_cut (a.H J) (.pi fun q : J => a.f q)
  have := ((a.H J).map (LinearMap.pi fun q : J => a.f q)).finrank_le
  rw [finrank_pi, Fintype.card_coe] at this; omega

theorem fd (o : Ok J) : FiniteDimensional k (a.sel J) := .of_finrank_pos (a.pos.trans_le (a.le_finrank_sel o))

theorem pick (o : Ok J) (U) : ∃ h ∈ a.sel J, h ≠ 0 ∧ (a.sel J ⊓ U ≠ ⊥ → h ∈ U) := by
  by_cases e : a.sel J ⊓ U = ⊥
  · simpa [e] using Submodule.exists_mem_ne_zero_of_ne_bot (have := a.fd o; Submodule.one_le_finrank_iff.1 (a.pos.trans_le (a.le_finrank_sel o)))
  · obtain ⟨h, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e; exact ⟨h, m.1, n, fun _ => m.2⟩

theorem f_new (m : h ∈ a.sel (insert q J)) : a.f q h = 0 := (a.mem_selmer_iff₂.1 m).2 q (by simp)

theorem old (n : q ∉ J) (o : Ok (insert q J)) (m : h ∈ a.sel (insert q J)) (z : a.s q h = 0) : h ∈ a.sel J :=
  a.mem_selmer_iff₂.2 ⟨(a.drop n o).2 ⟨m.1, z⟩, fun _ k => (a.mem_selmer_iff₂.1 m).2 _ (by simp [k])⟩

theorem exists_new (n : q ∉ J) (o : Ok (insert q J)) (e : finrank k (a.sel J) = a.r) (m : h ∈ a.sel J) (z : a.f q h ≠ 0) :
    ∃ h ∈ a.sel (insert q J), a.s q h ≠ 0 := by
  by_contra! c
  have := FiniteDimensional.of_finrank_pos (a.pos.trans_le e.ge)
  exact z (a.f_new ((Submodule.eq_of_le_of_finrank_le (fun h m => a.old n o m (c h m)) (e.trans_le (a.le_finrank_sel o))).ge m))
end Side

structure Pairing (a : Side k V Ok) (b : Side k V' Ok) (loc : V →ₗ[k] Y) where
  pr : V' →ₗ[k] Dual k Y
  rank : finrank k Y ≤ a.r + b.r
  recip : ∀ J, Ok J → ∀ h ∈ a.H J, ∀ g ∈ b.H J, pr g (loc h) + ∑ q ∈ J, (a.s q h * b.f q g - a.f q h * b.s q g) = 0
  cheb : ∀ J, Ok J → ∀ (n) (h : Fin n → V) (g : Fin n → V'), (∀ i, h i ∈ a.H J) → (∀ i, g i ∈ b.H J) → h ≠ 0 → LinearIndependent k g →
    ∃ q ∉ J, Ok (insert q J) ∧ ∑ i, a.f q (h i) * b.f q (g i) ≠ 0

namespace Pairing
variable {a : Side k V Ok} {b : Side k V' Ok} {loc : V →ₗ[k] Y} (c : Pairing a b loc) {g : V'}
include c

def str (J : Finset P) := (a.sel J ⊓ ker loc, b.sel J ⊓ ker c.pr)
def Good (J : Finset P) : Prop := Ok J ∧ c.str J = ⊥

theorem two (o : Ok J) (m : h ∈ a.sel J) (m' : g ∈ b.sel J) (z : h ≠ 0) (z' : g ≠ 0) : ∃ q ∉ J, Ok (insert q J) ∧ a.f q h ≠ 0 ∧ b.f q g ≠ 0 := by
  simpa using c.cheb J o 1 _ _ (fun _ => m.1) (fun _ => m'.1) (ne_iff.2 ⟨0, z⟩) (by simpa)

theorem at_new (n : q ∉ J) (o : Ok (insert q J)) (m : h ∈ a.sel J ∨ h ∈ a.sel (insert q J)) (m' : g ∈ b.sel J ∨ g ∈ b.sel (insert q J)) :
    a.f q h * b.s q g - a.s q h * b.f q g = c.pr g (loc h) := by
  simp only [Side.mem_selmer_iff₂, Side.drop _ n o, Finset.forall_mem_insert] at m m'
  have := c.recip _ o h (by tauto) g (by tauto)
  rw [Finset.sum_insert n, Finset.sum_eq_zero (by grind)] at this
  linear_combination -this

theorem str_le (n : q ∉ J) (o : Ok (insert q J)) (m : h ∈ a.sel J) (m' : g ∈ b.sel J) (z : a.f q h ≠ 0) (z' : b.f q g ≠ 0) :
    c.str (insert q J) ≤ c.str J :=
  ⟨fun x ⟨s, (e : loc x = 0)⟩ => ⟨a.old n o s (by simpa [e, a.f_new s, z'] using c.at_new n o (.inr s) (.inl m')), e⟩,
    fun x ⟨s, (e : c.pr x = 0)⟩ => ⟨b.old n o s (by simpa [e, b.f_new s, z] using c.at_new n o (.inl m) (.inr s)), e⟩⟩

theorem exists_good (o : ∃ J, Ok J) : ∃ J, c.Good J := by
  obtain ⟨J, min⟩ := exists_minimalFor_of_wellFoundedLT Ok (fun J => finrank k (c.str J).1 + finrank k (c.str J).2) o
  obtain ⟨h, m, z, u⟩ := a.pick min.1 (ker loc)
  obtain ⟨g, m', z', u'⟩ := b.pick min.1 (ker c.pr)
  obtain ⟨q, n, o, z, z'⟩ := c.two min.1 m m' z z'
  have := a.fd min.1; have := b.fd min.1
  have : FiniteDimensional k (c.str J).1 := Submodule.finiteDimensional_inf_left _ _
  have : FiniteDimensional k (c.str J).2 := Submodule.finiteDimensional_inf_left _ _
  have l := c.str_le n o m m' z z'
  have := Submodule.finrank_mono l.1; have := Submodule.finrank_mono l.2; have := min.le o
  exact ⟨J, min.1, Prod.ext (by_contra fun e => z (a.f_new ((Submodule.eq_of_le_of_finrank_le l.1 (by omega)).ge ⟨m, u e⟩).1))
    (by_contra fun e => z' (b.f_new ((Submodule.eq_of_le_of_finrank_le l.2 (by omega)).ge ⟨m', u' e⟩).1))⟩

variable [FiniteDimensional k Y]

theorem exact (o : c.Good J) : finrank k (a.sel J) = a.r ∧ finrank k (b.sel J) = b.r ∧ finrank k Y = a.r + b.r ∧
    (a.sel J).map loc = ((b.sel J).map c.pr).dualCoannihilator := by
  have l : (a.sel J).map loc ≤ ((b.sel J).map c.pr).dualCoannihilator := by
    rintro _ ⟨h, m, rfl⟩; rw [Submodule.mem_dualCoannihilator]; rintro _ ⟨g, m', rfl⟩
    have := c.recip J o.1 h m.1 g m'.1
    rwa [Finset.sum_eq_zero fun q k => by simp [(a.mem_selmer_iff₂.1 m).2 q k, (b.mem_selmer_iff₂.1 m').2 q k], add_zero] at this
  have := a.fd o.1; have := b.fd o.1; have := a.le_finrank_sel o.1; have := b.le_finrank_sel o.1; have := c.rank; have := Submodule.finrank_mono l
  have := Subspace.finrank_add_finrank_dualCoannihilator_eq ((b.sel J).map c.pr)
  have e := finrank_cut (a.sel J) loc; have e' := finrank_cut (b.sel J) c.pr
  rw [(Prod.mk.inj o.2).1, finrank_bot] at e; rw [(Prod.mk.inj o.2).2, finrank_bot] at e'
  exact ⟨by omega, by omega, by omega, Submodule.eq_of_le_of_finrank_le l (by omega)⟩

theorem form_eq_zero {J₀} (o : c.Good J₀) {n} (le : n ≤ b.r) (φ : Dual k Y [⋀^Fin n]→ₗ[k] k)
    (H : ∀ J ⊇ J₀, c.Good J → ∀ u : _ → b.sel J, φ (fun i => c.pr (u i)) = 0) (α) : φ α = 0 := by
  induction n with
  | zero => exact (congrArg φ (Subsingleton.elim _ _)).trans (H _ le_rfl o 0)
  | succ n ih =>
    rw [← Matrix.cons_head_tail α]
    refine ih (by omega) (φ.curryLeft _) (fun J sub o u => ?_) _
    replace H : ∀ J ⊇ J₀, c.Good J → ∀ g ∈ b.sel J, ∀ u : _ → b.sel J, φ.curryLeft (c.pr g) (fun i => c.pr (u i)) = 0 := fun J s o g m u =>
      .trans (congrArg φ (funext (Fin.cases rfl fun _ => rfl))) (H J s o (Matrix.vecCons ⟨g, m⟩ u))
    let ω := fun β => (φ.curryLeft β).compLinearMap (c.pr ∘ₗ (b.sel J).subtype)
    change ω _ u = 0
    by_contra ne
    obtain ⟨-, rk, -, ex⟩ := c.exact o
    obtain ⟨u₀, ind⟩ := exists_linearIndependent_cons_of_lt_finrank (not_not.1 (mt ((ω _).map_linearDependent u) ne)) (by omega)
    have : ∀ u, ∃ h ∈ a.sel J, ∀ β, ω β u = β (loc h) := fun u => by
      obtain ⟨y, hy⟩ := (evalEquiv k Y).surjective ⟨⟨(ω · u), by simp [ω]⟩, by simp [ω]⟩
      obtain ⟨h, m, rfl⟩ := ex.ge ((Submodule.mem_dualCoannihilator y).2 (by
        rintro _ ⟨g, m, rfl⟩; exact (LinearMap.congr_fun hy _).trans (H J sub o g m u)))
      exact ⟨h, m, LinearMap.congr_fun hy.symm⟩
    choose h m e using this
    set v : Fin (n + 1) → b.sel J := Fin.cons u₀ u
    obtain ⟨q, new, ok, z⟩ := c.cheb J o.1 (n + 1) (fun i => (-1 : k) ^ i.1 • h (i.removeNth v)) (v ·) (fun _ => (a.H J).smul_mem _ (m _).1)
      (fun i => (v i).2.1) (ne_iff.2 ⟨0, fun z => ne (by simp [v] at z; simp [e, z])⟩) (ind.map' _ (b.sel J).ker_subtype)
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
    rw [mul_ne_zero_iff] at hi
    obtain ⟨g, mg, sg⟩ := b.exists_new new ok rk (v i).2 hi.2
    have := wedge_eq_zero (ω (c.pr g)) (b.f q ∘ₗ (b.sel J).subtype) (fun u z => H _ (sub.trans (J.subset_insert q))
      ⟨ok, eq_bot_mono (c.str_le new ok (Submodule.smul_mem _ _ (m _)) (v i).2 hi.1 hi.2) o.2⟩ g mg
      fun i => ⟨u i, b.mem_selmer_iff₂.2 ⟨((b.drop new ok).1 (u i).2.1).1, (Finset.forall_mem_insert _ _ _).2 ⟨z i, (b.mem_selmer_iff₂.1 (u i).2).2⟩⟩⟩) v
    refine mul_ne_zero z sg (.trans ?_ this)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [e, ← c.at_new new ok (.inl (m _)) (.inr mg), b.f_new mg, map_smul, smul_eq_mul]; dsimp; ring

theorem mem_of_forall (o : c.Good J) {U} (H : ∀ J' ⊇ J, c.Good J' → (a.sel J').map loc ≤ U) (y) : y ∈ U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun α hα => by_contra fun ne => ?_
  obtain ⟨rk, -, -, ex⟩ := c.exact o
  have := Submodule.dualAnnihilator_anti (H J le_rfl o) hα
  rw [ex, Subspace.dualCoannihilator_dualAnnihilator_eq] at this
  obtain ⟨g, m', rfl⟩ := this
  obtain ⟨h, m, z, -⟩ := a.pick o.1 ⊥
  obtain ⟨q, n, ok, z, z'⟩ := c.two o.1 m m' z fun e => by simp [e] at ne
  obtain ⟨x, mx, sx⟩ := a.exists_new n ok rk m z
  have := (Submodule.mem_dualAnnihilator _).1 hα _ (H _ (J.subset_insert q) ⟨ok, eq_bot_mono (c.str_le n ok m m' z z') o.2⟩ ⟨x, mx, rfl⟩)
  simp [← c.at_new n ok (.inr mx) (.inl m'), a.f_new mx, sx, z'] at this
end Pairing

structure Spans (loc : V →ₗ[k] Y) (σ : Type) [Fintype σ] (𝒮 : Set (Submodule k V)) : Prop where
  rank : ∃ U ∈ 𝒮, finrank k U + Fintype.card σ = finrank k Y
  onto : (sSup 𝒮).map loc = ⊤
  form : ∀ φ : Dual k Y [⋀^σ]→ₗ[k] k, (∀ U ∈ 𝒮, U ⊓ ker loc = ⊥ → ∀ α : σ → Dual k Y, (∀ i, ∀ h ∈ U, α i (loc h) = 0) → φ α = 0) → φ = 0

theorem Spans.mono {loc : V →ₗ[k] Y} {σ : Type} [Fintype σ] {s t} (h : Spans loc σ s) (l : s ⊆ t) : Spans loc σ t :=
  ⟨h.rank.imp fun _ h => ⟨l h.1, h.2⟩, eq_top_mono (Submodule.map_mono (sSup_le_sSup l)) h.onto, fun φ k => h.form φ fun U m => k U (l m)⟩

theorem Pairing.exists_spans [FiniteDimensional k Y] {a : Side k V Ok} {b : Side k V' Ok} {loc : V →ₗ[k] Y} (c : Pairing a b loc)
    (o : ∃ J, Ok J) (σ : Type) [Fintype σ] (e : Fintype.card σ = b.r) : ∃ Q, Ok Q ∧ Spans loc σ (a.sel '' Set.Iic Q) := by
  let F : Finset P → Submodule k (MultilinearMap k (fun _ : σ => Dual k Y) k) := fun Q => ⟨⟨⟨
    {φ | ∀ J ⊆ Q, c.Good J → ∀ u : _ → b.sel J, φ (fun i => c.pr (u i)) = 0}, by simp +contextual⟩, by simp⟩, by simp +contextual⟩
  obtain ⟨Q, o, min⟩ := exists_minimalFor_of_wellFoundedLT c.Good (fun Q => (F Q, OrderDual.toDual ((sSup (a.sel '' Set.Iic Q)).map loc))) (c.exists_good o)
  replace min := fun J (s : Q ⊆ J) o => min (j := J) o ⟨fun φ h J k => h J (k.trans s),
    OrderDual.toDual_le_toDual.2 (Submodule.map_mono (sSup_le_sSup (Set.image_mono (Set.Iic_subset_Iic.2 s))))⟩
  refine ⟨Q, o.1, ⟨_, ⟨Q, le_refl Q, rfl⟩, by have := c.exact o; omega⟩, Submodule.eq_top_iff'.2 (c.mem_of_forall o fun J s o =>
    le_trans (Submodule.map_mono (le_sSup (Set.mem_image_of_mem _ Set.self_mem_Iic))) (OrderDual.toDual_le_toDual.1 (min J s o).2)), fun φ H => ?_⟩
  have : φ.toMultilinearMap ∈ F Q := fun J s o u => H _ ⟨J, s, rfl⟩ (Prod.mk.inj o.2).1 _ fun i h m =>
    (Submodule.mem_dualCoannihilator _).1 ((c.exact o).2.2.2.le ⟨h, m, rfl⟩) _ ⟨_, (u i).2, rfl⟩
  exact (φ.domDomCongr_eq_zero_iff (Fintype.equivFin σ)).1 (AlternatingMap.ext (c.form_eq_zero o e.le _ fun J s o u => (min J s o).1 this J le_rfl o _))

end ArtinSoluble.L.Crys.PositionCondition
