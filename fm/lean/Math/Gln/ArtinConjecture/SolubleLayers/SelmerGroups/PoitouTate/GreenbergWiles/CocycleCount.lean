import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Pontryagin
namespace ArtinSoluble.PoitouTate₃.GreenbergWiles₃
open Function
variable {Γ ι M N Q M' N' Q' A : Type} [Group Γ] [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q] [AddCommGroup M']
  [AddCommGroup N'] [AddCommGroup Q'] [AddCommGroup A]

section
variable (𝓕 : Filter Γ) (D : ι → Subgroup Γ) (α : Γ → A →+ A) (n : ℕ) (ρ : Γ → M →+ M) (σ : Γ → N →+ N) (τ : Γ → Q →+ Q)

structure Mod : Prop where
  finite : Finite M
  tors : ∀ m : M, n • m = 0
  one : ∀ m, ρ 1 m = m
  mul : ∀ a b m, ρ (a * b) m = ρ a (ρ b m)
  triv : ∀ᶠ g in 𝓕, ∀ m, ρ g m = m

def Z : AddSubgroup (Γ → M) where
  carrier := {h | (∀ a b, h (a * b) = h a + ρ a (h b)) ∧ ∀ᶠ g in 𝓕, h g = 0}
  zero_mem' := by simp
  add_mem' x y := ⟨fun a b => by simp [x.1, y.1]; abel, (x.2.and y.2).mono fun g h => by simp [h]⟩
  neg_mem' x := ⟨fun a b => by simp [x.1]; abel, x.2.mono fun g h => by simp [h]⟩

def Sha : AddSubgroup (Γ → M) where
  carrier := {h | h ∈ Z 𝓕 ρ ∧ ∀ v, OneCoboundary ρ (D v) h}
  zero_mem' := ⟨zero_mem _, fun _ => ⟨0, by simp⟩⟩
  add_mem' x y := ⟨add_mem x.1 y.1, fun v => let ⟨a, ha⟩ := x.2 v; let ⟨b, hb⟩ := y.2 v
    ⟨a + b, fun g hg => by simp [ha g hg, hb g hg]; abel⟩⟩
  neg_mem' x := ⟨neg_mem x.1, fun v => let ⟨a, ha⟩ := x.2 v; ⟨-a, fun g hg => by simp [ha g hg]; abel⟩⟩

def TrivialisedCocycles : Set ((Γ → M) × (ι → M)) := {x | x.1 ∈ Z 𝓕 ρ ∧ ∀ v, ∀ g ∈ D v, x.1 g = ρ g (x.2 v) - x.2 v}

structure Short (i : M →+ N) (π : N →+ Q) : Prop where
  left : ∀ g m, i (ρ g m) = σ g (i m)
  right : ∀ g m, π (σ g m) = τ g (π m)
  inj : Injective i
  exact : Exact i π
  surj : Surjective π

structure Dual (ρ' : Γ → M' →+ M') (B : M →+ M' →+ A) : Prop where
  left : Mod 𝓕 (Nat.card A) ρ
  right : Mod 𝓕 (Nat.card A) ρ'
  equiv : ∀ g x y, B (ρ g x) (ρ' g y) = α g (B x y)
  sepLeft : ∀ x, (∀ y, B x y = 0) → x = 0
  sepRight : ∀ y, (∀ x, B x y = 0) → y = 0
end

variable {𝓕 : Filter Γ} {D : ι → Subgroup Γ} {n : ℕ} {ρ : Γ → M →+ M} {σ : Γ → N →+ N} {τ : Γ → Q →+ Q} {ρ' : Γ → M' →+ M'}
  {σ' : Γ → N' →+ N'} {τ' : Γ → Q' →+ Q'} {α : Γ → A →+ A} {i : M →+ N} {π : N →+ Q} {B : M →+ M' →+ A} {B₁ : N →+ N' →+ A}
  {B₂ : Q →+ Q' →+ A}

instance [Finite (Z 𝓕 ρ)] : Finite (Sha 𝓕 D ρ) := .of_injective _ (AddSubgroup.inclusion_injective (H := Sha 𝓕 D ρ) (K := Z 𝓕 ρ) fun _ h => h.1)
instance [Finite (Z 𝓕 ρ)] [Finite M] [Finite ι] : Finite (TrivialisedCocycles 𝓕 D ρ) :=
  ((Set.toFinite (Z 𝓕 ρ : Set (Γ → M))).prod Set.finite_univ).subset fun _ h => ⟨h.1, trivial⟩
instance {H : Subgroup Γ} : Nonempty (H0 ρ H) := ⟨0, fun _ _ => map_zero _⟩

theorem Mod.coboundary (m : Mod 𝓕 n ρ) (x : M) : (fun g => ρ g x - x) ∈ Z 𝓕 ρ :=
  ⟨by simp [m.mul], m.triv.mono fun g h => by simp [h]⟩

theorem card_trivialisedCocycles [Fintype ι] : Nat.card (TrivialisedCocycles 𝓕 D ρ) = Nat.card (Sha 𝓕 D ρ) * ∏ v, Nat.card (H0 ρ (D v)) := by
  choose t ht using fun h : Sha 𝓕 D ρ => h.2.2
  rw [← Nat.card_pi, ← Nat.card_prod]
  refine (Nat.card_eq_of_bijective (fun x => ⟨(x.1.1, fun v => t x.1 v + (x.2 v).1), x.1.2.1, fun v g hg => by
    simp [ht x.1 v g hg, (x.2 v).2 g hg]⟩) ⟨?_, fun x => ?_⟩).symm
  · rintro ⟨a, b⟩ ⟨c, d⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Subtype.mk.inj e)
    obtain rfl : a = c := Subtype.ext e1
    exact congrArg _ (funext fun v => Subtype.ext (add_left_cancel (congrFun e2 v)))
  · let h : Sha 𝓕 D ρ := ⟨x.1.1, x.2.1, fun v => ⟨_, x.2.2 v⟩⟩
    refine ⟨(h, fun v => ⟨x.1.2 v - t h v, fun g hg => ?_⟩), by simp [h]⟩
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub, ← ht h v g hg, ← x.2.2 v g hg]

variable (𝓕) in
def cocycleMap₂ (e : ∀ g m, i (ρ g m) = σ g (i m)) : Z 𝓕 ρ →+ Z 𝓕 σ :=
  .mk' (fun h => ⟨fun g => i (h.1 g), by simp [h.2.1, e], h.2.2.mono fun g h => by simp [h]⟩) fun a b => by ext; simp

theorem card_cocycles_mul_card_range_zmap (e : ∀ g m, i (ρ g m) = σ g (i m)) (e' : ∀ g m, π (σ g m) = τ g (π m)) (inj : Injective i) (ex : Exact i π) :
    Nat.card (Z 𝓕 ρ) * Nat.card (cocycleMap₂ 𝓕 e').range = Nat.card (Z 𝓕 σ) := by
  rw [← (cocycleMap₂ 𝓕 e').ker.card_mul_index, AddSubgroup.index_ker]
  congr 1
  refine Nat.card_eq_of_bijective (fun h => ⟨cocycleMap₂ 𝓕 e h, Subtype.ext (funext fun g => ex.apply_apply_eq_zero _)⟩)
    ⟨fun a b h => Subtype.ext (funext fun g => inj (congrArg (·.1.1 g) h)), fun k => ?_⟩
  choose h hh using fun g => (ex (k.1.1 g)).1 (congrArg (·.1 g) (AddMonoidHom.mem_ker.1 k.2))
  exact ⟨⟨h, fun a b => inj (by simp [hh, e, k.1.2.1]), k.1.2.2.mono fun g hg => inj (by simp [hh, hg])⟩,
    Subtype.ext (Subtype.ext (funext hh))⟩

omit [Group Γ] in
theorem Short.card (s : Short ρ σ τ i π) : Nat.card N = Nat.card M * Nat.card Q := by
  rw [← π.ker.card_mul_index, AddSubgroup.index_ker, π.range_eq_top.2 s.surj, AddSubgroup.card_top, s.exact.addMonoidHom_ker_eq,
    Nat.card_congr (AddMonoidHom.ofInjective s.inj).toEquiv]

theorem Mod.exists_short (m : Mod 𝓕 n σ) (S : AddSubgroup N) (hS : ∀ g, ∀ x ∈ S, σ g x ∈ S) :
    ∃ ρ τ, Mod 𝓕 n ρ ∧ Mod 𝓕 n τ ∧ Short ρ σ τ S.subtype (QuotientAddGroup.mk' S) := by
  have := m.finite
  have s := QuotientAddGroup.mk'_surjective S
  have c {x y : N} (h : x = y) := congrArg (QuotientAddGroup.mk' S) h
  exact ⟨fun g => ((σ g).comp S.subtype).codRestrict S fun x => hS g x x.2, fun g => QuotientAddGroup.map S S (σ g) (hS g),
    ⟨inferInstance, fun x => Subtype.ext (m.tors x), fun x => Subtype.ext (m.one x), fun a b x => Subtype.ext (m.mul a b x),
      m.triv.mono fun _ h x => Subtype.ext (h x)⟩,
    ⟨inferInstance, s.forall.2 fun x => c (m.tors x), s.forall.2 fun x => c (m.one x), fun a b => s.forall.2 fun x => c (m.mul a b x),
      m.triv.mono fun _ h => s.forall.2 fun x => c (h x)⟩, fun _ _ => rfl, fun _ _ => rfl, Subtype.val_injective, fun x => by simp, s⟩

theorem Mod.exists_step {p : ℕ} [hp : Fact p.Prime] (m : Mod 𝓕 n σ) (t : IsTorsionKilledByPow p N) (K : AddSubgroup N)
    (hK : ∀ g, ∀ x ∈ K, σ g x ∈ K) (h0 : K ≠ ⊥) : ∃ S ≤ K, (∀ x : S, p • x = 0) ∧ Nat.card (N ⧸ S) < Nat.card N ∧
      ∃ ρ τ, Mod 𝓕 n ρ ∧ Mod 𝓕 n τ ∧ Short ρ σ τ S.subtype (QuotientAddGroup.mk' S) := by
  have := m.finite
  let S := K ⊓ (nsmulAddMonoidHom p).ker
  refine ⟨S, inf_le_left, fun x => Subtype.ext x.2.2, ?_, m.exists_short S fun g x hx =>
    ⟨hK g x hx.1, show p • σ g x = 0 by rw [← map_nsmul, show p • x = 0 from hx.2, map_zero]⟩⟩
  rw [S.card_eq_card_quotient_mul_card_addSubgroup]
  refine lt_mul_of_one_lt_right Nat.card_pos (S.one_lt_card_iff_ne_bot.2 fun h => h0 (K.eq_bot_iff_forall.2 fun x hx => ?_))
  obtain ⟨k, hk⟩ := t
  specialize hk x
  induction k with
  | zero => simpa using hk
  | succ k ih => exact ih (S.eq_bot_iff_forall.1 h _ ⟨K.nsmul_mem hx _, by rwa [pow_succ', mul_smul] at hk⟩)

theorem Dual.flip (d : Dual 𝓕 α ρ ρ' B) : Dual 𝓕 α ρ' ρ B.flip := ⟨d.right, d.left, fun g x y => d.equiv g y x, d.sepRight, d.sepLeft⟩
theorem Dual.ext (d : Dual 𝓕 α ρ ρ' B) {y y'} (h : ∀ x, B x y = B x y') : y = y' := sub_eq_zero.1 (d.sepRight _ (by simp [h]))
theorem Dual.tors (d : Dual 𝓕 α ρ ρ' B) (h : ∀ x : M, n • x = 0) (y : M') : n • y = 0 :=
  d.sepRight _ fun x => by simpa using congrArg (B · y) (h x)

variable [Finite A] [IsAddCyclic A]

theorem Dual.surj (d : Dual 𝓕 α ρ ρ' B) (f : M →+ A) : ∃ y, ∀ x, B x y = f x :=
  have := d.left.finite
  (surjective_of_sep B.flip d.sepLeft f).imp fun _ h => DFunLike.congr_fun h

theorem Mod.exists_dual (m : Mod 𝓕 (Nat.card A) ρ) (a : Mod 𝓕 (Nat.card A) α) : ∃ ρ', Dual 𝓕 α ρ ρ' AddMonoidHom.eval := by
  have := m.finite
  refine ⟨fun g => .mk' (fun f => (α g).comp (f.comp (ρ g⁻¹))) fun _ _ => by ext; simp, m,
    ⟨DFunLike.finite _, fun f => by ext; exact a.tors _, fun f => by ext; simp [m.one, a.one], fun _ _ f => by ext; simp [m.mul, a.mul], ?_⟩,
    by simp [← m.mul, m.one], fun x h => ?_, fun y h => AddMonoidHom.ext h⟩
  · filter_upwards [m.triv, a.triv] with g h h' f
    ext x
    have : ρ g⁻¹ x = x := by simpa [m.one, h] using (m.mul g g⁻¹ x).symm
    simp [h', this]
  · have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
    exact eq_zero_of_hom m.tors x fun f => by simpa using h ((zmodAddCyclicAddEquiv ‹_›).toAddMonoidHom.comp f)

theorem Dual.exists_adjoint (d : Dual 𝓕 α ρ ρ' B) (d₁ : Dual 𝓕 α σ σ' B₁) (e : ∀ g m, i (ρ g m) = σ g (i m)) :
    ∃ j : N' →+ M', (∀ g y, j (σ' g y) = ρ' g (j y)) ∧ (∀ x y, B x (j y) = B₁ (i x) y) ∧ (Surjective i → Injective j) := by
  choose j hj using fun y => d.surj ((B₁.flip y).comp i)
  have hj : ∀ y x, B x (j y) = B₁ (i x) y := hj
  refine ⟨.mk' j fun a b => d.ext (by simp [hj]), fun g y => d.ext fun x => ?_, fun x y => hj y x,
    fun s a b (h : j a = j b) => d₁.ext (s.forall.2 fun x => by rw [← hj, h, hj])⟩
  obtain ⟨x, rfl⟩ : ∃ x', ρ g x' = x := ⟨ρ g⁻¹ x, by simp [← d.left.mul, d.left.one]⟩
  simp [hj, d.equiv, e, d₁.equiv]

theorem Short.card_dual_le (s : Short ρ σ τ i π) (d : Dual 𝓕 α ρ ρ' B) (d₁ : Dual 𝓕 α σ σ' B₁) (d₂ : Dual 𝓕 α τ τ' B₂)
    [Finite (Z 𝓕 ρ')] : Nat.card (Z 𝓕 σ') ≤ Nat.card (Z 𝓕 τ') * Nat.card (Z 𝓕 ρ') := by
  obtain ⟨j, j1, j2, -⟩ := d.exists_adjoint d₁ s.left
  obtain ⟨k, k1, k2, k3⟩ := d₁.exists_adjoint d₂ s.right
  refine (card_cocycles_mul_card_range_zmap k1 j1 (k3 s.surj) fun y => ⟨fun h => ?_, ?_⟩).ge.trans (Nat.mul_le_mul_left _ (AddSubgroup.card_le_card_addGroup _))
  · obtain ⟨z, hz⟩ := d₂.surj (π.liftOfSurjective s.surj ⟨B₁.flip y, fun x hx => by
      obtain ⟨x, rfl⟩ := (s.exact x).1 hx; simp [← j2, h]⟩)
    exact ⟨z, d₁.ext fun x => by simp [k2, hz]⟩
  · rintro ⟨z, rfl⟩
    exact d.sepRight _ fun x => by simp [j2, k2, s.exact.apply_apply_eq_zero]

end ArtinSoluble.PoitouTate₃.GreenbergWiles₃
