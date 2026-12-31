import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Finite.Main

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Period Filter Finset
open Grand.Limit (Divisors)
open GaussianFoundations.Ideles (Place pnorm)
open FormsAsCovers.Infinity.True.Finite (on)

section
variable {P : Type} (T : Sheaves P) (S : P → ℝ)

def slights (V : P → ℝ) (A : Set (P → ℝ)) : Submodule ℝ (T.Ob → ℝ) where
  carrier := {δ | (∃ a, T.IsTest (T.LiesOn S) a δ) ∧ ∀ U ∈ A, T.Slight S V U δ}
  zero_mem' := ⟨⟨0, fun _ => by simp, le_rfl, by simp⟩, fun _ _ => .zero⟩
  add_mem' a b := ⟨⟨_, a.1.choose_spec.add b.1.choose_spec⟩, fun U m => (a.2 U m).add (b.2 U m)⟩
  smul_mem' c _ a := ⟨⟨_, a.1.choose_spec.smul c⟩, fun U m => (a.2 U m).smul c⟩

def near (W : Submodule ℝ (T.Ob → ℝ)) : Submodule ℝ (T.Ob → ℝ) where
  carrier := {t | ∀ ε > 0, ∃ w ∈ W, ∀ M, T.LiesOn S M → |t M - w M| ≤ ε * T.mass M}
  zero_mem' _ p := ⟨0, zero_mem _, fun M _ => by simpa using mul_nonneg p.le (T.mass_nonneg M)⟩
  add_mem' a b ε p := let ⟨_, x, a⟩ := a _ (half_pos p); let ⟨_, y, b⟩ := b _ (half_pos p)
    ⟨_, add_mem x y, fun M m => by dsimp; grw [add_sub_add_comm, abs_add_le, a M m, b M m]; linarith⟩
  smul_mem' c _ a ε p := let ⟨η, p, l⟩ := exists_pos_mul_lt p |c|; let ⟨_, x, a⟩ := a η p
    ⟨_, W.smul_mem c x, fun M m => by have := T.mass_nonneg M; dsimp; grw [← mul_sub, abs_mul, a M m, ← mul_assoc, l]⟩

theorem near_mono : Monotone (near T S) := fun _ _ l _ h ε p => (h ε p).imp fun _ => .imp_left (l ·)

theorem mem_near {W t} (z : ∀ M, T.LiesOn S M → t M = 0) : t ∈ near T S W :=
  fun _ p => ⟨0, zero_mem _, fun M m => by simpa [z M m] using mul_nonneg p.le (T.mass_nonneg M)⟩

end

variable {F P ι : Type} [Field F] [NumberField F] [Divisors P] {Y : GaussianFoundations.Flow} {B : Boxes F Y ι} {𝒯 : AddSubmonoid (Y → ℝ)} (D : Base B (total P) 𝒯)
  (T : Sheaves P) (𝔭 : Place F) (s : ℝ)

def nulls (m : ℕ) : Submodule ℝ (T.Ob → ℝ) := near T (D.special 𝔭) <| slights T (D.special 𝔭) (D.z' 𝔭) {D.z 𝔭} ⊔
  ⨆ j ∈ range m, slights T (D.special 𝔭) (D.z 𝔭) (D.band '' {φ | φ ∈ 𝒯 ∧ Window (1 / 16) (s + j * Real.log (pnorm 𝔭)) φ})

def Ignores (Λ : Module.Dual ℝ (ℝ → T.Ob → ℝ)) : Prop := ∀ m t, (∀ s, t s ∈ nulls D T 𝔭 s m) → Λ t = 0

variable {D T 𝔭 s}

theorem nulls_mono : Monotone (nulls D T 𝔭 s) := fun _ _ l => near_mono _ _ (sup_le_sup_left (biSup_mono (range_mono l)) _)

theorem Ignores.shift {Λ} (h : Ignores D T 𝔭 Λ) (a : ℕ) : Ignores D T 𝔭 (Λ ∘ₗ .funLeft ℝ _ (· + a * Real.log (pnorm 𝔭))) := fun m t k =>
  h (a + m) _ fun s => near_mono _ _ (sup_le_sup_left (iSup₂_le fun j l => le_iSup₂_of_le (a + j) (by simpa using l) (by rw [Nat.cast_add, add_mul, add_assoc])) _)
    (k (s + a * Real.log (pnorm 𝔭)))

theorem Ignores.congr {Λ t t'} (h : Ignores D T 𝔭 Λ) (e : ∀ s M, T.LiesOn (D.special 𝔭) M → t s M = t' s M) : Λ t = Λ t' :=
  sub_eq_zero.1 (map_sub Λ t t' ▸ h 0 _ fun s => mem_near _ _ fun M m => sub_eq_zero.2 (e s M m))

theorem mem_nulls {m} {t : ℕ → T.Ob → ℝ} :
    ∑ j ∈ range m, t j ∈ nulls D T 𝔭 s m ↔ D.Decomposes id (1 / 16) T 𝔭 (range m) t fun j => s + j * Real.log (pnorm 𝔭) := by
  refine forall₂_congr fun ε _ => ⟨fun ⟨w, k, l⟩ => ?_, fun ⟨δ, δ', a, b, c, l⟩ => ⟨δ + ∑ j ∈ range m, δ' j, Submodule.add_mem_sup ⟨a, by simpa using b⟩
    (Submodule.sum_mem_biSup fun j m => ⟨(c j m).1, Set.forall_mem_image.2 fun φ h => (c j m).2 φ h.1 h.2⟩), by simpa using l⟩⟩
  obtain ⟨δ, a, w, b, rfl⟩ := Submodule.mem_sup.1 k
  obtain ⟨δ', rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum ..).1 b
  exact ⟨δ, (δ' ·), a.1, a.2 _ rfl, fun j _ => ⟨(δ' j).2.1, fun φ m w => (δ' j).2.2 _ ⟨φ, ⟨m, w⟩, rfl⟩⟩, by simpa using l⟩

theorem eventually_nulls {t} (h : ∀ Λ, Ignores D T 𝔭 Λ → Λ t = 0) : ∀ᶠ m in atTop, ∀ s, t s ∈ nulls D T 𝔭 s m := by
  have mono : Monotone fun m => Submodule.pi .univ (nulls D T 𝔭 · m) := fun _ _ l _ h s o => nulls_mono l (h s o)
  have : t ∈ ⨆ m, Submodule.pi .univ (nulls D T 𝔭 · m) := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).1 fun Λ k =>
    h Λ fun m t i => (Submodule.mem_dualAnnihilator Λ).1 k t (Submodule.mem_iSup_of_mem m fun s _ => i s)
  exact eventually_atTop.2 (((Submodule.mem_iSup_of_directed _ mono.directed_le).1 this).imp fun _ h _ l s => mono l h s trivial)

variable {Ω : Set P} {d : ℕ} [NeZero d]

theorem Inner.slight {Z U V : P → ℝ} (I : Inner Ω Z d) {δ} (v : V ∈ I.V) (p : 0 ≤ V) (u : U ∈ I.V) (q : 0 ≤ U) (h : I.T.Slight (on Ω Z) (on Ω V) (on Ω U) δ) :
    I.S.Slight Z V U (I.extend δ) := fun m => (h m).imp fun c => .imp_right fun l => I.forall_iff.2 fun M k => by
  rw [I.extend_apply, ← I.inside.cone v p, I.inside.mass]
  exact l M (I.liesOn M) ((I.inside.kills (I.V.smul_mem (m : ℝ) u) (smul_nonneg m.cast_nonneg q)).2 k)

variable (D 𝔭) in
theorem inner_decomposes [Countable 𝒯] : ∀ᶠ I in inner Ω (D.special 𝔭) d, ∀ ⦃A t t' s⦄, D.Decomposes Subtype.val (1 / 16) I.T 𝔭 A t' s →
    (∀ j M, t j (I.ι M) = t' j M) → D.Decomposes id (1 / 16) I.S 𝔭 A t s := by
  filter_upwards [inner_mem (D.legs_div 𝔭).1, inner_mem (D.legs_div 𝔭).2, eventually_countable_forall.2 fun ψ : 𝒯 => inner_mem (Ω := Ω) (Z := D.special 𝔭) (d := d) (D.band_mem_div ψ.2)]
    with I z z' band A t t' s h e ε pos
  obtain ⟨δ, δ', a, b, c, l⟩ := h ε pos
  have test {δ} (a) (h : I.T.IsTest (I.T.LiesOn (on Ω (D.special 𝔭))) a δ) : I.S.IsTest (I.S.LiesOn (D.special 𝔭)) a (I.extend δ) := I.isTest_iff.1 (by simpa)
  exact ⟨I.extend δ, fun j => I.extend (δ' j), a.imp test, I.slight z' (D.legs_nonneg 𝔭).2 z (D.legs_nonneg 𝔭).1 b,
    fun j m => ⟨(c j m).1.imp test, fun φ k w => I.slight z (D.legs_nonneg 𝔭).1 (band ⟨φ, k⟩) (D.bandFunctionNonneg k) ((c j m).2 φ k w)⟩,
    I.forall_iff.2 fun M => by simpa [e, I.inside.mass] using l M (I.liesOn M)⟩

end FormsAsCovers.Summit.Fibres
