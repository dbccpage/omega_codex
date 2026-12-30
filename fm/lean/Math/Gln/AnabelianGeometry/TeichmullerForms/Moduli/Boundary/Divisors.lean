import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Boundary.Stalks

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Zariski
open Transfer Filter
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {X Y : IntermediateField Qbar F} {t e : Set F} {s f : F} {z : Point F}

variable (F) in
structure BDivisor where ofUnits ::
  toUnits : Additive (∀ z : Point F, z.ring.ValueGroupˣ)

namespace BDivisor

instance instAddCommGroup : AddCommGroup (BDivisor F) := Equiv.addCommGroup ⟨toUnits, ofUnits, fun _ => rfl, fun _ => rfl⟩

instance instDFunLikePointValueGroupRing : DFunLike (BDivisor F) (Point F) (·.ring.ValueGroup) :=
  ⟨fun D z => (D.1.toMul z).1, fun ⟨_⟩ ⟨_⟩ h => congrArg ofUnits (funext fun z => Units.ext (congrFun h z))⟩

variable {D E : BDivisor F} {n : ℕ}

@[ext] theorem ext (h : ∀ z, D z = E z) : D = E := DFunLike.ext _ _ h

@[simp] theorem apply_ne_zero : D z ≠ 0 := Units.ne_zero _

@[simp] theorem apply_pos : 0 < D z := zero_lt_iff.2 apply_ne_zero

@[simp] theorem zero_apply : (0 : BDivisor F) z = 1 := rfl

@[simp] theorem add_apply : (D + E) z = D z * E z := rfl

@[simp] theorem nsmul_apply : (n • D) z = D z ^ n := rfl

@[simp] theorem neg_apply : (-D) z = (D z)⁻¹ := Units.val_inv_eq_inv_val _

@[simp] theorem sub_apply : (D - E) z = D z / E z := Units.val_div_eq_div_val _ _

theorem ne_zero_of_le (h : D z ≤ z.ring.valuation f) : f ≠ 0 := by
  rintro rfl
  simp at h

def mk (ℓ : Point F → F) (h : ∀ z, ℓ z ≠ 0) : BDivisor F :=
  ⟨.ofMul fun z => Units.mk0 (z.ring.valuation (ℓ z)) ((map_ne_zero _).2 (h z))⟩

theorem mk_apply {ℓ : Point F → F} {h} : mk ℓ h z = z.ring.valuation (ℓ z) := rfl

def of (ht : IsLinearSystem X t) : BDivisor F :=
  mk (fun z => (ht.exists_inChart z).choose) fun z => ht.ne_zero (ht.exists_inChart z).choose_spec.1

theorem le_of (ht : IsLinearSystem X t) (hs : s ∈ t) : z.ring.valuation s ≤ of ht z :=
  have h := (ht.exists_inChart z).choose_spec
  (div_mem_iff (ht.ne_zero h.1)).1 (h.2 s hs)

theorem of_apply (ht : IsLinearSystem X t) (hs : z.InChart t s) : of ht z = z.ring.valuation s :=
  ((div_mem_iff (ht.ne_zero hs.1)).1 (hs.2 _ (ht.exists_inChart z).choose_spec.1)).antisymm (le_of ht hs.1)

theorem exists_eq_of (ht : IsLinearSystem X t) (z : Point F) : ∃ s ∈ t, z.ring.valuation s = of ht z :=
  ⟨_, (ht.exists_inChart z).choose_spec.1, rfl⟩

variable (X) in
def generated : AddSubmonoid (BDivisor F) where
  carrier := {D | ∃ e, ∃ he : IsLinearSystem X e, of he = D}
  zero_mem' := ⟨1, isLinearSystem_one, ext fun z => (of_apply (t := 1) (s := 1) _ ⟨rfl, by simp⟩).trans (map_one _)⟩
  add_mem' := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨_, he.mul ht, ext fun z =>
      (of_apply _ ((he.exists_inChart z).choose_spec.mul (ht.exists_inChart z).choose_spec)).trans (map_mul _ _ _)⟩

theorem of_mem_generated (ht : IsLinearSystem X t) : of ht ∈ generated X := ⟨t, ht, rfl⟩

theorem mem_generated {ι : Type} [Finite ι] (f : ι → F) (hX : ∀ i, f i ∈ X)
    (le : ∀ z i, z.ring.valuation (f i) ≤ D z) (ge : ∀ z, ∃ i, D z ≤ z.ring.valuation (f i)) : D ∈ generated X := by
  choose i hi using ge
  have he : IsLinearSystem X (Set.range (f ∘ i)) := ⟨(Set.finite_range f).subset (Set.range_comp_subset_range _ _),
    Set.range_nonempty _, fun ⟨z, h⟩ => ne_zero_of_le (hi z) h, Set.range_subset_iff.2 fun _ => hX _⟩
  refine ⟨_, he, ext fun z => le_antisymm ?_ ((hi z).trans (le_of he ⟨z, rfl⟩))⟩
  obtain ⟨_, ⟨_, rfl⟩, h⟩ := exists_eq_of he z
  exact h ▸ le _ _

theorem mem_generated_of_nsmul [IsAlgClosed F] (hn : n ≠ 0) (h : n • D ∈ generated X) : D ∈ generated ⊤ := by
  obtain ⟨e, he, h⟩ := h
  have := he.finite.to_subtype
  choose f hf using fun s : e => IsAlgClosed.exists_pow_nat_eq s.1 hn.bot_lt
  refine mem_generated f (fun _ => trivial) (fun z s => le_of_pow_le_pow_left₀ hn zero_le ?_) fun z => ?_
  · simpa [← hf, h] using le_of (z := z) he s.2
  · obtain ⟨s, hs, eq⟩ := exists_eq_of he z
    exact ⟨⟨s, hs⟩, le_of_pow_le_pow_left₀ hn zero_le (by rw [← map_pow, hf, eq, h, nsmul_apply])⟩

variable (X t) in
def cartier : AddSubgroup (BDivisor F) where
  carrier := {D | ∀ z, ∃ ℓ ∈ X, ∀ᶠ z' in near X t z, D z' = z'.ring.valuation ℓ}
  zero_mem' _ := ⟨1, X.one_mem, by simp⟩
  add_mem' h h' z := by
    obtain ⟨ℓ, hℓ, h⟩ := h z
    obtain ⟨ℓ', hℓ', h'⟩ := h' z
    exact ⟨_, mul_mem hℓ hℓ', (h.and h').mono fun _ h => by simp [h]⟩
  neg_mem' h z := by
    obtain ⟨ℓ, hℓ, h⟩ := h z
    exact ⟨_, inv_mem hℓ, h.mono fun _ h => by simp [h]⟩

theorem of_mem_cartier (ht : IsLinearSystem X t) : of ht ∈ cartier X t := fun z =>
  (ht.exists_inChart z).imp fun _ hs => ⟨ht.subset hs.1, (eventually_inChart ht hs).mono fun _ => of_apply ht⟩

theorem cartier_mono (h : X ≤ Y) : cartier X t ≤ cartier Y t := fun _ hD z =>
  (hD z).imp fun _ hℓ => ⟨h hℓ.1, near_anti h hℓ.2⟩

theorem exists_nsmul_eq [IsAlgClosed F] (hn : n ≠ 0) (h : D ∈ cartier ⊤ t) : ∃ E ∈ cartier ⊤ t, n • E = D := by
  have key z : ∃ ℓ : F, ∀ᶠ z' in near ⊤ t z, D z' = z'.ring.valuation ℓ ^ n := by
    obtain ⟨ℓ, -, h⟩ := h z
    obtain ⟨ℓ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq ℓ hn.bot_lt
    exact ⟨ℓ, by simpa using h⟩
  choose ℓ hℓ using key
  have eq z := of_eventually (hℓ z)
  exact ⟨mk ℓ fun z h => by simpa [h, hn] using eq z, fun z => ⟨ℓ z, trivial, (hℓ z).mono fun z' h =>
    (pow_left_inj₀ zero_le zero_le hn).1 ((eq z').symm.trans h)⟩, ext fun z => (eq z).symm⟩

theorem div_mem_stalk (ht : IsLinearSystem X t) (he : IsLinearSystem X e) (h : of he ∈ cartier ⊤ t)
    (hs : z.InChart e s) (hf : f ∈ e) : f / s ∈ z.stalk ⊤ t := by
  obtain ⟨ℓ, -, h⟩ := h z
  have := eventually_valuation_eq (ht.mono le_top) (ne_zero_of_le (of_eventually h).le)
    (h.mono fun _ h => (le_of he hs.1).trans h.le) ((of_eventually h).ge.trans (of_apply he hs).le)
  refine mem_stalk_of_eventually (ht.mono le_top) trivial ((h.and this).mono fun _ h => ?_)
  rw [div_mem_iff (he.ne_zero hs.1), h.2, ← h.1]
  exact le_of he hf

theorem exists_section_of_eventually (ht : IsLinearSystem X t) {Q : Point F → Prop} (h : ∀ᶠ z' in near X t z, Q z') :
    ∃ n, ∃ β ∈ sections X (t ^ n), (∀ᶠ z' in near X t z, of ht z' ^ n = z'.ring.valuation β) ∧
      ∀ (z' : Point F) s, z'.InChart t s → z' (β / s ^ n) ≠ 0 → Q z' := by
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  obtain ⟨b, hb, hz, h⟩ := exists_chart_of_eventually ht hs h
  obtain ⟨n, hn⟩ := (eventually_mul_pow_mem_sections ht hs.1 hb).exists
  refine ⟨n + 1, _, mul_mem_sections hn (mem_sections_of_mem hs.1 (ht.subset hs.1)), ?_, fun z' s' hs' h0 => ?_⟩
  · filter_upwards [eventually_inChart ht hs, eventually_value_ne_zero (hs.mem_stalk hb) hz] with z' hs hb
    simp [of_apply ht hs, value_ne_zero_iff.1 hb, pow_succ]
  · rw [pow_succ, mul_div_mul_comm, z'.value_mul ((hs'.pow n).div_mem hn) (hs'.2 s hs.1)] at h0
    have hs := (hs'.inChart_iff ht).2 ⟨hs.1, right_ne_zero_of_mul h0⟩
    rw [mul_div_assoc, z'.value_mul (hs.chart_le hb) (div_pow s s' n ▸ pow_mem (hs'.2 s hs.1) n)] at h0
    exact h z' hs (left_ne_zero_of_mul (left_ne_zero_of_mul h0))

theorem exists_valuation_pow_mul_le (ht : IsLinearSystem X t) (hD : D ∈ cartier X t) {β : F}
    (hβ : β ∈ sections X (t ^ n)) (hf : f ∈ X)
    (h : ∀ (z : Point F) s, z.InChart t s → z (β / s ^ n) ≠ 0 → z.ring.valuation f ≤ D z) :
    ∃ m, ∀ z, z.ring.valuation (f * β ^ m) ≤ D z * of ht z ^ (n * m) := by
  have key z : ∃ m₀, ∀ᶠ z' in near X t z, ∀ m ≥ m₀, z'.ring.valuation (f * β ^ m) ≤ D z' * of ht z' ^ (n * m) := by
    obtain ⟨s, hs⟩ := ht.exists_inChart z
    obtain ⟨ℓ, hℓ, hD⟩ := hD z
    have h0 := ne_zero_of_le (of_eventually hD).le
    obtain ⟨b, hb, hz, hbD⟩ := exists_chart_of_eventually ht hs hD
    have hβ := (mem_sections_pow ht).1 hβ s hs.1
    obtain ⟨m₀, hm⟩ := eventually_atTop.1 <| eventually_pow_mul_mem_chart ht.finite hs.1 (mul_mem hb hβ)
      (div_mem hf hℓ) fun z' hs h' => by
        rw [z'.value_mul (hs.chart_le hb) (hs.chart_le hβ), mul_ne_zero_iff] at h'
        exact (div_mem_iff h0).2 ((h z' s hs h'.2).trans (hbD z' hs h'.1).le)
    use m₀
    filter_upwards [eventually_inChart ht hs, eventually_value_ne_zero (hs.mem_stalk hb) hz, hD] with z' hs hb hD m le
    have : b ^ m * (f * β ^ m) / (ℓ * s ^ (n * m)) ∈ z'.ring := by
      convert z'.mem_subalgebra.1 (hs.chart_le (hm m le)) using 1
      ring
    rw [div_mem_iff (by simp [h0, ht.ne_zero hs.1])] at this
    simpa [value_ne_zero_iff.1 hb, hD, of_apply ht hs] using this
  choose m hm using key
  obtain ⟨T, hT⟩ := exists_finset_cover hm
  exact ⟨T.sup m, fun z => (hT z).elim fun _ h => h.2 _ (Finset.le_sup h.1)⟩

theorem eventually_mem_generated (ht : IsLinearSystem X t) (hD : D ∈ cartier X t) :
    ∀ᶠ n : ℕ in atTop, D + n • of ht ∈ generated X := by
  have key z : ∃ n₀, ∃ f : ℕ → F, (∀ n, f n ∈ X) ∧ (∀ n ≥ n₀, ∀ z, z.ring.valuation (f n) ≤ (D + n • of ht) z) ∧
      ∀ᶠ z' in near X t z, ∀ n ≥ n₀, (D + n • of ht) z' = z'.ring.valuation (f n) := by
    obtain ⟨s, hs⟩ := ht.exists_inChart z
    obtain ⟨ℓ, hℓ, h⟩ := hD z
    obtain ⟨n, β, hβ, hz, hQ⟩ := exists_section_of_eventually ht h
    obtain ⟨m, hm⟩ := exists_valuation_pow_mul_le ht hD hβ hℓ fun z s hs h => (hQ z s hs h).ge
    refine ⟨n * m, fun k => ℓ * β ^ m * s ^ (k - n * m), fun k =>
      mul_mem (mul_mem hℓ (pow_mem (mem_of_mem_sections hβ) _)) (pow_mem (ht.subset hs.1) _), fun k hk z => ?_, ?_⟩
    · rw [add_apply, nsmul_apply, ← pow_mul_pow_sub _ hk, ← mul_assoc, map_mul, map_pow]
      exact mul_le_mul' (hm z) (pow_le_pow_left' (le_of ht hs.1) _)
    · filter_upwards [h, hz, eventually_inChart ht hs] with z' h hz hs k hk
      simp [← h, ← hz, ← of_apply ht hs, mul_assoc, ← pow_mul, pow_mul_pow_sub _ hk]
  choose n₀ f hX le eq using key
  obtain ⟨T, hT⟩ := exists_finset_cover eq
  filter_upwards [T.eventually_all.2 fun z _ => eventually_ge_atTop (n₀ z)] with n hn
  exact mem_generated (fun z : T => f z n) (fun _ => hX _ _) (fun _ z => le z n (hn z z.2) _) fun z' =>
    (hT z').elim fun z h => ⟨⟨z, h.1⟩, (h.2 n (hn z h.1)).le⟩

theorem eventually_add_nsmul_mem_generated (ht : IsLinearSystem X t) (hD : D ∈ cartier X t) (hE : E ∈ cartier X t)
    {a : ℕ} (ha : a ≠ 0) (hn : n ≠ 0) (h : a • E - n • of ht ∈ generated X) :
    ∀ᶠ k : ℕ in atTop, D + k • E ∈ generated X := by
  refine Eventually.atTop_of_arithmetic ha fun i _ => ?_
  filter_upwards [(tendsto_id.const_mul_atTop' hn.bot_lt).eventually
    (eventually_mem_generated ht (add_mem hD (nsmul_mem hE i)))] with q hq
  convert add_mem hq (nsmul_mem h q) using 1
  dsimp only [id]
  module

end BDivisor
end MainClauses.AnabelianReciprocity.Forms.Moduli.Zariski
