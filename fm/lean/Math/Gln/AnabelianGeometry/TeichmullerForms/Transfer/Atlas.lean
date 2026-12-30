import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Levels
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Norms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open Filter
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {d : ℕ}

theorem Point.IsGenerator.value_eq_zero {z : Point F} {M : Submodule Qbar F} {γ γ' f : F}
    (h : z.IsGenerator M γ) (h' : z.IsGenerator M γ') (hf : f ∈ M) (h0 : z (f / γ) = 0) :
    z (f / γ') = 0 := by
  rw [← div_mul_div_cancel₀ h.2.1, z.value_mul (h.2.2 f hf) (h'.2.2 γ h.1), h0, zero_mul]

namespace Tower
variable (T : Tower p F)

structure IsCutoff (M : Submodule Qbar F) (u : Set F) (G : F) : Prop where
  mem : G ∈ T.X
  mul_mem : ∀ f ∈ sections ⊤ (u * u * u), G * f ∈ M
  value_eq : ∀ f ∈ sections ⊤ (u * u * u), ∀ z ∉ T.domain u, ∀ γ, z.IsGenerator M γ → z (G * f / γ) = 0

def GeneratesOnFibre (M : Submodule Qbar F) (z : Point F) (G : F) : Prop :=
  ∀ z', Point.SameCentre T.X T.t z z' → G ≠ 0 ∧ ∀ f ∈ M, f / G ∈ z'.stalk ⊤ T.t

variable {C : Coordinates F d} (hC : ∀ i, C.x i ∈ T.X)
include hC

theorem eventually_isCutoff {u : Set F} (hu : u.Finite) {s b : F} (hs : s ∈ T.t) (hb : b ∈ chart T.X T.t s)
    (hbu : ∀ f ∈ u ∪ u * u * u, b * f ∈ chart T.X T.t s) : ∀ᶠ j in atTop, ∀ e, IsLinearSystem T.X e →
      ∀ a ∈ e, ∀ y : Fin d → T.t, T.IsCutoff (C.topForms (e * T.t ^ j)) u
        (a * s ^ j * C.jacobian (fun i => y i / s) * b ^ 2) := by
  have ht := T.isLinearSystem
  have hst : ∀ s ∈ T.t, s ∈ sections ⊤ T.t := fun s hs => mem_sections_of_mem hs trivial
  obtain ⟨m, hm, hmu⟩ := ((eventually_mul_pow_mem_sections ht hs hb).and
    (((hu.mul hu).mul hu).eventually_all.2 fun f hf =>
      eventually_mul_pow_mem_sections ht hs (hbu f (.inr hf)))).exists
  filter_upwards [eventually_ge_atTop (d + 1 + m + (m + 1))] with j hj e he a ha y
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  have key (f) (hf : f ∈ sections ⊤ (u * u * u)) (β) (hβ : β ∈ sections ⊤ (T.t ^ (m + 1))) :
      s ^ (d + 1) * C.jacobian (fun i => y i / s) * (a * s ^ n * (b * s ^ m * f) * β) ∈
        C.topForms (e * T.t ^ (d + 1 + m + (m + 1) + n)) := by
    have h1 : b * s ^ m * f ∈ sections ⊤ (T.t ^ m) := by
      refine sections_le_of_subset (K' := T.X) ?_
        (mul_mem_sections (mem_sections_of_mem (Set.mem_singleton (b * s ^ m)) trivial) hf)
      rintro _ ⟨_, rfl, f, hf, rfl⟩
      simpa only [mul_right_comm b, SetLike.mem_coe] using hmu f hf
    convert C.mul_mem_topForms (C.wronskian_mem_topForms (hst s hs) fun i => hst _ (y i).2)
      (mul_mem_sections (mul_mem_sections (mul_mem_sections (mem_sections_of_mem (K := ⊤) ha trivial)
        (pow_mem_sections (hst s hs) n)) h1) hβ) using 2
    simp only [pow_add, mul_comm, mul_left_comm, mul_assoc]
  have hβ : b * s ^ m * s ∈ sections ⊤ (T.t ^ (m + 1)) :=
    pow_succ T.t m ▸ mul_mem_sections (sections_mono le_top subset_rfl hm) (hst s hs)
  refine ⟨?_, fun f hf => ?_, fun f hf z hz γ hγ => ?_⟩
  · exact mul_mem (mul_mem (mul_mem (he.subset ha) (pow_mem (ht.subset hs) _))
      (C.jacobian_mem hC fun i => div_mem (ht.subset (y i).2) (ht.subset hs))) (pow_mem hb.1 2)
  · convert key f hf _ hβ using 1; ring
  obtain ⟨s', hs', h0⟩ : ∃ s', z.InChart T.t s' ∧ z (b * s ^ m * s / s' ^ (m + 1)) = 0 := by
    by_cases hzs : z.InChart T.t s
    · refine ⟨s, hzs, by_contra fun h => hz fun f hf => ⟨s, hzs, b, hb, ?_, hbu f (.inl hf)⟩⟩
      rwa [mul_assoc, ← pow_succ, mul_div_cancel_right₀ _ (pow_ne_zero _ (ht.ne_zero hs))] at h
    obtain ⟨s', hs'⟩ := ht.exists_inChart z
    refine ⟨s', hs', ?_⟩
    rw [pow_succ, mul_div_mul_comm, z.value_mul ((hs'.pow m).div_mem hm) (hs'.2 s hs)]
    exact mul_eq_zero_of_right _ (by_contra fun h => hzs ((hs'.inChart_iff ht).2 ⟨hs, h⟩))
  have h1 := z.value_mul ((hs'.pow _).div_mem hβ)
    (hγ.2.2 _ (key f hf _ (pow_mem_sections (hst s' hs'.1) (m + 1))))
  rw [h0, zero_mul] at h1
  have := ht.ne_zero hs'.1
  refine Eq.trans (congrArg z ?_) h1
  field_simp
  ring

omit hC in
theorem exists_generatesOnFibre {z : Point F} (hz : z ∈ T.interior) {s b : F} (hs : z.InChart T.t s)
    (hb : b ∈ chart T.X T.t s) (hzb : z b ≠ 0) {e : Set F} (he : IsFree T.X T.t e) (j : ℕ) :
    ∃ a ∈ e, ∃ y : Fin d → T.t, T.GeneratesOnFibre (C.topForms (e * T.t ^ j)) z
      (a * s ^ j * C.jacobian (fun i => y i / s) * b ^ 2) := by
  have ht := T.isLinearSystem
  obtain ⟨a, ha⟩ := he.1.exists_inChart z
  obtain ⟨C', hC', hx⟩ := T.exists_isEtaleAt C hs
  refine ⟨a, ha.1, fun i => ⟨_, hx i⟩, fun z' hz' => ?_⟩
  simp only [mul_div_cancel_right₀ _ (ht.ne_zero hs.1)]
  have hst := hz'.stalk_eq ht
  have hle : z.stalk T.X T.t ⊆ z'.stalk ⊤ T.t := hst ▸ Point.stalk_mono le_top
  have hE : C'.IsEtaleAt ⊤ T.t z' :=
    (T.isUnramified_top (T.mem_interior hz hz')).isEtaleAt ht le_top ⟨hst ▸ hC'.x_mem, hst ▸ hC'.D_mem⟩
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (he.1.ne_zero ha.1) (pow_ne_zero _ (ht.ne_zero hs.1)))
    (C.jacobian_ne_zero C')) (pow_ne_zero _ (z.ne_zero_of_value_ne_zero hzb)), fun f hf => ?_⟩
  rw [← div_div, div_eq_mul_inv, ← inv_pow]
  exact (z'.localRing (ht.mono le_top)).mul_mem
    (hE.div_mem_stalk (ht.mono le_top) (fun _ => trivial) trivial (fun s' hs' =>
      hle ((he.mul ht (ht.isFree.pow ht j)).div_mem_stalk ht (ha.mul (hs.pow j)) hs')) hf trivial)
    ((z'.localRing (ht.mono le_top)).pow_mem (hle (Point.inv_mem_stalk (hs.mem_stalk hb) hzb)) 2)

theorem exists_atlas {Q : Set F → Prop} (hQ : ∀ z ∈ T.interior, ∃ u : Set F, u.Finite ∧ z ∈ T.domain u ∧ Q u) :
    ∀ᶠ j in atTop, ∀ e, IsFree T.X T.t e → ∃ 𝒢 : Finset F,
      (∀ G ∈ 𝒢, ∃ u, Q u ∧ T.IsCutoff (C.topForms (e * T.t ^ j)) u G) ∧
      ∀ z ∈ T.interior, ∃ G ∈ 𝒢, T.GeneratesOnFibre (C.topForms (e * T.t ^ j)) z G := by
  have ht := T.isLinearSystem
  choose u hu hzu hQ using fun z : T.interior => hQ z.1 z.2
  choose s hs using fun z : T.interior => ht.exists_inChart z.1
  choose b hb hzb hbu using fun z : T.interior =>
    (hs z).exists_denominator ht ((hu z).union (((hu z).mul (hu z)).mul (hu z))) (by
      rintro _ (h | ⟨_, ⟨f, hf, g, hg, rfl⟩, h, hh, rfl⟩)
      · exact hzu z h
      · exact (z.1.localRing ht).mul_mem ((z.1.localRing ht).mul_mem (hzu z hf) (hzu z hg)) (hzu z hh))
  obtain ⟨S, hS⟩ := Point.exists_finset_cover ht T.fg (fun z => insert (b z)⁻¹ ((· / s z) '' T.t))
    (fun z => (ht.finite.image _).insert _) fun z =>
      Set.insert_subset (Point.inv_mem_stalk ((hs z).mem_stalk (hb z)) (hzb z))
        (Set.image_subset_iff.2 fun _ h => (hs z).mem_stalk (div_mem_chart ht (hs z).1 h))
  filter_upwards [(eventually_all_finset S).2 fun z _ =>
    T.eventually_isCutoff hC (hu z) (hs z).1 (hb z) (hbu z)] with j hj e he
  have := he.1.finite.to_subtype
  have := ht.finite.to_subtype
  refine ⟨(Set.finite_range fun k : S × e × (Fin d → T.t) =>
    k.2.1.1 * s k.1 ^ j * C.jacobian (fun i => k.2.2 i / s k.1) * b k.1 ^ 2).toFinset, ?_, fun z hz => ?_⟩ <;>
    simp only [Set.Finite.mem_toFinset]
  · rintro _ ⟨k, rfl⟩
    exact ⟨_, hQ k.1, hj _ k.1.2 e he.1 _ k.2.1.2 _⟩
  obtain ⟨x, hx, h⟩ := hS z hz
  have hzs : z.InChart T.t (s x) :=
    ⟨(hs x).1, fun s' hs' => Point.mem_ring_of_mem_stalk (h (.inr ⟨s', hs', rfl⟩))⟩
  obtain ⟨a, ha, y, hy⟩ := T.exists_generatesOnFibre (C := C) hz hzs (hb x)
    (z.value_ne_zero_iff.2 ⟨x.1.ne_zero_of_value_ne_zero (hzb x), hzs.chart_le (hb x),
      Point.mem_ring_of_mem_stalk (h (.inl rfl))⟩) he j
  exact ⟨_, ⟨(⟨x, hx⟩, ⟨a, ha⟩, y), rfl⟩, hy⟩

end Tower
end MainClauses.AnabelianReciprocity.Forms.Transfer
