import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Division.Skoda
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Levels

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Division
open Submodule Filter
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {K : IntermediateField Qbar F}
  {t e w : Set F} {s ε f : F} {d j : ℕ} {C C' : Coordinates F d} {z : Point F}

theorem div_frame_mem_stalk (ht : IsLinearSystem K t) (hx : ∀ i, C.x i ∈ K) (he : IsFree K t e)
    (hC' : C'.IsEtaleAt K t z) (hε : z.InChart e ε) (hf : f ∈ forms C K e) :
    f / (ε * C.jacobian C'.x) ∈ z.stalk K t :=
  hC'.div_mem_stalk ht hx (he.1.subset hε.1) (fun _ => he.div_mem_stalk ht hε) hf.1 hf.2

theorem wronskian_mem_forms (ht : IsLinearSystem K t) (hx : ∀ i, C.x i ∈ K) (hs : s ∈ t) {y : Fin d → F}
    (hy : ∀ i, y i * s ∈ t) : s ^ (d + 1) * C.jacobian y ∈ forms C K (t ^ (d + 1)) := by
  have hs₀ := ht.ne_zero hs
  refine ⟨?_, K.mul_mem (pow_mem (ht.subset hs) _) (C.jacobian_mem hx fun i => ?_)⟩
  · simpa [hs₀] using C.wronskian_mem_topForms (subset_sections_top t hs) fun i => subset_sections_top t (hy i)
  · simpa [hs₀] using K.div_mem (ht.subset (hy i)) (ht.subset hs)

theorem eventually_exists_inverse (ht : IsLinearSystem K t) (hw : IsFree K t w) :
    ∀ᶠ n in atTop, ∃ e, IsFree K t e ∧ (∀ ε ∈ e, ∀ γ ∈ w, ε * γ ∈ sections K (t ^ n)) ∧
      ∀ z : Point F, ∃ ε ∈ e, ∃ γ ∈ w, ∃ s, z.InChart t s ∧ z (ε * γ / s ^ n) ≠ 0 := by
  choose s hs using ht.exists_inChart
  choose γ hγ hγw using hw.2
  choose b hb hzb hbw using fun z =>
    (hs z).exists_denominator ht (hw.1.finite.image (· / γ z)) (Set.image_subset_iff.2 (hγw z))
  have hb₀ := fun z : Point F => z.ne_zero_of_value_ne_zero (hzb z)
  have hs₀ := fun z => ht.ne_zero (hs z).1
  have hγ₀ := fun z => hw.1.ne_zero (hγ z)
  obtain ⟨I, hI⟩ := Point.exists_finite_cover Set.finite_empty
    (fun z => (ht.finite.image (· / s z)).insert (b z)⁻¹)
    fun z _ => ⟨z, Set.insert_subset (z.inv_mem (hzb z)) (Set.image_subset_iff.2 (hs z).2)⟩
  filter_upwards [I.eventually_all.2 fun z _ => hw.1.finite.eventually_all.2 fun γ' hγ' =>
    eventually_mul_pow_mem_sections ht (hs z).1 (hbw z _ ⟨γ', hγ', rfl⟩)] with n hn
  set e := (fun z => b z * s z ^ n / γ z) '' I
  have h₁ : ∀ ε ∈ e, ∀ γ ∈ w, ε * γ ∈ sections K (t ^ n) := by
    rintro _ ⟨z, hz, rfl⟩ γ' hγ'
    convert hn z hz γ' hγ' using 1
    ring
  have h₂ : ∀ z : Point F, ∃ ε ∈ e, ∃ γ ∈ w, ∃ s, z.InChart t s ∧ z (ε * γ / s ^ n) ≠ 0 := fun z => by
    obtain ⟨i, hi, h⟩ := hI z.ring z.algebraMap_mem (Set.empty_subset _)
    rw [Set.insert_subset_iff, Set.image_subset_iff] at h
    have hz : z.InChart t (s i) := ⟨(hs i).1, h.2⟩
    refine ⟨_, ⟨i, hi, rfl⟩, _, hγ i, _, hz, ?_⟩
    simpa [hs₀, hγ₀] using z.value_ne_zero_iff.2 ⟨hb₀ i, hz.chart_le (hb i), h.1⟩
  refine ⟨e, ⟨⟨I.finite_toSet.image _, (h₂ (Classical.arbitrary _)).imp fun _ h => h.1,
    by simp [e, hb₀, hs₀, hγ₀], ?_⟩, fun z => ?_⟩, h₁, h₂⟩
  · rintro _ ⟨z, -, rfl⟩
    exact K.div_mem (K.mul_mem (hb z).1 (pow_mem (ht.subset (hs z).1) n)) (hw.1.subset (hγ z))
  · obtain ⟨ε, hε, γ, hγ, s, hs, h⟩ := h₂ z
    have hmem := fun ε hε => hs.mem_stalk ((mem_sections_pow ht).1 (h₁ ε hε γ hγ) s hs.1)
    refine ⟨ε, hε, fun ε' hε' => ?_⟩
    rw [← mul_div_mul_right _ _ (hw.1.ne_zero hγ), ← div_div_div_cancel_right₀ (pow_ne_zero n (ht.ne_zero hs.1)),
      div_eq_mul_inv]
    exact (z.localRing ht).mul_mem (hmem ε' hε') (Point.inv_mem_stalk (hmem ε hε) h)

variable (A : PeriodMap p F)

theorem exists_wronskians (hx : ∀ i, C.x i ∈ A.X) : ∃ w, IsFree A.X A.t w ∧ w ⊆ C.topForms (A.t ^ (d + 1)) ∧
    ∀ s ∈ A.t, ∀ C' : Coordinates F d, (∀ i, C'.x i * s ∈ A.t) → s ^ (d + 1) * C.jacobian C'.x ∈ w := by
  have ht := A.isLinearSystem
  set w := (Set.range fun y : A.t × (Fin d → A.t) => y.1.1 ^ (d + 1) * C.jacobian fun i => y.2 i / y.1) \ {0}
  have h₁ : w ⊆ forms C A.X (A.t ^ (d + 1)) := by
    rintro _ ⟨⟨y, rfl⟩, -⟩
    exact wronskian_mem_forms ht hx y.1.2 (by simp [ht.ne_zero y.1.2])
  have h₂ : ∀ s ∈ A.t, ∀ C' : Coordinates F d, (∀ i, C'.x i * s ∈ A.t) →
      s ^ (d + 1) * C.jacobian C'.x ∈ w := fun s hs C' hC' =>
    ⟨⟨⟨⟨s, hs⟩, fun i => ⟨_, hC' i⟩⟩, by simp [ht.ne_zero hs]⟩,
      mul_ne_zero (pow_ne_zero _ (ht.ne_zero hs)) (C.jacobian_ne_zero C')⟩
  have h₃ : ∀ z : Point F, ∃ γ ∈ w, ∀ γ' ∈ w, γ' / γ ∈ z.stalk A.X A.t := fun z => by
    obtain ⟨s, hs⟩ := ht.exists_inChart z
    obtain ⟨C', hC', h⟩ := A.exists_isEtaleAt C hs
    exact ⟨_, h₂ s hs.1 C' h, fun _ hγ => div_frame_mem_stalk ht hx (ht.isFree.pow ht _) hC' (hs.pow _) (h₁ hγ)⟩
  have := ht.finite.to_subtype
  exact ⟨w, ⟨⟨(Set.finite_range _).subset fun _ h => h.1, (h₃ (Classical.arbitrary _)).imp fun _ h => h.1,
    fun h => h.2 rfl, fun _ h => (h₁ h).2⟩, h₃⟩, fun _ h => (h₁ h).1, h₂⟩

theorem exists_forms_eq_sections (hx : ∀ i, C.x i ∈ A.X) (hK : A.X ≤ K)
    (h : ∀ z (C' : Coordinates F d), C'.IsEtaleAt A.X A.t z → C'.IsEtaleAt K A.t z) :
    ∃ e b, IsFree K A.t e ∧ ∀ j, forms C K (e * A.t ^ j) = sections K (A.t ^ (b + j)) := by
  have ht := A.isLinearSystem.mono hK
  obtain ⟨w, hw, hwt, hmem⟩ := exists_wronskians A hx
  obtain ⟨b, e, he, hew, hz⟩ :=
    ((tendsto_add_atTop_nat (d + 1)).eventually (eventually_exists_inverse A.isLinearSystem hw)).exists
  refine ⟨e, b, he.mono hK, fun j => le_antisymm (fun f hf => ?_)
    fun f hf => ⟨subset_span fun z => ?_, mem_of_mem_sections hf⟩⟩
  · refine (mem_sections ht.nonempty.pow).2 ⟨hf.2, fun z => ?_⟩
    obtain ⟨s, hs⟩ := ht.exists_inChart z
    obtain ⟨ε, hε⟩ := he.1.exists_inChart z
    obtain ⟨C', hC', hCt⟩ := A.exists_isEtaleAt C hs
    refine ⟨_, (hs.pow _).1, _, mul_mem (Point.mem_ring_of_mem_stalk (div_frame_mem_stalk ht
      (fun i => hK (hx i)) ((he.mono hK).mul ht (ht.isFree.pow ht j)) (h z C' hC') (hε.mul (hs.pow j)) hf))
      ((hs.pow _).div_mem (hew ε hε.1 _ (hmem s hs.1 C' hCt))), ?_⟩
    field [ht.ne_zero hs.1, he.1.ne_zero hε.1, C.jacobian_ne_zero C']
  · obtain ⟨ε, hε, γ, hγ, s, hs, hunit⟩ := hz z
    obtain ⟨τ, hτ, y, hy, g, hg, hγy⟩ := (C.mem_topForms ht.nonempty.pow).1 (hwt hγ) z
    refine ⟨_, Set.mul_mem_mul hε (hs.pow j).1, y, hy, _,
      mul_mem (z.div_mem ((hs.pow _).div_mem hf) hunit) (mul_mem hg ((hs.pow _).2 τ hτ)), ?_⟩
    field_simp [ht.ne_zero hs.1, he.1.ne_zero hε, hw.1.ne_zero hγ]
    rw [hγy]
    ring

end MainClauses.AnabelianReciprocity.Forms.Transfer.Division
