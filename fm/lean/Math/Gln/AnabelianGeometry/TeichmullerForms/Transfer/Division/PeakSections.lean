import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Division.Generation
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Levels
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Norms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Division
open Filter
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {K : IntermediateField Qbar F}
  {t u : Set F} {z₀ : Point F}

theorem exists_cutoff (ht : IsLinearSystem K t) (hu : u.Finite) (hz : u ⊆ z₀.stalk K t) :
    ∃ V : Set F, V.Finite ∧ V ⊆ z₀.ring ∧ ∀ᶠ n in atTop, ∃ δ, (∀ g ∈ u, δ * g ∈ sections K (t ^ n)) ∧
      ∀ (z : Point F) s, z.InChart t s → (V ⊆ z.ring → z (δ / s ^ n) ≠ 0) ∧
        (¬ u ⊆ z.stalk K t → ∀ g ∈ u, δ * g / s ^ n ∈ vanishing z) := by
  obtain ⟨s₀, hs₀⟩ := ht.exists_inChart z₀
  obtain ⟨b, hb, hzb, hbu⟩ := hs₀.exists_denominator ht hu hz
  refine ⟨_, (ht.finite.image (· / s₀)).insert b⁻¹,
    Set.insert_subset (z₀.inv_mem hzb) (Set.image_subset_iff.2 hs₀.2), ?_⟩
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [hu.eventually_all.2 fun g hg =>
    eventually_mul_pow_mem_sections ht hs₀.1 (mul_mem hb (hbu g hg))] with n hn
  refine ⟨b ^ 2 * s₀ ^ (n + 1), fun g hg => ?_, fun z s hs => ⟨fun h => ?_, fun h g hg => ?_⟩⟩
  · rw [pow_succ t]
    convert mul_mem_sections (hn g hg) (subset_sections ht.subset hs₀.1) using 1
    ring
  · rw [Set.insert_subset_iff, Set.image_subset_iff] at h
    have hz : z.InChart t s₀ := ⟨hs₀.1, h.2⟩
    have hb' : b ∈ z.ring := hz.chart_le hb
    rw [mul_div_assoc, ← div_pow, z.value_mul (pow_mem hb' _) (pow_mem (hs.2 _ hs₀.1) _)]
    simp [z.value_ne_zero_iff.2 ⟨z₀.ne_zero_of_value_ne_zero hzb, hb', h.1⟩, ((hs.inChart_iff ht).1 hz).2]
  · by_cases hz : z.InChart t s₀
    · have : b ∈ vanishing z :=
        ⟨hz.chart_le hb, not_not.1 fun hne => h fun g hg => ⟨s₀, hz, b, hb, hne, hbu g hg⟩⟩
      convert mul_mem_vanishing (pow_mem (hs.2 _ hs₀.1) (n + 1))
        (mul_mem_vanishing (hz.chart_le (hbu g hg)) this) using 1
      ring
    · convert mul_mem_vanishing ((hs.pow n).div_mem (hn g hg))
        ⟨hs.2 _ hs₀.1, by simpa [hs.inChart_iff ht, hs₀.1] using hz⟩ using 1
      ring

def HasPeaks (A : PeriodMap p F) (w : ℕ) : Prop :=
  ∀ (z : Point F) s, z.InChart A.t s → ∀ v : AbsoluteValue Qbar ℝ, IsNonarchimedean v → v p = (p : ℝ)⁻¹ →
    ∃ B, ∀ S : Set (Point F), S.Finite → ∃ G ∈ A.tower, Dominated v (A.t ^ w) B G ∧ z (G / s ^ w) = 1 ∧
      ∀ z' ∈ S, ¬ Point.SameCentre A.tower A.t z z' → ∀ s', z'.InChart A.t s' → z' (G / s' ^ w) = 0

theorem eventually_hasPeaks {A : PeriodMap p F} (h : A.SeparationAtP) : ∀ᶠ w in atTop, HasPeaks A w := by
  have ht := A.isLinearSystem
  choose u c hu hzu hsep using fun z => h z ∅ Set.finite_empty (Set.empty_subset _)
  choose V hV hzV hδ using fun z : Point F =>
    exists_cutoff (z₀ := z) ht ((hu z).insert 1) (Set.insert_subset (z.localRing ht).one_mem (hzu z))
  obtain ⟨I, hI⟩ := Point.exists_finite_cover Set.finite_empty hV fun z _ => ⟨z, hzV z⟩
  filter_upwards [I.eventually_all.2 fun z _ => hδ z] with w hw z s hs v hv hvp
  obtain ⟨i, hi, hzi⟩ := hI z.ring z.algebraMap_mem (Set.empty_subset _)
  obtain ⟨δ, hδu, hδ⟩ := hw i hi
  have hδ₁ : δ ∈ sections A.X (A.t ^ w) := by simpa using hδu 1 (.inl rfl)
  have hoff := fun z' s' hs' (h : z' ∉ A.domain (u i)) =>
    (hδ z' s' hs').2 fun h' => h ((Set.subset_insert _ _).trans h')
  have hzδ := (hδ z s hs).1 hzi
  have hz : z ∈ A.domain (u i) := not_not.1 fun h => hzδ (by simpa using (hoff z s hs h 1 (.inl rfl)).2)
  have : ∀ᶠ B in atTop, ∀ g ∈ u i, Dominated v (A.t ^ w) B (δ * g) := (hu i).eventually_all.2 fun g hg => by
    obtain ⟨n, -, hn⟩ := exists_dominated (ht.pow w).finite (ht.pow w).nonempty (hδu g (.inr hg))
    exact eventually_atTop.2 ⟨_, fun _ => ((hn v).1 hv).mono⟩
  obtain ⟨B, hB⟩ := this.exists
  refine ⟨v (z (δ / s ^ w))⁻¹ * (1 * c i * B), fun S hS => ?_⟩
  have := hsep i A.X A.fg le_rfl (fun _ _ σ _ f hf => σ.commutes ⟨f, hf⟩) v hv hvp z hz
  rw [sup_of_le_right A.le_tower] at this
  obtain ⟨f, hf, hdom, hf₁, hf₀⟩ := this {z' ∈ S | z' ∈ A.domain (u i) ∧ ¬ Point.SameCentre A.tower A.t z z'}
    (fun _ h => h.2.1) (hS.sep _) fun _ h => h.2.2
  have hval : ∀ z' ∈ A.domain (u i), ∀ s', z'.InChart A.t s' → z' (δ * f / s' ^ w) = z' (δ / s' ^ w) * z' f :=
    fun z' hz' s' hs' => by
      rw [mul_div_right_comm, z'.value_mul ((hs'.pow w).div_mem hδ₁)
        (hdom.mem_ring fun _ hg => Point.mem_ring_of_mem_stalk (hz' hg))]
  refine ⟨(z (δ / s ^ w))⁻¹ • (δ * f), A.tower.smul_mem (mul_mem (A.le_tower (mem_of_mem_sections hδ₁)) hf),
    (((Dominated.of_mem (Set.mem_singleton δ)).mul hdom).trans (by simpa using hB)).smul _, ?_,
    fun z' hz' hne s' hs' => ?_⟩
  · rw [smul_div_assoc, z.value_smul, hval z hz s hs, hf₁, mul_one, inv_mul_cancel₀ hzδ]
  rw [smul_div_assoc, z'.value_smul]
  refine mul_eq_zero_of_right _ ?_
  by_cases hd : z' ∈ A.domain (u i)
  · rw [hval z' hd s' hs', hf₀ z' ⟨hz', hd, hne⟩, mul_zero]
  · obtain ⟨g, hg, k, hk, rfl, -⟩ := hdom z'
    rw [mul_left_comm, mul_div_assoc]
    exact (mul_mem_vanishing hk (hoff z' s' hs' hd g (.inr hg))).2

end MainClauses.AnabelianReciprocity.Forms.Transfer.Division
