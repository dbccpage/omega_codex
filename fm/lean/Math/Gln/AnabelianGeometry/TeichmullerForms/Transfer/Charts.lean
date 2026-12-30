import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Points
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.IntegralClosure

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open Filter
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {X K K' : IntermediateField Qbar F} {t t' : Set F}
  {s s' f g : F} {z z' z'' : Point F}

theorem isLinearSystem_one : IsLinearSystem K 1 :=
  ⟨Set.finite_one, Set.one_nonempty, by simp, by simp [K.one_mem]⟩

namespace IsLinearSystem

theorem ne_zero (ht : IsLinearSystem K t) (hs : s ∈ t) : s ≠ 0 :=
  fun h => ht.zero_notMem (h ▸ hs)

theorem mono (ht : IsLinearSystem K t) (h : K ≤ K') : IsLinearSystem K' t :=
  { ht with subset := ht.subset.trans h }

theorem mul (ht : IsLinearSystem K t) (ht' : IsLinearSystem K t') : IsLinearSystem K (t * t') :=
  ⟨ht.finite.mul ht'.finite, ht.nonempty.mul ht'.nonempty,
    fun ⟨_, ha, _, hb, e⟩ => mul_ne_zero (ht.ne_zero ha) (ht'.ne_zero hb) e,
    Set.mul_subset_iff.2 fun _ ha _ hb => K.mul_mem (ht.subset ha) (ht'.subset hb)⟩

theorem pow (ht : IsLinearSystem K t) (n : ℕ) : IsLinearSystem K (t ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isLinearSystem_one
  | succ n ih => rw [pow_succ]; exact ih.mul ht

theorem exists_inChart (ht : IsLinearSystem K t) (z : Point F) : ∃ s, z.InChart t s := by
  obtain ⟨s, hs, h⟩ := Set.exists_max_image t z.ring.valuation ht.finite ht.nonempty
  refine ⟨s, hs, fun s' hs' => (z.ring.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (h s' hs') zero_le

end IsLinearSystem

theorem Point.InChart.mul (h : z.InChart t s) (h' : z.InChart t' s') : z.InChart (t * t') (s * s') := by
  refine ⟨Set.mul_mem_mul h.1 h'.1, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [mul_div_mul_comm]
  exact mul_mem (h.2 a ha) (h'.2 b hb)

theorem Point.InChart.pow (h : z.InChart t s) (n : ℕ) : z.InChart (t ^ n) (s ^ n) := by
  induction n with
  | zero => simp [Point.InChart]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem Point.InChart.inChart_iff (h : z.InChart t s) (ht : IsLinearSystem K t) :
    z.InChart t s' ↔ s' ∈ t ∧ z (s' / s) ≠ 0 := by
  refine ⟨fun h' => ⟨h'.1, z.value_ne_zero_iff.2 ⟨div_ne_zero (ht.ne_zero h'.1) (ht.ne_zero h.1), h.2 _ h'.1,
    by simpa using h'.2 _ h.1⟩⟩, fun h' => ⟨h'.1, fun a ha => ?_⟩⟩
  rw [← div_div_div_cancel_right₀ (ht.ne_zero h.1)]
  exact z.div_mem (h.2 a ha) h'.2

theorem IsLinearSystem.exists_inChart_le_one (ht : IsLinearSystem K t) (v : AbsoluteValue Qbar ℝ)
    (z : Point F) : ∃ s, z.InChart t s ∧ ∀ s' ∈ t, v (z (s' / s)) ≤ 1 := by
  obtain ⟨s₀, h₀⟩ := ht.exists_inChart z
  obtain ⟨s, hs, h⟩ := Set.exists_max_image t (fun s => v (z (s / s₀))) ht.finite ht.nonempty
  have ne : z (s / s₀) ≠ 0 := fun e => absurd (h s₀ h₀.1) (by simp [e, ht.ne_zero h₀.1])
  refine ⟨s, (h₀.inChart_iff ht).2 ⟨hs, ne⟩, fun a ha => ?_⟩
  rw [← div_div_div_cancel_right₀ (ht.ne_zero h₀.1), z.value_div (h₀.2 a ha) ne, map_div₀]
  exact div_le_one_of_le₀ (h a ha) (v.nonneg _)

theorem mem_chart : f ∈ chart K t s ↔ f ∈ K ∧ IsIntegral (Algebra.adjoin Qbar ((· / s) '' t)) f := Iff.rfl

theorem chart_mono (h : K ≤ K') : chart K t s ≤ chart K' t s := fun _ hf => ⟨h hf.1, hf.2⟩

theorem Point.InChart.chart_le (h : z.InChart t s) : chart K t s ≤ z.subalgebra :=
  fun _ hf => z.mem_of_isIntegral (Algebra.adjoin_le (Set.image_subset_iff.2 h.2)) (mem_chart.1 hf).2

theorem mem_chart_iff (ht : t.Finite) (hs : s ∈ t) :
    f ∈ chart K t s ↔ f ∈ K ∧ ∀ z : Point F, z.InChart t s → f ∈ z.ring :=
  ⟨fun h => ⟨h.1, fun _ hz => hz.chart_le h⟩, fun h => ⟨h.1,
    (Point.isIntegral_iff (ht.image _)).2 fun z hz => h.2 z ⟨hs, fun a ha => hz ⟨a, ha, rfl⟩⟩⟩⟩

theorem div_mem_chart (ht : IsLinearSystem K t) (hs : s ∈ t) (hs' : s' ∈ t) : s' / s ∈ chart K t s :=
  (mem_chart_iff ht.finite hs).2 ⟨div_mem (ht.subset hs') (ht.subset hs), fun _ hz => hz.2 _ hs'⟩

theorem IsLinearSystem.adjoin_le_chart (ht : IsLinearSystem K t) (hs : s ∈ t) :
    Algebra.adjoin Qbar ((· / s) '' t) ≤ chart K t s :=
  Algebra.adjoin_le (Set.image_subset_iff.2 fun _ => div_mem_chart ht hs)

theorem mem_chart_of_isIntegral (hf : f ∈ K') (h : IsIntegral (chart K t s) f) : f ∈ chart K' t s :=
  mem_chart.2 ⟨hf, Integral.trans h fun _ hb => hb.2⟩

theorem isIntegral_of_mem_chart (ht : IsLinearSystem K t) (hs : s ∈ t) (hf : f ∈ chart K' t s) :
    IsIntegral (chart K t s) f :=
  Integral.of_le (mem_chart.1 hf).2 (ht.adjoin_le_chart hs)

theorem eventually_pow_mul_mem_chart (ht : t.Finite) (hs : s ∈ t) (hg : g ∈ chart K t s) (hf : f ∈ K)
    (h : ∀ z : Point F, z.InChart t s → z g ≠ 0 → f ∈ z.ring) :
    ∀ᶠ n in atTop, g ^ n * f ∈ chart K t s := by
  obtain rfl | h₀ := eq_or_ne g 0
  · filter_upwards [eventually_ne_atTop 0] with n hn using by simp [hn]
  obtain ⟨n, hn⟩ := Integral.exists_pow_mul (A := chart ⊤ t s) (S := (· / s) '' t) (f := f)
    (fun a ha => mem_chart.2 ⟨trivial, Integral.of_mem (Algebra.subset_adjoin ha)⟩) (chart_mono le_top hg) <|
    (Point.isIntegral_iff ((ht.image _).insert _)).2 fun z hz =>
      have hc : z.InChart t s := ⟨hs, fun a ha => hz (.inr ⟨a, ha, rfl⟩)⟩
      h z hc (z.value_ne_zero_iff.2 ⟨h₀, hc.chart_le hg, hz (.inl rfl)⟩)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← pow_sub_mul_pow g hm, mul_assoc]
  exact mul_mem (pow_mem hg _) (mem_chart_of_isIntegral (mul_mem (pow_mem (mem_chart.1 hg).1 n) hf) hn)

theorem IsLinearSystem.eventually_mem_chart (ht : IsLinearSystem K t) (hs : s ∈ t) (hs' : s' ∈ t)
    (hf : f ∈ chart K t s') : ∀ᶠ n in atTop, (s' / s) ^ n * f ∈ chart K t s :=
  eventually_pow_mul_mem_chart ht.finite hs (div_mem_chart ht hs hs') hf.1 fun _ hz h =>
    ((hz.inChart_iff ht).2 ⟨hs', h⟩).chart_le hf

theorem exists_point_of_algHom (ht : IsLinearSystem K t) (hs : s ∈ t) (φ : chart K t s →ₐ[Qbar] Qbar) :
    ∃ z : Point F, z.InChart t s ∧ ∀ f : chart K t s, z f = φ f := by
  obtain ⟨z, le, h⟩ := Point.exists_of_algHom _ φ
  exact ⟨z, ⟨hs, fun _ ha => le (div_mem_chart ht hs ha)⟩, h⟩

theorem exists_point_of_ne_top (ht : IsLinearSystem K t) (hs : s ∈ t) {I : Ideal (chart K t s)}
    (hI : I ≠ ⊤) : ∃ z : Point F, z.InChart t s ∧ ∀ f ∈ I, z f = 0 := by
  obtain ⟨V, le, hV⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (chart K t s).toSubring) I hI
  obtain ⟨z, hz, h⟩ := Point.exists_ring_le V (fun c => le ((chart K t s).algebraMap_mem c))
    (ht.finite.image (· / s)) (Set.image_subset_iff.2 fun _ ha => le (div_mem_chart ht hs ha))
  have hc : z.InChart t s := ⟨hs, fun a ha => h ⟨a, ha, rfl⟩⟩
  exact ⟨z, hc, fun f hf => (z.value_eq_zero_iff (hc.chart_le f.2)).2
    (ValuationSubring.nonunits_le_nonunits.2 hz (hV ⟨f, hf, rfl⟩))⟩

theorem exists_mul_mem_chart
    (h : IsAlgebraic (IntermediateField.adjoin Qbar ((· / s) '' t)) f) :
    ∃ b ∈ Algebra.adjoin Qbar ((· / s) '' t), b ≠ 0 ∧ IsIntegral (Algebra.adjoin Qbar ((· / s) '' t)) (b * f) := by
  obtain ⟨b, hb, h⟩ := (IntermediateField.isAlgebraic_adjoin_iff.1 h).exists_integral_multiple
  exact ⟨b, b.2, by simpa using hb, h⟩

theorem integralClosure_fg {A : Subalgebra Qbar F} (hA : A.FG) (hK : K.FG) (h : A ≤ K.toSubalgebra) :
    (K.toSubalgebra ⊓ (integralClosure A F).restrictScalars Qbar).FG :=
  have : Algebra.EssFiniteType Qbar K.toSubalgebra := IntermediateField.essFiniteType_iff.2 hK
  Integral.fg hA h

theorem chart_fg (ht : IsLinearSystem K t) (hs : s ∈ t) (hK : K.FG) : (chart K t s).FG :=
  integralClosure_fg (Subalgebra.fg_def.2 ⟨_, ht.finite.image _, rfl⟩) hK
    ((ht.adjoin_le_chart hs).trans inf_le_left)

namespace Point

theorem SameCentre.refl (ht : IsLinearSystem X t) (z : Point F) : SameCentre K t z z :=
  (ht.exists_inChart z).imp fun _ h => ⟨h, h, fun _ _ => rfl⟩

theorem SameCentre.symm (h : SameCentre K t z z') : SameCentre K t z' z :=
  h.imp fun _ h => ⟨h.2.1, h.1, fun f hf => (h.2.2 f hf).symm⟩

theorem SameCentre.mono (h : SameCentre K' t z z') (hK : K ≤ K') : SameCentre K t z z' :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun f hf => h.2.2 f (chart_mono hK hf)⟩

theorem SameCentre.inChart (h : SameCentre K t z z') (ht : IsLinearSystem K t) (hs : z.InChart t s) :
    z'.InChart t s := by
  obtain ⟨s', h₁, h₂, h⟩ := h
  rwa [h₂.inChart_iff ht, ← h _ (div_mem_chart ht h₁.1 hs.1), ← h₁.inChart_iff ht]

theorem InChart.sameCentre_iff (hs : z.InChart t s) (ht : IsLinearSystem K t) :
    SameCentre K t z z' ↔ z'.InChart t s ∧ ∀ f ∈ chart K t s, z f = z' f := by
  refine ⟨fun h => ⟨h.inChart ht hs, fun f hf => ?_⟩, fun h => ⟨s, hs, h⟩⟩
  have hs' := h.inChart ht hs
  obtain ⟨s', h₁, h₂, h⟩ := h
  obtain ⟨n, hn⟩ := (ht.eventually_mem_chart h₁.1 hs.1 hf).exists
  have := h _ hn
  rw [z.value_mul (pow_mem (h₁.2 _ hs.1) n) (hs.chart_le hf), z'.value_mul (pow_mem (h₂.2 _ hs.1) n) (hs'.chart_le hf),
    value_pow, value_pow, ← h _ (div_mem_chart ht h₁.1 hs.1)] at this
  exact mul_left_cancel₀ (pow_ne_zero _ ((h₁.inChart_iff ht).1 hs).2) this

theorem SameCentre.trans (h : SameCentre K t z z') (ht : IsLinearSystem K t) (h' : SameCentre K t z' z'') :
    SameCentre K t z z'' := by
  obtain ⟨s, h₁, h₂, h⟩ := h
  obtain ⟨h₃, h'⟩ := (h₂.sameCentre_iff ht).1 h'
  exact ⟨s, h₁, h₃, fun f hf => (h f hf).trans (h' f hf)⟩

theorem sameCentre_iSup {ι : Type*} [Nonempty ι] {K : ι → IntermediateField Qbar F}
    (hK : Directed (· ≤ ·) K) (ht : ∀ i, IsLinearSystem (K i) t) :
    SameCentre (⨆ i, K i) t z z' ↔ ∀ i, SameCentre (K i) t z z' := by
  refine ⟨fun h i => h.mono (le_iSup K i), fun h => ?_⟩
  obtain ⟨s, h₁, h₂, -⟩ := h (Classical.arbitrary ι)
  refine ⟨s, h₁, h₂, fun f hf => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ((IntermediateField.coe_iSup_of_directed hK).le hf.1)
  exact ((h₁.sameCentre_iff (ht i)).1 (h i)).2 f ⟨hi, hf.2⟩

private theorem exists_of_directed {ι : Type*} [Nonempty ι] (A : ι → Subalgebra Qbar F) (dir : Directed (· ≤ ·) A)
    (z : ι → Point F) (hz : ∀ i, A i ≤ (z i).subalgebra) (h : ∀ i j, ∀ f ∈ A i, f ∈ A j → z i f = z j f) :
    ∃ x : Point F, ∀ i, ∀ f ∈ A i, f ∈ x.ring ∧ x f = z i f := by
  obtain ⟨x, le, hx⟩ := exists_of_algHom (iSup A) <| Subalgebra.iSupLift A dir (fun i => (z i).eval _ (hz i))
    (fun i j hij => AlgHom.ext fun f => h i j f f.2 (hij f.2)) _ le_rfl
  exact ⟨x, fun i f hf => ⟨le (le_iSup A i hf),
    (hx ⟨f, le_iSup A i hf⟩).trans (Subalgebra.iSupLift_of_mem A (i := i) _ hf)⟩⟩

theorem exists_sameCentre {ι : Type*} {K : ι → IntermediateField Qbar F} (hK : Directed (· ≤ ·) K)
    (ht : ∀ i, IsLinearSystem (K i) t) (z : ι → Point F)
    (h : ∀ i j, K i ≤ K j → SameCentre (K i) t (z i) (z j)) :
    ∃ z' : Point F, ∀ i, SameCentre (K i) t (z i) z' := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ⟨Classical.arbitrary _, isEmptyElim⟩
  have i₀ := Classical.arbitrary ι
  obtain ⟨s, hs⟩ := (ht i₀).exists_inChart (z i₀)
  have hc (i) : (z i).InChart t s := by
    obtain ⟨k, a, b⟩ := hK i₀ i
    exact (h _ _ b).symm.inChart (ht i) ((h _ _ a).inChart (ht i₀) hs)
  obtain ⟨x, hx⟩ := exists_of_directed (fun i => chart (K i) t s)
    (fun i j => (hK i j).imp fun _ h => ⟨chart_mono h.1, chart_mono h.2⟩) z (fun i => (hc i).chart_le)
    fun i j f hi hj => by
      obtain ⟨k, a, b⟩ := hK i j
      exact ((((hc i).sameCentre_iff (ht i)).1 (h _ _ a)).2 f hi).trans
        ((((hc j).sameCentre_iff (ht j)).1 (h _ _ b)).2 f hj).symm
  exact ⟨x, fun i => ⟨s, hc i, ⟨hs.1, fun _ ha => (hx i _ (div_mem_chart (ht i) hs.1 ha)).1⟩,
    fun f hf => (hx i f hf).2.symm⟩⟩

theorem value_eq_of_mem_adjoin {S : Set F} (hz : S ⊆ z.ring) (hz' : S ⊆ z'.ring) (h : ∀ a ∈ S, z a = z' a)
    (hf : f ∈ Algebra.adjoin Qbar S) : z f = z' f :=
  congr($(AlgHom.adjoin_ext (φ₁ := z.eval _ (Algebra.adjoin_le hz)) (φ₂ := z'.eval _ (Algebra.adjoin_le hz')) h)
    ⟨f, hf⟩)

theorem value_polynomial (z : Point F) {A : Subalgebra Qbar F} (h : A ≤ z.subalgebra) (hf : f ∈ z.ring)
    (P : Polynomial A) : z (Polynomial.aeval f P) = (P.map (z.eval A h).toRingHom).eval (z f) := by
  rw [Polynomial.eval_map, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
  refine (z.value_sum _ fun i _ => mul_mem (h (P.coeff i).2) (pow_mem hf i)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [← value_pow]
  exact z.value_mul (h (P.coeff i).2) (pow_mem hf i)

theorem exists_finset_of_values (ht : t.Finite) (hK : K.FG) (s : F) (c : F → Qbar) :
    ∃ T : Finset (Point F), ∀ z : Point F, z.InChart t s → (∀ s' ∈ t, z (s' / s) = c s') →
      ∃ x ∈ T, SameCentre K t z x := by
  let U := {z : Point F | z.InChart t s ∧ ∀ s' ∈ t, z (s' / s) = c s'}
  obtain e | ⟨z₀, h₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨∅, fun z a b => (e.le ⟨a, b⟩).elim⟩
  let L := K ⊔ IntermediateField.adjoin Qbar ((· / s) '' t)
  obtain ⟨G, hG⟩ : (chart L t s).FG := integralClosure_fg (Subalgebra.fg_def.2 ⟨_, ht.image _, rfl⟩)
    (IntermediateField.fg_sup hK (IntermediateField.fg_adjoin_of_finite (ht.image _)))
    ((IntermediateField.algebra_adjoin_le_adjoin _ _).trans (le_sup_right (a := K)))
  have sub : (G : Set F) ⊆ chart L t s := hG ▸ Algebra.subset_adjoin
  have reg {z} (hz : z ∈ U) : (· / s) '' t ⊆ z.ring := Set.image_subset_iff.2 hz.1.2
  have fin (g : G) : ((fun z : Point F => z g) '' U).Finite := by
    obtain ⟨P, hP, e⟩ := (mem_chart.1 (sub g.2)).2
    refine (Polynomial.finite_setOfPred_isRoot
      (hP.map (z₀.eval _ (Algebra.adjoin_le (reg h₀))).toRingHom).ne_zero).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    have : z₀.eval _ (Algebra.adjoin_le (reg h₀)) = z.eval _ (Algebra.adjoin_le (reg hz)) :=
      AlgHom.adjoin_ext (by rintro _ ⟨a, ha, rfl⟩; exact (h₀.2 a ha).trans (hz.2 a ha).symm)
    rw [this]
    exact (z.value_polynomial _ (hz.1.chart_le (sub g.2)) P).symm.trans (by rw [Polynomial.aeval_def, e, value_zero])
  have : ((fun (z : Point F) (g : G) => z g) '' U).Finite :=
    (Set.Finite.pi' fin).subset (Set.image_subset_iff.2 fun z hz g => ⟨z, hz, rfl⟩)
  obtain ⟨T, hT, fT, e⟩ := this.exists_subset_finite_image_eq subset_rfl
  refine ⟨fT.toFinset, fun z a b => ?_⟩
  obtain ⟨x, hx, e⟩ := e.ge ⟨z, ⟨a, b⟩, rfl⟩
  exact ⟨x, by simpa, s, a, (hT hx).1, fun f hf => value_eq_of_mem_adjoin (sub.trans a.chart_le)
    (sub.trans (hT hx).1.chart_le) (fun g hg => (congrFun e ⟨g, hg⟩).symm) (hG ▸ chart_mono le_sup_left hf)⟩

theorem exists_finset_fibre (ht : IsLinearSystem X t) (hK : K.FG) (z : Point F) :
    ∃ T : Finset (Point F), ∀ z', SameCentre X t z z' → ∃ x ∈ T, SameCentre K t z' x := by
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  refine (exists_finset_of_values ht.finite hK s fun a => z (a / s)).imp fun T hT z' h => ?_
  rw [hs.sameCentre_iff ht] at h
  exact hT z' h.1 fun a ha => (h.2 _ (div_mem_chart ht hs.1 ha)).symm

theorem exists_interpolation (T : Finset (Point F)) (hT : ∀ z ∈ T, z.InChart t s) (a : Point F → Qbar)
    (ha : ∀ z ∈ T, ∀ z' ∈ T, SameCentre K t z z' → a z = a z') :
    ∃ f ∈ chart K t s, ∀ z ∈ T, z f = a z := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | insert x T _ ih =>
    rw [Finset.forall_mem_insert] at hT
    obtain ⟨f, hf, e⟩ := ih hT.2 fun z hz z' hz' => ha z (by simp [hz]) z' (by simp [hz'])
    by_cases! H : ∃ z : T, ∀ g ∈ chart K t s, x g = z.1 g
    · obtain ⟨z, h⟩ := H
      refine ⟨f, hf, (Finset.forall_mem_insert ..).2 ⟨?_, e⟩⟩
      rw [h f hf, e z z.2, ha x (by simp) z (by simp) ⟨s, hT.1, hT.2 z z.2, h⟩]
    choose g hg ne using H
    let b : chart K t s := ∏ z : T, (⟨g z, hg z⟩ - algebraMap Qbar _ (z.1 (g z)))
    have val {y : Point F} (hy : y.InChart t s) : y b = ∏ z : T, (y (g z) - z.1 (g z)) := by
      rw [← eval_apply y _ hy.chart_le, map_prod]
      simp only [map_sub, AlgHom.commutes]; rfl
    have hx : x b ≠ 0 := val hT.1 ▸ Finset.prod_ne_zero_iff.2 fun z _ => sub_ne_zero.2 (ne z)
    have hb := (chart K t s).smul_mem b.2 ((a x - x f) / x b)
    refine ⟨_, add_mem hf hb, (Finset.forall_mem_insert ..).2 ⟨?_, fun z hz => ?_⟩⟩
    · simp [x.value_add (hT.1.chart_le hf) (hT.1.chart_le hb), hx]
    · have h := hT.2 z hz
      rw [z.value_add (h.chart_le hf) (h.chart_le hb), value_smul, val h,
        Finset.prod_eq_zero (Finset.mem_univ ⟨z, hz⟩) (sub_self _), mul_zero, add_zero, e z hz]

theorem mem_ring_of_mem_stalk (h : f ∈ z.stalk K t) : f ∈ z.ring := by
  obtain ⟨s, hs, b, -, hb, h⟩ := h
  simpa [z.ne_zero_of_value_ne_zero hb] using z.div_mem (hs.chart_le h) hb

theorem mem_of_mem_stalk (h : f ∈ z.stalk K t) : f ∈ K := by
  obtain ⟨s, -, b, hK, hb, h⟩ := h
  simpa [z.ne_zero_of_value_ne_zero hb] using K.div_mem h.1 hK.1

theorem stalk_mono (h : K ≤ K') : z.stalk K t ⊆ z.stalk K' t :=
  fun _ ⟨s, hs, b, h₁, h₂, h₃⟩ => ⟨s, hs, b, chart_mono h h₁, h₂, chart_mono h h₃⟩

theorem InChart.mem_stalk (hs : z.InChart t s) (hf : f ∈ chart K t s) : f ∈ z.stalk K t :=
  ⟨s, hs, 1, one_mem _, by simp, by simpa⟩

theorem inv_mem_stalk (h : f ∈ z.stalk K t) (hf : z f ≠ 0) : f⁻¹ ∈ z.stalk K t := by
  obtain ⟨s, hs, b, h₁, h₂, h₃⟩ := h
  refine ⟨s, hs, _, h₃, ?_, by simpa [z.ne_zero_of_value_ne_zero hf]⟩
  rw [z.value_mul (hs.chart_le h₁) (z.mem_of_value_ne_zero hf)]
  exact mul_ne_zero h₂ hf

theorem InChart.mem_stalk_iff (hs : z.InChart t s) (ht : IsLinearSystem K t) :
    f ∈ z.stalk K t ↔ ∃ b ∈ chart K t s, z b ≠ 0 ∧ b * f ∈ chart K t s := by
  refine ⟨fun ⟨s', hs', b, h₁, h₂, h₃⟩ => ?_, fun h => ⟨s, hs, h⟩⟩
  obtain ⟨n, a₁, a₂⟩ := ((ht.eventually_mem_chart hs.1 hs'.1 h₁).and (ht.eventually_mem_chart hs.1 hs'.1 h₃)).exists
  refine ⟨_, a₁, ?_, by rwa [mul_assoc]⟩
  rw [z.value_mul (pow_mem (hs.2 _ hs'.1) n) (hs'.chart_le h₁), value_pow]
  exact mul_ne_zero (pow_ne_zero _ ((hs.inChart_iff ht).1 hs').2) h₂

theorem InChart.exists_denominator (hs : z.InChart t s) (ht : IsLinearSystem K t) {u : Set F}
    (hu : u.Finite) (h : u ⊆ z.stalk K t) : ∃ b ∈ chart K t s, z b ≠ 0 ∧ ∀ f ∈ u, b * f ∈ chart K t s := by
  induction u, hu using Set.Finite.induction_on with
  | empty => exact ⟨1, one_mem _, by simp, by simp⟩
  | insert _ _ ih =>
    obtain ⟨b, b₁, b₂, b₃⟩ := ih fun _ hf => h (.inr hf)
    obtain ⟨c, c₁, c₂, c₃⟩ := (hs.mem_stalk_iff ht).1 (h (.inl rfl))
    refine ⟨b * c, mul_mem b₁ c₁, z.value_mul (hs.chart_le b₁) (hs.chart_le c₁) ▸ mul_ne_zero b₂ c₂, ?_⟩
    rintro f (rfl | hf)
    · rw [mul_assoc]; exact mul_mem b₁ c₃
    · rw [mul_right_comm]; exact mul_mem (b₃ f hf) c₁

theorem SameCentre.stalk_eq (h : SameCentre K t z z') (ht : IsLinearSystem K t) :
    z.stalk K t = z'.stalk K t := by
  obtain ⟨s, h₁, h₂, h⟩ := h
  ext f
  rw [h₁.mem_stalk_iff ht, h₂.mem_stalk_iff ht]
  exact exists_congr fun b => and_congr_right fun hb => by rw [h b hb]

theorem SameCentre.value_eq (h : SameCentre K t z z') (ht : IsLinearSystem K t) (hf : f ∈ z.stalk K t) :
    z f = z' f := by
  obtain ⟨s, h₁, h₂, h⟩ := h
  obtain ⟨b, b₁, b₂, b₃⟩ := (h₁.mem_stalk_iff ht).1 hf
  rw [← mul_div_cancel_left₀ f (z.ne_zero_of_value_ne_zero b₂), z.value_div (h₁.chart_le b₃) b₂,
    z'.value_div (h₂.chart_le b₃) (h b b₁ ▸ b₂), h b b₁, h _ b₃]

theorem InChart.sameCentre_of_vanishing (hs : z.InChart t s) (hs' : z'.InChart t s)
    (h : ∀ f ∈ chart K t s, z f = 0 → z' f = 0) : SameCentre K t z z' := by
  refine ⟨s, hs, hs', fun f hf => ?_⟩
  have := h _ (sub_mem hf (Subalgebra.algebraMap_mem _ (z f)))
    (by simp [z.value_sub (hs.chart_le hf) (z.algebraMap_mem _)])
  rwa [z'.value_sub (hs'.chart_le hf) (z'.algebraMap_mem _), value_algebraMap, sub_eq_zero, eq_comm] at this

theorem sameCentre_iff_stalk_subset (ht : IsLinearSystem K t) :
    SameCentre K t z z' ↔ z.stalk K t ⊆ z'.ring := by
  refine ⟨fun h f hf => mem_ring_of_mem_stalk (h.stalk_eq ht ▸ hf), fun h => ?_⟩
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  have hs' : z'.InChart t s := ⟨hs.1, fun _ ha => h (hs.mem_stalk (div_mem_chart ht hs.1 ha))⟩
  refine (hs'.sameCentre_of_vanishing hs fun f hf e => of_not_not fun ne => ?_).symm
  exact z'.value_ne_zero_iff.2
    ⟨z.ne_zero_of_value_ne_zero ne, hs'.chart_le hf, h (inv_mem_stalk (hs.mem_stalk hf) ne)⟩ e

theorem mem_stalk_iff_forall (ht : IsLinearSystem K t) :
    f ∈ z.stalk K t ↔ f ∈ K ∧ ∀ z', SameCentre K t z z' → f ∈ z'.ring := by
  refine ⟨fun h => ⟨mem_of_mem_stalk h, fun _ hz => (sameCentre_iff_stalk_subset ht).1 hz h⟩, fun ⟨hK, h⟩ => ?_⟩
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  obtain rfl | h₀ := eq_or_ne f 0
  · exact hs.mem_stalk (zero_mem _)
  by_cases! H : ∀ P : Polynomial (chart K t s), Polynomial.aeval f⁻¹ P = 0 → z (P.coeff 0) = 0
  · obtain ⟨x, hx⟩ := exists_of_ker_le ((Polynomial.aeval (R := chart K t s) f⁻¹).restrictScalars Qbar)
      ((z.eval _ hs.chart_le).comp ((Polynomial.aeval (R := chart K t s) (0 : chart K t s)).restrictScalars Qbar))
      fun P hP => by simpa [Polynomial.coeff_zero_eq_eval_zero] using H P hP
    have const (a) (ha : a ∈ chart K t s) : a ∈ x.ring ∧ x a = z a := by simpa using hx (.C ⟨a, ha⟩)
    have var : f⁻¹ ∈ x.ring ∧ x f = 0 := by simpa using hx .X
    exact absurd var.2 (x.value_ne_zero_iff.2 ⟨h₀, h x ⟨s, hs,
      ⟨hs.1, fun _ ha => (const _ (div_mem_chart ht hs.1 ha)).1⟩, fun a ha => (const a ha).2.symm⟩, var.1⟩)
  obtain ⟨P, hP, ne⟩ := H
  let _ := invertibleOfNonzero (inv_ne_zero h₀)
  have int := isIntegral_leadingCoeff_smul P.reverse f
    (by simpa [Polynomial.aeval_def] using (P.eval₂_reverse_eq_zero_iff (algebraMap _ F) f⁻¹).2 hP)
  rw [P.reverse_leadingCoeff, Polynomial.trailingCoeff_eq_coeff_zero fun e => ne (by simp [e])] at int
  exact ⟨s, hs, _, (P.coeff 0).2, ne, mem_chart_of_isIntegral (K.mul_mem (P.coeff 0).2.1 hK) int⟩

def localRing (z : Point F) (ht : IsLinearSystem K t) : Subalgebra Qbar F :=
  (K.toSubalgebra ⊓ ⨅ (z' : Point F) (_ : SameCentre K t z z'), z'.subalgebra).copy (z.stalk K t)
    (by ext f; simp [mem_stalk_iff_forall ht])

@[simp] theorem mem_localRing (ht : IsLinearSystem K t) : f ∈ z.localRing ht ↔ f ∈ z.stalk K t := Iff.rfl

theorem mem_stalk_of_isIntegral (ht : IsLinearSystem K t) {A : Subalgebra Qbar F} (hA : (A : Set F) ⊆ z.stalk K t)
    (hf : f ∈ K) (h : IsIntegral A f) : f ∈ z.stalk K t :=
  (mem_stalk_iff_forall ht).2 ⟨hf, fun x hx =>
    x.mem_of_isIntegral (hA.trans ((sameCentre_iff_stalk_subset ht).1 hx)) h⟩

theorem mem_stalk_of_mem (ht : IsLinearSystem K t) (h : f ∈ z.stalk K' t) (hf : f ∈ K) :
    f ∈ z.stalk K t := by
  obtain ⟨s, hs, b, b₁, b₂, b₃⟩ := h
  obtain rfl | h₀ := eq_or_ne f 0
  · exact hs.mem_stalk (zero_mem _)
  have coeff {b} (hb : b ∈ chart K' t s) (i) : ((minpoly K b).coeff i : F) ∈ chart K t s :=
    mem_chart_of_isIntegral (SetLike.coe_mem _)
      (Integral.coeff_minpoly (A := chart K t s) inf_le_left (isIntegral_of_mem_chart ht hs.1 hb) i)
  have int : IsIntegral K b := Integral.of_le (B := K.toSubalgebra) (isIntegral_of_mem_chart ht hs.1 b₁) inf_le_left
  obtain ⟨i, hi, ne⟩ : ∃ i < (minpoly K b).natDegree, z ((minpoly K b).coeff i) ≠ 0 := by
    by_contra! H
    have e := congr(z $(minpoly.aeval K b))
    simp only [Polynomial.aeval_eq_sum_range, IntermediateField.smul_def, smul_eq_mul] at e
    rw [z.value_sum _ fun i _ => mul_mem (hs.chart_le (coeff b₁ i)) (pow_mem (hs.chart_le b₁) i),
      Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
        rw [z.value_mul (hs.chart_le (coeff b₁ i)) (pow_mem (hs.chart_le b₁) i), H i (by simpa using hi), zero_mul]] at e
    simp [(minpoly.monic int).leadingCoeff, b₂] at e
  have := coeff b₃ i
  rw [show b * f = (⟨f, hf⟩ : K) • b from mul_comm b f,
    IsIntegrallyClosed.minpoly_smul (r := (⟨f, hf⟩ : K)) (fun e => h₀ congr($e.1)) int,
    Polynomial.coeff_scaleRoots] at this
  have : f ^ ((minpoly K b).natDegree - i) ∈ z.localRing ht := ⟨s, hs, _, coeff b₁ i, ne, this⟩
  exact mem_stalk_of_isIntegral ht (A := z.localRing ht) subset_rfl hf (.of_pow (by omega) (Integral.of_mem this))

theorem stalk_eq_of_le (ht : IsLinearSystem X t) (ht' : IsLinearSystem X t') (hK : X ≤ K)
    (h : z.stalk X t = z.stalk X t') : z.stalk K t = z.stalk K t' := by
  have key {t t'} (ht : IsLinearSystem X t) (ht' : IsLinearSystem X t') (h : z.stalk X t = z.stalk X t') :
      z.stalk K t ⊆ z.stalk K t' := by
    rintro f ⟨s, hs, b, b₁, b₂, b₃⟩
    have le {a} (ha : a ∈ chart K t s) : a ∈ z.stalk K t' :=
      mem_stalk_of_isIntegral (ht'.mono hK) (fun _ hc => stalk_mono hK (h ▸ hs.mem_stalk hc)) ha.1
        (isIntegral_of_mem_chart ht hs.1 ha)
    simpa [z.ne_zero_of_value_ne_zero b₂] using
      (z.localRing (ht'.mono hK)).mul_mem (inv_mem_stalk (le b₁) b₂) (le b₃)
  exact (key ht ht' h).antisymm (key ht' ht h.symm)

theorem exists_finset_cover (ht : IsLinearSystem K t) (hK : K.FG) {U : Set (Point F)}
    (u : U → Set F) (hu : ∀ z, (u z).Finite) (h : ∀ z : U, u z ⊆ z.1.stalk K t) :
    ∃ T : Finset U, ∀ z ∈ U, ∃ x ∈ T, u x ⊆ z.stalk K t := by
  classical
  have key (s : t) : ∃ T : Finset U, ∀ z ∈ U, z.InChart t s → ∃ x ∈ T, u x ⊆ z.stalk K t := by
    have := isNoetherianRing_of_fg (chart_fg ht s.2 hK)
    let D := {b : chart K t s | ∃ x, ∀ f ∈ u x, b * f ∈ chart K t s}
    obtain ⟨G, hG, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset D).1
      (IsNoetherian.noetherian (Ideal.span D))
    choose x hx using fun b : G => hG b.2
    refine ⟨Finset.univ.image x, fun z hz hs => ?_⟩
    obtain ⟨b, b₁, b₂, b₃⟩ := hs.exists_denominator ht (hu ⟨z, hz⟩) (h ⟨z, hz⟩)
    obtain ⟨c, hc⟩ : ∃ c : G, z c.1 ≠ 0 := by
      by_contra! H
      have : Ideal.span D ≤ RingHom.ker (z.eval _ hs.chart_le) :=
        e.le.trans (Ideal.span_le.2 fun c hc => H ⟨c, hc⟩)
      exact b₂ (this (Ideal.subset_span (show ⟨b, b₁⟩ ∈ D from ⟨_, b₃⟩)))
    exact ⟨x c, Finset.mem_image_of_mem _ (Finset.mem_univ c), fun f hf => ⟨s, hs, _, c.1.2, hc, hx c f hf⟩⟩
  choose T hT using key
  have := ht.finite.fintype
  refine ⟨Finset.univ.biUnion T, fun z hz => ?_⟩
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  obtain ⟨x, hx, h⟩ := hT ⟨s, hs.1⟩ z hz hs
  exact ⟨x, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩, h⟩

end Point

section automorphisms
variable {σ : F ≃+* F}

theorem Point.inChart_map (hσ : ∀ s ∈ t, σ s = s) : (z.map σ).InChart t s ↔ z.InChart t s :=
  and_congr_right fun hs => forall₂_congr fun a ha => by
    rw [Point.mem_map, map_div₀, σ.symm_apply_eq.2 (hσ a ha).symm, σ.symm_apply_eq.2 (hσ s hs).symm]

theorem map_mem_chart (ht : t.Finite) (hσ : ∀ s ∈ t, σ s = s) (hs : s ∈ t) (hf : f ∈ chart K t s)
    (hK : σ f ∈ K') : σ f ∈ chart K' t s :=
  (mem_chart_iff ht hs).2 ⟨hK, fun _ hz =>
    ((Point.inChart_map (σ := σ.symm) fun a ha => σ.symm_apply_eq.2 (hσ a ha).symm).2 hz).chart_le hf⟩

theorem symm_mem_chart (ht : t.Finite) (hσ : ∀ s ∈ t, σ s = s) (hK : ∀ f, σ f ∈ K ↔ f ∈ K) (hs : s ∈ t)
    (hf : f ∈ chart K t s) : σ.symm f ∈ chart K t s :=
  map_mem_chart ht (fun a ha => σ.symm_apply_eq.2 (hσ a ha).symm) hs hf ((hK _).1 (by simpa using hf.1))

theorem Point.SameCentre.map (h : Point.SameCentre K t z z') (ht : t.Finite) (hσ : ∀ s ∈ t, σ s = s)
    (hK : ∀ f, σ f ∈ K ↔ f ∈ K) : Point.SameCentre K t (z.map σ) (z'.map σ) := by
  obtain ⟨s, h₁, h₂, h⟩ := h
  refine ⟨s, (inChart_map hσ).2 h₁, (inChart_map hσ).2 h₂, fun f hf => ?_⟩
  rw [value_map, value_map, h _ (symm_mem_chart ht hσ hK h₁.1 hf)]

theorem Point.isFixedBy_iff (ht : IsLinearSystem K t) (hσ : ∀ s ∈ t, σ s = s) (hK : ∀ f, σ f ∈ K ↔ f ∈ K) :
    z.IsFixedBy K t σ ↔ Point.SameCentre K t (z.map σ) z := by
  refine ⟨fun h => ?_, fun h s hs f hf e => ?_⟩
  · obtain ⟨s, hs⟩ := ht.exists_inChart z
    refine ((inChart_map hσ).2 hs).sameCentre_of_vanishing hs fun f hf e => ?_
    simpa using h s hs _ (symm_mem_chart ht.finite hσ hK hs.1 hf) (by simpa [value_map] using e)
  · rw [h.symm.value_eq ht (hs.mem_stalk (map_mem_chart ht.finite hσ hs.1 hf ((hK f).2 hf.1))),
      value_map_apply, e, map_zero]

theorem Point.sameCentre_map (ht : IsLinearSystem X t) (σ : F ≃ₐ[X] F) (z : Point F) :
    Point.SameCentre X t z (z.map σ.toRingEquiv) := by
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  refine ⟨s, hs, (inChart_map fun a ha => σ.commutes ⟨a, ht.subset ha⟩).2 hs, fun f hf => ?_⟩
  rw [value_map, constants_algEquiv]
  exact congr(z $(σ.symm.commutes ⟨f, hf.1⟩)).symm

theorem Point.SameCentre.exists_map [IsGalois X F] (h : Point.SameCentre X t z z') (ht : IsLinearSystem X t) :
    ∃ σ : F ≃ₐ[X] F, Point.SameCentre ⊤ t (z.map σ.toRingEquiv) z' := by
  obtain ⟨s, h₁, h₂, h⟩ := h
  have fix (σ : F ≃ₐ[X] F) (a) (ha : a ∈ t) : σ.toRingEquiv a = a := σ.commutes ⟨a, ht.subset ha⟩
  let B := chart ⊤ t s
  let _ : Algebra (chart X t s) B := (Subalgebra.inclusion (chart_mono le_top)).toRingHom.toAlgebra
  let _ : SMul (F ≃ₐ[X] F) B := ⟨fun σ b => ⟨σ b, map_mem_chart ht.finite (fix σ) h₁.1 b.2 trivial⟩⟩
  let _ : MulSemiringAction (F ≃ₐ[X] F) B :=
    { one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun σ => Subtype.ext (map_zero σ)
      smul_add := fun σ a b => Subtype.ext (map_add σ a.1 b.1)
      smul_one := fun σ => Subtype.ext (_root_.map_one σ)
      smul_mul := fun σ a b => Subtype.ext (map_mul σ a.1 b.1) }
  have : SMulCommClass (F ≃ₐ[X] F) (chart X t s) B := ⟨fun σ a b => Subtype.ext (map_smul σ (⟨a, a.2.1⟩ : X) b.1)⟩
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul (F ≃ₐ[X] F) B := continuousSMul_iff_stabilizer_isOpen.2 fun b => by
    convert stabilizer_isOpen_of_isIntegral (K := X) b.1 using 1
    exact Set.ext fun σ => Subtype.ext_iff
  have : Algebra.IsInvariant (chart X t s) B (F ≃ₐ[X] F) := ⟨fun b hb => by
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := X) b.1).2 fun σ => congr($(hb σ).1)
    exact ⟨⟨b, ha ▸ a.2, b.2.2⟩, rfl⟩⟩
  have := RingHom.ker_isPrime (z.eval B h₁.chart_le)
  have := RingHom.ker_isPrime (z'.eval B h₂.chart_le)
  obtain ⟨σ, e⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := chart X t s) (G := F ≃ₐ[X] F)
    (RingHom.ker (z.eval B h₁.chart_le)) (RingHom.ker (z'.eval B h₂.chart_le))
    (Ideal.ext fun a => (h a a.2).congr_left)
  refine ⟨σ, ((inChart_map (fix σ)).2 h₁).sameCentre_of_vanishing h₂ fun f hf zero => ?_⟩
  rw [value_map, constants_algEquiv] at zero
  exact e.ge ((Ideal.mem_pointwise_smul_iff_inv_smul_mem (x := (⟨f, hf⟩ : B))).2 zero)

end automorphisms

private theorem exists_eq_mul_iff : (∃ h ∈ z.ring, f = h * s) ↔ z.ring.valuation f ≤ z.ring.valuation s := by
  simp [ValuationSubring.valuation_le_iff, eq_comm]

theorem mem_sections_iff_valuation : f ∈ sections K t ↔
    f ∈ K ∧ (f ≠ 0 → ∀ z : Point F, ∃ s ∈ t, z.ring.valuation f ≤ z.ring.valuation s) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem f h => exact ⟨h.1, fun _ => by simpa only [exists_eq_mul_iff] using h.2⟩
    | zero => simp [K.zero_mem]
    | add f g _ _ hf hg =>
      refine ⟨add_mem hf.1 hg.1, fun h₀ z => ?_⟩
      have ne {a} (le : z.ring.valuation (f + g) ≤ z.ring.valuation a) : a ≠ 0 := fun e => by simp [e, h₀] at le
      obtain le | le := z.ring.valuation.map_add' f g
      exacts [(hf.2 (ne le) z).imp fun _ h => ⟨h.1, le.trans h.2⟩, (hg.2 (ne le) z).imp fun _ h => ⟨h.1, le.trans h.2⟩]
    | smul c f _ hf =>
      exact ⟨K.smul_mem hf.1, fun h₀ z => (hf.2 (right_ne_zero_of_smul h₀) z).imp fun _ h =>
        ⟨h.1, (exists_eq_mul_iff.1 ⟨_, z.algebraMap_mem c, Algebra.smul_def c f⟩).trans h.2⟩⟩
  · obtain rfl | h₀ := eq_or_ne f 0
    exacts [zero_mem _, Submodule.subset_span ⟨h.1, by simpa only [exists_eq_mul_iff] using h.2 h₀⟩]

theorem mem_sections (ht : t.Nonempty) :
    f ∈ sections K t ↔ f ∈ K ∧ ∀ z : Point F, ∃ s ∈ t, ∃ h ∈ z.ring, f = h * s := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  obtain ⟨hK, h⟩ := mem_sections_iff_valuation.1 h
  obtain rfl | h₀ := eq_or_ne f 0
  · exact ⟨hK, fun z => ht.imp fun s hs => ⟨hs, 0, zero_mem _, by simp⟩⟩
  · simpa only [exists_eq_mul_iff] using And.intro hK (h h₀)

theorem mem_of_mem_sections (h : f ∈ sections K t) : f ∈ K :=
  (mem_sections_iff_valuation.1 h).1

theorem mem_sections_of_mem (hs : s ∈ t) (hK : s ∈ K) : s ∈ sections K t :=
  mem_sections_iff_valuation.2 ⟨hK, fun _ _ => ⟨s, hs, le_rfl⟩⟩

theorem sections_mono (hK : K ≤ K') (ht : t ⊆ t') : sections K t ≤ sections K' t' :=
  Submodule.span_mono fun _ h => ⟨hK h.1, fun z => (h.2 z).imp fun _ h => ⟨ht h.1, h.2⟩⟩

theorem mem_sections_of_le (h : f ∈ sections K' t) (hf : f ∈ K) : f ∈ sections K t :=
  mem_sections_iff_valuation.2 ⟨hf, (mem_sections_iff_valuation.1 h).2⟩

theorem sections_le_of_subset (h : t ⊆ sections K' t') : sections K t ≤ sections K t' := by
  intro f hf
  rw [mem_sections_iff_valuation] at hf ⊢
  refine ⟨hf.1, fun h₀ z => ?_⟩
  obtain ⟨s, hs, le⟩ := hf.2 h₀ z
  exact ((mem_sections_iff_valuation.1 (h hs)).2 (fun e => by simp [e, h₀] at le) z).imp
    fun _ h => ⟨h.1, le.trans h.2⟩

theorem mul_mem_sections (hf : f ∈ sections K t) (hg : g ∈ sections K t') :
    f * g ∈ sections K (t * t') := by
  rw [mem_sections_iff_valuation] at *
  refine ⟨mul_mem hf.1 hg.1, fun h₀ z => ?_⟩
  obtain ⟨a, ha, h₁⟩ := hf.2 (left_ne_zero_of_mul h₀) z
  obtain ⟨b, hb, h₂⟩ := hg.2 (right_ne_zero_of_mul h₀) z
  exact ⟨_, Set.mul_mem_mul ha hb, by simpa using mul_le_mul' h₁ h₂⟩

theorem pow_mem_sections (hf : f ∈ sections K t) (n : ℕ) : f ^ n ∈ sections K (t ^ n) := by
  induction n with
  | zero => exact mem_sections_of_mem (by simp) (by simp [K.one_mem])
  | succ n ih => rw [pow_succ, pow_succ]; exact mul_mem_sections ih hf

theorem Point.InChart.div_mem (hs : z.InChart t s) (hf : f ∈ sections K t) : f / s ∈ z.ring := by
  obtain ⟨a, ha, h, hh, rfl⟩ := ((mem_sections ⟨s, hs.1⟩).1 hf).2 z
  rw [mul_div_assoc]
  exact mul_mem hh (hs.2 a ha)

theorem mem_sections_pow (ht : IsLinearSystem K t) {n : ℕ} :
    f ∈ sections K (t ^ n) ↔ ∀ s ∈ t, f / s ^ n ∈ chart K t s := by
  refine ⟨fun h s hs => (mem_chart_iff ht.finite hs).2 ⟨div_mem (mem_of_mem_sections h) (pow_mem (ht.subset hs) n),
    fun z hz => (hz.pow n).div_mem h⟩, fun h => Submodule.subset_span ⟨?_, fun z => ?_⟩⟩
  · obtain ⟨s, hs⟩ := ht.nonempty
    simpa [ht.ne_zero hs] using K.mul_mem (h s hs).1 (pow_mem (ht.subset hs) n)
  · obtain ⟨s, hs⟩ := ht.exists_inChart z
    exact ⟨_, (hs.pow n).1, _, hs.chart_le (h s hs.1), by simp [ht.ne_zero hs.1]⟩

theorem Point.mem_stalk_of_mem_sections (ht : IsLinearSystem K t) (h : t' ⊆ z.stalk K t)
    (hf : f ∈ sections K t') : f ∈ z.stalk K t := by
  refine (Submodule.span_le (p := (z.localRing ht).toSubmodule)).2 (fun f hf => ?_) hf
  refine (mem_stalk_iff_forall ht).2 ⟨hf.1, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := hf.2 x
  exact mul_mem hb ((sameCentre_iff_stalk_subset ht).1 hx (h ha))

theorem eventually_mul_pow_mem_sections (ht : IsLinearSystem K t) (hs : s ∈ t) (hf : f ∈ chart K t s) :
    ∀ᶠ n in atTop, f * s ^ n ∈ sections K (t ^ n) := by
  filter_upwards [ht.finite.eventually_all.2 fun a ha => ht.eventually_mem_chart ha hs hf] with n hn
  exact (mem_sections_pow ht).2 fun a ha => by convert hn a ha using 1; ring

theorem exists_equation_of_mem_sections (_ht : t.Finite) (hf : f ∈ sections K t) :
    ∃ (n : ℕ) (a : ℕ → F), (∀ i < n, a i ∈ Submodule.span Qbar (t ^ (n - i))) ∧
      f ^ n = ∑ i ∈ Finset.range n, a i * f ^ i := by
  obtain rfl | h₀ := eq_or_ne f 0
  · exact ⟨1, 0, by simp, by simp⟩
  by_cases! H : ∀ P : MvPolynomial t Qbar, P.aeval (fun s => s.1 / f) = 0 → P.constantCoeff = 0
  · obtain ⟨z, hz⟩ := Point.exists_of_ker_le (MvPolynomial.aeval fun s : t => s.1 / f) (MvPolynomial.aeval 0)
      (by simpa using H)
    obtain ⟨s, hs, le⟩ := (mem_sections_iff_valuation.1 hf).2 h₀ z
    obtain ⟨b, hb, e⟩ := exists_eq_mul_iff.2 le
    have var : s / f ∈ z.ring ∧ z (s / f) = 0 := by simpa using hz (.X ⟨s, hs⟩)
    have := z.value_mul hb var.1
    simp [← mul_div_assoc, ← e, h₀, var.2] at this
  obtain ⟨P, hP, ne⟩ := H
  have key (P : MvPolynomial t Qbar) : ∃ Q : Polynomial F, Q.eval f⁻¹ = P.aeval (fun s => s.1 / f) ∧
      Q.coeff 0 = algebraMap Qbar F P.constantCoeff ∧ ∀ i, Q.coeff i ∈ Submodule.span Qbar t ^ i := by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨.C (algebraMap Qbar F c), by simp, by simp, by rintro (_ | i) <;> simp⟩
    | add _ _ h h' =>
      obtain ⟨Q, a, b, c⟩ := h
      obtain ⟨Q', a', b', c'⟩ := h'
      exact ⟨Q + Q', by simp [a, a'], by simp [b, b'], fun i => by simpa using add_mem (c i) (c' i)⟩
    | mul_X _ s h =>
      obtain ⟨Q, a, -, c⟩ := h
      refine ⟨Q * .C s.1 * .X, by simp [a, div_eq_mul_inv, mul_assoc], by simp, ?_⟩
      rintro (_ | i)
      · simp
      · simpa [pow_succ] using Submodule.mul_mem_mul (c i) (Submodule.subset_span (R := Qbar) s.2)
  obtain ⟨Q, a, b, c⟩ := key P
  refine ⟨Q.natDegree, fun i => (-P.constantCoeff⁻¹) • Q.coeff (Q.natDegree - i),
    fun i _ => Submodule.smul_mem _ _ (Submodule.span_pow (R := Qbar) t _ ▸ c _), ?_⟩
  have : ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff (Q.natDegree - i) * f ^ i = 0 := by
    rw [← zero_mul (f ^ Q.natDegree), ← hP, ← a, Polynomial.eval_eq_sum_range, Finset.sum_mul, ← Finset.sum_flip]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range_succ_iff] at hi
    rw [Nat.sub_sub_self hi, pow_sub₀ _ h₀ hi]; ring
  rw [Finset.sum_range_succ, Nat.sub_self, b, add_eq_zero_iff_eq_neg, ← Algebra.smul_def] at this
  simp only [smul_mul_assoc, ← Finset.smul_sum, this]
  simp [ne]

theorem finiteDimensional_sections (ht : t.Finite) (hK : K.FG) : FiniteDimensional Qbar (sections K t) := by
  wlog sub : t ⊆ K generalizing K
  · have := this (IntermediateField.fg_sup hK (IntermediateField.fg_adjoin_of_finite ht))
      fun _ h => le_sup_right (a := K) (IntermediateField.subset_adjoin Qbar t h)
    exact Submodule.finiteDimensional_of_le
      (sections_mono (le_sup_left (b := IntermediateField.adjoin Qbar t)) subset_rfl)
  let A := Algebra.adjoin Qbar (Polynomial.monomial (R := F) 1 '' t)
  let R := (Polynomial.mapAlgHom K.val).range
  have := IntermediateField.essFiniteType_iff.2 hK
  have : Algebra.EssFiniteType Qbar (Polynomial K) := .comp Qbar K _
  have : Algebra.EssFiniteType Qbar R := .of_surjective _ (Polynomial.mapAlgHom K.val).rangeRestrict_surjective
  have memR {f} (hf : f ∈ K) : Polynomial.monomial 1 f ∈ R := ⟨.monomial 1 ⟨f, hf⟩, by simp⟩
  obtain ⟨G, hG⟩ := Integral.fg (A := A) (R := R) (Subalgebra.fg_def.2 ⟨_, ht.image _, rfl⟩)
    (Algebra.adjoin_le (Set.image_subset_iff.2 fun _ h => memR (sub h)))
  have memA (n a) (ha : a ∈ Submodule.span Qbar (t ^ n)) : Polynomial.monomial n a ∈ A := by
    refine (Submodule.span_le (p := A.toSubmodule.comap ((Polynomial.monomial n).restrictScalars Qbar))).2 ?_ ha
    clear ha
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      simpa [Polynomial.monomial_mul_monomial] using A.mul_mem (ih ha) (Algebra.subset_adjoin ⟨b, hb, rfl⟩)
  have const {Q} (hQ : Q ∈ Algebra.adjoin Qbar (G : Set (Polynomial F))) : ∃ c, algebraMap Qbar F c = Q.coeff 0 := by
    let e := (Polynomial.aeval (R := F) (0 : F)).restrictScalars Qbar
    have le : A ≤ Subalgebra.comap e (integralClosure Qbar F) :=
      Algebra.adjoin_le (Set.image_subset_iff.2 fun _ _ => by simp [e])
    have : IsIntegral Qbar (e Q) := isIntegral_trans (A := integralClosure Qbar F) _ <|
      IsIntegral.map_of_comp_eq ((e.comp A.val).codRestrict _ fun a => le a.2).toRingHom e.toRingHom rfl (hG.le hQ).2
    simpa [e, Polynomial.coeff_zero_eq_eval_zero] using minpoly.mem_range_of_degree_eq_one Qbar _
      (IsAlgClosed.degree_eq_one_of_irreducible Qbar (minpoly.irreducible this))
  let V := Submodule.span Qbar ((·.coeff 1) '' (G : Set (Polynomial F)))
  have : FiniteDimensional Qbar V := .span_of_finite Qbar (G.finite_toSet.image _)
  have linear {Q} (hQ : Q ∈ Algebra.adjoin Qbar (G : Set (Polynomial F))) : Q.coeff 1 ∈ V := by
    induction hQ using Algebra.adjoin_induction with
    | mem Q h => exact Submodule.subset_span ⟨Q, h, rfl⟩
    | algebraMap c => simp
    | add _ _ _ _ h h' => simpa using add_mem h h'
    | mul Q Q' hQ hQ' h h' =>
      obtain ⟨c, e⟩ := const hQ
      obtain ⟨c', e'⟩ := const hQ'
      convert add_mem (V.smul_mem c h') (V.smul_mem c' h) using 1
      rw [Polynomial.mul_coeff_one, Algebra.smul_def, Algebra.smul_def, e, e']; ring
  refine Submodule.finiteDimensional_of_le (S₂ := V) fun f hf => ?_
  obtain ⟨n, a, ha, e⟩ := exists_equation_of_mem_sections ht hf
  have int : IsIntegral A (Polynomial.monomial 1 f) := by
    refine ⟨_, Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt fun i : Fin n =>
      (⟨_, memA _ _ (ha i i.2)⟩ : A)), ?_⟩
    simp [Polynomial.eval₂_finsetSum, Polynomial.monomial_mul_monomial, e, Finset.sum_range]
  simpa using linear (hG.ge ⟨memR (mem_of_mem_sections hf), int⟩)

theorem IsLinearSystem.isFree (ht : IsLinearSystem K t) : IsFree K t t :=
  ⟨ht, fun z => (ht.exists_inChart z).imp fun _ hs => ⟨hs.1, fun _ ha => hs.mem_stalk (div_mem_chart ht hs.1 ha)⟩⟩

theorem IsFree.mono {e : Set F} (he : IsFree K t e) (h : K ≤ K') : IsFree K' t e :=
  ⟨he.1.mono h, fun z => (he.2 z).imp fun _ hs => ⟨hs.1, fun a ha => Point.stalk_mono h (hs.2 a ha)⟩⟩

theorem IsFree.div_mem_stalk {e : Set F} (he : IsFree K t e) (ht : IsLinearSystem K t) (hs : z.InChart e s)
    (hs' : s' ∈ e) : s' / s ∈ z.stalk K t := by
  obtain ⟨a, ha, h⟩ := he.2 z
  have hc : z.InChart e a := ⟨ha, fun b hb => Point.mem_ring_of_mem_stalk (h b hb)⟩
  rw [← div_div_div_cancel_right₀ (he.1.ne_zero ha), div_eq_mul_inv]
  exact (z.localRing ht).mul_mem (h _ hs') (Point.inv_mem_stalk (h _ hs.1) ((hc.inChart_iff he.1).1 hs).2)

theorem IsFree.mul {e e' : Set F} (he : IsFree K t e) (ht : IsLinearSystem K t) (he' : IsFree K t e') :
    IsFree K t (e * e') := by
  refine ⟨he.1.mul he'.1, fun z => ?_⟩
  obtain ⟨s, hs, h⟩ := he.2 z
  obtain ⟨s', hs', h'⟩ := he'.2 z
  refine ⟨_, Set.mul_mem_mul hs hs', ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [mul_div_mul_comm]
  exact (z.localRing ht).mul_mem (h a ha) (h' b hb)

theorem IsFree.pow {e : Set F} (he : IsFree K t e) (ht : IsLinearSystem K t) (n : ℕ) : IsFree K t (e ^ n) := by
  induction n with
  | zero => exact ⟨he.1.pow 0, fun z => by simpa using (z.mem_localRing ht).1 (one_mem _)⟩
  | succ n ih => rw [pow_succ]; exact ih.mul ht he

end MainClauses.AnabelianReciprocity.Forms.Transfer
