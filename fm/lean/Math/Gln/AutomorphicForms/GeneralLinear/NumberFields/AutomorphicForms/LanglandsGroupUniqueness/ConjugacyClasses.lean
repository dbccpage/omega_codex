import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SchurOrthogonality
import Gln.GaussianModel.Foundations.Hecke.CompactDual
import Mathlib.Topology.Maps.Proper.Basic

open Matrix Function MeasureTheory ComplexConjugate
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.ClassesP
open _root_.GeneralLinearForms.Unique.CharP
variable {G G' : Cpt} {R : G → G' → Prop} {d e : ℕ}

theorem one_one (m : Half R) : R 1 1 := by obtain ⟨g, r⟩ := m.total 1; simpa using m.pow _ _ 0 r
theorem Twin.flip {f f'} (t : AgreeOnRelated R f f') : AgreeOnRelated (flip R) f' f := fun _ _ r => (t _ _ r).symm

theorem conj_half (m : Half (flip R)) {g g' h h'} (r : R g g') (s : R h h') (c : IsConj g h) : IsConj g' h' :=
  (s_char G').2.2.1 _ _ fun f' c' => by
    obtain ⟨f, k, t⟩ := m.twin f' c'
    rw [t _ _ r, t _ _ s, k.isConj c]

theorem dim_eq (m : Half R) {ρ : Rep G d} {ρ' : Rep G' e} (t : AgreeOnRelated R (tr ρ) (tr ρ')) : d = e := by simpa [tr_one] using t _ _ (one_one m)

theorem irr_half (m : Match R) {ρ : Rep G d} {ρ' : Rep G' e} (t : AgreeOnRelated R (tr ρ) (tr ρ')) (h : IrrOn Set.univ ρ) : IrrOn Set.univ ρ' := by
  refine (irr_iff ρ').2 ⟨dim_eq m.1 t ▸ h.1, fun a' b' ca cb q => ?_⟩
  obtain ⟨a, ka, ta⟩ := m.2.twin a' ca
  obtain ⟨b, kb, tb⟩ := m.2.twin b' cb
  refine (((irr_iff ρ).1 h).2 a b ka kb (funext fun g => ?_)).imp (fun z => funext fun g' => ?_) (fun z => funext fun g' => ?_)
  · obtain ⟨g', r⟩ := m.1.total g
    rw [t _ _ r, q, Pi.add_apply, Pi.add_apply, ta _ _ r, tb _ _ r]
  · obtain ⟨g, r⟩ := m.2.total g'
    rw [ta _ _ r, z]; rfl
  · obtain ⟨g, r⟩ := m.2.total g'
    rw [tb _ _ r, z]; rfl

theorem irr_one (ρ : Rep G 1) : IrrOn Set.univ ρ := ⟨one_pos, fun M _ => ⟨M 0 0, by ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]⟩⟩

section
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
theorem integral_irr {ρ : Rep G d} (h : IrrOn Set.univ ρ) : ∫ g, tr ρ g ∂μ = if tr ρ = 1 then 1 else 0 := by
  have e : tr (1 : Rep G 1) = 1 := funext fun _ => by simp [tr]
  simpa [e] using orthonormal μ h (irr_one 1)
omit [μ.IsHaarMeasure] in
theorem integrable {f : G → ℂ} (c : Continuous f) : Integrable f μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)

variable [MeasurableSpace G'] [BorelSpace G'] (μ' : Measure G') [μ'.IsHaarMeasure] [IsProbabilityMeasure μ']
theorem exists_twin (m : Match R) {f : G → ℂ} (h : f ∈ Submodule.span ℂ {f | ∃ (d : ℕ) (ρ : Rep G d), IrrOn Set.univ ρ ∧ tr ρ = f}) :
    Continuous f ∧ ∃ f', Continuous f' ∧ AgreeOnRelated R f f' ∧ ∫ g, f g ∂μ = ∫ g, f' g ∂μ' := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d, ρ, i, rfl⟩ := h
    obtain ⟨_, ⟨e, ρ', rfl⟩, t⟩ := m.1.twin _ (isCh_tr_rep ρ)
    refine ⟨(isCh_tr_rep ρ).continuous, _, (isCh_tr_rep ρ').continuous, t, ?_⟩
    rw [integral_irr μ i, integral_irr μ' (irr_half m t i)]
    congr 1
    refine propext ⟨fun z => funext fun g' => ?_, fun z => funext fun g => ?_⟩
    · obtain ⟨g, r⟩ := m.2.total g'
      rw [← t _ _ r, z]; rfl
    · obtain ⟨g', r⟩ := m.1.total g
      rw [t _ _ r, z]; rfl
  | zero => exact ⟨continuous_const, 0, continuous_const, fun _ _ _ => rfl, by simp⟩
  | add a b _ _ p q =>
    obtain ⟨ca, a', ca', ta, ia⟩ := p
    obtain ⟨cb, b', cb', tb, ib⟩ := q
    refine ⟨ca.add cb, a' + b', ca'.add cb', fun _ _ r => by rw [Pi.add_apply, ta _ _ r, tb _ _ r]; rfl, ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add (integrable μ ca) (integrable μ cb), integral_add (integrable μ' ca') (integrable μ' cb'), ia, ib]
  | smul c a _ p =>
    obtain ⟨ca, a', ca', ta, ia⟩ := p
    refine ⟨ca.const_smul c, c • a', ca'.const_smul c, fun _ _ r => by rw [Pi.smul_apply, ta _ _ r]; rfl, ?_⟩
    simp only [Pi.smul_apply, integral_smul, ia]

include μ in
theorem dense {f : G → ℂ} (c : Continuous f) (k : ∀ x y, f (x * y) = f (y * x)) {ε : ℝ} (p : 0 < ε) :
    ∃ a ∈ Submodule.span ℂ {f | ∃ (d : ℕ) (ρ : Rep G d), IrrOn Set.univ ρ ∧ tr ρ = f}, ∀ g, ‖f g - a g‖ ≤ ε := by
  obtain ⟨I, χ, h⟩ := GaussianFoundations.Motives.Induction.exists_characters μ
  obtain ⟨a, m, l⟩ := Metric.mem_closure_iff.1 (h.dense ⟨f, c⟩ k) ε p
  refine ⟨a, ?_, fun g => by simpa [dist_eq_norm] using (ContinuousMap.dist_le p.le).1 l.le g⟩
  clear l
  induction m using Submodule.span_induction with
  | mem a m =>
    obtain ⟨i, rfl⟩ := m
    obtain ⟨ι, _, _, π, cπ, u, -, q⟩ := h.rep i
    obtain ⟨κ, _, n, σ, irr, s⟩ := sum_irr (isUnitaryCharacter_trace π cπ u)
    rw [show ⇑(χ i) = _ from (funext q).trans s]
    exact sum_mem fun k _ => Submodule.subset_span ⟨_, _, irr k, rfl⟩
  | zero => exact zero_mem _
  | add a b _ _ p q => exact add_mem p q
  | smul c a _ p => exact Submodule.smul_mem _ c p

theorem haar (m : Match R) {f f'} (c : Continuous f) (c' : Continuous f') (t : AgreeOnRelated R f f') : ∫ g, f g ∂μ = ∫ g, f' g ∂μ' := by
  refine eq_of_forall_dist_le fun ε p => ?_
  obtain ⟨a, s, l⟩ := dense μ c (fun x y => by
    obtain ⟨g', r⟩ := m.1.total (x * y)
    rw [t _ _ r, ← t _ _ (m.1.conj _ _ y r)]; congr 1; group) (half_pos p)
  obtain ⟨ca, a', ca', ta, ia⟩ := exists_twin μ μ' m s
  have l' (g') : ‖f' g' - a' g'‖ ≤ ε / 2 := by
    obtain ⟨g, r⟩ := m.2.total g'
    rw [← t _ _ r, ← ta _ _ r]; exact l g
  have x := norm_integral_le_of_norm_le_const (μ := μ) (.of_forall l)
  have y := norm_integral_le_of_norm_le_const (μ := μ') (.of_forall l')
  rw [integral_sub (integrable μ c) (integrable μ ca), ia] at x
  rw [integral_sub (integrable μ' c') (integrable μ' ca')] at y
  simpa [dist_eq_norm] using norm_sub_le_of_le x y
end

theorem tr_mul (ρ : Rep G 1) (a b : G) : tr ρ (a * b) = tr ρ a * tr ρ b := by simp [tr, mul_apply, trace]
theorem tr_ab (ρ : Rep G 1) {a b : G} (h : (QuotientGroup.mk a : TopologicalAbelianization G) = QuotientGroup.mk b) : tr ρ a = tr ρ b := by
  have : (commutator G).topologicalClosure ≤ componentMapKernel ρ := Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun x _ y _ => by
    rw [mem_ker_iff_trace_eq_dim, commutatorElement_def, tr_mul, (isCh_tr_rep ρ).conj, ← tr_mul, mul_inv_cancel, tr_one]) (isClosed_continuousHomKer ρ)
  have := (mem_ker_iff_trace_eq_dim ρ _).1 (this (QuotientGroup.eq.1 h))
  rw [← mul_inv_cancel_left a b, tr_mul, this]; simp
theorem isCh_coe_circle_character (χ : G →ₜ* Circle) : IsUnitaryRepCharacter fun g => (χ g : ℂ) := by
  simpa using isUnitaryCharacter_trace (n := Unit) (G := G) ⟨⟨fun g => (χ g : ℂ) • 1, by simp⟩, fun a b => by simp [smul_smul, mul_comm]⟩
    ((continuous_subtype_val.comp χ.continuous).smul continuous_const) fun g => by simp [Circle.coe_inv_eq_conj, -Circle.coe_inv]

theorem ab_key (m : Half (flip R)) {g g' h h' k k'} (r : R g g') (s : R h h') (t : R k k')
    (e : (QuotientGroup.mk (g * h) : TopologicalAbelianization G) = QuotientGroup.mk k) :
    (QuotientGroup.mk (g' * h') : TopologicalAbelianization G') = QuotientGroup.mk k' := by
  have := (commutator G').isClosed_topologicalClosure
  by_contra n
  obtain ⟨χ, ne⟩ := GaussianFoundations.HeckeCharacters₂.exists_char (mul_inv_eq_one.not.2 n)
  obtain ⟨f, c, w⟩ := m.twin _ (isCh_coe_circle_character (χ.comp (proj _)))
  obtain ⟨ρ, rfl⟩ := c.rep (d := 1) (by simpa using (w _ _ (one_one m)).symm)
  have := tr_ab ρ e
  rw [tr_mul, ← w _ _ r, ← w _ _ s, ← w _ _ t, ← Circle.coe_mul, ← map_mul] at this
  exact ne (by rw [map_mul, map_inv, mul_inv_eq_one]; exact Circle.ext this)

theorem ab_half (m : Match R) (c : IsClosed {p : G × G' | R p.1 p.2}) :
    ∃ e : TopologicalAbelianization G →ₜ* TopologicalAbelianization G', ∀ g g', R g g' → e (QuotientGroup.mk g) = QuotientGroup.mk g' := by
  have := (commutator G').isClosed_topologicalClosure
  have := (commutator G).isClosed_topologicalClosure
  choose p hp using m.1.total
  let φ (a : TopologicalAbelianization G) : TopologicalAbelianization G' := QuotientGroup.mk (p a.out)
  have k (g g') (r : R g g') : φ (QuotientGroup.mk g) = QuotientGroup.mk g' := by
    simpa using ab_key m.2 (hp (QuotientGroup.mk g : TopologicalAbelianization G).out) (one_one m.1) r (by simp)
  refine ⟨⟨.mk' φ fun a b => (ab_key m.2 (hp _) (hp _) (hp _) (by simp)).symm, continuous_of_isClosed_graph ?_⟩, k⟩
  convert (c.isCompact.image (QuotientGroup.continuous_mk.prodMap QuotientGroup.continuous_mk)).isClosed using 1
  ext ⟨a, a'⟩
  exact ⟨fun q => ⟨(a.out, p a.out), hp _, Prod.ext a.out_eq q⟩, by rintro ⟨⟨g, g'⟩, r, ⟨⟩⟩; exact k _ _ r⟩
  infer_instance

end ClassesP
open ClassesP

theorem s_classes (h5 : St_pair) : St_classes := fun G G' R m => by
  have c : IsClosed {p : G × G' | R p.1 p.2} := by
    rw [show {p : G × G' | R p.1 p.2} = ⋂ (f) (f') (_ : IsUnitaryRepCharacter f) (_ : IsUnitaryRepCharacter f') (_ : AgreeOnRelated R f f'), {p | f p.1 = f' p.2} by
      ext p; simp only [Set.mem_iInter]; exact ⟨fun r _ _ _ _ t => t _ _ r, (h5 G G' R m).2.1 _ _⟩]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_eq (a.continuous.comp continuous_fst) (b.continuous.comp continuous_snd)
  refine ⟨c, fun _ _ _ _ r s => ⟨conj_half m.2 r s, conj_half (R := flip R) m.1 r s⟩,
    fun _ _ _ _ t => ⟨dim_eq m.1 t, irr_half m t, irr_half (R := flip R) m.symm (Twin.flip t)⟩, fun μ μ' _ _ _ _ _ _ => haar μ μ' m, ?_⟩
  obtain ⟨e, k⟩ := ab_half m c
  obtain ⟨e', k'⟩ := ab_half (R := flip R) m.symm (c.preimage continuous_swap)
  refine ⟨⟨⟨⟨e, e', fun a => ?_, fun a => ?_⟩, map_mul e⟩, e.continuous, e'.continuous⟩, k⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨g', r⟩ := m.1.total g
    rw [k _ _ r, k' _ _ r]
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨g', r⟩ := m.2.total g
    rw [k' _ _ r, k _ _ r]

end GeneralLinearForms.Unique
