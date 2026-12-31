import Gln.GaussianModel.AllRanks.Zeta.Faces
import Gln.GaussianModel.AllRanks.CuspForms.Whittaker.Iwasawa

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Grand.Jacquet

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Topology Grand.Cusp
open Filter hiding join
open MeasureTheory hiding integral
open Grand.Edge (Mat rationalMatrix IsRapid IsBruhat hat power norm_power continuous_power)
open Real (exp)
open scoped ENNReal Classical
open Grand.Edge (join block parabolic face)
open RamanujanBound.Cusp.Volume (corner)
open Grand.Cusp.Bessel (isCompact_units exists_triangular)
open scoped Pointwise
open Module (finrank)

variable {n : ℕ} {E : Type} [Field E] [NumberField E]

section

variable {R : Type} [CommRing R] (d e : Rˣ) (A B : GL (Fin n) R) (x y : Fin n → R)

def para : GL (Fin (n + 1)) R := corner (.last n) d * parabolic true (A.1 *ᵥ x) A

@[simp] theorem parabolic_apply : (∀ i j : Fin n, (para d A x).1 i.castSucc j.castSucc = A.1 i j) ∧ (∀ i : Fin n, (para d A x).1 i.castSucc (.last n) = (A.1 *ᵥ x) i) ∧
    (∀ j : Fin n, (para d A x).1 (.last n) j.castSucc = 0) ∧ (para d A x).1 (.last n) (.last n) = d := by
  simp [para, Volume.coe_corner, Edge.val_parabolic_true, block]

theorem parabolic_mul_parabolic : para d A x * para e B y = para (d * e) (A * B) (e.1 • B⁻¹.1 *ᵥ x + y) := by
  have : (A * B).1 *ᵥ (e.1 • B⁻¹.1 *ᵥ x + y) = A.1 *ᵥ B.1 *ᵥ y + e.1 • A.1 *ᵥ x := by
    rw [mulVec_add, mulVec_smul, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_right, mulVec_mulVec, add_comm]; rfl
  ext i j
  rw [Units.val_mul, mul_apply, Fin.sum_univ_castSucc]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp only [parabolic_apply, this]
  · simp
  · simp
  · rw [mul_comm _ e.1]; rfl
  · simp [mul_apply]

theorem exists_parabolic_inv_eq : ∃ y, (para d A x)⁻¹ = para d⁻¹ A⁻¹ y := ⟨-(d⁻¹.1 • A⁻¹⁻¹.1 *ᵥ x), inv_eq_of_mul_eq_one_right <| by
  rw [parabolic_mul_parabolic, add_neg_cancel]
  ext i j; cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [one_apply, (Fin.castSucc_ne_last _).symm]⟩

theorem det_parabolic₂ : (para d A x).det = d * A.det := by simp [para, Edge.det_parabolic]

theorem join_mul_parabolic (X : Matrix (Fin n) (Fin n) R) : join X 0 * (para d A x).1 = join (X * A.1) ((X * A.1) *ᵥ x) := by
  simp [para, ← Matrix.mul_assoc, join_corner, Edge.val_parabolic_true, Edge.join_mul]

theorem join_mul_dual_parabolic (X : Matrix (Fin n) (Fin n) R) : join X 0 * (dual (para d A x)).1 = join (X * (dual A).1) 0 := by
  obtain ⟨y, e⟩ := exists_parabolic_inv_eq d A x
  rw [coe_dual, e, coe_dual]
  ext i j; cases j using Fin.lastCases <;> simp [mul_apply, Fin.sum_univ_castSucc, join]

theorem exists_parabolic_eq {p : GL (Fin (n + 1)) R} (z : ∀ j : Fin n, p.1 (.last n) j.castSucc = 0) : ∃ d A x, para d A x = p := by
  obtain ⟨⟨d, e⟩, u⟩ : IsUnit (p.1 (.last n) (.last n)) ∧ IsUnit (p.1.submatrix Fin.castSucc Fin.castSucc).det := by
    have := p.isUnit.map detMonoidHom
    rw [coe_detMonoidHom, det_succ_row _ (.last n)] at this
    simpa [Fin.sum_univ_castSucc, z] using this
  obtain ⟨A, a⟩ := (isUnit_iff_isUnit_det _).2 u
  refine ⟨d, A, A⁻¹.1 *ᵥ fun i => p.1 i.castSucc (.last n), ?_⟩
  ext i j; cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp only [parabolic_apply, e, z, mulVec_mulVec, Units.mul_inv, one_mulVec]
  rw [a]; rfl

variable [TopologicalSpace R] [IsTopologicalRing R]

@[fun_prop] theorem continuous_parabolic₂ {Z : Type} [TopologicalSpace Z] {d : Z → Rˣ} {A : Z → GL (Fin n) R} {x : Z → Fin n → R} (p : Continuous d) (q : Continuous A)
    (r : Continuous x) : Continuous fun z => para (d z) (A z) (x z) :=
  ((Volume.continuous_corner _).comp p).mul ((Edge.continuous_parabolic true).comp (((Units.continuous_val.comp q).matrix_mulVec r).prodMk q))

theorem parabolic_proper [T2Space R] {C : Set (GL (Fin (n + 1)) R)} (c : IsCompact C) : ∃ D, IsCompact D ∧ ∀ d A x, para d A x ∈ C → (d, A, x) ∈ D := by
  have v := Units.continuous_val (M := Matrix (Fin (n + 1)) (Fin (n + 1)) R)
  have top := v.matrix_submatrix Fin.castSucc Fin.castSucc
  refine ⟨_, (isCompact_units ((c.union c.inv).image (v.matrix_elem (.last n) (.last n)))).prod <| (isCompact_units ((c.union c.inv).image top)).prod <|
    c.image ((top.comp continuous_inv).matrix_mulVec (continuous_pi fun i : Fin n => v.matrix_elem i.castSucc (.last n))), fun d A x m => ?_⟩
  obtain ⟨y, e⟩ := exists_parabolic_inv_eq d A x
  have k : para d⁻¹ A⁻¹ y ∈ C ∪ C⁻¹ := .inr (by simpa [← e])
  have s (d A x) : (para (R := R) (n := n) d A x).1.submatrix Fin.castSucc Fin.castSucc = A.1 := by ext; simp
  exact ⟨⟨⟨_, .inl m, by simp⟩, _, k, by simp⟩, ⟨⟨_, .inl m, s ..⟩, _, k, s ..⟩, _, m, by simp only [Function.comp, e, s, parabolic_apply, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩

end

scoped instance (priority := high) ideleBorel : MeasurableSpace (Idele E) := borel _
scoped instance (priority := high) instBorelSpaceIdele : BorelSpace (Idele E) := ⟨rfl⟩

scoped instance instSecondCountableTopologyIdele : SecondCountableTopology (Idele E) :=
  have := (MulOpposite.opHomeomorph (M := Adele E)).symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology

scoped instance instSigmaFiniteIdeleHaar : SigmaFinite (.haar : Measure (Idele E)) := inferInstance
scoped instance instSFiniteIdeleHaar : SFinite (.haar : Measure (Idele E)) := inferInstance

variable (n E) in
abbrev parabolicVolume : Measure (Idele E × GA n E × (Fin n → Adele E)) := .prod .haar (.prod .haar volume)

structure IsFlag (ν : Measure (GA (n + 1) E)) : Prop where
  finite : IsFiniteMeasure ν
  compact : ∃ C, IsCompact C ∧ ∀ᵐ h ∂ν, h ∈ C
  pos : ∀ V ∈ 𝓝 1, ν V ≠ 0
  lintegral {φ} : Measurable φ → ∫⁻ h, ∫⁻ q, φ (para q.1 q.2.1 q.2.2 * h) ∂parabolicVolume n E ∂ν = ∫⁻ h, φ h ∂.haar

theorem exists_transversal {H Q : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] [TopologicalSpace Q] [WeaklyLocallyCompactSpace Q] [T2Space Q] [MeasurableSpace Q] [BorelSpace Q] (μ : Measure H) [μ.IsHaarMeasure]
    (ρ : Measure Q) [SFinite ρ] [ρ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ρ] {p : Q → H} (cont : Continuous p)
    (proper : ∀ C, IsCompact C → ∃ D, IsCompact D ∧ p ⁻¹' C ⊆ D) (cover : ∃ C, IsCompact C ∧ ∀ h, ∃ q, (p q)⁻¹ * h ∈ C)
    (left : ∀ r (φ : H → ℝ≥0∞), Measurable φ → ∫⁻ q, φ (p r * p q) ∂ρ = ∫⁻ q, φ (p q) ∂ρ) :
    ∃ ν : Measure H, IsFiniteMeasure ν ∧ (∃ C, IsCompact C ∧ ∀ᵐ h ∂ν, h ∈ C) ∧ (∀ V ∈ 𝓝 1, ν V ≠ 0) ∧
      ∀ φ, Measurable φ → ∫⁻ h, ∫⁻ q, φ (p q * h) ∂ρ ∂ν = ∫⁻ h, φ h ∂μ := by
  obtain ⟨C₀, c₀, cover⟩ := cover
  obtain ⟨C, c, sub⟩ := exists_compact_superset (c₀.insert 1)
  let χ := C.indicator (1 : H → ℝ≥0∞)
  let w (h) := ∫⁻ q, χ ((p q)⁻¹ * h) ∂ρ
  have k : Measurable χ := measurable_const.indicator c.measurableSet
  have mp := cont.measurable
  have m : Measurable w := .lintegral_prod_right (by fun_prop)
  have eq (h) : w h = ρ ((fun q => (p q)⁻¹ * h) ⁻¹' C) := lintegral_indicator_one (c.measurableSet.preimage (by fun_prop))
  have inv (r h) : w (p r * h) = w h := by simpa [mul_assoc] using (left r (fun g => χ (g⁻¹ * (p r * h))) (by fun_prop)).symm
  have pos (h) : w h ≠ 0 := eq h ▸ (ρ.measure_pos_of_mem_nhds ((cont.inv.mul continuous_const).continuousAt (mem_interior_iff_mem_nhds.1 (sub (.inr (cover h).choose_spec))))).ne'
  have top (h) : w h ≠ ⊤ := have ⟨D, d, s⟩ := proper _ (c.image (continuous_inv.const_mul h))
    eq h ▸ ((measure_mono fun q m => s ⟨_, m, by simp⟩).trans_lt d.measure_lt_top).ne
  let ν := (μ.restrict C).withDensity (w ·)⁻¹
  have ae : ∀ᵐ h ∂ν, h ∈ C := withDensity_absolutelyContinuous _ _ (ae_restrict_mem c.measurableSet)
  have main (φ) (f : Measurable φ) : ∫⁻ h, ∫⁻ q, φ (p q * h) ∂ρ ∂ν = ∫⁻ h, φ h ∂μ := calc
    _ = ∫⁻ h, ∫⁻ q, χ h * ((w h)⁻¹ * φ (p q * h)) ∂ρ ∂μ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ m.inv (.lintegral_prod_right (by fun_prop)), ← lintegral_indicator c.measurableSet]
      refine lintegral_congr fun h => ?_
      by_cases o : h ∈ C <;> simp [χ, o, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (pos h))]
    _ = ∫⁻ q, ∫⁻ h, χ ((p q)⁻¹ * h) * ((w h)⁻¹ * φ h) ∂μ ∂ρ := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      exact lintegral_congr fun q => .trans (by simp [inv]) (lintegral_mul_left_eq_self _ (p q))
    _ = _ := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      exact lintegral_congr fun h => (lintegral_mul_const _ (by fun_prop)).trans (ENNReal.mul_inv_cancel_left (pos h) (top h))
  refine ⟨ν, ⟨?_⟩, ⟨C, c, ae⟩, fun V v z => ?_, main⟩
  · obtain ⟨D, d, o⟩ := exists_compact_mem_nhds (cover 1).choose
    have e := (d.image cont).mul c
    refine ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top (e.measure_lt_top (μ := μ)).ne ?_) (ρ.measure_pos_of_mem_nhds o).ne'
    rw [← lintegral_const, ← lintegral_indicator_one e.measurableSet, ← main _ (measurable_one.indicator e.measurableSet), ← lintegral_indicator_one d.measurableSet]
    exact lintegral_mono_ae (ae.mono fun h m => lintegral_mono (Set.indicator_le fun q o => by simp [Set.mul_mem_mul (Set.mem_image_of_mem p o) m]))
  · rw [withDensity_apply_eq_zero m.inv, Measure.restrict_apply' c.measurableSet] at z
    exact (μ.measure_pos_of_mem_nhds (inter_mem v (mem_interior_iff_mem_nhds.1 (sub (.inl rfl))))).ne' (by simpa [top] using z)

variable (n E) in
theorem exists_flag : ∃ ν : Measure (GA (n + 1) E), IsFlag ν := by
  have cont : Continuous fun q : Idele E × GA n E × (Fin n → Adele E) => para q.1 q.2.1 q.2.2 := continuous_parabolic₂ continuous_fst continuous_snd.fst continuous_snd.snd
  have split {φ : GA (n + 1) E → ℝ≥0∞} (m : Measurable φ) : ∫⁻ q, φ (para q.1 q.2.1 q.2.2) ∂parabolicVolume n E = ∫⁻ d, ∫⁻ A, (∫⁻ x, φ (para d A x)) ∂.haar ∂.haar :=
    (lintegral_prod _ (m.comp cont.measurable).aemeasurable).trans
      (lintegral_congr fun d => lintegral_prod _ ((m.comp cont.measurable).comp (measurable_prodMk_left (x := d))).aemeasurable)
  refine (exists_transversal .haar (parabolicVolume n E) cont (fun C c => (parabolic_proper c).imp fun D d => ⟨d.1, fun q => d.2 q.1 q.2.1 q.2.2⟩)
    ⟨_, isCompact_units (isCompact_cube (K := E) (r := 1)).matrix, fun h => ?_⟩ fun r φ m => ?_).imp fun ν h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 _⟩
  · obtain ⟨c, m, t⟩ := exists_triangular h
    obtain ⟨d, A, x, e⟩ := exists_parabolic_eq fun j => t j.castSucc_lt_last
    refine ⟨(d, A, x), ?_⟩
    simp only [e, _root_.mul_inv_rev, inv_mul_cancel_right]
    exact ⟨fun i j => (m i j).2, fun i j => (m i j).1⟩
  · rw [split m, split (φ := (φ <| para r.1 r.2.1 r.2.2 * ·)) (m.comp (measurable_const_mul _))]
    refine .trans (lintegral_congr fun d => ?_) (lintegral_mul_left_eq_self _ r.1)
    refine .trans (lintegral_congr fun A => ?_) (lintegral_mul_left_eq_self _ r.2.1)
    simp only [parabolic_mul_parabolic]; exact lintegral_add_left_eq_self (fun x => φ (para _ _ x)) _

end Grand.Jacquet
