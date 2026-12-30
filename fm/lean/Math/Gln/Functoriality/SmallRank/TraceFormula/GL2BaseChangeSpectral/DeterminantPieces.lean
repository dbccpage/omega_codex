import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.StabilisersAndCosets
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.HomogeneousDataLemmas
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
def nd (g : GLv (Fin k) v) : ℝ := ‖g.val.det‖
theorem normDet_mul (a b : GLv (Fin k) v) : nd (a * b) = nd a * nd b := by simp [nd, Matrix.det_mul]
theorem normDet_one : nd (1 : GLv (Fin k) v) = 1 := by simp [nd]
theorem normDet_pos (a : GLv (Fin k) v) : 0 < nd a := by
  have : a.val.det ≠ 0 := fun h => by
    have := (Matrix.isUnit_iff_isUnit_det _).1 a.isUnit
    exact this.ne_zero h
  exact norm_pos_iff.2 this
theorem normDet_inv (a : GLv (Fin k) v) : nd a⁻¹ = (nd a)⁻¹ := by
  have := normDet_mul a a⁻¹
  rw [mul_inv_cancel, normDet_one] at this
  exact eq_inv_of_mul_eq_one_right this.symm
theorem nd_inverseTranspose_eq_inv (a : GLv (Fin k) v) : nd (inverseTransposeLocal a) = (nd a)⁻¹ := by
  rw [← normDet_inv]; simp [nd, inverseTransposeLocal, Matrix.det_transpose]
theorem normDet_eq_one_of_mem_integral {a : GLv (Fin k) v} (h : a ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)) : nd a = 1 := SymplecticTransfer.norm_det_integralGLSubgroup h
theorem normDet_eq_one_of_unitriangular {a : GLv (Fin k) v} (h : SymplecticTransfer.UniT a) : nd a = 1 := by
  have e : a.val.det = 1 := by
    rw [Matrix.det_of_upperTriangular (fun i j hij => by
      have hij' : j < i := hij
      show a.val i j = 0
      rw [h i j hij'.le]
      exact Matrix.one_apply_ne hij'.ne')]
    exact Finset.prod_eq_one fun i _ => by rw [h i i le_rfl, Matrix.one_apply_eq]
  simp [nd, e]
theorem isLocallyConstant_normDet : IsLocallyConstant (nd : GLv (Fin k) v → ℝ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have h2 : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    have c : Continuous fun y : GLv (Fin k) v => x⁻¹ * y := continuous_const.mul continuous_id
    have t := c.tendsto x
    have e : x⁻¹ * x = 1 := inv_mul_cancel x
    simp only [e] at t
    exact t
  filter_upwards [h2.eventually (SymplecticTransfer.integralGLSubgroup_open.mem_nhds (one_mem _))] with y hy
  have : y = x * (x⁻¹ * y) := by group
  rw [this, normDet_mul, normDet_eq_one_of_mem_integral hy, mul_one]
open Classical in
def piece (F : YL v k → ℂ) (ρ : ℝ × ℝ) (x : YL v k) : ℂ := if nd x.1 = ρ.1 ∧ nd x.2.1 = ρ.2 then F x else 0
open Classical in
def cut (s t : ℝ) : (GLv (Fin k) v × GLv (Fin k) v → ℂ) →ₗ[ℂ] (GLv (Fin k) v × GLv (Fin k) v → ℂ) where
  toFun φ a := if nd a.1 = s ∧ nd a.2 = t then φ a else 0
  map_add' φ ψ := by funext a; by_cases h : nd a.1 = s ∧ nd a.2 = t <;> simp [h]
  map_smul' c φ := by funext a; by_cases h : nd a.1 = s ∧ nd a.2 = t <;> simp [h]
theorem lcc_cut_of_lcc (s t : ℝ) {φ : GLv (Fin k) v × GLv (Fin k) v → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (cut s t φ) := by
  classical
  have l : IsLocallyConstant fun a : GLv (Fin k) v × GLv (Fin k) v => (nd a.1, nd a.2) :=
    (isLocallyConstant_normDet.comp_continuous continuous_fst).prodMk (isLocallyConstant_normDet.comp_continuous continuous_snd)
  have l2 := l.comp fun q => if q.1 = s ∧ q.2 = t then (1 : ℂ) else 0
  have e : (cut s t φ) = ((fun q : ℝ × ℝ => if q.1 = s ∧ q.2 = t then (1 : ℂ) else 0) ∘ fun a : GLv (Fin k) v × GLv (Fin k) v => (nd a.1, nd a.2)) * φ := by
    funext a
    by_cases h : nd a.1 = s ∧ nd a.2 = t <;> simp [cut, h]
  rw [e]
  exact ⟨l2.mul h.1, h.2.mul_left⟩
theorem cut_eq (b : Bool) {Δ : (GLv (Fin k) v × GLv (Fin k) v → ℂ) →ₗ[ℂ] ℂ} (h : IsFourfoldUnipotentEquivariant b Δ) (s t : ℝ) : IsFourfoldUnipotentEquivariant b (Δ ∘ₗ cut s t) := by
  classical
  intro φ hφ n₁ n₂ n₃ n₄ u₁ u₂ u₃ u₄
  have := h _ (lcc_cut_of_lcc s t hφ) n₁ n₂ n₃ n₄ u₁ u₂ u₃ u₄
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← this]
  congr 1
  funext x
  simp only [cut, LinearMap.coe_mk, AddHom.coe_mk, normDet_mul, normDet_inv, nd_inverseTranspose_eq_inv, normDet_eq_one_of_unitriangular u₁, normDet_eq_one_of_unitriangular u₂, normDet_eq_one_of_unitriangular u₃, normDet_eq_one_of_unitriangular u₄]
  simp
theorem mono_piece {C : UnitaryIdeleCharacterPair K} {F : YL v k → ℂ} (h : Mono C F) (ρ : ℝ × ℝ) : Mono C (piece F ρ) := by
  classical
  obtain ⟨r₀, h⟩ := h
  refine ⟨r₀, fun b Δ hΔ r hr => ?_⟩
  refine Eq.trans ?_ (h b _ (cut_eq b hΔ (r * ρ.1) (r * ρ.2)) r hr)
  congr 1; funext x; congr 1; funext y
  by_cases hc : ‖x.val.det‖ * ‖y.val.det‖ = r
  · rw [if_pos hc, if_pos hc]
    congr 1
    rw [LinearMap.comp_apply]
    congr 1
    funext a
    have hr0 : nd x * nd y = r := hc
    have hp : 0 < r := hr0 ▸ mul_pos (normDet_pos x) (normDet_pos y)
    have e : ∀ (c : GLv (Fin k) v) (w : ℝ), nd (x⁻¹ * c * inverseTransposeLocal y) = w ↔ nd c = r * w := fun c w => by
      rw [normDet_mul, normDet_mul, normDet_inv, nd_inverseTranspose_eq_inv, ← hr0]
      have := (normDet_pos x).ne'
      have := (normDet_pos y).ne'
      constructor
      · rintro rfl; field_simp
      · intro h; rw [h]; field_simp
    simp only [piece, cut, LinearMap.coe_mk, AddHom.coe_mk, e]
  · rw [if_neg hc, if_neg hc]
theorem Fdv_piece_eq_piece_inv (F : YL v k → ℂ) (ρ : ℝ × ℝ) : Fdv (piece F ρ) = piece (Fdv F) (ρ.1⁻¹, ρ.2⁻¹) := by
  classical
  funext x
  by_cases h : nd x.1 = ρ.1⁻¹ ∧ nd x.2.1 = ρ.2⁻¹
  · have h' : ∀ y y' : Fin k → Fv K v, piece F ρ (x.1⁻¹, x.2.1⁻¹, y, y') = F (x.1⁻¹, x.2.1⁻¹, y, y') := fun y y' => by
      simp [piece, normDet_inv, h]
    rw [show piece (Fdv F) (ρ.1⁻¹, ρ.2⁻¹) x = Fdv F x from if_pos h]
    simp only [Fdv, h']
  · have h' : ∀ y y' : Fin k → Fv K v, piece F ρ (x.1⁻¹, x.2.1⁻¹, y, y') = 0 := fun y y' => by
      refine if_neg fun h2 => h ?_
      simp only [normDet_inv] at h2
      exact ⟨inv_eq_iff_eq_inv.1 h2.1, inv_eq_iff_eq_inv.1 h2.2⟩
    have hz : ∀ y : Fin k → Fv K v, hat (psi v) (fun _ : Fin k → Fv K v => (0 : ℂ)) y = 0 := fun y => by simp [hat]
    rw [show piece (Fdv F) (ρ.1⁻¹, ρ.2⁻¹) x = 0 from if_neg h]
    simp only [Fdv, h', hz]
theorem lcc_piece_of_lcc {F : YL v k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) (ρ : ℝ × ℝ) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (piece F ρ) := by
  classical
  have l : IsLocallyConstant fun a : YL v k => (nd a.1, nd a.2.1) :=
    (isLocallyConstant_normDet.comp_continuous continuous_fst).prodMk (isLocallyConstant_normDet.comp_continuous (continuous_fst.comp continuous_snd))
  have l2 := l.comp fun q => if q.1 = ρ.1 ∧ q.2 = ρ.2 then (1 : ℂ) else 0
  have e : (piece F ρ) = ((fun q : ℝ × ℝ => if q.1 = ρ.1 ∧ q.2 = ρ.2 then (1 : ℂ) else 0) ∘ fun a : YL v k => (nd a.1, nd a.2.1)) * F := by
    funext a
    by_cases h : nd a.1 = ρ.1 ∧ nd a.2.1 = ρ.2 <;> simp [piece, h]
  rw [e]
  exact ⟨l2.mul h.1, h.2.mul_left⟩
theorem exR {F : YL v k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) : ∃ R : Finset (ℝ × ℝ), (∀ ρ ∈ R, 0 < ρ.1 ∧ 0 < ρ.2) ∧
    ∀ x, F x ≠ 0 → (nd x.1, nd x.2.1) ∈ R := by
  classical
  have l : IsLocallyConstant fun a : YL v k => (nd a.1, nd a.2.1) :=
    (isLocallyConstant_normDet.comp_continuous continuous_fst).prodMk (isLocallyConstant_normDet.comp_continuous (continuous_fst.comp continuous_snd))
  obtain ⟨R, hR⟩ := reps (Setoid.ker fun a : YL v k => (nd a.1, nd a.2.1))
    (fun a => by
      have := l.isOpen_fiber (nd a.1, nd a.2.1)
      convert this using 1
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
      exact eq_comm) h.2.isCompact
  refine ⟨R.image fun a => (nd a.1, nd a.2.1), fun ρ hρ => ?_, fun x hx => ?_⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hρ
    exact ⟨normDet_pos _, normDet_pos _⟩
  · obtain ⟨g, hg, h1, -⟩ := hR x (subset_tsupport _ hx)
    have : (nd g.1, nd g.2.1) = (nd x.1, nd x.2.1) := h1
    exact this ▸ Finset.mem_image_of_mem _ hg
theorem exU {F : YL v k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) : ∃ U : Subgroup (GLv (Fin k) v), U ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ IsOpenCompactCharacter U (fun _ => 1) ∧
    (∀ j ∈ U, ∀ a b x y, F (a * j, b, x, y) = F (a, b, x, y)) ∧ (∀ j ∈ U, ∀ a b x y, F (a, b * j, x, y) = F (a, b, x, y)) := by
  obtain ⟨U₁, o₁, h₁⟩ := stabOpen (H := GLv (Fin k) v) (X := YL v k) (fun u p => (p.1 * u⁻¹, p.2))
    (((continuous_fst.comp continuous_snd).mul continuous_fst.inv).prodMk (continuous_snd.comp continuous_snd))
    (fun p => by simp) (fun u w p => by simp [mul_assoc]) h.1 h.2
  obtain ⟨U₂, o₂, h₂⟩ := stabOpen (H := GLv (Fin k) v) (X := YL v k) (fun u p => (p.1, p.2.1 * u⁻¹, p.2.2))
    ((continuous_fst.comp continuous_snd).prodMk (((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul continuous_fst.inv).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    (fun p => by simp) (fun u w p => by simp [mul_assoc]) h.1 h.2
  have oU : IsOpen ((U₁ ⊓ U₂ ⊓ SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Subgroup (GLv (Fin k) v)) : Set (GLv (Fin k) v)) :=
    (o₁.inter o₂).inter SymplecticTransfer.integralGLSubgroup_open
  refine ⟨U₁ ⊓ U₂ ⊓ SymplecticTransfer.IntegralGLSubgroup v (Fin k), inf_le_right, ⟨oU, ?_, fun _ _ _ _ => (one_mul 1).symm, Eventually.of_forall fun _ => rfl⟩, fun j hj a b x y => ?_, fun j hj a b x y => ?_⟩
  · exact SymplecticTransfer.integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ oU) fun x hx => hx.2
  · have := h₁ j⁻¹ (inv_mem hj.1.1) (a, b, x, y)
    simpa using this
  · have := h₂ j⁻¹ (inv_mem hj.1.2) (a, b, x, y)
    simpa using this
def ballL (r : ℝ) (hr : 0 ≤ r) : AddSubgroup (Fin k → Fv K v) where
  carrier := Metric.closedBall 0 r
  add_mem' := fun {a b} ha hb => by
    rw [mem_closedBall_zero_iff] at *
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := Metric.mem_closedBall_self hr
  neg_mem' := fun {a} ha => by rw [mem_closedBall_zero_iff] at *; simpa using ha
theorem exL {F : YL v k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) : ∃ L : AddSubgroup (Fin k → Fv K v), IsOpen (L : Set (Fin k → Fv K v)) ∧
    IsCompact (L : Set (Fin k → Fv K v)) ∧ (∀ u ∈ L, ∀ a b x y, F (a, b, x + u, y) = F (a, b, x, y)) ∧
    ∀ u ∈ L, ∀ a b x y, F (a, b, x, y + u) = F (a, b, x, y) := by
  obtain ⟨U₃, o₃, h₃⟩ := stabOpen (H := Multiplicative (Fin k → Fv K v)) (X := YL v k)
    (fun u p => (p.1, p.2.1, p.2.2.1 + u.toAdd, p.2.2.2))
    ((continuous_fst.comp continuous_snd).prodMk ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
      (((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).add (continuous_toAdd.comp continuous_fst)).prodMk
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
    (fun p => by simp) (fun u w p => by simp [add_assoc, add_left_comm, add_comm]) h.1 h.2
  obtain ⟨U₄, o₄, h₄⟩ := stabOpen (H := Multiplicative (Fin k → Fv K v)) (X := YL v k)
    (fun u p => (p.1, p.2.1, p.2.2.1, p.2.2.2 + u.toAdd))
    ((continuous_fst.comp continuous_snd).prodMk ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
      ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).prodMk
        ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).add (continuous_toAdd.comp continuous_fst)))))
    (fun p => by simp) (fun u w p => by simp [add_assoc, add_left_comm, add_comm]) h.1 h.2
  have oW : IsOpen ((fun x : Fin k → Fv K v => Multiplicative.ofAdd x) ⁻¹' ((U₃ : Set _) ∩ U₄)) :=
    (o₃.inter o₄).preimage continuous_ofAdd
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 oW 0 ⟨one_mem U₃, one_mem U₄⟩
  have hsub : ∀ u ∈ ballL (v := v) (k := k) (ε / 2) (by positivity), Multiplicative.ofAdd u ∈ U₃ ∧ Multiplicative.ofAdd u ∈ U₄ := fun u hu =>
    hb (Metric.closedBall_subset_ball (half_lt_self hε) hu)
  refine ⟨ballL (ε / 2) (by positivity), IsUltrametricDist.isOpen_closedBall _ (by positivity), isCompact_closedBall _ _,
    fun u hu a b x y => h₃ _ (hsub u hu).1 (a, b, x, y), fun u hu a b x y => h₄ _ (hsub u hu).2 (a, b, x, y)⟩
theorem placeDec {F : YL v k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) {H₁ H₂ : Subgroup (GLv (Fin k) v)} {c₁ c₂ : GLv (Fin k) v → ℂ}
    (t₁ : IsOpenCompactCharacter H₁ c₁) (t₂ : IsOpenCompactCharacter H₂ c₂) (l₁ : H₁ ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin k)) (l₂ : H₂ ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin k))
    (e₁ : ∀ j ∈ H₁, ∀ a b x y, F (a * j, b, x, y) = conj (c₁ j) * F (a, b, x, y))
    (e₂ : ∀ j ∈ H₂, ∀ a b x y, F (a, b * j, x, y) = conj (c₂ j) * F (a, b, x, y)) (ρ : ℝ × ℝ) :
    ∃ (m : ℕ) (p : Fin m → Fin 2 → GLv (Fin k) v → ℂ) (q : Fin m → Fin 2 → (Fin k → Fv K v) → ℂ),
      (∀ a i, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (p a i) ∧ q a i ∈ SymplecticTransfer.SchwartzBruhatSpace k v) ∧
      (∀ x, piece F ρ x = ∑ a, p a 0 x.1 * p a 1 x.2.1 * q a 0 x.2.2.1 * q a 1 x.2.2.2) ∧
      (∀ a i g, p a i g ≠ 0 → ‖g.val.det‖ = ![ρ.1, ρ.2] i) ∧
      (∀ a, ∀ j ∈ H₁, ∀ g, p a 0 (g * j) = conj (c₁ j) * p a 0 g) ∧
      (∀ a, ∀ j ∈ H₂, ∀ g, p a 1 (g * j) = conj (c₂ j) * p a 1 g) := by
  classical
  obtain ⟨L, lo, lc, i₃, i₄⟩ := exL h
  obtain ⟨m, p, q, a1, a2, a3, a4, a5⟩ := exists_pure_tensor_decomposition (lcc_piece_of_lcc h ρ).2 t₁ t₂ lo lc
    (fun j hj a b x y => by simp only [piece, normDet_mul, normDet_eq_one_of_mem_integral (l₁ hj), mul_one, e₁ j hj]; split_ifs <;> simp)
    (fun j hj a b x y => by simp only [piece, normDet_mul, normDet_eq_one_of_mem_integral (l₂ hj), mul_one, e₂ j hj]; split_ifs <;> simp)
    (fun u hu a b x y => by simp only [piece, i₃ u hu])
    (fun u hu a b x y => by simp only [piece, i₄ u hu])
    nd ![ρ.1, ρ.2] (fun g j hj => by rw [normDet_mul, normDet_eq_one_of_mem_integral (l₁ hj), mul_one]) (fun g j hj => by rw [normDet_mul, normDet_eq_one_of_mem_integral (l₂ hj), mul_one])
    (fun t ht => by
      by_contra hc
      exact ht (if_neg hc))
  exact ⟨m, p, q, fun a i => ⟨(a1 a i).1, (a1 a i).2⟩, a2, a3, a4, a5⟩
end CyclicBaseChange.E.S.HomogeneousDataLemmas
