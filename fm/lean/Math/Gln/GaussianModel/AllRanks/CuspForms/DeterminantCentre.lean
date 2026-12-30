import Gln.GaussianModel.AllRanks.CuspForms.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {p : Place E} {S : Finset (Place E)} {g : GA n E} {s t : ℝ}

theorem detNorm_apply (g : GA n E) : detNorm g = inorm g.det := rfl
theorem detNorm_pos (g : GA n E) : 0 < detNorm g := inorm_pos _
@[simp] theorem detNorm_ne_zero (g : GA n E) : detNorm g ≠ 0 := (detNorm_pos g).ne'
theorem detNorm_eq_exp (g : GA n E) : detNorm g = Real.exp (-detPos g) := inorm_eq_exp _
theorem log_detNorm (g : GA n E) : Real.log (detNorm g) = -detPos g := by rw [detNorm_eq_exp, Real.log_exp]
@[simp] theorem detNorm_global (γ : GL (Fin n) E) : detNorm (global γ) = 1 := by simp [detNorm_eq_exp]
@[simp] theorem detNorm_inv (g : GA n E) : detNorm g⁻¹ = (detNorm g)⁻¹ := map_inv ..
@[fun_prop] theorem continuous_detNorm : Continuous (detNorm (n := n) (E := E)) := by
  rw [show ⇑(detNorm (n := n) (E := E)) = _ from funext detNorm_eq_exp]; fun_prop

theorem detNorm_cpow (g : GA n E) (s : ℂ) : (detNorm g : ℂ) ^ s = Complex.exp (-detPos g * s) := by
  rw [Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (detNorm_pos g).le, log_detNorm, Complex.ofReal_neg]

@[simp] theorem detPos_one : detPos (1 : GA n E) = 0 := by simpa using (log_detNorm (1 : GA n E)).symm
@[simp] theorem detPos_inv (g : GA n E) : detPos g⁻¹ = -detPos g :=
  eq_neg_of_add_eq_zero_left (by rw [← detPos_mul, inv_mul_cancel, detPos_one])

@[simp] theorem detNorm_torus (t : Fin n → ℝ) : detNorm (torus E t) = Real.exp (Module.finrank ℚ E * ∑ i, t i) := by simp [detNorm_eq_exp]
@[simp] theorem detNorm_upper (y : Above n → Adele E) : detNorm (upper y) = 1 := by simp [detNorm_eq_exp]

theorem scale_eq_torus (t : ℝ) : (scale t : GA n E) = torus E fun _ => t := Units.ext rfl
theorem scale_add (s t : ℝ) : (scale (s + t) : GA n E) = scale s * scale t := by simp only [scale, dilate_add, map_mul]
@[simp] theorem scale_zero : (scale 0 : GA n E) = 1 := by simp [scale]
theorem scale_neg (t : ℝ) : (scale (-t) : GA n E) = (scale t)⁻¹ := by simp only [scale, dilate_neg, map_inv]
theorem commute_scale (t : ℝ) (g : GA n E) : Commute (scale t) g := Spectrum.commute_centre ..
@[fun_prop] theorem continuous_scale : Continuous (scale (n := n) (E := E)) := by
  rw [show scale (n := n) (E := E) = _ from funext scale_eq_torus]; fun_prop
@[simp] theorem detPos_scale (t : ℝ) : detPos (scale t : GA n E) = -(n * Module.finrank ℚ E * t) := by simp [scale_eq_torus]; ring
@[simp] theorem detNorm_scale (t : ℝ) : detNorm (scale t : GA n E) = Real.exp (n * Module.finrank ℚ E * t) := by simp [detNorm_eq_exp]

variable (E) in
theorem degree_ne_zero : Module.finrank ℚ E ≠ 0 := Module.finrank_pos.ne'

theorem detRoot_apply (g : GA n E) : detRoot g = detNorm g ^ (Module.finrank ℚ E : ℝ)⁻¹ := rfl
theorem detRoot_pos (g : GA n E) : 0 < detRoot g := Real.rpow_pos_of_pos (detNorm_pos g) _
theorem detRoot_pow (g : GA n E) : detRoot g ^ Module.finrank ℚ E = detNorm g := Real.rpow_inv_natCast_pow (detNorm_pos g).le (degree_ne_zero E)
@[simp] theorem detRoot_global (γ : GL (Fin n) E) : detRoot (global γ) = 1 := by simp [detRoot_apply]
@[fun_prop] theorem continuous_detRoot : Continuous (detRoot (n := n) (E := E)) := continuous_detNorm.rpow_const fun _ => .inl (detNorm_ne_zero _)
@[simp] theorem detRoot_torus (t : Fin n → ℝ) : detRoot (torus E t) = Real.exp (∑ i, t i) := by
  have := degree_ne_zero E
  rw [detRoot_apply, detNorm_torus, ← Real.exp_mul]; congr 1; field_simp
@[simp] theorem detRoot_scale (t : ℝ) : detRoot (scale t : GA n E) = Real.exp (n * t) := by simp [scale_eq_torus]

theorem global_mulVec (γ : GL (Fin n) E) (v) : (global γ).1 *ᵥ rat v = rat (γ.1 *ᵥ v) :=
  funext fun i => ((algebraMap E (Adele E)).map_mulVec γ.1 v i).symm

theorem vecMul_global (γ : GL (Fin n) E) (v) : rat v ᵥ* (global γ).1 = rat (v ᵥ* γ.1) :=
  funext fun i => ((algebraMap E (Adele E)).map_vecMul γ.1 v i).symm

theorem mem_unitsOff : g ∈ unitsOff n S ↔ ∀ p ∉ S, comp p g ∈ maximalCompact n p := by simp [unitsOff, Subgroup.mem_iInf]

theorem isOpen_unitsOff : IsOpen (unitsOff n S : Set (GA n E)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ((Spectrum.eventually_principal one_ne_zero).mono fun h m => mem_unitsOff.2 fun p _ => ?_)
  simpa using Spectrum.comp_mem m p

theorem mem_unitsOff_empty : g ∈ unitsOff n ∅ ↔ ∀ i j, g i j ∈ GaussianFoundations.Ideles.integral E ∧ g⁻¹ i j ∈ GaussianFoundations.Ideles.integral E := by
  simp only [mem_unitsOff, Bounded.mem_maximalCompact, mem_integral, mem_integers]
  exact ⟨fun h i j => ⟨fun p => (h p (by simp) i j).1, fun p => (h p (by simp) i j).2⟩, fun h p _ i j => ⟨(h i j).1 p, (h i j).2 p⟩⟩

section
variable {ι R R' : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing R'] (g : GL ι R)
theorem coe_dual : (dual g).1 = g⁻¹.1ᵀ := rfl
theorem dual_apply (i j) : dual g i j = g⁻¹ j i := rfl
theorem dual_inv_apply (i j) : (dual g)⁻¹ i j = g j i := rfl
@[simp] theorem dual_dual : dual (dual g) = g := rfl
theorem map_dual (f : R →+* R') : GeneralLinearGroup.map f (dual g) = dual (GeneralLinearGroup.map f g) := rfl
@[simp] theorem det_dual : GeneralLinearGroup.det (dual g) = (GeneralLinearGroup.det g)⁻¹ := Units.ext (det_transpose _)
@[fun_prop] theorem continuous_dual [TopologicalSpace R] : Continuous (dual : GL ι R → _) :=
  Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
end

theorem dual_global (γ : GL (Fin n) E) : dual (global γ) = global (dual γ) := rfl
theorem comp_dual (g : GA n E) : comp p (dual g) = dual (comp p g) := rfl
theorem compArch_dual (g : GA n E) : compArch (dual g) = dual (compArch g) := rfl
@[simp] theorem detNorm_dual (g : GA n E) : detNorm (dual g) = (detNorm g)⁻¹ := by rw [detNorm_apply, det_dual, map_inv]; rfl
@[simp] theorem detPos_dual (g : GA n E) : detPos (dual g) = -detPos g := by
  rw [← neg_inj, ← log_detNorm, ← log_detNorm, detNorm_dual, Real.log_inv]
theorem dual_torus (t : Fin n → ℝ) : dual (torus E t) = torus E (-t) := Units.ext (diagonal_transpose _)
@[simp] theorem dual_scale (t : ℝ) : dual (scale t : GA n E) = scale (-t) := by rw [scale_eq_torus, dual_torus, scale_eq_torus]; rfl

theorem dual_matrixAt (h : GL (Fin n) _) : dual (matrixAt p h) = matrixAt p (dual h) :=
  GA.ext (by simp [compArch_dual]) fun q => by obtain rfl | ne := eq_or_ne q p <;> simp [comp_dual, *]

theorem dual_mem_maximalCompact {k : GL (Fin n) _} (m : k ∈ maximalCompact n p) : dual k ∈ maximalCompact n p := by
  obtain ⟨k, rfl⟩ := m
  exact ⟨dual k, rfl⟩

theorem dual_mem_unitsOff (m : g ∈ unitsOff n S) : dual g ∈ unitsOff n S :=
  mem_unitsOff.2 fun p o => dual_mem_maximalCompact (mem_unitsOff.1 m p o)

@[simp] theorem comp_torus (p) (t : Fin n → ℝ) : comp p (torus E t) = 1 := Units.ext <| Matrix.ext fun i j => by
  rw [RamanujanBound.Cusp.comp_apply]
  simp [coe_torus, diagonal_apply, Matrix.one_apply, apply_ite (ev p)]

theorem eventually_unitsOff (g : GA n E) : ∀ᶠ S in atTop, g ∈ unitsOff n S := by
  obtain ⟨T, h⟩ := (eventually_cofinite.1 (eventually_all.2 fun i => eventually_all.2 fun j =>
    (eventually_norm_le (g i j)).and (eventually_norm_le (g⁻¹ i j)))).exists_finset
  exact (eventually_ge_atTop T).mono fun S l => mem_unitsOff.2 fun p o => Bounded.mem_maximalCompact.2 fun i j =>
    (not_not.1 ((h p).not.1 (mt (l ·) o)) i j).imp mem_integers.2 mem_integers.2

theorem unitsOff_mono {S T : Finset (Place E)} (l : S ⊆ T) : unitsOff n S ≤ unitsOff n T :=
  fun _ m => mem_unitsOff.2 fun p o => mem_unitsOff.1 m p (mt (l ·) o)

theorem eventually_subset_unitsOff {C : Set (GA n E)} (c : IsCompact C) : ∀ᶠ S : Finset (Place E) in atTop, C ⊆ unitsOff n S := by
  classical
  obtain ⟨S, l⟩ := c.elim_directed_cover (fun S : Finset (Place E) => (unitsOff n S : Set (GA n E))) (fun _ => isOpen_unitsOff)
    (fun g _ => Set.mem_iUnion.2 (eventually_unitsOff g).exists) (Monotone.directed_le fun _ _ => unitsOff_mono)
  exact (eventually_ge_atTop S).mono fun T h => l.trans (unitsOff_mono h)

variable (n E) in
theorem eventually_global_mul_mem : ∀ᶠ S : Finset (Place E) in atTop, ∀ g : GA n E, ∃ γ, global γ * g ∈ unitsOff n S := by
  obtain ⟨C, c, red⟩ := reduction n E
  refine (eventually_subset_unitsOff c).mono fun S l g => ?_
  obtain ⟨γ, t, -, c, m, rfl⟩ := red g
  refine ⟨γ⁻¹, ?_⟩
  rw [map_inv, mul_assoc, inv_mul_cancel_left]
  exact mul_mem (mem_unitsOff.2 fun p _ => by simp) (l m)

end Grand.Cusp
