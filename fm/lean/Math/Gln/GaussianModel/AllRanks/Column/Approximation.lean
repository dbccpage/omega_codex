import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.CongruenceSubgroups
import Gln.GaussianModel.Ramanujan.Automorphic.Volume.Reduction
import Gln.GaussianModel.Foundations.Ideles.FiniteCompletions

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Column
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Spectrum Matrix Filter Topology
open RamanujanBound.Cusp.Volume (corner)
open mixedEmbedding (mixedSpace)
open scoped Classical MatrixGroups

variable {j N : ℕ} {E : Type} [Field E] [NumberField E] {g : GA j E}

def finPart : GA j E →* GA j E := .mk' (fun g => (archGL (compArch g))⁻¹ * g) fun _ _ => by apply GA.ext <;> simp [-_root_.mul_inv_rev]

def infPart : GA j E →* GA j E := archGL.comp compArch

theorem finPart_eq (g : GA j E) : finPart g = (archGL (compArch g))⁻¹ * g := rfl
theorem infPart_eq (g : GA j E) : infPart g = archGL (compArch g) := rfl

attribute [irreducible] finPart infPart

@[simp] theorem compArch_finPart (g : GA j E) : compArch (finPart g) = 1 := by simp [finPart_eq]
@[simp] theorem comp_finPart (v) (g : GA j E) : comp v (finPart g) = comp v g := by simp [finPart_eq]
@[simp] theorem compArch_infPart (g : GA j E) : compArch (infPart g) = compArch g := by simp [infPart_eq]
@[simp] theorem comp_infPart (v) (g : GA j E) : comp v (infPart g) = 1 := by simp [infPart_eq]
@[simp] theorem finPart_archGL (y) : finPart (archGL y : GA j E) = 1 := by apply GA.ext <;> simp
@[simp] theorem finPart_infPart (g : GA j E) : finPart (infPart g) = 1 := by apply GA.ext <;> simp
@[simp] theorem finPart_finPart (g : GA j E) : finPart (finPart g) = finPart g := by apply GA.ext <;> simp
@[simp] theorem infPart_mul_finPart (g : GA j E) : infPart g * finPart g = g := by apply GA.ext <;> simp
@[simp] theorem finPart_mul_infPart (g : GA j E) : finPart g * infPart g = g := by apply GA.ext <;> simp
theorem finPart_of_finite (h : compArch g = 1) : finPart g = g := by apply GA.ext <;> simp [h]
theorem commute_infPart (h : compArch g = 1) (k) : Commute (infPart k) g := infPart_eq k ▸ commute_archGL h _
@[fun_prop] theorem continuous_finPart : Continuous (finPart : GA j E → _) := by rw [funext finPart_eq]; fun_prop
@[fun_prop] theorem continuous_infPart : Continuous (infPart : GA j E → _) := by rw [funext infPart_eq]; fun_prop

variable (E) in
theorem denseRange_mixed : DenseRange (mixedEmbedding E) := by
  have s : Function.Surjective fun x : InfiniteAdeleRing E => arch (K := E) (x, 0) := (InfiniteAdeleRing.ringEquiv_mixedSpace E).surjective
  convert s.denseRange.comp (InfiniteAdeleRing.denseRange_algebraMap E) (continuous_arch.comp (continuous_id.prodMk continuous_const))
  exact funext fun a => (arch_algebraMap a).symm

open scoped Matrix.Norms.Operator in
variable (j E) in
theorem denseRange_global : DenseRange fun δ : GL (Fin j) E => compArch (global δ) := by
  have d : DenseRange fun t : Matrix (Fin j) (Fin j) E => t.map (mixedEmbedding E) := DenseRange.piMap fun _ => .piMap fun _ => denseRange_mixed E
  have : CompleteSpace (Matrix (Fin j) (Fin j) (mixedSpace E)) := FiniteDimensional.complete ℝ _
  refine Dense.mono ?_ (Dense.preimage d (Units.isOpenMap_val (R := Matrix (Fin j) (Fin j) (mixedSpace E))))
  rintro y ⟨t, e⟩
  refine ⟨.mkOfDetNeZero t fun z => (GeneralLinearGroup.det y).ne_zero ?_, Units.ext (Eq.trans (Matrix.ext fun _ _ => arch_algebraMap _) e)⟩
  exact (congrArg det e).symm.trans (((mixedEmbedding E).map_det t).symm.trans (by rw [z, map_zero]))

theorem finite_induction {P : GA j E → Prop} (c : IsClosed {g | P g}) (h : ∀ δ g, compArch g = 1 → P (global δ * g)) (g : GA j E) : P g := by
  have (y : GL (Fin j) (mixedSpace E)) : P (archGL y * finPart g) := (denseRange_global j E).induction_on (p := fun y => P (archGL y * finPart g)) y (c.preimage (continuous_archGL.mul continuous_const)) fun δ => by
    convert h δ (finPart ((global δ)⁻¹ * g)) (compArch_finPart _) using 1
    apply GA.ext <;> simp
  simpa [← infPart_eq] using this (compArch g)

theorem ext_of_finite {X : Type*} [TopologicalSpace X] [T2Space X] {f f' : GA j E → X} (c : Continuous f) (c' : Continuous f')
    (l : ∀ δ g, f (global δ * g) = f g) (l' : ∀ δ g, f' (global δ * g) = f' g) (h : ∀ g, compArch g = 1 → f g = f' g) (g) : f g = f' g :=
  finite_induction (isClosed_eq c c') (fun δ g e => by rw [l, l', h g e]) g

theorem mem_of_transvection {K : Type} [Field K] {H : Subgroup SL(j, K)} (step : ∀ {a b} (h : a ≠ b) c, .transvection h c ∈ H) (g) : g ∈ H := by
  cases subsingleton_or_nontrivial (Fin j)
  · exact Subsingleton.elim 1 g ▸ one_mem _
  refine SpecialLinearGroup.diagonal_transvection_induction' (· ∈ H) g (fun i j h c z => ?_) (fun _ _ => step) fun _ _ => mul_mem
  convert mul_mem (mul_mem (mul_mem (step h c) (step h.symm (-c⁻¹))) (step h (c - 1))) (mul_mem (step h.symm 1) (step h (-1))) using 1
  refine Matrix.SpecialLinearGroup.ext _ _ fun a b => ?_
  repeat rw [Matrix.SpecialLinearGroup.coe_mul]
  simp only [SpecialLinearGroup.transvection, SpecialLinearGroup.diag2n, Matrix.transvection, mul_add, add_mul, one_mul,
    mul_one, single_mul_single_same, single_mul_single_of_ne _ _ _ _ h, single_mul_single_of_ne _ _ _ _ h.symm, add_zero, zero_mul]
  simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply, diagonal_apply]
  have := mul_inv_cancel₀ z
  by_cases p : i = a <;> by_cases q : j = a <;> by_cases r : i = b <;> by_cases s : j = b <;> grind

variable (E) in
theorem denseRange_withArch : DenseRange fun p : mixedSpace E × E => withArch p.1 (algebraMap E (Adele E) p.2) := fun z => by
  refine mem_closure_iff_nhds_zero.2 fun V m => ?_
  obtain ⟨N, ne, s⟩ := exists_small_subset m
  obtain ⟨a, h⟩ := exists_add_integral (-z * algebraMap E _ (N : E)⁻¹)
  refine ⟨_, ⟨(arch z, N * a), rfl⟩, s ⟨by simp, fun v => le_of_eq_of_le ?_ (mul_le_of_le_one_right (norm_nonneg _) (h v))⟩⟩
  have : (N : v.adicCompletion E) ≠ 0 := (map_natCast (algebraMap E _) N).symm.trans_ne ((map_ne_zero _).2 (Nat.cast_ne_zero.2 ne))
  rw [← norm_mul]
  simp only [map_sub, map_add, map_neg, map_mul (ev v), ev_withArch, ev_algebraMap]
  rw [map_mul, map_inv₀, map_natCast]; congr 1; field_simp; ring

variable (j E) in
def rational : Subgroup (GA j E) := (finPart.comp global).range.comap finPart

theorem transvection_mem {a b : Fin j} (h : a ≠ b) (z : Adele E) : (SpecialLinearGroup.transvection h z).toGL ∈ (rational j E).topologicalClosure := by
  have c : Continuous fun z : Adele E => SpecialLinearGroup.transvection h z := .subtype_mk (continuous_const.add (continuous_matrix fun p q => by
    simp only [Matrix.single_apply]; split_ifs <;> fun_prop)) _
  refine (denseRange_withArch E).induction_on z (isClosed_closure.preimage (SpecialLinearGroup.continuous_toGL.comp c)) fun p => subset_closure ?_
  refine ⟨(SpecialLinearGroup.transvection h p.2).toGL, GA.ext (by simp) fun v => ?_⟩
  rw [MonoidHom.comp_apply, comp_finPart, comp_finPart]
  refine Units.ext (Matrix.ext fun r s => ?_)
  change ev v (algebraMap E _ (Matrix.transvection a b p.2 r s)) = ev v (Matrix.transvection a b _ r s)
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem matrixAt_mem (v : Place E) (s : SL(j, v.adicCompletion E)) : matrixAt v s.toGL ∈ (rational j E).topologicalClosure := by
  refine mem_of_transvection (H := (rational j E).topologicalClosure.comap ((matrixAt v).comp SpecialLinearGroup.toGL)) (fun {a b} h c => ?_) s
  rw [Subgroup.mem_comap]
  convert transvection_mem h (adeleAt v c) using 1
  refine Units.ext (Matrix.ext fun r s => (matrixAt_apply ..).trans ?_)
  change _ + adeleAt v (Matrix.transvection a b c r s - _) = Matrix.transvection a b _ r s
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem eventually_near (ne : N ≠ 0) (g : GA j E) : ∀ᶠ v in cofinite, Near N (comp v g) := by
  filter_upwards [eventually_norm_nat E ne, eventually_all.2 fun a => eventually_all.2 fun b => eventually_norm_le ((g.1 - 1) a b)] with v e h a b
  rw [comp_sub_one, e]; exact h a b

theorem mem_closure_rational (d : g.det = 1) : g ∈ (rational j E).topologicalClosure := by
  refine closure_closure.le (mem_closure_iff_nhds_one.2 fun V m => ?_)
  obtain ⟨N, ne, s⟩ := exists_principal_subset m
  have (S : Finset (Place E)) : ∃ h ∈ (rational j E).topologicalClosure, compArch h = compArch g ∧ ∀ v, comp v h = if v ∈ S then comp v g else 1 := by
    induction S using Finset.induction with
    | empty => exact ⟨infPart g, subset_closure ⟨1, by simp⟩, by simp⟩
    | insert v S o ih =>
      obtain ⟨h, m, a, b⟩ := ih
      have e : (comp v g).1.det = 1 := ((ev v).map_det g.1).symm.trans ((congrArg (ev v ·.1) d).trans (map_one _))
      have := matrixAt_mem v ⟨_, e⟩
      rw [show SpecialLinearGroup.toGL ⟨_, e⟩ = comp v g from Units.ext rfl] at this
      exact ⟨_, mul_mem m this, by simpa, fun w => by obtain rfl | n := eq_or_ne w v <;> simp [*]⟩
  have f := eventually_cofinite.1 ((eventually_near ne g⁻¹).and (eventually_near ne g))
  obtain ⟨h, m, a, b⟩ := this f.toFinset
  refine ⟨h, m, s (mem_principal.2 ⟨by simp [a], fun v => ?_⟩)⟩
  rw [map_div, b]
  split_ifs with o
  · simp
  · simpa using o

theorem exists_corner (i : Fin j) (ne : N ≠ 0) (r : compArch g = 1) : ∃ δ, ∃ u ∈ principal j N E, g = finPart (global δ) * corner i g.det * u := by
  have c : compArch (corner i g.det) = 1 := (Volume.map_corner ..).trans <| by
    rw [← GeneralLinearGroup.map_det, show GeneralLinearGroup.map arch g = 1 from r, map_one, map_one]
  have t : Tendsto (fun h : GA j E => (h * corner i g.det)⁻¹ * g) (𝓝 (g / corner i g.det)) (𝓝 1) := 
    ((continuous_mul_const _).inv.mul_const g).tendsto' _ _ (show (g / _ * _)⁻¹ * g = 1 by rw [div_mul_cancel, inv_mul_cancel])
  obtain ⟨h, m, δ, e⟩ := mem_closure_iff_nhds.1 (mem_closure_rational (g := g / corner i g.det) (by rw [map_div, Volume.det_corner, div_self'])) _
    (t.eventually (eventually_principal ne))
  refine ⟨δ, _, m, ?_⟩
  rw [← finPart_eq, show finPart (global δ) = _ from e, map_mul, map_inv, map_mul, finPart_of_finite c, finPart_of_finite r, mul_inv_cancel_left]

theorem arch_det (r : compArch g = 1) : arch g.det.1 = 1 := (arch.map_det g.1).trans ((congrArg (·.1.det) r).trans det_one)

end Grand.Column
