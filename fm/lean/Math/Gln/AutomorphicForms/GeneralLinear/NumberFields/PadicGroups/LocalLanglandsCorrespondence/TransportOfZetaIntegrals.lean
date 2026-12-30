import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.TransportOfRepresentations

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open MeasureTheory GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Pairs
open GeneralLinearForms.RankinSelbergDefinitions (up lastRow₄)
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)

namespace CorrespondenceTransport
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {v : Pl K} {v' : Pl K'} {n m m' : ℕ} {e : kv v ≃+* kv v'}
variable {μ : Measure (kv v)} {μ' : Measure (kv v')} {ψ : AddChar (kv v) ℂ} {ψ' : AddChar (kv v') ℂ}

variable (e)
theorem extendByZero_comp_gl (W : GLv v' n → ℂ) (x : Mx n (kv v)) : ex0 (W ∘ gl e) x = ex0 W fun i k => e (x i k) := by
  by_cases a : IsUnit (of x)
  · obtain ⟨g, a⟩ := a
    obtain rfl : of.symm g.val = x := a
    exact (extendByZero_val ..).trans (extendByZero_val W (gl e g)).symm
  · rw [ex0, ex0, dite_eq_right a, dite_eq_right fun b => by exact a ((MulEquiv.isUnit_map (f := e.mapMatrix (m := Fin n))).1 b)]
theorem weyl_map (n m : ℕ) : (partialLongWeylElement (kv v) n m).map e = partialLongWeylElement (kv v') n m := Matrix.ext fun i k => by simp [partialLongWeylElement, apply_ite e]
theorem sharp_gl (m : ℕ) (W : GLv v' n → ℂ) : sharp m (W ∘ gl e) = sharp m W ∘ gl e := funext fun g =>
  (extendByZero_comp_gl ..).trans (congrArg (ex0 W) (show (partialLongWeylElement _ n 0 * g⁻¹.valᵀ * partialLongWeylElement _ n m).map e = _ by rw [Matrix.map_mul, Matrix.map_mul, weyl_map, weyl_map]; rfl))
theorem gl_up (le : m ≤ n) (g : GLv v m) : gl e (up le g) = up le (gl e g) := Units.ext (Matrix.ext fun i k => by simp [gl_val, up_apply, apply_dite e, apply_ite e])
theorem lastRow_gl (g : GLv v m) : lastRow₄ (gl e g) = fun i => e (lastRow₄ g i) := funext fun i => by simp [lastRow₄, RankinSelbergDefinitions.lastEntry, gl_val, ite_apply, apply_ite e]
def datum (d : Datum v' n m) : Datum v n m := ⟨d.W ∘ gl e, d.W' ∘ gl e, fun x => d.Φ fun i => e (x i)⟩
theorem left_datum (d : Datum v' n m) (le : m ≤ n) : (datum e d).left le = d.left le ∘ gl e := funext fun g => by simp only [Datum.left, datum, Function.comp, gl_up, lastRow_gl]

variable {e} (h : Match e)
include h
def Match.homeo : kv v ≃ₜ kv v' := ⟨e.toEquiv, h.continuous, h.symm.continuous⟩
theorem Match.data (𝒲 : Set (GLv v' n → ℂ)) (𝒲' : Set (GLv v' m → ℂ)) : rankinSelbergData ((· ∘ gl e) '' 𝒲) ((· ∘ gl e) '' 𝒲') = datum e '' rankinSelbergData 𝒲 𝒲' := by
  let f := Homeomorph.piCongrRight fun _ : Fin m => h.homeo
  ext ⟨_, _, Φ⟩
  constructor
  · rintro ⟨⟨W, a, rfl⟩, ⟨W', a', rfl⟩, b, c⟩
    exact ⟨⟨W, W', Φ ∘ f.symm⟩, ⟨a, a', b.comp_continuous f.symm.continuous, c.comp_homeomorph f.symm⟩, congrArg (Datum.mk _ _) (funext fun x => congrArg Φ (f.symm_apply_apply x))⟩
  · rintro ⟨d, ⟨a, a', b, c⟩, k⟩
    exact k ▸ ⟨⟨_, a, rfl⟩, ⟨_, a', rfl⟩, b.comp_continuous f.continuous, c.comp_homeomorph f⟩
theorem Match.qs : SatakeSystemBackground.qs v = SatakeSystemBackground.qs v' := funext fun s => by rw [SatakeSystemBackground.qs, h.q, SatakeSystemBackground.qs]
theorem Match.laurent : laurent v = laurent v' := by rw [GodementJacquetLocalFactors.laurent, h.qs, GodementJacquetLocalFactors.laurent]

theorem Match.standard (a : IsStandard μ' ψ') : ∃ μ ψ, IsStandard μ ψ ∧ MeasurePreserving e μ μ' ∧ ∀ x, ψ' (e x) = ψ x := by
  obtain ⟨b, δ, s⟩ := a
  obtain ⟨ϖ, u⟩ := exists_unif v
  have := s.haar
  have P : MeasurePreserving h.homeo.toMeasurableEquiv.symm μ' (μ'.map e.symm) := ⟨h.symm.continuous.measurable, rfl⟩
  have d : ‖(unit e.symm δ).val‖ = ‖δ.val‖ := h.symm.norm _
  refine ⟨μ'.map e.symm, ψ'.compAddMonoidHom e, ⟨fun x => (b _).trans (h.psi x), unit e.symm δ, e.symm.toAddEquiv.isAddHaarMeasure_map μ' h.symm.continuous h.continuous,
    ⟨ϖ, norm_unif_lt u⟩, fun x => s.norm _, fun y => ?_, fun c => ?_⟩, P.symm, fun _ => rfl⟩
  · rw [d, ← h.norm, ← s.ker, e.surjective.forall]; simp [h.norm]
  · rw [d, ← h.norm, ← P.measureReal_preimage (isClosed_le continuous_norm continuous_const).measurableSet.nullMeasurableSet]
    exact (congrArg _ (Set.ext fun x => by rw [Set.mem_ofPred_eq, ← h.symm.norm x]; rfl)).trans (s.ball (unit e c))

variable [SigmaFinite μ] [SigmaFinite μ'] (P : MeasurePreserving e μ μ') (ϖ : (kv v)ˣ)
include P
theorem Match.vec (m : ℕ) : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin m => h.homeo.toMeasurableEquiv) (WeightedShifting.vec μ m) (WeightedShifting.vec μ' m) := measurePreserving_pi _ _ fun _ => P
theorem Match.mat (n m : ℕ) : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin n => .piCongrRight fun _ : Fin m => h.homeo.toMeasurableEquiv) (muM μ n m) (muM μ' n m) :=
  measurePreserving_pi _ _ fun _ => measurePreserving_pi _ _ fun _ => P
theorem Match.right (a : ∀ x, ψ' (e x) = ψ x) (d : Datum v' n m) : (datum e d).right μ ψ = d.right μ' ψ' ∘ gl e := funext fun g => by
  simp only [Datum.right, datum, Function.comp_apply, sharp_gl, lastRow_gl, rowIntegral, hat, ← (h.vec P m).integral_comp', ← (h.mat P _ m).integral_comp', extendByZero_comp_gl, ← a, block,
    apply_dite e, apply_ite e, map_zero, map_one, dotProduct, map_sum, map_mul]
  rfl
theorem Match.cell (A : GLv v' m → ℂ) : cell μ ϖ (A ∘ gl e) = cell μ' (unit e ϖ) A := funext fun l => by
  have Q := h.mat P m m
  have S : {x : Mx m (kv v) | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1} = (fun x i k => e (x i k)) ⁻¹' {x : Mx m (kv v') | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1} := Set.ext fun x =>
    and_congr (by simp only [pi_norm_le_iff_of_nonneg zero_le_one, h.norm]) (by rw [← h.norm, e.map_det]; rfl)
  rw [Pairs.cell, Pairs.cell, h.q, setAverage_eq, setAverage_eq, ← Q.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _), Measure.real, Measure.real, ← Q.measure_preimage_equiv, S]
  congr 3
  exact funext fun x => .trans (congrArg (ex0 · x) (funext fun κ => congrArg A ((map_mul ..).trans (congrArg (· * _) (gl_diagPow e ϖ l))))) (extendByZero_comp_gl e (fun κ => A (_ * κ)) x)
theorem Match.ratio (n β) (A : GLv v' m → ℂ) (F) : IsRatio μ ϖ n β (A ∘ gl e) F ↔ IsRatio μ' (unit e ϖ) n β A F := by
  simp only [IsRatio, Converges, zeta, ← h.cell P, h.qs, h.laurent, show ∀ s, power n (A ∘ gl e) s = power n A s ∘ gl e from fun s => funext fun g => by simp only [power, Function.comp, h.norm_det]]
  rfl
theorem Match.factors (a : ∀ x, ψ' (e x) = ψ x) (le : m ≤ n) (π : Irr v' n) (σ : Irr v' m) {β ε}
    (F : HasFactors μ ψ ϖ le (Pairs.rankinSelbergData (whittakerModel (h.pull π).ρ ψ) (whittakerModel (h.pull σ).ρ ψ⁻¹)) β ε) :
    HasFactors μ' ψ' (unit e ϖ) le (Pairs.rankinSelbergData (whittakerModel π.ρ ψ') (whittakerModel σ.ρ ψ'⁻¹)) β ε := by
  rw [h.model a, h.model (ψ' := ψ'⁻¹) fun x => by rw [AddChar.inv_apply, ← map_neg, a, AddChar.inv_apply], h.data] at F
  obtain ⟨b, c, d⟩ := F
  simp only [Set.forall_mem_image, Set.exists_mem_image, left_datum, h.right P a, h.ratio P, h.laurent] at b c d
  exact ⟨b, c, d⟩
end CorrespondenceTransport

end GeneralLinearForms.LocalBijection
