import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.AdelicForm
import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.DefinitionProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.CuspFormTransport
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
def CenAt {𝕜 H : Type} [RCLike 𝕜] [Group H] (j : G2 𝕜 →* H) (φ : H → ℂ) : Prop :=
  (∀ z : 𝕜ˣ, ∃ c : ℂ, ∀ g, φ (g * j (diag z z)) = c * φ g) ∧ ∀ g, Continuous fun h => φ (g * j h)
def IsCuspOfIsCuspForm : Prop := SanDom → ∀ (F : Type) [Field F] [NumberField F] (φ : G F → ℂ), RamanujanSelbergGL2.IsCuspForm φ → φ ≠ 0 → IsCusp φ
def BH2 : Prop := Calc → ∀ (H : Type) [Group H] (j : G2 ℝ →* H) (φ : H → ℂ) (c : ℂ), CenAt j φ →
  (∀ k : G2 ℝ, k.val ∈ specialOrthogonalGroup (Fin 2) ℝ → ∀ g, φ (g * j k) = φ g) →
  (∀ g, RamanujanSelbergGL2.IsEigenH2 (fun z => φ (g * j (RamanujanSelbergGL2.point z.re z.im))) c) → ContDiffTwoAlong j φ ∧ ∀ g, casimir (lie j) φ g = c * φ g
def BH3 : Prop := Calc → ∀ (H : Type) [Group H] (j : G2 ℂ →* H) (φ : H → ℂ) (c : ℂ), CenAt j φ →
  (∀ k : G2 ℂ, k.val ∈ specialUnitaryGroup (Fin 2) ℂ → ∀ g, φ (g * j k) = φ g) →
  (∀ g, RamanujanSelbergGL2.IsEigenH3 (fun p => φ (g * j (RamanujanSelbergGL2.point ⟨p 0, p 1⟩ (p 2)))) c) →
  ContDiffTwoAlong j φ ∧ ∀ g, 2 * casimir (lieHol j) φ g + 2 * casimir (lieAnti j) φ g = c * φ g
def BEnd : Prop := IsoA → IsoB → IsoC → LocF → IsCuspOfIsCuspForm → SanDom → Calc → BH2 → BH3 → ∀ (K : Type) [Field K] [NumberField K],
  (RamA K → RamanujanSelbergGL2.RamanujanFor K ∧ RamanujanSelbergGL2.RamanujanUnramifiedFor K) ∧ (SelbergRealAdelic K → RamanujanSelbergGL2.SelbergRealFor K) ∧
  (SelbergComplexAdelic K → RamanujanSelbergGL2.SelbergComplexFor K)
def IsoD : Prop := IsoB → SanDom → ∀ (K : Type) [Field K] [NumberField K] (e : G K ≃ₜ* AdelicGLTwo₄ K) (φ : AdelicGLTwo₄ K → ℂ), IsE e → IsAdelicCuspFormGLTwo φ →
  IsCusp fun g => φ (e g)
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open AdelicSymplecticBasics (Pl Fv)
namespace LocalEmbeddingComparison
variable {K : Type} [Field K] [NumberField K]
theorem atFin_eq (v : Pl K) (k) : RamanujanSelbergGL2.atFin v k = jFin v k := Units.ext (Matrix.ext fun _ _ => rfl)
theorem atReal_eq {w : InfinitePlace K} (hw : w.IsReal) (k) :
    RamanujanSelbergGL2.atReal hw k = jInf w (ringEquivRealOfIsReal hw) k := Units.ext (Matrix.ext fun _ _ => rfl)
theorem atComplex_eq {w : InfinitePlace K} (hw : w.IsComplex) (k) :
    RamanujanSelbergGL2.atComplex hw k = jInf w (ringEquivComplexOfIsComplex hw) k := Units.ext (Matrix.ext fun _ _ => rfl)
theorem unip_eq {A : Type} [CommRing A] (x : A) : RamanujanSelbergGL2.unip x = n x := rfl
theorem diag_eq {A : Type} [CommRing A] (a d : Aˣ) : RamanujanSelbergGL2.diag a d = diag a d := rfl
theorem fin_incl (v : Pl K) (k) :
    RamanujanSelbergGL2.incl (RamanujanSelbergGL2.sFinite K) (GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles₄ K)) (jFin v k)) = jFin v k := by
  refine Units.ext (Matrix.ext fun i j => Prod.ext ?_ ?_)
  · show ((1 : M2 (Ad K)) i j).1 + 0 = ((1 : M2 (Ad K)) i j).1 + 0
    rfl
  · show ((1 : M2 (Ad K)) i j).2 + (((1 : M2 (Ad K)) i j).2 + _ - (1 : M2 (FiniteAdeles₄ K)) i j) = ((1 : M2 (Ad K)) i j).2 + _
    have h1 : ((1 : M2 (Ad K)) i j).2 = (1 : M2 (FiniteAdeles₄ K)) i j := by by_cases h : i = j <;> simp [one_apply, h] <;> rfl
    rw [h1]
    ring
theorem open_stab {e : G K ≃ₜ* AdelicGLTwo₄ K} (he : IsE e) (v : Pl K) (hj : ∀ k, e (jFin v k) = finitePlaceEmbeddingGL v k) {φ : G K → ℂ}
    (U : OpenSubgroup (GL (Fin 2) (FiniteAdeles₄ K))) (hU : ∀ u ∈ U, ∀ g, φ (g * RamanujanSelbergGL2.incl (RamanujanSelbergGL2.sFinite K) u) = φ g) :
    IsOpen {k | ∀ g, φ (e.symm (g * finitePlaceEmbeddingGL v k)) = φ (e.symm g)} := by
  have key : ∀ k g, φ (e.symm (g * finitePlaceEmbeddingGL v k)) = φ (e.symm g * jFin v k) := fun k g => by
    rw [map_mul, ← hj k, e.symm_apply_apply]
  let S : Subgroup (GL (Fin 2) (Fv K v)) :=
    { carrier := {k | ∀ g, φ (g * jFin v k) = φ g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        have := ha (g * jFin v a⁻¹)
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        exact this.symm }
  have hS : {k | ∀ g, φ (e.symm (g * finitePlaceEmbeddingGL v k)) = φ (e.symm g)} = (S : Set _) := Set.ext fun k => by
    simp only [key]
    exact ⟨fun h g => by simpa using h (e g), fun h g => h _⟩
  rw [hS]
  refine S.isOpen_of_mem_nhds (g := 1) ?_
  have c : Continuous fun k : GL (Fin 2) (Fv K v) => (finitePlaceEmbeddingGL v k).2 := continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v)
  refine Filter.mem_of_superset ((U.isOpen.preimage c).mem_nhds (by simp)) fun k hk g => ?_
  have h2 : (finitePlaceEmbeddingGL v k).2 = GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles₄ K)) (jFin v k) := by
    rw [← hj k]; exact (he _).2.2
  have : φ (g * RamanujanSelbergGL2.incl (RamanujanSelbergGL2.sFinite K) (finitePlaceEmbeddingGL v k).2) = φ g := hU _ hk g
  rwa [h2, fin_incl] at this
theorem diag_sc {A : Type} [CommRing A] (a : Aˣ) : diag a a = GeneralLinearGroup.scalar (Fin 2) a :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [diag])
theorem sc_R (w : RP K) (z : ℝˣ) : jR w (diag z z) = scA (((Pi.mulSingle w z, 1), 1) : IdeleGroup₃ K) := by
  refine Prod.ext (Prod.ext (funext fun u => ?_) (funext fun u => (map_one _).symm)) (map_one _).symm
  show Pi.mulSingle (M := fun _ : RP K => GL (Fin 2) ℝ) w (diag z z) u =
    GeneralLinearGroup.scalar (Fin 2) (Pi.mulSingle (M := fun _ : RP K => ℝˣ) w z u)
  by_cases h : u = w
  · subst h; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, diag_sc]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, map_one]
theorem sc_C (w : CP K) (z : ℂˣ) : jC w (diag z z) = scA (((1, Pi.mulSingle w z), 1) : IdeleGroup₃ K) := by
  refine Prod.ext (Prod.ext (funext fun u => (map_one _).symm) (funext fun u => ?_)) (map_one _).symm
  show Pi.mulSingle (M := fun _ : CP K => GL (Fin 2) ℂ) w (diag z z) u =
    GeneralLinearGroup.scalar (Fin 2) (Pi.mulSingle (M := fun _ : CP K => ℂˣ) w z u)
  by_cases h : u = w
  · subst h; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, diag_sc]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, map_one]
theorem cen_R {ψ : AdelicGLTwo₄ K → ℂ} (h : IsAdelicCuspFormGLTwo ψ) (w : RP K) : CenAt (jR w) ψ :=
  ⟨fun z => by
    obtain ⟨c, hc⟩ := h.cen ((Pi.mulSingle w z, 1), 1)
    exact ⟨c, fun g => by rw [sc_R, ← AutomorphicRepresentationsGL.adelicScalar_comm, hc]⟩,
   fun g => h.cont.comp (continuous_const.mul (LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w))⟩
theorem cen_C {ψ : AdelicGLTwo₄ K → ℂ} (h : IsAdelicCuspFormGLTwo ψ) (w : CP K) : CenAt (jC w) ψ :=
  ⟨fun z => by
    obtain ⟨c, hc⟩ := h.cen ((1, Pi.mulSingle w z), 1)
    exact ⟨c, fun g => by rw [sc_C, ← AutomorphicRepresentationsGL.adelicScalar_comm, hc]⟩,
   fun g => h.cont.comp (continuous_const.mul (LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w))⟩
theorem rot_mem (θ : ℝ) : (ex !![(0 : ℝ), 1; -1, 0] θ).val ∈ specialOrthogonalGroup (Fin 2) ℝ := by
  have h : (ex !![(0 : ℝ), 1; -1, 0] θ).val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := AutomorphicRepresentationsGL.CM.exp_W θ
  have c := Real.sin_sq_add_cos_sq θ
  rw [h, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> nlinarith
  · simp [det_fin_two]; nlinarith
theorem reps {v : Pl K} {ϖ : (Fv K v)ˣ} {B : Finset (Fv K v)} (hD : RamanujanSelbergGL2.IsLocalDatum v ϖ B)
    (hx : ∀ x : Fv K v, (‖x‖ ≤ 1 ↔ x ∈ v.adicCompletionIntegers K) ∧ (‖x‖ < 1 ↔ Valued.v x < 1)) :
    Reps (Subtype.val : B → Fv K v) :=
  ⟨fun i => (hx i).1.2 (hD.mem i i.2), fun x h => by
    obtain ⟨b, ⟨hb, hv⟩, hu⟩ := hD.rep x ((hx x).1.1 h)
    exact ⟨⟨b, hb⟩, (hx _).2.2 hv, fun i hi => Subtype.ext (hu i ⟨i.2, (hx _).2.1 hi⟩)⟩⟩
end LocalEmbeddingComparison
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace AdeleQuotientUnipotent
variable {F : Type} [Field F] [NumberField F]
abbrev Prn (F : Type) [Field F] [NumberField F] : AddSubgroup (Ad F) := AdeleRing.principalSubgroup (𝓞 F) F
abbrev AdeleQuotientPrincipal (F : Type) [Field F] [NumberField F] := Ad F ⧸ Prn F
instance : Countable (Prn F) := by
  have : Countable F := inferInstance
  exact (Set.countable_range (algebraMap F (Ad F))).to_subtype
instance : BorelSpace (Ad F) := ⟨rfl⟩
theorem n_cont : Continuous (n : Ad F → G F) := by
  refine SymplecticTransfer.cont_gl ?_ ?_ <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [n] <;> fun_prop
theorem n_alg (c : F) (x : Ad F) : (n (algebraMap F (Ad F) c + x) : G F) =
    GeneralLinearGroup.map (algebraMap F (Ad F)) (n c) * n x := Units.ext (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [n, add_comm, Matrix.mul_apply, Fin.sum_univ_two])
theorem inv_meas (μ : Measure (Ad F)) [μ.IsAddHaarMeasure] (D : Set (Ad F))
    (hD : IsAddFundamentalDomain (Prn F) D μ) (S : Set (AdeleQuotientPrincipal F))
    (hA : MeasurableSet (QuotientAddGroup.mk ⁻¹' S : Set (Ad F))) (x₀ : Ad F) :
    μ (QuotientAddGroup.mk ⁻¹' ((fun y => (x₀ : AdeleQuotientPrincipal F) + y) ⁻¹' S) ∩ D) =
      μ (QuotientAddGroup.mk ⁻¹' S ∩ D) := by
  have h1 : QuotientAddGroup.mk ⁻¹' ((fun y => (x₀ : AdeleQuotientPrincipal F) + y) ⁻¹' S) ∩ D =
      (fun y => x₀ + y) ⁻¹' (QuotientAddGroup.mk ⁻¹' S ∩ (x₀ +ᵥ D)) := by
    ext y
    simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  rw [h1, measure_preimage_add]
  refine (hD.vadd_of_comm x₀).measure_set_eq hD hA fun γ => ?_
  ext y
  have : ((γ +ᵥ y : Ad F) : AdeleQuotientPrincipal F) = y := by
    refine (QuotientAddGroup.eq.2 ?_).symm
    simp [AddSubgroup.vadd_def]
  simp only [Set.mem_preimage, this]
end AdeleQuotientUnipotent
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace AdeleQuotientUnipotent
open AutomorphicRepresentationsGL hiding IsCusp
def rot (p q : ℝ) (h : p ^ 2 + q ^ 2 = 1) : G2 ℝ :=
  ⟨!![p, -q; q, p], !![p, q; -q, p], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith⟩
theorem rot_mem (p q : ℝ) (h : p ^ 2 + q ^ 2 = 1) : (rot p q h).val ∈ specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
  · simp [rot, det_fin_two]; nlinarith
theorem sq_add_sq_pos_of_det_pos {a b c d : ℝ} (hD : 0 < a * d - b * c) : 0 < c ^ 2 + d ^ 2 := by
  by_contra h
  have h1 : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
  have h2 : d = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
  simp [h1, h2] at hD
theorem dec (h : G2 ℝ) {a b c d : ℝ} (hv : h.val = !![a, b; c, d]) (hD : 0 < a * d - b * c) (z : ℝˣ)
    (hz : z.val = √(a * d - b * c)) :
    ∃ k : G2 ℝ, k.val ∈ specialOrthogonalGroup (Fin 2) ℝ ∧
      h = diag z z * RamanujanSelbergGL2.point ((a * c + b * d) / (c ^ 2 + d ^ 2)) ((a * d - b * c) / (c ^ 2 + d ^ 2)) * k := by
  have hcd := sq_add_sq_pos_of_det_pos hD
  obtain ⟨m, hm, hm2⟩ : ∃ m : ℝ, 0 < m ∧ m ^ 2 = c ^ 2 + d ^ 2 := ⟨√(c ^ 2 + d ^ 2), by positivity, Real.sq_sqrt hcd.le⟩
  have hz0 : 0 < z.val := by rw [hz]; positivity
  have hz2 : z.val ^ 2 = a * d - b * c := by rw [hz]; exact Real.sq_sqrt hD.le
  have hy : √((a * d - b * c) / (c ^ 2 + d ^ 2)) = z.val / m := by
    rw [Real.sqrt_div hD.le, ← hm2, Real.sqrt_sq hm.le, hz]
  have hr : (d / m) ^ 2 + (c / m) ^ 2 = 1 := by field_simp; linarith
  refine ⟨rot (d / m) (c / m) hr, rot_mem _ _ _, Units.ext ?_⟩
  rw [Units.val_mul, Units.val_mul, RamanujanSelbergGL2.point_val _ (div_pos hD hcd), hv]
  simp only [hy]
  have hzn : (z : ℝ) ≠ 0 := hz0.ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, diag, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← hm2]; field_simp; linear_combination a * hm2 - d * hz2
  · rw [← hm2]; field_simp; linear_combination b * hm2 + c * hz2
  · field_simp
  · field_simp
theorem ex_add (X : M2 ℝ) (s t : ℝ) : ex X (s + t) = ex X s * ex X t := AutomorphicRepresentationsGL.CM.expG_add X s t
theorem ex_zero (X : M2 ℝ) : ex X 0 = 1 := AutomorphicRepresentationsGL.CM.expG_zero X
theorem ex_E (t : ℝ) : (ex (!![0, 1; 0, 0] : M2 ℝ) t).val = !![1, t; 0, 1] := AutomorphicRepresentationsGL.CM.exp_N t
theorem ex_F (t : ℝ) : (ex (!![0, 0; 1, 0] : M2 ℝ) t).val = !![1, 0; t, 1] := by
  refine AutomorphicRepresentationsGL.CM.exp_eq (γ := fun t => !![1, 0; t, 1]) (by simp [one_fin_two]) (fun s a b => ?_) t
  fin_cases a <;> fin_cases b <;> simp [hasDerivAt_const, hasDerivAt_id']
theorem ex_H (t : ℝ) : (ex (!![1, 0; 0, -1] : M2 ℝ) t).val = !![Real.exp t, 0; 0, Real.exp (-t)] := by
  have := AutomorphicRepresentationsGL.CM.exp_D 1 (-1) t
  simp only [mul_one, mul_neg] at this
  exact this
variable {H : Type} [Group H] (j : G2 ℝ →* H) (φ : H → ℂ)
theorem phi_dec (hK : ∀ k : G2 ℝ, k.val ∈ specialOrthogonalGroup (Fin 2) ℝ → ∀ g, φ (g * j k) = φ g)
    (h : G2 ℝ) {a b c d : ℝ} (hv : h.val = !![a, b; c, d]) (hD : 0 < a * d - b * c) (z : ℝˣ)
    (hz : z.val = √(a * d - b * c)) (g : H) :
    φ (g * j h) = φ (g * j (RamanujanSelbergGL2.point ((a * c + b * d) / (c ^ 2 + d ^ 2)) ((a * d - b * c) / (c ^ 2 + d ^ 2))) * j (diag z z)) := by
  obtain ⟨k, hk, e⟩ := dec h hv hD z hz
  have hc : diag z z * RamanujanSelbergGL2.point ((a * c + b * d) / (c ^ 2 + d ^ 2)) ((a * d - b * c) / (c ^ 2 + d ^ 2)) =
      RamanujanSelbergGL2.point ((a * c + b * d) / (c ^ 2 + d ^ 2)) ((a * d - b * c) / (c ^ 2 + d ^ 2)) * diag z z := Units.ext (by
    rw [Units.val_mul, Units.val_mul, RamanujanSelbergGL2.point_val _ (div_pos hD (sq_add_sq_pos_of_det_pos hD))]
    ext i l; fin_cases i <;> fin_cases l <;> simp [diag, Matrix.mul_apply, Fin.sum_univ_two, mul_comm])
  rw [e, hc, map_mul, ← mul_assoc, hK k hk, map_mul, mul_assoc]
theorem phi_one (hK : ∀ k : G2 ℝ, k.val ∈ specialOrthogonalGroup (Fin 2) ℝ → ∀ g, φ (g * j k) = φ g)
    (h : G2 ℝ) {a b c d : ℝ} (hv : h.val = !![a, b; c, d]) (hD : a * d - b * c = 1) (g : H) :
    φ (g * j h) = φ (g * j (RamanujanSelbergGL2.point ((a * c + b * d) / (c ^ 2 + d ^ 2)) (1 / (c ^ 2 + d ^ 2)))) := by
  have := phi_dec j φ hK h hv (by rw [hD]; exact one_pos) 1 (by simp [hD]) g
  rw [hD] at this
  have e : (diag 1 1 : G2 ℝ) = 1 := Units.ext (by ext i l; fin_cases i <;> fin_cases l <;> simp [diag])
  rw [this, e, map_one, mul_one]
end AdeleQuotientUnipotent
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Laplacian
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace AdeleQuotientUnipotent
open AutomorphicRepresentationsGL hiding IsCusp
theorem sec0 {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {γ γ' : ℝ → ℂ} {a : ℂ}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (h2 : HasDerivAt γ' a 0) (hm : ∀ t, γ t ∈ U) :
    (∀ t, HasDerivAt (fun t => f (γ t)) (fderiv ℝ f (γ t) (γ' t)) t) ∧
    HasDerivAt (fun t => fderiv ℝ f (γ t) (γ' t))
      (fderiv ℝ (fderiv ℝ f) (γ 0) (γ' 0) (γ' 0) + fderiv ℝ f (γ 0) a) 0 := by
  have hd : ∀ t, HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) := fun t =>
    ((hf.contDiffAt (hU.mem_nhds (hm t))).differentiableAt (by simp)).hasFDerivAt
  refine ⟨fun t => (hd t).comp_hasDerivAt t (hγ t), ?_⟩
  have hf' : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hd2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (γ 0)) (γ 0) :=
    ((hf'.contDiffAt (hU.mem_nhds (hm 0))).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasDerivAt (fun t => fderiv ℝ f (γ t)) (fderiv ℝ (fderiv ℝ f) (γ 0) (γ' 0)) 0 :=
    hd2.comp_hasDerivAt 0 (hγ 0)
  exact h3.clm_apply h2
theorem cv {a b : ℝ → ℝ} {a' b' t : ℝ} (h1 : HasDerivAt a a' t) (h2 : HasDerivAt b b' t) :
    HasDerivAt (fun t : ℝ => (a t + b t * I : ℂ)) (a' + b' * I) t :=
  h1.ofReal_comp.add (h2.ofReal_comp.mul_const I)
theorem sec {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {u v u' v' : ℝ → ℝ} {p q : ℝ}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hv : ∀ t, HasDerivAt v (v' t) t) (hu2 : HasDerivAt u' p 0)
    (hv2 : HasDerivAt v' q 0) (hm : ∀ t : ℝ, (u t + v t * I : ℂ) ∈ U) :
    (∀ t, HasDerivAt (fun t : ℝ => f (u t + v t * I)) (fderiv ℝ f (u t + v t * I) (u' t + v' t * I)) t) ∧
    HasDerivAt (fun t : ℝ => fderiv ℝ f (u t + v t * I) (u' t + v' t * I))
      (fderiv ℝ (fderiv ℝ f) (u 0 + v 0 * I) (u' 0 + v' 0 * I) (u' 0 + v' 0 * I) +
        fderiv ℝ f (u 0 + v 0 * I) (p + q * I)) 0 :=
  sec0 hU hf (γ := fun t => u t + v t * I) (γ' := fun t => u' t + v' t * I) (fun t => cv (hu t) (hv t)) (cv hu2 hv2) hm
variable {H : Type} [Group H] (j : G2 ℝ →* H) (φ : H → ℂ)
theorem lie2 (f : H → ℂ → ℂ) (hf : ∀ g, ContDiffOn ℝ 2 (f g) {z | 0 < z.im}) (X : M2 ℝ) {u v u' v' : ℝ → ℝ} {p q : ℝ}
    (hφ : ∀ g t, φ (g * j (ex X t)) = f g (u t + v t * I)) (hu : ∀ t, HasDerivAt u (u' t) t)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hu2 : HasDerivAt u' p 0) (hv2 : HasDerivAt v' q 0)
    (hpos : ∀ t, 0 < v t) (h0 : u 0 = 0) (h1 : v 0 = 1) (w r : ℂ) (hw : (u' 0 + v' 0 * I : ℂ) = w)
    (hr : (p + q * I : ℂ) = r) :
    (∀ g, lie j X φ g = fderiv ℝ (f g) I w) ∧
    ∀ g, lie j X (lie j X φ) g = fderiv ℝ (fderiv ℝ (f g)) I w w + fderiv ℝ (f g) I r := by
  have S := fun g => sec (isOpen_lt continuous_const Complex.continuous_im) (hf g) hu hv hu2 hv2
    (fun t => by simpa using hpos t)
  have hI : (u 0 + v 0 * I : ℂ) = I := by simp [h0, h1]
  have A : ∀ g t, lie j X φ (g * j (ex X t)) = fderiv ℝ (f g) (u t + v t * I) (u' t + v' t * I) := by
    intro g t
    have e : (fun r => φ (g * j (ex X t) * j (ex X r))) = fun r : ℝ => f g (u (t + r) + v (t + r) * I) :=
      funext fun r => by rw [mul_assoc, ← map_mul, ← ex_add, hφ]
    show deriv (fun r => φ (g * j (ex X t) * j (ex X r))) 0 = _
    rw [e]
    exact (HasDerivAt.comp_const_add (f := fun t : ℝ => f g (u t + v t * I)) t 0 (by simpa using (S g).1 t)).deriv
  constructor
  · intro g
    have := A g 0
    simp only [ex_zero, map_one, mul_one, hI, hw] at this
    exact this
  · intro g
    show deriv (fun t => lie j X φ (g * j (ex X t))) 0 = _
    simp only [A]
    rw [(S g).2.deriv, hI, hw, hr]
end AdeleQuotientUnipotent
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Laplacian
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace AdeleQuotientUnipotent
open AutomorphicRepresentationsGL hiding IsCusp
theorem q_ne (t : ℝ) : t ^ 2 + 1 ≠ 0 := by positivity
theorem d1 (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 + 1) (2 * t) t := by
  simpa using (hasDerivAt_pow 2 t).add_const 1
theorem d2 (t : ℝ) : HasDerivAt (fun t : ℝ => (t ^ 2 + 1) ^ 2) (2 * (t ^ 2 + 1) * (2 * t)) t := by
  simpa using (d1 t).fun_pow 2
theorem uF (t : ℝ) : HasDerivAt (fun t : ℝ => t / (t ^ 2 + 1)) ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2) t :=
  ((hasDerivAt_id' t).fun_div (d1 t) (q_ne t)).congr_deriv (by ring)
theorem vF (t : ℝ) : HasDerivAt (fun t : ℝ => 1 / (t ^ 2 + 1)) (-2 * t / (t ^ 2 + 1) ^ 2) t :=
  ((hasDerivAt_const t (1 : ℝ)).fun_div (d1 t) (q_ne t)).congr_deriv (by ring)
theorem uF2 : HasDerivAt (fun t : ℝ => (1 - t ^ 2) / (t ^ 2 + 1) ^ 2) 0 0 :=
  (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_pow 2 (0 : ℝ))).fun_div (d2 0) (by norm_num)).congr_deriv
    (by norm_num)
theorem vF2 : HasDerivAt (fun t : ℝ => -2 * t / (t ^ 2 + 1) ^ 2) (-2) 0 :=
  (((hasDerivAt_id' (0 : ℝ)).const_mul (-2 : ℝ)).fun_div (d2 0) (by norm_num)).congr_deriv (by norm_num)
theorem vH (t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (2 * Real.exp (2 * t)) t :=
  (((hasDerivAt_id' t).const_mul (2 : ℝ)).exp).congr_deriv (by ring)
theorem vH2 : HasDerivAt (fun t : ℝ => 2 * Real.exp (2 * t)) 4 0 :=
  ((vH 0).const_mul (2 : ℝ)).congr_deriv (by norm_num)
theorem re_mk (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).re = a := by simp
theorem im_mk (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).im = b := by simp
theorem comb (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (D : ℂ →L[ℝ] ℂ) :
    B (((2 : ℝ) : ℂ) * I) (((2 : ℝ) : ℂ) * I) = 4 * B I I ∧ D (((4 : ℝ) : ℂ) * I) = 4 * D I ∧
      D (((-2 : ℝ) : ℂ) * I) = -2 * D I := by
  have e (r : ℝ) (z : ℂ) : ((r : ℂ) * z) = r • z := (Complex.real_smul).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [e, map_smul, map_smul, _root_.smul_apply, smul_smul, Complex.real_smul]; norm_num
  · rw [e, map_smul, Complex.real_smul]; norm_num
  · rw [e, map_smul, Complex.real_smul]; norm_num
theorem point_one : (RamanujanSelbergGL2.point (0 : ℝ) 1 : G2 ℝ) = 1 := Units.ext (by
  rw [RamanujanSelbergGL2.point_val _ one_pos]; ext i l; fin_cases i <;> fin_cases l <;> simp)
variable {H : Type} [Group H] (j : G2 ℝ →* H) (φ : H → ℂ)
theorem casimir_eq_of_laplace_eigen (c : ℂ) (hK : ∀ k : G2 ℝ, k.val ∈ specialOrthogonalGroup (Fin 2) ℝ → ∀ g, φ (g * j k) = φ g)
    (hE : ∀ g, RamanujanSelbergGL2.IsEigenH2 (fun z => φ (g * j (RamanujanSelbergGL2.point z.re z.im))) c) (g : H) :
    casimir (lie j) φ g = c * φ g := by
  set f : H → ℂ → ℂ := fun g z => φ (g * j (RamanujanSelbergGL2.point z.re z.im)) with hfd
  have hf : ∀ g, ContDiffOn ℝ 2 (f g) {z | 0 < z.im} := fun g => (hE g).1
  obtain ⟨E1, E2⟩ := lie2 j φ f hf !![0, 1; 0, 0] (u := fun t => t) (v := fun _ => 1) (u' := fun _ => 1)
    (v' := fun _ => 0) (p := 0) (q := 0)
    (fun g t => by rw [phi_one j φ hK _ (ex_E t) (by ring)]; simp [hfd])
    (fun t => hasDerivAt_id' t) (fun t => hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    (fun _ => one_pos) rfl rfl 1 0 (by simp) (by simp)
  obtain ⟨F1, F2⟩ := lie2 j φ f hf !![0, 0; 1, 0] (u := fun t => t / (t ^ 2 + 1)) (v := fun t => 1 / (t ^ 2 + 1))
    (u' := fun t => (1 - t ^ 2) / (t ^ 2 + 1) ^ 2) (v' := fun t => -2 * t / (t ^ 2 + 1) ^ 2) (p := 0) (q := -2)
    (fun g t => by
      rw [phi_one j φ hK _ (ex_F t) (by ring)]
      simp only [hfd, re_mk, im_mk, one_mul, zero_mul, add_zero, one_pow])
    uF vF uF2 vF2 (fun t => by positivity) (by simp) (by simp) 1 (((-2 : ℝ) : ℂ) * I) (by simp) (by simp)
  obtain ⟨H1, H2⟩ := lie2 j φ f hf !![1, 0; 0, -1] (u := fun _ => 0) (v := fun t => Real.exp (2 * t))
    (u' := fun _ => 0) (v' := fun t => 2 * Real.exp (2 * t)) (p := 0) (q := 4)
    (fun g t => by
      have e : 1 / ((0 : ℝ) ^ 2 + Real.exp (-t) ^ 2) = Real.exp (2 * t) := by
        rw [zero_pow two_ne_zero, zero_add, one_div, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
      rw [phi_one j φ hK _ (ex_H t) (by rw [← Real.exp_add]; simp), e]
      simp only [hfd, re_mk, im_mk, mul_zero, zero_mul, add_zero, zero_div])
    (fun t => hasDerivAt_const _ _) vH (hasDerivAt_const _ _) vH2
    (fun t => Real.exp_pos _) rfl (by simp) (((2 : ℝ) : ℂ) * I) (((4 : ℝ) : ℂ) * I) (by simp) (by simp)
  have eFE : lie j (!![0, 0; 1, 0] : M2 ℝ) φ = lie j !![0, 1; 0, 0] φ := funext fun g => by rw [E1, F1]
  rw [eFE] at F2
  have hL := (hE g).2 I (by simp)
  change -(I.im : ℂ) ^ 2 * (Δ (f g)) I = c * f g I at hL
  have hf1 : f g I = φ g := by simp [hfd, point_one]
  rw [hf1, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at hL
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, I_im] at hL
  obtain ⟨c1, c2, c3⟩ := comb (fderiv ℝ (fderiv ℝ (f g)) I) (fderiv ℝ (f g) I)
  simp only [casimir]
  rw [eFE, H2, E2, F2, c1, c2, c3, map_zero]
  push_cast at hL ⊢
  linear_combination hL
end AdeleQuotientUnipotent
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace AdeleQuotientUnipotent
open AutomorphicRepresentationsGL hiding IsCusp
abbrev M4 := Fin 2 → Fin 2 → ℝ
def RealMatrixDet (x : M4) : ℝ := x 0 0 * x 1 1 - x 0 1 * x 1 0
def MoebiusImageOfI (x : M4) : ℂ := (((x 0 0 * x 1 0 + x 0 1 * x 1 1) / (x 1 0 ^ 2 + x 1 1 ^ 2) : ℝ) : ℂ) +
  ((RealMatrixDet x / (x 1 0 ^ 2 + x 1 1 ^ 2) : ℝ) : ℂ) * I
def DetPowerLift (f : ℂ → ℂ) (s : ℂ) (x : M4) : ℂ := exp (s * ((Real.log (RealMatrixDet x) / 2 : ℝ) : ℂ)) * f (MoebiusImageOfI x)
def NegFirstRow (x : M4) : M4 := fun i k => (if i = 0 then (-1 : ℝ) else 1) * x i k
theorem ent (a b : Fin 2) : ContDiff ℝ 2 fun x : M4 => x a b :=
  contDiff_apply_apply ℝ ℝ a b
theorem contDiff_detFunction : ContDiff ℝ 2 RealMatrixDet := ((ent 0 0).mul (ent 1 1)).sub ((ent 0 1).mul (ent 1 0))
theorem contDiff_auxRealFunction : ContDiff ℝ 2 NegFirstRow :=
  contDiff_pi.2 fun i => contDiff_pi.2 fun k => contDiff_const.mul (ent i k)
theorem Dt_Rf_eq_neg (x : M4) : RealMatrixDet (NegFirstRow x) = -RealMatrixDet x := by simp [RealMatrixDet, NegFirstRow]; ring
theorem contDiff_two_bottomRow_sq_sum : ContDiff ℝ 2 fun x : M4 => x 1 0 ^ 2 + x 1 1 ^ 2 := ((ent 1 0).pow 2).add ((ent 1 1).pow 2)
theorem open_pos : IsOpen {x : M4 | 0 < RealMatrixDet x} := isOpen_lt continuous_const contDiff_detFunction.continuous
theorem open_neg : IsOpen {x : M4 | RealMatrixDet x < 0} := isOpen_lt contDiff_detFunction.continuous continuous_const
theorem contDiffOn_of_det_pos : ContDiffOn ℝ 2 MoebiusImageOfI {x | 0 < RealMatrixDet x} := by
  have hq : ∀ x ∈ {x : M4 | 0 < RealMatrixDet x}, x 1 0 ^ 2 + x 1 1 ^ 2 ≠ 0 := fun x hx => (sq_add_sq_pos_of_det_pos hx).ne'
  have h1 : ContDiffOn ℝ 2 (fun x : M4 => (x 0 0 * x 1 0 + x 0 1 * x 1 1) / (x 1 0 ^ 2 + x 1 1 ^ 2)) {x | 0 < RealMatrixDet x} :=
    (((ent 0 0).mul (ent 1 0)).add ((ent 0 1).mul (ent 1 1))).contDiffOn.div contDiff_two_bottomRow_sq_sum.contDiffOn hq
  have h2 : ContDiffOn ℝ 2 (fun x : M4 => RealMatrixDet x / (x 1 0 ^ 2 + x 1 1 ^ 2)) {x | 0 < RealMatrixDet x} :=
    contDiff_detFunction.contDiffOn.div contDiff_two_bottomRow_sq_sum.contDiffOn hq
  exact (ofRealCLM.contDiff.comp_contDiffOn h1).add
    ((ofRealCLM.contDiff.comp_contDiffOn h2).mul contDiffOn_const)
theorem contDiffOn_two_Fp {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f {z | 0 < z.im}) (s : ℂ) :
    ContDiffOn ℝ 2 (DetPowerLift f s) {x | 0 < RealMatrixDet x} := by
  have h1 : ContDiffOn ℝ 2 (fun x : M4 => Real.log (RealMatrixDet x) / 2) {x | 0 < RealMatrixDet x} :=
    (contDiff_detFunction.contDiffOn.log fun x hx => ne_of_gt hx).div_const 2
  have h2 : ContDiffOn ℝ 2 (fun x : M4 => f (MoebiusImageOfI x)) {x | 0 < RealMatrixDet x} :=
    hf.comp contDiffOn_of_det_pos fun x hx => by
      have : 0 < RealMatrixDet x / (x 1 0 ^ 2 + x 1 1 ^ 2) := div_pos hx (sq_add_sq_pos_of_det_pos hx)
      show 0 < (MoebiusImageOfI x).im
      rw [MoebiusImageOfI, im_mk]; exact this
  exact (contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn h1)).cexp.mul h2
variable {H : Type} [Group H] (j : G2 ℝ →* H) (φ : H → ℂ)
theorem phi_pos (hK : ∀ k : G2 ℝ, k.val ∈ specialOrthogonalGroup (Fin 2) ℝ → ∀ g, φ (g * j k) = φ g) (s : ℂ)
    (hc : ∀ z : ℝˣ, 0 < z.val → ∀ g, φ (g * j (diag z z)) = exp (s * (Real.log z.val : ℝ)) * φ g)
    (g : H) (h : G2 ℝ) (hD : 0 < RealMatrixDet h.val) :
    φ (g * j h) = DetPowerLift (fun z => φ (g * j (RamanujanSelbergGL2.point z.re z.im))) s h.val := by
  have hs : √(RealMatrixDet h.val) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  have hD' : 0 < h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0 := hD
  rw [phi_dec j φ hK h (Matrix.eta_fin_two h.val) hD' (Units.mk0 _ hs) rfl g, hc _ (Real.sqrt_pos.2 hD)]
  simp only [DetPowerLift, MoebiusImageOfI, re_mk, im_mk, Units.val_mk0, Real.log_sqrt hD.le]
  rfl
theorem Sm2_of_isEigenH2 (hK : ∀ k : G2 ℝ, k.val ∈ specialOrthogonalGroup (Fin 2) ℝ → ∀ g, φ (g * j k) = φ g) (s : ℂ)
    (hc : ∀ z : ℝˣ, 0 < z.val → ∀ g, φ (g * j (diag z z)) = exp (s * (Real.log z.val : ℝ)) * φ g)
    (c : ℂ) (hE : ∀ g, RamanujanSelbergGL2.IsEigenH2 (fun z => φ (g * j (RamanujanSelbergGL2.point z.re z.im))) c) (g : H) :
    Sm2 fun h => φ (g * j h) := by
  set rr : G2 ℝ := diag (-1) 1 with hrr
  have hr2 : rr * rr = 1 := Units.ext (by ext i l; fin_cases i <;> fin_cases l <;> simp [hrr, diag])
  have hrv : ∀ h : G2 ℝ, (rr * h).val = NegFirstRow h.val := fun h => by
    ext i l; fin_cases i <;> fin_cases l <;> simp [hrr, diag, NegFirstRow, Matrix.mul_apply, Fin.sum_univ_two]
  have c1 := contDiffOn_two_Fp (hE g).1 s
  have c2 := (contDiffOn_two_Fp (hE (g * j rr)).1 s)
  refine ⟨fun x => if 0 < RealMatrixDet x then DetPowerLift (fun z => φ (g * j (RamanujanSelbergGL2.point z.re z.im))) s x
    else DetPowerLift (fun z => φ (g * j rr * j (RamanujanSelbergGL2.point z.re z.im))) s (NegFirstRow x), ?_, fun h => ?_⟩
  · intro x hx
    have hx' : RealMatrixDet x ≠ 0 := by simpa [Matrix.det_fin_two, RealMatrixDet] using hx
    rcases lt_or_gt_of_ne hx' with h | h
    · have a1 : ContDiffAt ℝ 2 (fun x => DetPowerLift (fun z => φ (g * j rr * j (RamanujanSelbergGL2.point z.re z.im))) s (NegFirstRow x)) x :=
        (c2.contDiffAt (open_pos.mem_nhds (by simpa [Dt_Rf_eq_neg] using h))).comp x contDiff_auxRealFunction.contDiffAt
      refine (a1.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [open_neg.mem_nhds h] with y hy
      rw [if_neg (not_lt.2 (le_of_lt hy))]
    · refine ((c1.contDiffAt (open_pos.mem_nhds h)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [open_pos.mem_nhds h] with y hy
      rw [if_pos hy]
  · have hdet : RealMatrixDet h.val = h.val.det := by simp [RealMatrixDet, Matrix.det_fin_two]
    by_cases hp : 0 < RealMatrixDet h.val
    · simp only [if_pos hp]
      exact phi_pos j φ hK s hc g h hp
    · simp only [if_neg hp]
      have hne : RealMatrixDet h.val ≠ 0 := by rw [hdet]; exact (Matrix.GeneralLinearGroup.det h).ne_zero
      have e : RealMatrixDet (rr * h).val = -RealMatrixDet h.val := (congrArg RealMatrixDet (hrv h)).trans (Dt_Rf_eq_neg _)
      have hn : 0 < RealMatrixDet (rr * h).val := by
        rw [e]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hp) hne)
      have e2 := phi_pos j φ hK s hc (g * j rr) (rr * h) hn
      have e3 : g * j rr * j (rr * h) = g * j h := by rw [mul_assoc, ← map_mul, ← mul_assoc rr, hr2, one_mul]
      rw [e3, hrv] at e2
      exact e2
end AdeleQuotientUnipotent
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace AdeleQuotientUnipotent
open AutomorphicRepresentationsGL hiding IsCusp
def ue (t : ℝ) : ℝˣ := Units.mk0 (Real.exp t) (Real.exp_ne_zero t)
theorem continuous_diag_ue : Continuous fun t => (diag (ue t) (ue t) : G2 ℝ) := by
  refine SymplecticTransfer.cont_gl ?_ ?_ <;> intro i l <;> fin_cases i <;> fin_cases l <;> simp [diag, ue] <;>
    first | fun_prop | exact Real.continuous_exp.inv₀ Real.exp_ne_zero
theorem diag_ue_add (s t : ℝ) : (diag (ue (s + t)) (ue (s + t)) : G2 ℝ) = diag (ue s) (ue s) * diag (ue t) (ue t) :=
  Units.ext (by
    ext i l; fin_cases i <;> fin_cases l <;> simp [diag, ue, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_add])
theorem diag_ue_zero : (diag (ue 0) (ue 0) : G2 ℝ) = 1 := Units.ext (by
  ext i l; fin_cases i <;> fin_cases l <;> simp [diag, ue])
variable {H : Type} [Group H] (j : G2 ℝ →* H) (φ : H → ℂ)
theorem cen_exp (hC : CenAt j φ) {g₀ : H} (h0 : φ g₀ ≠ 0) :
    ∃ s : ℂ, ∀ z : ℝˣ, 0 < z.val → ∀ g, φ (g * j (diag z z)) = exp (s * (Real.log z.val : ℝ)) * φ g := by
  have hm : ∀ s t : ℝ, φ (g₀ * j (diag (ue (s + t)) (ue (s + t)))) / φ g₀ =
      φ (g₀ * j (diag (ue s) (ue s))) / φ g₀ * (φ (g₀ * j (diag (ue t) (ue t))) / φ g₀) := fun s t => by
    obtain ⟨c, hc⟩ := hC.1 (ue t)
    rw [diag_ue_add, map_mul, ← mul_assoc, hc, hc g₀]
    field_simp
  obtain ⟨s, hs⟩ := AutomorphicRepresentationsGL.exists_exp (f := fun t => φ (g₀ * j (diag (ue t) (ue t))) / φ g₀)
    (((hC.2 g₀).comp continuous_diag_ue).div_const _) (by simp [diag_ue_zero, h0]) hm
  refine ⟨s, fun z hz g => ?_⟩
  obtain ⟨c, hc⟩ := hC.1 z
  have e : z = ue (Real.log z.val) := Units.ext (by simp [ue, Real.exp_log hz])
  have h1 := hs (Real.log z.val)
  simp only [← e, hc g₀] at h1
  rw [hc g, ← h1]
  field_simp
end AdeleQuotientUnipotent
open AdeleQuotientUnipotent in
theorem bCusp : IsCuspOfIsCuspForm := by
  intro hS F _ _ φ h hne
  refine ⟨h.continuous, h.automorphic, ?_, h.bounded, ?_, hne⟩
  · obtain ⟨ω, hω⟩ := h.central
    exact fun z => ⟨ω z, hω z⟩
  intro μ _ D hD g
  obtain ⟨h0, hT, -⟩ := (hS F).2 μ μ D D hD hD
  let mq : MeasurableSpace (AdeleQuotientPrincipal F) := borel _
  have : BorelSpace (AdeleQuotientPrincipal F) := ⟨rfl⟩
  have hπ : Measurable (QuotientAddGroup.mk : Ad F → AdeleQuotientPrincipal F) := continuous_quotient_mk'.measurable
  set f : AdeleQuotientPrincipal F → ℂ := fun q => φ (n q.out * g) with hf
  have hfx : ∀ x : Ad F, f x = φ (n x * g) := fun x => by
    obtain ⟨c, hc⟩ : -x + (x : AdeleQuotientPrincipal F).out ∈ Prn F := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _).symm
    have e : (x : AdeleQuotientPrincipal F).out = algebraMap F (Ad F) c + x := by
      have hc' : algebraMap F (Ad F) c = -x + (x : AdeleQuotientPrincipal F).out := hc
      rw [hc']; abel
    show φ (n (x : AdeleQuotientPrincipal F).out * g) = _
    rw [e, n_alg, mul_assoc]; exact h.automorphic _ _
  have hfc : Continuous f := by
    refine (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 ?_
    have : f ∘ QuotientAddGroup.mk = fun x : Ad F => φ (n x * g) := funext hfx
    rw [this]
    exact h.continuous.comp (n_cont.mul continuous_const)
  set ν : Measure (AdeleQuotientPrincipal F) := (μ D)⁻¹ • (μ.restrict D).map QuotientAddGroup.mk with hν
  have hνS : ∀ S, MeasurableSet S → ν S = (μ D)⁻¹ * μ (QuotientAddGroup.mk ⁻¹' S ∩ D) := fun S hS => by
    simp [hν, Measure.map_apply hπ hS, Measure.restrict_apply (hπ hS)]
  have hp : IsProbabilityMeasure ν := ⟨by
    rw [hνS _ MeasurableSet.univ]; simpa using ENNReal.inv_mul_cancel h0.ne' hT.ne⟩
  have hl : ν.IsAddLeftInvariant := ⟨fun q => by
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hm : Measurable fun y : AdeleQuotientPrincipal F => (x₀ : AdeleQuotientPrincipal F) + y := (continuous_const_add _).measurable
    refine Measure.ext fun S hS' => ?_
    rw [Measure.map_apply hm hS', hνS _ (hm hS'), hνS _ hS', inv_meas μ D hD S (hπ hS')]⟩
  have := h.cuspidal g f (fun x => hfx x) ν hp hl
  rw [hν, integral_smul_measure, integral_map hπ.aemeasurable hfc.aestronglyMeasurable] at this
  have h2 : (μ D).toReal ≠ 0 := (ENNReal.toReal_pos h0.ne' hT.ne).ne'
  simpa [hfx, h2] using this
open AdeleQuotientUnipotent in
theorem bH2 : BH2 := by
  intro _ H _ j φ c hC hK hE
  refine ⟨fun g => ?_, AdeleQuotientUnipotent.casimir_eq_of_laplace_eigen j φ c hK hE⟩
  by_cases h0 : ∃ g₀, φ g₀ ≠ 0
  · obtain ⟨g₀, hg⟩ := h0
    obtain ⟨s, hs⟩ := cen_exp j φ hC hg
    exact Sm2_of_isEigenH2 j φ hK s hs c hE g
  · exact ⟨fun _ => 0, contDiffOn_const, fun h => by_contra fun e => h0 ⟨_, e⟩⟩
end GT
end
end
section
open Matrix Complex
open scoped ComplexConjugate
noncomputable section
namespace GT.ExponentialCoordinates
open AutomorphicRepresentationsGL
def eu (ζ : ℂ) : ℂˣ := Units.mk0 (exp ζ) (exp_ne_zero ζ)
def sc (ζ : ℂ) : G2 ℂ := GT.diag (eu ζ) (eu ζ)
theorem sc_val (ζ : ℂ) : (sc ζ).val = !![exp ζ, 0; 0, exp ζ] := rfl
theorem sc_add (a b : ℂ) : sc (a + b) = sc a * sc b := Units.ext (by
  rw [Units.val_mul, sc_val, sc_val, sc_val, exp_add]
  ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
theorem sc_zero : sc 0 = 1 := Units.ext (by
  rw [sc_val, exp_zero]; ext i k; fin_cases i <;> fin_cases k <;> simp)
theorem sc_comm (a : ℂ) (h : G2 ℂ) : sc a * h = h * sc a := Units.ext (by
  rw [Units.val_mul, Units.val_mul, sc_val]
  ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm])
theorem sc_cont : Continuous sc := by
  refine SymplecticTransfer.cont_gl (fun a b => ?_) fun a b => ?_
  · simp only [sc_val]
    fin_cases a <;> fin_cases b <;> simp <;> fun_prop
  · have : ∀ x, (sc x)⁻¹ = sc (-x) := fun x => eq_inv_of_mul_eq_one_left (by
      rw [← sc_add, neg_add_cancel, sc_zero]) |>.symm
    simp only [this, sc_val]
    fin_cases a <;> fin_cases b <;> simp <;> fun_prop
theorem cen_exp {H : Type} [Group H] {j : G2 ℂ →* H} {φ : H → ℂ} (h : CenAt j φ) :
    ∃ A B : ℂ, ∀ (ζ : ℂ) g, φ (g * j (sc ζ)) = exp (A * ζ.re + B * ζ.im) * φ g := by
  by_cases hz : ∀ g, φ g = 0
  · exact ⟨0, 0, fun ζ g => by simp [hz]⟩
  simp only [not_forall] at hz
  obtain ⟨g₀, h₀⟩ := hz
  choose c hc using fun ζ : ℂ => h.1 (eu ζ)
  replace hc : ∀ ζ g, φ (g * j (sc ζ)) = c ζ * φ g := hc
  have ec : ∀ ζ, c ζ = φ (g₀ * j (sc ζ)) / φ g₀ := fun ζ => by rw [hc, mul_div_cancel_right₀ _ h₀]
  have cc : Continuous c := by
    rw [show c = fun ζ => φ (g₀ * j (sc ζ)) / φ g₀ from funext ec]
    exact ((h.2 g₀).comp sc_cont).div_const _
  have c0 : c 0 = 1 := by rw [ec, sc_zero, map_one, mul_one, div_self h₀]
  have ca : ∀ a b, c (a + b) = c a * c b := fun a b => mul_right_cancel₀ h₀ (by
    rw [← hc, sc_add, map_mul, ← mul_assoc, hc, hc]; ring)
  obtain ⟨A, hA⟩ := exists_exp (f := fun t : ℝ => c t) (cc.comp continuous_ofReal) (by simp [c0])
    fun s t => by simp [ca]
  obtain ⟨B, hB⟩ := exists_exp (f := fun t : ℝ => c (t * I))
    (cc.comp (continuous_ofReal.mul continuous_const)) (by simp [c0])
    fun s t => by simp [add_mul, ca]
  refine ⟨A, B, fun ζ g => ?_⟩
  have e : c ζ = exp (A * ζ.re + B * ζ.im) := by
    conv_lhs => rw [← re_add_im ζ]
    rw [ca, hA, hB, exp_add]
  rw [hc, e]
end GT.ExponentialCoordinates
end
end
section
open Matrix Complex
open scoped ComplexConjugate
noncomputable section
namespace GT.ExponentialCoordinates
abbrev MM := Fin 2 → Fin 2 → ℂ
def BottomRowNormSq (x : MM) : ℝ := normSq (x 1 0) + normSq (x 1 1)
def wx (x : MM) : ℂ := (x 0 0 * conj (x 1 0) + x 0 1 * conj (x 1 1)) / (BottomRowNormSq x : ℂ)
def rx (x : MM) : ℝ := ‖(Matrix.of x).det‖ / BottomRowNormSq x
theorem Sx_pos_of_det_ne_zero {x : MM} (h : (Matrix.of x).det ≠ 0) : 0 < BottomRowNormSq x := by
  by_contra n
  have a := normSq_nonneg (x 1 0)
  have b := normSq_nonneg (x 1 1)
  have e0 : normSq (x 1 0) = 0 := by unfold BottomRowNormSq at n; linarith
  have e1 : normSq (x 1 1) = 0 := by unfold BottomRowNormSq at n; linarith
  apply h
  rw [det_fin_two, of_apply, of_apply, of_apply, of_apply, normSq_eq_zero.1 e0, normSq_eq_zero.1 e1]
  simp
theorem rx_pos_of_det_ne_zero {x : MM} (h : (Matrix.of x).det ≠ 0) : 0 < rx x := div_pos (norm_pos_iff.2 h) (Sx_pos_of_det_ne_zero h)
theorem point_val_complex (x : ℂ) {y : ℝ} (hy : 0 < y) :
    (RamanujanSelbergGL2.point x y).val = !![((√y : ℝ) : ℂ), x / (√y : ℝ); 0, 1 / (√y : ℝ)] := by
  simpa using RamanujanSelbergGL2.point_val x hy
section alg
variable {a b c d z zb cb db R S : ℂ}
theorem e00 (hz : z ≠ 0) (hzb : zb ≠ 0) (hR : R ≠ 0) (hS : S ≠ 0) (hSd : S = c * cb + d * db)
    (hz2 : z ^ 2 = a * d - b * c) (hRR : R ^ 2 * S = z * zb) :
    z * (R * (R * db / zb) + (a * cb + b * db) / S / R * (R * c / z)) = a := by
  have q : R ^ 2 = z * zb / S := by field_simp; exact hRR
  have : z * (R * (R * db / zb) + (a * cb + b * db) / S / R * (R * c / z)) =
      z * R ^ 2 * db / zb + (a * cb + b * db) * c / S := by field_simp
  rw [this, q]
  field_simp
  linear_combination db * hz2 - a * hSd
theorem e01 (hz : z ≠ 0) (hzb : zb ≠ 0) (hR : R ≠ 0) (hS : S ≠ 0) (hSd : S = c * cb + d * db)
    (hz2 : z ^ 2 = a * d - b * c) (hRR : R ^ 2 * S = z * zb) :
    z * (R * (-(R * cb) / zb) + (a * cb + b * db) / S / R * (R * d / z)) = b := by
  have q : R ^ 2 = z * zb / S := by field_simp; exact hRR
  have : z * (R * (-(R * cb) / zb) + (a * cb + b * db) / S / R * (R * d / z)) =
      - (z * R ^ 2 * cb / zb) + (a * cb + b * db) * d / S := by field_simp
  rw [this, q]
  field_simp
  linear_combination (-cb) * hz2 - b * hSd
theorem kk (hz : z ≠ 0) (hzb : zb ≠ 0) (Q : R ^ 2 * (c * cb + d * db) = z * zb) :
    !![R * db / zb, -(R * cb) / zb; R * c / z, R * d / z] *
      !![R * d / z, R * cb / zb; -(R * c) / z, R * db / zb] = 1 := by
  have n1 : R * db / zb * (R * d / z) + -(R * cb) / zb * (-(R * c) / z) = 1 := by
    field_simp; linear_combination Q
  have n2 : R * db / zb * (R * cb / zb) + -(R * cb) / zb * (R * db / zb) = 0 := by
    field_simp; ring
  have n3 : R * c / z * (R * d / z) + R * d / z * (-(R * c) / z) = 0 := by
    field_simp; ring
  have n4 : R * c / z * (R * cb / zb) + R * d / z * (R * db / zb) = 1 := by
    field_simp; linear_combination Q
  rw [mul_fin_two, one_fin_two, n1, n2, n3, n4]
theorem kk' (hz : z ≠ 0) (hzb : zb ≠ 0) (Q : R ^ 2 * (c * cb + d * db) = z * zb) :
    !![R * d / z, R * cb / zb; -(R * c) / z, R * db / zb] *
      !![R * db / zb, -(R * cb) / zb; R * c / z, R * d / z] = 1 := by
  have n1 : R * d / z * (R * db / zb) + R * cb / zb * (R * c / z) = 1 := by
    field_simp; linear_combination Q
  have n2 : R * d / z * (-(R * cb) / zb) + R * cb / zb * (R * d / z) = 0 := by
    field_simp; ring
  have n3 : -(R * c) / z * (R * db / zb) + R * db / zb * (R * c / z) = 0 := by
    field_simp; ring
  have n4 : -(R * c) / z * (-(R * cb) / zb) + R * db / zb * (R * d / z) = 1 := by
    field_simp; linear_combination Q
  rw [mul_fin_two, one_fin_two, n1, n2, n3, n4]
theorem det_iwasawa_compactPart_eq_one (hz : z ≠ 0) (hzb : zb ≠ 0) (Q : R ^ 2 * (c * cb + d * db) = z * zb) :
    (!![R * db / zb, -(R * cb) / zb; R * c / z, R * d / z] : M2 ℂ).det = 1 := by
  rw [det_fin_two_of]
  field_simp; linear_combination Q
theorem m3 (p q r s t u v w : ℂ) : !![p, 0; 0, p] * !![q, r; 0, s] * !![t, u; v, w] =
    !![p * (q * t + r * v), p * (q * u + r * w); p * (s * v), p * (s * w)] := by
  simp only [mul_fin_two]; simp [mul_add, mul_assoc]
end alg
theorem exists_iwasawa_decomposition₁₄ (h : G2 ℂ) (ζ : ℂ) (e : exp (2 * ζ) = h.val.det) : ∃ k : G2 ℂ,
    k.val ∈ specialUnitaryGroup (Fin 2) ℂ ∧ h = sc ζ * RamanujanSelbergGL2.point (wx h.val) (rx h.val) * k := by
  have hd : (Matrix.of (h.val : MM)).det ≠ 0 := h.det_ne_zero
  have hS := Sx_pos_of_det_ne_zero hd
  have hr := rx_pos_of_det_ne_zero hd
  have dd : (Matrix.of (h.val : MM)).det = h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0 := by
    rw [det_fin_two]; rfl
  set z := exp ζ with hzdef
  have hz : z ≠ 0 := exp_ne_zero ζ
  have hz2 : z ^ 2 = h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0 := by
    rw [← dd, hzdef, ← exp_nat_mul]
    exact e
  set R : ℂ := ((√(rx h.val) : ℝ) : ℂ) with hRd
  have hR : R ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne'
  have hSc : ((BottomRowNormSq h.val : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hS.ne'
  have hzb : conj z ≠ 0 := (map_ne_zero _).2 hz
  have hSd : ((BottomRowNormSq h.val : ℝ) : ℂ) = h.val 1 0 * conj (h.val 1 0) + h.val 1 1 * conj (h.val 1 1) := by
    simp [BottomRowNormSq, mul_conj]
  have hRR : R ^ 2 * ((BottomRowNormSq h.val : ℝ) : ℂ) = z * conj z := by
    have hx : rx h.val * BottomRowNormSq h.val = ‖(Matrix.of (h.val : MM)).det‖ := div_mul_cancel₀ _ hS.ne'
    rw [hRd, ← ofReal_pow, Real.sq_sqrt hr.le, ← ofReal_mul, hx, mul_conj,
      normSq_eq_norm_sq, ← norm_pow, hz2, dd]
  have Q := hRR
  rw [hSd] at Q
  set c := h.val 1 0
  set d := h.val 1 1
  set cb := conj c with hcb
  set db := conj d with hdb
  have hst : star (!![R * db / conj z, -(R * cb) / conj z; R * c / z, R * d / z] : M2 ℂ) =
      !![R * d / z, R * cb / conj z; -(R * c) / z, R * db / conj z] := by
    have cR : conj R = R := conj_ofReal _
    ext i k; fin_cases i <;> fin_cases k <;> simp [cR, hcb, hdb]
  refine ⟨⟨_, _, kk hz hzb Q, kk' hz hzb Q⟩, mem_specialUnitaryGroup_iff.2
    ⟨mem_unitaryGroup_iff.2 ?_, det_iwasawa_compactPart_eq_one hz hzb Q⟩, Units.ext ?_⟩
  · show _ * star _ = _
    rw [hst]; exact kk hz hzb Q
  · rw [Units.val_mul, Units.val_mul, sc_val, point_val_complex _ hr]
    show h.val = !![z, 0; 0, z] * !![R, wx h.val / R; 0, 1 / R] * !![_, _; _, _]
    have hw : wx h.val = (h.val 0 0 * cb + h.val 0 1 * db) / ((BottomRowNormSq h.val : ℝ) : ℂ) := rfl
    rw [m3, hw]
    have a := e00 (a := h.val 0 0) (b := h.val 0 1) hz hzb hR hSc hSd hz2 hRR
    have b := e01 (a := h.val 0 0) (b := h.val 0 1) hz hzb hR hSc hSd hz2 hRR
    rw [a, b]
    have c' : z * (1 / R * (R * c / z)) = c := by field_simp
    have d' : z * (1 / R * (R * d / z)) = d := by field_simp
    rw [c', d']
    exact eta_fin_two _
end GT.ExponentialCoordinates
end
end
section
open Matrix Complex Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace GT.ExponentialCoordinates
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
abbrev E3 := EuclideanSpace ℝ (Fin 3)
def Pt (x : MM) : E3 := !₂[(wx x).re, (wx x).im, rx x]
def hl (x : MM) : ℂ := log (Matrix.of x).det / 2
def CentralExponentModel (A B : ℂ) (f : E3 → ℂ) (x : MM) : ℂ := exp (A * (hl x).re + B * (hl x).im) * f (Pt x)
theorem ce {n : WithTop ℕ∞} (a b : Fin 2) : ContDiff ℝ n fun x : MM => x a b := contDiff_apply_apply ℝ ℂ a b
theorem cSx {n : WithTop ℕ∞} : ContDiff ℝ n BottomRowNormSq := by
  have : BottomRowNormSq = fun x => ‖x 1 0‖ ^ 2 + ‖x 1 1‖ ^ 2 := funext fun x => by simp [BottomRowNormSq, normSq_eq_norm_sq]
  rw [this]
  exact ((ce 1 0).norm_sq ℝ).add ((ce 1 1).norm_sq ℝ)
theorem cconj {n : WithTop ℕ∞} (a b : Fin 2) : ContDiff ℝ n fun x : MM => conj (x a b) :=
  conjCLE.contDiff.comp (ce a b)
theorem contDiff_matrix_det₅ {n : WithTop ℕ∞} : ContDiff ℝ n fun x : MM => (Matrix.of x).det := by
  have : (fun x : MM => (Matrix.of x).det) = fun x => x 0 0 * x 1 1 - x 0 1 * x 1 0 :=
    funext fun x => by rw [det_fin_two]; rfl
  rw [this]
  exact ((ce 0 0).mul (ce 1 1)).sub ((ce 0 1).mul (ce 1 0))
theorem contDiffAt_firstFunction_of_det_ne_zero {n : WithTop ℕ∞} {x : MM} (h : (Matrix.of x).det ≠ 0) : ContDiffAt ℝ n wx x := by
  have s : ContDiff ℝ n fun x : MM => ((BottomRowNormSq x : ℝ) : ℂ) := ofRealCLM.contDiff.comp cSx
  have e : wx = fun x => (x 0 0 * conj (x 1 0) + x 0 1 * conj (x 1 1)) * ((BottomRowNormSq x : ℝ) : ℂ)⁻¹ :=
    funext fun x => div_eq_mul_inv _ _
  rw [e]
  exact ((((ce 0 0).mul (cconj 1 0)).add ((ce 0 1).mul (cconj 1 1))).contDiffAt).mul
    (s.contDiffAt.inv (ofReal_ne_zero.2 (Sx_pos_of_det_ne_zero h).ne'))
theorem contDiffAt_secondFunction_of_det_ne_zero {n : WithTop ℕ∞} {x : MM} (h : (Matrix.of x).det ≠ 0) : ContDiffAt ℝ n rx x :=
  (contDiff_matrix_det₅.contDiffAt.norm ℝ h).div cSx.contDiffAt (Sx_pos_of_det_ne_zero h).ne'
theorem cPt {n : WithTop ℕ∞} {x : MM} (h : (Matrix.of x).det ≠ 0) : ContDiffAt ℝ n Pt x := by
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact reCLM.contDiff.contDiffAt.comp x (contDiffAt_firstFunction_of_det_ne_zero h)
  · exact imCLM.contDiff.contDiffAt.comp x (contDiffAt_firstFunction_of_det_ne_zero h)
  · exact contDiffAt_secondFunction_of_det_ne_zero h
theorem contDiffAt_halfLogDet {n : WithTop ℕ∞} {x : MM} (h : (Matrix.of x).det ∈ slitPlane) : ContDiffAt ℝ n hl x :=
  ((((contDiffAt_log h).restrict_scalars ℝ).comp x contDiff_matrix_det₅.contDiffAt)).div_const _
theorem cGf {A B : ℂ} {f : E3 → ℂ} (hf : ContDiffOn ℝ 2 f {p | 0 < p 2}) {x : MM}
    (h : (Matrix.of x).det ∈ slitPlane) : ContDiffAt ℝ 2 (CentralExponentModel A B f) x := by
  have n0 := slitPlane_ne_zero h
  have o : IsOpen {p : E3 | 0 < p 2} := isOpen_lt continuous_const (by fun_prop)
  have p : Pt x ∈ {p : E3 | 0 < p 2} := by simpa [Pt] using rx_pos_of_det_ne_zero n0
  have r : ContDiffAt ℝ 2 (fun x => ((hl x).re : ℂ)) x :=
    ofRealCLM.contDiff.contDiffAt.comp x (reCLM.contDiff.contDiffAt.comp x (contDiffAt_halfLogDet h))
  have i : ContDiffAt ℝ 2 (fun x => ((hl x).im : ℂ)) x :=
    ofRealCLM.contDiff.contDiffAt.comp x (imCLM.contDiff.contDiffAt.comp x (contDiffAt_halfLogDet h))
  exact ((contDiffAt_const.mul r).add (contDiffAt_const.mul i)).cexp.mul
    ((hf.contDiffAt (o.mem_nhds p)).comp x (cPt n0))
section
variable {H : Type} [Group H] {j : G2 ℂ →* H} {φ : H → ℂ} {A B : ℂ}
theorem val_eq (hA : ∀ (ζ : ℂ) g, φ (g * j (sc ζ)) = exp (A * ζ.re + B * ζ.im) * φ g)
    (hk : ∀ k : G2 ℂ, k.val ∈ specialUnitaryGroup (Fin 2) ℂ → ∀ g, φ (g * j k) = φ g) (g : H) (h : G2 ℂ) :
    φ (g * j h) = CentralExponentModel A B (fun p => φ (g * j (RamanujanSelbergGL2.point ⟨p 0, p 1⟩ (p 2)))) h.val := by
  have d0 : h.val.det ≠ 0 := h.det_ne_zero
  obtain ⟨k, hk1, e⟩ := exists_iwasawa_decomposition₁₄ h (hl h.val) (by
    show exp (2 * (log h.val.det / 2)) = _
    rw [mul_div_cancel₀ _ two_ne_zero, exp_log d0])
  have pe : (⟨Pt h.val 0, Pt h.val 1⟩ : ℂ) = wx h.val := by simp [Pt]
  have pr : Pt h.val 2 = rx h.val := by simp [Pt]
  show _ = exp _ * φ (g * j (RamanujanSelbergGL2.point ⟨Pt h.val 0, Pt h.val 1⟩ (Pt h.val 2)))
  have e' : j h = j (RamanujanSelbergGL2.point (wx h.val) (rx h.val)) * j (sc (hl h.val)) * j k := by
    conv_lhs => rw [e]
    rw [map_mul, sc_comm, map_mul]
  rw [pe, pr, ← hA, e']
  simp only [← mul_assoc]
  exact hk k hk1 _
abbrev mk (x : MM) (h : (Matrix.of x).det ≠ 0) : G2 ℂ := GeneralLinearGroup.mkOfDetNeZero (Matrix.of x) h
theorem sm (hA : ∀ (ζ : ℂ) g, φ (g * j (sc ζ)) = exp (A * ζ.re + B * ζ.im) * φ g)
    (hk : ∀ k : G2 ℂ, k.val ∈ specialUnitaryGroup (Fin 2) ℂ → ∀ g, φ (g * j k) = φ g)
    (hf : ∀ g, ContDiffOn ℝ 2 (fun p : E3 => φ (g * j (RamanujanSelbergGL2.point ⟨p 0, p 1⟩ (p 2)))) {p | 0 < p 2}) :
    ContDiffTwoAlong j φ := fun g => by
  classical
  refine ⟨fun x => if hx : (Matrix.of x).det ≠ 0 then φ (g * j (mk x hx)) else 0, fun x hx => ?_, fun h => ?_⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    replace hx : (Matrix.of x).det ≠ 0 := hx
    let L := MatrixGroupCalculus.lr (mk x hx)⁻¹.val 1
    have Lv : ∀ y (hy : (Matrix.of y).det ≠ 0), L y = ((mk x hx)⁻¹ * mk y hy : G2 ℂ).val := fun y hy => by
      show MatrixGroupCalculus.mv ((mk x hx)⁻¹.val * Matrix.of y * 1) = _
      rw [Matrix.mul_one]; rfl
    have hL : (Matrix.of (L x)).det ∈ slitPlane := by
      rw [Lv x hx, inv_mul_cancel]
      show ((1 : G2 ℂ).val).det ∈ slitPlane
      simp
    have c1 := (cGf (A := A) (B := B) (hf (g * j (mk x hx))) hL).comp x L.contDiff.contDiffAt
    refine c1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_invertibleMatrixSet (𝕜 := ℂ) (ι := Fin 2)).mem_nhds hx] with y hy
    replace hy : (Matrix.of y).det ≠ 0 := hy
    simp only [Function.comp, dif_pos hy]
    rw [Lv y hy, ← val_eq hA hk, map_mul, ← mul_assoc, mul_assoc g, ← map_mul, mul_inv_cancel, map_one, mul_one]
  · have : (Matrix.of h.val).det ≠ 0 := h.det_ne_zero
    simp only [dif_pos this]
    exact congrArg (fun k => φ (g * j k)) (Units.ext rfl)
end
end GT.ExponentialCoordinates
end
end
section
open Matrix Complex Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace GT.ExponentialCoordinates
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
theorem expG_val_eq_of_hasDerivAt_complex {X : M2 ℂ} {γ : ℝ → M2 ℂ} (h0 : γ 0 = 1)
    (h : ∀ s a b, HasDerivAt (fun t => γ t a b) ((γ s * X) a b) s) (t : ℝ) : (matrixExpGL X t).val = γ t := by
  have d (a b s) : HasDerivAt (fun t => (γ t * (matrixExpGL X (-t)).val) a b) 0 s := by
    have e (c) : HasDerivAt (fun t => (matrixExpGL X (-t)).val c b) (-((matrixExpGL X (-s)).val * X) c b) s := by
      exact ((exp_deriv X (-s) c b).scomp s (hasDerivAt_neg s)).congr_deriv (by simp)
    have cm : (matrixExpGL X (-s)).val * X = X * (matrixExpGL X (-s)).val :=
      (((Commute.refl X).smul_left ((-s : ℝ) : ℂ)).exp_left).eq
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (h s a c).fun_mul (e c)).congr_deriv ?_
    simp only [Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib, ← mul_apply, cm, Matrix.mul_assoc, add_neg_cancel]
  have : γ t * (matrixExpGL X (-t)).val = 1 := Matrix.ext fun a b => by
    rw [is_const_of_deriv_eq_zero (fun s => (d a b s).differentiableAt) (fun s => (d a b s).deriv) t 0]
    simp [h0, expG_zero]
  rw [expG_neg] at this
  calc (matrixExpGL X t).val = (γ t * ((matrixExpGL X t)⁻¹).val) * (matrixExpGL X t).val := by rw [this, Matrix.one_mul]
    _ = γ t := by rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
theorem exp_n (w : ℂ) (t : ℝ) : (matrixExpGL !![0, w; 0, 0] t).val = !![1, t * w; 0, 1] := by
  refine expG_val_eq_of_hasDerivAt_complex (γ := fun t : ℝ => !![1, t * w; 0, 1]) (by simp [one_fin_two]) (fun s a b => ?_) t
  have : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w s := by
    simpa using (ofRealCLM.hasDerivAt (x := s)).mul_const w
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hasDerivAt_const, this]
theorem exp_h (t : ℝ) : (matrixExpGL !![1, 0; 0, -1] t).val = !![(Real.exp t : ℂ), 0; 0, (Real.exp (-t) : ℂ)] := by
  refine expG_val_eq_of_hasDerivAt_complex (γ := fun t : ℝ => !![(Real.exp t : ℂ), 0; 0, (Real.exp (-t) : ℂ)]) (by simp [one_fin_two])
    (fun s a b => ?_) t
  have a1 : HasDerivAt (fun t : ℝ => (Real.exp t : ℂ)) (Real.exp s : ℂ) s := (Real.hasDerivAt_exp s).ofReal_comp
  have a2 : HasDerivAt (fun t : ℝ => (Real.exp (-t) : ℂ)) (-(Real.exp (-s) : ℂ)) s := by
    simpa using ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).ofReal_comp
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hasDerivAt_const]
  · simpa using a1
  · simpa using a2
theorem expN (w : ℂ) (t : ℝ) : matrixExpGL !![0, w; 0, 0] t = RamanujanSelbergGL2.point (t * w) 1 := Units.ext (by
  rw [exp_n, point_val_complex _ one_pos]; simp)
theorem expG_diag_eq_point (t : ℝ) : matrixExpGL (!![1, 0; 0, -1] : M2 ℂ) t = RamanujanSelbergGL2.point 0 (Real.exp (2 * t)) := Units.ext (by
  have e : √(Real.exp (2 * t)) = Real.exp t := by
    rw [two_mul, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos t).le]
  rw [exp_h, point_val_complex _ (Real.exp_pos _), e, Real.exp_neg]; simp)
theorem exp_su {p q r : ℂ} (h1 : p * p + q * r = -1) (t : ℝ) :
    (matrixExpGL !![p, q; r, -p] t).val = !![(Real.cos t : ℂ) + Real.sin t * p, Real.sin t * q;
      Real.sin t * r, (Real.cos t : ℂ) - Real.sin t * p] := by
  refine expG_val_eq_of_hasDerivAt_complex (γ := fun t : ℝ => !![(Real.cos t : ℂ) + Real.sin t * p, Real.sin t * q;
      Real.sin t * r, (Real.cos t : ℂ) - Real.sin t * p]) (by simp [one_fin_two]) (fun s a b => ?_) t
  have c : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin s : ℂ)) s := by
    simpa using (Real.hasDerivAt_cos s).ofReal_comp
  have d : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos s : ℂ) s := (Real.hasDerivAt_sin s).ofReal_comp
  have c' : HasDerivAt (fun t : ℝ => Complex.cos t) (-Complex.sin s) s := by simpa using c
  have d' : HasDerivAt (fun t : ℝ => Complex.sin t) (Complex.cos s) s := by simpa using d
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · exact (c'.fun_add (d'.mul_const p)).congr_deriv (by linear_combination (-Complex.sin s) * h1)
  · exact (d'.mul_const q).congr_deriv (by ring)
  · exact (d'.mul_const r).congr_deriv (by ring)
  · exact (c'.fun_sub (d'.mul_const p)).congr_deriv (by linear_combination (-Complex.sin s) * h1)
theorem su_mem {p q r : ℂ} (h1 : p * p + q * r = -1) (h2 : conj p = -p) (h3 : conj r = -q) (t : ℝ) :
    (matrixExpGL !![p, q; r, -p] t).val ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have h4 : conj q = -r := by
    have := congrArg conj h3
    rw [conj_conj, map_neg] at this
    linear_combination this
  have hc : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  have cC : conj (Real.cos t : ℂ) = Real.cos t := conj_ofReal _
  have cS : conj (Real.sin t : ℂ) = Real.sin t := conj_ofReal _
  rw [exp_su h1, mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  generalize (Real.cos t : ℂ) = C at *
  generalize (Real.sin t : ℂ) = S at *
  constructor
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h2, h3, h4, cC, cS] <;>
      first | ring1 | linear_combination hc - S ^ 2 * h1
  · rw [det_fin_two_of]
    linear_combination hc - S ^ 2 * h1
end GT.ExponentialCoordinates
end
end
section
open Matrix Complex Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace GT.ExponentialCoordinates
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc GT.MatrixGroupCalculus
variable {u : G2 ℂ → ℂ} {F : MatrixGroupCalculus.MM ℂ → ℂ}
def TT (F : MatrixGroupCalculus.MM ℂ → ℂ) (X Y : M2 ℂ) : ℂ :=
  fderiv ℝ (fderiv ℝ F) (mv 1) (mv X) (mv Y) + fderiv ℝ F (mv 1) (mv (X * Y))
theorem T2 (h : Rep 2 u F) (X Y : M2 ℂ) : HasDerivAt (fun t => LR Y u (matrixExpGL X t)) (TT F X Y) 0 := by
  have h1 := h.R (m := 1) (by norm_num) (by simp) Y
  have d := h1.hasDerivAt_rightLieDeriv (by simp) X 1
  simp only [one_mul] at d
  rw [h1.eR (by simp) X 1] at d
  have k : fderiv ℝ (fun x => fderiv ℝ F x (lr 1 Y x)) (mv (1 : G2 ℂ).val) (mv ((1 : G2 ℂ).val * X)) = TT F X Y := by
    rw [fderiv_clm_apply (((h.at 1).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
      (lr 1 Y).differentiableAt, (lr 1 Y).fderiv]
    have l1 : lr 1 Y (mv X) = mv (X * Y) := by rw [lr_ap, Matrix.one_mul]
    have l2 : lr 1 Y (mv (1 : M2 ℂ)) = mv Y := by rw [lr_ap, Matrix.one_mul, Matrix.one_mul]
    simp [TT, l1, l2, add_comm]
  rw [k] at d
  exact d
theorem L1 (h : Rep 2 u F) (X : M2 ℂ) : LR X u 1 = fderiv ℝ F (mv 1) (mv X) := by
  have := h.eR (by simp) X 1
  simpa using this
theorem T_add (X Y Y' : M2 ℂ) : TT F X (Y + Y') = TT F X Y + TT F X Y' := by
  simp only [TT, Matrix.mul_add, map_add]; ring
theorem T_sub (X Y Y' : M2 ℂ) : TT F X (Y - Y') = TT F X Y - TT F X Y' := by
  simp only [TT, Matrix.mul_sub, map_sub]; ring
theorem T_symm (h : Rep 2 u F) (X Y : M2 ℂ) : TT F X Y - TT F Y X = LR (X * Y - Y * X) u 1 := by
  have s := ((h.at 1).isSymmSndFDerivAt (by simp)).eq (mv X) (mv Y)
  simp only [Units.val_one] at s
  rw [L1 h, map_sub, map_sub]
  simp only [TT]
  rw [s]; ring
theorem curve2 (h : Rep 2 u F) {f : E3 → ℂ} (hf : ContDiffOn ℝ 2 f {p | 0 < p 2}) {X : M2 ℂ} {q q' : ℝ → E3} {q'' : E3}
    (hu : ∀ t, u (matrixExpGL X t) = f (q t)) (h0 : ∀ t, 0 < q t 2) (hq : ∀ t, HasDerivAt q (q' t) t)
    (hq' : HasDerivAt q' q'' 0) : LR X u 1 = fderiv ℝ f (q 0) (q' 0) ∧
      TT F X X = fderiv ℝ (fderiv ℝ f) (q 0) (q' 0) (q' 0) + fderiv ℝ f (q 0) q'' := by
  have o : IsOpen {p : E3 | 0 < p 2} := isOpen_lt continuous_const (by fun_prop)
  have ca : ∀ t, ContDiffAt ℝ 2 f (q t) := fun t => hf.contDiffAt (o.mem_nhds (h0 t))
  have A : ∀ t, LR X u (matrixExpGL X t) = fderiv ℝ f (q t) (q' t) := fun t => by
    have a : HasDerivAt (fun s => q (t + s)) (q' t) 0 := HasDerivAt.comp_const_add t 0 (by simpa using hq t)
    have b : HasDerivAt (fun s => f (q (t + s))) (fderiv ℝ f (q t) (q' t)) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 ((ca t).differentiableAt (by simp)).hasFDerivAt a (by simp)
    have e : (fun s => u (matrixExpGL X t * (MonoidHom.id _) (matrixExpGL X s))) = fun s => f (q (t + s)) := funext fun s => by
      rw [MonoidHom.id_apply, ← expG_add, hu]
    show deriv (fun s => u (matrixExpGL X t * (MonoidHom.id _) (matrixExpGL X s))) 0 = _
    rw [e]; exact b.deriv
  have e1 : LR X u 1 = fderiv ℝ f (q 0) (q' 0) := by rw [← A, expG_zero]
  refine ⟨e1, ?_⟩
  have B : HasDerivAt (fun t => fderiv ℝ f (q t)) (fderiv ℝ (fderiv ℝ f) (q 0) (q' 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0
      (((ca 0).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt (hq 0)
  have C := B.clm_apply hq'
  simp only [← A] at C
  exact (T2 h X X).unique C
end GT.ExponentialCoordinates
end
end
section
open Matrix Complex Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace GT.ExponentialCoordinates
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc GT.MatrixGroupCalculus
section
variable {H : Type} [Group H] (j : G2 ℂ →* H)
def SignedComplexLieDeriv (σ : ℂ) (X : M2 ℂ) (ψ : H → ℂ) (g : H) : ℂ := (lie j X ψ g + σ * (I * lie j (I • X) ψ g)) / 2
theorem hol_eq : lieHol j = SignedComplexLieDeriv j (-1) := by
  funext X ψ g; simp only [lieHol, SignedComplexLieDeriv]; ring
theorem anti_eq : lieAnti j = SignedComplexLieDeriv j 1 := by
  funext X ψ g; simp only [lieAnti, SignedComplexLieDeriv]; ring
variable {j} {φ : H → ℂ} {g : H} {F : MatrixGroupCalculus.MM ℂ → ℂ}
theorem lr_eq (Z : M2 ℂ) (ψ : H → ℂ) (g : H) (h : G2 ℂ) :
    lie j Z ψ (g * j h) = LR Z (fun h => ψ (g * j h)) h := by
  show deriv (fun t => ψ (g * j h * j (ex Z t))) 0 = deriv (fun t => ψ (g * j (h * matrixExpGL Z t))) 0
  simp only [map_mul, mul_assoc]
  rfl
theorem ho1 (R : Rep 2 (fun h => φ (g * j h)) F) (σ : ℂ) (X Y : M2 ℂ) :
    lie j X (SignedComplexLieDeriv j σ Y φ) g = (TT F X Y + σ * (I * TT F X (I • Y))) / 2 := by
  have e : (fun t => SignedComplexLieDeriv j σ Y φ (g * j (ex X t))) = fun t => (LR Y (fun h => φ (g * j h)) (matrixExpGL X t) +
      σ * (I * LR (I • Y) (fun h => φ (g * j h)) (matrixExpGL X t))) / 2 := funext fun t => by
    simp only [SignedComplexLieDeriv, lr_eq]; rfl
  show deriv (fun t => SignedComplexLieDeriv j σ Y φ (g * j (ex X t))) 0 = _
  rw [e]
  exact (((T2 R X Y).fun_add (((T2 R X (I • Y)).const_mul I).const_mul σ)).div_const 2).deriv
theorem ho2 (R : Rep 2 (fun h => φ (g * j h)) F) (σ : ℂ) (X Y : M2 ℂ) : SignedComplexLieDeriv j σ X (SignedComplexLieDeriv j σ Y φ) g =
    (TT F X Y + σ * I * TT F X (I • Y) + σ * I * TT F (I • X) Y - σ ^ 2 * TT F (I • X) (I • Y)) / 4 := by
  show (lie j X (SignedComplexLieDeriv j σ Y φ) g + σ * (I * lie j (I • X) (SignedComplexLieDeriv j σ Y φ) g)) / 2 = _
  rw [ho1 R, ho1 R]
  linear_combination (σ ^ 2 * TT F (I • X) (I • Y) / 4) * I_mul_I
abbrev UpperNilpotentE : M2 ℂ := !![0, 1; 0, 0]
abbrev Fm : M2 ℂ := !![0, 0; 1, 0]
abbrev DiagonalCartanH : M2 ℂ := !![1, 0; 0, -1]
theorem casimir_hol_add_casimir_anti (R : Rep 2 (fun h => φ (g * j h)) F) :
    2 * casimir (lieHol j) φ g + 2 * casimir (lieAnti j) φ g =
      -((TT F DiagonalCartanH DiagonalCartanH - TT F (I • DiagonalCartanH) (I • DiagonalCartanH)) / 4 +
        (TT F UpperNilpotentE Fm + TT F Fm UpperNilpotentE - TT F (I • UpperNilpotentE) (I • Fm) - TT F (I • Fm) (I • UpperNilpotentE)) / 2) := by
  rw [hol_eq, anti_eq]
  simp only [casimir, ho2 R]
  ring
variable (hk : ∀ k : G2 ℂ, k.val ∈ specialUnitaryGroup (Fin 2) ℂ → ∀ g, φ (g * j k) = φ g)
include hk
theorem T0 (R : Rep 2 (fun h => φ (g * j h)) F) {p q r : ℂ} (h1 : p * p + q * r = -1) (h2 : conj p = -p)
    (h3 : conj r = -q) (X : M2 ℂ) : TT F X !![p, q; r, -p] = 0 := by
  have z : ∀ h, LR !![p, q; r, -p] (fun h => φ (g * j h)) h = 0 := fun h => by
    show deriv (fun t => φ (g * j (h * matrixExpGL !![p, q; r, -p] t))) 0 = 0
    have : (fun t => φ (g * j (h * matrixExpGL !![p, q; r, -p] t))) = fun _ => φ (g * j h) := funext fun t => by
      rw [map_mul, ← mul_assoc]; exact hk _ (su_mem h1 h2 h3 t) _
    rw [this]; simp
  have d := T2 R X !![p, q; r, -p]
  simp only [z] at d
  exact d.unique (hasDerivAt_const _ _)
theorem rel (R : Rep 2 (fun h => φ (g * j h)) F) :
    TT F (I • DiagonalCartanH) (I • DiagonalCartanH) = 0 ∧ TT F UpperNilpotentE Fm = TT F UpperNilpotentE UpperNilpotentE ∧ TT F (I • UpperNilpotentE) (I • Fm) = -TT F (I • UpperNilpotentE) (I • UpperNilpotentE) := by
  have a : I • DiagonalCartanH = !![I, 0; 0, -I] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp
  have b : UpperNilpotentE - Fm = !![0, 1; -1, -0] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp
  have c : I • UpperNilpotentE + I • Fm = !![0, I; I, -0] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rw [a]; exact T0 hk R (by simp) (by simp) (by simp) _
  · have := T0 hk R (p := 0) (q := 1) (r := -1) (by simp) (by simp) (by simp) UpperNilpotentE
    rw [← b, T_sub] at this
    exact (sub_eq_zero.1 this).symm
  · have := T0 hk R (p := 0) (q := I) (r := I) (by simp) (by simp) (by simp) (I • UpperNilpotentE)
    rw [← c, T_add] at this
    exact eq_neg_of_add_eq_zero_right this
omit hk
theorem comm (R : Rep 2 (fun h => φ (g * j h)) F) :
    TT F Fm UpperNilpotentE = TT F UpperNilpotentE Fm - LR DiagonalCartanH (fun h => φ (g * j h)) 1 ∧
    TT F (I • Fm) (I • UpperNilpotentE) = TT F (I • UpperNilpotentE) (I • Fm) + LR DiagonalCartanH (fun h => φ (g * j h)) 1 := by
  have a : UpperNilpotentE * Fm - Fm * UpperNilpotentE = DiagonalCartanH := by
    ext i k; fin_cases i <;> fin_cases k <;> simp
  have b : (I • UpperNilpotentE) * (I • Fm) - (I • Fm) * (I • UpperNilpotentE) = -DiagonalCartanH := by
    ext i k; fin_cases i <;> fin_cases k <;> simp
  have s1 := T_symm R UpperNilpotentE Fm
  have s2 := T_symm R (I • UpperNilpotentE) (I • Fm)
  rw [a] at s1
  rw [b, L1 R, map_neg, map_neg, ← L1 R] at s2
  exact ⟨by linear_combination -s1, by linear_combination -s2⟩
end
end GT.ExponentialCoordinates
end
end
section
open Matrix Complex Filter Topology
open scoped ComplexConjugate ContDiff Laplacian
noncomputable section
namespace GT.ExponentialCoordinates
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc GT.MatrixGroupCalculus
abbrev e2 : E3 := EuclideanSpace.single 2 1
section
variable {H : Type} [Group H] {j : G2 ℂ →* H} {φ : H → ℂ} {g : H} {F : MatrixGroupCalculus.MM ℂ → ℂ}
abbrev fh (j : G2 ℂ →* H) (φ : H → ℂ) (g : H) (p : E3) : ℂ := φ (g * j (RamanujanSelbergGL2.point ⟨p 0, p 1⟩ (p 2)))
theorem cN (R : Rep 2 (fun h => φ (g * j h)) F) (hf : ContDiffOn ℝ 2 (fh j φ g) {p | 0 < p 2}) (w : ℂ) (v : E3)
    (h0 : v 0 = w.re) (h1 : v 1 = w.im) (h2 : v 2 = 0) :
    TT F !![0, w; 0, 0] !![0, w; 0, 0] = fderiv ℝ (fderiv ℝ (fh j φ g)) e2 v v := by
  have hq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => e2 + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add e2
  have := (curve2 R hf (X := !![0, w; 0, 0]) (q := fun t : ℝ => e2 + t • v) (q' := fun _ => v) (q'' := 0)
    (fun t => ?_) (fun t => by simp [h2]) hq (hasDerivAt_const _ _)).2
  · simpa using this
  · show φ (g * j (matrixExpGL _ t)) = φ (g * j (RamanujanSelbergGL2.point ⟨(e2 + t • v) 0, (e2 + t • v) 1⟩ ((e2 + t • v) 2)))
    have a : (⟨(e2 + t • v) 0, (e2 + t • v) 1⟩ : ℂ) = t * w := Complex.ext (by simp [h0]) (by simp [h1])
    have b : (e2 + t • v) 2 = 1 := by simp [h2]
    rw [a, b, expN]
theorem cH (R : Rep 2 (fun h => φ (g * j h)) F) (hf : ContDiffOn ℝ 2 (fh j φ g) {p | 0 < p 2}) :
    LR DiagonalCartanH (fun h => φ (g * j h)) 1 = 2 * fderiv ℝ (fh j φ g) e2 e2 ∧
    TT F DiagonalCartanH DiagonalCartanH = 4 * fderiv ℝ (fderiv ℝ (fh j φ g)) e2 e2 e2 + 4 * fderiv ℝ (fh j φ g) e2 e2 := by
  have d0 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (2 * Real.exp (2 * t)) t := fun t => by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul 2).exp
  have hq' : HasDerivAt (fun t : ℝ => (2 * Real.exp (2 * t)) • e2) ((4 : ℝ) • e2) 0 := by
    have := ((d0 0).const_mul 2).smul_const e2
    simp only [mul_zero, Real.exp_zero, mul_one] at this
    norm_num at this
    exact this
  have := curve2 R hf (X := DiagonalCartanH) (q := fun t : ℝ => Real.exp (2 * t) • e2)
    (q' := fun t => (2 * Real.exp (2 * t)) • e2) (q'' := (4 : ℝ) • e2)
    (fun t => ?_) (fun t => by simp [Real.exp_pos]) (fun t => (d0 t).smul_const e2) hq'
  · simp [mul_comm, Complex.real_smul] at this
    exact ⟨this.1, by rw [this.2]; ring⟩
  · show φ (g * j (matrixExpGL _ t)) = φ (g * j (RamanujanSelbergGL2.point ⟨(Real.exp (2 * t) • e2) 0, (Real.exp (2 * t) • e2) 1⟩
      ((Real.exp (2 * t) • e2) 2)))
    have a : (⟨(Real.exp (2 * t) • e2) 0, (Real.exp (2 * t) • e2) 1⟩ : ℂ) = 0 := Complex.ext (by simp) (by simp)
    have b : (Real.exp (2 * t) • e2) 2 = Real.exp (2 * t) := by simp
    rw [a, b, expG_diag_eq_point]
end
end GT.ExponentialCoordinates
open GT GT.ExponentialCoordinates AutomorphicRepresentationsGL.Loc in
theorem GT.bH3 : BH3 := by
  intro hC H _ j φ c hc hk he
  obtain ⟨A, B, hA⟩ := cen_exp hc
  have s : ContDiffTwoAlong j φ := sm hA hk fun g => (he g).1
  refine ⟨s, fun g => ?_⟩
  obtain ⟨F, hF1, hF2⟩ := s g
  have R : MatrixGroupCalculus.Rep 2 (fun h => φ (g * j h)) F := ⟨hF1, hF2⟩
  have hf := (he g).1
  obtain ⟨r1, r2, r3⟩ := rel hk R
  obtain ⟨c1, c2⟩ := comm R
  obtain ⟨h1, h2⟩ := cH R hf
  have iE : I • UpperNilpotentE = !![0, I; 0, 0] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp
  have tE := cN R hf 1 (EuclideanSpace.single 0 1) (by simp) (by simp) (by simp)
  have tI := cN R hf I (EuclideanSpace.single 1 1) (by simp) (by simp) (by simp)
  rw [← iE] at tI
  have ev := (he g).2 e2 (by simp)
  have p0 : fh j φ g e2 = φ g := by
    have : RamanujanSelbergGL2.point (⟨e2 0, e2 1⟩ : ℂ) (e2 2) = 1 := by
      have a : (⟨e2 0, e2 1⟩ : ℂ) = (0 : ℝ) * 1 := Complex.ext (by simp) (by simp)
      have b : e2 2 = 1 := by simp
      rw [a, b, ← expN, expG_zero]
    show φ (g * j (RamanujanSelbergGL2.point ⟨e2 0, e2 1⟩ (e2 2))) = φ g
    rw [this, map_one, mul_one]
  have lap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (fh j φ g)
    (EuclideanSpace.basisFun (Fin 3) ℝ)) e2
  simp only [Fin.sum_univ_three, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at lap
  have ev' : -((e2 2 : ℝ) : ℂ) ^ 2 * Δ (fh j φ g) e2 + ((e2 2 : ℝ) : ℂ) * fderiv ℝ (fh j φ g) e2 e2 =
    c * fh j φ g e2 := ev
  have b : e2 2 = 1 := by simp
  rw [b, p0, lap, ofReal_one] at ev'
  rw [casimir_hol_add_casimir_anti R, c1, c2, r1, r2, r3, h1, h2, tE, tI]
  linear_combination ev'
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open NumberField.InfinitePlace.Completion
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
namespace LocalEmbeddingComparison
open Cus
variable {K : Type} [Field K] [NumberField K]
theorem rad_eq : LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ 2 K wt = (adelicUnipotentRadical K (Fin 2) wt).subgroupOf (G1 K (Fin 2)) := Subgroup.ext fun u => by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL, Subgroup.mem_subgroupOf, AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  refine ⟨fun h => ⟨fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eR w), fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eC w), h.map (RingHom.snd _ _)⟩,
    fun h a b hab => ?_⟩
  refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (h.1 w a b hab).trans ?_) (fun w => (h.2.1 w a b hab).trans ?_)
    ((h.2.2 a b hab).trans ?_) <;> simp only [Matrix.one_apply] <;> split_ifs <;> rfl
theorem exQ : ∃ ν E, SymplecticTransfer.IsQ (Γ1 K (Fin 2)) ((adelicUnipotentRadical K (Fin 2) wt).subgroupOf (G1 K (Fin 2))) ν E :=
  rad_eq (K := K) ▸ LocalHarmonicAnalysis.StrongMultiplicityOne₂.quot wt
theorem wt_mem : (adelicUnipotentRadical K (Fin 2) wt).subgroupOf (G1 K (Fin 2)) ∈ 𝒩 K (Fin 2) := ⟨0, ⟨1, by decide⟩, rfl⟩
theorem map_diag' {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a : Aˣ) :
    GeneralLinearGroup.map f (diag a a) = GeneralLinearGroup.scalar (Fin 2) (Units.map f.toMonoidHom a) :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [diag])
def zI (z : (Ad K)ˣ) : IdeleGroup₃ K :=
  ((fun w => Units.map ((ringEquivRealOfIsReal w.2).toRingHom.comp (evI w.1)).toMonoidHom z,
    fun w => Units.map ((ringEquivComplexOfIsComplex w.2).toRingHom.comp (evI w.1)).toMonoidHom z),
    Units.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles₄ K)).toMonoidHom z)
variable {e : G K ≃ₜ* AdelicGLTwo₄ K}
theorem e_diag (hE : IsE e) (z : (Ad K)ˣ) : e (diag z z) = scA (zI z) :=
  Prod.ext (Prod.ext (funext fun w => ((hE _).1 w).trans (map_diag' _ z))
    (funext fun w => ((hE _).2.1 w).trans (map_diag' _ z))) (((hE _).2.2).trans (map_diag' _ z))
theorem cusp_G1 (hE : IsE e) (hS : SanDom) (h1 : ∀ γ, e (GeneralLinearGroup.map (algebraMap K (Ad K)) γ) = rationalToAdelicGL₄ K _ γ)
    {φ : AdelicGLTwo₄ K → ℂ} (hφ : IsAdelicCuspFormGLTwo φ) (μ : Measure (Ad K)) [μ.IsAddHaarMeasure] (D : Set (Ad K))
    (hD : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 K) K) D μ) (y : G1 K (Fin 2)) :
    ∫ x in D, φ (e (n x) * y.1) ∂μ = 0 := by
  obtain ⟨ν, E, q⟩ := exQ (K := K)
  have h0 := hφ.cusp _ wt_mem ν E q y
  obtain ⟨hν, hF, -, -⟩ := q
  have : BorelSpace (Ad K) := ⟨rfl⟩
  obtain ⟨μ₀, a1, a2, a3⟩ := transfer (Phi hE) (Phi_add hE) (AdeleRing.principalSubgroup (𝓞 K) K)
    ((Γ1 K (Fin 2)).subgroupOf _) (Phi_mem hE h1) ν E hν hF
  have f0 : ∫ x in Phi hE ⁻¹' E, φ (e (n x) * y.1) ∂μ₀ = 0 :=
    (a3.setIntegral_preimage_emb (Phi hE).measurableEmbedding (fun u => res1 φ (u.1 * y)) E).trans h0
  refine ((hS K).2 μ₀ μ _ D a2 hD).2.2 _ (hφ.cont.comp ((e.continuous.comp n_cont).mul continuous_const))
    (fun a x => ?_) f0
  rw [n_add, map_mul, ← map_n, h1, mul_assoc]
  exact hφ.inv _ _
end LocalEmbeddingComparison
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open AdelicSymplecticBasics (Pl Fv)
open LocalEmbeddingComparison in
theorem bEnd : BEnd := by
  intro hA hB hC hL hBc hS hCalc h2 h3 K _ _
  obtain ⟨e, he⟩ := hA K
  obtain ⟨-, hj, hR, hX, -⟩ := hB K e he
  have cb : ∀ φ : G K → ℂ, RamanujanSelbergGL2.IsCuspForm φ → φ ≠ 0 → IsAdelicCuspFormGLTwo fun g => φ (e.symm g) :=
    fun φ hF hn => hC hB K e φ he (hBc hS K φ hF hn)
  have key : ∀ (φ : G K → ℂ) v k g, φ (e.symm (g * finitePlaceEmbeddingGL v k)) = φ (e.symm g * RamanujanSelbergGL2.atFin v k) := fun φ v k g => by
    rw [map_mul, ← hj v k, e.symm_apply_apply, atFin_eq]
  have keyR : ∀ (φ : G K → ℂ) (w : InfinitePlace K) (hw : w.IsReal) k g,
      φ (e.symm (g * jR ⟨w, hw⟩ k)) = φ (e.symm g * RamanujanSelbergGL2.atReal hw k) := fun φ w hw k g => by
    rw [map_mul, ← hR ⟨w, hw⟩ k, e.symm_apply_apply, atReal_eq]
  have keyC : ∀ (φ : G K → ℂ) (w : InfinitePlace K) (hw : w.IsComplex) k g,
      φ (e.symm (g * jC ⟨w, hw⟩ k)) = φ (e.symm g * RamanujanSelbergGL2.atComplex hw k) := fun φ w hw k g => by
    rw [map_mul, ← hX ⟨w, hw⟩ k, e.symm_apply_apply, atComplex_eq]
  refine ⟨fun hr => ⟨?_, ?_⟩, fun hs => ?_, fun hs => ?_⟩
  · intro φ hF hn v ϖ B hD hx c hU
    obtain ⟨hc, hu, hx', -, -⟩ := hL K v
    have hb := reps hD hx'
    obtain ⟨U, hl⟩ := hF.level
    have h := (hr _ v B Subtype.val ϖ c (cb φ hF hn) hb ((hu ϖ).2.2 hD.unif)).2 (open_stab he v (hj v) U hl)
      (fun x h g => by rw [key φ]; exact hx x ((hx' x).1.1 h) _) (fun g => by
        simp only [key φ]
        exact (Finset.sum_coe_sort B fun b => φ (e.symm g * RamanujanSelbergGL2.atFin v (n b * diag ϖ 1))).trans (hU _))
    rwa [hc _ _ hb] at h
  · intro φ hF hn v ϖ B hD hk c hT
    obtain ⟨hc, hu, hx', -, hK⟩ := hL K v
    have hb := reps hD hx'
    have h := (hr _ v B Subtype.val ϖ c (cb φ hF hn) hb ((hu ϖ).2.2 hD.unif)).1 (fun k hk' g => by
        obtain ⟨k', rfl⟩ := (hK k).1 hk'
        rw [key φ]; exact hk k' _) (fun g => by
        simp only [key φ]
        rw [Finset.sum_coe_sort B fun b => φ (e.symm g * RamanujanSelbergGL2.atFin v (n b * diag ϖ 1))]
        exact hT _)
    rwa [hc _ _ hb] at h
  · intro φ hF hn w hw hk c hE
    have hcb := cb φ hF hn
    obtain ⟨s, ca⟩ := h2 hCalc (AdelicGLTwo₄ K) (jR ⟨w, hw⟩) (fun g => φ (e.symm g)) c (cen_R hcb _) (fun k hk' g => by
      rw [keyR φ]; exact hk k hk' _) (fun g => by simpa only [keyR φ] using hE (e.symm g))
    rcases hs _ ⟨w, hw⟩ 0 c hcb s (fun θ g => by rw [keyR φ, hk _ (rot_mem θ)]; simp) ca with ⟨x, h1, rfl⟩ | ⟨k, a, b, -⟩
    · simpa using h1
    · simp at b; omega
  · intro φ hF hn w hw hk c hE
    have hcb := cb φ hF hn
    obtain ⟨s, ca⟩ := h3 hCalc (AdelicGLTwo₄ K) (jC ⟨w, hw⟩) (fun g => φ (e.symm g)) c (cen_C hcb _) (fun k hk' g => by
      rw [keyC φ]; exact hk k hk' _) (fun g => by simpa only [keyC φ] using hE (e.symm g))
    obtain ⟨k, t, -, a, b⟩ := hs _ ⟨w, hw⟩ hcb s
    obtain rfl := a fun κ hκ g => by rw [keyC φ]; exact hk κ hκ _
    have h := b 2 2 c ca
    simp only [Int.cast_zero, zero_div, neg_zero, zero_add] at h
    have h' : c = ((1 + t ^ 2 : ℝ) : ℂ) := by
      rw [h]; push_cast; linear_combination (-(t : ℂ) ^ 2) * I_sq
    rw [h']
    exact ⟨ofReal_im _, by rw [ofReal_re]; nlinarith [sq_nonneg t]⟩
open LocalEmbeddingComparison Cus in
theorem isoD : IsoD := fun hB hS K _ _ e φ hE hφ => by
  obtain ⟨h1, -, -, -, -⟩ := hB K e hE
  refine ⟨hφ.cont.comp e.continuous, fun γ g => ?_, fun z => ?_, ?_, ?_, ?_⟩
  · show φ (e (_ * g)) = φ (e g)
    rw [map_mul, h1]
    exact hφ.inv γ _
  · obtain ⟨c, hc⟩ := hφ.cen (zI z)
    exact ⟨c, fun g => by
      show φ (e (diag z z * g)) = c * φ (e g)
      rw [map_mul, e_diag hE, hc]⟩
  · obtain ⟨C, hC⟩ := hφ.bdd
    exact ⟨C, fun g => hC _⟩
  · intro μ _ D hD g
    obtain ⟨c, hc⟩ := hφ.cen (aI (tG (e g)))
    have h := cusp_G1 hE hS h1 hφ μ D hD (pj (e g))
    have : ∀ x, φ (e (n x * g)) = c * φ (e (n x) * (pj (e g)).1) := fun x => by
      have a : e (n x * g) = scA (aI (tG (e g))) * (e (n x) * (pj (e g)).1) := by
        rw [map_mul, ← mul_assoc, AutomorphicRepresentationsGL.adelicScalar_comm, mul_assoc, adelicScalar_mul_normOneProj]
      rw [a, hc]
    simp only [this]
    rw [integral_const_mul, h, mul_zero]
  · intro h
    exact hφ.ne (funext fun g => by simpa using congrFun h (e.symm g))
end GT
end
end
