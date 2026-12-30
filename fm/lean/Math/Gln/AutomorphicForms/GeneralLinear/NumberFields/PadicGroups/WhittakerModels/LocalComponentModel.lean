import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Main

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)
open GeneralLinearForms.Pairs (whittakerModel Left sharp weylUnit)
open GeneralLinearForms.Pairs.Injective (conjRep conjMap mem_conj)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)
open GeneralLinearForms.RankinSelbergDefinitions (transposeInverse₃)
open GeneralLinearForms.Main.Top
namespace CuspWhittakerModels
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {ψ : AddChar (kv v) ℂ}

section
variable {π : Representation ℂ (GLv v n) V}
variable (π) in
def coef (Λ : Module.Dual ℂ V) (x : V) (g : GLv v n) : ℂ := Λ (π g x)
theorem mem_model {W} : W ∈ whittakerModel π ψ ↔ ∃ Λ x, (∀ u y, Uni u → Λ (π u y) = ψ (sup 0 u) * Λ y) ∧ W = coef π Λ x := Iff.rfl
theorem act_coef (Λ : Module.Dual ℂ V) (ν : GLv v n →₀ ℂ) (x : V) : coef π Λ (comb π ν x) = act ν (coef π Λ x) := by
  funext g; simp [act, coef, comb, Finsupp.sum, LinearMap.sum_apply]
theorem left {Λ : Module.Dual ℂ V} (h : ∀ u y, Uni u → Λ (π u y) = ψ (sup 0 u) * Λ y) (x : V) : Left ψ (coef π Λ x) := fun u g hu => by rw [coef, map_mul]; exact h u _ hu
theorem functional {Λ : Module.Dual ℂ V} (h : ∀ x, Left ψ (coef π Λ x)) (u y) (hu : Uni u) : Λ (π u y) = ψ (sup 0 u) * Λ y := by
  simpa [coef] using h y u 1 hu
def inverseTransposeRep (π : Representation ℂ (GLv v n) V) : Representation ℂ (GLv v n) V := π.comp ⟨⟨transposeInverse₃, Pairs.transposeInv_one⟩, Pairs.transposeInv_mul⟩
theorem inverseTransposeRep_irr (h : π.IsIrreducible) : (inverseTransposeRep π).IsIrreducible := by
  let e : Subrepresentation (inverseTransposeRep π) ≃o Subrepresentation π :=
    { toFun := fun U => ⟨U.1, fun g => U.2 (transposeInverse₃ g)⟩
      invFun := fun U => ⟨U.1, fun g => U.2 (transposeInverse₃ g)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder
theorem sharp_mem {W} (h : W ∈ whittakerModel π ψ) : sharp n W ∈ whittakerModel (inverseTransposeRep π) ψ⁻¹ := by
  rw [mem_model] at h
  obtain ⟨Λ, x, h, rfl⟩ := h
  have e x : sharp n (coef π Λ x) = coef (inverseTransposeRep π) (Λ ∘ₗ π (weylUnit _ n.zero_le)) x := funext fun g => by
    rw [Pairs.sharp_eq le_rfl, Pairs.weylUnit_self, mul_one, coef, map_mul]; rfl
  exact mem_model.2 ⟨_, x, functional fun y => e y ▸ (left h y).sharp le_rfl, e x⟩

variable (v n) in
abbrev signs : GLv v n := dg fun i => (-1) ^ i.val
theorem signs_mul : signs v n * signs v n = 1 := by
  rw [Pairs.diag_mul_diag₂]; ext i k; simp [dg, ← mul_pow]
theorem sup_signs (u : GLv v n) : sup 0 (signs v n * u * (signs v n)⁻¹) = -sup 0 u := by
  rw [inv_eq_of_mul_eq_one_right signs_mul, sup, sup, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · simp [dg, ← h.2, pow_succ, mul_right_comm, ← mul_pow]
  · simp
theorem signs_mem {W} (h : W ∈ whittakerModel π ψ) : (fun g => W (signs v n * g)) ∈ whittakerModel π ψ⁻¹ := by
  rw [mem_model] at h
  obtain ⟨Λ, x, h, rfl⟩ := h
  refine mem_model.2 ⟨Λ ∘ₗ π (signs v n), x, fun u y hu => ?_, funext fun g => by rw [coef, map_mul]; rfl⟩
  have := h _ (π (signs v n) y) (Pairs.unipotent_diag_conj hu fun i => (-1) ^ i.val)
  rwa [sup_signs, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, ← AddChar.inv_apply] at this
theorem model_conj (L : Place v) : whittakerModel (conjRep π) L.ψ = (fun w g => conj (w (signs v n * g))) '' whittakerModel π L.ψ := by
  ext W
  rw [← inv_inv L.ψ]
  refine (mem_conj L.inv).trans ⟨?_, ?_⟩
  · rintro ⟨W, h, rfl⟩
    exact ⟨_, signs_mem h, by simp only [← mul_assoc, signs_mul, one_mul]⟩
  · rintro ⟨W, h, rfl⟩
    exact ⟨_, signs_mem (inv_inv L.ψ ▸ h), rfl⟩
theorem model_twist (ξ : (kv v)ˣ →* ℂ) : whittakerModel (Pairs.Twists.twistRep π ξ) ψ = Pairs.twist ξ '' whittakerModel π ψ := by
  have d {u : GLv v n} (hu : Uni u) : GeneralLinearGroup.det u = 1 := Units.ext (Pairs.uni_det hu)
  have e Λ x : Pairs.twist ξ (coef π Λ x) = coef (Pairs.Twists.twistRep π ξ) Λ x := funext fun g => by simp [Pairs.twist, coef, Pairs.Twists.twistRep, mul_comm]
  ext W
  simp only [Set.mem_image, mem_model]
  constructor
  · rintro ⟨Λ, x, h, rfl⟩
    exact ⟨_, ⟨Λ, x, fun u y hu => by simpa [Pairs.Twists.twistRep, d hu] using h u y hu, rfl⟩, e Λ x⟩
  · rintro ⟨_, ⟨Λ, x, h, rfl⟩, rfl⟩
    exact ⟨Λ, x, fun u y hu => by simpa [Pairs.Twists.twistRep, d hu] using h u y hu, e Λ x⟩
end

theorem logNormDet_localEmbedding (x : GLv v n) : RankinSelbergDefinitions.lnd (finitePlaceEmbedding v x : G K n) = Real.log ‖x.val.det‖ := by
  obtain ⟨a, b, c⟩ := (adelicAnalysis_aux_three_holds K n).jF v x
  have e w : RankinSelbergDefinitions.pv w (GeneralLinearGroup.det (finitePlaceEmbedding v x : G K n)).val = (RankinSelbergDefinitions.gv w (finitePlaceEmbedding v x)).val.det := RingHom.map_det ..
  rw [RankinSelbergDefinitions.lnd, (adelic_analysis_logarithm_statement K).fin _ {v} ((RingHom.map_det ..).trans ((congrArg (·.val.det) a).trans det_one)) fun w hw => by rw [e, c w (by simpa using hw)]; simp,
    Finset.sum_singleton, e, b]
variable (K) in
theorem exists_norm (y : ℝ) : ∃ χ, RankinSelbergDefinitions.IsChar χ ∧ ∀ u : Pl K, ⇑(Pairs.loc χ u) = absPow (y * I) ∧ RankinSelbergDefinitions.IsUnramifiedWithValueAt χ u (qs u (y * I)) := by
  have A := adelic_analysis_logarithm_statement K
  let χ : (Ad K)ˣ →* ℂ := ⟨⟨fun a => exp (y * I * RankinSelbergDefinitions.ln a), by simp [show RankinSelbergDefinitions.ln (1 : (Ad K)ˣ) = 0 by simpa using A.mul 1 1]⟩, fun a b => by simp [A.mul, mul_add, exp_add]⟩
  have e (u : Pl K) z : Pairs.loc χ u z = absPow (y * I) z := congrArg (fun x : ℝ => exp (y * I * x)) ((logNormDet_localEmbedding (blockScalarDiagonal 1 z)).trans (by simp [blockScalarDiagonal]))
  refine ⟨χ, ⟨(continuous_const.mul (continuous_ofReal.comp A.cont)).cexp, fun z => (norm_exp _).trans (by simp), fun x => show exp _ = 1 by rw [A.rat]; simp⟩,
    fun u => ⟨funext (e u), fun z j h => (e u z).trans ?_⟩⟩
  rw [absPow, (((adelic_analysis_basis_statement K).nrm u z.val).2.1 j).1 h, Real.log_zpow, EpsilonFactors₂.Loc.residueCpow_eq_exp, ← exp_int_mul]
  congr 1; push_cast; ring

variable [AdeleTopologyProperties K] {f : Form K}
theorem cl_flip (ur : Main.Unramified K) {φ} (h : InCuspidalClass f φ) : InCuspidalClass f fun g => conj (φ (transposeInverse₃ g)) := by
  obtain ⟨c, s, M, hM, l⟩ := h
  have c := s_IwahoriForms_St_barF K _ _ c
  refine ⟨(adelicAnalysis_cusp_holds K _ _).2 (c.cont.comp (everyPlace_unim_holds K _).2.1) (s_GodementJacquet_St_iota K _ _ c.cont ((adelicAnalysis_cusp_holds K _ _).1 c))
    (fun z => (c.cen z⁻¹).imp fun e he x => by rw [Pairs.transposeInv_mul, Pairs.scalarUnit_eq_diagonal_const, Pairs.transposeInv_diag, ← he, Pairs.scalarUnit_eq_diagonal_const]; rfl) (c.bdd.imp fun _ h _ => h _)
    fun h => c.ne (funext fun x => congrFun h (transposeInverse₃ x)), s.mono fun u ⟨a, a1, a2⟩ => ⟨a, a1, ?_⟩, M, hM, fun y g hy => congrArg conj (s_ArchimedeanConverse_levelOfDualFunction K _ M _ l y g hy)⟩
  have r := ur f u a a1
  have := s_GammaMultiplicativity_dualSatakeParametersInverse K _ u _ _ (Proofs₂.ConjugateCuspForms.sat_conj u _ a a2) fun h => by simpa using r 0 (by simpa using h)
  rwa [Multiset.map_map, Multiset.map_congr rfl fun z hz => (by simp [← inv_eq_conj (r z hz)] : _ = id z), Multiset.map_id] at this

variable {π : Representation ℂ (GLv v f.n) V} {i} (c : IsComponent f π i) {L : Place v} (std : IsStandard L.μ L.ψ)
include c
theorem eigen : Eigen f := (s_model K _ _ _ _ _ c).1
theorem component_flip (ur : Main.Unramified K) : IsComponent f (conjRep (inverseTransposeRep π)) (conjMap (LinearMap.funLeft ℂ ℂ transposeInverse₃ ∘ₗ i)) :=
  ⟨Pairs.Injective.conjRep_irr (inverseTransposeRep_irr c.irr), fun h x g => congrArg conj ((c.comm (transposeInverse₃ h) x (transposeInverse₃ g)).trans (by
    rw [← Proofs₂.InverseTranspose₂.inverseTranspose_jFin adelicAnalysis_aux_three_holds, ← Pairs.transposeInv_mul]; rfl)), fun x hx => cl_flip ur (c.cl x hx)⟩
theorem centre : ∃ ω : (kv v)ˣ →* ℂ, (∀ z, ‖ω z‖ = 1) ∧ ∀ z x, π (blockScalarDiagonal f.n z) x = ω z • x := by
  obtain ⟨η, hη⟩ := Pairs.Twists.exists_centre f
  refine ⟨Pairs.loc η v, fun z => hη.1.abs _, fun z x => ?_⟩
  by_cases x0 : x = 0
  · simp [x0]
  exact GodementJacquetLocalFactors.Model.inj c (funext fun g => by rw [c.comm, Pairs.Twists.centre hη (c.cl x x0), map_smul]; rfl)
include std
theorem model_eq : whittakerModel π L.ψ = Pairs.model f L.ψ := by
  simpa only [Pairs.mulShift_one'] using (Pairs.models K v L std f (eigen c) 1).2.1 _ _ _ c
theorem eq_model {A : Space L f.n} {Λ} (h : Set.BijOn (coef π Λ) Set.univ A.W) : ↑A.W = whittakerModel π L.ψ := by
  have le : ↑A.W ⊆ whittakerModel π L.ψ := fun w hw => let ⟨x, _, e⟩ := h.surjOn hw
    mem_model.2 ⟨Λ, x, functional fun y => (A.whittaker _ (h.mapsTo (Set.mem_univ y))).1.1, e.symm⟩
  obtain ⟨w, hw, w0⟩ := (Submodule.ne_bot_iff _).1 A.ne
  have m := (Pairs.models K v L std f (eigen c) 1).2.2
  simp only [Pairs.mulShift_one', ← model_eq c std] at m
  refine le.antisymm ((m w (le hw)).2.1 w0 ▸ ?_)
  rintro _ ⟨ν, rfl⟩
  exact A.move w hw ν
theorem exists_space (P : Pairs.Premises K) : ∃ (A : Space L f.n) (Λ : Module.Dual ℂ V), Set.BijOn (coef π Λ) Set.univ A.W := by
  have ur := P.2.2.2.1.1.1
  obtain ⟨ne, -, m⟩ := Pairs.models K v L std f (eigen c) 1
  simp only [Pairs.mulShift_one', ← model_eq c std] at ne m
  obtain ⟨W, hW, x0⟩ := ne
  obtain ⟨Λ, x, h, rfl⟩ := mem_model.1 hW
  let T : V →ₗ[ℂ] GLv v f.n → ℂ := LinearMap.pi fun g => Λ ∘ₗ π g
  have e : ↑(LinearMap.range T) = whittakerModel π L.ψ := Set.Subset.antisymm (by rintro _ ⟨y, rfl⟩; exact mem_model.2 ⟨Λ, y, h, rfl⟩) ((m _ hW).2.1 x0 ▸ by
    rintro _ ⟨ν, rfl⟩
    exact ⟨_, act_coef Λ ν x⟩)
  obtain ⟨ω, ω1, hω⟩ := centre c
  refine ⟨⟨LinearMap.range T, f.pos, (Submodule.ne_bot_iff _).2 ⟨_, ⟨x, rfl⟩, x0⟩, fun w hw => ⟨(m w (e.le hw)).1, (m w (e.le hw)).2.2 P.1 P.2.1 ur⟩, ?_, fun w hw => e.ge ?_, ω, ω1, ?_⟩,
    Λ, fun y _ => ⟨y, rfl⟩, Function.Injective.injOn ((injective_iff_map_eq_zero T).2 fun y hy => by_contra fun y0 => x0 (funext fun g => ?_)), fun _ a => a.imp fun _ e => ⟨trivial, e⟩⟩
  · rintro _ ⟨y, rfl⟩ ν
    exact ⟨_, act_coef Λ ν y⟩
  · rw [model_eq c std, ← model_eq (component_flip c ur) std, ← inv_inv L.ψ]
    exact (mem_conj L.inv).2 ⟨_, sharp_mem (e.le hw), rfl⟩
  · rintro _ ⟨y, rfl⟩ z g
    show Λ (π _ y) = _ * Λ (π g y)
    rw [map_mul, Module.End.mul_apply, hω, map_smul, smul_eq_mul]
  · refine (GodementJacquetLocalFactors.Model.span_top c.irr y0).ge.trans (Submodule.span_le (p := LinearMap.ker Λ).2 ?_) Submodule.mem_top
    rintro _ ⟨g, rfl⟩
    exact congrFun hy g

end CuspWhittakerModels
end GeneralLinearForms.LocalBijection
