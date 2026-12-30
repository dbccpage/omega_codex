import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.InducedExponents
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
open NumberField Matrix Filter Topology
open scoped ContDiff Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.CuspFormTwists
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt)
section loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H] {V V' : Submodule ℂ (H → ℂ)} {j : GL (Fin n) 𝕜 →* H}
theorem ind_mul {χ χ' : Fin n → 𝕜 → ℂ} (c c' : 𝕜 →* ℂ) (hc : ∀ x, x ≠ 0 → c x * c' x = 1)
    (s : ContDiffOn ℝ ∞ c {x | x ≠ 0}) (s' : ContDiffOn ℝ ∞ c' {x | x ≠ 0}) (C : H →* ℂ)
    (hj : ∀ g, C (j g) = c g.val.det) (hV : ∀ φ ∈ V, (C : H → ℂ) * φ ∈ V') (e : ∀ a x, x ≠ 0 → c x * χ a x = χ' a x)
    (h : ∃ P ≤ Submodule.span ℂ (principalSeriesKFinite χ), IsGK P ∧ Maps j P V) : ∃ P ≤ Submodule.span ℂ (principalSeriesKFinite χ'), IsGK P ∧ Maps j P V' := by
  obtain ⟨P, a, b, m⟩ := h
  have g := LocalHarmonicAnalysis.Lr.P.isGK_map_mulFn (charCompDet c) (smoothG_cdet s) b
  refine ⟨P.map (mulFn (charCompDet c)), ?_, g, maps_mul (charCompDet c) (charCompDet c') (fun g => hc _ g.det_ne_zero) (smoothG_cdet s') (smoothG_cdet s)
    C hj hV (fun f hf => (g f hf).1) ?_ (fun f hf => ⟨f, hf, rfl⟩) m⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact span_map (mulFn _) (fun f hf => mem_prin_congr e (cdet_mul_mem_prin s hf)) f (a hf)
  · rintro _ ⟨f, hf, rfl⟩
    rwa [show ⇑(charCompDet c') * mulFn (charCompDet c) f = f from funext fun x => by
      simp only [Pi.mul_apply, mulFn, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← mul_assoc, mul_comm (charCompDet c' x), cdet_apply_eq_det, cdet_apply_eq_det, hc _ x.det_ne_zero, one_mul]]
theorem sc1 {χ : Fin 1 → 𝕜 → ℂ} {f} (hf : f ∈ Submodule.span ℂ (principalSeriesKFinite χ)) (y : 𝕜ˣ) (x) :
    f (x * GeneralLinearGroup.scalar _ y) = χ 0 y * f x := by
  simpa using span_scalar (fun _ h => h) hf y x
theorem cc1 {j : GL (Fin 1) 𝕜 →* H} {χ : Fin 1 → 𝕜 → ℂ} (c : 𝕜 →* ℂ) (s : ContDiffOn ℝ ∞ c {x | x ≠ 0})
    (e0 : ∀ x, χ 0 x = c x) (om : 𝕜ˣ →* ℂ) (hV : ∀ φ ∈ V, ∀ z g, φ (g * j (GeneralLinearGroup.scalar _ z)) = om z * φ g)
    (h : ∃ P ≤ Submodule.span ℂ (principalSeriesKFinite χ), IsGK P ∧ Maps j P V) :
    (∀ (z : 𝕜) (y : 𝕜ˣ), y.val = NormedSpace.exp z → om y = c y) ∧ om (-1) = c (-1) := by
  obtain ⟨P, a, -, T, t1, f, hf, t2⟩ := h
  obtain ⟨g, hg⟩ := Function.ne_iff.1 t2
  refine ⟨fun z y hy => ?_, ?_⟩
  · let u : ℝ → 𝕜ˣ := fun t => (NormedSpace.isUnit_exp (t • z)).unit
    have uv : ∀ t, (u t).val = NormedSpace.exp (t • z) := fun t => rfl
    have u1 : ∀ s t, u (s + t) = u s * u t := fun s t => Units.ext (by
      rw [Units.val_mul, uv, uv, uv, add_smul, NormedSpace.exp_add])
    have u0 : u 0 = 1 := Units.ext (by simp [uv])
    have e : ∀ t, matrixExpGL (diagonal fun _ : Fin 1 => z) t = GeneralLinearGroup.scalar _ (u t) := fun t => Units.ext (by
      rw [expG_val, ← diagonal_smul, exp_diagonal]
      ext i k; simp [uv, GeneralLinearGroup.scalar, diagonal_apply, Pi.exp_def])
    have cd : DifferentiableAt ℝ (fun t => c (u t)) 0 :=
      ((s.contDiffAt (isOpen_ne.mem_nhds (u 0).ne_zero)).differentiableAt (by simp)).comp 0
        (f := fun t : ℝ => NormedSpace.exp (t • z)) (hasDerivAt_exp_smul_const z 0).differentiableAt
    have fs : ∀ x t, f (x * matrixExpGL (diagonal fun _ : Fin 1 => z) t) = c (u t) * f x := fun x t => by
      rw [e, sc1 (a hf), e0]
    have d := (t1 f hf).2.2 (diagonal fun _ => z) g
    rw [show lieDerivativeAlong _ _ f = deriv (fun t => c (u t)) 0 • f from funext fun x => lD_eq_of_hasDerivAt (by
      simp only [fs]; exact cd.hasDerivAt.mul_const _), map_smul] at d
    simp only [e, hV _ (t1 f hf).1] at d
    have := hom_eq (h := fun t => om (u t)) (by simp [u1]) (by simp [u1]) (by simp [u0]) (by simp [u0])
      (by simpa [mul_assoc, show T f g ≠ 0 from hg] using d.mul_const (T f g)⁻¹) cd.hasDerivAt 1
    rwa [show u 1 = y from Units.ext (by simp [uv, hy])] at this
  · have k : GeneralLinearGroup.scalar (Fin 1) (-1 : 𝕜ˣ) ∈ UnitaryMaximalCompact 𝕜 (Fin 1) := mem_unitaryMaximalCompact.2 (by
      ext i k; obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim k 0
      simp [GeneralLinearGroup.scalar, Matrix.mul_apply])
    have := congrFun ((t1 f hf).2.1 _ k) g
    rw [show rt (GeneralLinearGroup.scalar (Fin 1) (-1 : 𝕜ˣ)) f = c (-1) • f from funext fun x => by
      simpa [rt, e0] using sc1 (a hf) (-1) x, map_smul] at this
    simp only [rt, hV _ (t1 f hf).1, Pi.smul_apply, smul_eq_mul] at this
    exact (mul_right_cancel₀ hg this).symm
end loc
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem cusp_mul (c : Hecke K) {φ} (h : φ ∈ c.cusp.1) (x g : GA K (Fin 1)) : φ (g * x) = c.χ (adelicDet x) * φ g := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  simp [AutomorphicRepresentationsGL.adelicDet_mul]; ring
theorem ind_char {c : Hecke K} {e u l z} (h : Ind c.cusp e u l z) : (∀ w (y : ℝˣ), (c.re w y : ℂ) = chR (e w 0) (u w 0) y) ∧
    ∀ w (y : ℂˣ), (c.co w y : ℂ) = chC (l w 0) (z w 0) y := by
  refine ⟨fun w y => ?_, fun w y => ?_⟩
  · obtain ⟨a, b⟩ := cc1 (realCharHom (e w 0) (u w 0)) (contDiffOn_realCharHom _ _) (fun x => (realCharHom_apply _ _ _).symm)
      ((Units.coeHom ℂ).comp (c.re w)) (fun φ hφ z g => by rw [cusp_mul c hφ, hecke_det_realInclusion]; rfl) (h.1 w)
    rw [← realCharHom_apply]
    rcases y.ne_zero.lt_or_gt with p | p
    · have := a (Real.log (-y)) (-y) (by rw [← Real.exp_eq_exp_ℝ, Real.exp_log (by linarith)]; simp)
      rw [show y = -1 * -y by simp, map_mul, Units.val_mul, Units.val_mul, map_mul, ← this, ← show _ = realCharHom _ _ ((-1 : ℝˣ) : ℝ) from b]
      rfl
    · exact a (Real.log y) y (by rw [← Real.exp_eq_exp_ℝ, Real.exp_log p])
  · exact (cc1 (complexCharHom (l w 0) (z w 0)) (contDiffOn_complexCharHom _ _) (fun x => rfl) ((Units.coeHom ℂ).comp (c.co w))
      (fun φ hφ z g => by rw [cusp_mul c hφ, hecke_det_complexInclusion]; rfl) (h.2 w)).1 (Complex.log y) y
      (by rw [← Complex.exp_eq_exp_ℂ, Complex.exp_log y.ne_zero])
def cH (c : Hecke K) : GA K (Fin n) →* ℂ := (Units.coeHom ℂ).comp (c.χ.comp AutomorphicRepresentationsGL.adelicDetHom)
theorem cH_apply₂ (c : Hecke K) (g : GA K (Fin n)) : cH c g = c.χ (adelicDet g) := rfl
theorem tw_mem (π : Cusp K (Fin n)) (c : Hecke K) {φ} (h : φ ∈ π.1) : (fun g => φ g * c.χ (adelicDet g)) ∈ (π.tw c).1 := by
  rw [Cusp.tw_val]; exact ⟨φ, h, funext fun g => mul_comm _ _⟩
theorem tw_mem' (π : Cusp K (Fin n)) (c : Hecke K) : ∀ φ ∈ π.1, (cH c : _ → ℂ) * φ ∈ (π.tw c).1 := fun φ h => by
  rw [Cusp.tw_val]; exact ⟨φ, h, rfl⟩
theorem cH_jR (c : Hecke K) (w) (g : GL (Fin n) ℝ) : cH c (jR w g) = c.re w (GeneralLinearGroup.det g) := by
  rw [cH_apply₂, adelicDet_realEmbedding, hecke_det_realInclusion]
theorem cH_jC (c : Hecke K) (w) (g : GL (Fin n) ℂ) : cH c (jC w g) = c.co w (GeneralLinearGroup.det g) := by
  rw [cH_apply₂, adelicDet_complexEmbedding, hecke_det_complexInclusion]
theorem ind_tw {π : Cusp K (Fin n)} {c : Hecke K} {e u l z e' u' l' z'} (h : Ind π e u l z) (h' : Ind c.cusp e' u' l' z') :
    Ind (π.tw c) (fun w i => e w i + e' w 0) (fun w i => u w i + u' w 0) (fun w i => l w i + l' w 0)
      fun w i => z w i + z' w 0 := by
  obtain ⟨a, b⟩ := ind_char h'
  refine ⟨fun w => ind_mul (realCharHom (e' w 0) (u' w 0)) (realCharHom (e' w 0) (-u' w 0)) (fun x hx => ?_) (contDiffOn_realCharHom _ _) (contDiffOn_realCharHom _ _) (cH c)
    (fun g => by rw [cH_jR, a, realCharHom_apply]; rfl) (tw_mem' π c) (fun i x hx => ?_) (h.1 w),
    fun w => ind_mul (complexCharHom (l' w 0) (z' w 0)) (complexCharHom (-l' w 0) (-z' w 0)) (fun x hx => ?_) (contDiffOn_complexCharHom _ _) (contDiffOn_complexCharHom _ _) (cH c)
    (fun g => by rw [cH_jC, b]; rfl) (tw_mem' π c) (fun i x hx => ?_) (h.2 w)⟩
  · rw [realCharHom_apply, realCharHom_apply, chR_mul _ _ _ _ hx, realChar_congr_mod_two (e' := 0) (by omega) (add_neg_cancel _) hx]; simp [chR]
  · rw [realCharHom_apply, mul_comm, chR_mul _ _ _ _ hx]
  · exact (chC_mul _ _ _ _ hx).trans (by simp [chC])
  · exact (chC_mul _ _ _ _ hx).trans (by simp [add_comm])
theorem maps_triv {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] {V V' : Submodule ℂ (H → ℂ)} {j : GL (Fin n) 𝕜 →* H}
    (C : H →* ℂ) (hj : ∀ g, C (j g) = 1) (hV : ∀ φ ∈ V, (C : H → ℂ) * φ ∈ V') {M} (h : ShintaniLocalBaseChange.Comp j V M) : ShintaniLocalBaseChange.Comp j V' M :=
  have s : SmoothG (1 : GL (Fin n) 𝕜 →* ℂ) := ⟨fun _ => 1, contDiffOn_const, fun _ => rfl⟩
  ⟨h.1, maps_mul 1 1 (fun _ => by simp) s s C hj hV (fun f hf => (h.1.1 f hf).1)
    (fun f hf => by convert hf; ext; simp) (fun f hf => by convert hf; ext; simp) h.2⟩
theorem same_tw {π π' : Cusp K (Fin n)} (h : SameInf π π') {η : Hecke K} (t : ∀ x, η.χ (x, 1) = 1) : SameInf π (π'.tw η) :=
  ⟨fun w => (h.1 w).imp fun _ m => ⟨m.1, maps_triv (cH η) (fun g => by rw [cH_jR]; exact congrArg Units.val (t _))
    (tw_mem' π' η) m.2⟩, fun w => (h.2 w).imp fun _ m => ⟨m.1, maps_triv (cH η)
      (fun g => by rw [cH_jC]; exact congrArg Units.val (t _)) (tw_mem' π' η) m.2⟩⟩
theorem unit_triv {η : Hecke K} (t : ∀ x, η.χ (x, 1) = 1) : η.cusp.Unitary :=
  η.unitary_of (by rw [show η.χ (aI 1) = 1 from t _]; simp)
theorem ex_sc (F : FacEx) (Cr : CrudeSatakeBound) {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) : ∃ φ ∈ π.1, IsSmoothBoundedCuspidal φ ∧ φ 1 ≠ 0 := by
  obtain ⟨D⟩ := C4.exDat F Cr hn hn u u
  obtain ⟨-, s, w, -, w1, -, f⟩ := F K n π true hn u
  choose W a b using fun v => (D.g v).one
  let W' := fun v => if v ∈ D.S then W v else D.W v
  have o : ∀ v, W' v 1 = 1 := fun v => by
    by_cases h : v ∈ D.S
    · simp [W', h, b]
    · simp [W', h, cs_one (D.w v h).2]
  obtain ⟨φ, m, c, e⟩ := f π u s W' ⟨fun v => by
    by_cases h : v ∈ D.S
    · simpa [W', h, ψb] using a v
    · simpa [W', h, ψb] using (D.w v h).1, D.S.eventually_cofinite_notMem.mono fun v h =>
      ⟨o v, fun k hk g => by simpa [W', h] using cs_K (D.w v h).2 hk g⟩⟩
  have : φ ≠ 0 := fun z => by
    have := congrFun e 1
    simp [z, PartialWhittakerCoefficient, pW, w1, o] at this
  obtain ⟨g, hg⟩ := Function.ne_iff.1 this
  exact ⟨rt g φ, π.rinv g _ m, (L2.inv K n φ c).2.2.1 g, by simpa [rt] using hg⟩
end RankinSelbergTheory.CuspFormTwists
