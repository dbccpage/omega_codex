import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonTransport.GeneralLinearMaps
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalEquationTransport

instance maximalCompact_borelSpace (x : LocalCorrespondence.LF) (n : ℕ) : BorelSpace (RamanujanSelberg.KO x.v n) := ⟨rfl⟩

structure Good {x y : LocalCorrespondence.LF} (e : y.K ≃+* x.K) : Prop where
  c : Continuous e
  cs : Continuous e.symm
  n : ∀ a, ‖e a‖ = ‖a‖
  v : ∀ a, Valued.v (e a) = Valued.v a
  q : x.q = y.q

theorem mapGL_mem_integralGL {x y : LocalCorrespondence.LF} (f : x.K ≃+* y.K) (hf : ∀ a, Valued.v (f a) = Valued.v a) {m : ℕ} (g : x.G m)
    (hg : g ∈ RamanujanSelberg.KO x.v m) : mG f m g ∈ RamanujanSelberg.KO y.v m := by
  obtain ⟨k, rfl⟩ := hg
  let i : x.v.adicCompletionIntegers x.F →+* y.v.adicCompletionIntegers y.F :=
    (f.toRingHom.comp (x.v.adicCompletionIntegers x.F).subtype).codRestrict _ (fun a => by
      change f (a : x.K) ∈ y.v.adicCompletionIntegers y.F
      have := a.2
      rw [HeightOneSpectrum.mem_adicCompletionIntegers] at this ⊢
      rw [hf]; exact this)
  exact ⟨Matrix.GeneralLinearGroup.map i k, Units.ext (Matrix.ext fun a b => rfl)⟩

section gen
variable {x y : LocalCorrespondence.LF} {e : y.K ≃+* x.K}

theorem Good.vs (h : Good e) (a : x.K) : Valued.v (e.symm a) = Valued.v a := by
  rw [← h.v (e.symm a), e.apply_symm_apply]

def hE (h : Good e) : y.K ≃ₜ x.K := ⟨e.toEquiv, h.c, h.cs⟩
def eM (h : Good e) : y.K ≃ᵐ x.K := (hE h).toMeasurableEquiv
theorem eM_symm_apply (h : Good e) (a : x.K) : (eM h).symm a = e.symm a := rfl

def kE (h : Good e) (m : ℕ) : RamanujanSelberg.KO x.v m ≃ₜ* RamanujanSelberg.KO y.v m where
  toFun g := ⟨mG e.symm m g, mapGL_mem_integralGL (x := x) (y := y) e.symm h.vs (m := m) g.1 g.2⟩
  invFun g := ⟨mG e m g, mapGL_mem_integralGL (x := y) (y := x) e h.v (m := m) g.1 g.2⟩
  left_inv g := Subtype.ext (mG_apply_symm_apply e g.1)
  right_inv g := Subtype.ext (mG_symm_apply_apply e g.1)
  map_mul' a b := Subtype.ext (map_mul _ _ _)
  continuous_toFun := ((continuous_mapGL₂ e.symm h.cs).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_mapGL₂ e h.c).comp continuous_subtype_val).subtype_mk _

def integralSubgroupMeasurableEquiv (h : Good e) (m : ℕ) : RamanujanSelberg.KO x.v m ≃ᵐ RamanujanSelberg.KO y.v m := (kE h m).toHomeomorph.toMeasurableEquiv

theorem integralGLEquiv_apply (h : Good e) (m : ℕ) (k : RamanujanSelberg.KO x.v m) : ((integralSubgroupMeasurableEquiv h m k) : y.G m) = mG e.symm m k := rfl

def pD (h : Good e) (D : LocalCorrespondence.Ms x) : LocalCorrespondence.Ms y where
  ψ := D.ψ.compAddMonoidHom e.toAddMonoidHom
  cont := D.cont.comp h.c
  ne := by
    intro hc; apply D.ne
    refine DFunLike.ext _ _ fun b => ?_
    have := congrArg (fun χ : AddChar y.K Circle => χ (e.symm b)) hc
    simp only [AddChar.compAddMonoidHom_apply, AddChar.one_apply] at this
    rw [AddChar.one_apply]; simpa using this
  dx := D.dx.map (eM h).symm
  haar := by have := D.haar; exact e.symm.toAddEquiv.isAddHaarMeasure_map D.dx h.cs h.c
  self := by
    have h1 : (D.dx.map (eM h).symm) {a : y.K | ‖a‖ ≤ 1} = D.dx {a | ‖a‖ ≤ 1} := by
      rw [MeasurableEquiv.map_apply]
      congr 1; ext b
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, eM_symm_apply]
      rw [← h.n (e.symm b), e.apply_symm_apply]
    have h2 : (D.dx.map (eM h).symm) {b : y.K | ∀ a : y.K, ‖a‖ ≤ 1 →
        D.ψ.compAddMonoidHom e.toAddMonoidHom (a * b) = 1} = D.dx {b | ∀ a, ‖a‖ ≤ 1 → D.ψ (a * b) = 1} := by
      rw [MeasurableEquiv.map_apply]
      congr 1; ext b
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, eM_symm_apply, AddChar.compAddMonoidHom_apply]
      constructor
      · intro H a ha
        have := H (e.symm a) (by rw [← h.n, e.apply_symm_apply]; exact ha)
        simpa using this
      · intro H a ha
        have := H (e a) (by rw [h.n]; exact ha)
        change D.ψ (e (a * e.symm b)) = 1
        rw [map_mul, e.apply_symm_apply]; exact this
    rw [h1, h2]; exact D.self
  ϖ := Units.map e.symm.toRingHom.toMonoidHom D.ϖ
  unif := by
    show Valued.v (e.symm (D.ϖ : x.K)) = _
    rw [h.vs]; exact D.unif
  dk m := (D.dk m).map (integralSubgroupMeasurableEquiv h m)
  haarK m := by have := D.haarK m; exact ContinuousMulEquiv.isHaarMeasure_map (D.dk m) (kE h m)

theorem pD_psi_apply (h : Good e) (D : LocalCorrespondence.Ms x) (a : y.K) : (pD h D).ψ a = D.ψ (e a) := rfl

theorem int_pi (h : Good e) (D : LocalCorrespondence.Ms x) {ι : Type} [Fintype ι] (G : (ι → y.K) → ℂ) :
    ∫ u, G u ∂Measure.pi (fun _ : ι => (pD h D).dx) =
      ∫ v, G (fun i => e.symm (v i)) ∂Measure.pi (fun _ : ι => D.dx) := by
  have := D.haar
  have : SigmaFinite (D.dx.map (eM h).symm) := by have := (pD h D).haar; exact (inferInstance : SigmaFinite (pD h D).dx)
  have hm : Measure.pi (fun _ : ι => (pD h D).dx) =
      (Measure.pi fun _ : ι => D.dx).map (MeasurableEquiv.piCongrRight fun _ : ι => (eM h).symm) :=
    (Measure.pi_map_pi (fun _ => (eM h).symm.measurable.aemeasurable)).symm
  rw [hm, integral_map_equiv]
  rfl

theorem norm_det (h : Good e) {m : ℕ} (g : y.G m) : ‖(mG e m g).val.det‖ = ‖g.val.det‖ := by
  rw [mG_val_eq_map, det_map, h.n]

theorem unipotentQuotientIntegral_pullback (h : Good e) (D : LocalCorrespondence.Ms x) {m : ℕ} (f : x.G m → ℂ) (f' : y.G m → ℂ)
    (hf : ∀ g, f' g = f (mG e m g)) : LocalCorrespondence.iwasawaIntegral₂ (pD h D) f' = LocalCorrespondence.iwasawaIntegral₂ D f := by
  have hf' : f' = fun g => f (mG e m g) := funext hf
  subst hf'
  unfold LocalCorrespondence.iwasawaIntegral₂
  rw [h.q]
  refine tsum_congr fun a => ?_
  congr 1
  rw [show (pD h D).dk m = (D.dk m).map (integralSubgroupMeasurableEquiv h m) from rfl, integral_map_equiv]
  congr 1; funext k
  rw [ev_comp, map_mul']
  congr 2
  · ext i j
    rw [Matrix.map_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    split_ifs
    · rw [show (pD h D).ϖ = Units.map e.symm.toRingHom.toMonoidHom D.ϖ from rfl, ← map_zpow]
      exact congrArg _ (e.apply_symm_apply _)
    · exact congrArg _ (map_zero e)
  · rw [integralGLEquiv_apply, ← mG_val_eq_map, mG_apply_symm_apply]
end gen
end ArtinGaloisProofs.LocalEquationTransport
