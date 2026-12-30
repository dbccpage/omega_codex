import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.ArchimedeanBound
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter Topology Set
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW

theorem ofForm_ex (hComp : ArtinGalois.LocalGlobalCompatibilityInputs.Comp) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (h : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) (hf : ArtinGalois.Aut.Sph f.φ) : ∃ φ, ArtinGalois.Par.OfForm r f φ := by
  obtain ⟨_, θ, hθ, -⟩ := (hComp a ε r h F (ArtinGalois.Par.single f) (fun _ => hf)).1
  exact ⟨θ ⟨0, Nat.one_pos⟩, hθ _⟩

theorem member_sph {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) {e : ℕ} {t : Tw.Dat} {f : RamanujanSelberg.Form k}
    (h : Tw.Member e t f) : ArtinGalois.Aut.Sph f.φ := by
  unfold ArtinGalois.Aut.Sph
  rw [Filter.eventually_cofinite]
  apply (Tw.S.finite_toSet).subset
  intro v hv
  by_contra hS
  exact hv ⟨t ⟨v, hS⟩, h.2.2.1 ⟨v, hS⟩⟩

theorem one_le_fprod {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction _ (fun y : ℝ => 1 ≤ y) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl h

theorem prod_le_prod_sup {ι : Type} [DecidableEq ι] (s t : Finset ι) (hst : s ⊆ t) (f : ι → ℝ)
    (h : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_fprod _ _ (fun i hi => h i (Finset.mem_sdiff.mp hi).1)
  have h2 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => by linarith [h i (hst hi)]
  nlinarith

theorem bdFin_of (hcl : ArtinGaloisProofs.a12_wt.CondLow) : ArtinGaloisProofs.a12_wt.BdFin := by
  classical
  intro hep hit hsp haw hsl hfc hnp hlo hco hms htf heg ht hc hb hct hcd he1 he2 has hl1 k _ _ k' L K _ _ hS T gc hk R
    Tw n hN hR
  obtain ⟨E, hE⟩ := hcl hep hit hsp haw hsl hfc hnp hlo hco hms htf heg ht hc hb hct hcd he1 he2 has hl1 k hk Tw R hR
  set QE : ℝ := ∏ v ∈ Tw.Sf, RamanujanSelberg.q v ^ E with hQE
  have hQE1 : 1 ≤ QE := one_le_fprod _ _ (fun v _ => one_le_pow₀ (q_one_le v))
  refine ⟨QE, fun i π s hr hs0 hs1 => ?_⟩
  have hσ1 : s.re ≤ 1 := by
    have : th R ≤ 1 := by unfold th; rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hT : 0 < Tw.T i.1 ^ (base T).rank π := by
    apply pow_pos
    show 0 < ∏ w ∈ Tw.Sd, RamanujanSelberg.q w ^ i.1
    exact Finset.prod_pos fun w _ => pow_pos (lt_of_lt_of_le one_pos (q_one_le w)) _
  set Cf : ℝ := (∏ᶠ v, RamanujanSelberg.q v ^ aExp π.out.1 v : ℝ) with hCf
  set Mx : ℝ := max (Tw.T i.1 ^ (base T).rank π) Cf with hMx
  have hMx0 : 0 < Mx := lt_of_lt_of_le hT (le_max_left _ _)
  have hRHS : 0 ≤ QE * Mx ^ (-(Tw.N * s.re)) := by positivity
  unfold ArtinGalois.AsaiFamilyMasses.eps
  split_ifs with hm
  swap
  · simpa using hRHS
  have hmem : Tw.Member i.1 hm.choose hm.choose_spec.2.choose := hm.choose_spec.2.choose_spec
  set f₀ := hm.choose_spec.2.choose with hf₀
  unfold ArtinGalois.AsaiFamilyMasses.epsF
  split_ifs with he
  swap
  · simpa using hRHS
  obtain ⟨a, ε, r, hIsL⟩ := ht.llc.2.2.1
  have hsf : ArtinGalois.Aut.Sph f₀.φ := member_sph Tw hmem
  have hsg : ArtinGalois.Aut.Sph π.out.1.φ := π.out.2.1
  obtain ⟨φ, hφ⟩ := ofForm_ex ht.comp hIsL f₀ hsf
  obtain ⟨ψ, hψ⟩ := ofForm_ex ht.comp hIsL π.out.1 hsg
  obtain ⟨η, hη⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_tensor_family₃ φ ψ
  obtain ⟨Dψ, hD⟩ := (hlo.2.2 k).1
  let Φ : ∀ v : RamanujanSelberg.Pl k, (LocalCorrespondence.lf v).W := fun v => ((ht.llc.2.1.1 (LocalCorrespondence.lf v)).2.2).choose
  have hΦ : ArtinGalois.Par.IsGeometricFrobeniusFamily Φ := fun v => ((ht.llc.2.1.1 (LocalCorrespondence.lf v)).2.2).choose_spec
  have hval := he.choose_spec a ε r hIsL φ ψ η Dψ Φ hφ hψ hη hD hΦ (1 / 2 + s)
  rw [← hval]
  have hab := ht.epsAbs a ε r hIsL k f₀ π.out.1 η Dψ Φ hsf hsg (Or.inr ⟨φ, ψ, hφ, hψ, hη⟩) hD hΦ
  rw [hab.2 (1 / 2 + s)]
  have hloc := hE a ε r hIsL i.1 hm.choose f₀ π.out.1 φ ψ η hmem π.out.2 hr hφ hψ hη
  have hfin : {v | weilDeligneArtinConductor ε (η.fin v) ≠ 0}.Finite := by
    have := hab.1
    rw [Filter.eventually_cofinite] at this
    exact this.subset fun v hv h0 => hv h0.1
  set U : Finset (RamanujanSelberg.Pl k) := hfin.toFinset ∪ Tw.Sf ∪ Tw.Sd with hU
  have hA1 : ∀ v, (1 : ℝ) ≤ RamanujanSelberg.q v ^ weilDeligneArtinConductor ε (η.fin v) := fun v => one_le_pow₀ (q_one_le v)
  have hP : (∏ᶠ v, RamanujanSelberg.q v ^ weilDeligneArtinConductor ε (η.fin v) : ℝ) = ∏ v ∈ U, RamanujanSelberg.q v ^ weilDeligneArtinConductor ε (η.fin v) := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    have : weilDeligneArtinConductor ε (η.fin v) ≠ 0 := fun h0 => hv (by simp [h0])
    simp [hU, this]
  have hCfU : Cf = ∏ v ∈ U, RamanujanSelberg.q v ^ aExp π.out.1 v := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    have h0 : aExp π.out.1 v ≠ 0 := fun h0 => hv (by simp [h0])
    by_cases hvf : v ∈ Tw.Sf
    · simp [hU, hvf]
    · have := hloc.2.1 v hvf
      have hpos : 0 < Tw.N * aExp π.out.1 v := Nat.mul_pos (Nat.pos_of_ne_zero (by rw [hN]; omega))
        (Nat.pos_of_ne_zero h0)
      have : weilDeligneArtinConductor ε (η.fin v) ≠ 0 := by omega
      simp [hU, this]
  set P : ℝ := ∏ v ∈ U, RamanujanSelberg.q v ^ weilDeligneArtinConductor ε (η.fin v) with hPdef
  have hP1 : 1 ≤ P := one_le_fprod _ _ (fun v _ => hA1 v)
  have hTP : (Tw.T i.1 ^ (base T).rank π) ^ Tw.N ≤ P := by
    have e1 : (Tw.T i.1 ^ (base T).rank π) ^ Tw.N = ∏ w ∈ Tw.Sd, RamanujanSelberg.q w ^ (Tw.N * π.out.1.n * i.1) := by
      show ((∏ w ∈ Tw.Sd, RamanujanSelberg.q w ^ i.1) ^ π.out.1.n) ^ Tw.N = _
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      apply Finset.prod_congr rfl; intro w _; rw [← pow_mul, ← pow_mul]; ring_nf
    rw [e1]
    calc ∏ w ∈ Tw.Sd, RamanujanSelberg.q w ^ (Tw.N * π.out.1.n * i.1) ≤ ∏ w ∈ Tw.Sd, RamanujanSelberg.q w ^ weilDeligneArtinConductor ε (η.fin w) :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (by linarith [q_one_le w]) _)
            (fun w hw => pow_le_pow_right₀ (q_one_le w) (hloc.1 w hw))
      _ ≤ P := prod_le_prod_sup _ _ (by intro w hw; simp [hU, hw]) _ (fun v _ => hA1 v)
  have hCP : Cf ^ Tw.N ≤ P * QE := by
    rw [hCfU, ← Finset.prod_pow]
    have hQU : QE = ∏ v ∈ U, RamanujanSelberg.q v ^ (if v ∈ Tw.Sf then E else 0) := by
      have e1 : ∏ v ∈ U, RamanujanSelberg.q v ^ (if v ∈ Tw.Sf then E else 0) = ∏ v ∈ U, (if v ∈ Tw.Sf then RamanujanSelberg.q v ^ E else 1) := by
        apply Finset.prod_congr rfl; intro v _; split_ifs <;> simp
      rw [e1, Finset.prod_ite_mem, Finset.inter_eq_right.mpr (by intro v hv; simp [hU, hv])]
    rw [hQU, hPdef, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun v _ => pow_nonneg (pow_nonneg (by linarith [q_one_le v]) _) _)
    intro v _
    rw [← pow_mul, ← pow_add]
    apply pow_le_pow_right₀ (q_one_le v)
    by_cases hvf : v ∈ Tw.Sf
    · rw [if_pos hvf]; have := hloc.2.2 v; linarith [this]
    · rw [if_neg hvf, add_zero]; have := hloc.2.1 v hvf; rw [mul_comm]; exact this
  have hdisc : (1 : ℝ) ≤ ((|discr k| : ℤ) : ℝ) ^ η.n := by
    apply one_le_pow₀
    have : (1 : ℤ) ≤ |discr k| := Int.one_le_abs (discr_ne_zero k)
    exact_mod_cast this
  set Z : ℝ := ((|discr k| : ℤ) : ℝ) ^ η.n * ∏ᶠ v, RamanujanSelberg.q v ^ weilDeligneArtinConductor ε (η.fin v) with hZ
  have hZP : P ≤ Z := by rw [hZ, hP]; nlinarith
  have hMN : Mx ^ Tw.N ≤ Z * QE := by
    rw [hMx]
    rcases le_total (Tw.T i.1 ^ (base T).rank π) Cf with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have hZ0 : 0 < Z := by linarith
  have hex : 1 / 2 - (1 / 2 + s).re = -s.re := by simp
  rw [hex]
  have h1 : Mx ^ Tw.N / QE ≤ Z := by rw [div_le_iff₀ (by linarith)]; exact hMN
  have h2 : Z ^ (-s.re) ≤ (Mx ^ Tw.N / QE) ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
  have h3 : (Mx ^ Tw.N / QE) ^ (-s.re) = QE ^ s.re * Mx ^ (-(Tw.N * s.re)) := by
    rw [Real.div_rpow (by positivity) (by linarith), ← Real.rpow_natCast, ← Real.rpow_mul hMx0.le,
      Real.rpow_neg (by linarith : (0 : ℝ) ≤ QE)]
    rw [div_inv_eq_mul, mul_comm]; ring_nf
  have h4 : QE ^ s.re ≤ QE := by
    calc QE ^ s.re ≤ QE ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQE1 hσ1
      _ = QE := Real.rpow_one _
  rw [h3] at h2
  calc Z ^ (-s.re) ≤ QE ^ s.re * Mx ^ (-(Tw.N * s.re)) := h2
    _ ≤ QE * Mx ^ (-(Tw.N * s.re)) := mul_le_mul_of_nonneg_right h4 (by positivity)
end ArtinGaloisProofs.a12_wt
