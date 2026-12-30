import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.GroupChunk
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.AdditiveCharacter
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.SchwartzSpace
import Gln.Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.HeisenbergAction
import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.OpenCell
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.WeilRepresentationPresentation
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
theorem Cond.N_int (h : Cond ψ 0) (h2 : ‖(2 : Fv F v)‖ = 1) {b : Sym n (Fv F v)} (hb : IsIntegralMatrix₃ v b.1) :
    h.N b (ind n v 0) = ind n v 0 :=
  h.N_fix (l := 0) (fun x hx => if_neg (not_le.2 hx)) fun i j => by
    rw [h2, mul_zero, sub_zero, zpow_zero, one_mul]; exact hb i j
theorem Cond.W_int (h : Cond ψ 0) : h.W (ind n v 0) = ind n v 0 := by rw [h.W_ind]; simp
theorem Cond.g_unit (h : Cond ψ 0) (h2 : ‖(2 : Fv F v)‖ = 1) {t : (Fv F v)ˣ} (ht : ‖t.val‖ = 1) : h.g t = 1 := by
  obtain ⟨Γ, -, H⟩ := h.exists_weil_relation_diagonal (fun _ : Fin 1 => t)
  have := H (ind 1 v 0)
  rw [h.W_int, h.N_int h2, h.N_int h2, J_ind, H.eq h] at this
  · exact Units.ext (by simpa using this.symm)
  · intro i j; rw [Subsingleton.elim i j]; exact le_of_eq (by simp [dS, ht])
  · intro i j; rw [Subsingleton.elim i j]; exact le_of_eq (by simp [dS, ht])
theorem Cond.κ_unit (h : Cond ψ 0) (h2 : ‖(2 : Fv F v)‖ = 1) {t : (Fv F v)ˣ} (ht : ‖t.val‖ = 1) : h.κ t = 1 := by
  change (h.g 1 ^ 2 / h.g t ^ 2).val = 1
  rw [h.g_unit h2 ht, h.g_unit h2 (by simp)]; simp
theorem Cond.μ_unit (h : Cond ψ 0) (h2 : ‖(2 : Fv F v)‖ = 1) {t : (Fv F v)ˣ} (ht : ‖t.val‖ = 1) : h.μ t = 1 :=
  h.μ_one (h.κ_unit h2 ht) ht
theorem Cond.γ0_one (h : Cond ψ 0) (h2 : ‖(2 : Fv F v)‖ = 1) : h.γ0 n = 1 := by
  rw [Cond.γ0, h.μ_unit h2 (by simp), h.g_unit h2 (by simp)]; simp
theorem Cond.γψ_unit (h : Cond ψ 0) (h2 : ‖(2 : Fv F v)‖ = 1) {x : Fv F v} (hx : ‖x‖ = 1) : h.γψ x = 1 := by
  have x0 : x ≠ 0 := norm_pos_iff.1 (by rw [hx]; exact one_pos)
  have := h.γψ_one (t := Units.mk0 x x0) (by rw [h.κ_unit h2 (t := Units.mk0 x x0) hx, Units.val_mk0, hx]; simp)
  rwa [Units.val_mk0] at this
theorem M_int {a : GL (Fin n) (Fv F v)} (ha : a ∈ IntegralGLSubgroup v (Fin n)) : opM a (ind n v 0) = ind n v 0 :=
  Subtype.ext (funext fun x => by
    have : ‖x ᵥ* a.val‖ = ‖x‖ := le_antisymm (norm_vecMul_le (mem_integralGLSubgroup.1 ha).1 x) (by
      simpa using norm_vecMul_le (mem_integralGLSubgroup.1 ha).2 (x ᵥ* a.val))
    simp only [leviOperator_apply, ind, this])
def stab {H : Type} [Group H] (f : H →* SchwartzBruhatEnd n v) (Φ : SchwartzBruhatSpace n v) : Subgroup H where
  carrier := {x | f x Φ = Φ}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    change f _ _ = _
    rw [map_mul, Module.End.mul_apply, hb, ha]
  inv_mem' := fun {a} ha => by
    change f _ _ = _
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul]; simp
theorem mp_of (h : Cond ψ c) (hc : OddUnram v ψ → c = 0) (n : ℕ) : Nonempty (Mp n v ψ) := by
  classical
  obtain ⟨G, h1, h2, h3, h4, h5⟩ := h.ex_G n
  let T : Subgroup (h.E n) := stab h.ω (ind n v 0)
  have inj : ∀ x ∈ G ⊓ T, ∀ y ∈ G ⊓ T, h.p x = h.p y → x = y := fun x hx y hy e => by
    have m := (G ⊓ T).mul_mem hx ((G ⊓ T).inv_mem hy)
    obtain ⟨z, hz⟩ := (h.ker (x * y⁻¹)).1 (by simp [e])
    rw [hz] at m
    have := congrArg (·.1 0) (show h.ω _ _ = _ from m.2)
    have z1 : z = 1 := Units.ext (by simpa [h.ω_z, ind, (residueCard_zpow_pos _).le] using this)
    rwa [z1, map_one, mul_inv_eq_one] at hz
  let K' : Subgroup (Sp n (Fv F v)) := if OddUnram v ψ then Kv n v else (G ⊓ T).map h.p
  have le : K' ≤ (G ⊓ T).map h.p := by
    simp only [K']
    split_ifs with ho
    · obtain rfl := hc ho
      refine Kv_le_of_generators_mem _ (fun a ha => ⟨_, ⟨h3 a, ?_⟩, by simp [h.p_z, h.p_M]⟩) (fun b hb => ⟨_, ⟨h4 b, h.N_int ho.1 hb⟩, rfl⟩)
        ⟨_, ⟨h5, ?_⟩, by simp [h.p_z, h.p_W]⟩
      · change h.ω _ _ = _
        have d := (mem_integralGL_iff_norm_det.1 ha).2
        rw [h.μ_unit ho.1 (t := GeneralLinearGroup.det a) d, map_one, one_mul, h.ω_M]; exact M_int ha
      · change h.ω _ _ = _
        rw [h.γ0_one ho.1, map_one, one_mul, h.ω_W]; exact h.W_int
    · exact le_rfl
  have op : IsOpen (K' : Set (Sp n (Fv F v))) := by
    simp only [K']
    split_ifs with ho
    · exact isOpen_Kv
    · exact Subgroup.isOpen_of_mem_nhds _ ((h.near h3 h4 h5 (ind n v 0) (ind n v 0)).mono
        fun g ⟨x, a, b, c, _⟩ => ⟨x, ⟨a, c⟩, b⟩)
  choose s hs ps using fun k : K' => le k.2
  let s' : K' →* G := MonoidHom.mk' (fun k => ⟨s k, (hs k).1⟩) fun a b => Subtype.ext
    (inj _ (hs _) _ ((G ⊓ T).mul_mem (hs a) (hs b)) (by simp [ps]))
  refine ⟨{
    G := G, pr := h.p.comp G.subtype, surj := fun g => let ⟨x, a, b⟩ := h1 g; ⟨⟨x, a⟩, b⟩
    zz := ⟨h.z (-1), (h2 _).2 (.inr rfl)⟩
    ker := fun x => ⟨fun e => ?_, by rintro (rfl | rfl); exacts [map_one _, rfl]⟩
    central := fun x => Subtype.ext (h.z_cen _ _)
    mt := fun a => ⟨_, h3 a⟩, proj_auxMap_eq := fun a => by simp [h.p_z, h.p_M]
    nt := fun b => ⟨_, h4 b⟩, proj_unipotentLift := fun b => rfl
    wt := ⟨_, h5⟩, proj_weylLift := by simp [h.p_z, h.p_W]
    γψ := h.γψ, γψ_norm := fun x _ => h.γψ_norm x
    γ0 := h.γ0 n, γ0_ne := Units.ne_zero _
    ω := h.ω.comp G.subtype
    weilRep_central_eq_neg := fun Φ => by simp [h.ω_z]
    ω_n := fun b Φ x => rfl
    ω_m := fun a Φ x => congrArg (fun A : SchwartzBruhatEnd n v => (A Φ).1 x) (h.ω_z_mul _ (h.eM a))
    ω_w := fun Φ y => congrArg (fun A : SchwartzBruhatEnd n v => (A Φ).1 y) (h.ω_z_mul _ h.eW)
    ω_unit := fun g Φ => h.unitary h2 h3 h4 h5 g.2 Φ
    K' := K', K'_open := op, s := s', projSection := ps
    ω_smooth := fun Φ => ?_
    good := fun ho => ⟨if_pos ho, ?_, fun x hx => ?_, fun k Φ e => ?_⟩ }⟩
  · obtain ⟨z, hz⟩ := (h.ker x.1).1 e
    rcases (h2 z).1 (hz ▸ x.2) with rfl | rfl
    · exact .inl (Subtype.ext (hz.trans (map_one _)))
    · exact .inr (Subtype.ext hz)
  · let S : Subgroup K' := stab ((h.ω.comp G.subtype).comp s') Φ
    refine S.isOpen_of_mem_nhds (g := 1) ?_
    filter_upwards [(continuous_subtype_val.tendsto (1 : K')).eventually (h.near h3 h4 h5 (ind n v 0) Φ)]
      with k ⟨x, a, b, c, d⟩
    change h.ω (s k) Φ = Φ
    rw [inj _ (hs k) x ⟨a, c⟩ ((ps k).trans b.symm), d]
  · obtain rfl := hc ho
    rw [h.γ0_one ho.1]; rfl
  · obtain rfl := hc ho
    exact h.γψ_unit ho.1 hx
  · obtain rfl : Φ = ind n v 0 := Subtype.ext (e.trans ind_zero.symm)
    exact (hs k).2
theorem mp (n : ℕ) (v : Pl F) (ψ : AddChar (Fv F v) Circle) (hc : Continuous ψ) (hne : ψ ≠ 1) :
    Nonempty (Mp n v ψ) := by
  by_cases hu : Unram v ψ
  · exact mp_of (c := 0) ⟨by simpa only [zpow_zero] using hu.1, by simpa only [zero_add, zpow_one] using hu.2⟩
      (fun _ => rfl) n
  · obtain ⟨c, h⟩ := exists_conductor ψ hc hne
    exact mp_of (c := c) h (fun ho => absurd ho.2 hu) n
theorem mps [IsTotallyReal F] {S0 : Finset (Pl F)} (ψ : GlobalAddCharacter F S0) (n : ℕ) : Nonempty (Mps ψ n) :=
  ⟨fun v => (mp n v.1 (ψ.loc v) (ψ.loc_cont v) (ψ.ne v)).some⟩
theorem mpS [IsTotallyReal F] {S0 : Finset (Pl F)} (ψ : GlobalAddCharacter F S0) (n : ℕ) (v : S0) : Nonempty (Mp n v.1 (ψ.ψS v)) :=
  mp n v.1 _ (ψ.cont v) (ψ.neS v)
end LocalHarmonicAnalysis.WeilRepresentationPresentation
end
end
section
open MeasureTheory Filter Topology Matrix SchwartzMap FourierTransform
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.RealWeilRepresentation
open SymplecticTransfer AdelicSymplecticBasics
variable {n : ℕ} (α : ℝ)
abbrev S (n : ℕ) := 𝓢(Fin n → ℝ, ℂ)
abbrev SchwartzEndomorphisms (n : ℕ) := Module.End ℂ (S n)
def ps : AddChar ℝ Circle := Real.fourierChar.mulShift α
theorem ps_coe (x : ℝ) : (ps α x : ℂ) = Complex.exp ((2 * Real.pi * (α * x) : ℝ) * Complex.I) := by
  simp [ps, Real.fourierChar_apply]
theorem schwartzEndomorphisms_ext {A B : SchwartzEndomorphisms n} (h : ∀ Φ x, A Φ x = B Φ x) : A = B := LinearMap.ext fun Φ => SchwartzMap.ext (h Φ)
theorem hasTemperateGrowth_ps {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ} (hf : f.HasTemperateGrowth) :
    (fun x => (ps α (f x) : ℂ)).HasTemperateGrowth := by
  simp only [ps_coe]; exact hasTemperateGrowth_exp_mul_I₂ ((Function.HasTemperateGrowth.const _).mul ((Function.HasTemperateGrowth.const _).mul hf))
theorem hasTemperateGrowth_fintype_sum {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] {f : ι → V → ℝ}
    (h : ∀ i, (f i).HasTemperateGrowth) : (fun x => ∑ i, f i x).HasTemperateGrowth := by
  simpa [Finset.sum_fn] using Function.HasTemperateGrowth.sum (s := Finset.univ) fun i _ => h i
def QuadraticCharacterFunction (p : (Fin n → Fin n → ℝ) × (Fin n → ℝ)) : ℂ := ps α ((∑ j, (∑ i, p.2 i * p.1 i j) * p.2 j) * 2⁻¹)
theorem FN_hasTemperateGrowth : (QuadraticCharacterFunction (n := n) α).HasTemperateGrowth := by
  have a : ∀ i, (fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) => p.2 i).HasTemperateGrowth := fun i =>
    (hasTemperateGrowth_apply i).comp (ContinuousLinearMap.snd ℝ (Fin n → Fin n → ℝ) (Fin n → ℝ)).hasTemperateGrowth
  have b : ∀ i j, (fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) => p.1 i j).HasTemperateGrowth := fun i j =>
    (hasTemperateGrowth_apply j).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i).comp
      (ContinuousLinearMap.fst ℝ _ (Fin n → ℝ))).hasTemperateGrowth
  exact hasTemperateGrowth_ps α ((hasTemperateGrowth_fintype_sum fun j => (hasTemperateGrowth_fintype_sum fun i => (a i).mul (b i j)).mul (a j)).mul (.const _))
def opN (b : Sym n ℝ) : SchwartzEndomorphisms n := (smulLeftCLM ℂ fun x => QuadraticCharacterFunction α (b.1, x)).toLinearMap
theorem opN_apply (b : Sym n ℝ) (Φ x) : opN α b Φ x = ps α ((x ᵥ* b.1) ⬝ᵥ x / 2) * Φ x := by
  have : (fun x : Fin n → ℝ => QuadraticCharacterFunction α (b.1, x)).HasTemperateGrowth :=
    hasTemperateGrowth_ps α ((hasTemperateGrowth_fintype_sum fun j => (hasTemperateGrowth_fintype_sum fun i => (hasTemperateGrowth_apply i).mul (.const _)).mul (hasTemperateGrowth_apply j)).mul (.const _))
  exact smulLeftCLM_apply_apply this Φ x
theorem continuous_opN : Continuous fun p : Sym n ℝ × S n => opN α p.1 p.2 :=
  (continuous_smulLeftCLM_prod (FN_hasTemperateGrowth α)).comp (f := fun p : Sym n ℝ × S n => ((p.1.1 : Fin n → Fin n → ℝ), p.2))
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
def vm (a : GL (Fin n) ℝ) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := LinearEquiv.toContinuousLinearEquiv
  { a.val.vecMulLinear with
    invFun := fun x => x ᵥ* (a⁻¹).val
    left_inv := fun x => by simp [vecMul_vecMul]
    right_inv := fun x => by simp [vecMul_vecMul] }
def sq (a : GL (Fin n) ℝ) : ℂ := (|a.val.det| ^ (1 / 2 : ℝ) : ℝ)
theorem sq_sq (a : GL (Fin n) ℝ) : sq a * sq a = (|a.val.det| : ℝ) := by
  rw [sq, ← Complex.ofReal_mul, ← Real.rpow_add (abs_pos.2 a.det_ne_zero)]; norm_num
def opM : GL (Fin n) ℝ →* SchwartzEndomorphisms n where
  toFun a := sq a • (compCLMOfContinuousLinearEquiv ℂ (vm a)).toLinearMap
  map_one' := schwartzEndomorphisms_ext fun Φ x => by simp [sq, vm]
  map_mul' a b := schwartzEndomorphisms_ext fun Φ x => by
    simp [sq, vm, abs_mul, Real.mul_rpow, vecMul_vecMul, mul_assoc, mul_left_comm]
theorem opM_apply (a : GL (Fin n) ℝ) (Φ x) : opM a Φ x = sq a * Φ (x ᵥ* a.val) := rfl
theorem continuous_opM : Continuous fun p : GL (Fin n) ℝ × S n => opM p.1 p.2 := by
  have c : ∀ f : GL (Fin n) ℝ → GL (Fin n) ℝ, Continuous f → Continuous fun a => (vm (f a) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := fun f hf =>
    continuous_clm_apply.2 fun x =>
      (continuous_const.matrix_vecMul (Units.continuous_val.comp hf) : Continuous fun a => x ᵥ* (f a).val)
  have : Continuous (sq : GL (Fin n) ℝ → ℂ) := Complex.continuous_ofReal.comp
    (Units.continuous_val.matrix_det.abs.rpow_const fun _ => Or.inr (by norm_num))
  exact (this.comp continuous_fst).smul (continuous_compCLM_prod (c id continuous_id) (c _ continuous_inv))
theorem integral_comp_vecMul (a : GL (Fin n) ℝ) (f : (Fin n → ℝ) → ℂ) : ∫ x, f (x ᵥ* a.val) = ((|a.val.det|⁻¹ : ℝ) : ℂ) * ∫ x, f x := by
  have := integral_map_equiv (μ := volume) (vm a).toHomeomorph.toMeasurableEquiv f
  rw [show ⇑(vm a).toHomeomorph.toMeasurableEquiv = toLin' a.valᵀ from funext fun x => (mulVec_transpose a.val x).symm,
    Real.map_matrix_volume_pi_eq_smul_volume_pi (by simp [a.det_ne_zero]), integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), det_transpose, abs_inv] at this
  simpa [mulVec_transpose] using this.symm
def ρ (a : Fin n ⊕ Fin n → ℝ) : SchwartzEndomorphisms n := (smulLeftCLM ℂ fun x => (ps α (x ⬝ᵥ (fun i => a (.inr i)) +
  ⅟2 * ((fun i => a (.inl i)) ⬝ᵥ fun i => a (.inr i))) : ℂ)).toLinearMap * (compSubConstCLM ℂ (-fun i => a (.inl i))).toLinearMap
theorem ρ_apply (a) (Φ : S n) : ⇑(ρ α a Φ) = CellEstimates.heis (ps α) a Φ := funext fun x => by
  have : (fun x : Fin n → ℝ => (ps α (x ⬝ᵥ (fun i => a (.inr i)) +
      ⅟2 * ((fun i => a (.inl i)) ⬝ᵥ fun i => a (.inr i))) : ℂ)).HasTemperateGrowth :=
    hasTemperateGrowth_ps α ((hasTemperateGrowth_fintype_sum fun i => (hasTemperateGrowth_apply i).mul (.const _)).add (.const _))
  refine (smulLeftCLM_apply_apply this _ x).trans ?_
  simp [CellEstimates.heis]
abbrev eE (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
def F0 : S n →L[ℂ] S n := (compCLMOfContinuousLinearEquiv ℂ (eE n)).comp ((fourierTransformCLM ℂ).comp
  (compCLMOfContinuousLinearEquiv ℂ (eE n).symm))
theorem int_E (f : EuclideanSpace ℝ (Fin n) → ℂ) : ∫ x, f x = ∫ x, f (eE n x) :=
  ((PiLp.volume_preserving_toLp (Fin n)).integral_comp (eE n).toHomeomorph.measurableEmbedding f).symm
theorem four_E (f : (Fin n → ℝ) → ℂ) (y) : 𝓕 (fun x => f ((eE n).symm x)) (eE n y) = ∫ x, f x * ps (-1) (x ⬝ᵥ y) := by
  rw [Real.fourier_eq, int_E]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  simp [ps, Circle.smul_def, PiLp.inner_apply, dotProduct, mul_comm]
theorem F0_apply (Φ : S n) (y) : F0 Φ y = ∫ x, Φ x * ps (-1) (x ⬝ᵥ y) := four_E Φ y
def ip (Φ Ψ : S n) : ℂ := ∫ x, starRingEnd ℂ (Φ x) * Ψ x
theorem ip_F0_F0 (Φ Ψ : S n) : ip (F0 Φ) (F0 Ψ) = ip Φ Ψ := by
  have := integral_inner_fourier_fourier (compCLMOfContinuousLinearEquiv ℂ (eE n).symm Φ)
    (compCLMOfContinuousLinearEquiv ℂ (eE n).symm Ψ)
  simp only [int_E, RCLike.inner_apply'] at this
  exact this
variable {α} (h : α ≠ 0)
def sc (n : ℕ) : GL (Fin n) ℝ := dg fun _ => Units.mk0 (-α) (neg_ne_zero.2 h)
def opW : SchwartzEndomorphisms n := opM (sc h n) * F0.toLinearMap
def cW (α : ℝ) (n : ℕ) : ℂ := ((|α| ^ n) ^ (1 / 2 : ℝ) : ℝ)
theorem opW_apply (Φ : S n) (y) : opW h Φ y = cW α n * ∫ x, Φ x * ps α (x ⬝ᵥ y) := by
  have : y ᵥ* (sc h n).val = -α • y := by funext i; simp [sc, diagonalGL_val, vecMul_diagonal, mul_comm]
  rw [opW, Module.End.mul_apply, opM_apply, ContinuousLinearMap.coe_coe, F0_apply, this]
  simp [sq, cW, sc, diagonalGL_val, ps]
theorem continuous_opW : Continuous (opW h : S n → S n) :=
  continuous_opM.comp (f := fun Φ => (sc h n, F0 Φ)) (continuous_const.prodMk F0.continuous)
def Uni (A : SchwartzEndomorphisms n) : Prop := ∀ Φ Ψ, ip (A Φ) (A Ψ) = ip Φ Ψ
theorem Uni.mul {A B : SchwartzEndomorphisms n} (a : Uni A) (b : Uni B) : Uni (A * B) := fun Φ Ψ => (a _ _).trans (b _ _)
theorem cc (z : Circle) : starRingEnd ℂ z * z = 1 := by rw [mul_comm, Complex.mul_conj, Circle.normSq_coe]; simp
theorem uni_M (a : GL (Fin n) ℝ) : Uni (opM a) := fun Φ Ψ => by
  have : starRingEnd ℂ (sq a) = sq a := Complex.conj_ofReal _
  simp only [ip, opM_apply, map_mul, this, mul_mul_mul_comm (sq a), sq_sq, integral_const_mul]
  rw [integral_comp_vecMul a fun x => starRingEnd ℂ (Φ x) * Ψ x, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (abs_pos.2 a.det_ne_zero).ne']; simp
theorem uni_N (b : Sym n ℝ) : Uni (opN α b) := fun Φ Ψ => by
  simp only [ip, opN_apply, map_mul, mul_mul_mul_comm (starRingEnd ℂ _) _ (_ : Circle), cc, one_mul]
theorem uni_W : Uni (opW h : SchwartzEndomorphisms n) := (uni_M _).mul ip_F0_F0
theorem uni_ρ (a) : Uni (ρ α a : SchwartzEndomorphisms n) := fun Φ Ψ => by
  simp only [ip, ρ_apply, CellEstimates.heis, map_mul, mul_mul_mul_comm (starRingEnd ℂ _) _ (_ : Circle), cc, one_mul]
  exact integral_add_right_eq_self (fun x => starRingEnd ℂ (Φ x) * Ψ x) _
include h in
theorem four_inj {f : (Fin n → ℝ) → ℂ} (c : Continuous f) (i : Integrable f) (z : ∀ y, ∫ x, f x * ps α (x ⬝ᵥ y) = 0) :
    f = 0 := by
  have e : 𝓕 (fun x => f ((eE n).symm x)) = 0 := funext fun y => by
    obtain ⟨y, rfl⟩ := (eE n).surjective y
    have := z ((-α⁻¹) • y)
    rw [four_E]; simpa [ps, h] using this
  have := (c.comp (eE n).symm.continuous).fourierInv_fourier_eq
    (((PiLp.volume_preserving_ofLp (Fin n)).integrable_comp i.1).2 i) (by
      rw [show f ∘ _ = fun x => f ((eE n).symm x) from rfl, e]; exact integrable_zero _ _ _)
  rw [show f ∘ _ = fun x => f ((eE n).symm x) from rfl, e] at this
  funext x
  have := (congrFun this (eE n x)).symm
  simp only [ContinuousLinearEquiv.symm_apply_apply] at this
  simpa [Real.fourierInv_eq] using this
include h in
theorem schur {A : SchwartzEndomorphisms n} (u : Uni A) (c : ∀ a, A * ρ α a = ρ α a * A) : ∃ z : ℂ, A = z • 1 := by
  have k : ∀ (Φ Ψ : S n) a x, starRingEnd ℂ (A Ψ x) * A Φ (x + a) = starRingEnd ℂ (Ψ x) * Φ (x + a) := fun Φ Ψ a => by
    have i : ∀ Φ Ψ : S n, Integrable fun x => starRingEnd ℂ (Ψ x) * Φ (x + a) := fun Φ Ψ =>
      (Φ.integrable.comp_add_right a).bdd_mul (c := SchwartzMap.seminorm ℂ 0 0 Ψ)
        (Complex.continuous_conj.comp Ψ.continuous).aestronglyMeasurable
        (.of_forall fun x => by simpa using norm_le_seminorm ℂ Ψ x)
    have cn : ∀ Φ Ψ : S n, Continuous fun x => starRingEnd ℂ (Ψ x) * Φ (x + a) := fun Φ Ψ => by
      have := Φ.continuous; have := Ψ.continuous; fun_prop
    refine fun x => sub_eq_zero.1 (congrFun (four_inj h ((cn _ _).sub (cn _ _)) ((i _ _).sub (i _ _)) fun y => ?_) x)
    have := u Ψ (ρ α (Sum.elim a y) Φ)
    rw [← Module.End.mul_apply, c, Module.End.mul_apply] at this
    simp only [ip, ρ_apply, CellEstimates.heis_elim, AddChar.map_add_eq_mul, Circle.coe_mul] at this
    have j : ∀ Φ Ψ : S n, Integrable fun x => starRingEnd ℂ (Ψ x) * Φ (x + a) * ps α (x ⬝ᵥ y) := fun Φ Ψ =>
      (i Φ Ψ).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by rw [funext fun x => ps_coe α (x ⬝ᵥ y)]; fun_prop))
        (.of_forall fun x => (Circle.norm_coe _).le)
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (j _ _) (j _ _), sub_eq_zero]
    refine mul_left_cancel₀ (Circle.coe_ne_zero (ps α (⅟2 * (a ⬝ᵥ y)))) ?_
    simp only [← integral_const_mul]
    exact (integral_congr_ae (.of_forall fun x => by ring)).trans (this.trans (integral_congr_ae (.of_forall fun x => by ring)))
  have g := k (gauss n one_pos) (gauss n one_pos) 0 0
  have g0 : gauss n one_pos 0 = 1 := by simp [gauss_apply]
  refine ⟨A (gauss n one_pos) 0, schwartzEndomorphisms_ext fun Φ x => ?_⟩
  have := k Φ (gauss n one_pos) x 0
  simp only [zero_add, add_zero, g0, map_one, one_mul] at g this
  simp only [LinearMap.smul_apply, Module.End.one_apply, SchwartzMap.smul_apply, smul_eq_mul]
  rw [← this, ← mul_assoc, mul_comm _ (starRingEnd ℂ _), g, one_mul]
end LocalHarmonicAnalysis.RealWeilRepresentation
end
end
section
open MeasureTheory Filter Topology Matrix SchwartzMap
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.RealWeilRepresentation
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.WeilRepresentationPresentation
variable {n : ℕ} {α : ℝ} (h : α ≠ 0)
def IsHeisenbergIntertwiner (α : ℝ) (g : Sp n ℝ) (A : SchwartzEndomorphisms n) : Prop := ∀ a, A * ρ α a = ρ α (a ᵥ* (g⁻¹).val) * A
theorem IsHeisenbergIntertwiner.mul {g g' : Sp n ℝ} {A A'} (a : IsHeisenbergIntertwiner α g A) (b : IsHeisenbergIntertwiner α g' A') : IsHeisenbergIntertwiner α (g * g') (A * A') :=
  fun x => by rw [mul_assoc, b, ← mul_assoc, a, _root_.mul_inv_rev, Submonoid.coe_mul, vecMul_vecMul, mul_assoc]
theorem fn_ext {A B : SchwartzEndomorphisms n} (h : ∀ Φ, ⇑(A Φ) = ⇑(B Φ)) : A = B := schwartzEndomorphisms_ext fun Φ x => congrFun (h Φ) x
theorem itw_mS_opM (a : GL (Fin n) ℝ) : IsHeisenbergIntertwiner α (mS a) (opM a) := fun r => fn_ext fun Φ => by
  have o : ∀ Ψ : S n, ⇑(opM a Ψ) = CellEstimates.omM (sq a) a.val Ψ := fun Ψ => rfl
  rw [← siegelLevi_inv, siegelLevi_val, inv_inv, Module.End.mul_apply, Module.End.mul_apply, o, ρ_apply, ρ_apply, o]
  exact CellEstimates.weilLevi_heisenberg _ _ a.val (a⁻¹).val (by simp) Φ r
theorem itw_nS_opN (b : Sym n ℝ) : IsHeisenbergIntertwiner α (nS b) (opN α b) := fun r => fn_ext fun Φ => by
  have o : ∀ Ψ : S n, ⇑(opN α b Ψ) = CellEstimates.omN (ps α) b.1 Ψ := fun Ψ => funext fun y => by
    rw [opN_apply, CellEstimates.omN, invOf_eq_inv, inv_mul_eq_div, dotProduct_mulVec]
  rw [← siegelUnipotent_neg₂, siegelUnipotent_val, Module.End.mul_apply, Module.End.mul_apply, o, ρ_apply, ρ_apply, o]
  exact CellEstimates.weilUnipotent_heisenberg _ b.1 b.2 Φ r
theorem itw_wSp_opW : IsHeisenbergIntertwiner α (wSp n ℝ) (opW h) := fun r => fn_ext fun Φ => by
  have o : ∀ Ψ : S n, ⇑(opW h Ψ) = CellEstimates.omW volume (ps α) (cW α n) Ψ := fun Ψ => funext (opW_apply h Ψ)
  rw [wSp_inv_val, Module.End.mul_apply, Module.End.mul_apply, o, ρ_apply, ρ_apply, o]
  exact CellEstimates.weilWeylElement_heisenberg _ _ _ Φ r
theorem N_add (b b' : Sym n ℝ) : opN α (b + b') = opN α b * opN α b' := schwartzEndomorphisms_ext fun Φ x => by
  simp [opN_apply, vecMul_add, add_div, AddChar.map_add_eq_mul, mul_assoc]
theorem N_zero : opN α (0 : Sym n ℝ) = 1 := schwartzEndomorphisms_ext fun Φ x => by simp [opN_apply]
theorem opM_mul_opN (a) (b : Sym n ℝ) : opM a * opN α b = opN α (symCongruence a.val b) * opM a := schwartzEndomorphisms_ext fun Φ x => by
  simp only [Module.End.mul_apply, opN_apply, opM_apply, symCongruence, ← vecMul_vecMul, vecMul_transpose]
  rw [dotProduct_comm (_ *ᵥ _), dotProduct_mulVec, dotProduct_comm]; ring
theorem opW_mul_opM_eq (a : GL (Fin n) ℝ) : opW h * opM a = opM (invTranspose a) * opW h := schwartzEndomorphisms_ext fun Φ y => by
  have := integral_comp_vecMul a fun x => Φ x * (ps α (x ⬝ᵥ (y ᵥ* (invTranspose a).val)) : ℂ)
  have e : ∀ x, (x ᵥ* a.val) ⬝ᵥ (y ᵥ* (invTranspose a).val) = x ⬝ᵥ y := fun x => by
    rw [← dotProduct_mulVec]
    change x ⬝ᵥ a.val *ᵥ (y ᵥ* (a⁻¹).valᵀ) = _
    rw [vecMul_transpose, mulVec_mulVec]; simp
  have s : sq (invTranspose a) * sq a = 1 := by
    rw [sq, sq, ← Complex.ofReal_mul, ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul]
    simp [invTranspose, a.det_ne_zero]
  have s2 : sq a * ((|a.val.det|⁻¹ : ℝ) : ℂ) = sq (invTranspose a) := by
    have := sq_sq a
    have d : ((|a.val.det| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_pos.2 a.det_ne_zero).ne'
    rw [Complex.ofReal_inv, ← div_eq_mul_inv, div_eq_iff d, ← this, ← mul_assoc, s, one_mul]
  simp only [e] at this
  simp only [Module.End.mul_apply, opW_apply, opM_apply, mul_assoc (sq a), integral_const_mul, this, ← s2]; ring
def g0 (n : ℕ) : S n := gauss n (mul_pos Real.pi_pos (abs_pos.2 h))
theorem g0_zero : g0 h n 0 = 1 := by simp [g0, gauss_apply]
theorem uni_ne {A : SchwartzEndomorphisms n} (u : Uni A) : A (g0 h n) ≠ 0 := fun z => by
  have := u (g0 h n) (g0 h n)
  simp only [z, ip, SchwartzMap.zero_apply, mul_zero, integral_zero, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
    integral_complex_ofReal] at this
  have c : Continuous fun x => Complex.normSq (g0 h n x) := Complex.continuous_normSq.comp (g0 h n).continuous
  have i : Integrable fun x => Complex.normSq (g0 h n x) := by
    simpa only [Complex.normSq_eq_norm_sq] using ((g0 h n).memLp 2 volume).integrable_norm_pow two_ne_zero
  exact (integral_pos_of_integrable_nonneg_nonzero (x := 0) c i (fun _ => Complex.normSq_nonneg _)
    (by simp [g0_zero])).ne (by simpa using Complex.ofReal_injective this)
theorem integral_gaussian_diagonal_quadratic (t y : Fin n → ℝ) : ∫ x, ps α ((x ᵥ* diagonal t) ⬝ᵥ x / 2) * g0 h n x * ps α (x ⬝ᵥ y) =
    ∏ i, (Real.pi / (Real.pi * |α| - Real.pi * α * t i * Complex.I : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp ((2 * Real.pi * α * y i * Complex.I) ^ 2 / (4 * (Real.pi * |α| - Real.pi * α * t i * Complex.I))) := by
  rw [← GaussianFourier.integral_cexp_neg_sum_mul_add fun i => by
    simpa using mul_pos Real.pi_pos (abs_pos.2 h)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ps_coe, g0, gauss_apply, ← Complex.exp_add, dotProduct, vecMul_diagonal]
  congr 1; push_cast
  simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem W_g0 : opW h (g0 h n) = g0 h n := SchwartzMap.ext fun y => by
  have := integral_gaussian_diagonal_quadratic h 0 y
  have a : ((|α| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_pos.2 h).ne'
  have p : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have s : (α : ℂ) ^ 2 = (|α| : ℝ) ^ 2 := by exact_mod_cast (sq_abs α).symm
  simp only [show diagonal (0 : Fin n → ℝ) = 0 from diagonal_zero, vecMul_zero, zero_dotProduct, zero_div,
    AddChar.map_zero_eq_one, Circle.coe_one, one_mul, Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero] at this
  rw [opW_apply, this, Finset.prod_mul_distrib, ← Complex.exp_sum, ← mul_assoc, g0, gauss_apply]
  have e : cW α n * ∏ _i : Fin n, ((Real.pi : ℂ) / (Real.pi * |α|)) ^ (1 / 2 : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_div, show (1 / 2 : ℂ) = (1 / 2 : ℝ) by simp,
      ← Complex.ofReal_cpow (by positivity), Finset.prod_const, Finset.card_univ, Fintype.card_fin, cW,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_pow_comm (by positivity), ← mul_pow,
      ← Real.mul_rpow (by positivity) (by positivity), show |α| * (Real.pi / (Real.pi * |α|)) = 1 by
        have := abs_pos.2 h; have := Real.pi_pos; field_simp]
    simp
  rw [e, one_mul]; congr 1; push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_pow, s, Complex.I_sq]; field_simp; ring
def sg (x : ℝ) : ℝ := if 0 < x then 1 else -1
def gg (α : ℝ) (t : ℝˣ) : ℂˣ := Units.mk0 (⟨1, sg (α * t)⟩ / Real.sqrt 2) (div_ne_zero
  (fun e => one_ne_zero (congrArg Complex.re e)) (by simp))
theorem gg_sq_eq_sg_mul_I (t : ℝˣ) : (gg α t).val ^ 2 = sg (α * t) * Complex.I := by
  have : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  rw [gg, Units.val_mk0, div_pow, this, div_eq_iff two_ne_zero]
  unfold sg; split_ifs <;> simp [Complex.ext_iff, pow_two] <;> norm_num
include h in
theorem gg_sqrt_relation (t : ℝˣ) : (Real.pi / (Real.pi * |α| - Real.pi * α * t.val * Complex.I : ℂ)) ^ (1 / 2 : ℂ) =
    gg α t * (|(-t⁻¹).val| ^ (1 / 2 : ℝ) : ℝ) *
      (Real.pi / (Real.pi * |α| - Real.pi * α * (-t⁻¹).val * Complex.I : ℂ)) ^ (1 / 2 : ℂ) := by
  have k : ∀ s : ℝ, ∃ u : ℂ, (Real.pi / (Real.pi * |α| - Real.pi * α * s * Complex.I : ℂ)) ^ (1 / 2 : ℂ) = u ∧
      u ^ 2 * (|α| - α * s * Complex.I) = 1 ∧ |u.im| < u.re := fun s => by
    have a := abs_pos.2 h
    have p : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have b : (|α| - α * s * Complex.I : ℂ) ≠ 0 := fun e => a.ne' (by simpa using congrArg Complex.re e)
    rw [mul_assoc, mul_assoc, ← mul_sub, div_mul_cancel_left₀ p, ← mul_assoc, one_div]
    have r : 0 < ((|α| - α * s * Complex.I : ℂ)⁻¹).re := by
      rw [Complex.inv_re]; exact div_pos (by simpa using h) (Complex.normSq_pos.2 b)
    have q := Complex.cpow_ofNat_inv_pow (|α| - α * s * Complex.I : ℂ)⁻¹ 2
    refine ⟨_, rfl, by rw [q, inv_mul_cancel₀ b], abs_lt_of_sq_lt_sq ?_ (by
      rw [Complex.cpow_inv_two_re]; exact Real.sqrt_nonneg _)⟩
    rw [← q, pow_two, Complex.mul_re] at r; nlinarith
  obtain ⟨u, e1, u1, u2⟩ := k t.val
  obtain ⟨v, e2, v1, v2⟩ := k (-t⁻¹).val
  rw [e1, e2]
  have t0 := t.ne_zero
  set r : ℝ := |(-t⁻¹).val| ^ (1 / 2 : ℝ)
  have r0 : 0 < r := Real.rpow_pos_of_pos (abs_pos.2 (Units.ne_zero _)) _
  have r2 : r ^ 2 = |t.val|⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; simp
  have b : (|α| - α * t.val * Complex.I : ℂ) ≠ 0 := fun e => (abs_pos.2 h).ne' (by simpa using congrArg Complex.re e)
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 (mul_right_cancel₀ b ?_)).resolve_right fun e => ?_
  · rw [u1, ← v1, mul_pow, mul_pow, gg_sq_eq_sg_mul_I, ← Complex.ofReal_pow, r2]
    suffices k : (sg (α * t) * Complex.I * (|t.val|⁻¹ : ℝ) * (|α| - α * t.val * Complex.I) : ℂ) =
        |α| - α * (-t⁻¹).val * Complex.I by rw [← k]; ring
    simp only [Units.val_neg, Units.val_inv_eq_inv_val, sg]
    rcases lt_or_gt_of_ne h with a | a <;> rcases lt_or_gt_of_ne t0 with c | c <;>
      simp [Complex.ext_iff, abs_of_neg, abs_of_pos, mul_pos_iff, a, c, a.le, c.le, not_lt.2 a.le, not_lt.2 c.le, t0] <;>
      constructor <;> field_simp
  · have := congrArg Complex.re e
    have s2 := Real.sqrt_pos.2 (two_pos (α := ℝ))
    have w : 0 < ((gg α t).val * r * v).re := by
      rw [mul_right_comm, Complex.re_mul_ofReal, gg, Units.val_mk0, div_mul_eq_mul_div, Complex.div_ofReal_re]
      refine mul_pos (div_pos ?_ s2) r0
      have := abs_lt.1 v2
      simp only [Complex.mul_re, sg]; split_ifs <;> linarith
    rw [Complex.neg_re] at this; linarith [abs_nonneg u.im]
def IsScalarMultipleUnitary (A : SchwartzEndomorphisms n) : Prop := ∃ w : ℂ, w ≠ 0 ∧ Uni (w • A)
theorem Uni.conf {A : SchwartzEndomorphisms n} (u : Uni A) : IsScalarMultipleUnitary A := ⟨1, one_ne_zero, by simpa using u⟩
include h in
theorem schur' {A : SchwartzEndomorphisms n} (u : IsScalarMultipleUnitary A) (c : IsHeisenbergIntertwiner α 1 A) : ∃ z : ℂˣ, A = z.val • 1 := by
  obtain ⟨w, w0, u⟩ := u
  obtain ⟨z, hz⟩ := schur h u fun a => by
    have := c a
    rw [inv_one, OneMemClass.coe_one, vecMul_one] at this
    rw [smul_mul_assoc, this, mul_smul_comm]
  have z0 : z ≠ 0 := by rintro rfl; exact uni_ne h u (by simp [hz])
  exact ⟨Units.mk0 (w⁻¹ * z) (by simp [w0, z0]), by rw [Units.val_mk0, mul_smul, ← hz, smul_smul, inv_mul_cancel₀ w0, one_smul]⟩
theorem W_unit : IsUnit (opW h : SchwartzEndomorphisms n) := by
  have sq : (dg fun _ : Fin n => (-1 : ℝˣ)) * (dg fun _ => -1) = 1 := by
    rw [← diagonalGL_mul₂, ← diagonalGL_one₃]; congr 1; funext; simp
  have := ((itw_wSp_opW h).mul (itw_wSp_opW h)).mul (itw_mS_opM (dg fun _ : Fin n => -1))
  rw [wSp_sq, ← siegelLevi_mul, sq, siegelLevi_one₂] at this
  obtain ⟨z, hz⟩ := schur' h (((uni_W h).mul (uni_W h)).mul (uni_M _)).conf this
  have : IsUnit (opW h * opW h * opM (dg fun _ : Fin n => -1) : SchwartzEndomorphisms n) := by
    rw [hz, ← Algebra.algebraMap_eq_smul_one]; exact z.isUnit.map _
  have := this.mul ((Group.isUnit (dg fun _ : Fin n => (-1 : ℝˣ))⁻¹).map opM)
  rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at this
  exact ((Commute.refl (opW h : SchwartzEndomorphisms n)).isUnit_mul_iff.1 this).1
def E (α : ℝ) (n : ℕ) : Subgroup (Sp n ℝ × (SchwartzEndomorphisms n)ˣ) where
  carrier := {x | IsHeisenbergIntertwiner α x.1 x.2.val ∧ IsScalarMultipleUnitary x.2.val}
  one_mem' := ⟨fun a => by simp, Uni.conf fun _ _ => rfl⟩
  mul_mem' := fun ⟨a, w, w0, u⟩ ⟨b, w', w1, u'⟩ => ⟨a.mul b, w * w', mul_ne_zero w0 w1, by
    simpa [smul_smul, mul_comm] using u.mul u'⟩
  inv_mem' := fun {x} ⟨hx, w, w0, u⟩ => ⟨fun a => by
    have := hx (a ᵥ* x.1.val)
    rw [vecMul_vecMul, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, vecMul_one] at this
    rw [Prod.fst_inv, Prod.snd_inv, inv_inv, Units.eq_mul_inv_iff_mul_eq, mul_assoc, ← this, Units.inv_mul_cancel_left],
    w⁻¹, inv_ne_zero w0, fun Φ Ψ => by
      rw [← u]; simp [← Module.End.mul_apply, smul_smul, w0]⟩
def pE : E α n →* Sp n ℝ := (MonoidHom.fst _ _).comp (E α n).subtype
def ω : E α n →* SchwartzEndomorphisms n := (Units.coeHom _).comp ((MonoidHom.snd _ _).comp (E α n).subtype)
theorem E_ext {x y : E α n} (a : pE x = pE y) (b : ω x = ω y) : x = y := Subtype.ext (Prod.ext a (Units.ext b))
def zE : ℂˣ →* E α n := MonoidHom.codRestrict
  (MonoidHom.prod 1 (Units.map (algebraMap ℂ (SchwartzEndomorphisms n)).toMonoidHom)) _ fun z => ⟨fun a => by simp [Algebra.commutes],
    (z⁻¹).val, Units.ne_zero _, fun Φ Ψ => by simp [smul_smul]⟩
theorem ω_z (z : ℂˣ) : ω (zE z : E α n) = z.val • 1 := Algebra.algebraMap_eq_smul_one (A := SchwartzEndomorphisms n) z.val
theorem ω_z_mul (z : ℂˣ) (x : E α n) : ω (zE z * x) = z.val • ω x := by rw [map_mul, ω_z, smul_one_mul]
theorem p_z (z : ℂˣ) : pE (zE z : E α n) = 1 := rfl
include h in
theorem pE_eq_one_iff (x : E α n) : pE x = 1 ↔ ∃ z, x = zE z := by
  refine ⟨fun e => ?_, by rintro ⟨z, rfl⟩; rfl⟩
  obtain ⟨z, hz⟩ := schur' h x.2.2 ((show x.1.1 = 1 from e) ▸ x.2.1)
  exact ⟨z, E_ext e (by rw [ω_z]; exact hz)⟩
def eM : GL (Fin n) ℝ →* E α n :=
  MonoidHom.codRestrict (MonoidHom.prod siegelLeviHom₂ opM.toHomUnits) _ fun a => ⟨itw_mS_opM a, (uni_M a).conf⟩
def eN (b : Sym n ℝ) : E α n :=
  ⟨(nS b, ⟨opN α b, opN α (-b), by rw [← N_add, add_neg_cancel, N_zero],
    by rw [← N_add, neg_add_cancel, N_zero]⟩), itw_nS_opN b, (uni_N b).conf⟩
def eW : E α n := ⟨(wSp n _, (W_unit h).unit), itw_wSp_opW h, (uni_W h).conf⟩
theorem unitSign_mul (x y : ℝˣ) : sg (x * y).val = sg x * sg y := by
  rcases lt_or_gt_of_ne x.ne_zero with a | a <;> rcases lt_or_gt_of_ne y.ne_zero with c | c <;>
    simp [sg, mul_pos_iff, a, c, not_lt.2 a.le, not_lt.2 c.le]
theorem sg_mul_self₃ (x : ℝ) : sg x * sg x = 1 := by unfold sg; split_ifs <;> simp
def data (n : ℕ) : WeilCentralExtension n ℝ (E α n) where
  p := pE
  z := zE
  cen z x := E_ext (by simp [p_z]) (by simp [ω_z])
  inj a b e := Units.ext (by simpa [ω_z, g0_zero] using congrArg (fun T => ω T (g0 h n) 0) e)
  ker := pE_eq_one_iff h
  M := eM
  N := eN
  W := eW h
  pM _ := rfl
  pN _ := rfl
  pW := rfl
  N_add b b' := E_ext (siegelUnipotent_add₂ b b') (N_add b b')
  r1 a b := E_ext (siegelLevi_mul_siegelUnipotent a b) (opM_mul_opN a b)
  δ := 1
  r2 a := by rw [MonoidHom.one_apply, map_one, one_mul]; exact E_ext (weylElement_mul_siegelLevi a) (opW_mul_opM_eq h a)
  g := gg α
  r3 t := by
    obtain ⟨z, hz⟩ := (pE_eq_one_iff h (eW h * eN (dS t) * eW h *
      (eN (dS (-t⁻¹)) * eM (dg (-t⁻¹)) * eW h * eN (dS (-t⁻¹)))⁻¹)).1 (by
        rw [map_mul, map_inv, mul_inv_eq_one]
        exact symplectic_weyl_unipotent_weyl_relation _ _ _ rfl (dS_mul_dS_neg_inv t))
    rw [mul_inv_eq_iff_eq_mul] at hz
    rw [hz]; congr 2
    have := congrArg (fun T => ω T (g0 h n) 0) hz
    have q : ∀ s : Fin n → ℝˣ, opW h (opN α (dS s) (g0 h n)) 0 = cW α n *
        ∏ i, (Real.pi / (Real.pi * |α| - Real.pi * α * (s i).val * Complex.I : ℂ)) ^ (1 / 2 : ℂ) := fun s => by
      have := integral_gaussian_diagonal_quadratic h (fun i => (s i).val) 0
      simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, Complex.exp_zero, mul_one] at this
      rw [opW_apply, ← this]; simp only [opN_apply]; rfl
    simp only [ω_z_mul, map_mul] at this
    change opW h (opN α (dS t) (opW h (g0 h n))) 0 = z.val * opN α (dS (-t⁻¹)) (opM (dg (-t⁻¹))
      (opW h (opN α (dS (-t⁻¹)) (g0 h n)))) 0 at this
    rw [W_g0, q, opN_apply, opM_apply, zero_vecMul, zero_vecMul, q] at this
    simp only [gg_sqrt_relation h (t _), Finset.prod_mul_distrib, zero_dotProduct, zero_div, AddChar.map_zero_eq_one,
      Circle.coe_one, one_mul] at this
    have s : sq (dg (-t⁻¹)) = ∏ i, ((|(-(t i)⁻¹).val| ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [sq, det_diagonalGL₂, Finset.abs_prod, ← Real.finset_prod_rpow _ _ fun _ _ => abs_nonneg _, Complex.ofReal_prod]; rfl
    have n1 : sq (dg (-t⁻¹)) ≠ 0 := fun e => by
      have := sq_sq (dg (-t⁻¹)); rw [e, zero_mul] at this
      exact (abs_pos.2 (dg (-t⁻¹)).det_ne_zero).ne (by exact_mod_cast this)
    have n2 : cW α n ≠ 0 := by
      have := abs_pos.2 h; rw [cW]; exact_mod_cast (by positivity : (|α| ^ n) ^ (1 / 2 : ℝ) ≠ 0)
    have n3 : ∏ i, (Real.pi / (Real.pi * |α| - Real.pi * α * ((-t⁻¹) i).val * Complex.I : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ e => by
        have := (Complex.cpow_eq_zero_iff _ _).1 e
        rcases div_eq_zero_iff.1 this.1 with e | e
        · exact Real.pi_pos.ne' (by exact_mod_cast e)
        · simpa [Real.pi_pos.ne', h] using congrArg Complex.re e
    refine Units.ext (mul_right_cancel₀ (mul_ne_zero n1 (mul_ne_zero n2 n3)) (this.symm.trans ?_))
    rw [s, Units.coe_prod]; simp only [Pi.neg_apply, Pi.inv_apply]; ring
  g_sq t s := by
    have : sg (α * (t * s ^ 2).val) = sg (α * t) := by
      have := unitSign_mul (Units.mk0 α h * t) (s * s)
      rw [unitSign_mul s s, sg_mul_self₃, mul_one] at this
      simpa [pow_two, mul_assoc] using this
    simp only [gg, this, MonoidHom.one_apply, mul_one]
  g_mul a b := Units.ext (by
    have k : ∀ t : ℝˣ, sg (α * t) = sg α * sg t := fun t => unitSign_mul (Units.mk0 α h) t
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, gg_sq_eq_sg_mul_I, k]
    rw [← Units.val_mul a b, k, unitSign_mul a b, show sg (1 : ℝˣ).val = 1 by simp [sg]]; push_cast; ring)
end LocalHarmonicAnalysis.RealWeilRepresentation
end
end
section
open MeasureTheory Filter Topology Matrix SchwartzMap
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.RealWeilRepresentation
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.WeilRepresentationPresentation
variable {n : ℕ} {α : ℝ} (h : α ≠ 0)
def μμ (x : ℝ) : ℂˣ := if 0 < x then 1 else Units.mk0 Complex.I Complex.I_ne_zero
theorem μ_norm (x : ℝ) : ‖(μμ x).val‖ = 1 := by unfold μμ; split_ifs <;> simp
theorem κ_val (t : ℝˣ) : ((data h n).κ t).val = sg t := by
  change ((gg α 1 ^ 2 / gg α t ^ 2 : ℂˣ) : ℂ) = _
  have k : sg (α * t) = sg α * sg t := unitSign_mul (Units.mk0 α h) t
  simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, gg_sq_eq_sg_mul_I, k, Units.val_one, mul_one]
  unfold sg; split_ifs <;> simp
def γγ (α : ℝ) (n : ℕ) : ℂˣ := (μμ (-1) / gg α 1) ^ n
theorem γ_norm : ‖(γγ α n).val‖ = 1 := by
  have : ‖(gg α 1).val‖ = 1 := by
    have := congrArg norm (gg_sq_eq_sg_mul_I (α := α) 1)
    rw [norm_pow] at this
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (this.trans ?_)
    unfold sg; split_ifs <;> simp
  simp [γγ, μ_norm, this]
theorem μ_sq (t : ℝˣ) : μμ t ^ 2 = (data h n).κ t := Units.ext (by
  rw [κ_val]; unfold μμ sg; split_ifs <;> simp)
theorem ex_G : ∃ G : Subgroup (E α n), (∀ g, ∃ x ∈ G, pE x = g) ∧ (∀ c, zE c ∈ G ↔ c = 1 ∨ c = -1) ∧
    (∀ a : GL (Fin n) ℝ, zE (μμ a.val.det) * eM a ∈ G) ∧ (∀ b, eN b ∈ G) ∧ zE (γγ α n) * eW h ∈ G :=
  (data h n).exists_cover (fun t => μμ t) (μ_sq h) (γγ α n) (by
    rw [← μ_sq h, γγ, ← pow_mul, mul_comm n, pow_mul, ← mul_pow, div_pow]
    exact congrArg (· ^ n) (div_mul_cancel _ _))
def Good (x : E α n) : Prop := Uni (ω x) ∧ Continuous (ω x)
theorem Good.mul {x y : E α n} (a : Good x) (b : Good y) : Good (x * y) := by
  rw [Good, map_mul]; exact ⟨a.1.mul b.1, a.2.comp b.2⟩
theorem good_z {c : ℂˣ} (hc : ‖c.val‖ = 1) : Good (zE c : E α n) := by
  rw [Good, ω_z]
  refine ⟨fun Φ Ψ => ?_, continuous_const_smul c.val⟩
  simp only [ip, LinearMap.smul_apply, Module.End.one_apply, SchwartzMap.smul_apply, smul_eq_mul, map_mul,
    mul_mul_mul_comm (starRingEnd ℂ c.val), Complex.conj_mul', hc]; simp
theorem cM {X : Type} [TopologicalSpace X] {a : X → GL (Fin n) ℝ} {Φ : X → S n} (ha : Continuous a) (hΦ : Continuous Φ) :
    Continuous fun x => opM (a x) (Φ x) := continuous_opM.comp (f := fun x => (a x, Φ x)) (ha.prodMk hΦ)
theorem cN {X : Type} [TopologicalSpace X] {a : X → Sym n ℝ} {Φ : X → S n} (ha : Continuous a) (hΦ : Continuous Φ) :
    Continuous fun x => opN α (a x) (Φ x) := (continuous_opN α).comp (f := fun x => (a x, Φ x)) (ha.prodMk hΦ)
theorem ω_M (a) : ω (eM a : E α n) = opM a := rfl
theorem ω_N (a) : ω (eN a : E α n) = opN α a := rfl
theorem ω_W : ω (eW h : E α n) = opW h := rfl
theorem good_M (a) : Good (eM a : E α n) := by rw [Good, ω_M]; exact ⟨uni_M a, cM continuous_const continuous_id⟩
theorem good_N (a) : Good (eN a : E α n) := by rw [Good, ω_N]; exact ⟨uni_N a, cN continuous_const continuous_id⟩
theorem good_W : Good (eW h : E α n) := ⟨uni_W h, continuous_opW h⟩
theorem good_eW_inv : Good (eW h : E α n)⁻¹ := by
  obtain ⟨z, hz⟩ := (pE_eq_one_iff h (eW h * eW h * eM (dg fun _ : Fin n => -1))).1 (by
    change wSp n ℝ * wSp n ℝ * mS _ = 1
    rw [wSp_sq, ← siegelLevi_mul, ← diagonalGL_mul₂, ← siegelLevi_one₂, ← diagonalGL_one₃]; congr 2; funext; simp)
  have e : (eW h : E α n)⁻¹ = eW h * eM (dg fun _ : Fin n => -1) * zE z⁻¹ := by rw [map_inv, ← hz]; group
  refine ⟨fun Φ Ψ => ?_, ?_⟩
  · rw [← uni_W h]
    simp only [← ω_W, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  · have c := ((good_W h).mul (good_M (n := n) (dg fun _ => -1))).2
    rw [e, ← show zE z⁻¹ * _ = _ * zE z⁻¹ from (data h n).cen _ _, ω_z_mul]
    exact (c.const_smul (z⁻¹).val).congr fun _ => rfl
variable {G : Subgroup (E α n)} (g1 : ∀ g, ∃ x ∈ G, pE x = g) (g2 : ∀ c, zE c ∈ G ↔ c = 1 ∨ c = -1)
  (g3 : ∀ a : GL (Fin n) ℝ, zE (μμ a.val.det) * eM a ∈ G) (g4 : ∀ b, eN b ∈ G) (g5 : zE (γγ α n) * eW h ∈ G)
include h g2 in
theorem fib {x y : G} (e : pE x.1 = pE y.1) : x.1 = y.1 ∨ x.1 = zE (-1) * y.1 := by
  obtain ⟨z, hz⟩ := (pE_eq_one_iff h (x.1 * y.1⁻¹)).1 (by simp [e])
  rcases (g2 z).1 (hz ▸ mul_mem x.2 (inv_mem y.2)) with rfl | rfl
  · left; simpa [mul_inv_eq_one] using hz
  · right; exact mul_inv_eq_iff_eq_mul.1 hz
include g2 g3 g4 g5 in
theorem good_G (x : G) : Good x.1 := by
  let D : Subgroup (E α n) :=
    { carrier := {x | x ∈ G ∧ Good x ∧ Good x⁻¹}
      one_mem' := by simpa [G.one_mem] using good_z (α := α) (n := n) (c := 1) (by simp)
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, a.2.1.mul b.2.1, by rw [_root_.mul_inv_rev]; exact b.2.2.mul a.2.2⟩
      inv_mem' := fun a => ⟨inv_mem a.1, a.2.2, by simpa using a.2.1⟩ }
  obtain ⟨y, hy, e⟩ := WhittakerFunctionals.mem_of_siegelParabolic_weyl_mem (D.map pE) (fun a => ⟨_, ⟨g3 a, (good_z (μ_norm _)).mul (good_M a), by
      rw [_root_.mul_inv_rev, ← map_inv, ← map_inv]; exact (good_M _).mul (good_z (by simp [μ_norm]))⟩, one_mul _⟩)
    (fun b => ⟨_, ⟨g4 b, good_N b, (show (eN b : E α n)⁻¹ = eN (-b) from E_ext (by
      rw [map_inv]; exact (siegelUnipotent_neg₂ b).symm) rfl) ▸ good_N _⟩, rfl⟩)
    ⟨_, ⟨g5, (good_z γ_norm).mul (good_W h), by
      rw [_root_.mul_inv_rev, ← map_inv]; exact (good_eW_inv h).mul (good_z (by simp [γ_norm]))⟩, one_mul _⟩ (pE x.1)
  rcases fib h g2 (x := x) (y := ⟨y, hy.1⟩) e.symm with e | e <;> rw [e]
  · exact hy.2.1
  · exact (good_z (by simp)).mul hy.2.1
include g1 g2 g3 g4 g5 in
theorem sec (g₀ : Sp n ℝ) : ∃ s : Sp n ℝ → G, (∀ᶠ g in 𝓝 g₀, pE (s g).1 = g) ∧
    ∀ Φ, ContinuousAt (fun p : Sp n ℝ × S n => ω (s p.1).1 p.2) (g₀, Φ) := by
  classical
  choose b β h1 h2 using fun g : E5.Cell n ℝ => E5.cell_dec g.2
  have ca : Continuous fun g : E5.Cell n ℝ => E5.openCellLeviPart g.1 := E5.continuousOn_openCellLeviPart.domRestrict
  have cβ : Continuous β := by
    have : Continuous fun g => (β g).1 := by simp only [h1]; exact E5.continuousOn_openCellCoordinate.domRestrict
    exact this.subtype_mk _
  have cb : Continuous b := by
    have e : ∀ g, (b g).1 = ((mS (E5.openCellLeviPart g.1))⁻¹ * g.1 * (wSp n ℝ * nS (β g))⁻¹).val.toBlocks₁₂ := fun g => by
      rw [show (mS (E5.openCellLeviPart g.1))⁻¹ * g.1 * (wSp n ℝ * nS (β g))⁻¹ = nS (b g) by
        rw [mul_inv_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul, ← mul_assoc]; exact h2 g, siegelUnipotent_val, toBlocks_fromBlocks₁₂]
    have : Continuous fun g => (b g).1 := by
      simp only [e]
      exact continuous_matrix fun i j => (continuous_symplectic_entry (.inl i) (.inr j)).comp ((((continuous_siegelLevi₂.comp ca).inv).mul
        continuous_subtype_val).mul (continuous_const.mul (continuous_siegelUnipotent.comp cβ)).inv)
    exact this.subtype_mk _
  have cμ : Continuous fun a : GL (Fin n) ℝ => (μμ a.val.det).val := continuous_iff_continuousAt.2 fun a => by
    have c := (Units.continuous_val (M := Matrix (Fin n) (Fin n) ℝ)).matrix_det.continuousAt (x := a)
    rcases lt_or_gt_of_ne a.det_ne_zero with k | k
    · exact continuousAt_const.congr ((c.eventually_lt_const k).mono fun x hx => by
        simp only [μμ, if_neg (not_lt.2 hx.le)]; rfl)
    · exact continuousAt_const.congr ((c.eventually_const_lt k).mono fun x hx => by simp only [μμ, if_pos hx]; rfl)
  let t : E5.Cell n ℝ → G := fun g => ⟨_, mul_mem (mul_mem (g3 (E5.openCellLeviPart g.1)) (g4 (b g))) (mul_mem g5 (g4 (β g)))⟩
  have t1 : ∀ g, pE (t g).1 = g := fun g => by simp only [t, map_mul, p_z, one_mul]; exact (h2 g).symm
  have t2 : Continuous fun p : E5.Cell n ℝ × S n => ω (t p.1).1 p.2 := by
    simp only [t, map_mul, ω_z, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, ω_M, ω_N, ω_W]
    have c1 : Continuous fun p : E5.Cell n ℝ × S n => opW h (opN α (β p.1) p.2) :=
      (continuous_opW h).comp (cN (cβ.comp continuous_fst) continuous_snd)
    exact Continuous.smul (f := fun p : E5.Cell n ℝ × S n => (μμ (E5.openCellLeviPart p.1.1).val.det).val)
      ((cμ.comp ca).comp continuous_fst) (cM (ca.comp continuous_fst) (cN (cb.comp continuous_fst) ((c1.const_smul (γγ α n).val).congr fun _ => rfl)))
  obtain ⟨y, hy, e⟩ := g1 ((wSp n ℝ)⁻¹ * g₀)
  have o : {g | g * (pE y)⁻¹ ∈ E5.Cell n ℝ} ∈ 𝓝 g₀ := (E5.Cell_open.preimage (continuous_mul_const _)).mem_nhds (by
    simpa [e] using E5.w_mem)
  refine ⟨fun g => if k : g * (pE y)⁻¹ ∈ E5.Cell n ℝ then t ⟨_, k⟩ * ⟨y, hy⟩ else 1,
    mem_of_superset o fun g k => by simp [dif_pos (show g * (pE y)⁻¹ ∈ E5.Cell n ℝ from k), t1], fun Φ => ?_⟩
  refine ContinuousOn.continuousAt (s := {g | g * (pE y)⁻¹ ∈ E5.Cell n ℝ} ×ˢ Set.univ) ?_ (prod_mem_nhds o univ_mem)
  rw [continuousOn_iff_continuous_domRestrict]
  have c1 : Continuous fun p : ({g | g * (pE y)⁻¹ ∈ E5.Cell n ℝ} ×ˢ Set.univ : Set (Sp n ℝ × S n)) =>
      (⟨p.1.1 * (pE y)⁻¹, p.2.1⟩ : E5.Cell n ℝ) := by fun_prop
  refine (t2.comp (c1.prodMk ((good_G h g2 g3 g4 g5 ⟨y, hy⟩).2.comp continuous_subtype_val.snd))).congr fun p => ?_
  simp [dif_pos (show p.1.1 * (pE y)⁻¹ ∈ E5.Cell n ℝ from p.2.1)]
theorem sign_loc {X : Type} [TopologicalSpace X] {u v : X → S n} {x : X} (cu : ContinuousAt u x) (cv : ContinuousAt v x)
    (h0 : u x ≠ 0) (e : ∀ᶠ y in 𝓝 x, u y = v y ∨ u y = -v y) :
    (∀ᶠ y in 𝓝 x, u y ≠ -v y) ∨ ∀ᶠ y in 𝓝 x, u y ≠ v y := by
  have k : u x ≠ -u x := fun e => h0 (by
    have : (2 : ℂ) • u x = 0 := by rw [two_smul]; nth_rw 2 [e]; simp
    simpa using this)
  rcases e.self_of_nhds with e | e
  · exact .inl ((cu.prodMk cv.neg).eventually (isClosed_diagonal.isOpen_compl.mem_nhds (by simpa [← e] using k)))
  · exact .inr ((cu.prodMk cv).eventually (isClosed_diagonal.isOpen_compl.mem_nhds (by
      simpa [← neg_eq_iff_eq_neg.2 e] using k)))
def tau (G : Subgroup (E α n)) : TopologicalSpace G := .induced (fun x => (pE x.1, ω x.1 (g0 h n))) inferInstance
theorem ind : letI := tau h G; IsInducing fun x : G => (pE x.1, ω x.1 (g0 h n)) := letI := tau h G; ⟨rfl⟩
theorem cp : letI := tau h G; Continuous fun x : G => pE x.1 := letI := tau h G; (ind h).continuous.fst
theorem c0 : letI := tau h G; Continuous fun x : G => ω x.1 (g0 h n) := letI := tau h G; (ind h).continuous.snd
include h g2 g3 g4 g5 in
theorem ne (x : G) : ω x.1 (g0 h n) ≠ 0 := uni_ne h (good_G h g2 g3 g4 g5 x).1
theorem m1 (x : E α n) (Φ) : ω (zE (-1) * x) Φ = -ω x Φ := by simp [ω_z_mul]
theorem lift {X : Type} [TopologicalSpace X] {f : X → G} {x} (a : ContinuousAt (fun y => pE (f y).1) x)
    (b : ContinuousAt (fun y => ω (f y).1 (g0 h n)) x) : letI := tau h G; ContinuousAt f x :=
  letI := tau h G; (ind h).continuousAt_iff.2 (a.prodMk b)
include g1 g2 g3 g4 g5 in
theorem wc : letI := tau h G; Continuous fun p : G × S n => ω p.1.1 p.2 := by
  letI := tau h G
  have cp := cp (G := G) h
  have c0 := c0 (G := G) h
  have ne := ne h g2 g3 g4 g5
  have wc : Continuous fun p : G × S n => ω p.1.1 p.2 := continuous_iff_continuousAt.2 fun ⟨x, Φ⟩ => by
    obtain ⟨s, s1, s2⟩ := sec h g1 g2 g3 g4 g5 (pE x.1)
    have f := (cp.continuousAt.eventually s1).mono fun y k => fib h g2 (x := y) k.symm
    have c : ContinuousAt (fun p : G × S n => ω (s (pE p.1.1)).1 p.2) (x, Φ) :=
      ContinuousAt.comp (x := (x, Φ)) (f := fun p : G × S n => (pE p.1.1, p.2)) (s2 Φ) ((cp.comp continuous_fst).prodMk continuous_snd).continuousAt
    rcases sign_loc (v := fun y : G => ω (s (pE y.1)).1 (g0 h n)) c0.continuousAt ((s2 _).comp
      (f := fun y : G => (pE y.1, g0 h n)) (cp.prodMk continuous_const).continuousAt) (ne x)
      (f.mono fun y k => k.imp (fun k => by rw [← k]) fun k => by rw [← m1, ← k]) with k | k
    · exact c.congr ((continuous_fst.continuousAt (x := (x, Φ))).eventually ((f.and k).mono fun y ⟨a, b⟩ =>
        a.resolve_right fun a => b (by rw [← m1, ← a])) |>.mono fun p a => by simp only [← a])
    · exact c.neg.congr ((continuous_fst.continuousAt (x := (x, Φ))).eventually ((f.and k).mono fun y ⟨a, b⟩ =>
        a.resolve_left fun a => b (by rw [← a])) |>.mono fun p a => by simp only [Pi.neg_apply, ← m1, ← a])
  exact wc
include g1 g2 g3 g4 g5 in
theorem cm : letI := tau h G; ContinuousMul G := by
  letI := tau h G
  have cp := cp (G := G) h
  have c0 := c0 (G := G) h
  have ne := ne h g2 g3 g4 g5
  exact ⟨continuous_iff_continuousAt.2 fun p => lift h
    (by simp only [Subgroup.coe_mul, map_mul]; exact ((cp.comp continuous_fst).mul (cp.comp continuous_snd)).continuousAt) (by
      simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply]
      exact ((wc h g1 g2 g3 g4 g5).comp (f := fun p : G × G => (p.1, ω p.2.1 (g0 h n)))
        (continuous_fst.prodMk (c0.comp continuous_snd))).continuousAt)⟩
include g1 g2 g3 g4 g5 in
theorem cs : letI := tau h G; ∀ g, ∃ s : Sp n ℝ → G, (∀ᶠ g' in 𝓝 g, pE (s g').1 = g') ∧ ContinuousAt s g := by
  letI := tau h G
  have cp := cp (G := G) h
  have c0 := c0 (G := G) h
  have ne := ne h g2 g3 g4 g5
  have cs : ∀ g, ∃ s : Sp n ℝ → G, (∀ᶠ g' in 𝓝 g, pE (s g').1 = g') ∧ ContinuousAt s g := fun g => by
    obtain ⟨s, s1, s2⟩ := sec h g1 g2 g3 g4 g5 g
    exact ⟨s, s1, lift h (continuousAt_id.congr (s1.mono fun _ e => e.symm))
      (ContinuousAt.comp (x := g) (f := fun y => (y, g0 h n)) (s2 _) (by fun_prop))⟩
  exact cs
include g1 g2 g3 g4 g5 in
theorem tg : letI := tau h G; IsTopologicalGroup G := by
  letI := tau h G
  have cp := cp (G := G) h
  have c0 := c0 (G := G) h
  have ne := ne h g2 g3 g4 g5
  have cm := cm h g1 g2 g3 g4 g5
  have cs := cs h g1 g2 g3 g4 g5
  let zz : G := ⟨zE (-1), (g2 _).2 (.inr rfl)⟩
  have ci : ContinuousInv G := ⟨continuous_iff_continuousAt.2 fun x => by
    obtain ⟨s, s1, s2⟩ := cs (pE x.1)⁻¹
    have c : ContinuousAt (fun y : G => s (pE y.1)⁻¹) x := s2.comp (f := fun y : G => (pE y.1)⁻¹) cp.inv.continuousAt
    have f := (cp.inv.continuousAt.eventually s1).mono fun y k => fib h g2 (x := y * s (pE y.1)⁻¹) (y := 1) (by
      have k : pE (s (pE y.1)⁻¹).1 = (pE y.1)⁻¹ := k
      simp [k])
    rcases sign_loc (u := fun y : G => ω (y * s (pE y.1)⁻¹).1 (g0 h n)) (v := fun _ => g0 h n)
      (c0.continuousAt.comp (continuousAt_id.mul c)) continuousAt_const (ne _)
      (f.mono fun y k => k.imp (fun k => by simp [k]) fun k => by rw [k, m1]; simp) with k | k
    · exact c.congr ((f.and k).mono fun y ⟨a, b⟩ => eq_inv_of_mul_eq_one_right (Subtype.ext
        (a.resolve_right fun a => b (by rw [a, m1]; simp))))
    · exact (c.mul (continuousAt_const (y := zz⁻¹))).congr ((f.and k).mono fun y ⟨a, b⟩ => eq_inv_of_mul_eq_one_right (by
        show y * (s (pE y.1)⁻¹ * zz⁻¹) = 1
        rw [← mul_assoc, mul_inv_eq_one]
        exact Subtype.ext ((a.resolve_left fun a => b (by simp [a])).trans (mul_one _))))⟩
  exact {}
include g1 g2 g3 g4 g5 in
theorem nonempty_MpR : Nonempty (MpR n α) := by
  letI := tau h G
  have cp := cp (G := G) h
  have c0 := c0 (G := G) h
  have ne := ne h g2 g3 g4 g5
  have tg := tg h g1 g2 g3 g4 g5
  have cs := cs h g1 g2 g3 g4 g5
  have wc := wc h g1 g2 g3 g4 g5
  let zz : G := ⟨zE (-1), (g2 _).2 (.inr rfl)⟩
  let pr : G →* Sp n ℝ := pE.comp G.subtype
  have sj : Function.Surjective pr := fun g => let ⟨x, a, b⟩ := g1 g; ⟨⟨x, a⟩, b⟩
  have ker : ∀ x, pr x = 1 ↔ x = 1 ∨ x = zz := fun x => ⟨fun e => (fib h g2 (x := x) (y := 1) (e.trans (map_one _).symm)).imp
    Subtype.ext fun e => Subtype.ext (e.trans (mul_one _)), by rintro (rfl | rfl) <;> [exact map_one _; rfl]⟩
  have op : IsOpenMap pr := isOpenMap_iff_nhds_le.2 fun x => by
    obtain ⟨s, s1, s2⟩ := cs (pr x)
    have c : ContinuousAt (fun g => s g * ((s (pr x))⁻¹ * x)) (pr x) := s2.mul continuousAt_const
    intro U hU
    filter_upwards [s1, c.preimage_mem_nhds (by simpa using hU : pr ⁻¹' U ∈ 𝓝 _)] with g a b
    have a0 : pr (s (pr x)) = pr x := s1.self_of_nhds
    simpa [a0, show pr (s g) = g from a] using b
  have t2 : T2Space G := .of_injective_continuous (f := fun x : G => (pE x.1, ω x.1 (g0 h n))) (fun x y e => (fib h g2 (x := x) (y := y) (Prod.mk.inj e).1).elim Subtype.ext fun k => by
    have e2 : ω x.1 (g0 h n) = ω y.1 (g0 h n) := congrArg Prod.snd e
    rw [k, m1] at e2
    exact absurd (by
      have : (2 : ℂ) • ω y.1 (g0 h n) = 0 := by rw [two_smul]; nth_rw 1 [← e2]; simp
      simpa using this) (ne y)) (ind h).continuous
  exact ⟨{
    G := G, pr := pr, surj := sj, zz := zz, ker := ker
    cov := (IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom (op.isQuotientMap cp sj)
      (Set.Finite.isDiscrete ((Set.toFinite {1, zz}).subset fun x hx => (ker x).1 hx))).isCoveringMap
    central := fun x => Subtype.ext ((data h n).cen _ _)
    mt := fun a => ⟨_, g3 a⟩, proj_auxMap_eq := fun a => one_mul _, nt := fun b => ⟨_, g4 b⟩, proj_unipotentLift := fun _ => rfl
    wt := ⟨_, g5⟩, proj_weylLift := one_mul _
    γψ := fun x => (μμ x).val⁻¹, γψ_norm := fun x _ => by simp [μ_norm], γψ_pos := fun x hx => by simp [μμ, hx]
    γ0 := γγ α n * cW α n
    γ0_ne := mul_ne_zero (Units.ne_zero _) (by
      have := abs_pos.2 h; rw [cW]; exact_mod_cast (by positivity : (|α| ^ n) ^ (1 / 2 : ℝ) ≠ 0))
    ω := ω.comp G.subtype
    weilRep_central_eq_neg := fun Φ => by simpa using m1 1 Φ
    ω_n := fun b Φ x => by
      refine (opN_apply α b Φ x).trans ?_
      rw [ps_coe]; congr 2; push_cast; ring
    ω_m := fun a Φ x => by
      change ω (zE _ * eM a) Φ x = _
      rw [ω_z_mul, inv_inv, mul_assoc]; rfl
    ω_w := fun Φ y => by
      change ω (zE _ * eW h) Φ y = _
      rw [ω_z_mul, mul_assoc]
      refine congrArg ((γγ α n).val * ·) ((opW_apply h Φ y).trans (congrArg _ (integral_congr_ae (.of_forall fun x => ?_))))
      simp only [ps_coe]; congr 2; push_cast; ring
    ω_unit := fun g Φ => by
      have k : ∀ Φ : S n, ∫⁻ x, ‖Φ x‖ₑ ^ 2 = ENNReal.ofReal (ip Φ Φ).re := fun Φ => by
        simp only [ip, Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_re]
        rw [ofReal_integral_eq_lintegral_ofReal ((Φ.memLp 2 volume).integrable_norm_pow two_ne_zero)
          (.of_forall fun _ => by positivity)]
        simp [ENNReal.ofReal_pow]
      rw [k, k]; exact congrArg _ (congrArg _ ((good_G h g2 g3 g4 g5 g).1 Φ Φ))
    ω_cont := wc }⟩
end LocalHarmonicAnalysis.RealWeilRepresentation
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics NumberField
theorem mpR (n : ℕ) {α : ℝ} (h : α ≠ 0) : Nonempty (MpR n α) :=
  let ⟨_, a, b, c, d, e⟩ := RealWeilRepresentation.ex_G (n := n) h; RealWeilRepresentation.nonempty_MpR h a b c d e
theorem nonempty_CovR {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} (ψ : GlobalAddCharacter F S0) (n : ℕ) :
    Nonempty (SemilocalMetaplecticCovers ψ n) := ⟨⟨fun w => (mpR n (ψ.neR w)).some, fun v => (WeilRepresentationPresentation.mpS ψ n v).some⟩⟩
end LocalHarmonicAnalysis
end
end
