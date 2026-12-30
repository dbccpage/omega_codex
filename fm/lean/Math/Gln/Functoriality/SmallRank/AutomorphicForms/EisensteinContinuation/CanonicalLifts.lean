import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticBasic
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.UnipotentSquareRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.WhittakerContinuity
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.BruhatStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Main
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
section loc
variable {k : Type} [Field k] [CharZero k] {n : ℕ} {G : Type} [Group G] {pr : G →* Sp n k} {zz : G}
  {mt : GL (Fin n) k → G} {nt : Sym n k → G} {θ : G → ℂ}
theorem loc_unip (surj : Function.Surjective pr) (ker : ∀ x, pr x = 1 ↔ x = 1 ∨ x = zz)
    (pm : ∀ a, pr (mt a) = mS a) (pn : ∀ b, pr (nt b) = nS b) (θ1 : θ 1 = 1) (θz : ∀ x, θ (zz * x) = -θ x)
    {c : ℂ} (θm : ∀ a x, a.val.det = 1 → θ (mt a * x) = c * θ x) (θn : ∀ b x, θ (nt b * x) = θ x) :
    c * c = 1 ∧ ∀ v g : G, IsNilpotent ((pr v).val - 1) → (pr v).val.toBlocks₂₁ = 0 → θ v = 1 →
      (pr (g * v * g⁻¹)).val.toBlocks₂₁ = 0 → θ (g * v * g⁻¹) = 1 := by
  have eq : ∀ x y, pr x = pr y → x = y ∨ x = zz * y := fun x y h => by
    rcases (ker (x * y⁻¹)).1 (by simp [h]) with e | e
    · exact .inl (mul_inv_eq_one.1 e)
    · exact .inr (by rw [← e]; simp)
  have cc : c * c = 1 := by
    have h1 := θm 1 1 (by simp)
    rw [mul_one, θ1, mul_one] at h1
    rcases (ker (mt 1)).1 (by simp [pm]) with e | e
    · rw [← h1, e, θ1, one_mul]
    · have := θz 1
      rw [mul_one, θ1] at this
      rw [← h1, e, this]; simp
  have sq : ∀ r, IsNilpotent ((pr r).val - 1) → (pr r).val.toBlocks₂₁ = 0 → θ (r * r) = 1 := fun r h1 h2 => by
    obtain ⟨a, b, e⟩ := exists_eq_siegelLevi_mul_siegelUnipotent h2
    have d : a.val.det = 1 := by
      have := G1.det_unip (G1.nil_blk h2 h1)
      rwa [e, siegelLevi_mul_siegelUnipotent_val, toBlocks_fromBlocks₁₁] at this
    have : ∃ s : ℂ, s * s = 1 ∧ ∀ t, θ (r * t) = s * θ t := by
      rcases eq r (mt a * nt b) (by rw [map_mul, pm, pn, e]) with h | h
      · exact ⟨c, cc, fun t => by rw [h, mul_assoc, θm _ _ d, θn]⟩
      · exact ⟨-c, by simp [cc], fun t => by rw [h, mul_assoc, mul_assoc, θz, θm _ _ d, θn, neg_mul]⟩
    obtain ⟨s, s1, s2⟩ := this
    have := s2 1
    rw [mul_one] at this
    rw [s2, this, θ1, mul_one, s1]
  refine ⟨cc, fun v g h1 h2 h3 h4 => ?_⟩
  obtain ⟨r, r1, r2, r3, -⟩ := G1.exists_unique_unipotent_sqrt_symplectic h1
  obtain ⟨r, rfl⟩ := surj r
  have e1 : (pr g).val * (pr g⁻¹).val = 1 := by rw [← Submonoid.coe_mul, ← map_mul]; simp
  have e2 : (pr g⁻¹).val * (pr g).val = 1 := by rw [← Submonoid.coe_mul, ← map_mul]; simp
  let S : Subring (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) :=
    { carrier := {x | (pr g).val * x * (pr g⁻¹).val ∈ G1.sieg (Fin n) k}
      mul_mem' := fun {a b} ha hb => by
        have := (G1.sieg (Fin n) k).mul_mem ha hb
        simp only [mul_assoc] at this
        rw [← mul_assoc (pr g⁻¹).val, e2, one_mul] at this
        simpa only [Set.mem_ofPred_eq, mul_assoc] using this
      one_mem' := by simp only [Set.mem_ofPred_eq, mul_one, e1]; exact one_mem _
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, mul_add, add_mul]; exact add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, mul_zero, zero_mul]; exact zero_mem _
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, mul_neg, neg_mul]; exact neg_mem ha }
  have val : ∀ x, (pr (g * x * g⁻¹)).val = (pr g).val * (pr x).val * (pr g⁻¹).val := fun x => by
    rw [map_mul, map_mul]; rfl
  have a1 := sq r r1 (r3 (G1.sieg _ _) h2 G1.hf_sieg)
  have a2 := sq (g * r * g⁻¹) (by rw [val]; exact G1.nil_conj r1 e2 e1) (by
    rw [val]
    refine r3 S (by rw [val] at h4; exact h4) ?_
    show (pr g).val * _ * (pr g⁻¹).val ∈ G1.sieg (Fin n) k
    rw [← G1.hf_comm, mul_assoc, e1, mul_one]; exact G1.hf_sieg)
  rcases eq (r * r) v (by rw [map_mul, r2]) with h | h
  · rw [← h, ← a2]; congr 1; group
  · rw [h, θz, h3] at a1; norm_num at a1
theorem loc_w (ker : ∀ x, pr x = 1 ↔ x = 1 ∨ x = zz) (cen : ∀ x, zz * x = x * zz)
    (pm : ∀ a, pr (mt a) = mS a) {wt : G} (pw : pr wt = wSp n k) (θz : ∀ x, θ (zz * x) = -θ x)
    {γ : k → ℂ} (γn : ∀ x, x ≠ 0 → ‖γ x‖ = 1) {ab : GL (Fin n) k → ℝ} (ab0 : ∀ a, 0 < ab a)
    (θm : ∀ a x, θ (mt a * x) = (γ a.val.det)⁻¹ * ab a * θ x) {γ0 : ℂ} (h0 : γ0 ≠ 0) {p1 : ℝ} (hp : 0 < p1)
    (θw : θ wt = γ0 * p1) (θwm : ∀ a, ∃ p : ℝ, 0 ≤ p ∧ θ (wt * mt a) = γ0 * ((γ a.val.det)⁻¹ * p))
    {W : G} (hW : pr W = mS (Jn n k) * wSp n k) (a : GL (Fin n) k) :
    E4.sg (mt a * W * (mt (starGL a))⁻¹ * W⁻¹) = γ (starGL a).val.det * (γ a.val.det)⁻¹ := by
  set W0 := mt (Jn n k) * wt with hW0
  have e0 : mt a * W * (mt (starGL a))⁻¹ * W⁻¹ = mt a * W0 * (mt (starGL a))⁻¹ * W0⁻¹ := by
    rcases (ker (W * W0⁻¹)).1 (by simp [hW0, hW, pm, pw]) with e | e
    · rw [mul_inv_eq_one.1 e]
    · have : W = W0 * zz := by rw [← cen, ← e]; simp
      rw [this, _root_.mul_inv_rev]
      calc _ = mt a * W0 * (zz * (mt (starGL a))⁻¹) * zz⁻¹ * W0⁻¹ := by simp only [mul_assoc]
        _ = _ := by rw [cen]; simp only [mul_assoc, mul_inv_cancel_left]
  rw [e0]
  set y := mt a * W0 * (mt (starGL a))⁻¹ * W0⁻¹ with hy
  have ky : y = 1 ∨ y = zz := (ker y).1 (by
    have := w0_conj (starGL a)
    rw [starGL_starGL] at this
    simp only [hy, hW0, map_mul, map_inv, pm, pw, ← this]; group)
  have e1 : mt a * (mt (Jn n k) * wt) = y * (mt (Jn n k) * (wt * mt (starGL a))) := by rw [hy, hW0]; group
  obtain ⟨p, p0, e2⟩ := θwm (starGL a)
  have e3 := congrArg θ e1
  rw [E4.odd_apply_mul_eq_kernelSign_smul θz ky, θm, θm, θm, θw, e2, smul_eq_mul] at e3
  have nz : ∀ b : GL (Fin n) k, ‖γ b.val.det‖ = 1 := fun b => γn _ (gl_det_isUnit b).ne_zero
  have ne : ∀ b : GL (Fin n) k, γ b.val.det ≠ 0 := fun b => norm_ne_zero_iff.1 (by rw [nz]; simp)
  have n1 := ne a; have n2 := ne (starGL a); have n3 := ne (Jn n k)
  have n4 : (ab (Jn n k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ab0 _).ne'
  have e4 : ((ab a * p1 : ℝ) : ℂ) = (E4.sg y * γ a.val.det * (γ (starGL a).val.det)⁻¹) * p := by
    push_cast
    field_simp at e3 ⊢
    linear_combination e3
  have sn : ‖E4.sg y‖ = 1 := by unfold E4.sg; split_ifs <;> simp
  have e5 := congrArg norm e4
  have pp := mul_pos (ab0 a) hp
  rw [norm_mul, norm_mul, norm_mul, norm_inv, sn, nz, nz, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg pp.le, Real.norm_of_nonneg p0] at e5
  simp only [inv_one, one_mul] at e5
  rw [e5] at e4 pp
  have p2 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pp.ne'
  field_simp at e4 ⊢
  linear_combination -e4
end loc
theorem exists_pos_S (n : ℕ) : ∃ (Φ : SchwartzMap (Fin n → ℝ) ℂ) (b : (Fin n → ℝ) → ℝ), (∀ x, Φ x = b x) ∧
    (∀ x, 0 ≤ b x) ∧ 0 < ∫ x, b x := by
  let b : ContDiffBump (0 : Fin n → ℝ) := default
  exact ⟨HasCompactSupport.toSchwartzMap (f := fun x => (b x : ℂ))
    (b.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp))
    (Complex.ofRealCLM.contDiff.comp b.contDiff), b, fun _ => rfl, fun _ => b.nonneg, b.integral_pos⟩
theorem w_re {n : ℕ} {α : ℝ} (N : MpR n α) {W : N.G} (hW : N.pr W = mS (Jn n ℝ) * wSp n ℝ) (a) :
    E4.sg (N.mt a * W * (N.mt (starGL a))⁻¹ * W⁻¹) = N.γψ (starGL a).val.det * (N.γψ a.val.det)⁻¹ := by
  obtain ⟨Φ, b, e, b0, bp⟩ := exists_pos_S n
  refine loc_w (θ := fun x => N.ω x Φ 0) (ab := fun a => |a.val.det| ^ (1 / 2 : ℝ)) N.ker N.central N.proj_auxMap_eq
    N.proj_weylLift (fun x => by simp [N.weilRep_central_eq_neg]) N.γψ_norm
    (fun a => Real.rpow_pos_of_pos (abs_pos.2 (gl_det_isUnit a).ne_zero) _)
    (fun a x => by rw [E4.ωr_mul, N.ω_m, zero_vecMul]) N.γ0_ne bp
    (by simp [N.ω_w, e, integral_complex_ofReal]) (fun a => ⟨|a.val.det| ^ (1 / 2 : ℝ) * ∫ x, b (x ᵥ* a.val),
      mul_nonneg (by positivity) (integral_nonneg fun _ => b0 _), ?_⟩) hW a
  simp only [E4.ωr_mul, N.ω_w, N.ω_m, dotProduct_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, e]
  rw [integral_const_mul, integral_complex_ofReal]; push_cast; ring
theorem w_fin {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle} (N : Mp n v χ)
    {W : N.G} (hW : N.pr W = mS (Jn n _) * wSp n _) (a) :
    E4.sg (N.mt a * W * (N.mt (starGL a))⁻¹ * W⁻¹) = N.γψ (starGL a).val.det * (N.γψ a.val.det)⁻¹ := by
  classical
  have e : ∀ x, (LA.oS n v).1 x = ((if ‖x‖ ≤ 1 then 1 else 0 : ℝ) : ℂ) := fun x => by
    rw [LA.oS_val_eq_oneO, integralVectorIndicator]; split_ifs <;> simp
  refine loc_w (θ := E4.θf N) (ab := fun a => ‖a.val.det‖ ^ (1 / 2 : ℝ)) (p1 := 1) N.ker N.central N.proj_auxMap_eq
    N.proj_weylLift (E4.finiteTheta_center_mul N) N.γψ_norm
    (fun a => Real.rpow_pos_of_pos (norm_pos_iff.2 (gl_det_isUnit a).ne_zero) _) (E4.θf_m N) N.γ0_ne one_pos
    ?_ (fun a => ⟨‖a.val.det‖ ^ (1 / 2 : ℝ) * ∫ x, (if ‖x ᵥ* a.val‖ ≤ 1 then 1 else 0 : ℝ) ∂integralVectorHaar n v,
      mul_nonneg (by positivity) (integral_nonneg fun _ => by dsimp only; split_ifs <;> simp), ?_⟩) hW a
  · simp only [E4.θf, N.ω_w, dotProduct_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one, e]
    rw [integral_complex_ofReal]
    have : ∫ x, (if ‖x‖ ≤ 1 then 1 else 0 : ℝ) ∂integralVectorHaar n v = (integralVectorHaar n v).real {x | ‖x‖ ≤ 1} := by
      rw [← integral_indicator_one (isClosed_le continuous_norm continuous_const).measurableSet]
      exact integral_congr_ae (.of_forall fun x => by simp [Set.indicator_apply])
    rw [this, Measure.real, vectorVolume_unitBall]; simp
  · simp only [E4.θf, LA.ω_mul, N.ω_w, N.ω_m, dotProduct_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one, e]
    rw [integral_const_mul, integral_complex_ofReal]; push_cast; ring
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
theorem w0_m (a : AdelicGL F S0 (Fin n)) :
    γH C M (E6.adelicContragredient a) * (γH C M a)⁻¹ * (γH C M (E6.adelicContragredient a) * (γH C M a)⁻¹) = 1 ∧
    ∀ {Φ : AdelicMetaplecticGroup C M → ℂ} (h : E4.Gen Φ) (t), Φ ((longWeylElementLift C M)⁻¹ * mH C M a * t) =
      γH C M (E6.adelicContragredient a) * (γH C M a)⁻¹ * Φ (mH C M (E6.adelicContragredient a) * (longWeylElementLift C M)⁻¹ * t) := by
  set W := longWeylElementLift C M
  have hW : prH C M W = ιG S0 (mS (Jn n F) * wSp n F) := metaplecticProjection_lift _
  have k : ∀ {A : Type} [CommRing A] (f : F →+* A), spMap f (mS (Jn n F) * wSp n F) = mS (Jn n A) * wSp n A :=
    fun f => by rw [spMap_mul, spMap_siegelLevi, map_antidiagonalMatrix, spMap_wSp]
  set y := mH C M a * W * (mH C M (E6.adelicContragredient a))⁻¹ * W⁻¹ with hy
  obtain ⟨a1, a2, -, a3⟩ := mH_components (C := C) (M := M) a
  obtain ⟨b1, b2, -, b3⟩ := mH_components (C := C) (M := M) (E6.adelicContragredient a)
  have ky : prH C M y = 1 := by
    have h : ιG S0 (mS (Jn n F) * wSp n F) * mA (E6.adelicContragredient a) = mA a * ιG S0 (mS (Jn n F) * wSp n F) := by
      have k' : ∀ {A : Type} [CommRing A] (f : F →+* A) (b : GL (Fin n) A), spMap f (mS (Jn n F) * wSp n F) *
        mS (starGL b) = mS b * spMap f (mS (Jn n F) * wSp n F) := fun f b => by rw [k, w0_conj]; simp
      refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun v => ?_)) (k' _ _)
      · exact (congrArg (fun b => _ * mS b) (map_starGL _ _)).trans (k' _ _)
      · exact (congrArg (fun b => _ * mS b) (map_starGL _ _)).trans (k' _ _)
    simp only [hy, metaplecticProjection_mul, metaplecticProjection_inv, metaplecticProjection_leviLift, hW, ← h]; group
  have s1 : ∀ w, E4.sg (y.1.1 w) = (C.re w).γψ (evR w (E6.adelicContragredient a).1.val.det) *
      ((C.re w).γψ (evR w a.1.val.det))⁻¹ := fun w => by
    have := w_re (C.re w) (W := W.1.1 w) (by rw [proj_real_component_eq, hW]; exact k _) (GeneralLinearGroup.map (evR w) a.1)
    rw [← map_starGL, E4.det_map, E4.det_map, ← a1] at this
    exact (congrArg E4.sg (by simp [hy, b1]; rfl)).trans this
  have s2 : ∀ w, E4.sg (y.1.2 w) = (C.fin w).γψ (evS w (E6.adelicContragredient a).1.val.det) *
      ((C.fin w).γψ (evS w a.1.val.det))⁻¹ := fun w => by
    have := w_fin (C.fin w) (W := W.1.2 w) (by rw [pr_fin_eq_prH_component, hW]; exact k _) (GeneralLinearGroup.map (evS w) a.1)
    rw [← map_starGL, E4.det_map, E4.det_map, ← a2] at this
    exact (congrArg E4.sg (by simp [hy, b2]; rfl)).trans this
  have s3 : ∀ w, E4.sg (y.2.1.2 w) = (M w).γψ (finiteAdeleEval w (E6.adelicContragredient a).2.val.det) *
      ((M w).γψ (finiteAdeleEval w a.2.val.det))⁻¹ := fun w => by
    have := w_fin (M w) (W := W.2.1.2 w) (by
      rw [proj_finite_component_eq, hW]; exact (spMap_spMap _ _ _).trans (k _)) (GeneralLinearGroup.map (finiteAdeleEval w) a.2)
    rw [← map_starGL, E4.det_map, E4.det_map, ← a3] at this
    exact (congrArg E4.sg (by simp [hy, b3]; rfl)).trans this
  have e : ∀ t, W⁻¹ * mH C M a * t = y * (mH C M (E6.adelicContragredient a) * W⁻¹ * t) := fun t => by
    have := (GlobalIntertwining.ker_comm ky W⁻¹).1
    calc _ = W⁻¹ * y * (W * (mH C M (E6.adelicContragredient a) * W⁻¹ * W) * W⁻¹ * t) := by rw [hy]; group
      _ = _ := by rw [← this]; group
  suffices k2 : E4.eR y.1 * E4.eF y.2 = γH C M (E6.adelicContragredient a) * (γH C M a)⁻¹ from
    ⟨k2 ▸ isKernelSign_mul_self (C := C) (M := M) ⟨ky, rfl⟩, fun h t => by rw [e, h y _ ky, smul_eq_mul, k2]⟩
  rw [E4.eR, E4.eF]
  simp only [s1, s2, s3, Finset.prod_mul_distrib, Finset.prod_inv_distrib, γH]
  rw [GlobalWeilRepresentation.fp_mul (γ_ae (M := M) _) ((γ_ae (M := M) a.2).mono fun v h => by simp [h]), finprod_inv_distrib]
  simp only [mul_inv]; ring
end EisensteinContinuation.C
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
def κ (C : SemilocalMetaplecticCovers ψ n) (M : Mps ψ n) (u : GA F S0 n) : AdelicMetaplecticGroup C M := mH C M 1 * uH C M u
theorem adelicProj_canonicalLift {j} (hj : j ≤ n) {u : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j)) : prH C M (κ C M u) = u := by
  rw [κ, metaplecticProjection_mul, GlobalIntertwining.prH_mH_one, one_mul, prH_uH_eq_of_mem_radA hj hu]
theorem γ1_inv : (γH C M 1)⁻¹ = γH C M 1 := inv_eq_of_mul_eq_one_left isKernelSign_leviLift_one.2
theorem gen_κ {j} (hj : j ≤ n) {u : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j)) {φ : AdelicMetaplecticGroup C M → ℂ} (h : E4.Gen φ) (x) :
    (γH C M (lev u))⁻¹ * φ (uH C M u * x) = φ (κ C M u * x) := by
  rw [κ, mul_assoc, h.isZ _ _ _ isKernelSign_leviLift_one.1, GlobalIntertwining.γH_N (lev_spec hj hu).1, γ1_inv]
theorem ωA_κ {j} (hj : j ≤ n) {u : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j)) {ΦR Φ} (c : IsPureSchwartzTensor Φ) (t) :
    ωA C M ΦR Φ (κ C M u * t) 0 0 = ωA C M ΦR Φ t 0 0 := by
  obtain ⟨h1, h2⟩ := lev_spec hj hu
  rw [κ, uH, mul_assoc, mul_assoc, ωA_Z c isKernelSign_leviLift_one.1, ωA_m c, GlobalIntertwining.γH_N h1, GlobalIntertwining.abDet_N h1, zero_vecMul,
    zero_vecMul, GlobalIntertwining.ωA_n0 c h2]
  simp [mul_inv_cancel_left₀ (γH_ne (C := C) (M := M) 1)]
theorem R_κκ {j} (hj : j ≤ n) {u v : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j)) (hv : v ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j)) :
    GlobalIntertwining.R M C (κ C M (u * v)) (κ C M u * κ C M v) :=
  ⟨by rw [metaplecticProjection_mul, adelicProj_canonicalLift hj hu, adelicProj_canonicalLift hj hv, adelicProj_canonicalLift hj (mul_mem hu hv)], fun _ _ c t => by
    rw [ωA_κ hj (mul_mem hu hv) c, mul_assoc, ωA_κ hj hu c, ωA_κ hj hv c]⟩
theorem R_κn {u : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) : GlobalIntertwining.R M C (κ C M u) (nH C M u) :=
  ⟨by rw [adelicProj_canonicalLift le_rfl hu, metaplecticProjection_unipotentLift hu], fun _ _ c t => by rw [ωA_κ le_rfl hu c, GlobalIntertwining.ωA_n0 c hu]⟩
theorem R_κ1 {j} (hj : j ≤ n) : GlobalIntertwining.R M C (κ C M 1) 1 :=
  ⟨by rw [adelicProj_canonicalLift hj (one_mem _), metaplecticProjection_one], fun _ _ c t => by rw [ωA_κ hj (one_mem _) c, one_mul]⟩
theorem eps_R (hε : IsEps C M ε) {x y : AdelicMetaplecticGroup C M} (h : GlobalIntertwining.R M C x y) (hy : prH C M y ∈ ΓG S0 n) : ε x = ε y := by
  obtain ⟨z, hz, rfl⟩ := h.ex
  rw [eps_mul hε (hz.1 ▸ one_mem _) hy, eps_Z hε hz, one_mul]
theorem eps_κ (hε : IsEps C M ε) {j} (hj : j ≤ n) {η : Sp n F} (hη : η ∈ unipotentRadicalSp (maximalParabolicWeight n j) F) :
    ε (κ C M (ιG S0 η)) = 1 := by
  obtain ⟨a, b, ha, rfl⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 (maximalParabolicRadical_le_borelRadical j hj hη)
  have hN : (rationalToAdelicGL₃ a : AdelicGL F S0 (Fin n)) ∈ LeviUnipotentRadical F S0 n := GlobalIntertwining.leviUnipotentRadical_mem_iff.2 ⟨ha.map _, ha.map _⟩
  have hb : ιG S0 (nS b) ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n) := rationalEmbedding_mem_adelicUnipotentRadicalSp.2 (mem_siegelRadical_iff.2 ⟨_, rfl⟩)
  have p1 : prH C M (mH C M (rationalToAdelicGL₃ a)) ∈ ΓG S0 n := by rw [metaplecticProjection_leviLift, mA_ratGL_eq_siegelLevi]; exact mem_ΓG.2 ⟨_, rfl⟩
  have p2 : prH C M (nH C M (ιG S0 (nS b))) ∈ ΓG S0 n := by rw [metaplecticProjection_unipotentLift hb]; exact mem_ΓG.2 ⟨_, rfl⟩
  have p0 : prH C M (mH C M 1) ∈ ΓG S0 n := by rw [GlobalIntertwining.prH_mH_one]; exact one_mem _
  have p3 : prH C M (mH C M (rationalToAdelicGL₃ a) * nH C M (ιG S0 (nS b))) ∈ ΓG S0 n := by rw [metaplecticProjection_mul]; exact mul_mem p1 p2
  rw [eps_R hε (y := mH C M 1 * (mH C M (rationalToAdelicGL₃ a) * nH C M (ιG S0 (nS b)))) ⟨by
      rw [adelicProj_canonicalLift hj (rationalEmbedding_mem_adelicUnipotentRadicalSp.2 hη), metaplecticProjection_mul, metaplecticProjection_mul, GlobalIntertwining.prH_mH_one, one_mul, metaplecticProjection_leviLift, metaplecticProjection_unipotentLift hb, mA_ratGL_eq_siegelLevi,
        ιG_mul], fun _ _ c t => by
      rw [ωA_κ hj (rationalEmbedding_mem_adelicUnipotentRadicalSp.2 hη) c, mul_assoc, mul_assoc, ωA_Z c isKernelSign_leviLift_one.1, ωA_m c, GlobalIntertwining.γH_N hN,
        GlobalIntertwining.abDet_N hN, zero_vecMul, zero_vecMul, GlobalIntertwining.ωA_n0 c hb]
      simp [mul_inv_cancel_left₀ (γH_ne (C := C) (M := M) 1)]⟩ (by rw [metaplecticProjection_mul]; exact mul_mem p0 p3),
    eps_mul hε p0 p3, eps_mul hε p1 p2, eps_Z hε isKernelSign_leviLift_one.1, eps_m hε, eps_n hε, GlobalIntertwining.γH_N hN, mul_one,
    isKernelSign_leviLift_one.2]
theorem blk {A : Type} [CommRing A] (a : GL (Fin n) A) (b) : (mS a * nS b).val.toBlocks₂₁ = 0 := by
  rw [siegelLevi_mul_siegelUnipotent_val]; simp
theorem Θ_conj {j} (hj : j ≤ n) {v : GA F S0 n} (hv : v ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j)) (g : AdelicMetaplecticGroup C M) {a u'}
    (hu' : u' ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) (h : prH C M g * v * (prH C M g)⁻¹ = mA a * u') :
    E4.Θ (g * κ C M v * g⁻¹) = 1 := by
  obtain ⟨l1, l2⟩ := lev_spec hj hv
  obtain ⟨d1, d2⟩ := GlobalIntertwining.leviUnipotentRadical_mem_iff.1 l1
  obtain ⟨a1, a2, -, a3⟩ := mH_components (C := C) (M := M) 1
  obtain ⟨b1, b2, -, b3⟩ := mH_components (C := C) (M := M) (lev v)
  obtain ⟨-, n1, n2, n3⟩ := nH_exists_components (C := C) (M := M) l2
  obtain ⟨r1, r2, r3⟩ := mem_adelicRadicalSp_iff.1 hv
  obtain ⟨s1, s2, s3⟩ := exists_siegelUnipotent_components_of_mem_radical hu'
  obtain ⟨t1, t2, t3⟩ := exists_siegelUnipotent_components_of_mem_radical l2
  have pv := adelicProj_canonicalLift (C := C) (M := M) hj hv
  have hv' : v = mA (lev v) * ((mA (lev v))⁻¹ * v) := by simp
  have pg : prH C M (g * κ C M v * g⁻¹) = mA a * u' := by rw [metaplecticProjection_mul, metaplecticProjection_mul, metaplecticProjection_inv, pv, h]
  have q1 : ∀ w, E4.θr (C.re w) ((g * κ C M v * g⁻¹).1.1 w) = 1 := fun w => by
    obtain ⟨cc, k⟩ := loc_unip (c := ((C.re w).γψ 1)⁻¹) (C.re w).surj (C.re w).ker (C.re w).proj_auxMap_eq (C.re w).proj_unipotentLift
      (E4.θr_one _) (E4.realTheta_center_mul _) (fun a x d => by rw [E4.θr_m, d]; simp) (E4.θr_n _)
    refine k ((κ C M v).1.1 w) (g.1.1 w) (by rw [proj_real_component_eq, pv]; exact G1.rad_nil (r1 w)) ?_ ?_ ?_
    · obtain ⟨b, e⟩ := t1 w
      rw [proj_real_component_eq, pv, hv']
      exact (congrArg (fun y => (mS _ * y : Sp n ℝ).val.toBlocks₂₁) e).trans (blk _ _)
    · obtain ⟨b, e⟩ := n1 w
      show E4.θr _ ((mH C M 1).1.1 w * ((mH C M (lev v)).1.1 w * (nH C M _).1.1 w)) = 1
      rw [a1, b1, e, E4.θr_m, E4.θr_m, ← mul_one ((C.re w).nt b), E4.θr_n, E4.θr_one, (d1.map _).det]
      simpa using cc
    · obtain ⟨b, e⟩ := s1 w
      exact (congrArg (fun y : GA F S0 n => (y.1.1 w).val.toBlocks₂₁) pg).trans
        ((congrArg (fun y => (mS _ * y : Sp n ℝ).val.toBlocks₂₁) e).trans (blk _ _))
  have q2 : ∀ w, E4.θf (C.fin w) ((g * κ C M v * g⁻¹).1.2 w) = 1 := fun w => by
    obtain ⟨cc, k⟩ := loc_unip (c := ((C.fin w).γψ 1)⁻¹) (C.fin w).surj (C.fin w).ker (C.fin w).proj_auxMap_eq
      (C.fin w).proj_unipotentLift (E4.θf_one _) (E4.finiteTheta_center_mul _) (fun a x d => by rw [E4.θf_m, d]; simp) (E4.θf_n _)
    refine k ((κ C M v).1.2 w) (g.1.2 w) (by rw [pr_fin_eq_prH_component, pv]; exact G1.rad_nil (r2 w)) ?_ ?_ ?_
    · obtain ⟨b, e⟩ := t2 w
      rw [pr_fin_eq_prH_component, pv, hv']
      exact (congrArg (fun y => (mS _ * y : Sp n _).val.toBlocks₂₁) e).trans (blk _ _)
    · obtain ⟨b, e⟩ := n2 w
      show E4.θf _ ((mH C M 1).1.2 w * ((mH C M (lev v)).1.2 w * (nH C M _).1.2 w)) = 1
      rw [a2, b2, e, E4.θf_m, E4.θf_m, ← mul_one ((C.fin w).nt b), E4.θf_n, E4.θf_one, (d1.map _).det]
      simpa using cc
    · obtain ⟨b, e⟩ := s2 w
      exact (congrArg (fun y : GA F S0 n => (y.1.2 w).val.toBlocks₂₁) pg).trans
        ((congrArg (fun y => (mS _ * y : Sp n _).val.toBlocks₂₁) e).trans (blk _ _))
  have q3 : ∀ w, E4.θf (M w) ((g * κ C M v * g⁻¹).2.1.2 w) = 1 := fun w => by
    obtain ⟨cc, k⟩ := loc_unip (c := ((M w).γψ 1)⁻¹) (M w).surj (M w).ker (M w).proj_auxMap_eq
      (M w).proj_unipotentLift (E4.θf_one _) (E4.finiteTheta_center_mul _) (fun a x d => by rw [E4.θf_m, d]; simp) (E4.θf_n _)
    refine k ((κ C M v).2.1.2 w) (g.2.1.2 w) (by rw [proj_finite_component_eq, pv]; exact G1.rad_nil (r3.map _)) ?_ ?_ ?_
    · obtain ⟨b, e⟩ := t3
      rw [proj_finite_component_eq, pv, hv', Prod.snd_mul, e, spMap_mul, spMap_siegelUnipotent]
      show (spMap _ (mS _) * _).val.toBlocks₂₁ = 0
      rw [spMap_siegelLevi]; exact blk _ _
    · obtain ⟨b, e⟩ := n3 w
      show E4.θf _ ((mH C M 1).2.1.2 w * ((mH C M (lev v)).2.1.2 w * (nH C M _).2.1.2 w)) = 1
      rw [a3, b3, e, E4.θf_m, E4.θf_m, ← mul_one ((M w).nt b), E4.θf_n, E4.θf_one, (d2.map _).det]
      simpa using cc
    · obtain ⟨b, e⟩ := s3
      refine (congrArg (fun y : Sp n _ => y.val.toBlocks₂₁) (proj_finite_component_eq (g * κ C M v * g⁻¹) w)).trans ?_
      rw [pg, Prod.snd_mul, e, spMap_mul, spMap_siegelUnipotent]
      show (spMap _ (mS _) * _).val.toBlocks₂₁ = 0
      rw [spMap_siegelLevi]; exact blk _ _
  simp only [E4.Θ, E4.ΘR, E4.ΘF, q1, q2, q3]; simp
theorem cont_κ (hn : 1 ≤ n) {j} (hj : j ≤ n) {φ : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M φ) (y x) :
    Continuous fun u : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n j) => φ (y * κ C M u.1 * x) := by
  obtain ⟨a, b, c, d⟩ := GlobalIntertwining.exists_Φ x
  have e : ∀ t, ωH C M a b t 0 = ωA C M a b t 0 0 := fun t => by simp [ωH_eq, ← Pi.zero_def]
  have h2 := (stTheta (M := M) hn a b c).2.1 0
  refine ((E4.continuous_mul_lift_of_genuine (GlobalIntertwining.gen_left h y) h2).comp (continuous_subtype_val.mul
    (continuous_const (y := prH C M x)))).congr fun u => ?_
  simp only [Function.comp]
  rw [E4.Gen.mul_eq (E4.GenFn.gen (GlobalIntertwining.gen_left h y)) (E4.GenFn.gen h2) (y := κ C M u.1 * x)
    (by rw [metaplecticProjection_lift, metaplecticProjection_mul, adelicProj_canonicalLift hj u.2]; rfl), e, ωA_κ hj u.2 c, d, mul_one, mul_assoc]
theorem lift_indep (hε : IsEps C M ε) {Φ : AdelicMetaplecticGroup C M → ℂ} (h : E4.Gen Φ) {g g' : AdelicMetaplecticGroup C M}
    (e : prH C M g = prH C M g') (hg : prH C M g' ∈ ΓG S0 n) (y) : ε g * Φ (g * y) = ε g' * Φ (g' * y) := by
  obtain ⟨z, s, hz, rfl⟩ := lift_eq e
  rw [eps_mul hε (hz.1 ▸ one_mem _) hg, eps_Z hε hz, mul_assoc z, h.isZ _ _ _ hz]
  linear_combination (ε g' * Φ (g' * y)) * isKernelSign_mul_self hz
theorem W_props (hn : 1 ≤ n) (hε : IsEps C M ε) (hρ : l.Cusp ρ) {w : AdelicMetaplecticGroup C M → ℂ}
    (h : w ∈ 𝒲 ρ f false ⊔ 𝒲 ρ f true) : w ∈ 𝒢 f ∧ E4.IsSiegelUnipotentInvariant w ∧ (∀ x, metaplecticLeviRestriction w x ∈ C2L l) ∧
    ∀ p a b, prH C M p = ιG S0 (mS a * nS b) → ∀ x, w (p * x) = ε p * w x := by
  have : NeZero n := ⟨by omega⟩
  refine W_ind (P := fun w => w ∈ 𝒢 f ∧ E4.IsSiegelUnipotentInvariant w ∧ (∀ x, metaplecticLeviRestriction w x ∈ C2L l) ∧
    ∀ p a b, prH C M p = ιG S0 (mS a * nS b) → ∀ x, w (p * x) = ε p * w x) (fun du w h => ?_) ?_ h
  · refine ⟨W_G h, h.1.2.2.1, fun x => ?_, fun p a b hp x => sec_rat hn hε hρ h.1 hp x⟩
    obtain ⟨ρ', h1, h2⟩ := E6.sec_false hn hρ h.1
    obtain ⟨φ, hφ, e⟩ := sec_res h2 x
    simp only [Bool.false_eq_true, if_false, E2.ex_coe] at e
    exact e ▸ h1.1.1 hφ
  · rintro a b ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    refine ⟨add_mem a1 b1, fun u hu x => by simp [a2 u hu x, b2 u hu x], fun x => ?_,
      fun p s t hp x => by simp [a4 p s t hp x, b4 p s t hp x, mul_add]⟩
    have := AbstractUnfolding.C2_sub (a3 x) (C2_smul (b3 x) (-1))
    rw [metaplecticLeviRestriction_add]; simpa using this
end EisensteinContinuation.C
end
end
