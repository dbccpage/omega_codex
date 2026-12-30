import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.HeightFunction
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.NormOneProjection
import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.WeilRepresentationSmoothness
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E4
open AdelicSymplecticBasics GlobalWeilRepresentation AdelicThetaCover
open Classical in
def sg {G : Type} [One G] (z : G) : ℂ := if z = 1 then 1 else -1
theorem kernelSign_mul_self {G : Type} [One G] (z : G) : sg z * sg z = 1 := by unfold sg; split_ifs <;> simp
@[simp] theorem kernelSign_one {G : Type} [One G] : sg (1 : G) = 1 := if_pos rfl
theorem odd_apply_mul_eq_kernelSign_smul {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X] {zz z : G} {g : G → X}
    (hg : ∀ x, g (zz * x) = -g x) (hz : z = 1 ∨ z = zz) (x) : g (z * x) = sg z • g x := by
  unfold sg; split_ifs with h
  · simp [h]
  · rw [hz.resolve_left h, hg]; simp
theorem exists_S1 (n : ℕ) : ∃ Φ : SchwartzMap (Fin n → ℝ) ℂ, Φ 0 = 1 := by
  let b : ContDiffBump (0 : Fin n → ℝ) := default
  refine ⟨HasCompactSupport.toSchwartzMap (f := fun x => (b x : ℂ))
    (b.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp))
    (Complex.ofRealCLM.contDiff.comp b.contDiff), ?_⟩
  show ((b 0 : ℝ) : ℂ) = 1
  rw [b.one_of_mem_closedBall (by simp [b.rIn_pos.le])]; simp
def S1 (n : ℕ) : SchwartzMap (Fin n → ℝ) ℂ := (exists_S1 n).choose
section re
variable {n : ℕ} {α : ℝ} (N : MpR n α)
def θr (x : N.G) : ℂ := N.ω x (S1 n) 0
theorem ωr_mul (x y : N.G) (Φ) : N.ω (x * y) Φ = N.ω x (N.ω y Φ) := by rw [map_mul]; rfl
theorem θr_one : θr N 1 = 1 := by simp [θr, S1, (exists_S1 n).choose_spec]
theorem realTheta_center_mul (x) : θr N (N.zz * x) = -θr N x := by simp [θr, ωr_mul, N.weilRep_central_eq_neg]
theorem θr_m (a x) : θr N (N.mt a * x) = (N.γψ a.val.det)⁻¹ * (|a.val.det| ^ (1 / 2 : ℝ) : ℝ) * θr N x := by
  rw [θr, ωr_mul, N.ω_m, zero_vecMul]; rfl
theorem θr_n (b x) : θr N (N.nt b * x) = θr N x := by simp [θr, ωr_mul, N.ω_n]
theorem ev_cont (x : Fin n → ℝ) : Continuous fun Φ : SchwartzMap (Fin n → ℝ) ℂ => Φ x :=
  (continuous_eval_const (F := BoundedContinuousFunction (Fin n → ℝ) ℂ) x).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Fin n → ℝ) ℂ).continuous
theorem θr_cont : Continuous (θr N) :=
  (ev_cont 0).comp (N.ω_cont.comp (continuous_id.prodMk continuous_const))
end re
section fin
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle} (N : Mp n v χ)
def θf (x : N.G) : ℂ := (N.ω x (LA.oS n v)).1 0
theorem θf_one : θf N 1 = 1 := by simp [θf, LA.oS_apply_zero]
theorem finiteTheta_center_mul (x) : θf N (N.zz * x) = -θf N x := by simp [θf, LA.ω_mul, N.weilRep_central_eq_neg]
theorem θf_m (a x) : θf N (N.mt a * x) = (N.γψ a.val.det)⁻¹ * (‖a.val.det‖ ^ (1 / 2 : ℝ) : ℝ) * θf N x := by
  rw [θf, LA.ω_mul, N.ω_m, zero_vecMul]; rfl
theorem θf_n (b x) : θf N (N.nt b * x) = θf N x := by simp [θf, LA.ω_mul, N.ω_n]
theorem θf_s (h : OddUnram v χ) (k) : θf N (N.s k) = 1 := by
  rw [θf, (N.good h).2.2.2 k _ LA.oS_val_eq_oneO, LA.oS_apply_zero]
end fin
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
def eR (y : C.G) : ℂ := (∏ w, sg (y.1 w)) * ∏ v, sg (y.2 v)
def eF (y : Ghf M) : ℂ := ∏ᶠ v, sg (y.1.2 v)
theorem isKernelSign_iff {z : AdelicMetaplecticGroup C M} {e} : IsKernelSign C M z e ↔ prH C M z = 1 ∧ e = eR z.1 * eF z.2 := Iff.rfl
theorem finiteCover_proj_component (y : Ghf M) (v) : (M v).pr (y.1.2 v) = spMap (finiteAdeleEval v) y.1.1 := (mem_Ghf.1 y.2).1 v
theorem Ghf_ae (y : Ghf M) : ∀ᶠ v in cofinite, ∃ k, y.1.2 v = (M v).s k := (mem_Ghf.1 y.2).2
theorem Ghf_ext {x y : Ghf M} (h : ∀ v, x.1.2 v = y.1.2 v) : x = y :=
  Subtype.ext (Prod.ext (finiteAdelicSp_ext fun v => by rw [← finiteCover_proj_component, ← finiteCover_proj_component, h]) (funext h))
theorem eventually_finiteCover_component_eq_one {z : Ghf M} (hz : z.1.1 = 1) : ∀ᶠ v in cofinite, z.1.2 v = 1 :=
  (Ghf_ae z).mono fun v ⟨k, h⟩ => by
    have := finiteCover_proj_component z v
    rw [h, Mp.projSection, hz, spMap_one] at this
    rw [h, show k = 1 from Subtype.ext this, map_one]
theorem ker_F {z : Ghf M} (hz : z.1.1 = 1) (v) : z.1.2 v = 1 ∨ z.1.2 v = (M v).zz :=
  ((M v).ker _).1 (by rw [finiteCover_proj_component, hz, spMap_one])
theorem eR_mul_self_eq_one (y : C.G) : eR y * eR y = 1 := by
  rw [eR, mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]; simp [kernelSign_mul_self]
theorem eF_mul_self_eq_one (y : Ghf M) : eF y * eF y = 1 :=
  fp_ind (fun c => c * c = 1) (by simp) (fun a b h h' => by rw [mul_mul_mul_comm, h, h', one_mul]) fun _ => kernelSign_mul_self _
@[simp] theorem semilocalSign_one : eR (1 : C.G) = 1 := by simp [eR]
@[simp] theorem finiteSign_one : eF (1 : Ghf M) = 1 := by simp [eF]
theorem prodF_odd {g : ∀ v, (M v).G → ℂ} (hg : ∀ v x, g v ((M v).zz * x) = -g v x) {z x : Ghf M}
    (hz : z.1.1 = 1) (hx : ∀ᶠ v in cofinite, g v (x.1.2 v) = 1) :
    ∏ᶠ v, g v ((z * x).1.2 v) = eF z * ∏ᶠ v, g v (x.1.2 v) := by
  rw [eF, ← fp_mul ((eventually_finiteCover_component_eq_one hz).mono fun v h => by rw [h, kernelSign_one]) hx]
  exact finprod_congr fun v => odd_apply_mul_eq_kernelSign_smul (hg v) (ker_F hz v) _
theorem prod_odd_kernel_mul {g : ∀ w, (C.re w).G → ℂ} {g' : ∀ v, (C.fin v).G → ℂ} (hg : ∀ v x, g v ((C.re v).zz * x) = -g v x)
    (hg' : ∀ v x, g' v ((C.fin v).zz * x) = -g' v x) {z : C.G} (hz : C.pr z = 1) (x : C.G) :
    (∏ w, g w ((z * x).1 w)) * ∏ v, g' v ((z * x).2 v) = eR z * ((∏ w, g w (x.1 w)) * ∏ v, g' v (x.2 v)) := by
  rw [eR, mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  · exact Finset.prod_congr rfl fun w _ => odd_apply_mul_eq_kernelSign_smul (hg w) (((C.re w).ker _).1 (congrFun (congrArg Prod.fst hz) w)) _
  · exact Finset.prod_congr rfl fun w _ => odd_apply_mul_eq_kernelSign_smul (hg' w) (((C.fin w).ker _).1 (congrFun (congrArg Prod.snd hz) w)) _
def ΘR (y : C.G) : ℂ := (∏ w, θr (C.re w) (y.1 w)) * ∏ v, θf (C.fin v) (y.2 v)
def ΘF (y : Ghf M) : ℂ := ∏ᶠ v, θf (M v) (y.1.2 v)
def Θ (x : AdelicMetaplecticGroup C M) : ℂ := ΘR x.1 * ΘF x.2
theorem θf_ae (y : Ghf M) : ∀ᶠ v in cofinite, θf (M v) (y.1.2 v) = 1 := by
  filter_upwards [ae_good ψ, Ghf_ae y] with v h ⟨k, e⟩
  rw [e, θf_s _ h]
@[simp] theorem ΘR_one : ΘR (1 : C.G) = 1 := by simp [ΘR, θr_one, θf_one]
@[simp] theorem ΘF_one : ΘF (1 : Ghf M) = 1 := by simp [ΘF, θf_one]
@[simp] theorem Θ_one : Θ (1 : AdelicMetaplecticGroup C M) = 1 := by simp [Θ]
def Gen {X : Type} [SMul ℂ X] (f : AdelicMetaplecticGroup C M → X) : Prop :=
  ∀ z x, prH C M z = 1 → f (z * x) = (eR z.1 * eF z.2) • f x
theorem GenFn.gen {f : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M f) : Gen f := fun z x hz => h.1 z _ x ⟨hz, rfl⟩
theorem Gen.isZ {f : AdelicMetaplecticGroup C M → ℂ} (h : Gen f) (z e x) (hz : IsKernelSign C M z e) : f (z * x) = e * f x := by
  rw [hz.2]; exact h z x hz.1
theorem Θ_gen : Gen (Θ : AdelicMetaplecticGroup C M → ℂ) := fun z x hz => by
  have a := prod_odd_kernel_mul (fun w => realTheta_center_mul (C.re w)) (fun v => finiteTheta_center_mul (C.fin v)) (congrArg Prod.fst hz) x.1
  have b := prodF_odd (fun v => finiteTheta_center_mul (M v)) (congrArg Prod.snd hz) (θf_ae x.2)
  show ΘR (z.1 * x.1) * ΘF (z.2 * x.2) = _
  rw [ΘR, ΘF, a, b, smul_eq_mul, mul_mul_mul_comm]; rfl
theorem Gen.cross {X : Type} [MulAction ℂ X] {f : AdelicMetaplecticGroup C M → X} (h : Gen f) {x y : AdelicMetaplecticGroup C M} {c : ℂ}
    (hp : prH C M x = prH C M y) (hc : Θ x = c * Θ y) (h0 : Θ y ≠ 0) :
    c * c = 1 ∧ ∀ t, f (x * t) = c • f (y * t) := by
  have hz : prH C M (x * y⁻¹) = 1 := by rw [metaplecticProjection_mul, metaplecticProjection_inv, hp, mul_inv_cancel]
  have e := Θ_gen _ y hz
  rw [inv_mul_cancel_right, hc, smul_eq_mul] at e
  have e := mul_right_cancel₀ h0 e
  refine ⟨by rw [e, mul_mul_mul_comm, eR_mul_self_eq_one, eF_mul_self_eq_one, one_mul], fun t => ?_⟩
  rw [e, ← h _ _ hz]; simp [mul_assoc]
theorem Gen.mul_eq {f g : AdelicMetaplecticGroup C M → ℂ} (h : Gen f) (h' : Gen g) {x y : AdelicMetaplecticGroup C M} (hp : prH C M x = prH C M y) :
    f x * g x = f y * g y := by
  have hz : prH C M (x * y⁻¹) = 1 := by rw [metaplecticProjection_mul, metaplecticProjection_inv, hp, mul_inv_cancel]
  have a := h _ y hz
  have b := h' _ y hz
  rw [inv_mul_cancel_right, smul_eq_mul] at a b
  rw [a, b, mul_mul_mul_comm, mul_mul_mul_comm (eR _), eR_mul_self_eq_one, eF_mul_self_eq_one, one_mul, one_mul]
theorem Gen.norm_eq {f : AdelicMetaplecticGroup C M → ℂ} (h : Gen f) {x y : AdelicMetaplecticGroup C M} (hp : prH C M x = prH C M y) :
    ‖f x‖ = ‖f y‖ := by
  have := congrArg norm (h.mul_eq h hp)
  rw [norm_mul, norm_mul] at this
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 this
def γR (C : SemilocalMetaplecticCovers ψ n) (a : GL (Fin n) (RR F S0)) : ℂ :=
  (∏ w, (C.re w).γψ (evR w a.val.det)) * ∏ v, (C.fin v).γψ (evS v a.val.det)
def γF (M : Mps ψ n) (a : FiniteAdelicGL₅ F S0 n) : ℂ := ∏ᶠ v, (M v).γψ (finiteAdeleEval v a.val.det)
theorem γH_eq (a) : γH C M a = γR C a.1 * γF M a.2 := rfl
def mR (C : SemilocalMetaplecticCovers ψ n) (a : GL (Fin n) (RR F S0)) : C.G :=
  (fun w => (C.re w).mt (GeneralLinearGroup.map (evR w) a), fun v => (C.fin v).mt (GeneralLinearGroup.map (evS v) a))
def mF (M : Mps ψ n) (a : FiniteAdelicGL₅ F S0 n) : Ghf M := ⟨(mS a, fun v => (M v).mt (GeneralLinearGroup.map (finiteAdeleEval v) a)),
  mem_Ghf.2 ⟨fun v => by rw [Mp.proj_auxMap_eq, spMap_siegelLevi],
    ((ae_good ψ).and (eventually_map_finiteAdeleEval_mem_integralGL a)).mono fun v h => exists_eq_of_mem_integralGL_of_oddUnramified (M v) h.1 h.2⟩⟩
theorem mH_eq_mR_mF (a) : mH C M a = (mR C a.1, mF M a.2) := by
  obtain ⟨h1, h2, -, h3⟩ := mH_components (C := C) (M := M) a
  exact Prod.ext (Prod.ext (funext h1) (funext h2)) (Ghf_ext h3)
theorem det_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a : GL (Fin n) A) :
    (GeneralLinearGroup.map f a).val.det = f a.val.det := (f.map_det _).symm
theorem γ_ae (a : FiniteAdelicGL₅ F S0 n) : ∀ᶠ v in cofinite, (M v).γψ (finiteAdeleEval v a.val.det) = 1 := by
  filter_upwards [ae_good ψ, eventually_norm_finiteAdeleEval_unit_eq_one (GeneralLinearGroup.det a)] with v h1 h2 using ((M v).good h1).2.2.1 _ h2
theorem fp_pow (a : FiniteAdelicGL₅ F S0 n) (r : ℝ) : (∀ᶠ v in cofinite, ((‖finiteAdeleEval v a.val.det‖ ^ r : ℝ) : ℂ) = 1) ∧
    ∏ᶠ v, ((‖finiteAdeleEval v a.val.det‖ ^ r : ℝ) : ℂ) = (finiteAdelicAbs F S0 a.val.det ^ r : ℝ) := by
  have h : ∀ᶠ v in cofinite, ‖finiteAdeleEval v a.val.det‖ = 1 := eventually_norm_finiteAdeleEval_unit_eq_one (GeneralLinearGroup.det a)
  refine ⟨h.mono fun v h => by simp [h], ?_⟩
  obtain ⟨T, hT⟩ := ae_T h
  rw [finiteAdelicAbs, fp_eqR T hT, fp_eq T fun v hv => by simp [hT v hv], ← Real.finsetProd_rpow _ _ fun _ _ => norm_nonneg _,
    ← Finset.prod_coe_sort T]
  push_cast; rfl
theorem ΘF_m (a) (x : Ghf M) : ΘF (mF M a * x) = (γF M a)⁻¹ * (finiteAdelicAbs F S0 a.val.det ^ (1 / 2 : ℝ) : ℝ) * ΘF x := by
  have h1 : ∀ᶠ v in cofinite, ((M v).γψ (finiteAdeleEval v a.val.det))⁻¹ = 1 := (γ_ae (M := M) a).mono fun v h => by simp [h]
  rw [γF, ← finprod_inv_distrib, ← (fp_pow a _).2, ← fp_mul h1 (fp_pow a _).1, ΘF, ΘF,
    ← fp_mul ((h1.and (fp_pow a _).1).mono fun v h => by rw [h.1, h.2, one_mul]) (θf_ae x)]
  exact finprod_congr fun v => (θf_m _ _ _).trans (by rw [det_map])
theorem ΘR_m (a) (x : C.G) : ΘR (mR C a * x) = (γR C a)⁻¹ * (semilocalAbs F S0 a.val.det ^ (1 / 2 : ℝ) : ℝ) * ΘR x := by
  have h1 (w) : θr (C.re w) ((mR C a * x).1 w) = _ := θr_m _ _ _
  have h2 (w) : θf (C.fin w) ((mR C a * x).2 w) = _ := θf_m _ _ _
  simp only [ΘR, h1, h2, det_map, γR, semilocalAbs, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.finsetProd_rpow _ _ fun _ _ => abs_nonneg _,
    ← Real.finsetProd_rpow _ _ fun _ _ => norm_nonneg _]
  push_cast
  have : ∀ a b c d e f : ℂ, a * b * c * (d * e * f) = a * d * (b * e) * (c * f) := by intros; ring
  rw [mul_inv]; exact this ..
def ad (r : ℝ) (a : AdelicGL F S0 (Fin n)) : ℂ := (abDet a ^ r : ℝ)
theorem ad_mul (r) (a b : AdelicGL F S0 (Fin n)) : ad r (a * b) = ad r a * ad r b := by
  rw [ad, abDet_mul, Real.mul_rpow (abDet_pos _).le (abDet_pos _).le, Complex.ofReal_mul]; rfl
theorem ad_ne (r) (a : AdelicGL F S0 (Fin n)) : ad r a ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (abDet_pos a) r).ne'
@[simp] theorem ad_one (r) : ad r (1 : AdelicGL F S0 (Fin n)) = 1 := by simp [ad, abDet_one]
theorem ad_split (r) (a : AdelicGL F S0 (Fin n)) :
    ad r a = (semilocalAbs F S0 a.1.val.det ^ r : ℝ) * (finiteAdelicAbs F S0 a.2.val.det ^ r : ℝ) := by
  rw [ad, abDet, Real.mul_rpow (semilocalAbs_pos (gl_det_isUnit _)).le (finiteAdelicAbs_pos (gl_det_isUnit _)).le, Complex.ofReal_mul]
theorem Θ_m (a) (x : AdelicMetaplecticGroup C M) : Θ (mH C M a * x) = (γH C M a)⁻¹ * ad (1 / 2) a * Θ x := by
  rw [mH_eq_mR_mF, Θ, Prod.fst_mul, Prod.snd_mul, ΘR_m, ΘF_m, γH_eq, ad_split, Θ, mul_inv]; ring
theorem Θ_n {u} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) (x : AdelicMetaplecticGroup C M) : Θ (nH C M u * x) = Θ x := by
  obtain ⟨-, h1, h2, h3⟩ := nH_exists_components (C := C) (M := M) hu
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ => ?_)
    (Finset.prod_congr rfl fun w _ => ?_)) (finprod_congr fun w => ?_)
  · obtain ⟨b, e⟩ := h1 w
    exact (congrArg (fun y => θr _ (y * x.1.1 w)) e).trans (θr_n _ _ _)
  · obtain ⟨b, e⟩ := h2 w
    exact (congrArg (fun y => θf _ (y * x.1.2 w)) e).trans (θf_n _ _ _)
  · obtain ⟨b, e⟩ := h3 w
    exact (congrArg (fun y => θf _ (y * x.2.1.2 w)) e).trans (θf_n _ _ _)
theorem γR_norm (a) : ‖γR C a‖ = 1 := by
  rw [γR, norm_mul, norm_prod, norm_prod, Finset.prod_eq_one, Finset.prod_eq_one, one_mul]
  · exact fun v _ => (C.fin v).γψ_norm _ ((gl_det_isUnit a).map (evS v)).ne_zero
  · exact fun v _ => (C.re v).γψ_norm _ ((gl_det_isUnit a).map (evR v)).ne_zero
theorem γF_norm (a) : ‖γF M a‖ = 1 := fp_ind (‖·‖ = 1) norm_one (fun _ _ h h' => by rw [norm_mul, h, h', one_mul])
    fun v => (M v).γψ_norm _ ((gl_det_isUnit a).map (finiteAdeleEval v)).ne_zero
theorem γH_norm (a) : ‖γH C M a‖ = 1 := by rw [γH_eq, norm_mul, γR_norm, γF_norm, one_mul]
theorem γH_ne (a) : γH C M a ≠ 0 := norm_ne_zero_iff.1 (by rw [γH_norm]; simp)
abbrev rh (n : ℕ) : ℝ := ((n : ℝ) + 1) / 2
def Psi (f : AdelicMetaplecticGroup C M → ℂ) (x : AdelicMetaplecticGroup C M) (a : AdelicGL F S0 (Fin n)) : ℂ :=
  (γH C M a * ad (rh n) a)⁻¹ * f (mH C M a * x)
def IsSiegelUnipotentInvariant (f : AdelicMetaplecticGroup C M → ℂ) : Prop := ∀ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), ∀ x, f (nH C M u * x) = f x
theorem apply_leviLift_mul (f : AdelicMetaplecticGroup C M → ℂ) (x a) : f (mH C M a * x) = γH C M a * ad (rh n) a * Psi f x a := by
  rw [Psi, mul_inv_cancel_left₀ (mul_ne_zero (γH_ne _) (ad_ne _ _))]
theorem Psi_P {f : AdelicMetaplecticGroup C M → ℂ} (h : Gen f) (hN : IsSiegelUnipotentInvariant f) {p : AdelicMetaplecticGroup C M} {a u} {g : ℂ} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n))
    (hp : prH C M p = mA a * u) (hg : g * Θ p = ad (1 / 2) a) (x) :
    Psi f (p * x) = (g * ad (rh n) a) • rt a (Psi f x) := by
  funext b
  have hu' := mA_conj_mem_siegelRadical (b * a) hu
  have g0 : g ≠ 0 := left_ne_zero_of_mul (hg ▸ ad_ne _ _)
  have t : Θ (nH C M (mA (b * a) * u * (mA (b * a))⁻¹) * mH C M (b * a)) =
      (γH C M (b * a))⁻¹ * ad (1 / 2) (b * a) := by
    rw [Θ_n hu', ← mul_one (mH C M _), Θ_m, Θ_one, mul_one]
  have h1 := γH_ne (C := C) (M := M) b
  have h2 := γH_ne (C := C) (M := M) (b * a)
  obtain ⟨c1, c2⟩ := h.cross (x := mH C M b * p) (c := γH C M (b * a) / (γH C M b * g))
    (y := nH C M (mA (b * a) * u * (mA (b * a))⁻¹) * mH C M (b * a))
    (by rw [metaplecticProjection_mul, metaplecticProjection_mul, metaplecticProjection_unipotentLift hu', metaplecticProjection_leviLift, metaplecticProjection_leviLift, hp, adelicSiegelLevi_mul]; group)
    (by rw [t, Θ_m, ad_mul, ← hg]; field_simp) (by rw [t]; exact mul_ne_zero (inv_ne_zero h2) (ad_ne _ _))
  have h3 := ad_ne (rh n) b
  rw [Psi, ← mul_assoc, c2, mul_assoc (nH C M _), hN _ hu', apply_leviLift_mul f, ad_mul, Pi.smul_apply, rightTranslate_apply₂]
  have : γH C M (b * a) * γH C M (b * a) = (γH C M b * g) * (γH C M b * g) := by
    field_simp at c1; linear_combination c1
  simp only [smul_eq_mul]; field_simp
  linear_combination (ad (rh n) a * Psi f x (b * a)) * this
theorem Psi_leviLift_mul {f : AdelicMetaplecticGroup C M → ℂ} (h : Gen f) (hN : IsSiegelUnipotentInvariant f) (a x) :
    Psi f (mH C M a * x) = (γH C M a * ad (rh n) a) • rt a (Psi f x) :=
  Psi_P h hN (one_mem _) (by rw [metaplecticProjection_leviLift, mul_one]) (by
    rw [← mul_one (mH C M a), Θ_m, Θ_one, mul_one, mul_inv_cancel_left₀ (γH_ne _)]) x
theorem Psi_unipotentLift_mul {f : AdelicMetaplecticGroup C M → ℂ} (h : Gen f) (hN : IsSiegelUnipotentInvariant f) {u} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) (x) :
    Psi f (nH C M u * x) = Psi f x := by
  simpa using Psi_P (a := 1) (g := 1) h hN hu (by rw [metaplecticProjection_unipotentLift hu, adelicSiegelLevi_one, one_mul])
    (by rw [← mul_one (nH C M u), Θ_n hu]; simp) x
theorem Psi_gen {f : AdelicMetaplecticGroup C M → ℂ} (h : Gen f) : Gen (Psi f) := fun z x hz => by
  funext a
  have : mH C M a * z = z * mH C M a := by
    refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) (Ghf_ext fun w => ?_)
    · rcases ((C.re w).ker (z.1.1 w)).1 (congrFun (congrArg (·.1.1) hz) w) with e | e
      · simp [e]
      · simp [e, (C.re w).central]
    · rcases ((C.fin w).ker (z.1.2 w)).1 (congrFun (congrArg (·.1.2) hz) w) with e | e
      · simp [e]
      · simp [e, (C.fin w).central]
    · rcases ker_F (z := z.2) (congrArg (·.2) hz) w with e | e
      · simp [e]
      · simp [e, (M w).central]
  simp only [Psi, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc (mH C M a), this, mul_assoc z, h _ _ hz, smul_eq_mul]; ring
theorem Psi_one {f : AdelicMetaplecticGroup C M → ℂ} (h : Gen f) (x) : Psi f x 1 = f x := by
  obtain ⟨c1, c2⟩ := h.cross (x := mH C M 1) (y := 1) (c := (γH C M 1)⁻¹) (by rw [metaplecticProjection_leviLift, adelicSiegelLevi_one, metaplecticProjection_one])
    (by simpa using Θ_m (C := C) (M := M) 1 1) (by simp)
  rw [Psi, c2, ad_one, mul_one, one_mul, smul_eq_mul, ← mul_assoc, c1, one_mul]
theorem Psi_rightTranslate (f : AdelicMetaplecticGroup C M → ℂ) (k x) : Psi (rt k f) x = Psi f (x * k) := by
  funext a; simp [Psi, mul_assoc]
theorem Psi_add (f g : AdelicMetaplecticGroup C M → ℂ) (x) : Psi (f + g) x = Psi f x + Psi g x := by
  funext a; simp [Psi, mul_add]
theorem Psi_smul (c : ℂ) (f : AdelicMetaplecticGroup C M → ℂ) (x) : Psi (c • f) x = c • Psi f x := by
  funext a; simp [Psi, mul_left_comm]
def PsiLinearMap₂ (x : AdelicMetaplecticGroup C M) : (AdelicMetaplecticGroup C M → ℂ) →ₗ[ℂ] (AdelicGL F S0 (Fin n) → ℂ) where
  toFun f := Psi f x
  map_add' f g := Psi_add f g x
  map_smul' c f := Psi_smul c f x
theorem sectionWhittakerValue_eq_leviWhittaker (l : LeviMeasureData F S0 n) (f : AdelicMetaplecticGroup C M → ℂ) (x) : Wh C M l f x = WL ψ l (Psi f x) 1 := by
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp [Psi, ad, mem_normOneAdelicGL_iff.1 (adelicRadicalGL_le_normOne _ u.2)]
end SymplecticTransfer.E4
