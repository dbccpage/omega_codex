import Gln.ForMathlib.Polynomial.ProjectiveLine.JetFamily
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.Orbit.Scalars
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.DigitProfile.Integral
later_mathlib

open Function Set Discrete CatZeroCone EuclideanCone ParabolicBundle LimitBundleFiltration
  RealFiltration ModP
open DigitProfile FiltrationCone
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace JetFlag

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ}

variable (K) in
abbrev pointModP (s : OnePoint (ZMod (p ^ n))) : OnePoint K := s.map fun c => (c.val : K)

theorem pointModP_intCast (hn : n ≠ 0) (s : ℤ) :
    pointModP K (.some (s : ZMod (p ^ n))) = (s : K) := by
  simp [ZMod.cast_intCast (dvd_pow_self p hn)]

end JetFlag

namespace ModP.SpectralMeasure

open JetFlag CenteredFamily

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  {W : GaussianModel K} [W.IsModP p] {S : SpectralMeasure W p} {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {a d A : σ → DigitProfile}
  {E : SampleSpace → σ → ZMod (p ^ n)}

local notation "ζ" => S.piFiltration n

variable (S n) in
abbrev IsInRange (θ : DigitProfile) : Prop := θ.IsSupportedIn n (1 / S.scale) (p / S.scale)

variable (S) in
def parameter : Profile :=
  S.scale • (Profile.ramp (p / S.scale)).indicator (Ioc (1 / S.scale) (p / S.scale))
    measurableSet_Ioc

theorem parameter_apply {μ : ℝ} (mem : μ ∈ Ioc (1 / S.scale : ℝ) (p / S.scale)) :
    (S.parameter μ : ℝ) = S.scale * μ := by
  have nonneg : 0 ≤ μ := mem.1.le.trans' (by positivity)
  simp [parameter, Profile.ramp, mem, mem.2, nonneg, -mem_Ioc, -one_div]

theorem window_le_onAllDigits_parameter :
    window n (1 / S.scale) (p / S.scale) ≤ onAllDigits S.parameter := le_def.2 fun j μ => by
  rw [window_apply]
  split_ifs with mem
  · have one_le : (1 : ℝ) ≤ S.parameter μ := by
      grw [parameter_apply mem.2, ← mem.2.1, mul_one_div_cancel (mod_cast NeZero.ne S.scale)]
    exact_mod_cast one_le
  · exact zero_le

omit [DecidableEq σ] in
theorem inner_piFiltration_eq (h : ∀ x, S.IsInRange n (A x)) : ⟪ζ A, ζ a⟫ = profileInner A a := by
  simp only [inner_piFiltration, profileInner,
    (h _).logInner_eq_sum (one_div_pos.2 (NeZero.pos S.scale))]

namespace PolynomialCoords

variable {P : PolynomialCoords σ} {C : σ → DigitProfile} {β : ℝ}

section Weights

omit [DecidableEq σ]

section Order

omit [Fintype σ]

variable (P)

def IsDecreasing (a : σ → DigitProfile) : Prop := ∀ i, a (P.upper i) ≤ a (P.lower i)

theorem le_of_rev (le : P.IsDecreasing a) (i) :
    (a ∘ P.rev) (P.lower i) ≤ (a ∘ P.rev) (P.upper i) := by
  simpa [lower, upper, Fin.rev_castSucc, Fin.rev_succ] using le (i.1, i.2.rev)

theorem apply_add_sub_le_of_interlaced (h : ∀ i, Interlaced (a (P.lower i)) (a (P.upper i))) (b)
    (l m : Fin (P.r + 1)) (i) : a (P.coord (b, l)) (i + (m - l)) ≤ a (P.coord (b, m)) i := by
  obtain low | high := le_or_gt m l
  · have antitone : Antitone fun m => a (P.coord (b, m)) :=
      Fin.antitone_iff_succ_le.2 fun m => (h (b, m)).le
    simpa [Nat.sub_eq_zero_of_le low] using antitone low i
  obtain ⟨m, rfl⟩ := m.eq_succ_of_ne_zero high.ne_bot
  calc _ = a (P.coord (b, l)) (i + 1 + (m.castSucc - l)) := congrArg _ (by grind)
    _ ≤ a (P.coord (b, m.castSucc)) (i + 1) := apply_add_sub_le_of_interlaced h b l m.castSucc _
    _ ≤ _ := (h (b, m)).drop_le i

end Order

variable (P C) in
def HasSmallGaps : Prop := ∀ i j, ∀ μ > (0 : ℝ), (C (P.lower i) j μ : ℝ) ≤ C (P.upper i) j μ + μ

variable (P a C β) in
def HasLocalParabolicDegreeGE : Prop :=
  ∃ C' D, C = C' + D ∧ P.HasSmallGaps C' ∧ P.IsDecreasing D ∧
    β ≤ profileInner a C' + profileInner a (D ∘ P.rev)

theorem HasSmallGaps.hasLocalParabolicDegreeGE (h : P.HasSmallGaps C) :
    P.HasLocalParabolicDegreeGE a C (profileInner a C) :=
  ⟨C, 0, by simp, h, fun _ => le_rfl, by simp [profileInner, logInner]⟩

theorem HasLocalParabolicDegreeGE.smul (h : P.HasLocalParabolicDegreeGE a C β) (c : ℝ≥0) :
    P.HasLocalParabolicDegreeGE (c • a) C (c * β) :=
  let ⟨C', D, split, gaps, falls, le⟩ := h
  ⟨C', D, split, gaps, falls, by
    simpa [profileInner_comm (c • a), profileInner_smul_right, ← mul_add, profileInner_comm _ a]
      using mul_le_mul_of_nonneg_left le c.2⟩

variable (P a) in
def orbitDegreeBound : ℝ := ∑ x, (P.order (P.rev x) - P.order x) * lebesgueWeight (a x)

omit [Fintype σ] in
theorem HasSmallGaps.smul_le (small : P.HasSmallGaps C) (hC : ∀ x, S.IsInRange n (C x)) (i) :
    S.scale • C (P.lower i) ≤ S.scale • C (P.upper i) + onAllDigits S.parameter := fun j μ => by
  obtain zero | ne := eq_or_ne (C (P.lower i) j μ) 0
  · simp [zero]
  have mem := (hC _ ne).2
  calc (S.scale * C (P.lower i) j μ : ℝ) ≤ S.scale * (C (P.upper i) j μ + μ) := by
        grw [small i j μ (mem.1.trans_le' (by positivity))]
    _ = S.scale * C (P.upper i) j μ + S.parameter μ := by
        rw [parameter_apply mem, mul_add]

end Weights

variable (S P) in
abbrev familyAt (A : σ → DigitProfile) (s : OnePoint (ZMod (p ^ n))) :=
  (ζ A).comap (P.chart s).toAddMonoidHom
    (.of_surjective_addMonoidHom _ (P.chart s).surjective)

omit [DecidableEq σ] in
theorem familyAt_zero : P.familyAt S A (.some 0) = ζ A :=
  ext fun E hE => by simp [hE, comp_def, chart_zero]

theorem familyAt_infty : P.familyAt S A .infty = ζ (A ∘ P.rev) :=
  ext fun E hE => by
    have weights : extend P.rev A 0 = A ∘ P.rev := funext fun x => by
      rw [← P.rev_rev x, P.rev.injective.extend_apply, comp_apply, rev_rev]
    simpa [hE, comp_def, chart_infty, weights] using
      (S.piFiltration_extend P.rev.toEmbedding A hE).symm

theorem familyAt_of_le (ha : ∀ i, a (P.lower i) ≤ a (P.upper i)) (s : ZMod (p ^ n)) :
    P.familyAt S a s = ζ a :=
  IsSelfAbsorbing.comap_eq_self_of_leAlong
    (piFiltration_leAlong (P.chart _).toLinearMap (P.le_of_chart_ne_zero s ha)) _

open ValuedModule Matrix WittVector

variable {δ : Profile} {φ : WittVector p K →+* (S.characters n δ).End}
  {Z : (S.characters n δ).Sub σ} {t t' : Kˣ}

variable (p t) in
def torus : GL (Fin 2) (WittVector p K) where
  val := !![teichmuller p (t : K), 0; 0, 1]
  inv := !![teichmuller p (t⁻¹ : Kˣ), 0; 0, 1]
  val_inv := by simp [← map_mul, one_fin_two]
  inv_val := by simp [← map_mul, one_fin_two]

local notation "dual" γ:max => transpose (P.substMatrix (Units.val γ))
local notation "𝐜" s:max => dual (frame s)
local notation "α" t:max => torus p t * frame (OnePoint.some 1)
local notation "res" => GeneralLinearGroup.map constantCoeff

omit [DecidableEq σ] in
variable (P Z) in
theorem family_map_chart (s : OnePoint (ZMod (p ^ n))) :
    (Z.map (𝐜 s)).family = Z.family.comap (P.chart s).toAddMonoidHom
      (.of_surjective_addMonoidHom _ (P.chart s).surjective) := by
  have same : (P.chart s).toAddMonoidHom = (𝐜 s).vecMulLinear.toAddMonoidHom :=
    AddMonoidHom.ext (by simp [chart_apply])
  simp only [same, ← family_map_eq_comap]

omit [DecidableEq σ] in
variable (P Z φ) in
theorem map_chart_eq_image (s : OnePoint ℤ) :
    Z.map (𝐜 (s.map (Int.castRingHom _))) = Z.image φ (𝐜 (s.map (Int.castRingHom _))) := by
  simpa only [← map_frame, ← substMatrix_map] using! Sub.map_eq_image (𝐜 s)

local notation "Z₁" => Z.map (𝐜 (OnePoint.some 1))
local notation "Y" t:max => orbitMap (p ^ n • P.order) t Z₁

variable (h : IsTeichmullerAction φ) (hZ : Z.family = S.piFiltration n A)
  (interlaced : ∀ i, Interlaced (A (P.lower i)) (A (P.upper i))) (s : OnePoint (ZMod (p ^ n)))

section Points

open Classical

include h

theorem orbitMap_map_chart : Y t = Z.image φ (dual (α t)) := by
  have one : Z₁ = Z.image φ (𝐜 (.some 1)) := by simpa using P.map_chart_eq_image φ Z (.some 1)
  have scale : diagonal (teichmuller p (t : K) ^ P.order ·) = dual (torus p t) := by
    simp [torus, substMatrix_diagonal]
  rw [h.orbitMap_eq, one, Sub.image_image, scale, ← transpose_mul, substMatrix_mul_substMatrix]
  rfl

theorem orbitMap_one_map_chart : Y 1 = Z₁ := by
  rw [h.orbitMap_eq]
  simp

include hZ interlaced

theorem image_dual_le {g g' : GL (Fin 2) (WittVector p K)}
    (eq : res g • ((0 : K) : OnePoint K) = res g' • ((0 : K) : OnePoint K)) :
    Z.image φ (dual g) ≤ Z.image φ (dual g') := by
  obtain ⟨u, rfl⟩ : ∃ u, g = g' * u := ⟨_, (mul_inv_cancel_left g' g).symm⟩
  have dvd : ↑p ∣ u.1 0 1 := by
    rw [map_mul, mul_smul, smul_left_cancel_iff, OnePoint.smul_some_eq_ite] at eq
    rw [← Ideal.mem_span_singleton, mem_span_p_iff_coeff_zero_eq_zero]
    split_ifs at eq with zero <;> simp_all
  have keeps : Z.image φ (dual u) ≤ Z := by
    refine h.image_le hZ hZ (P.coord.surjective.forall₂.2 fun (b, m) (b', l) ne => ?_)
    obtain rfl : b' = b := by_contra fun apart => ne (by simp [substMatrix_coord, apart])
    exact ⟨m - l, by simpa [substMatrix_coord] using pow_sub_dvd_substMatrix dvd l m,
      P.apply_add_sub_le_of_interlaced interlaced _ l m⟩
  grw [Units.val_mul, ← substMatrix_mul_substMatrix, transpose_mul, ← Sub.image_image, keeps]

theorem map_chart_orbitMap (eq : frame (pointModP K s) • ((t : K) : OnePoint K) = (t' : K)) :
    (Y t).map (𝐜 s) = Y t' := by
  let k := s.map fun c => (c.val : ℤ)
  let F := frame (k.map (Int.castRingHom (WittVector p K)))
  have lift : s = k.map (Int.castRingHom _) := by cases s <;> simp [k]
  have residue : res F = frame (pointModP K s) :=
    Units.ext ((map_frame ..).trans
      (by cases s <;> simp [k, -constantCoeff_apply, -ZMod.natCast_val]))
  have point (t : Kˣ) : res (α t) • ((0 : K) : OnePoint K) = (t : K) := by
    simp [OnePoint.smul_some_eq_ite, torus, val_frame, Matrix.mul_apply, teichmuller_coeff_zero]
  have same : res (F * α t) • ((0 : K) : OnePoint K) = res (α t') • ((0 : K) : OnePoint K) := by
    rw [map_mul, mul_smul, residue, point, point, eq]
  rw [lift, P.map_chart_eq_image φ, orbitMap_map_chart h, orbitMap_map_chart h, Sub.image_image,
    ← transpose_mul, substMatrix_mul_substMatrix]
  exact (image_dual_le h hZ interlaced same).antisymm (image_dual_le h hZ interlaced same.symm)

end Points

section Orbit

open Classical

variable (unit : p ^ n • δ = S.parameter) (hE : Uniform E)

local notation "𝐱" => P.familyAt S
local notation "G" => S.splitting δ (p ^ n • P.order)
local notation "u" => ζ fun x => (P.order x : ℝ≥0) • onAllDigits S.parameter
local notation "η" => Splitting.orbitHNFiltration (G hE) (Sub.family Z₁ E)

include unit in
omit [DecidableEq σ] in
theorem splitting_up : (G hE).up = u E := by
  simp only [splitting, ← unit, Pi.smul_apply, smul_eq_mul, mul_comm (p ^ n), mul_smul,
    Nat.cast_smul_eq_nsmul]
  rfl

include h

theorem hasOrbit : (G hE).HasOrbit ((Z₁).family E) := by
  rw [Splitting.HasOrbit, ← family_orbitMap_apply, orbitMap_one_map_chart h]

include hZ interlaced

theorem le_inner_coneAdd_sub (ha : ∀ i, a (P.lower i) ≤ a (P.upper i) + onAllDigits S.parameter)
    (hd : P.IsDecreasing d) :
    ⟪ζ A, ζ (a + d ∘ P.rev)⟫ ≤ ⟪ζ (a + d) ∔ u, (Z₁).family⟫ - ⟪u, (Z₁).family⟫ := by
  set y := (Z₁).family
  have inverted : (Y 1).map (𝐜 .infty) = Y 1 :=
    map_chart_orbitMap h hZ interlaced .infty (by simp [OnePoint.smul_some_eq_ite, val_frame])
  have fixed : (Z₁).map (𝐜 .infty) = Z₁ := by rwa [orbitMap_one_map_chart h] at inverted
  have reversed := calc ⟪ζ (d ∘ P.rev), y⟫
    _ = ⟪𝐱 d .infty, ((Z₁).map (𝐜 .infty)).family⟫ := by rw [familyAt_infty, fixed]
    _ = ⟪ζ d, y⟫ := by rw [family_map_chart, inner_comap]
  set b := fun x => (P.order x : ℝ≥0) • onAllDigits S.parameter
  have rise (i) : b (P.upper i) = b (P.lower i) + onAllDigits S.parameter := by
    simp [b, P.order_upper, add_smul]
  have increasing (i) : (a + b) (P.lower i) ≤ (a + b) (P.upper i) := by
    grw [Pi.add_apply, Pi.add_apply, rise, ha, add_assoc, add_comm (b _)]
  have sees {c} (rises : ∀ i, c (P.lower i) ≤ c (P.upper i)) : ⟪ζ c, y⟫ = ⟪ζ A, ζ c⟫ :=
    calc _ = ⟪𝐱 c (.some 1), 𝐱 A (.some 1)⟫ := by
          rw [familyAt_of_le rises, familyAt, ← hZ, ← family_map_chart]
      _ = _ := by rw [inner_comap, inner_comm]
  calc _ = ⟪ζ (a + b), y⟫ + ⟪ζ d, y⟫ - ⟪ζ b, y⟫ := by
        rw [← reversed, sees increasing, sees (P.le_of_rev hd), sees (by simp [rise])]
        simp [inner_piFiltration_add, add_right_comm]
    _ ≤ ⟪ζ (a + b) ∔ ζ d, y⟫ - ⟪ζ b, y⟫ := by
        grw [inner_comm, inner_comm _ y, inner_add_inner_le, inner_comm]
    _ = _ := by simp only [← piFiltration_add, add_right_comm]

include unit

theorem le_localParabolicDegree_orbitHNFiltration
    (ha : ∀ i, a (P.lower i) ≤ a (P.upper i) + onAllDigits S.parameter) (hd : P.IsDecreasing d) :
    ⟪ζ A, ζ (a + d ∘ P.rev)⟫ ≤ localParabolicDegree (pointModP K s) (𝐱 (a + d) s E) η := by
  let L := P.chart s ∘ E
  have hL : Uniform L := hE.comp_linearEquiv _
  let G' := G hL
  have moved (t t' : Kˣ) (eq : frame (pointModP K s) • ((t : K) : OnePoint K) = (t' : K)) :
      G'.orbitMap t ((Z₁).family L) = (G hE).orbitMap t' ((Z₁).family E) :=
    calc _ = (Y t).family L := (family_orbitMap_apply ..).symm
      _ = ((Y t).map (𝐜 s)).family E := by simp [family_map_chart, L, hE]
      _ = _ := by rw [map_chart_orbitMap h hZ interlaced s eq, family_orbitMap_apply]
  calc _ ≤ ⟪ζ (a + d) ∔ u, (Z₁).family⟫ - ⟪u, (Z₁).family⟫ :=
        le_inner_coneAdd_sub h hZ interlaced ha hd
    _ = ⟪ζ (a + d) L ∔ G'.up, (Z₁).family L⟫ - ⟪G'.up, (Z₁).family L⟫ := by
        rw [splitting_up unit, ← CenteredFamily.add_apply, inner_apply, inner_apply]
    _ ≤ localParabolicDegree (frame (pointModP K s) • ((0 : K) : OnePoint K)) (ζ (a + d) L) η :=
        (hasOrbit h ..).inner_sub_inner_le_localParabolicDegree _ moved (splits_piFiltration ..)
    _ = _ := by simp [frame_smul_zero, L, hE]

theorem HasLocalParabolicDegreeGE.mul_le_localParabolicDegree
    (touches : P.HasLocalParabolicDegreeGE A C β) (hA : ∀ x, S.IsInRange n (A x))
    (hC : ∀ x, S.IsInRange n (C x)) :
    S.scale * β ≤ localParabolicDegree (pointModP K s) (𝐱 (S.scale • C) s E) η := by
  obtain ⟨C', D, rfl, gaps, falls, le⟩ := touches
  have inside (x) : S.IsInRange n (C' x) := (hC x).of_le (by simp)
  have decreasing : P.IsDecreasing (S.scale • D) := fun x j μ => mul_le_mul_right (falls x j μ) _
  calc _ ≤ S.scale * (⟪ζ A, ζ C'⟫ + ⟪ζ A, ζ (D ∘ P.rev)⟫) := by
        grw [le, inner_piFiltration_eq hA, inner_piFiltration_eq hA]
    _ = ⟪ζ A, ζ (S.scale • C' + (S.scale • D) ∘ P.rev)⟫ := by
        rw [Pi.smul_comp, ← smul_add, piFiltration_smul, EuclideanCone.inner_smul_right,
          inner_piFiltration_add]
    _ ≤ localParabolicDegree (pointModP K s) (𝐱 (S.scale • C' + S.scale • D) s E) η :=
        le_localParabolicDegree_orbitHNFiltration h hZ interlaced s unit hE
          (gaps.smul_le inside) decreasing
    _ = _ := by rw [smul_add]

variable (low : ∀ x, A x ≤ onAllDigits S.parameter)
include low

theorem fibre_orbitHNFiltration : (η).fibre (pointModP K s) = 𝐱 A s E := by
  have full : ‖ζ A‖ ^ 2 ≤ localParabolicDegree (pointModP K s) (𝐱 A s E) η := by
    simpa [inner_self] using le_localParabolicDegree_orbitHNFiltration h hZ interlaced s unit hE
      (fun _ j μ => (low _ j μ).trans le_add_self) (d := 0) fun _ => le_rfl
  have length : ‖η‖ = ‖ζ A‖ := by
    rw [(hasOrbit h hE).norm_orbitHNFiltration, norm_apply, family_map_chart, norm_comap, hZ]
  refine fibre_eq_of_le_localParabolicDegree ?_
  grw [length, norm_apply, norm_comap, full, two_mul]

theorem degree_orbitHNFiltration_le (hA : ∀ x, S.IsInRange n (A x)) :
    (η).degree ≤ S.scale * P.orbitDegreeBound A := by
  have weight (x) : logInner (A x) (S.scale⁻¹ • onAllDigits S.parameter) = lebesgueWeight (A x) :=
    logInner_eq_lebesgueWeight fun j _ ne => by
      simp [parameter_apply (hA x ne).2, NeZero.ne]
  have inner_up (e : σ → σ) :
      ⟪ζ (A ∘ e), u⟫ = S.scale * ∑ x, P.order x * lebesgueWeight (A (e x)) := by
    simp [inner_piFiltration_eq (A := A ∘ e) fun _ => hA _, profileInner, ← weight,
      logInner_smul_right, Finset.mul_sum, NeZero.ne, mul_left_comm (S.scale : ℝ)]
  have fibre_eq (s) := fibre_orbitHNFiltration h hZ interlaced s unit hE low
  have at_zero : (η).fibre (0 : K) = ζ A E := by simpa [familyAt_zero] using fibre_eq (.some 0)
  have at_infty : (η).fibre .infty = ζ (A ∘ P.rev) E := by
    simpa [familyAt_infty] using fibre_eq .infty
  calc _ ≤ ⟪(G hE).down, (η).fibre (0 : K)⟫ + ⟪(G hE).up, (η).fibre .infty⟫ :=
        degree_harderNarasimhanFiltration₂_triple_le (hasOrbit h hE)
    _ = -⟪ζ A E, (G hE).up⟫ + ⟪ζ (A ∘ P.rev) E, (G hE).up⟫ := by
        rw [at_zero, at_infty, inner_comm, (splits_piFiltration hE A).inner_eq_neg,
          inner_comm (ζ (A ∘ P.rev) E)]
    _ = ⟪ζ (A ∘ P.rev), u⟫ - ⟪ζ (A ∘ id), u⟫ := by
        rw [splitting_up unit, inner_apply, inner_apply, neg_add_eq_sub, comp_id]
    _ = _ := by
        rw [inner_up, inner_up, ← Equiv.sum_comp P.rev, ← mul_sub]
        simp [orbitDegreeBound, sub_mul]

end Orbit

variable (S n) in
theorem _root_.ModP.SpectralMeasure.exists_isTeichmullerAction_parameter [NeZero n] :
    ∃ φ, IsTeichmullerAction (S := S) (n := n) (δ := ((p : ℝ≥0) ^ n)⁻¹ • S.parameter) φ := by
  set δ := ((p : ℝ≥0) ^ n)⁻¹ • S.parameter
  let V := S.filtration n (onAllDigits δ)
  have full (μ) : S.parameter μ = 0 ∨ (S.parameter μ : ℝ) = S.scale * μ :=
    or_iff_not_imp_right.2 fun ne => by simp [parameter, mt parameter_apply ne, -mem_Ioc, -one_div]
  have scaled : S.filtration n (onAllDigits S.parameter) = (p : ℝ≥0) ^ n • V := by
    rw [← filtration_smul, ← smul_inv_smul₀ (NeZero.ne ((p : ℝ≥0) ^ n)) S.parameter]
    rfl
  have saturates : Saturates (primeFieldPoint p K)
      (multiples p (.mulLeft (-(p : ZMod (p ^ n)) ^ (n - 1)))) V V := by
    rw [← saturates_multiples_smul_iff n, ← scaled]
    exact S.saturates_filtration_self full
  exact exists_isTeichmullerAction (hasOrbit_line saturates)

theorem le_inner_familyAt_harderNarasimhanFibre [NeZero n]
    (interlaced : ∀ i, Interlaced (A (P.lower i)) (A (P.upper i)))
    (hA : ∀ x, S.IsInRange n (A x)) {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K}
    {s : ι → OnePoint (ZMod (p ^ n))} (nodes : ∀ i, ν i = pointModP K (s i)) {C b : ι → _}
    (touches : ∀ i, P.HasLocalParabolicDegreeGE A (C i) (b i)) (hC : ∀ i x, S.IsInRange n (C i x))
    (t) :
    S.scale * (∑ i, b i - P.orbitDegreeBound A) ≤ ⟪P.familyAt S A t,
      harderNarasimhanFibre ν (fun i => P.familyAt S (S.scale • C i) (s i)) (pointModP K t)⟫ := by
  let q := (p : ℝ≥0) ^ n
  let δ := q⁻¹ • S.parameter
  wlog small : ∀ x, A x ≤ onAllDigits δ generalizing A b with claim
  · obtain ⟨ϱ, le⟩ := exists_le_smul_window hA
    obtain ⟨c, c_pos, lt⟩ := exists_pos_mul_lt (NeZero.pos q⁻¹) ϱ
    have scaled := claim (A := c • A) (b := (c * b ·)) (fun i => (interlaced i).smul c)
      (fun x => (hA x).smul c) (fun i => (touches i).smul c) fun x => by
        grw [Pi.smul_apply, le x, Pi.smul_apply, window_le_onAllDigits_parameter,
          smul_smul, mul_comm]
        exact smul_le_smul_of_nonneg_right lt.le zero_le
    refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 c_pos)
    simpa [familyAt, piFiltration_smul, comap_smul, EuclideanCone.inner_smul_left, orbitDegreeBound,
      lebesgueWeight, MeasureTheory.integral_const_mul, Finset.mul_sum, mul_sub, mul_assoc,
      mul_left_comm] using scaled
  obtain ⟨φ, h⟩ := S.exists_isTeichmullerAction_parameter n
  have unit : p ^ n • δ = S.parameter := by
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0, Nat.cast_pow, smul_inv_smul₀ (NeZero.ne q)]
  have low (x) : A x ≤ onAllDigits S.parameter := fun j μ =>
    (small x j μ).trans (unit ▸ le_self_nsmul zero_le (NeZero.ne _))
  obtain ⟨Z, hZ⟩ := exists_family_eq (S.piFiltration_mono (n := n) fun x i _ => small x i)
  let E := uniformVariable (σ → ZMod (p ^ n))
  have hE : Uniform E := uniform_uniformVariable _
  let grading := S.splitting δ (p ^ n • P.order) hE
  let η := grading.orbitHNFiltration ((Z.map (𝐜 (.some 1))).family E)
  set m := fun i => P.familyAt S (S.scale • C i) (s i)
  have contacts (i) : S.scale * b i ≤ localParabolicDegree (ν i) (m i E) η :=
    nodes i ▸ (touches i).mul_le_localParabolicDegree h hZ interlaced (s i) unit hE hA (hC i)
  calc _ ≤ parabolicDegree ν (m · E) η := by
        grw [parabolicDegree, ← contacts,
          degree_orbitHNFiltration_le h hZ interlaced unit hE low hA,
          ← Finset.mul_sum, mul_sub]
    _ ≤ ⟪η.fibre (pointModP K t), harderNarasimhanFibre ν (m · E) (pointModP K t)⟫ := by
        grw [parabolicDegree_le_inner_harderNarasimhanFiltration₂ _ _ (isGradientOn_harderNarasimhanFiltration₂ _ _).mem,
          inner_harderNarasimhanFiltration₂_le_inner_fibre_harderNarasimhanFibre]
    _ = _ := by
        rw [fibre_orbitHNFiltration h hZ interlaced t unit hE low,
          ← harderNarasimhanFibre_apply _ _ _ hE,
          inner_apply]

end PolynomialCoords

end ModP.SpectralMeasure
