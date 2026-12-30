import Gln.ArtinConjecture.GaloisFields.LinearAlgebra.HermitianForms.DeterminantTrace
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Topology.FanTriangulation.FineImpliesSmall
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.CycleGeometry
import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.LatticeLengthInvariance
import Gln.ArtinConjecture.GaloisFields.Lattices.ShortVectors.ShortLatticeVectorsNearPoint
import Gln.ArtinConjecture.GaloisFields.Lattices.ShortVectors.LatticeVectorAnnihilator
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.RelativeWhitneyForms
open ArtinGalois.Z
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def col (σ : X.Φ) (l : Fin N → K) : Fin N → ℂ := star fun a => σ.1 (l a)

def dir (x : X.H) (l : Fin N → K) : X.H := fun σ => un (ProjectionKillingLine (hm (x σ)) (col X σ l))

def push (t : ℝ) (x : X.H) (l : Fin N → K) : X.H := x + t • dir X x l

theorem col_ne (σ : X.Φ) {l : Fin N → K} (hl : l ≠ 0) : col X σ l ≠ 0 := fun e => hl <| funext fun a => by
  have := congrFun (congrArg star e) a
  simp only [col, star_star, star_zero, Pi.zero_apply] at this
  exact (map_eq_zero σ.1).1 this

theorem col_dot (σ : X.Φ) {l v : Fin N → K} (h : l ⬝ᵥ v = 0) : star (col X σ l) ⬝ᵥ (fun a => σ.1 (v a)) = 0 := by
  rw [col, star_star]
  simp only [dotProduct, ← map_mul, ← map_sum]
  rw [show ∑ a, l a * v a = 0 from h, map_zero]

theorem hm_push_eq_add_smul {t : ℝ} {x : X.H} (hx : x ∈ X.cone) {l : Fin N → K} (hl : l ≠ 0) (σ : X.Φ) :
    hm (push X t x l σ) = hm (x σ) + (t : ℂ) • ProjectionKillingLine (hm (x σ)) (col X σ l) := by
  rw [push, Pi.add_apply, Pi.smul_apply, ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_add, ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_smul, dir,
    StabilizerFiniteness.hermitianMatrix_realCoords_eq (posSemidef_Pm (hx σ) (col_ne X σ hl)).1]

theorem push_cone {t : ℝ} (ht : 0 ≤ t) {x : X.H} (hx : x ∈ X.cone) {l : Fin N → K} (hl : l ≠ 0) :
    push X t x l ∈ X.cone := fun σ => by
  rw [hm_push_eq_add_smul X hx hl σ]
  exact (hx σ).add_posSemidef ((posSemidef_Pm (hx σ) (col_ne X σ hl)).smul (by exact_mod_cast ht))

def LoewnerBetweenMultiples (lo hi : ℝ) (x y : X.H) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ σ, (hm (y σ) - ((lo * s : ℝ) : ℂ) • hm (x σ)).PosSemidef ∧
    (((hi * s : ℝ) : ℂ) • hm (x σ) - hm (y σ)).PosSemidef

theorem nr_of_near {ε : ℝ} {x y : X.H} (h : ArtinGalois.LoewnerFineOrderedFan.Near X ε x y) : LoewnerBetweenMultiples X (1 - ε) (1 + ε) x y := h

theorem nr_self {lo hi : ℝ} (h1 : lo ≤ 1) (h2 : 1 ≤ hi) {x : X.H} (hx : x ∈ X.cone) : LoewnerBetweenMultiples X lo hi x x := by
  refine ⟨1, one_pos, fun σ => ⟨?_, ?_⟩⟩
  · have e : hm (x σ) - ((lo * 1 : ℝ) : ℂ) • hm (x σ) = ((1 - lo : ℝ) : ℂ) • hm (x σ) := by
      rw [mul_one, Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
    rw [e]; exact (hx σ).posSemidef.smul (by exact_mod_cast sub_nonneg.2 h1)
  · have e : ((hi * 1 : ℝ) : ℂ) • hm (x σ) - hm (x σ) = ((hi - 1 : ℝ) : ℂ) • hm (x σ) := by
      rw [mul_one, Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
    rw [e]; exact (hx σ).posSemidef.smul (by exact_mod_cast sub_nonneg.2 h2)

theorem nr_push {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) {x y : X.H} (hy : y ∈ X.cone) {l : Fin N → K} (hl : l ≠ 0)
    (h : ArtinGalois.LoewnerFineOrderedFan.Near X ε x y) : LoewnerBetweenMultiples X (1 - ε) ((1 + ε) * (1 + t)) x (push X t y l) := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s, hs, fun σ => ?_⟩
  have hP := posSemidef_Pm (hy σ) (col_ne X σ hl)
  have hP' := posSemidef_sub_projectionKillingLine (hy σ) (col_ne X σ hl)
  have htc : (0 : ℂ) ≤ (t : ℂ) := by exact_mod_cast ht
  rw [hm_push_eq_add_smul X hy hl σ]
  constructor
  · rw [add_sub_right_comm]
    exact (h σ).1.add (hP.smul htc)
  · have e : (((1 + ε) * (1 + t) * s : ℝ) : ℂ) • hm (x σ) - (hm (y σ) + (t : ℂ) • ProjectionKillingLine (hm (y σ)) (col X σ l)) =
        ((1 + t : ℝ) : ℂ) • ((((1 + ε) * s : ℝ) : ℂ) • hm (x σ) - hm (y σ)) +
        (t : ℂ) • (hm (y σ) - ProjectionKillingLine (hm (y σ)) (col X σ l)) := by
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e]
    exact ((h σ).2.smul (by exact_mod_cast (by linarith : (0:ℝ) ≤ 1 + t))).add (hP'.smul htc)

def LoewnerNeighbourhood (lo hi : ℝ) (C : Set X.H) : Set X.H := {y | ∃ x ∈ C, LoewnerBetweenMultiples X lo hi x y}

theorem convex_loewnerNeighbourhood {lo hi : ℝ} {C : Set X.H} (hC : Convex ℝ C) : Convex ℝ (LoewnerNeighbourhood X lo hi C) := by
  rintro y₁ ⟨x₁, hx₁, s₁, hs₁, h₁⟩ y₂ ⟨x₂, hx₂, s₂, hs₂, h₂⟩ a b ha hb hab
  have hS : 0 < a * s₁ + b * s₂ := by
    rcases ha.lt_or_eq with ha' | ha'
    · positivity
    · subst ha'; simp at hab; subst hab; simpa using hs₂
  refine ⟨(a * s₁ / (a * s₁ + b * s₂)) • x₁ + (b * s₂ / (a * s₁ + b * s₂)) • x₂,
    hC hx₁ hx₂ (by positivity) (by positivity) (by rw [← add_div, div_self hS.ne']), a * s₁ + b * s₂, hS, fun σ => ?_⟩
  have ey : hm ((a • y₁ + b • y₂) σ) = (a : ℂ) • hm (y₁ σ) + (b : ℂ) • hm (y₂ σ) := by
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_add, ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_smul, ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_smul]
  have ex : ∀ r : ℝ, ((r * (a * s₁ + b * s₂) : ℝ) : ℂ) • hm (((a * s₁ / (a * s₁ + b * s₂)) • x₁ +
      (b * s₂ / (a * s₁ + b * s₂)) • x₂) σ) = (a : ℂ) • (((r * s₁ : ℝ) : ℂ) • hm (x₁ σ)) +
      (b : ℂ) • (((r * s₂ : ℝ) : ℂ) • hm (x₂ σ)) := fun r => by
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_add, ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_smul, ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_smul,
      smul_add, smul_smul, smul_smul, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 3 <;> field_simp
  have hac : (0 : ℂ) ≤ (a : ℂ) := by exact_mod_cast ha
  have hbc : (0 : ℂ) ≤ (b : ℂ) := by exact_mod_cast hb
  rw [ey, ex, ex]
  constructor
  · have := ((h₁ σ).1.smul hac).add ((h₂ σ).1.smul hbc)
    rw [smul_sub, smul_sub] at this
    rwa [add_sub_add_comm]
  · have := ((h₁ σ).2.smul hac).add ((h₂ σ).2.smul hbc)
    rw [smul_sub, smul_sub] at this
    rwa [add_sub_add_comm]

theorem scaleFreeLength_nr {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) {x y : X.H} (hx : x ∈ X.cone) (h : LoewnerBetweenMultiples X lo hi x y)
    (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (v : Fin N → K) : X.scaleFreeLength (y, q) v ≤ hi / lo * X.scaleFreeLength (x, q) v := by
  obtain ⟨s, hs, h⟩ := h
  have := ArtinGaloisProofs.FineTriangulationFan.scaleFreeLength_le X (z := (x, q)) (z' := (y, q)) rfl (mul_pos hlo hs) (mul_pos hhi hs) hx
    (fun σ => (h σ).1) (fun σ => (h σ).2) v
  rwa [mul_div_mul_right _ _ hs.ne'] at this

def Sh (ε t : ℝ) (x : X.H) (v : Fin N → K) : Set X.H :=
  {p | p ∈ X.cone ∧ ∃ s : ℝ, 0 < s ∧ ∀ σ : X.Φ,
    (∀ z, s * (1 - ε) * (1 + t) * (star z ⬝ᵥ fun a => σ.1 (v a)).re ^ 2 ≤
      qf (hm (p σ)) z * qf (hm (x σ))⁻¹ (fun a => σ.1 (v a))) ∧
    (((hm (x σ))⁻¹ * hm (p σ)).trace).re ≤ s * (1 + ε) * (N + t * (N - 1))}

theorem sh_convex (ε t : ℝ) (x : X.H) (v : Fin N → K) : Convex ℝ (Sh X ε t x v) := by
  rintro y₁ ⟨hc₁, s₁, hs₁, h₁⟩ y₂ ⟨hc₂, s₂, hs₂, h₂⟩ a b ha hb hab
  have hS : 0 < a * s₁ + b * s₂ := by
    rcases ha.lt_or_eq with ha' | ha'
    · positivity
    · subst ha'; simp at hab; subst hab; simpa using hs₂
  refine ⟨ArtinGaloisProofs.CapProductCycle.cone_convex X hc₁ hc₂ ha hb hab, a * s₁ + b * s₂, hS, fun σ => ?_⟩
  have ey : hm ((a • y₁ + b • y₂) σ) = (a : ℂ) • hm (y₁ σ) + (b : ℂ) • hm (y₂ σ) := by
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_add, ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_smul, ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_smul]
  rw [ey]
  constructor
  · intro z
    have e : qf ((a : ℂ) • hm (y₁ σ) + (b : ℂ) • hm (y₂ σ)) z = a * qf (hm (y₁ σ)) z + b * qf (hm (y₂ σ)) z := by
      simp [qf, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left ((h₁ σ).1 z) ha, mul_le_mul_of_nonneg_left ((h₂ σ).1 z) hb]
  · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul, Complex.add_re,
      smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    nlinarith [mul_le_mul_of_nonneg_left (h₁ σ).2 ha, mul_le_mul_of_nonneg_left (h₂ σ).2 hb]

theorem push_sh {ε t : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (ht : 0 ≤ t) {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone)
    (h : ArtinGalois.LoewnerFineOrderedFan.Near X ε x y) {l v : Fin N → K} (hl : l ≠ 0) (hlv : l ⬝ᵥ v = 0) :
    push X t y l ∈ Sh X ε t x v := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨push_cone X ht hy hl, s, hs, fun σ => ⟨fun z => ?_, ?_⟩⟩
  · rw [hm_push_eq_add_smul X hy hl σ]
    set w := fun a => σ.1 (v a)
    have h0 : 0 < (1 - ε) * s := mul_pos (by linarith) hs
    have hom : qf (hm (y σ))⁻¹ w ≤ ((1 - ε) * s)⁻¹ * qf (hm (x σ))⁻¹ w :=
      ArtinGaloisProofs.FineTriangulationFan.re_inv_form_le_of_posSemidef_sub h0 (hx σ) (h σ).1 w
    have e : qf (hm (y σ) + (t : ℂ) • ProjectionKillingLine (hm (y σ)) (col X σ l)) z =
        qf (hm (y σ)) z + t * qf (ProjectionKillingLine (hm (y σ)) (col X σ l)) z := by
      simp [qf, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
    rw [e]
    have b1 := cs (hy σ) z w
    have b2 := cauchy_schwarz_Pm (hy σ) (col_ne X σ hl) z (col_dot X σ hlv)
    have q1 := qf_nonneg_of_posSemidef (hy σ).posSemidef z
    have q2 := qf_nonneg_of_posSemidef (posSemidef_Pm (hy σ) (col_ne X σ hl)) z
    have hom' : (1 - ε) * s * qf (hm (y σ))⁻¹ w ≤ qf (hm (x σ))⁻¹ w :=
      (le_inv_mul_iff₀ h0).1 hom
    nlinarith [mul_le_mul_of_nonneg_left hom' (add_nonneg q1 (mul_nonneg ht q2)),
      mul_le_mul_of_nonneg_left b1 h0.le, mul_le_mul_of_nonneg_left b2 (mul_nonneg h0.le ht)]
  · rw [hm_push_eq_add_smul X hy hl σ, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, Complex.add_re, smul_eq_mul,
      Complex.re_ofReal_mul]
    have hs' : 0 < (1 + ε) * s := by positivity
    have hd : IsUnit (hm (x σ)).det := (isUnit_iff_isUnit_det _).1 (hx σ).isUnit
    have hdy : IsUnit (hm (y σ)).det := (isUnit_iff_isUnit_det _).1 (hy σ).isUnit
    have t1 := trace_mul_nonneg (hx σ).inv.posSemidef (h σ).2
    rw [Matrix.mul_sub, Matrix.mul_smul, nonsing_inv_mul _ hd, trace_sub, trace_smul, trace_one, smul_eq_mul,
      Complex.sub_re, Complex.re_ofReal_mul] at t1
    simp only [Fintype.card_fin, Complex.natCast_re] at t1
    have hk : (((((1 + ε) * s : ℝ)) : ℂ) • hm (x σ))⁻¹ = ((((1 + ε) * s)⁻¹ : ℝ) : ℂ) • (hm (x σ))⁻¹ := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ hd, smul_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hs'.ne', Complex.ofReal_one, one_smul]
    have t2 := trace_mul_nonneg (ArtinGaloisProofs.FineTriangulationFan.inv_anti (hy σ) (h σ).2) (posSemidef_Pm (hy σ) (col_ne X σ hl))
    rw [hk, Matrix.sub_mul, trace_sub, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.sub_re,
      re_trace_inv_mul_Pm (hy σ) (col_ne X σ hl), Complex.re_ofReal_mul, sub_nonneg, inv_mul_le_iff₀ hs',
      Fintype.card_fin] at t2
    nlinarith [mul_le_mul_of_nonneg_left t2 ht]

theorem deeperPointsInDirection_scaleFreeLength {ε t : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (ht : 0 ≤ t) {x p : X.H} (hx : x ∈ X.cone) {v : Fin N → K}
    (hp : p ∈ Sh X ε t x v) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : X.scaleFreeLength (p, q) v ≤
      (1 + ε) * (1 + t * ((N - 1) / N)) / ((1 - ε) * (1 + t)) * X.scaleFreeLength (x, q) v := by
  obtain ⟨hpc, s, hs, h⟩ := hp
  have hN : (0 : ℝ) < N := by exact_mod_cast X.pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast X.pos
  set α := s * (1 - ε) * (1 + t) with hα'
  set β := s * (1 + ε) * (1 + t * ((N - 1) / N)) with hβ'
  have hα : 0 < α := by
    have : 0 < 1 - ε := by linarith
    positivity
  have hw : 0 ≤ ((N : ℝ) - 1) / N := div_nonneg (by linarith) hN.le
  have hβ : 0 < β := by positivity
  have hv : X.columnLength p v ≤ α⁻¹ * X.columnLength x v := by
    unfold Setup.columnLength
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    set w := fun a => σ.1 (v a)
    show qf (hm (p σ))⁻¹ w ≤ α⁻¹ * qf (hm (x σ))⁻¹ w
    rw [le_inv_mul_iff₀ hα]
    set z := (hm (p σ))⁻¹ *ᵥ w with hz
    have hd : IsUnit (hm (p σ)).det := (isUnit_iff_isUnit_det _).1 (hpc σ).isUnit
    have e1 : (star z ⬝ᵥ w).re = qf (hm (p σ))⁻¹ w := by
      rw [hz, ← herm_dot (hpc σ).inv.1]; rfl
    have e2 : qf (hm (p σ)) z = qf (hm (p σ))⁻¹ w := by
      rw [← e1, qf, hz, mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
    have := (h σ).1 z
    rw [e1, e2, sq, ← mul_assoc] at this
    rcases (qf_nonneg_of_posSemidef (hpc σ).inv.posSemidef w).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact qf_nonneg_of_posSemidef (hx σ).inv.posSemidef w
    · exact le_of_mul_le_mul_right (by linarith) h0
  have hd : X.detProduct₂ p ≤ β ^ (N * Fintype.card X.Φ) * X.detProduct₂ x := by
    unfold Setup.detProduct₂
    calc ∏ σ, (hm (p σ)).det.re ≤ ∏ σ : X.Φ, (β ^ N * (hm (x σ)).det.re) := by
          refine Finset.prod_le_prod₀ (fun σ _ => (Complex.pos_iff.1 (hpc σ).det_pos).1.le) fun σ _ =>
            det_trace (hx σ) (hpc σ) hβ ((h σ).2.trans (le_of_eq ?_))
          rw [hβ']
          field_simp
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, pow_mul]
  have hfin : X.scaleFreeLength (p, q) v ≤ β / α * X.scaleFreeLength (x, q) v := by
    rcases Nat.eq_zero_or_pos (Fintype.card X.Φ) with h0 | h0
    · have e : ∀ y : X.H, X.columnLength y v = 0 := fun y => by
        unfold Setup.columnLength
        rw [Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 h0), Finset.sum_empty]
      simp [Setup.scaleFreeLength, e]
    unfold Setup.scaleFreeLength Setup.m
    simp only
    set k : ℕ := N * Fintype.card X.Φ with hk
    have hk0 : k ≠ 0 := (Nat.mul_pos X.pos h0).ne'
    rw [show (1 : ℝ) / (N * Fintype.card X.Φ) = (k : ℝ)⁻¹ by rw [hk]; push_cast; ring]
    have hA : 0 ≤ Setup.adet q.out := ArtinGaloisProofs.FineTriangulationFan.adet_nonneg_adelic _
    have hm0 : 0 ≤ X.detProduct₂ p * Setup.adet q.out := mul_nonneg (ArtinGaloisProofs.FineTriangulationFan.detProduct_pos_of_mem_cone X hpc).le hA
    have hmx : 0 ≤ X.detProduct₂ x * Setup.adet q.out := mul_nonneg (ArtinGaloisProofs.FineTriangulationFan.detProduct_pos_of_mem_cone X hx).le hA
    have hr : (X.detProduct₂ p * Setup.adet q.out) ^ (k : ℝ)⁻¹ ≤ β * (X.detProduct₂ x * Setup.adet q.out) ^ (k : ℝ)⁻¹ := by
      refine (Real.rpow_le_rpow hm0 ?_ (by positivity)).trans (le_of_eq ?_) (b := (β ^ k * (X.detProduct₂ x * Setup.adet q.out)) ^ (k : ℝ)⁻¹)
      · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hd hA
      · rw [Real.mul_rpow (by positivity) hmx, Real.pow_rpow_inv_natCast hβ.le hk0]
    calc _ ≤ (α⁻¹ * X.columnLength x v) * (β * (X.detProduct₂ x * Setup.adet q.out) ^ (k : ℝ)⁻¹) :=
          mul_le_mul hv hr (Real.rpow_nonneg hm0 _)
            (mul_nonneg (inv_nonneg.2 hα.le) (ArtinGaloisProofs.FineTriangulationFan.vector_length_nonneg X hx v))
      _ = _ := by ring
  refine hfin.trans (le_of_eq ?_)
  rw [hα', hβ']
  congr 1
  rw [mul_assoc s, mul_assoc s, mul_div_mul_left _ _ hs.ne']

theorem push_act (g : GL (Fin N) K) (t : ℝ) {x : X.H} (hx : x ∈ X.cone) {l : Fin N → K} (hl : l ≠ 0) :
    X.act g (push X t x l) = push X t (X.act g x) (l ᵥ* (g⁻¹).val) := by
  have hl' : l ᵥ* (g⁻¹).val ≠ 0 := fun e => hl <| by
    have := congrArg (fun r => r ᵥ* g.val) e
    simpa [vecMul_vecMul, ← Units.val_mul] using this
  funext σ
  rw [← StabilizerFiniteness.realCoords_hermitianMatrix_eq (X.act g (push X t x l) σ), ← StabilizerFiniteness.realCoords_hermitianMatrix_eq (push X t (X.act g x) _ σ)]
  congr 1
  rw [StabilizerFiniteness.hermitianMatrix_act_eq₂, hm_push_eq_add_smul X hx hl σ, hm_push_eq_add_smul X (StabilizerFiniteness.act_cone X g hx) hl' σ, StabilizerFiniteness.hermitianMatrix_act_eq₂]
  set G := g.val.map σ.1 with hG
  set h := hm (x σ)
  set u := col X σ l with hu
  set u' := col X σ (l ᵥ* (g⁻¹).val) with hu'
  have e1 : Gᴴ *ᵥ u' = u := by
    rw [hu', hu, col, col, hG, ← star_vecMul]
    congr 1
    have : (fun a => σ.1 ((l ᵥ* (g⁻¹).val) a)) = (fun a => σ.1 (l a)) ᵥ* (g⁻¹).val.map σ.1 := by
      funext a; simp [vecMul, dotProduct]
    rw [this, vecMul_vecMul, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _), vecMul_one]
  have e2 : (G * h * Gᴴ) *ᵥ u' = G *ᵥ (h *ᵥ u) := by
    rw [← mulVec_mulVec, e1, ← mulVec_mulVec]
  have e3 : qf (G * h * Gᴴ) u' = qf h u := by
    unfold qf
    rw [e2, ← e1, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
  have e4 : ProjectionKillingLine (G * h * Gᴴ) u' = G * ProjectionKillingLine h u * Gᴴ := by
    rw [ProjectionKillingLine, ProjectionKillingLine, e3, e2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec,
      vecMulVec_mul, star_mulVec]
  rw [e4, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

end ArtinGaloisProofs.RelativeWhitneyForms
