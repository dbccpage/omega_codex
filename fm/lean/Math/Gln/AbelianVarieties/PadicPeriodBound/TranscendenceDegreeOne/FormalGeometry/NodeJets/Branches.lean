import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.Sheets
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.ScalarProjector
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.TaylorCoefficientHeight

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc MumfordTateTateForms.LU
open MumfordTateTateForms (slotwiseTensorAction ee)
open MvPowerSeries (coeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
variable [NumberField K] {A : Arith} {k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {z : Φ.T}
open Cx
namespace DegreeOnePointIndex
variable {w : ℕ → Ax → PS n K} (D : JetsOnAllBranches c z w) (𝒩 : NodeJetData Φ K z)
def o₀ (c : Cx A Φ K l k δ Ax) : Fin c.d₀ := ⟨0, (c.eβ 0 (Classical.arbitrary _)).2.pos⟩
theorem mu_col (j σ) (r : Fin c.d₀) (x) : mu D j (aR Φ K ^ (r : ℕ)) x ((c.eβ j).symm (σ, o₀ c)) = if x = (c.eβ j).symm (σ, r) then 1 else 0 := by
  have fe : ∀ x, c.cov.fr j x = c.embedIntoCoverHom j (⟨_, (c.X j).le (pol_le (bd_mem c.st))⟩ ^ (c.C₀ * c.ν j ^ 2 + c.C₀) * (c.fr j).b (c.eβ j x).1 *
    Subring.inclusion (c.X j).le (aR Φ K ^ ((c.eβ j x).2 : ℕ))) := fun x => (((c.iso_eq j).2 _).2.2 x rfl).symm
  have e : D.M j (c.cov.fr j ((c.eβ j).symm (σ, r))) = mu D j (aR Φ K ^ (r : ℕ)) * D.M j (c.cov.fr j ((c.eβ j).symm (σ, o₀ c))) := by
    rw [fe, fe, Equiv.apply_symm_apply, Equiv.apply_symm_apply, show ((o₀ c : Fin _) : ℕ) = 0 from rfl, pow_zero, map_one, mul_one, mul_comm (G := (c.X j).S), map_mul, map_mul]; rfl
  have := congrFun (D.M_u j ((c.eβ j).symm (σ, r))) x
  rwa [e, ← mulVec_mulVec, D.M_u, mulVec_single_one, Pi.single_apply] at this
theorem a_s (i : ℕ) : D.a₀ ^ i = 𝒩.s (aR Φ K ^ i) := toC_inj ((D.a_eq i).trans (𝒩.s_eq (aR Φ K ^ i)).symm)
theorem split : ∃ (d : ℕ) (q f : ℕ → RegK Φ K) (u : Fin c.d₀ → RegK Φ K), ∀ j, D.s' j * D.s j = ∑ i ∈ Finset.range d, 𝒩.s (q i) • mu D j (f i) ∧
    ∀ x y, D.s' j x y = if (c.eβ j x).1 = c.eG j y then 𝒩.s (u (c.eβ j x).2) else 0 := by
  obtain ⟨d, q, f, e₁, h⟩ := proj D 𝒩
  choose ρ m e₂ using fun i => coords D 𝒩 (f i)
  refine ⟨d, q, f, fun r => ∑ i ∈ Finset.range d, q i * ρ i r, fun j => ?_⟩
  obtain ⟨e, he⟩ : ∃ e, e = ∑ i ∈ Finset.range d, 𝒩.s (q i) • mu D j (f i) := ⟨_, rfl⟩
  have p : ∀ r : ℕ, e * mu D j (aR Φ K ^ r) = 𝒩.s (aR Φ K ^ r) • e := fun r => by
    induction r with
    | zero => simp
    | succ r t => rw [pow_succ, map_mul, map_mul, ← mul_assoc, t, Matrix.smul_mul, h j e he, smul_smul]
  let t : Matrix (c.β.ι j) (c.Gx.ι j) (PS n K) := .of fun x y => e x ((c.eβ j).symm (c.eG j y, o₀ c))
  have a : t * D.s j = e := Matrix.ext fun x x' => by
    have := congrFun₂ (p (c.eβ j x').2) x ((c.eβ j).symm ((c.eβ j x').1, o₀ c))
    simp only [Matrix.mul_apply, mu_col, D.s_eq, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true, Prod.mk.eta, Equiv.symm_apply_apply] at this ⊢
    rw [this, a_s D 𝒩, mul_comm (G := PS n K)]; simp [t]
  have b : e * D.s' j = D.s' j := by
    simp only [he, Matrix.sum_mul, Matrix.smul_mul, mu_s D 𝒩, smul_smul, ← Finset.sum_smul, ← map_mul, ← map_sum, e₁, map_one, one_smul]
  have s : D.s' j = t := by rw [← b, ← a, Matrix.mul_assoc, (D.ss j).1, Matrix.mul_one]
  refine ⟨by rw [s, a, he], fun x y => ?_⟩
  have k : ∀ i, mu D j (f i) x ((c.eβ j).symm (c.eG j y, o₀ c)) = if (c.eβ j x).1 = c.eG j y then 𝒩.s (ρ i (c.eβ j x).2) else 0 := fun i => by
    conv_lhs => rw [e₂ i]
    simp only [map_sum, map_mul, (mem_sc D 𝒩).1 (m _ _), smul_one_mul, Matrix.sum_apply, Matrix.smul_apply, mu_col, Equiv.eq_symm_apply, Prod.ext_iff]
    split_ifs with v <;> simp [v]
  simp only [s, t, of_apply, he, Matrix.sum_apply, Matrix.smul_apply, k, map_sum, map_mul]
  split_ifs <;> simp
section
variable {R R' β G : Type} [CommRing R] [CommRing R'] [Fintype β] [Fintype G] [DecidableEq G] {s : Matrix G β R} {s' : Matrix β G R} {E Λ : Matrix G G R} {M M' : Matrix β β R}
theorem conj_idempotent_mul_self (a : s * s' = 1) (b : E * E = E) : s' * E * s * (s' * E * s) = s' * E * s := by
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc s, a, Matrix.one_mul, ← Matrix.mul_assoc E, b]
theorem commute_conj_of_intertwine (a : s * M = Λ * s ∧ s' * Λ = M * s') (b : Λ * E = E * Λ) : M * (s' * E * s) = s' * E * s * M := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a.2, Matrix.mul_assoc s', b, Matrix.mul_assoc _ s, a.1]; simp only [Matrix.mul_assoc]
theorem map_smul_mul_eq_of_intertwining (κ : R →+* R') {a b c d : ℕ} (e : s' * Λ = M * s') (k : Λ.map κ = a • E.map κ) (k' : M'.map κ = b • (s' * s).map κ) (q : c * b * a = d) :
    (c • (M * M')).map κ = (d • (s' * E * s)).map κ := by
  have : ∀ (i : ℕ) (t : Matrix β β R), (i • t).map κ = i • t.map κ := fun i t => Matrix.ext fun _ _ => map_nsmul κ _ _
  rw [this, this, Matrix.map_mul, k', Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.mul_assoc, ← e, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, k,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul, q]
end
theorem ex_E (hz : z ∈ c.Z) (j) (χ : (c.X j).G → Prop) (i : IsInvariantOnSheets (c.X j) z χ) : ∃ E : Matrix (c.Gx.ι j) (c.Gx.ι j) (PS n K),
    c.SheetFrameMatrix z j * E.map toC = diagonal (fun σ => if χ (c.eG j σ) then 1 else 0) * c.SheetFrameMatrix z j ∧ E * E = E ∧ (∀ f, D.Λ j f * E = E * D.Λ j f) ∧
    ∀ (m s : ℕ) (f₁ : (c.X j).S), (∀ σ : (c.X j).G, (σ.1 f₁).1 z = if χ σ then (m : ℂ) ^ s else 0) → (D.Λ j (c.embedIntoCoverHom j f₁)).map κ₀ = (m ^ s : ℕ) • E.map κ₀ := by
  obtain ⟨P, hP⟩ := exists_matrix_map_eq_transpose_mul_diagonal_mul hz j 1 fun _ _ _ => rfl
  obtain ⟨Q, hQ⟩ := exists_matrix_map_eq_transpose_mul_diagonal_mul hz j (fun σ => if χ σ then 1 else 0) fun s a σ => by simp only [i s a σ]
  simp only [Pi.one_apply, apply_ite toC, map_one, map_zero, diagonal_one, Matrix.one_mul] at hP hQ
  have uB := D.unit j
  have uT := (isUnit_transpose _).2 uB
  have uP : IsUnit P.det := unit_of (IsUnit.ne_zero (.map _ (by
    rw [RingHom.map_det, ← isUnit_iff_isUnit_det, RingHom.mapMatrix_apply, hP]; exact uT.mul uB)))
  obtain ⟨E, hE⟩ : ∃ E : Matrix _ _ (PS n K), c.SheetFrameMatrix z j * E.map toC = diagonal (fun σ => if χ (c.eG j σ) then 1 else 0) * c.SheetFrameMatrix z j :=
    ⟨P⁻¹ * Q, uT.mul_left_cancel (by rw [← Matrix.mul_assoc, ← hP, ← Matrix.map_mul, mul_nonsing_inv_cancel_left _ _ uP, hQ])⟩
  have EE : E * E = E := map_inj (uB.mul_left_cancel (by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, hE, Matrix.mul_assoc, hE, ← Matrix.mul_assoc, diagonal_mul_diagonal]
    congr 2; funext σ; split_ifs <;> simp))
  have EΛ : ∀ f, D.Λ j f * E = E * D.Λ j f := fun f => map_inj (uB.mul_left_cancel (by
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hE, D.sheet, Matrix.mul_assoc, Matrix.mul_assoc, hE, D.sheet, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, (commute_diagonal _ _).eq]))
  refine ⟨E, hE, EE, EΛ, fun m s f₁ h₁ => ?_⟩
  have mp : ∀ t : Matrix (c.Gx.ι j) (c.Gx.ι j) (PS n K), t.map κ₀ = MvPowerSeries.constantCoeff.mapMatrix (t.map toC) := fun _ => rfl
  have k₁ : (D.Λ j (c.embedIntoCoverHom j f₁)).map κ₀ = (m ^ s : ℕ) • E.map κ₀ := (uB.map MvPowerSeries.constantCoeff.mapMatrix).mul_left_cancel (by
    rw [mp, mp, Matrix.mul_smul, ← map_mul, ← map_mul, D.sheet, hE, map_mul, map_mul, ← Matrix.smul_mul]
    congr 1
    simp only [RingHom.mapMatrix_apply, diagonal_map (map_zero _), ← diagonal_smul, ← em_eq, D.T_em, sr, ser_const c.std.2.1, h₁]
    congr 1; funext σ; simp only [Pi.smul_apply]; split_ifs <;> simp)
  exact k₁
theorem brn (V : NodeJetVanishing) (Hu : NodeJetsHurwitzStatement) (H₀ : NodeJetsExist) (I : InvariantSheetIdempotents) (hz : z ∈ c.Z) : D.Brn := by
  have := Fact.mk c.std.1
  have hK := c.Z_finite_nonempty_le.2.2 z hz
  obtain ⟨𝒩⟩ := H₀ K₀ n g l Φ K c.std.2.1 c.std.2.2.1 inferInstance c.std.2.2.2.1 z hK
  obtain ⟨m, m0, I⟩ := I K₀ n g l Φ K c.std.2.1 c.std.2.2.1 inferInstance c.std.2.2.2.1 z hK
  obtain ⟨d, q, f, u, h⟩ := split D 𝒩
  have N0 : 𝒩.N ≠ 0 := by have := 𝒩.two; omega
  have κs : ∀ f, κ₀ (𝒩.s f) = f.1 z := fun f => (congrArg MvPowerSeries.constantCoeff (𝒩.s_eq f)).trans (ser_const c.std.2.1 z _)
  constructor
  · choose s hs using fun f : RegK Φ K => nice_reg c.st f.2
    obtain ⟨S, hS⟩ := (Set.finite_range fun r : Fin c.d₀ => s (aR Φ K ^ (r : ℕ)) + s (u r)).bddAbove
    have k : ∀ M f, s f ≤ S → Hur M ((𝒩.N ^ (S + 1)) ^ lb M) (S + 1) (toC (𝒩.s f)) := fun M f a => by
      rw [← pow_mul, show toC (𝒩.s f) = _ from 𝒩.s_eq f]; exact 𝒩.nice _ (c.X 0) S S ⟨f.1, (c.X 0).le f.2⟩ M ((hs f _ (c.X 0)).mono c.st a a)
    refine ⟨_, pow_ne_zero (S + 1) N0, S + 1, fun j M y x => ?_⟩
    have z₀ := hurwitz_series_base_case (n := n) (M := M) Hu (pow_ne_zero (lb M) (pow_ne_zero (S + 1) N0)) (S + 1)
    rw [← map_zero (toC (K := K))] at z₀
    have b := hS ⟨(c.eβ j x).2, rfl⟩
    rw [D.s_eq, (h j).2, a_s D 𝒩]
    exact ⟨by split_ifs; exacts [k M _ (le_of_add_le_left b), z₀], by split_ifs; exacts [k M _ (le_of_add_le_right b), z₀]⟩
  obtain ⟨m', m1, hm⟩ := exists_common_denominator_of_isAlgebraic (fun i : Fin d => (q i).1 z) fun i => isAlgebraic_of_mem_finiteDimensional (regular_apply_mem_field c.st z hK (q i).2)
  refine ⟨m * m', mul_ne_zero m0 m1, fun j χ i => ?_⟩
  obtain ⟨E, hE, EE, EΛ, k₁⟩ := ex_E D hz j χ i
  obtain ⟨s, f₁, h₁⟩ := (I _ _ χ i).2
  replace k₁ := k₁ _ _ _ h₁
  have mm : ∀ i : Fin d, cst Φ (m' * (q i).1 z) ∈ Pol Φ K := fun i => cst_pol (mem_localizedIntegers_one_iff.2 ⟨mul_mem (natCast_mem _ _) (regular_apply_mem_field c.st z hK (q i).2), hm i⟩)
  choose r r₁ r₂ using fun i : Fin d => show ∃ r ∈ ScalarActingFunctions D 𝒩, r.1 z = m' * (q i).1 z from ⟨_, sc_Pol D 𝒩 (mm i), rfl⟩
  obtain ⟨f₂, k₂⟩ : ∃ f₂, (D.M j (c.embedIntoCoverHom j f₂)).map κ₀ = m' • (D.s' j * D.s j).map κ₀ := ⟨Subring.inclusion (c.X j).le (∑ i : Fin d, r i * f i), Matrix.ext fun y x => by
    change κ₀ (mu D j _ y x) = _
    simp only [(h j).1, Finset.sum_range, map_sum, map_mul, (mem_sc D 𝒩).1 (r₁ _), smul_one_mul, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, κs, r₂, Finset.smul_sum]
    simp only [nsmul_eq_mul, mul_assoc]⟩
  refine ⟨E, hE, fun M => ?_⟩
  obtain ⟨L, hL⟩ := van_of V (x := D.M j (c.embedIntoCoverHom j ((m * m' ^ s : ℕ) • (f₁ * f₂)))) (p := D.s' j * E * D.s j) (c := (m * m') ^ (s + 1))
    (conj_idempotent_mul_self (D.ss j).1 EE) (commute_conj_of_intertwine ((D.ss j).2 _) (EΛ _)) (by
      rw [map_nsmul, map_nsmul, map_mul (c.embedIntoCoverHom j), map_mul (D.M j)]
      convert map_smul_mul_eq_of_intertwining (c := m * m' ^ s) (d := (m * m') ^ (s + 1)) κ₀ ((D.ss j).2 _).2 k₁ k₂ (by ring) using 2) M
  refine ⟨(s + 1) * (L * L), ((((m * m') ^ (s + 1) : ℕ) : (c.X j).S) ^ L) ^ L - ((((m * m') ^ (s + 1) : ℕ) : (c.X j).S) ^ L - ((m * m' ^ s : ℕ) • (f₁ * f₂)) ^ L) ^ L, fun y x => ?_⟩
  have e : ∀ F, D.M j (c.em j (F : (c.X j).S)) = (D.M j).comp (c.embedIntoCoverHom j) F := fun F => by rw [em_eq]; rfl
  rw [e, pow_mul (m * m'), map_sub, map_pow, map_pow, map_pow, map_sub, map_pow, map_natCast, map_pow]
  exact hL y x
end DegreeOnePointIndex
theorem node_branches_of_vanishing_hurwitz_node (V : NodeJetVanishing) (Hu : NodeJetsHurwitzStatement) (H : NodeJetsExist) : NodeBranchesStatement := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz _ D =>
  DegreeOnePointIndex.brn D V Hu H (invariant_sheet_idempotents_of_node H) hz

end TranscendenceDegreeOne.E
