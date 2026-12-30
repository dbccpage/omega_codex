import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedWhittaker.IwasawaDecomposition
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.UnitriangularIntegral
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.ShearInvariance
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FunctionalCalculus.SmoothingCommutesKey
noncomputable section
open MeasureTheory Matrix ArtinGaloisProofs.SplitUnramifiedVector
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (cocharacterDiagonal)
open ArtinGalois.EllipticWhittakerLocal.QL (Tri)
open scoped Classical ComplexConjugate
namespace ArtinSoluble.X.Fr.Out.WhittakerMean
variable {n : ℕ}

section
variable {K : Type} [Field K] {U V : Matrix (Fin n) (Fin n) K}

def IsUpperUnitriangular₈ (U : Matrix (Fin n) (Fin n) K) : Prop := U.BlockTriangular id ∧ ∀ i, U i i = 1
def co (U : Matrix (Fin n) (Fin n) K) (p : Tri n) : K := U p.1.1 p.1.2
def sd (b : Tri n → K) : K := ∑ p : Tri n, if p.1.1.val + 1 = p.1.2.val then b p else 0
def ht (μ : Fin n → ℤ) : ℤ := ∑ p : Tri n, (μ p.1.2 - μ p.1.1)

theorem sum_eq (U : Matrix (Fin n) (Fin n) K) : (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then U i j else 0) = sd (co U) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_of_injective (fun p : Tri n => p.1) Subtype.val_injective _ _ (fun p h => if_neg fun e => h ⟨⟨p, by omega⟩, rfl⟩) fun _ => rfl).symm

theorem IsUpperUnitriangular₈.zero (u : IsUpperUnitriangular₈ U) (v : IsUpperUnitriangular₈ V) {i k j : Fin n} (h : k < i ∨ j < k) : U i k * V k j = 0 := mul_eq_zero.2 (h.imp (u.1 ·) (v.1 ·))

theorem IsUpperUnitriangular₈.diag (u : IsUpperUnitriangular₈ U) (v : V.BlockTriangular id) (i) : (U * V) i i = V i i := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single i fun k h => mul_eq_zero.2 (h.lt_or_gt.imp (u.1 ·) (v ·)), u.2, one_mul]

theorem IsUpperUnitriangular₈.mul (u : IsUpperUnitriangular₈ U) (v : IsUpperUnitriangular₈ V) : IsUpperUnitriangular₈ (U * V) := ⟨u.1.mul v.1, fun i => (u.diag v.1 i).trans (v.2 i)⟩

theorem IsUpperUnitriangular₈.inv {g : GL (Fin n) K} (u : IsUpperUnitriangular₈ g.val) : IsUpperUnitriangular₈ g⁻¹.val := by
  have := g.invertible
  have t : g⁻¹.val.BlockTriangular id := by rw [coe_units_inv]; exact blockTriangular_inv_of_blockTriangular u.1
  exact ⟨t, fun i => by rw [← u.diag t, Units.mul_inv, one_apply_eq]⟩

theorem IsUpperUnitriangular₈.adj (u : IsUpperUnitriangular₈ U) (v : IsUpperUnitriangular₈ V) {i j : Fin n} (h : i.val + 1 = j) : (U * V) i j = U i j + V i j := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add j i (by omega) fun k _ => u.zero v (by omega), u.2, v.2]; ring

theorem IsUpperUnitriangular₈.adj_inv {g : GL (Fin n) K} (u : IsUpperUnitriangular₈ g.val) {i j : Fin n} (h : i.val + 1 = j) : g⁻¹.val i j = -g.val i j :=
  eq_neg_of_add_eq_zero_right (by rw [← u.adj u.inv h, Units.mul_inv, one_apply_ne (by omega)])

theorem IsUpperUnitriangular₈.lead (u : IsUpperUnitriangular₈ U) (v : IsUpperUnitriangular₈ V) {A : Matrix (Fin n) (Fin n) K} {i j : Fin n} (lt : i < j) (h : ∀ a b : Fin n, b.val - a < j.val - i → A a b = 0) :
    (U * A * V) i j = A i j := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [← Fintype.sum_prod_type', Fintype.sum_eq_single (j, i)]; · simp [u.2, v.2]
  rintro ⟨b, a⟩ ne
  obtain l | l | l : a < i ∨ j < b ∨ b.val - a < j.val - i := by simp at ne; omega
  exacts [by simp [u.1 l], by simp [v.1 l], by simp [h _ _ l]]
end

variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x)

theorem unipotent_uM (b : Tri n → x.K) : IsUpperUnitriangular₈ (uM b) := ⟨unitriangularMatrix_blockTriangular b, fun _ => if_pos rfl⟩
theorem coord_unipotentMatrix (b : Tri n → x.K) : co (uM b) = b := funext fun p => (if_neg p.2.ne).trans (dif_pos p.2)
theorem IsUpperUnitriangular₈.unipotentMatrix_coord {U : Matrix (Fin n) (Fin n) x.K} (u : IsUpperUnitriangular₈ U) : uM (co U) = U := Matrix.ext fun i j => by
  simp only [uM, of_apply]; split_ifs with e l
  exacts [by rw [e, u.2], rfl, (u.1 (show j < i by omega)).symm]

theorem diagonalElt_add (μ ν : Fin n → ℤ) : cocharacterDiagonal D (μ + ν) = cocharacterDiagonal D μ * cocharacterDiagonal D ν := Units.ext (by simp [cocharacterDiagonal, zpow_add₀])
theorem diagonalElt_zero : cocharacterDiagonal D (0 : Fin n → ℤ) = 1 := Units.ext (by simp [cocharacterDiagonal])
theorem diagonalElt_neg (μ : Fin n → ℤ) : cocharacterDiagonal D (-μ) = (cocharacterDiagonal D μ)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← diagonalElt_add, neg_add_cancel, diagonalElt_zero])

theorem exists_eq_diagonalElt_mul {t : x.G n} (h : t.val.IsDiag) : ∃ τ, ∃ k : x.G n, k ∈ RamanujanSelberg.KO x.v n ∧ t = cocharacterDiagonal D τ * k := by
  have ne := t.det_ne_zero
  rw [← h.diagonal_diag, det_diagonal, Finset.prod_ne_zero_iff] at ne
  choose τ c hc e using fun i => ArtinGaloisProofs.CasselmanShalikaMeasurability.split_unit (w := x.v) D (.mk0 _ (ne i (by simp)))
  refine ⟨τ, SymplecticTransfer.dg c, by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.diagonal_mem_integralGL_iff.2 hc, Units.ext (h.diagonal_diag.symm.trans (.trans ?_ (diagonal_mul_diagonal _ _).symm))⟩
  exact congrArg _ (funext fun i => congrArg Units.val (e i))

def Bd (k : ℤ) (g : x.G n) : Prop := ∀ i j, ‖g.val i j‖ ≤ (x.q : ℝ) ^ k

theorem mem_maximalCompact_iff_bound {g : x.G n} : g ∈ RamanujanSelberg.KO x.v n ↔ Bd 0 g ∧ Bd 0 g⁻¹ := by simp only [Bd, zpow_zero]; rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL, SymplecticTransfer.mem_integralGLSubgroup]; rfl

theorem Bd.mul {k l} {g h : x.G n} (a : Bd k g) (b : Bd l h) : Bd (k + l) (g * h) := fun i j => by
  rw [Units.val_mul, Matrix.mul_apply, zpow_add₀ (one_pos.trans (q1 x)).ne']
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun _ _ => norm_mul_le_of_le (a _ _) (b _ _)

theorem bd_iff (k μ ν) (g : x.G n) : Bd k (cocharacterDiagonal D μ * g * cocharacterDiagonal D ν) ↔ ∀ i j, ‖g.val i j‖ ≤ (x.q : ℝ) ^ (μ i + (k + ν j)) := forall₂_congr fun i j => by
  have q := one_pos.trans (q1 x)
  simp only [Units.val_mul, cocharacterDiagonal, mul_diagonal, diagonal_mul, norm_mul, nzp, _root_.zpow_neg, zpow_add₀ q.ne']
  rw [mul_inv_le_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]

theorem eq_zero_of_mem {τ : Fin n → ℤ} (h : cocharacterDiagonal D τ ∈ RamanujanSelberg.KO x.v n) : τ = 0 := funext fun i => by
  rw [mem_maximalCompact_iff_bound, ← diagonalElt_neg] at h
  have := And.intro (h.1 i i) (h.2 i i)
  simp only [cocharacterDiagonal, diagonal_apply_eq, nzp, zpow_le_zpow_iff_right₀ (q1 x), Pi.neg_apply, Pi.zero_apply] at this ⊢; omega

def Triv (k : ℤ) : Prop := ∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ k → D.ψ y = 1
def Cond (τ : Fin n → ℤ) : Prop := ∀ i j : Fin n, i.val + 1 = j → ∀ k, Triv D k ↔ k ≤ τ j - τ i

theorem psi_sd {b : Tri n → x.K} (h : ∀ p : Tri n, p.1.1.val + 1 = p.1.2 → D.ψ (b p) = 1) : D.ψ (sd b) = 1 :=
  Finset.sum_induction _ (D.ψ · = 1) (fun _ _ a b => by simp only [AddChar.map_add_eq_mul, a, b, mul_one]) (by simp) fun p _ => by split_ifs with e; exact h p e; simp

theorem sd_single {p : Tri n} (h : p.1.1.val + 1 = p.1.2) (y : x.K) : sd (Pi.single p y) = y := by
  rw [sd, Fintype.sum_eq_single p fun _ n => by simp [n]]; simp [h]

open scoped ComplexOrder in
open ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs in
theorem conductor {τ} {W : x.G (n + 1) → ℂ} (uni : ∀ u g : x.G (n + 1), IsUpperUnitriangular₈ u.val → W (u * g) = D.ψ (sd (co u.val)) * W g)
    (inv : ∀ g h : x.G (n + 1), h ∈ RamanujanSelberg.KO x.v _ → W (g * (cocharacterDiagonal D τ * h * (cocharacterDiagonal D τ)⁻¹)) = W g) (one : W 1 = 1) (off : ∀ μ, ¬ Antitone μ → W (cocharacterDiagonal D μ) = 0)
    (hk : ∀ g y : x.G (n + 1), W (y * (cocharacterDiagonal D τ)⁻¹) = 0 → hkLoc x.v g (fun z => W (z * (cocharacterDiagonal D τ)⁻¹)) y = 0) : Cond D τ := by
  have mono {k l} (h : Triv D l) (le : k ≤ l) : Triv D k := fun y b => h y (b.trans (zpow_le_zpow_right₀ (q1 x).le le))
  have triv (a b : Fin (n + 1)) (e : a.val + 1 = b) : Triv D (τ b - τ a) := fun y hy => by
    let p : Tri (n + 1) := ⟨(a, b), show a < b by omega⟩
    obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det (uM (Pi.single p y))).2 (by simp [det_unitriangularMatrix])
    have bd := (bd_iff D 0 (-τ) τ u).2 fun i j => by
      simp only [hu, uM, of_apply, Pi.single_apply]; split_ifs with e _ z
      · simp [e]
      · obtain ⟨rfl, rfl⟩ : i = a ∧ j = b := Prod.ext_iff.1 (congrArg Subtype.val z)
        simpa [neg_add_eq_sub] using hy
      all_goals rw [norm_zero]; positivity
    rw [diagonalElt_neg] at bd
    have ki : IsIntegralUnitMatrix₂ ((cocharacterDiagonal D τ)⁻¹ * u * cocharacterDiagonal D τ).val := ⟨by simpa only [Bd, zpow_zero] using bd, by rw [Units.val_mul, Units.val_mul, det_units_conj', hu, det_unitriangularMatrix, norm_one]⟩
    have := inv 1 _ (mem_maximalCompact_iff_bound.2 ⟨bd, by simpa only [Bd, zpow_zero, ← coe_units_inv] using ki.inv.1⟩)
    replace : W (u * 1) = W 1 := .trans (congrArg W (by group)) this
    rw [uni u 1 (hu ▸ unipotent_uM _), hu, coord_unipotentMatrix, sd_single (p := p) e, one] at this
    exact Circle.ext (by simpa using this)
  refine fun a b e k => ⟨fun big => not_lt.1 fun lt => ?_, mono (triv a b e)⟩
  obtain ⟨ε, hε⟩ : ∃ ε : Fin (n + 1) → ℤ, ∀ i, i ≤ a ∧ ε i = 1 ∨ a < i ∧ ε i = 0 := ⟨fun i => if i ≤ a then 1 else 0, fun i => by grind⟩
  let P (h : x.G (n + 1)) := Bd 0 h ∧ Bd 1 h⁻¹
  have bi {h k l : x.G (n + 1)} (p : P h) (mk : k ∈ RamanujanSelberg.KO x.v _) (ml : l ∈ RamanujanSelberg.KO x.v _) : P (k * h * l) :=
    ⟨((mem_maximalCompact_iff_bound.1 mk).1.mul p.1).mul (mem_maximalCompact_iff_bound.1 ml).1, by simp only [_root_.mul_inv_rev]; exact (mem_maximalCompact_iff_bound.1 ml).2.mul (p.2.mul (mem_maximalCompact_iff_bound.1 mk).2)⟩
  have p₀ : P (cocharacterDiagonal D ε) := by
    simp only [P, ← diagonalElt_neg]
    constructor <;> intro i j <;> have := hε i <;> simp only [cocharacterDiagonal, diagonal_apply] <;> split_ifs <;>
      simp only [nzp, zpow_le_zpow_iff_right₀ (q1 x), norm_zero, Pi.neg_apply] <;> first | omega | positivity
  have pos (h) (p : P h) : 0 ≤ W (cocharacterDiagonal D (-ε + τ) * h * (cocharacterDiagonal D τ)⁻¹) := by
    obtain ⟨u : x.G _, ν, l : x.G _, u₁, u₂, ml, eq : cocharacterDiagonal D (-ε + τ) * h * (cocharacterDiagonal D τ)⁻¹ = u * cocharacterDiagonal D ν * (cocharacterDiagonal D τ * l * (cocharacterDiagonal D τ)⁻¹)⟩ :=
      ArtinGaloisProofs.CasselmanShalikaMeasurability.decomp (w := x.v) D (cocharacterDiagonal D τ) (isDiag_diagonal _) (cocharacterDiagonal D (-ε + τ) * h * (cocharacterDiagonal D τ)⁻¹)
    have un : IsUpperUnitriangular₈ u.val := ⟨u₁, u₂⟩
    rw [eq, inv _ _ ml, uni _ _ un]
    by_cases an : Antitone ν; swap; · rw [off _ an, mul_zero]
    obtain rfl := eq_inv_mul_of_mul_eq (eq_mul_of_mul_inv_eq eq)
    replace p := bi (l := l⁻¹) p (one_mem _) (inv_mem ml)
    have A := (bd_iff D 0 (-τ + ε) (ν + τ) u).1 (by convert p.1 using 1; simp only [diagonalElt_add, diagonalElt_neg]; group)
    have B := (bd_iff D 1 (-τ + -ν) (-ε + τ) u⁻¹).1 (by convert p.2 using 1; simp only [diagonalElt_add, diagonalElt_neg]; group)
    simp only [Pi.add_apply, Pi.neg_apply] at A B
    have z (i) : ν i = 0 := by
      have := And.intro (A (.last _) (.last _)) (B 0 0)
      simp only [un.2, un.inv.2, norm_one, one_le_zpow_iff_right₀ (q1 x)] at this
      have := hε 0; have := hε (.last _); have := an i.zero_le; have := an i.le_last; have := a.zero_le; have := b.le_last; omega
    rw [show ν = 0 from funext z, diagonalElt_zero, one, psi_sd]; · simp
    rintro ⟨⟨i, j⟩, _⟩ (ij : i.val + 1 = j)
    have := hε i; have := hε j; have := z i; have := z j
    obtain l | rfl | l := lt_trichotomy i a
    · specialize B i j; rw [un.adj_inv ij, norm_neg] at B
      exact mono (triv i j ij) (by omega) _ B
    · obtain rfl : j = b := by omega
      exact mono big (by omega) _ (A i j)
    · exact mono (triv i j ij) (by omega) _ (A i j)
  have sum := hk (cocharacterDiagonal D ε) (cocharacterDiagonal D (-ε + τ)) (by
    rw [diagonalElt_add, mul_inv_cancel_right]
    exact off _ fun h => by have : -ε b ≤ -ε a := h (show a ≤ b by omega); have := hε a; have := hε b; omega)
  rw [hkLoc, finsum_mem_eq_finite_toFinset_sum _ (ArtinGaloisProofs.ClosedSpanOperatorsKey.orbit_finite _ _), Finset.sum_eq_zero_iff_of_nonneg] at sum
  · obtain ⟨l, eq⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO x.v _) (cocharacterDiagonal D ε)
    refine one_ne_zero (((inv 1 l l.2).trans one).symm.trans (.trans (congrArg W ?_) (sum _ ((Set.Finite.mem_toFinset _).2 (MulAction.mem_orbit_self _)))))
    rw [eq, add_comm (-ε), diagonalElt_add, diagonalElt_neg]; group
  intro c m
  obtain ⟨k, rfl⟩ := (Set.Finite.mem_toFinset _).1 m
  obtain ⟨l, eq⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO x.v _) (k.1 * cocharacterDiagonal D ε)
  exact pos _ ((congrArg P eq).mpr (bi p₀ k.2 l.2))

variable (m : Measure x.K) {ω : x.Kˣ →* ℂˣ}

def vol : ℂ := (m {a | ‖a‖ ≤ 1}).toReal
def orb (ω : x.Kˣ →* ℂˣ) (g h : x.G n) : ℂ := ∫ b : Tri n → x.K, sphericalIndicator ω (g.val⁻¹ * (uM b)⁻¹ * h.val) * conj (D.ψ (sd b) : ℂ) ∂.pi fun _ => m

theorem orb_right (u : ArtinGalois.EllipticWhittakerLocal.IsUnramifiedLocalCharacter ω) {g h k l : x.G (n + 1)} (a : k ∈ RamanujanSelberg.KO x.v _) (b : l ∈ RamanujanSelberg.KO x.v _) : orb D m ω (g * k) (h * l) = orb D m ω g h := by
  have ki {k : x.G (n + 1)} (a : k ∈ RamanujanSelberg.KO x.v _) := IsIntegralUnitMatrix₂.of_gl (h := k) fun i j => by simpa only [zpow_zero] using And.intro ((mem_maximalCompact_iff_bound.1 a).1 i j) ((mem_maximalCompact_iff_bound.1 a).2 i j)
  refine integral_congr_ae (.of_forall fun c => congrArg (· * _) (.trans (congrArg _ ?_)
    (sphericalIndicator_biinvariant n.succ_ne_zero u (ki a).2 (ki b).1 (ki a).1 (ki b).2 k.mul_inv l.mul_inv _)))
  simp only [Units.val_mul, Matrix.mul_inv_rev, coe_units_inv, mul_assoc]

variable [m.IsAddHaarMeasure]
local instance instBorelSpaceK_artinConjecture : BorelSpace x.K := ⟨rfl⟩

theorem vol_ne : vol m ≠ 0 := by
  rw [vol, show {a : x.K | ‖a‖ ≤ 1} = Metric.closedBall 0 1 by ext; simp]
  exact Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨(Metric.measure_closedBall_pos m 0 one_pos).ne', measure_closedBall_lt_top.ne⟩)

theorem orb_left {g h u v : x.G n} (a : IsUpperUnitriangular₈ u.val) (b : IsUpperUnitriangular₈ v.val) :
    orb D m ω (u * g) (v * h) = D.ψ (sd (co u.val)) * D.ψ⁻¹ (sd (co v.val)) * orb D m ω g h := by
  have ct (U V : Matrix (Fin n) (Fin n) x.K) : Continuous fun c : Tri n → x.K => co (U * uM c * V) := continuous_pi fun _ =>
    ((continuous_const.matrix_mul (continuous_matrix fun i j => by simp only [uM, of_apply]; split_ifs <;> fun_prop)).matrix_mul continuous_const).matrix_elem _ _
  have eq {U V} (a : IsUpperUnitriangular₈ U) (b : IsUpperUnitriangular₈ V) (c : Tri n → x.K) := ((a.mul (unipotent_uM c)).mul b).unipotentMatrix_coord
  let T : (Tri n → x.K) ≃ₜ (Tri n → x.K) := ⟨⟨fun c => co (v⁻¹.val * uM c * u.val), fun c => co (v.val * uM c * u⁻¹.val),
    fun c => by simp only [eq b.inv a]; simp [mul_assoc, coord_unipotentMatrix, -coe_units_inv], fun c => by simp only [eq b a.inv]; simp [mul_assoc, coord_unipotentMatrix, -coe_units_inv]⟩, ct _ _, ct _ _⟩
  have hT (c) : T c = co (v⁻¹.val * uM c * u.val) := rfl
  clear_value T
  have mp : MeasurePreserving T (.pi fun _ => m) (.pi fun _ => m) := by
    have := ArtinGaloisProofs.InertUnramifiedVector.shear m (fun p : Tri n => p.1.2.val - p.1.1) (fun c => c - T c) (by fun_prop) fun c d p e => by
      have := b.inv.lead a (A := uM c - uM d) p.2 fun i j l => sub_eq_zero.2 (by simp only [uM, of_apply]; split_ifs; exacts [rfl, e _ l, rfl])
      rw [mul_sub, sub_mul] at this
      replace : T c p - T d p = co (uM c) p - co (uM d) p := by rw [hT, hT]; exact this
      simp only [coord_unipotentMatrix, Pi.sub_apply] at this ⊢; linear_combination -this
    simpa using this
  rw [orb, orb, ← integral_const_mul]
  refine .trans (integral_congr_ae (.of_forall fun c => ?_)) (mp.integral_comp T.measurableEmbedding _)
  have s : -sd c = sd (co u.val) + -sd (co v.val) + -sd (T c) := by
    simp only [sd, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with e; swap; · simp
    rw [hT, ← congrFun (coord_unipotentMatrix c) p]; simp only [co]
    rw [(b.inv.mul (unipotent_uM c)).adj a e, b.inv.adj (unipotent_uM c) e, b.adj_inv e]; ring
  simp only [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, s, AddChar.map_add_eq_mul, Circle.coe_mul, AddChar.inv_apply, hT, eq b.inv a]
  simp only [Units.val_mul, Matrix.mul_inv_rev, mul_assoc]
  rw [← coe_units_inv v⁻¹, inv_inv]; ring

set_option maxHeartbeats 800000 in
theorem box_int {τ : Fin (n + 1) → ℤ} (cond : Cond D τ) (μ : Fin (n + 1) → ℤ) :
    ∫ b : Tri (n + 1) → x.K, (if ∀ p, ‖b p‖ ≤ (x.q : ℝ) ^ ((μ + τ) p.1.2 - (μ + τ) p.1.1) then conj (D.ψ (sd b) : ℂ) else 0) ∂(.pi fun _ => m) =
      if Antitone μ then vol m ^ Fintype.card (Tri (n + 1)) * (x.q : ℂ) ^ (ht μ + ht τ) else 0 := by
  have q := one_pos.trans (q1 x)
  split_ifs with an
  · rw [integral_congr_ae (g := (Set.univ.pi fun p : Tri (n + 1) => {a : x.K | ‖a‖ ≤ (x.q : ℝ) ^ ((μ + τ) p.1.2 - (μ + τ) p.1.1)}).indicator fun _ => 1),
      integral_indicator_const _ (.univ_pi fun _ => measurableSet_norm_le _), Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
    · have ball (k : ℤ) : (m {a | ‖a‖ ≤ (x.q : ℝ) ^ k}).toReal = (x.q : ℝ) ^ (k : ℝ) * (m {a | ‖a‖ ≤ 1}).toReal := by
        rw [Real.rpow_intCast]; exact (congrArg _ (hball (v := x.v) m k)).trans (ENNReal.toReal_ofReal_mul _ _ (zpow_pos q k).le)
      simp only [ball]
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos q, ← Int.cast_sum, Real.rpow_intCast]
      simp only [Pi.add_apply, add_sub_add_comm, Finset.sum_add_distrib]
      rw [Complex.real_smul, mul_one, Finset.prod_const, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_zpow]; exact mul_comm _ _
    refine .of_forall fun b => ?_
    simp only [Set.indicator_apply, Set.mem_univ_pi, Set.mem_setOf_eq]
    split_ifs with h; swap; · rfl
    rw [psi_sd D fun p e => (cond _ _ e _).2 (by have := an p.2.le; simp only [Pi.add_apply]; omega) _ (h p)]; simp
  obtain ⟨i, lt⟩ := not_forall.1 (mt Fin.antitone_iff_succ_le.2 an)
  obtain ⟨c, hc, ne⟩ : ∃ c : Tri (n + 1) → x.K, (∀ p, ‖c p‖ ≤ (x.q : ℝ) ^ ((μ + τ) p.1.2 - (μ + τ) p.1.1)) ∧ D.ψ (sd c) ≠ 1 := by
    obtain ⟨y, hy, ne⟩ := not_forall₂.1 (mt (cond i.castSucc i.succ rfl ((μ + τ) i.succ - (μ + τ) i.castSucc)).1 (by simp only [Pi.add_apply]; omega))
    refine ⟨Pi.single ⟨(i.castSucc, i.succ), Fin.castSucc_lt_succ⟩ y, fun p => ?_, by rwa [sd_single (by rfl)]⟩
    rw [Pi.single_apply]; split_ifs with e
    · subst e; exact hy
    · rw [norm_zero]; positivity
  refine eq_zero_of_mul_eq_self_left (b := conj (D.ψ (sd c) : ℂ)) (fun e => ne (Circle.ext (by simpa using congrArg conj e))) ?_
  rw [← integral_const_mul]
  refine .trans (integral_congr_ae (.of_forall fun b => ?_)) (integral_add_left_eq_self _ c)
  have s : sd (c + b) = sd c + sd b := by simp only [sd, Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]
  simp only [mul_ite, mul_zero, s, AddChar.map_add_eq_mul, Circle.coe_mul, map_mul]
  exact if_congr (forall_congr' fun p => ⟨ult _ _ (hc p), fun h => by simpa using ult _ _ ((norm_neg _).trans_le (hc p)) h⟩) rfl rfl

theorem orb_diagonalElt (u : ArtinGalois.EllipticWhittakerLocal.IsUnramifiedLocalCharacter ω) {τ : Fin (n + 1) → ℤ} (cond : Cond D τ) (μ ν) : orb D m ω (cocharacterDiagonal D (μ + τ)) (cocharacterDiagonal D (ν + τ)) =
    if Antitone μ ∧ ∃ c, ∀ i, μ i = ν i + c then (ω D.ϖ : ℂ) ^ (ν 0 - μ 0) * (vol m ^ Fintype.card (Tri (n + 1)) * (x.q : ℂ) ^ (ht μ + ht τ)) else 0 := by
  have e := inv_mul_inv_unitriangular_mul_eq_inv D (μ + τ) (ν + τ) (cocharacterDiagonal D _) (cocharacterDiagonal D _) rfl rfl
  have sh (c) : (∀ i, (μ + τ) i = (ν + τ) i + c) ↔ ∀ i, μ i = ν i + c := forall_congr' fun i => by simp only [Pi.add_apply]; omega
  simp only [orb, (e _).1]
  by_cases h : ∃ c, ∀ i, μ i = ν i + c; swap
  · simp [h, fun b => phi_none D n.succ_ne_zero u (mt (exists_congr sh).1 h) b (e b).2]
  simp only [h, and_true]
  obtain ⟨c, h⟩ := h
  rw [← mul_ite_zero, ← box_int D m cond, ← integral_const_mul, show ν 0 - μ 0 = -c by simp [h]]
  simp only [fun b => phi_const D n.succ_ne_zero u ((sh c).2 h) b (e b).2, mul_ite, ite_mul, mul_zero, zero_mul]

end ArtinSoluble.X.Fr.Out.WhittakerMean
