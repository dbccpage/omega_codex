import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.TwistedProducts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.SimpleRootEquation
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.LocalBasis
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.AlgebraicIntegerSize
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.PeriodGrowth
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.Splitting
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.ValueHomomorphism

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms.LU MvPolynomial
def renameInlHom (k V W : Type) [CommSemiring k] : MvPolynomial V k →+* MvPolynomial (V ⊕ W) k := eval₂Hom C fun i => X (.inl i)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ ν μ : ExponentialSizeIndexSets c.b}
namespace Cx
theorem jetSubring_eq_towerFunctionSubring {N} {X : Tow Φ K N} : TowerJetSubring X = TowerFunctionSubring X := rfl
theorem st (c : Cx A Φ K l k δ Ax) : Std Φ K l := ⟨c.std.2.1, c.std.2.2.1, inferInstance⟩
variable (c) {z : Φ.T} {w : ℕ → Ax → PS n K}
theorem ex_sd (V : Type) [Fintype V] [DecidableEq V] {m : ℕ → ℕ} {i : ℕ} (h : ∀ᶠ j in c.UU, 1 ≤ m j ∧ m j ≤ c.Q j ^ i) : ∃ e : BoxSides c.b V, Side e fun _ => m :=
  ⟨⟨fun j _ => max 1 (m j), fun _ _ => lt_max_of_lt_left one_pos, card V * (i * 2), by
    filter_upwards [h, c.eventually_logScale_le₂, c.H₀_ge, c.τ_pos] with j a p q r
    have e : Real.log (m j) ≤ i * c.lg j := (Real.log_le_log (Nat.cast_pos.2 a.1) (Nat.cast_le.2 a.2)).trans_eq (by rw [Nat.cast_pow, Real.log_pow]; rfl)
    have r : (1 : ℝ) ≤ c.τ j := Nat.one_le_cast.2 r
    simp only [max_eq_right a.1, card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Nat.cast_pow, Real.log_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_left (by nlinarith) i.cast_nonneg)) (Nat.cast_nonneg _)⟩, h.mono fun _ a _ => max_eq_right a.1⟩
theorem ex_good : ∃ e, c.cov.Good e := let ⟨e, h⟩ := c.ex_sd c.V (m := (c.τ · ^ 3)) (i := 1) ((c.τ_pos.and (c.τ_Q 3 1)).mono fun _ a => ⟨pow_pos a.1 _, by have := a.2; simp only [pow_one] at this ⊢; omega⟩)
  ⟨e, c.good e (h.mono fun _ a _ => (a _).ge)⟩
def yK (j : ℕ) : MvPolynomial c.V K →+* c.cov.S j := c.cov.y j
theorem iso_X (j u) : c.iso j (.X u) = c.yK j (.X (.inr u)) := (c.iso_eq j).1 u
def rn : MvPolynomial (Fin n) K →+* MvPolynomial c.V K := renameInlHom K _ _
@[simp] theorem rn_C (r) : c.rn (C r) = C r := eval₂Hom_C _ _ _
@[simp] theorem rn_X (i) : c.rn (.X i) = .X (.inl i) := eval₂Hom_X' _ _ _
def inS (j : ℕ) : (c.X j).S →+* TowerFunctionSubring (c.X j) := Subring.inclusion fun _ h => Subring.subset_closure (.inl h)
def embedIntoCoverHom (j : ℕ) : (c.X j).S →+* c.cov.S j := (c.iso j).toRingHom.comp (C.comp (c.inS j))
theorem embedIntoCoverHom_eq_iso_C (j f) : c.embedIntoCoverHom j f = c.iso j (C (c.inS j f)) := rfl
theorem em_eq (j) (f : (c.X j).S) : c.em j f = c.embedIntoCoverHom j f := dif_pos (c.inS j f).2
def cK (j : ℕ) : K →+* TowerFunctionSubring (c.X j) := ((cst Φ).comp (algebraMap K ℂ)).codRestrict _ fun r => Subring.subset_closure (.inr ⟨r, rfl⟩)
theorem constFunction_val (j r τ) : (c.cK j r).1 τ = algebraMap K ℂ r := rfl
@[simp] theorem inclusion_val_eq (j f) : (c.inS j f).1 = f.1 := rfl
theorem iso_C (j r) : c.iso j (C (c.cK j r)) = c.yK j (C r) := ((c.iso_eq j).2 _).2.1 r rfl
theorem iso_y (j i) : c.embedIntoCoverHom j ((c.X j).y i) = c.yK j (.X (.inl i)) := ((c.iso_eq j).2 _).1 i rfl
theorem ex_pol' (j) (q : MvPolynomial (Fin n) K) : ∃ f : TowerFunctionSubring (c.X j), (∀ τ : Φ.T, f.1 τ = aeval (Φ.y τ) q) ∧ c.iso j (C f) = c.yK j (c.rn q) := by
  induction q using MvPolynomial.induction_on with
  | C r => exact ⟨c.cK j r, fun _ => by rw [aeval_C]; rfl, by rw [rn_C, iso_C]⟩
  | add _ _ a a' =>
    obtain ⟨⟨f, a, b⟩, f', a', b'⟩ := And.intro a a'
    exact ⟨f + f', fun τ => by rw [map_add, ← a, ← a']; rfl, by rw [map_add, map_add, b, b', map_add, map_add]⟩
  | mul_X _ i a =>
    obtain ⟨f, a, b⟩ := a
    exact ⟨f * c.inS j ((c.X j).y i), fun τ => by rw [map_mul, ← a, aeval_X]; rfl, by
      rw [map_mul, map_mul, b, map_mul, map_mul, rn_X, ← iso_y]; rfl⟩
theorem ex_pol (j) (q : MvPolynomial (Fin n) K) : ∃ f : TowerFunctionSubring (c.X j), ∀ τ : Φ.T, f.1 τ = aeval (Φ.y τ) q :=
  (c.ex_pol' j q).elim fun f h => ⟨f, h.1⟩
theorem iso_pol (j) {f : TowerFunctionSubring (c.X j)} {q : MvPolynomial (Fin n) K} (h : ∀ τ : Φ.T, f.1 τ = aeval (Φ.y τ) q) : c.iso j (C f) = c.yK j (c.rn q) := by
  obtain ⟨f', a, b⟩ := c.ex_pol' j q
  obtain rfl : f = f' := by ext τ; rw [h, a]
  exact b
theorem sk_eq (j) (f : TowerFunctionSubring (c.X j)) : ∃ r f', c.iso j (C f) = c.yK j (C r) * c.embedIntoCoverHom j f' := by
  obtain ⟨m, p, a⟩ := exists_nat_mul_mem_towerRing c.st (c.X j) (jetSubring_eq_towerFunctionSubring.ge f.2)
  have e : f = c.cK j (m : K)⁻¹ * c.inS j ⟨_, a⟩ := Subtype.ext (funext fun τ => by
    rw [Subring.coe_mul, Pi.mul_apply, constFunction_val, inclusion_val_eq, map_inv₀, map_natCast]
    exact (inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 p) _).symm)
  refine ⟨(m : K)⁻¹, ⟨_, a⟩, (congrArg (fun f => c.iso j (C f)) e).trans ?_⟩
  rw [← iso_C, embedIntoCoverHom_eq_iso_C, ← (c.iso j).map_mul, ← C_mul]
theorem hom_ext {j} {R : Type} [Ring R] {φ ψ : c.cov.S j →+* R} (h : ∀ f, φ (c.embedIntoCoverHom j f) = ψ (c.embedIntoCoverHom j f)) (h' : ∀ r, φ (c.yK j (C r)) = ψ (c.yK j (C r)))
    (h'' : ∀ u, φ (c.yK j (.X (.inr u))) = ψ (c.yK j (.X (.inr u)))) : φ = ψ := by
  refine RingHom.ext fun f => ?_
  obtain ⟨f, rfl⟩ := (c.iso j).surjective f
  induction f using MvPolynomial.induction_on with
  | C f => obtain ⟨r, f', e⟩ := c.sk_eq j f; rw [e, φ.map_mul, ψ.map_mul, h, h']
  | add _ _ a a' => rw [(c.iso j).map_add, φ.map_add, ψ.map_add, a, a']
  | mul_X _ u a => rw [(c.iso j).map_mul, φ.map_mul, ψ.map_mul, a, iso_X, h'']
variable {c}
theorem tame_at (hz : z ∈ c.Z) (j) {φ} (o : LiesOverAndFixes (c.X j) z φ) : (c.fr j).Tame (c.X j) φ := (c.nice j).2.2 φ ⟨z, hz, o.1⟩ o.2
theorem isUnit_branchMatrix_and_growth (hz : z ∈ c.Z) : ∃ C : ℕ, ∀ j W (H : ℝ), Real.exp (C * (c.ν j ^ 2 + c.ν j * Nat.log 2 (W + 2))) ≤ H → IsUnit (c.SheetFrameMatrix z j) ∧
    ∀ σ a, JGr H W (c.SheetFrameMatrix z j σ a) ∧ JGr ((2 ^ (n + 2) * (card (c.Gx.ι j) + 1) * H) ^ 4) W ((c.SheetFrameMatrix z j)⁻¹ σ a) := by
  obtain ⟨C, h⟩ := nice_gr c.st z
  refine ⟨(C + 1) * c.C₀, fun j W H l => ?_⟩
  obtain ⟨φ, o, e⟩ := exists_liesOverAndFixes_eq_eval c.st (c.X j) z
  obtain ⟨-, M, m, b⟩ := tame_at hz j o
  have p : (0 : ℝ) ≤ c.C₀ * c.ν j ^ 2 ∧ (0 : ℝ) ≤ c.C₀ * c.ν j * Nat.log 2 (W + 2) := ⟨by positivity, by positivity⟩
  have g := fun σ a => (h _ _ _ _ W _ (c.eG j σ) ((c.fr j).nice.1 (c.eG j a))).mono ((Real.exp_le_exp.2 (by push_cast; linarith [p.1, p.2])).trans l)
  have := isUnit_and_jetGrowth_inv (c.SheetFrameMatrix z j) (M.submatrix (c.eG j) (c.eG j)) W ((Real.one_le_exp (by positivity)).trans l) (by
    have : (c.SheetFrameMatrix z j).map MvPowerSeries.constantCoeff = (of fun (σ : (c.X j).G) a => φ (σ.1 ((c.fr j).b a))).submatrix (c.eG j) (c.eG j) :=
      Matrix.ext fun σ a => (ser_const c.std.2.1 z _).trans (e _).symm
    rw [this, submatrix_mul_equiv, m]; convert submatrix_one_equiv (c.eG j)) (fun _ _ => (b _ _).trans (le_trans ?_ l)) g
  · exact ⟨this.1, fun σ a => ⟨g σ a, this.2 σ a⟩⟩
  · refine (pow_le_pow_left₀ two_pos.le (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; nlinarith [p.1, p.2, C.cast_nonneg (α := ℝ)]
abbrev rawAuxFunction (Φ : Raw K₀ n g) : BaseFunction Φ := fun τ => Φ.a τ
theorem rawAuxFunction_mem_regular : rawAuxFunction Φ ∈ RegK Φ K := Subring.subset_closure (.inr (.inl rfl))
structure JetsOnAllBranches (c : Cx A Φ K l k δ Ax) (z : Φ.T) (w : ℕ → Ax → PS n K) extends JD c z w where
  y₀ : Fin n → K
  y_eq : ∀ j i, ev j (.X (.inl i)) = .C (y₀ i) + .X i
  a₀ : PS n K
  a_eq : ∀ i : ℕ, toC (a₀ ^ i) = Φ.ser z (ext Φ (rawAuxFunction Φ ^ i))
  M : ∀ j, c.cov.S j →+* Matrix (c.β.ι j) (c.β.ι j) (PS n K)
  u : ∀ j, c.β.ι j → PS n K
  s : ∀ j, Matrix (c.Gx.ι j) (c.β.ι j) (PS n K)
  s' : ∀ j, Matrix (c.β.ι j) (c.Gx.ι j) (PS n K)
  s_eq : ∀ j i x, s j i x = if i = (c.eG j).symm (c.eβ j x).1 then a₀ ^ ((c.eβ j x).2 : ℕ) else 0
  M_y : ∀ j p, M j (c.cov.y j p) = ev j p • 1
  M_u : ∀ j x, M j (c.cov.fr j x) *ᵥ u j = Pi.single x 1
  ss : ∀ j, s j * s' j = 1 ∧ ∀ f, s j * M j f = Λ j f * s j ∧ s' j * Λ j f = M j f * s' j
theorem toC_inj : Function.Injective (toC (n := n) (K := K)) := fun _ _ h => MvPowerSeries.ext fun β => Subtype.ext (congrArg (MvPowerSeries.coeff β) h)
theorem unit_of {F : PS n K} (h : MvPowerSeries.constantCoeff (toC F) ≠ 0) : IsUnit F :=
  MvPowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit fun e => h (by rw [MvPowerSeries.constantCoeff_map, e, map_zero]))
theorem exists_ringHom_powerSeries_on_sheet (z j σ) : ∃ T : TowerFunctionSubring (c.X j) →+* PS n ℂ, (∀ f, T (c.inS j f) = sr z σ f) ∧ ∀ r, T (c.cK j r) = .C (r : ℂ) :=
  let ⟨T, a, b⟩ := exists_conjugate_series_hom c.st (c.X j) z (c.eG j σ); ⟨T, fun f => a f _ rfl, fun r => b r _ rfl⟩
theorem nonempty_jetsOnAllBranches (hz : z ∈ c.Z) (w) : Nonempty (JetsOnAllBranches c z w) := by
  have hK := c.Z_finite_nonempty_le.2.2 z hz
  let y₀ : Fin n → K := fun i => ⟨Φ.y z i, hK (le_sup_right (a := K₀) (IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)))⟩
  let ev : ℕ → MvPolynomial c.V K →ₐ[K] PS n K := fun j => aeval (Sum.elim (fun i => .C (y₀ i) + .X i) (w j))
  choose T₀ T₁ T₂ using exists_ringHom_powerSeries_on_sheet (c := c) z
  let T : ∀ j, c.Gx.ι j → c.cov.S j →+* PS n ℂ := fun j σ => (eval₂Hom (T₀ j σ) fun u => toC (w j u)).comp (c.iso j).symm.toRingHom
  have TC : ∀ j σ f, T j σ (c.iso j (C f)) = T₀ j σ f := fun j σ f =>
    (congrArg (eval₂Hom (T₀ j σ) fun u => toC (w j u)) ((c.iso j).symm_apply_apply _)).trans (eval₂Hom_C _ _ _)
  have TX : ∀ j σ u, T j σ (c.iso j (.X u)) = toC (w j u) := fun j σ u =>
    (congrArg (eval₂Hom (T₀ j σ) fun u => toC (w j u)) ((c.iso j).symm_apply_apply _)).trans (eval₂Hom_X' _ _ _)
  have e₀ : ∀ j i, ev j (.X (.inl i)) = .C (y₀ i) + .X i := fun j i => aeval_X _ _
  have e₂ : ∀ j u, ev j (.X (.inr u)) = w j u := fun j i => aeval_X _ _
  have e₃ : ∀ j r, toC (ev j (C r)) = .C (r : ℂ) := fun j r => (congrArg toC ((ev j).commutes r)).trans (MvPowerSeries.map_C _ _)
  have Te : ∀ j σ f, T j σ (c.embedIntoCoverHom j f) = sr z σ f := fun j σ f => (TC j σ _).trans (T₁ j σ f)
  have Tr : ∀ j σ f (h : f ∈ RegK Φ K), T j σ (c.embedIntoCoverHom j ⟨f, (c.X j).le h⟩) = Φ.ser z (ext Φ f) := fun j σ f h => by
    rw [Te, sr, ((c.X j).fixed _).2 h _ (c.eG j σ).2]
  have e₁ : ∀ j i, toC (ev j (.X (.inl i))) = .C (Φ.y z i) + .X i := fun j i => by rw [e₀, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]; rfl
  have Ty : ∀ j σ p, T j σ (c.yK j p) = toC (ev j p) := fun j σ => RingHom.congr_fun (f := (T j σ).comp (c.yK j)) (g := toC.comp (ev j).toRingHom)
    (ringHom_ext (fun r => by
      rw [RingHom.comp_apply, ← c.iso_C, TC, T₂]; exact (e₃ j r).symm) fun v => Sum.rec (motive := fun v => (T j σ).comp (c.yK j) (.X v) = toC (ev j (.X v))) (fun i => by
      rw [RingHom.comp_apply, ← c.iso_y]; exact ((Tr j σ (yy Φ i) (Subring.subset_closure (.inl (coordinate_mem_polynomialFunctions i)))).trans (chartSeries_coordinate c.std.2.1 i z)).trans (e₁ j i).symm) (fun u => by
      rw [RingHom.comp_apply, ← c.iso_X, TX, e₂]) v)
  let κ := (MvPowerSeries.constantCoeff (σ := Fin n) (R := ℂ)).comp (toC (K := K))
  have cc : ∀ j, (κ.comp (ev j).toRingHom).comp c.rn = (aeval (Φ.y z)).toRingHom := fun j =>
    ringHom_ext (fun r => by rw [RingHom.comp_apply, rn_C]; exact (congrArg MvPowerSeries.constantCoeff (e₃ j r)).trans (by simp)) fun i => by
      rw [RingHom.comp_apply, rn_X]; exact (congrArg MvPowerSeries.constantCoeff (e₁ j i)).trans (by simp)
  have un : ∀ j q, aeval (Φ.y z) q ≠ 0 → IsUnit (ev j (c.rn q)) := fun j q h => unit_of fun e => h ((RingHom.congr_fun (cc j) q).symm.trans e)
  obtain ⟨qb, hb⟩ := MumfordTateTateForms.LU.bd_pol c.st
  have mb : bd Φ ∈ RegK Φ K := Subring.subset_closure (.inl (denominator_mem_polynomialSubring c.st))
  obtain ⟨a₀, ha⟩ := ser_K c.st z hK rawAuxFunction_mem_regular
  obtain ⟨𝒜, h𝒜⟩ := MumfordTateTateForms.LU.a_eq c.st
  obtain ⟨C₁, C₂, hbase⟩ := c.base
  obtain ⟨e₄, gd⟩ := c.ex_good
  obtain ⟨Cb, gr⟩ := isUnit_branchMatrix_and_growth hz
  let N := fun j => c.C₀ * c.ν j ^ 2 + c.C₀
  let a := fun j => (⟨_, (c.X j).le rawAuxFunction_mem_regular⟩ : (c.X j).S)
  let d := fun j => (⟨_, (c.X j).le mb⟩ : (c.X j).S)
  have fe : ∀ j x, c.cov.fr j x = c.embedIntoCoverHom j (d j ^ N j * (c.fr j).b (c.eβ j x).1 * a j ^ ((c.eβ j x).2 : ℕ)) := fun j x => (((c.iso_eq j).2 _).2.2 x rfl).symm
  have loc : ∀ j f, ∃ q, IsUnit ((ev j).toRingHom q) ∧ ∃ p : c.β.ι j → _, c.yK j q * f = ∑ i, c.yK j (p i) * c.cov.fr j i := fun j f => by
    obtain ⟨f, rfl⟩ := (c.iso j).surjective f
    induction f using MvPolynomial.induction_on with
    | C f =>
      obtain ⟨q, q0, p, e⟩ := exists_local_basis_expansion c.st (c.X j) (c.fr j) z hK (fun φ o => by simpa using ((tame_at hz j o).1 1).2) (fun s f a b => (hbase j s f a b).imp fun _ h => h.1) (N j) (jetSubring_eq_towerFunctionSubring.ge f.2)
      choose π hπ using c.ex_pol j
      refine ⟨_, un j q q0, fun x => c.rn (p (c.eβ j x)), ?_⟩
      simp only [← c.iso_pol j (hπ _), fe, embedIntoCoverHom_eq_iso_C, ← map_mul, ← map_sum]
      refine congrArg (c.iso j <| C ·) (Subtype.ext (funext fun τ => ?_))
      simpa [hπ, a, d] using (e τ).trans ((c.eβ j).sum_comp _).symm
    | add f f' h h' =>
      obtain ⟨q, u, p, e⟩ := h
      obtain ⟨q', u', p', e'⟩ := h'
      refine ⟨q * q', map_mul (ev j).toRingHom q q' ▸ u.mul u', fun x => q' * p x + q * p' x, ?_⟩
      simp only [map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← e, ← e']; ring
    | mul_X f v h =>
      obtain ⟨q, u, p, e⟩ := h
      refine ⟨q, u, fun x => .X (.inr v) * p x, ?_⟩
      simp only [map_mul, mul_assoc, ← Finset.mul_sum, ← e, c.iso_X]; ring
  have ub : ∀ j, IsUnit (toC (ev j (c.rn qb)) ^ N j) := fun j => ((un j qb (hb z ▸ bd_ne c.std.2.1 z)).map toC).pow _
  have uB := fun j => (gr j 0 _ le_rfl).1
  choose M u Λ s' h₁ h₂ h₃ h₄ h₅ using fun j => exists_conjugate_diagonalizable_representation (c.yK j) (ev j).toRingHom (c.cov.fr j) (gd.2 j).2.2.2.1 (loc j)
    ((c.eβ j).trans ((c.eG j).symm.prodCongr (.refl _))) toC toC_inj (T j) (Ty j) (c.embedIntoCoverHom j (a j)) a₀ (fun σ => (Tr j σ _ rawAuxFunction_mem_regular).trans ha.symm)
    (fun i => c.embedIntoCoverHom j (d j ^ N j * (c.fr j).b (c.eG j i))) (fun x => by simp [fe]) ((ub j).unit • c.SheetFrameMatrix z j) (fun σ i => by
      rw [map_mul, map_mul, map_pow, map_pow, Te j σ (Tow.Frame.b ..), show c.embedIntoCoverHom j (d j) = _ from c.iso_pol j hb, Ty]; rfl) ((uB j).smul _)
    (𝒜.map c.rn) (by
      choose π hπ using c.ex_pol j
      rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
      change ∑ i ∈ _, c.yK j (c.rn _) * c.iso j (C _) ^ i = 0
      simp only [← c.iso_pol j (hπ _), ← map_pow, ← map_mul, ← map_sum]
      rw [← map_zero (c.iso j), ← C_0]
      refine congrArg (c.iso j <| C ·) (Subtype.ext (funext fun τ => ?_))
      simpa [hπ, a, Polynomial.eval₂_eq_sum_range] using (h𝒜 τ).1) (unit_of fun e => (h𝒜 z).2 (by
      change κ _ = 0 at e
      rwa [Polynomial.derivative_map, Polynomial.hom_eval₂, Polynomial.eval₂_map, cc, show κ a₀ = Φ.a z from (congrArg MvPowerSeries.constantCoeff ha).trans (ser_const c.std.2.1 z _)] at e)) _ fun _ _ => rfl
  exact ⟨{ Λ := Λ, T := T, ev := ev, ev_eq := fun j => ⟨e₂ j, e₁ j⟩, Λ_y := h₃, T_y := Ty, T_em := fun j σ f => c.em_eq j f ▸ Te j σ f
           sheet := fun j f => smul_left_cancel (ub j).unit ((Matrix.smul_mul ..).symm.trans ((h₅ j f).2.2.trans (Matrix.mul_smul ..)))
           unit := uB, y₀ := y₀, y_eq := e₀, a₀ := a₀, M := M, u := u, s := _, s' := s', s_eq := fun _ _ _ => rfl
           a_eq := fun i => by rw [map_pow, ha, ← Tr 0 (Classical.arbitrary _) _ rawAuxFunction_mem_regular, ← Tr 0 (Classical.arbitrary _) _ (pow_mem rawAuxFunction_mem_regular i), ← map_pow, ← map_pow]; rfl
           M_y := h₁, M_u := h₂, ss := fun j => ⟨h₄ j, fun f => ⟨(h₅ j f).1, (h₅ j f).2.1⟩⟩ }⟩
end Cx

end TranscendenceDegreeOne.E
