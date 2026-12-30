import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.DegreeOnePoint.ImageStatement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.NearModulesEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsOnBranches
import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw MumfordTateTateForms.LU Rc Cx Cx.Pt
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
theorem free_mono {x : ℂ_[p]} {s s' ρ : ℕ} (h : Free x s ρ) (l : s' ≤ s) : Free x s' ρ :=
  fun P a b d => h P a (b.trans l) fun i => (d i).trans (pow_le_pow_right₀ one_le_two l)
theorem free_tr {x : ℂ_[p]} (h : ∀ s, ∃ ρ, Free x s ρ) : Transcendental ℚ x := fun a => by
  obtain ⟨P, z, e⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 a
  obtain ⟨ρ, f⟩ := h (P.natDegree + ∑ i ∈ P.support, (P.coeff i).natAbs)
  have := f P z (Nat.le_add_right _ _) fun i => by
    by_cases m : i ∈ P.support
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast ((Finset.single_le_sum (f := fun i => (P.coeff i).natAbs) (fun _ _ => Nat.zero_le _) m).trans (Nat.le_add_left _ _)).trans Nat.lt_two_pow_self.le
    · simp [Polynomial.notMem_support_iff.1 m]
  rw [e, norm_zero] at this
  exact this.not_gt (inv_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _))
theorem num_a {C B τ H t g : ℕ} (a : 3 * C * (B * B + 1) < τ) (h : τ ^ 4 ≤ H) (b : t + g ≤ B * τ) : C * (H / τ + 1 + (t + g) * (H / τ ^ 4) * g) ≤ H := by
  have a₁ := Nat.div_mul_le_self H τ
  have a₂ : τ ^ 2 * (H / τ ^ 4) ≤ H / τ := (Nat.le_div_iff_mul_le (by omega)).2 (le_trans (by
    rw [mul_right_comm, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (i := 3) (by omega) (by omega))) (Nat.div_mul_le_self H (τ ^ 4)))
  have a₃ : 1 ≤ H / τ := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [one_mul]; exact (Nat.le_self_pow (by omega) τ).trans h)
  have a₄ : (t + g) * (H / τ ^ 4) * g ≤ B * B * (H / τ) := calc
    _ ≤ B * τ * (H / τ ^ 4) * (B * τ) := by gcongr; omega
    _ = B * B * (τ ^ 2 * (H / τ ^ 4)) := by ring
    _ ≤ _ := by gcongr
  calc _ ≤ C * (3 * (B * B + 1) * (H / τ)) := by gcongr; nlinarith
    _ = H / τ * (3 * C * (B * B + 1)) := by ring
    _ ≤ H / τ * τ := by gcongr
    _ ≤ H := a₁
theorem num_b {B τ H s : ℕ} (a : B < τ) (h : τ ^ 4 ≤ H) (b : s ≤ B * τ ^ 2) : s ≤ H / τ := (Nat.le_div_iff_mul_le (by omega)).2 (calc
  _ ≤ τ * τ ^ 2 * τ := by gcongr; exact b.trans (by gcongr)
  _ = τ ^ 4 := by ring
  _ ≤ H := h)
theorem pow_mul_mem_integers_iff {κ : IntermediateField ℚ_[p] ℂ_[p]} {x : ℂ_[p]} {η : ℕ} : (p : ℂ_[p]) ^ η * x ∈ PadicFieldIntegerSubring κ ↔ x ∈ κ ∧ ‖x‖ ≤ p ^ η := by
  have z : (0 : ℝ) < p ^ η := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have e : ‖(p : ℂ_[p]) ^ η‖ = ((p : ℝ) ^ η)⁻¹ := by
    rw [norm_pow, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p, inv_pow]
  have m : (p : ℂ_[p]) ^ η ∈ κ := pow_mem (natCast_mem κ p) η
  rw [mem_admissible_iff, PadicSubfieldElementCondition, norm_mul, e, inv_mul_le_iff₀ z, mul_one]
  exact and_congr_left' ⟨fun h => by simpa [(Fact.out : p.Prime).ne_zero] using mul_mem (inv_mem m) h, mul_mem m⟩
theorem Cx.scale_pow_le_two_pow_eventually (c : Cx A Φ K l k δ Ax) (i : ℕ) : ∀ᶠ j in c.UU, c.Q j ^ i ≤ 2 ^ (4 * i * c.τ j) := (c.two_pow.and c.τ_pos).mono fun j a => by
  rw [mul_right_comm, pow_mul]
  exact Nat.pow_le_pow_left (a.1.2.trans ((Nat.pow_le_pow_left (by norm_num : 3 ≤ 2 ^ 2) _).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)))) _
theorem Cx.level_le_two_pow_eventually (c : Cx A Φ K l k δ Ax) : ∀ᶠ j in c.UU, l ^ c.ν j ≤ 2 ^ (4 * (3 * c.lam) * c.τ j) ∧ c.ν j ≤ 4 * (3 * c.lam) * c.τ j := (c.ν_eq.and (c.scale_pow_le_two_pow_eventually _)).mono fun _ a =>
  ⟨a.1.2.1.trans a.2, (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_left c.std.1.two_le _).trans (a.1.2.1.trans a.2))⟩
def bS' (c : Cx A Φ K l k δ Ax) (j : ℕ) : (c.X j).S := ⟨_, (c.X j).le (pol_le (bd_mem c.st))⟩
def aS' (c : Cx A Φ K l k δ Ax) (j : ℕ) : (c.X j).S := ⟨_, (c.X j).le rawAuxFunction_mem_regular⟩
def fS' (c : Cx A Φ K l k δ Ax) (j : ℕ) (y : (c.X j).G) : (c.X j).S := bS' c j ^ (c.C₀ * c.ν j ^ 2 + c.C₀) * (c.fr j).b y
theorem eventually_nice_and_card_le_two_pow (c : Cx A Φ K l k δ Ax) : ∃ B, ∀ᶠ j in c.UU, (∀ y, (c.X j).Nice (B * c.τ j) (B * c.τ j ^ 2) (fS' c j y)) ∧ c.C₀ * c.ν j ^ 2 ≤ B * c.τ j ^ 2 ∧
    card (c.X j).G ≤ 2 ^ (B * c.τ j ^ 2) := by
  obtain ⟨s, h⟩ := nice_reg c.st (pol_le (bd_mem c.st))
  refine ⟨(s + 1) * (c.C₀ + 2) * (4 * (3 * c.lam) + 2) ^ 2, (c.level_le_two_pow_eventually.and c.τ_pos).mono fun j hj => ?_⟩
  obtain ⟨⟨a, a'⟩, z⟩ := hj
  generalize 4 * (3 * c.lam) = u at *
  have b : c.ν j + 2 ≤ (u + 2) * c.τ j := by nlinarith
  have b' := Nat.pow_le_pow_left b 2
  have b₁ : (s + 1) * (c.C₀ + 2) * (c.ν j + 2) ^ 2 ≤ (s + 1) * (c.C₀ + 2) * (u + 2) ^ 2 * c.τ j ^ 2 := by rw [mul_assoc _ (_ ^ 2), ← mul_pow]; gcongr
  have b₂ : (s + 1) * (c.C₀ + 2) * (c.ν j + 2) ≤ (s + 1) * (c.C₀ + 2) * (u + 2) ^ 2 * c.τ j := by
    rw [mul_assoc _ (_ ^ 2)]; gcongr; exact b.trans (by gcongr; exact Nat.le_self_pow two_ne_zero _)
  refine ⟨fun y => ?_, le_trans (by ring_nf; omega) b₁, (c.nice j).2.1.trans ?_⟩
  · have d := Tow.Nice.prod c.st (Finset.range (c.C₀ * c.ν j ^ 2 + c.C₀)) (fun _ => s) (fun _ => bS' c j) s (c.C₀ + 2 * c.ν j) (fun _ _ => h _ _) (by
      rw [Finset.card_range, pow_add, pow_mul', ← mul_add_one]
      exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_lt_pow_left Nat.lt_two_pow_self two_ne_zero))
    rw [Finset.prod_const, Finset.sum_const, Finset.card_range, smul_eq_mul] at d
    refine (derivSizeBound_mul _ c.st (T := s + (c.C₀ + 2 * c.ν j) + c.C₀ * c.ν j) (d.mono c.st (by omega) le_rfl) (((c.fr j).nice.1 y).mono c.st (by omega) le_rfl)).mono c.st
      (le_trans ?_ b₂) (le_trans ?_ b₁) <;> ring_nf <;> omega
  · rw [pow_mul', ← ge_iff_le]
    refine le_trans (Nat.pow_le_pow_left a _) ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right two_pos ?_
    calc _ = 1 * c.C₀ * u * c.τ j := by ring
      _ ≤ _ := by gcongr <;> nlinarith
theorem exists_left_inverse_conjugate_matrix_norm_le {j} (φ : (c.X j).S →+* ℂ_[p]) (h : ∀ f, ‖φ f‖ ≤ 1) (t : (c.fr j).Tame (c.X j) φ) : ∃ M : Matrix (c.X j).G (c.X j).G ℂ_[p],
    M * (Matrix.of fun (σ : (c.X j).G) y => φ (σ.1 (fS' c j y))) = 1 ∧ ∀ a σ, ‖M a σ‖ ≤ 2 ^ (c.C₀ * c.ν j ^ 2) := by
  obtain ⟨M, e, b⟩ := t.2
  let i : (c.X j).S := ⟨_, (c.X j).le inv_mem_regularFunctions⟩
  have u : i * bS' c j = 1 := Subtype.ext ((mul_comm _ _).trans (congrArg Subtype.val (bd_unit c.st)))
  refine ⟨φ (i ^ (c.C₀ * c.ν j ^ 2 + c.C₀)) • M, Matrix.ext fun a y => Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) (congrFun₂ e a y), fun a σ => ?_⟩
  · simp only [fS', Matrix.smul_apply, of_apply, smul_eq_mul, map_mul σ.1, map_pow σ.1, ((c.X j).fixed (bS' c j)).2 (pol_le (bd_mem c.st)) _ σ.2]
    rw [mul_comm (φ _), mul_assoc, ← map_mul, ← mul_assoc, ← mul_pow, u, one_pow, one_mul]
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (h _)).trans (b a σ))
variable {e : BoxSides c.b c.V} {i : Fin n} {x : ℂ_[p]} {H : ℕ → ℕ}
variable (π) in
abbrev JetRowsData (e : BoxSides c.b c.V) (o : BoxSides c.b (Fin n)) (a : BoxSides c.b Ax) (w : ℕ → Ax → PadicPowerSeries n p) (j : ℕ) := oJ c.d₀ (o.e j) (a.e j) (e.e j)
  (fun (σ : (c.X j).G) y => towerPadicTaylorSeries _ (π.φ j) (σ.1 (fS' c j y))) (towerPadicTaylorSeries _ (π.φ j) (aS' c j)) (fun i => π.φ j ((c.X j).y i)) (w j)
theorem row_eq (Λ : π.Loc) : ∀ᶠ j in c.UU, ∀ β μ m q (z : Fin c.d₀), (z : ℕ) = 0 → Λ.ψ j (c.cov.fr j β * c.cov.y j (.monomial (mon μ) 1)) (m, q) (fun i => ⟨0, Λ.o.pos j i⟩, q) =
    JetRowsData π e Λ.o Λ.a Λ.w j ((m, Λ.sh j q.1, q.2), z) (c.eβ j β, μ) := Λ.eq.mono fun j h β μ m q z hz => by
  let D := (blockDiagonalRingHom (ExponentBox₅ (Λ.o.e j)) (Λ.B.ι j) ℂ_[p]).comp ((jH (Λ.o.e j)).compLeft (Λ.B.ι j))
  let T := fun q : Λ.B.ι j => ((c.X j).tay c.std.2.1 (π.φ j)).comp (Λ.sh j q.1).1.toRingHom
  have a : ∀ f, Λ.ψ j (c.embedIntoCoverHom j f) = D fun q => T q f := fun f => c.em_eq j f ▸ h.1 f
  have a' : ∀ u, Λ.ψ j (c.cov.y j (.X (Sum.inr u))) = D fun q => Λ.w j u + (q.2 u : ℕ) := fun u => (h.2 u).1
  have r : ∀ (f : (c.X j).S), f.1 ∈ RegK Φ K → ∀ q, T q f = (c.X j).tay c.std.2.1 (π.φ j) f := fun f m q => congrArg ((c.X j).tay c.std.2.1 (π.φ j)) (((c.X j).fixed f).2 m _ (Λ.sh j q.1).2)
  have fe : c.cov.fr j β = c.embedIntoCoverHom j (fS' c j (c.eβ j β).1 * aS' c j ^ ((c.eβ j β).2 : ℕ)) := (((c.iso_eq j).2 _).2.2 β rfl).symm
  have pr : ∀ {V : Type} (s : Finset V) (f : V → c.cov.S j) (F : V → _), (∀ v, Λ.ψ j (f v) = D (F v)) → Λ.ψ j (∏ v ∈ s, f v) = D (∏ v ∈ s, F v) := fun s f F h => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s n k => rw [Finset.prod_insert n, Finset.prod_insert n, map_mul, map_mul, k, h]
  have mo : c.cov.y j (.monomial (mon μ) 1) = (∏ i, c.embedIntoCoverHom j ((c.X j).y i) ^ (μ (Sum.inl i) : ℕ)) * ∏ u, c.cov.y j (.X (Sum.inr u)) ^ (μ (Sum.inr u) : ℕ) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_prod]
    refine (Fintype.prod_sum_type (α₁ := Fin n) (α₂ := Ax) _).trans ?_
    simp only [map_pow, c.iso_y]; rfl
  rw [fe, mo, map_mul, map_mul (Λ.ψ j), a, pr _ _ _ fun i => (map_pow _ _ _).trans ((congrArg (· ^ _) (a _)).trans (map_pow D _ _).symm),
    pr _ _ _ fun u => (map_pow _ _ _).trans ((congrArg (· ^ _) (a' _)).trans (map_pow D _ _).symm), ← map_mul, ← map_mul]
  refine (blockDiagonal_apply_eq _ _ _ _).trans (Eq.trans ?_ (if_pos (.inl hz)).symm)
  have j0 : ∀ F : Λ.B.ι j → PadicPowerSeries n p, ((jH (Λ.o.e j)).compLeft _ F q m fun i => ⟨0, Λ.o.pos j i⟩) = MvPowerSeries.coeff (mon m) (F q) := fun F => by
    change jm _ (F q) _ _ = _
    rw [jm, show mon (fun i => ⟨0, Λ.o.pos j i⟩ : ExponentBox₅ (Λ.o.e j)) = 0 from Finsupp.ext fun _ => rfl, MvPowerSeries.monomial_zero_one, mul_one]
  refine (j0 _).trans (congrArg (MvPowerSeries.coeff (R := ℂ_[p]) (mon m)) ?_)
  simp only [Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, map_mul, map_pow, r (aS' c j) rawAuxFunction_mem_regular, fun i => r ((c.X j).y i) (pol_le (coordinate_mem_polynomialSubring i)), Tow.tay_y, hz, mul_assoc]; rfl

end TranscendenceDegreeOne.E
