import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rescaling.Family

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Rescale

open Matrix MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing.L
open MumfordTateTateForms (pd partialDerivAt tc)

variable {K₀ K : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {Y : Sc K n} {t : ℂ}

theorem partialDeriv_const_mul₃ (k : Fin n) (F : Fn n) : partialDerivAt k (fun z => t * F z) = fun z => t * partialDerivAt k F z := by
  simpa only [one_smul, mul_one] using partialDeriv_const_mul_comp_smul k F t 1

theorem partialDeriv_fun_const_mul (k : Fin n) (F : Fn n) : pd k (fun z => t * F z) = fun z => t * pd k F z :=
  partialDeriv_const_mul₃ k F

theorem coeff_taylorSeries_smul (F : Fn n) (a t : ℂ) (β : Fin n →₀ ℕ) :
    (tc fun z => a * F (t • z)).coeff β = a * t ^ β.degree * (tc F).coeff β := by
  have fold (L : List (Fin n)) :
      L.foldr partialDerivAt (fun z => a * F (t • z)) = fun z => a * t ^ L.length * L.foldr partialDerivAt F (t • z) := by
    induction L with
    | nil => simp
    | cons k L ih => rw [List.foldr_cons, ih, partialDeriv_const_mul_comp_smul, List.length_cons, pow_succ, mul_assoc]; rfl
  have length : β.toMultiset.toList.length = β.degree := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset]; rfl
  simp only [MvPowerSeries.coeff_apply, tc, fold, length, smul_zero, mul_div_assoc]

abbrev mulTheta (Φ : Raw K₀ n g) (t : ℂ) : Raw K₀ n g := { Φ with θ := fun i τ z => t * Φ.θ i τ z }

theorem chartTheta_mulTheta (i : Φ.ι) (x τ) : (mulTheta Φ t).Ψ i x τ = fun z => t * Φ.Ψ i x τ z :=
  funext fun _ => mul_left_comm ..

theorem standard_mulTheta {Z c} (h : LevelRing.Std Φ Z c) (ht : t ≠ 0) : LevelRing.Std (mulTheta Φ t) Z c := by
  obtain ⟨β, hβ⟩ := h.th
  refine ⟨h.fin, h.E_eq, h.rng, h.sieg, ⟨β, fun τ hτ => ?_⟩, h.full, h.sat, h.gen⟩
  obtain ⟨ν, ne, eq⟩ := hβ τ hτ
  exact ⟨t * ν, mul_ne_zero ht ne, fun i x => by simp only [chartTheta_mulTheta, eq, mul_assoc]⟩

theorem bas_mulTheta (h : LevelRing.Bas Φ l) : LevelRing.Bas (mulTheta Φ t) l :=
  ⟨h.b_dvd, h.dom, h.chart, ⟨h.an.1, h.an.2.1, fun i => analyticOnNhd_const.mul (h.an.2.2 i)⟩, h.etale⟩

theorem admissible_mulTheta (h : Adm Φ Y) : Adm (mulTheta Φ t) Y :=
  ⟨h.le, h.fin, h.b_ne, h.mem, h.ne, h.d_eq, h.etale⟩

theorem relations_mulTheta (h : LevelRing.Rel Φ Φ.Reg) (ne : t ≠ 0) (ht : t ∈ IntegersAwayFrom₂ K₀ Φ.b) (inv : t⁻¹ ∈ IntegersAwayFrom₂ K₀ Φ.b) :
    LevelRing.Rel (mulTheta Φ t) Φ.Reg := by
  have mem {u : ℂ} (hu : u ∈ IntegersAwayFrom₂ K₀ Φ.b) (f : Φ.Reg) : (fun y => u * f.1 y) ∈ Φ.Reg :=
    Φ.Reg.smul_mem f.2 ⟨u, hu⟩
  obtain ⟨⟨c, r, zero⟩, null, add⟩ := h
  refine ⟨⟨fun i => ⟨_, mem ht (c i)⟩, fun i => ⟨_, mem inv (r i)⟩, fun y hy =>
    ⟨fun i => congrArg (t * ·) ((zero y hy).1 i), ?_⟩⟩, fun i => ?_, fun i j => ?_⟩
  · exact (Finset.sum_congr rfl fun i _ => by dsimp only; field_simp).trans (zero y hy).2
  · obtain ⟨c, eq⟩ := null i
    refine ⟨fun s => ⟨_, mem (pow_mem ht 3) (c s)⟩, fun y hy z => ?_⟩
    dsimp only
    rw [mul_pow, eq y hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  · obtain ⟨c, eq⟩ := add i j
    refine ⟨fun s => ⟨_, mem (pow_mem inv 2) (c s)⟩, fun y hy z w => ?_⟩
    dsimp only
    rw [mul_mul_mul_comm, eq y hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by field_simp

theorem jet_mulTheta {R : Set (Fn n)} (h : Jet Φ R) : Jet (mulTheta Φ t) R := by
  obtain ⟨wronskian, hessian, connection, heat⟩ := h
  have sum (c : Φ.ι × Φ.ι → R) (y z) : ∑ p, (c p).1 y * (t * Φ.θ p.1 y z * (t * Φ.θ p.2 y z)) =
      t ^ 2 * ∑ p, (c p).1 y * (Φ.θ p.1 y z * Φ.θ p.2 y z) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  refine ⟨fun k i j => (wronskian k i j).imp fun c eq y hy z => ?_,
    fun k k' i => (hessian k k' i).imp fun c eq y hy z => ?_, connection, fun ν i => ?_⟩
  · simp only [partialDeriv_fun_const_mul, sum, ← eq y hy]
    ring
  · simp only [partialDeriv_fun_const_mul, sum, ← eq y hy]
    ring
  · obtain ⟨α, c, eq⟩ := heat ν i
    refine ⟨α, c, fun y hy x => ?_⟩
    simp only [chartTheta_mulTheta, partialDeriv_fun_const_mul, partialDeriv_const_mul₃, eq y hy, mul_left_comm _ t, ← Finset.mul_sum,
      mul_add]

def rescale (Φ : Raw K₀ n g) (Y : Sc K n) (t : ℂ) : Raw K n g := rescaleFamily (mulTheta Φ t) Y t

theorem coeff_taylorSeriesAt_rescale (a : ℂ) (F : Fn n) (τ β) :
    ((rescale Φ Y t).ser τ fun y => a * F y).coeff β = a * Y.s ^ β.degree * (Φ.ser τ F).coeff β :=
  coeff_taylorSeries_smul (F ∘ Φ.sec τ) a Y.s β

theorem baseDeriv_rescale (β) (f : BaseFunction Φ) (τ : Φ.T) : dy (rescale Φ Y t) β f τ = Y.s ^ β.degree * dy Φ β f τ := by
  have := coeff_taylorSeriesAt_rescale (Φ := Φ) (Y := Y) (t := t) 1 (MumfordTateTateForms.LG.ext Φ f) τ β
  simp only [one_mul] at this
  exact (congrArg (_ * ·) this).trans (mul_left_comm ..)

theorem torsionThetaJet_rescale (ht : t ≠ 0) (N m) (i : Φ.ι) (α) :
    dz (rescale Φ Y t) N m i α = (cst Φ (t * t ^ α.degree) * dz Φ N m i α : BaseFunction Φ) := by
  have eq (x τ) : (rescale Φ Y t).Ψ i x τ = fun z => t * Φ.Ψ i x τ (t • z) :=
    funext fun z => (psi_rescale (Φ := mulTheta Φ t) ht i x τ z).trans (congrFun (chartTheta_mulTheta i x τ) _)
  exact funext fun τ => (congrArg (_ * ·)
    ((congrArg (fun F => (tc F).coeff α) (eq _ τ.1)).trans (coeff_taylorSeries_smul ..))).trans (mul_left_comm ..)

theorem exists_frame_rescale (Φ : Raw K₀ n g) (Y : Sc K n) (t : ℂ) (i j) : ∃ a : ℂ, ∀ y v,
    ((rescale Φ Y t).per y * ((rescale Φ Y t).per v)⁻¹) i j = a * (Φ.per y * (Φ.per v)⁻¹) i j := by
  have eq (y) : (rescale Φ Y t).per y = diagonal (dg g t) * Φ.per y :=
    Matrix.ext fun i j => (period_rescale y i j).trans (diagonal_mul ..).symm
  refine ⟨dg g t i * Ring.inverse (dg g t) j, fun y v => ?_⟩
  rw [eq, eq, Matrix.mul_inv_rev, inv_diagonal, ← Matrix.mul_assoc, mul_diagonal, Matrix.mul_assoc,
    diagonal_mul, mul_right_comm]

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Rescale
