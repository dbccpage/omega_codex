import Gln.GaussianModel.Arakelov.Transfer.GenericDimension
import Gln.GaussianModel.Arakelov.Transfer.Saturation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Transfer
open GaussianCohomology Matrix Filter Topology GaussianVarieties GaussianFoundations.Laurent RamanujanBound
open GaussianVarieties.Transfer (cube)
open Fintype (card)
open Maass (Scale)
open GaussianFoundations (Site)
open RankTwoForms.Planes (Adm)
open MvPolynomial (monomial)
variable {τ : Scale} {U : Ruler} {𝔽 F R σ ν Φ : Type} [Ring 𝔽] [Norm 𝔽] [Neumann 𝔽] [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] {γ : Germs F R}
  [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype Φ] [DecidableEq Φ] {b w n : ℕ} (ι : Link τ U b) (ρ : Realisation τ γ 𝔽) (l : Spare ⊕ σ ↪ Site)

namespace Fibre
variable (𝔣 : Fibre Qbar σ ν)

def vandermonde : Matrix (Fin (card ν)) ν (MvPowerSeries σ Qbar) := of fun j v => branch v 𝔣.y ^ j.1

theorem exists_inverse : (∀ j v, 𝔣.vandermonde j v ∈ Transfer.tame Qbar σ) ∧ ∃ N : Matrix ν (Fin (card ν)) _, (∀ v j, N v j ∈ Transfer.tame Qbar σ) ∧ 𝔣.vandermonde * N = 1 := by
  let e := (Fintype.equivFin ν).symm
  let y (v) : Transfer.tame Qbar σ := ⟨branch v 𝔣.y, IsTame.map (𝔣.tame (𝔣.order_le (pow_one 𝔣.y ▸ 𝔣.pow_mem 1))) _⟩
  have : IsUnit (Matrix.vandermonde (y ∘ e))ᵀ.det := by
    simp only [det_transpose, det_vandermonde, IsUnit.prod_iff, Finset.mem_Ioi]
    intro i _ j lt
    have u : IsUnit (y (e j) - y (e i)).1 := MvPowerSeries.isUnit_iff_constantCoeff.2 (sub_ne_zero.2 (𝔣.distinct.ne (e.injective.ne lt.ne'))).isUnit
    obtain ⟨z, h⟩ := u.exists_right_inv
    exact .of_mul_eq_one ⟨z, tame_of_root (.C (y (e j) - y (e i)) * .X - 1) (by simpa [sub_eq_zero] using! h) (by simpa using! u)⟩ (Subtype.ext h)
  refine ⟨fun j v => (y v ^ j.1).2, of fun v j => ((Matrix.vandermonde (y ∘ e))ᵀ⁻¹ (e.symm v) j).1, by simp, Matrix.ext fun i j => ?_⟩
  simpa [mul_apply, ← e.sum_comp, vandermonde, one_apply, apply_ite Subtype.val] using congr(($(mul_nonsing_inv _ this) i j).1)

variable (U Φ) in
def powers : Submonoid (U → Germ Qbar σ (Φ × ν)) where
  carrier := {z | ∃ (a : Φ → Qbar) (e : ν → Qbar) (α : Type) (_ : Fintype α) (g : α → _) (M : α → U → ℕ), (IsIdempotentElem e ∧ (U.free ∨ a = 1)) ∧
    (∀ p, g p ∈ 𝔣.regular ∧ IsUnit (g p) ∧ ∃ t ≥ 0, U.Rate (M p) t) ∧ ∀ᶠ i in U.l, z i = .C (a ·.1) * copy (.C e * ∏ p, g p ^ M p i)}
  one_mem' := ⟨1, 1, Empty, inferInstance, 1, 0, ⟨.one, .inr rfl⟩, by simp [← Pi.one_def]⟩
  mul_mem' | ⟨a, e, _, _, g, M, i, h, k⟩, ⟨a', e', _, _, g', M', i', h', k'⟩ => ⟨a * a', e * e', _, inferInstance, Sum.elim g g', Sum.elim M M', ⟨i.1.mul i'.1, by obtain ⟨_ | rfl, _ | rfl⟩ := And.intro i.2 i'.2 <;> simp [*]⟩, Sum.forall.2 ⟨h, h'⟩,
    (k.and k').mono fun _ h => branch_ext fun _ => by simp [h]; ring⟩

def cellMat (z : Germ Qbar σ (Φ × ν)) (n w : ℕ) : Matrix (Fin (card ν) × (σ → Fin w)) ((Φ × ν) × (σ → Fin w)) Qbar :=
  of fun p => if ∀ j, p.2 j < n then jet w (z * copy (𝔣.frame (Pi.single p.1 (monomial (cube w p.2) 1)))) else 0

theorem frame_monomial (j m) : 𝔣.frame (Pi.single j (monomial m 1)) = .monomial m 1 * 𝔣.y ^ j.1 := by simp [frame_single, plain, series]

theorem range_cellMat (z : Germ Qbar σ (Φ × ν)) : (𝔣.cellMat z n w).vecMulLinear.range = (𝔣.cell fun _ => n).map (jet w ∘ₗ .mulLeft _ z ∘ₗ copy.toLinearMap) := by
  rw [range_vecMulLinear, cell, ← Submodule.map_comp, ← Submodule.iSup_map_single]
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun p => ?_)) (Submodule.map_le_iff_le_comap.2 (iSup_le fun j =>
    Submodule.map_le_iff_le_comap.2 (GaussianVarieties.Transfer.box_le fun m l => ?_)))
  · change ite .. ∈ _; split_ifs with h
    exacts [⟨_, Submodule.mem_iSup_of_mem p.1 ⟨_, GaussianVarieties.Transfer.monomial_mem_box (m := cube w p.2) 1 h, rfl⟩, rfl⟩, zero_mem _]
  by_cases h : ∀ j, m j < w
  · obtain ⟨p, rfl⟩ := exists_cube h
    rw [Submodule.mem_comap, Submodule.mem_comap]
    exact Submodule.subset_span ⟨(j, p), by change ite .. = _; simp [show ∀ j, p j < n from l]⟩
  · simp only [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, LinearMap.single_apply]
    have : copy (.monomial m (1 : ν → Qbar)) ∈ deep (Φ × ν → Qbar) σ w := fun e le => funext fun q =>
      congrFun (MvPowerSeries.coeff_monomial_ne (m := e) (n := m) (by rintro rfl; exact h le) (1 : ν → Qbar)) q.2
    rw [frame_monomial, map_mul copy, jet_eq_zero.2 (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ this))]
    exact zero_mem _

theorem cellMat_eq (z : Germ Qbar σ (Φ × ν)) :
    𝔣.cellMat z n w = diagonal (fun p : Fin (card ν) × (σ → Fin w) => if ∀ j, p.2 j < n then (1 : Qbar) else 0) * toeplitz w (of fun j q => branch q z * 𝔣.vandermonde j q.2) := by
  ext p q; rw [diagonal_mul, cellMat, of_apply]; split_ifs
  · simp [toeplitz, jet_eq, frame_monomial, vandermonde, mul_left_comm, show ∀ (v : ν) m, branch v (.monomial m 1 : Germ Qbar σ ν) = _ from fun _ _ => MvPowerSeries.map_monomial ..]
  · simp

theorem powers_mild {z} (h : z ∈ 𝔣.powers U Φ) (q) : ∃ y ∈ mild τ σ Qbar, ∀ᶠ i in τ.𝒰, y i = branch q (z (ι i)) := by
  obtain ⟨a, e, α, _, g, M, -, h, k⟩ := h
  exact ⟨_, mul_mem (const_mem_mild (isTame_monomial 0 (a q.1 * e q.2))) (branch_mem_mild q.2 (prod_mem (t := .univ) fun p _ =>
    pow_mem_mild (𝔣.tame (h p).1) ((h p).2.2.elim fun _ h => ι.short_of_rate h.2))), (ι.tendsto.eventually k).mono fun _ h => by simp [h, mul_assoc]⟩

theorem pair_cell {z} (mem : z ∈ 𝔣.powers U Φ) {t : ℝ} (pos : 0 ≤ t) : ι.Pair ρ l (fun i => (𝔣.cellMat (z i) (U.part t i) _).vecMulLinear.range)
    (ι.mat ρ (.trans .inr l) fun i => 𝔣.cellMat (z (ι i)) (U.part t (ι i)) _).vecMulLinear.range := by
  classical
  obtain ⟨a, e, α, _, g, M, ⟨idem, free⟩, h, eq⟩ := mem
  choose reg unit rate using h
  choose v inv using fun p => (unit p).exists_right_inv
  obtain ⟨V, N, hN, one⟩ := 𝔣.exists_inverse
  obtain ⟨c, hc⟩ : ∃ c : Φ → Qbar, (a ⬝ᵥ c) • a = a :=
    (eq_or_ne a 0).elim (by simp +contextual) fun h => (Function.ne_iff.1 h).elim fun p h => ⟨Pi.single p (a p)⁻¹, by simp [mul_inv_cancel₀ h]⟩
  have pow {g : α → _} (h : ∀ p, g p ∈ 𝔣.regular) (c : Qbar) (q) : (fun i => .C c * branch q (∏ p, g p ^ M p (ι i))) ∈ mild τ σ Qbar :=
    mul_mem (const_mem_mild (isTame_monomial 0 c)) (branch_mem_mild q (by
      simpa [Finset.prod_fn] using prod_mem (t := .univ) fun p _ => pow_mem_mild (𝔣.tame (h p)) ((rate p).elim fun _ h => ι.short_of_rate h.2)))
  let A (i) := 𝔣.cellMat (.C (a ·.1) * copy (∏ p, g p ^ M p i)) (U.part t i) (U.w i)
  have adm : Entries Adm (A <| ι ·) := by
    simp only [A, cellMat_eq, map_mul, branch_C, branch_copy]
    exact (Entries.const (Adm.const 1) fun _ _ _ => by rw [diagonal_apply]; split_ifs <;> simp).mul
      (adm_toeplitz ι.short fun _ _ => mul_mem (pow reg ..) (const_mem_mild (V ..))) (ι.place σ _).poly Adm.mul
  have pair := Link.Pair.constant (e := diagonal (e ·.2)) ((diagonal_mul_diagonal ..).trans (congrArg diagonal (funext fun q : Φ × ν => congrFun idem q.2))) (isDiag_diagonal _) <| Link.Pair.of_split (ρ := ρ) (l := l) adm
    (adm_toeplitz (M := fun i => of fun q j => .C (c q.1) * branch q.2 (∏ p, v p ^ M p (ι i)) * N q.2 j) ι.short fun (q : Φ × ν) j => by
      exact mul_mem (pow (fun p => 𝔣.inv_mem (reg p) (inv p)) (c q.1) q.2) (const_mem_mild (hN q.2 j))) (fun i => by
      have k : (∏ p, g p ^ M p (ι i)) * ∏ p, v p ^ M p (ι i) = 1 := by simp [← Finset.prod_mul_distrib, ← mul_pow, inv]
      simp only [A, cellMat_eq]
      generalize ∏ p, g p ^ M p (ι i) = x, ∏ p, v p ^ M p (ι i) = y at k
      rw [Matrix.mul_assoc (diagonal _), toeplitz_mul, show (of fun j (q : Φ × ν) => branch q (.C (a ·.1) * copy x) * 𝔣.vandermonde j q.2) *
          (of fun (q : Φ × ν) j => .C (c q.1) * branch q.2 y * N q.2 j) = (a ⬝ᵥ c) • (𝔣.vandermonde * N) from Matrix.ext fun _ _ => by
        simp only [mul_apply, Matrix.smul_apply, of_apply, Fintype.sum_prod_type, dotProduct, MvPowerSeries.smul_eq_C_mul, map_sum, Finset.sum_mul_sum]
        congr! 2 with p _ q; have := congr(branch q $k); simp at this ⊢; grind, one, toeplitz_smul, toeplitz_one]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc, diagonal_mul_diagonal]
      rw [← Matrix.mul_smul, ← toeplitz_smul]; congr 2
      · ext; split_ifs <;> simp
      · ext j q : 1; simp [MvPowerSeries.smul_eq_C_mul, ← mul_assoc, (map_mul (MvPowerSeries.C (σ := σ)) (a ⬝ᵥ c) (a q.1)).symm.trans (congrArg _ (congrFun hc q.1))]) <|
    (Closed.inf _ (copies_mem (Φ := Φ) (𝔣.cell_mem (fun _ => pos) .univ reg unit rate)) (constant_mem (of fun p q => if p.2 = q.2 then a q.1 else 0) fun _ _ =>
      free.imp_right fun h => by rw [of_apply]; split_ifs <;> simp [h])).of_eq fun i => by
      rw [range_cellMat, copies_inf, ← Submodule.map_comp, ← Submodule.map_comp]
      congr 1; refine LinearMap.ext fun f => funext fun q => ?_
      simp [jet_apply, mul_assoc, ← map_mul, mul_comm f, -map_prod]; exact .inl rfl
  rw [← range_mul, ρ.legs.mat_mul _ _ _ adm (ι.adm_constant _)] at pair
  have same : ∀ᶠ i in U.l, 𝔣.cellMat (z i) (U.part t i) _ = A i * constant _ (diagonal fun q : Φ × ν => e q.2) := eq.mono fun i h => by
    rw [constant, ← diagonal_one, diagonal_kronecker_diagonal, h]
    ext p q; simp only [A, cellMat_eq, map_mul, branch_copy, branch_C]; simp [toeplitz, jets, ← MvPowerSeries.smul_eq_C_mul]; split_ifs <;> ring
  rw [Link.mat, ρ.legs.mat_congr _ _ (ι.tendsto.eventually same)]
  exact pair.congr (same.mono fun _ h => by rw [h, range_mul])

end Fibre

variable (U) in
def Ruler.HasRateOrEventuallyConst (moving : Bool) (n : U → ℕ) : Prop := if moving then ∃ t ≥ 0, U.Rate n t else ∃ c, ∀ᶠ i in U.l, n i = c

class Ruler.Allows (U : Ruler) (S : Blocks) : Prop where
  free (k) : S.moving k = false → U.free

theorem Fibre.pow_mem_powers {𝔣 : Fibre Qbar σ ν} {m z n} (h : z ∈ 𝔣.simple Φ m) (free : m = false → U.free) (p : U.HasRateOrEventuallyConst m n) (pos : IsUnit z ∨ ∀ᶠ i in U.l, n i ≠ 0) : (z ^ n ·) ∈ 𝔣.powers U Φ := by
  induction h using Submonoid.closure_induction with
  | one => simpa only [one_pow] using! one_mem (𝔣.powers U Φ)
  | mul _ _ _ _ x y => rw [IsUnit.mul_iff] at pos; simpa only [mul_pow] using! mul_mem (x (by tauto)) (y (by tauto))
  | mem z h =>
    cases m
    · obtain ⟨⟨a, rfl⟩, c, p⟩ := And.intro h p
      exact ⟨a ^ c, 1, Empty, inferInstance, 1, 0, ⟨.one, .inl (free rfl)⟩, by simp, p.mono fun _ h => branch_ext (by simp [h])⟩
    obtain ⟨e, idem, u, m, unit, rfl⟩ := h
    refine ⟨1, e, Unit, inferInstance, fun _ => u, fun _ => n, ⟨idem, .inr rfl⟩, fun _ => ⟨m, unit, p⟩, ?_⟩
    replace idem := (idem.map (MvPowerSeries.C (σ := σ))).map (copy (Φ := Φ))
    obtain pos | pos := pos
    · simp [← Pi.one_def, (IsIdempotentElem.iff_eq_one_of_isUnit (isUnit_of_mul_isUnit_left (map_mul copy _ u ▸ pos))).1 idem]
    · exact pos.mono fun _ h => by simp [← Pi.one_def, mul_pow, idem.pow_eq h]

end Arakelov.Transfer
