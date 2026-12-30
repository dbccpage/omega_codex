import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.BlockDecomposition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.SmoothRepresentations

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties transposeInverse₃ up)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)

namespace IwahoriFactorisationOperators
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n k : ℕ} {ϖ : (kv v)ˣ} {e : Level v}

theorem mean_eq (π : Adm v n) {x : π.V} (hx : Fixed π.ρ (e.grp n) x) {A : Set (GLv v n)} {a : GLv v n} (h : ∀ κ ∈ e.grp n, ∃ u ∈ e.grp n ∩ A, a⁻¹ * (u⁻¹ * κ) * a ∈ e.grp n) :
    orbitMean π.ρ (e.grp n) (π.ρ a x) = orbitMean π.ρ (e.grp n ∩ A) (π.ρ a x) := orbitMean_congr (fun κ hκ => (h κ hκ).imp fun u hu => ⟨hu.1, by
  conv_lhs => rw [← hx _ hu.2]
  simp only [← rep_mul]; congr 2; group⟩) fun g hg => ⟨g, hg.1, rfl⟩
theorem orbitMean_dia_pow_eq_inter_upper (hϖ : ‖ϖ.val‖ ≤ 1) (π : Adm v n) {x : π.V} (hx : Fixed π.ρ (e.grp n) x) (k j : ℕ) :
    orbitMean π.ρ (e.grp n) (π.ρ (blockScalarDiagonal k ϖ ^ j) x) = orbitMean π.ρ (e.grp n ∩ upper k) (π.ρ (blockScalarDiagonal k ϖ ^ j) x) :=
  mean_eq π hx fun κ hκ => (grp_split k hκ).imp fun u hu => ⟨hu.1, grp_parabBar_conj hϖ j (Level.mul_mem (Level.inv_mem hu.1.1) hκ) hu.2⟩
theorem mean_diagPow (hϖ : ‖ϖ.val‖ ≤ 1) (π : Adm v n) {x : π.V} (hx : Fixed π.ρ (e.grp n) x) {l : Fin n → ℤ} (hl : Antitone l) :
    orbitMean π.ρ (e.grp n) (π.ρ (diagPow ϖ l) x) = orbitMean π.ρ (e.grp n ∩ {u | Uni u}) (π.ρ (diagPow ϖ l) x) := mean_eq π hx fun κ hκ => by
  obtain ⟨u, a, b, c, d, f, rfl⟩ := gauss e.2.2 hκ
  exact ⟨u, ⟨a, d⟩, by rw [inv_mul_cancel_left]; exact grp_lowerTri_conj hϖ hl c (mem_lowerTri.2 f)⟩
theorem exists_coset_representatives_dia (h : Unif v ϖ) (e : Level v) (hk : k ≤ n) : ∃ S : Finset (Blk n k → kv v), (S.card : ℝ) = q v ^ (k * (n - k)) ∧
    ∀ κ ∈ e.grp n, ∃ z ∈ S, (uni z * blockScalarDiagonal k ϖ)⁻¹ * κ * blockScalarDiagonal k ϖ ∈ e.grp n := by
  obtain ⟨S, c, -, H⟩ := exists_ball_reps h (Blk n k) e.2.1
  refine ⟨S, card_Blk hk ▸ c, fun κ hκ => ?_⟩
  obtain ⟨_, ⟨a, z, rfl⟩, b⟩ := grp_split k hκ
  obtain ⟨s, ⟨hs, d⟩, -⟩ := H z (uni_mem_grp.1 a)
  have f : (uni (ϖ⁻¹.val • (-s + z)) : GLv v n) ∈ e.grp n := uni_mem_grp.2 (by
    rwa [norm_smul, Units.val_inv_eq_inv_val, norm_inv, inv_mul_le_iff₀ (by simp), neg_add_eq_sub])
  refine ⟨s, hs, ?_⟩
  convert Level.mul_mem f (grp_parabBar_conj (norm_unif_lt h).le 1 (Level.mul_mem (Level.inv_mem a) hκ) b) using 1
  rw [← partialScalar_conj_unipotentBlock, uni_add, uni_neg, partialScalar_inv]; group
theorem cosets (h : Unif v ϖ) (e : Level v) : ∀ l : Fin n → ℤ, Antitone l → ∃ S : Finset (GLv v n), (S.card : ℝ) ≤ q v ^ twoRhoPairing l ∧ ∀ κ ∈ e.grp n, ∃ y ∈ S, y⁻¹ * κ * diagPow ϖ l ∈ e.grp n := by
  refine antitone_induction (fun j => ⟨{diagPow ϖ fun _ => j}, by simp [twoRho_const], fun κ hκ => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩) fun l k _ hk _ ⟨S, c, H⟩ => ?_
  · rwa [← step_self, diagPow_step, ← partialScalar_zpow, mul_assoc, ← scalarUnit_commute, inv_mul_cancel_left]
  obtain ⟨T, d, H'⟩ := exists_coset_representatives_dia h e hk.le
  refine ⟨Finset.image₂ (fun z y => uni z * blockScalarDiagonal k ϖ * y) T S, ?_, fun κ hκ => ?_⟩
  · refine (Nat.cast_le.2 (Finset.card_image₂_le ..)).trans ?_
    rw [twoRho_add₃, zpow_add₀ q_pos.ne', twoRho_step hk.le, one_mul, ← Nat.cast_sub hk.le, ← Nat.cast_mul, zpow_natCast, Nat.cast_mul, d]
    exact mul_le_mul_of_nonneg_left c (pow_pos q_pos _).le
  · obtain ⟨z, hz, a⟩ := H' κ hκ
    obtain ⟨y, hy, b⟩ := H _ a
    refine ⟨_, Finset.mem_image₂_of_mem hz hy, ?_⟩
    convert b using 1
    rw [diagPow_add, diagPow_step]; group
theorem split (k : ℕ) {g : GLv v n} (hg : g ∈ e.grp n) : ∃ u ∈ e.grp n ∩ upper k, ∃ y ∈ e.grp n ∩ diagBlocks k, ∃ u' ∈ e.grp n ∩ lower k, g = u * y * u' := by
  obtain ⟨u, a, b⟩ := grp_split k hg
  have c := Level.mul_mem (Level.inv_mem a.1) hg
  obtain ⟨y, d, -, f, -, i⟩ := parabBar_split b
  exact ⟨u, a, y, ⟨i e c, d⟩, _, ⟨Level.mul_mem (Level.inv_mem (i e c)) c, f⟩, by group⟩
theorem mean_add (hϖ : ‖ϖ.val‖ ≤ 1) (π : Adm v n) {x : π.V} (hx : Fixed π.ρ (e.grp n) x) {l l' : Fin n → ℤ} (hl : Antitone l) (hl' : Antitone l') :
    orbitMean π.ρ (e.grp n) (π.ρ (diagPow ϖ (l + l')) x) = orbitMean π.ρ (e.grp n) (π.ρ (diagPow ϖ l) (orbitMean π.ρ (e.grp n) (π.ρ (diagPow ϖ l') x))) := by
  have s : Smooth π.ρ := π.adm.1
  have c : IsCompact ((e.sub n ⊓ uniGrp : Subgroup (GLv v n)) : Set (GLv v n)) := (e.isCompact n).inter_right isClosed_uni
  have c' : IsCompact (e.sub n : Set (GLv v n)) := e.isCompact n
  have := mean_move_mean s c' c (g := diagPow ϖ l) (fun a ha => grp_upperTri_conj hϖ hl ha.1 (upperTri_of_uni ha.2)) (π.ρ (diagPow ϖ l') x)
  rw [mean_apply s c, mean_apply s c', mean_apply s c'] at this
  rw [mean_diagPow hϖ π hx hl', diagPow_add, rep_mul]
  exact this.symm
end IwahoriFactorisationOperators

open IwahoriFactorisationOperators in
theorem s_operators {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_operators L :=
  have hϖ := (norm_unif_lt L.unif).le
  { split n k e g hg := split k hg
    one n π k e x hx := by rw [Adm.T, ← pow_one (blockScalarDiagonal k L.ϖ), orbitMean_dia_pow_eq_inter_upper hϖ π hx]
    any n π e x l l' hx hl hl' := ⟨mean_diagPow hϖ π hx hl, mean_add hϖ π hx hl hl'⟩
    cosets n e := cosets L.unif e }

end GeneralLinearForms.LocalBijection
