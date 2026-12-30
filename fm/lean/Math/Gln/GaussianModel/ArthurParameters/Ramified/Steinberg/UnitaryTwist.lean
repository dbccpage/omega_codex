import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.InducedVectors
import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.InducedWeakContainment
import Gln.GaussianModel.ArthurParameters.BaseChange.ThinCharacters

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity.Sign
open Cusp (par rad weyl)
open _root_.ArthurParameters.Spectrum.Induce hiding act dot sum
open scoped ENNReal
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan
open GaussianFoundations.Ideles (Place)
open scoped AdeleRing InnerProductSpace
variable {ι ι' n E H : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
  (σ : C'.Embedding C) [Field E] [NumberField E] (v : Place E) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {χ : ι → ℂˣ}

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v
local notation "𝓛" => setting G v
local notation "𝓜" => setting (Chevalley.levi G σ) v
local notation "𝓘" => Setting.I (setting G v)
local notation "𝓙" => Setting.I (setting (Chevalley.levi G σ) v)
local notation "𝐭" => step G (full v)
local notation "𝓡" => localRep G v
local notation "𝓢" => localRep (Chevalley.levi G σ) v

theorem size_part : ∃ c ≥ 0, ∀ p (k : ℤ), size 𝓜 𝓢 (part σ (X (k • face σ) * p)) ≤ c * size 𝓛 𝓡 p := by
  obtain ⟨c, ne, h⟩ := exists_factor G σ v
  refine ⟨‖c‖⁻¹, by positivity, fun p k => (le_inv_mul_iff₀ (norm_pos_iff.2 ne)).2 ?_⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, a - b = k := ⟨_, _, k.toNat_sub_toNat_neg⟩
  have z := zpow_ne_zero (a := (v.asIdeal.absNorm : ℂ)) (∑ i, ((a - b : ℤ) • face σ) i) (𝓛).q_ne
  refine le_of_eq_of_le ?_ (norm_le_of_res G σ v a b (B := ((v.asIdeal.absNorm : ℂ) ^ ∑ i, ((a - b : ℤ) • face σ) i)⁻¹ • c • (theta 𝓜 (part σ (X ((a - b : ℤ) • face σ) * p)) * st 𝓜))
    fun F flat supp => ?_)
  · rw [map_smul, map_smul, ← norm_smul, smul_inv_smul₀ z, norm_smul, size]
  replace flat := flat.left (Cusp.step_mem G _ (full v) ((b : ℤ) • face σ))
  rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, ← h _ flat supp, Pi.smul_apply, res_mk, map_mul (theta 𝓛), mul_assoc, map_mul _ (theta 𝓛 (X _)),
    Module.End.mul_apply, map_one, Subgroup.coe_one, (flat.map _).central _ (one_mem _), smul_eq_mul, inv_mul_cancel_left₀ z, app_smul, one_mul, MulAction.Quotient.smul_mk,
    smul_eq_mul, ← step_add, sub_smul, add_sub_cancel]

variable (i : ι)

def piece (k : ℤ) : Poly ι →ₗ[ℂ] Poly ι := evalAt fun μ => if μ i = k then X μ else 0

variable (C) in
def Pure (a : ℤ) (r : Poly ι) : Prop := (∀ j ≠ i, coact (C.s j) r = r) ∧ ∀ k p, piece i (a + k) (r * p) = r * piece i k p

variable {i} in
theorem Pure.mul {a b r s} (p : Pure C i a r) (q : Pure C i b s) : Pure C i (a + b) (r * s) := ⟨by simp +contextual [p.1, q.1], by simp [add_assoc, mul_assoc, p.2, q.2]⟩

theorem piece_X_mul (μ k p) : piece i (μ i + k) (X μ * p) = X μ * piece i k p :=
  poly_induction p (by simp [← X_add, piece]) (by simp +contextual [mul_add]) (by simp +contextual)

theorem pure_piece {t} (s : Symm C t) (a) : Pure C i a (piece i a t) := by
  refine ⟨fun j ne => .trans (poly_induction (P := fun t => coact (C.s j) (piece i a t) = piece i a (coact (C.s j) t)) t
      (by simp [piece, apply_ite (coact _), Root.refl_co, ne.symm]) (by simp +contextual) (by simp +contextual)) (congrArg _ (s (C.s j))),
    fun k p => poly_induction t (fun μ => ?_) (by simp +contextual [add_mul]) (by simp +contextual)⟩
  rw [piece.eq_1 i a, evalAt_X]; split_ifs with e <;> simp [← piece_X_mul, *]

variable (C) in
theorem part_X (μ : ι → ℤ) : part (Cusp.node C i) (X μ) = if μ i = 0 then X (fun j : {j // j ≠ i} => μ j) else 0 := by
  split_ifs with e
  · refine .trans (congrArg (part _ <| X ·) (funext fun j => ?_)) (part_extend ..)
    obtain rfl | ne := eq_or_ne j i
    exacts [e.trans (Function.extend_apply' (f := Cusp.node C j) _ (0 : ι → ℤ) j fun ⟨k, e⟩ => k.2 e).symm, ((Cusp.node C i).injective.extend_apply (fun j : {j // j ≠ i} => μ j) 0 ⟨j, ne⟩).symm]
  exact part_eq_zero _ fun ⟨ν, f⟩ => e (f ▸ Function.extend_apply' (f := Cusp.node C i) ν 0 i fun ⟨k, e⟩ => k.2 e)

variable (C χ) in
theorem part_spec (p) : eval χ (piece i 0 p) = eval (fun j : {j // j ≠ i} => χ j) (part (Cusp.node C i) p) ∧ part (Cusp.node C i) (piece i 0 p) = part (Cusp.node C i) p ∧
    ∀ j : {j // j ≠ i}, coact ((C.restrict (· ≠ i)).s j) (part (Cusp.node C i) p) = part (Cusp.node C i) (coact (C.s j) p) := by
  refine poly_induction p (fun μ => ?_) (by simp +contextual) (by simp +contextual)
  have this (j : {j // j ≠ i}) : (C.s j).co μ i = μ i := by simp [Root.refl_co, j.2.symm]
  simp only [coact_X, part_X, piece, evalAt_X, this]
  split_ifs with e
  on_goal 2 => simp
  refine ⟨by simp [char, Fintype.prod_eq_mul_prod_subtype_ne _ i, e], by simp [part_X, e], fun j => (coact_X ..).trans (congrArg X (funext fun k => ?_))⟩
  simp [Root.refl_co, Pi.single_apply, Subtype.ext_iff, dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ i, e, Cartan.restrict]

theorem exists_pieces (t : Poly ι) : ∃ d : ℕ, ∀ k, t ^ k = ∑ a ∈ Finset.Icc (-(d * k : ℕ) : ℤ) (d * k : ℕ), piece i a (t ^ k) := by
  obtain ⟨d, m⟩ : ∃ d : ℕ, t ∈ polys {μ | |μ i| ≤ d} := poly_induction t (fun μ => ⟨(μ i).natAbs, mono_mem (by simp)⟩)
    (fun _ _ ⟨d, p⟩ ⟨e, q⟩ => ⟨max d e, add_mem (polys_mono (by simp +contextual) p) (polys_mono (by simp +contextual) q)⟩) fun c _ => .imp fun _ => Submodule.smul_mem _ c
  have this (k : ℕ) : t ^ k ∈ polys {μ | |μ i| ≤ (d * k : ℕ)} := by
    induction k with
    | zero => rw [pow_zero, ← X_zero]; exact mono_mem (by simp)
    | succ k ih => rw [pow_succ, Nat.mul_succ, Nat.cast_add]; exact polys_mono (Set.add_subset_iff.2 fun μ p ν q => (abs_add_le (μ i) (ν i)).trans (add_le_add p q)) (mul_mem_polys ih m)
  refine ⟨d, fun k => (LinearMap.eqOn_span (f := .id) (g := ∑ a ∈ Finset.Icc (-(d * k : ℕ) : ℤ) (d * k : ℕ), piece i a) (Set.forall_mem_image.2 fun μ m => ?_) (this k)).trans (LinearMap.sum_apply ..)⟩
  simp only [LinearMap.sum_apply, piece, evalAt_mono, Finset.sum_ite_eq, Finset.mem_Icc.2 (abs_le.1 (Set.mem_ofPred.1 m))]; rfl

variable {i} in
theorem exists_linear {N : Poly ι → ℝ} (nonneg : ∀ p, 0 ≤ N p) (mul : ∀ r, ∃ c, ∀ t, N (r * t) ≤ c * N t) (one : ‖(char (face (Cusp.node C i)) χ).1‖ = 1)
    (le : ∀ p (m : ℤ) r, part (Cusp.node C i) (X (m • face (Cusp.node C i)) * p) = r → Symm (C.restrict (· ≠ i)) r → ‖eval (χ ·.1) r‖ ≤ N p) (t) (s : Symm C t) :
    ∃ c ≥ 0, ∀ k : ℕ, ‖eval χ (t ^ (k + 1))‖ ≤ c * (k + 1) * N (t ^ (k + 1)) := by
  obtain ⟨D, deg⟩ := show ∃ D : ℕ, face (Cusp.node C i) i = D + 1 from
    have nonneg := nonneg_of_dominant (face_dominant (Cusp.node C i))
    Int.eq_succ_of_zero_lt ((nonneg i).lt_of_ne' fun z => (Cusp.face_pos C i).not_ge (Finset.sum_nonpos fun j _ =>
      (eq_or_ne i j).elim (fun f => by simp [← f, z]) fun ne => mul_nonpos_of_nonpos_of_nonneg (C.finite.offDiag_nonpos i j ne) (nonneg j)))
  have each (a : ℤ) : ∀ᶠ b in atTop, ∀ t, Symm C t → ∀ k : ℤ, ‖eval χ (piece i (a + (D + 1) * k) t)‖ ≤ b * N t := by
    by_cases! zero : ∀ t, Symm C t → ∀ k : ℤ, eval χ (piece i (a + (D + 1) * k) t) = 0
    · exact (eventually_ge_atTop 0).mono fun b pos t s k => by rw [zero t s, norm_zero]; exact mul_nonneg pos (nonneg t)
    obtain ⟨t, s, l, ne⟩ := zero
    obtain ⟨r, pure, ne⟩ : ∃ r, Pure C i (D * (a + (D + 1) * l)) r ∧ eval χ r ≠ 0 := by
      generalize a + _ = b at ne
      exact Nat.rec ⟨1, by simp [Pure]⟩ (fun _ ⟨_, p, q⟩ => ⟨_, by simpa [add_mul] using p.mul (pure_piece i s b), by simp [q, ne]⟩) D
    obtain ⟨c, mul⟩ := mul r
    refine (eventually_ge_atTop (c / ‖eval χ r‖)).mono fun b big t s k => le_trans ?_ (mul_le_mul_of_nonneg_right big (nonneg t))
    obtain ⟨m, e⟩ : ∃ m : ℤ, (m • face (Cusp.node C i)) i + D * (a + (D + 1) * l) + (a + (D + 1) * k) = 0 := ⟨-(k + a + D * l), by rw [Pi.smul_apply, deg]; ring⟩
    replace pure := Pure.mul ⟨fun j ne => by rw [coact_X, Root.refl_co, dotProduct_smul, show (C.simple j).wt ⬝ᵥ _ = _ from face_zero (Cusp.node C i) ⟨j, ne⟩]; simp,
      piece_X_mul i (m • face (Cusp.node C i))⟩ pure
    obtain ⟨p, q, -⟩ := part_spec C χ i (X (m • face (Cusp.node C i)) * r * t)
    rw [← e, pure.2] at p q
    have fix := (pure.mul (pure_piece i s (a + (D + 1) * k))).1
    have := (le (r * t) m _ rfl (symm_iff.2 fun j => by rw [← mul_assoc, ← q, (part_spec C χ i _).2.2, fix j j.2])).trans (mul t)
    rw [← mul_assoc, ← p, map_mul, map_mul, eval_X, show char (m • _) χ = char _ χ ^ m from map_zsmul (charHom χ) m (face (Cusp.node C i))] at this
    rw [div_mul_eq_mul_div, le_div_iff₀' (norm_pos_iff.2 ne)]
    simpa [one] using this
  obtain ⟨b, b0, all⟩ := ((eventually_ge_atTop 0).and ((Finset.Ico (0 : ℤ) (D + 1)).eventually_all.2 fun a _ => each a)).exists
  obtain ⟨d, e⟩ := exists_pieces i t
  refine ⟨b * (2 * d + 1), by positivity, fun k => ?_⟩
  nth_rw 1 [e (k + 1), map_sum]
  have this (a : ℤ) := all _ (Finset.mem_Ico.2 ⟨a.emod_nonneg (by omega), a.emod_lt_of_pos (by omega)⟩) (t ^ (k + 1)) (fun w => by rw [map_pow, s]) (a / (D + 1))
  simp only [Int.emod_add_mul_ediv] at this
  refine (norm_sum_le_of_le _ fun a _ => this a).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_assoc b, mul_comm b]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_cast; rw [Int.card_Icc, add_mul, mul_assoc]; omega) b0) (nonneg _)

variable {G v i} in
theorem InSpec.induce (h : InSpec (setting (omitNode G i) v) (localRep _ v) (χ ·.1)) (one : ‖(char (face (Cusp.node C i)) χ).1‖ = 1) : InSpec 𝓛 𝓡 χ := by
  obtain ⟨c, pos, le⟩ := size_part G (Cusp.node C i) v
  refine inSpec_of_powers _ _ fun t s => ?_
  obtain ⟨b, _, le⟩ := exists_linear (N := (c * size 𝓛 𝓡 ·)) (fun _ => mul_nonneg pos (norm_nonneg _)) (fun r => ⟨‖oper 𝓛 𝓡 (theta 𝓛 r)‖, fun t => by
    grw [mul_left_comm, size, map_mul (theta _), mul_assoc, map_mul, norm_mul_le, size]⟩) one (fun p m r e s => (h r s).trans (e ▸ le p m)) t s
  exact ⟨b * c, by positivity, fun k => (le k).trans_eq (by ring)⟩

end ArthurParameters.Change.KatoIdentity.Sign
