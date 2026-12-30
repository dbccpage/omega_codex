import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Edges.ElementaryDivisors
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Edges.Rank

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Edges
open Filter Matrix Family Submodule

variable {l g n δ d : ℕ} [Fact l.Prime] {Ω : Mat g ℂ} {I k : Type} [Field k]

variable (l) in
def inclusion : ℤ_[l] →+* ℂ_[l] := (algebraMap ℚ_[l] ℂ_[l]).comp PadicInt.Coe.ringHom

lemma norm_inclusion (x : ℤ_[l]) : ‖inclusion l x‖ = ‖x‖ := PadicComplex.norm_extends' l (x : ℚ_[l])

lemma map_inclusion_intCast (φ : Mat g ℤ) :
    (φ.map (Int.cast : ℤ → ℤ_[l])).map (inclusion l) = φ.map (Int.cast : ℤ → ℂ_[l]) := by
  ext; simp

def frame (γ : Tuple l g n) (i : Fin (n + 1)) : Mat (g + g) ℂ_[l] := (γ i).val.map (inclusion l)

lemma inv_frame (γ : Tuple l g n) (i : Fin (n + 1)) : (frame γ i)⁻¹ = (γ i).val⁻¹.map (inclusion l) :=
  inv_eq_left_inv <| by
    rw [frame, ← Matrix.map_mul, ← coe_units_inv, Units.inv_mul]
    simp

def pureTensor (source target : Fin δ → I) (X : Fin δ → Mat (g + g) k) (f : I → Mat (g + g) k)
    (s : Fin δ → Fin (g + g) × Fin (g + g)) : k :=
  ∏ a, (f (target a) * X a * (f (source a))⁻¹) (s a).1 (s a).2

def tensor {B : Type} [Fintype B] (source target : Fin δ → I) (q : B → k)
    (φ : B → Fin δ → Mat (g + g) ℤ) (f : I → Mat (g + g) k) (s : Fin δ → Fin (g + g) × Fin (g + g)) : k :=
  ∑ b, q b * pureTensor source target (fun a => (φ b a).map (Int.cast : ℤ → k)) f s

lemma tensor_sum {B ι : Type} [Fintype B] [Fintype ι] (source target : Fin δ → I) (z : ι → k)
    (q : ι → B → k) (φ : B → Fin δ → Mat (g + g) ℤ) (f : I → Mat (g + g) k) (s) :
    tensor source target (fun b => ∑ x, z x * q x b) φ f s =
      ∑ x, z x * tensor source target (q x) φ f s := by
  simp only [tensor, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma tensorCoord_frame {t : ℕ} (source target : Fin δ → Fin (n + 1))
    (φ : Fin t → Fin δ → Mat (g + g) ℤ) (γ : Tuple l g n) (s) :
    tensorCoord source target φ (frame γ) s =
      inclusion l (tensorCoord source target φ (fun i => (γ i).val) s) := by
  simp only [tensorCoord, inv_frame, map_sum, map_prod]
  simp only [frame, ← map_inclusion_intCast, ← Matrix.map_mul, map_apply]

lemma map_intCast_smul (z : ℤ) (φ : Mat g ℤ) :
    (z • φ).map (Int.cast : ℤ → k) = (z : k) • φ.map (Int.cast : ℤ → k) :=
  Matrix.ext fun _ _ => Int.cast_mul _ _

lemma exists_tensorCoord {B : Type} [Fintype B] (source target : Fin δ → I) (q : B → ℚ)
    {φ : B → Fin δ → Mat (g + g) ℤ} (hδ : 0 < δ) (hφ : ∀ b a, IsHom Ω Ω (φ b a)) :
    ∃ (t : ℕ) (ψ : Fin t → Fin δ → Mat (g + g) ℤ) (D : ℤ), D ≠ 0 ∧ (∀ b a, IsHom Ω Ω (ψ b a)) ∧
      ∀ (k : Type) [Field k] [CharZero k] (f : I → Mat (g + g) k) s,
        tensorCoord source target ψ f s = D * tensor source target (fun b => (q b : k)) φ f s := by
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose z hz using hD
  let e := (Fintype.equivFin B).symm
  refine ⟨_, fun b a => (if a = ⟨0, hδ⟩ then z (e b) else 1) • φ (e b) a, D,
    nonZeroDivisors.coe_ne_zero D, fun b a => ?_, fun k _ _ f s => ?_⟩
  · obtain ⟨L, hL⟩ := hφ (e b) a
    exact ⟨_, by rw [map_intCast_smul, Matrix.mul_smul, hL, ← Matrix.smul_mul]⟩
  rw [tensor, Finset.mul_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [map_intCast_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib]
  rw [← mul_assoc]
  congr 1
  simpa using congrArg (Rat.cast : ℚ → k) (hz (e b))

variable {M : Monodromy l Ω n} {f : ℕ → Mat (g + g) ℂ}

lemma hasRank_of_minors {S : Type} [Fintype S] (x : Tuple l g n → S → ℤ_[l]) {A m ρ : ℕ} (hm : 0 < m)
    (h : ∀ s : Fin (ρ + 1) → S, ¬∀ᶠ j in M.filter, ∃ c : ℕ, l ^ c ≤ M.scale j ^ A ∧
      ∀ v : Fin (ρ + 1) → ℤ_[l], (l : ℤ_[l]) ^ c • v ∈ span ℤ_[l] {w | ∃ γ ∈ M.powers m j, w = x γ ∘ s}) :
    HasRank M A ρ fun s γ => inclusion l (x γ s) := by
  classical
  have hl : l.Prime := Fact.out
  have key : ∀ᶠ j in M.filter, ∃ J : Finset S, J.card ≤ ρ ∧ ∀ s, ∃ a : S → ℤ_[l], ∀ γ ∈ M.powers m j,
      (l : ℤ_[l]) ^ Nat.log l (M.scale j ^ A) ∣ x γ s - ∑ k ∈ J, a k * x γ k := by
    filter_upwards [eventually_all.2 fun s => Ultrafilter.eventually_not.2 (h s),
      M.tendsto_scale.eventually_gt_atTop 0] with j hj hpos
    exact exists_coordinates x (M.powers m j) _ ρ fun s => not_forall.1 fun hs =>
      hj s ⟨_, Nat.pow_log_le_self l (by positivity), hs⟩
  obtain ⟨J, hJ⟩ := key.choice
  refine ⟨m, hm, fun j => (J j).image fun s γ => inclusion l (x γ s),
    hJ.mono fun j hj => Finset.card_image_le.trans hj.1, fun s => ⟨l, hJ.mono fun j hj => ?_⟩⟩
  obtain ⟨a, ha⟩ := hj.2 s
  refine ⟨∑ k ∈ J j, inclusion l (a k) • fun γ => inclusion l (x γ k),
    sum_mem fun k hk => smul_mem _ _ (subset_span (Finset.mem_image.2 ⟨k, hk, rfl⟩)), fun γ hγ => ?_⟩
  obtain ⟨u, hu⟩ := ha γ hγ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [← map_mul, ← map_sum, ← map_sub]
  rw [hu, norm_inclusion, norm_mul, norm_pow, PadicInt.norm_p, ← mul_assoc]
  refine (mul_le_of_le_one_right (by positivity) u.norm_le_one).trans ?_
  have := hl.pos
  rw [inv_pow, mul_inv_le_iff₀ (by positivity), ← pow_succ']
  exact_mod_cast (Nat.lt_pow_succ_log_self hl.one_lt _).le

theorem hasRank_tensor (hM : M.Bounds f d) (Θ : ℕ) :
    ∃ C : ℕ, ∀ (δ : ℕ) (source target : Fin δ → Fin (n + 1)) (B : Type) [Fintype B] (q : B → ℚ)
      (φ : B → Fin δ → Mat (g + g) ℤ) (T : Finset ℂ), 0 < δ → (∀ b a, IsHom Ω Ω (φ b a)) →
      (∀ s, tensor source target (fun b => (q b : ℂ)) φ (fun i => f i) s ∈ span ℚ (T : Set ℂ)) →
      HasRank M (Θ * (δ + 1)) (C * (δ + 1) ^ d * T.card)
        fun s γ => tensor source target (fun b => (q b : ℂ_[l])) φ (frame γ) s := by
  obtain ⟨C, hC⟩ := hM Θ
  refine ⟨C, fun δ source target B _ q φ T hδ hφ hT => ?_⟩
  obtain ⟨t, ψ, D, hD, hψ, he⟩ := exists_tensorCoord source target q hδ hφ
  obtain ⟨m, hm, h⟩ := hC δ t source target ψ hδ hψ
  have hle : span ℚ (Set.range (tensorCoord source target ψ fun i => f i)) ≤ span ℚ (T : Set ℂ) :=
    span_le.2 <| Set.range_subset_iff.2 fun s => by
      rw [he, ← zsmul_eq_mul]
      exact zsmul_mem (hT s) D
  refine (hasRank_of_minors (fun γ => tensorCoord source target ψ fun i => (γ i).val) hm
    fun s hs => ?_).of_mem_span fun s => ?_
  · exact Nat.not_succ_le_self _ ((h _ s hs).trans
      (Nat.mul_le_mul_left _ ((finrank_mono hle).trans (finrank_span_finset_le_card T))))
  · refine (smul_mem_iff _ (Int.cast_ne_zero (α := ℂ_[l]) |>.2 hD)).1
      (subset_span ⟨s, funext fun γ => ?_⟩)
    exact (tensorCoord_frame ..).symm.trans (he ..)

end MainClauses.AnabelianReciprocity.ProP.Count.Edges
