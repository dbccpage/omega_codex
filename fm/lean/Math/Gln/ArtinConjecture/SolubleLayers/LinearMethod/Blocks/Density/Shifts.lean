import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.MeromorphicCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.WildEulerFactor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor
open Matrix (diagonal)
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Dens
open Chars Classical
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C G ι : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C] [CharZero C]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] [HasQuad K] {r R : Rad C} {φ : Kˣ →ₜ* G} {χ : Chars G C} {g : Chars G C → C} {w : Emb p K → C} {σ τ : Emb p K} {k : ℕ}

variable (φ w σ k χ) in
def wq : C := ∏ i ∈ Finset.range k, (w σ + lw φ σ χ + i)

variable (R φ w σ k) in
theorem isVectorFunctionOver_weightProd : IsVectorFunctionOver (hol G R) (wq φ · w σ k) := .prod _ fun _ => ((IsVectorFunctionOver.const _).add (isVectorFunctionOver_characterWeight φ R σ)).add (.const _)

theorem weightProd_ne_zero_of_mem (h : χ ∈ LargeIntegerWeightTwists φ w 0) : wq φ χ w σ k ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
  obtain ⟨n, h, e⟩ := h σ; rw [e]; norm_cast; omega

theorem Data.eventually_weight_add_ne_zero (D : Data φ r) (σ : Emb p K) (c : C) : ∀ᶠ χ in gen G R, lw φ σ χ + c ≠ 0 := by
  have h := (isVectorFunctionOver_characterWeight φ R σ).add (.const c)
  obtain ⟨n, n0, m⟩ := (((eventually_gt_atTop 0).filter_mono divisibleFilter_le_atTop).and (eventually_pow_mem_characterBall (D.x σ) R)).exists
  by_cases z : c = 0
  · exact h.gen_ne m (by simp [z, n0.ne', D.pos.ne'])
  · exact h.gen_ne (pow_mem m 0) (by rw [characterWeight_pow]; simpa)

theorem Data.eventually_weightProd_ne_zero (D : Data φ r) (w) (σ : Emb p K) (k) : ∀ᶠ χ in gen G R, wq φ χ w σ k ≠ 0 := by
  simp only [wq, Finset.prod_ne_zero_iff, eventually_all_finset, add_comm (w σ), add_assoc]
  exact fun _ _ => D.eventually_weight_add_ne_zero σ _

theorem shift_single {δ δ' : Kˣ →ₜ* Cˣ} : Shift (Pi.single σ k) δ' δ ↔ ∀ u, (δ' u : C) = δ u * algebraMap _ C (σ u) ^ k := by
  simp [Shift, Pi.single_apply]

variable (p2 : p ≠ 2) (F : Frame K) {δ low : Chars G C → Kˣ →ₜ* Cˣ} (h : IsGenOnBall R δ) (hw : ∀ χ σ, wt (δ χ) σ = w σ + lw φ σ χ)

def IsNeg {δ : Kˣ →ₜ* Cˣ} (b : Emb p K → H δ) : Prop := ∀ σ τ n η (e : Shift (Pi.single σ n) η δ), τ ≠ σ → b τ ∈ LinearMap.range (F.shift e)

include hw in
theorem wtPoly_eq {l} (ne : τ ≠ σ) (e : Shift (Pi.single τ k) (δ χ) l) : wtPoly l (Pi.single σ k) = wq φ χ w σ k := by
  rw [wtPoly, Fintype.prod_eq_single σ (by simp +contextual), wq, ← hw, e.wt_eq]; simp [ne]

include h in
theorem exists_low (τ : Emb p K) (k) : ∃ low, IsGenOnBall R low ∧ ∀ χ, Shift (Pi.single τ k) (δ χ) (low χ) :=
  ⟨fun χ => δ χ / emb C τ ^ k, IsGen.of_mono h (Pi.single τ (-k)) (by simp [mono, Pi.single_apply, div_eq_mul_inv]), fun χ => shift_single.2 (by simp)⟩

include p2 h hw

theorem exists_exp_sec (po : χ ∈ LargeIntegerWeightTwists φ w 0) (σ : Emb p K) :
    ∃ s : ∀ χ, H (δ χ), Sct R s ∧ ∀ ψ ∈ bl G R, lw φ σ ψ = lw φ σ χ → s ψ = F.exp _ σ := by
  obtain ⟨k, k0, hk⟩ := po σ
  obtain ⟨low, l, e⟩ := exists_low h σ k
  obtain ⟨s, _, a, -, b⟩ := IsGen.exists_exp F p2 l e k0
  exact ⟨s, a, fun ψ m q => (b ψ m).2 (by simpa [hw, q, hk] using (e ψ).wt_eq σ)⟩

theorem exists_frames {y χ'} (hy : y ∈ bl G R) (l : IsGenOnBall R low) (ne : τ ≠ σ) (e₁ : ∀ χ, Shift (Pi.single τ k) (δ χ) (low χ))
    (e₂ : ∀ χ, Shift (Pi.single σ k) (δ (χ * y)) (low χ)) (m : χ ∈ bl G R) (po : χ ∈ LargeIntegerWeightTwists φ w 0) (m' : χ' ∈ bl G R) (same : lw φ τ χ' = lw φ τ χ)
    {n : Emb p K → ℕ} (neg : ∀ ρ, w ρ + lw φ ρ (χ' * y) = -n ρ) {b : Emb p K → H (δ (χ' * y))} (hb : IsNeg F b) (a) :
    ∃ (s₁ : ∀ χ, H (δ χ)) (s₂ : ∀ χ, H (δ (χ * y))), (Sct R s₁ ∧ Sct R s₂ ∧ ∀ ψ ∈ bl G R,
      F.shift (e₁ ψ) (s₁ ψ) = (if a = τ then lw φ τ ψ - lw φ τ χ else 1) • F.shift (e₂ ψ) (s₂ ψ)) ∧ s₁ χ = F.exp _ a ∧ s₂ χ' = b a := by
  have w1 (ψ ρ) := (hw _ _).symm.trans ((e₁ ψ).wt_eq ρ)
  have w2 (ψ ρ) := (hw _ _).symm.trans ((e₂ ψ).wt_eq ρ)
  have wτ (ψ) : wt (low ψ) τ + n τ = lw φ τ ψ - lw φ τ χ := by
    have := w2 χ' τ
    rw [neg, Pi.single_eq_of_ne ne, Nat.cast_zero] at this
    linear_combination w1 χ' τ - w1 ψ τ - this - same
  have wσ : w σ + lw φ σ χ' = -(n σ + k : ℕ) := by
    rw [Nat.cast_add, neg_add, ← neg, w2, w1]; simp [ne]
  have lt : n τ < k := by
    obtain ⟨j, j0, e⟩ := po τ
    have : j + n τ = k := Nat.cast_injective (R := C) (by rw [Nat.cast_add, ← e, w1, add_right_comm, wτ]; simp)
    omega
  have Q (ψ) := wtPoly_eq hw ne (e₁ ψ)
  have q : wtPoly (low χ) (Pi.single σ k) ≠ 0 := (Q χ).trans_ne (weightProd_ne_zero_of_mem po)
  have q' : wtPoly (low χ') (Pi.single σ k) ≠ 0 := (Q χ').trans_ne (Finset.prod_ne_zero_iff.2 fun i hi => by
    rw [wσ, Ne, neg_add_eq_zero, Nat.cast_inj]; have := Finset.mem_range.1 hi; omega)
  have hQ : IsVectorFunctionOver (hol G R) fun χ => wtPoly (low χ) (Pi.single σ k) := by simpa only [Q] using isVectorFunctionOver_weightProd R φ w σ k
  have ext {χ} (m : χ ∈ bl G R) := h.toIsFam.exists_sec p2 m (offCollisions_of_mem_characterBall h m).2
  let Pr (s₁ : ∀ χ, H (δ χ)) (s₂ : ∀ χ, H (δ (χ * y))) := Sct R s₁ ∧ Sct R s₂ ∧ ∀ ψ ∈ bl G R,
      F.shift (e₁ ψ) (s₁ ψ) = (if a = τ then lw φ τ ψ - lw φ τ χ else 1) • F.shift (e₂ ψ) (s₂ ψ)
  suffices (∃ s₁ s₂, Pr s₁ s₂ ∧ s₁ χ = F.exp _ a) ∧ ∃ s₁ s₂, Pr s₁ s₂ ∧ s₂ χ' = b a by
    obtain ⟨⟨s₁, s₂, ⟨a₁, a₂, u⟩, v⟩, t₁, t₂, ⟨b₁, b₂, u'⟩, v'⟩ := this
    obtain ⟨θ, hθ, t1, t0⟩ : ∃ θ : Chars G C → C, IsVectorFunctionOver (hol G R) θ ∧ θ χ = 1 ∧ θ χ' = 0 := by
      refine ⟨_, ((isVectorFunctionOver_characterWeight φ R σ).sub (.const (lw φ σ χ'))).mul (.const (lw φ σ χ - lw φ σ χ')⁻¹), mul_inv_cancel₀ ?_, by simp⟩
      obtain ⟨j, j0, e⟩ := po σ
      rw [← add_sub_add_left_eq_sub _ _ (w σ), e, wσ, sub_neg_eq_add]; norm_cast; omega
    have hθ' := (IsVectorFunctionOver.const 1).sub hθ
    refine ⟨_, _, ⟨IsSec.add (hθ.section_or_supercuspidal a₁) (hθ'.section_or_supercuspidal b₁), IsSec.add (hθ.section_or_supercuspidal a₂) (hθ'.section_or_supercuspidal b₂), fun ψ m => ?_⟩, by simp [t1, v], by simp [t0, v']⟩
    simp only [map_add, map_smul, u ψ m, u' ψ m]; module
  obtain rfl | aτ := eq_or_ne a τ
  · simp only [Pr, if_true]
    constructor
    · obtain ⟨u, v, hu, hv, e⟩ := IsGen.exists_exp F p2 l e₁ lt
      rw [← (e χ m).2 (by rw [wτ, sub_self])]
      exact exists_partner p2 F l e₁ e₂ hQ q hu hv fun ψ m => by rw [(e ψ m).1, wτ]
    obtain ⟨s, hs, s0⟩ := ext (mul_mem m' hy) (b a)
    obtain ⟨t, ht, e⟩ := IsGen.exists_shift_eq F p2 l e₁ (IsSec.shift (section_mul_right hs hy) F e₂)
    obtain ⟨f, hf, f0, ef⟩ : ∃ f : Chars G C → C, IsVectorFunctionOver (hol G R) f ∧ f χ' ≠ 0 ∧ ∀ ψ, wtPoly (low ψ) (Pi.single a k) = (lw φ a ψ - lw φ a χ) * f ψ := by
      refine ⟨fun ψ => ∏ i ∈ (Finset.range k).erase (n a), (lw φ a ψ - lw φ a χ - n a + i),
        .prod _ fun _ => (((isVectorFunctionOver_characterWeight φ R a).sub (.const _)).sub (.const _)).add (.const _), by simp [Finset.prod_eq_zero_iff, same, neg_add_eq_zero], fun ψ => ?_⟩
      rw [wtPoly, Fintype.prod_eq_single a (by simp +contextual), Pi.single_eq_same, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 lt)]
      simp only [← wτ, add_sub_cancel_right]
    refine ⟨_, _, ⟨(IsVectorFunctionOver.const (f χ')⁻¹).section_or_supercuspidal ht, (IsVectorFunctionOver.const (f χ')⁻¹).section_or_supercuspidal (hf.section_or_supercuspidal (section_mul_right hs hy)), fun ψ m => ?_⟩, (inv_smul_smul₀ f0 _).trans s0⟩
    simp only [map_smul, e ψ m, ef]; module
  have src {χ} (m : χ ∈ bl G R) (q : wtPoly (low χ) (Pi.single σ k) ≠ 0) (v) : ∃ s₁ s₂, Pr s₁ s₂ ∧ s₁ χ = v := by
    obtain ⟨s, hs, rfl⟩ := ext m v
    exact exists_partner p2 F l e₁ e₂ hQ q hs (hs.shift F e₁) fun _ _ => by rw [if_neg aτ, one_smul]
  refine ⟨src m q _, ?_⟩
  obtain ⟨up, u₂⟩ : ∃ up, Shift (Pi.single τ k) up (δ (χ' * y)) := ⟨δ (χ' * y) * emb C τ ^ k, shift_single.2 (by simp)⟩
  have u₁ : Shift (Pi.single σ k) up (δ χ') := fun u => by rw [u₂, e₂, e₁, mul_right_comm]
  have u : Shift (Pi.single σ k + Pi.single τ k) up (low χ') := fun u => by
    rw [u₂, e₂]; simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, map_mul, mul_assoc]
  obtain ⟨v, hv⟩ := hb τ a k up u₂ aτ
  obtain ⟨s₁, s₂, pr, e⟩ := src m' q' (F.shift u₁ v)
  refine ⟨s₁, s₂, pr, (F.shift_bijective p2 (e₂ χ') q'.isUnit).1 ?_⟩
  rw [← hv, F.shift_shift _ _ u, ← F.shift_shift (e₁ χ') u₁ u, ← e, pr.2.2 χ' m', if_neg aτ, one_smul]

theorem Coord.exists_shift (c : Coord R δ g) (g0 : ∀ᶠ χ in gen G R, g χ ≠ 0) (D : Data φ r) {y} (hy : y ∈ bl G R) (ne : τ ≠ σ)
    (e : ∀ χ u, δ (χ * y) u * algebraMap _ C (τ u) ^ k = δ χ u * algebraMap _ C (σ u) ^ k) :
    ∃ A : Chars G C → Matrix (Emb p K) (Emb p K) C, IsVectorFunctionOver (hol G R) A ∧
      (∃ κ : Emb p K → C, (∀ a, κ a ≠ 0) ∧ ∀ χ ∈ bl G R, χ ∈ LargeIntegerWeightTwists φ w 0 → χ * y ∈ LargeIntegerWeightTwists φ w 0 →
        A χ * c.mat χ (F.exp _) = c.mat (χ * y) (F.exp _) * diagonal fun a => g χ ^ 2 * wq φ χ w σ k * κ a) ∧
      (∃ (d : Chars G C → C) (N : ℕ), IsVectorFunctionOver (hol G R) d ∧ ∀ χ ∈ bl G R,
        (A χ).det * d χ = (g (χ * y) ^ 2 * wq φ (χ * y) w τ k * (g χ ^ 2 * wq φ χ w σ k)) ^ N) ∧
      ∀ χ ∈ bl G R, χ ∈ LargeIntegerWeightTwists φ w 0 → ∀ χ' ∈ bl G R, lw φ τ χ' = lw φ τ χ → ∀ χ'', χ' * y = χ'' → ∀ n : Emb p K → ℕ, (∀ ρ, w ρ + lw φ ρ χ'' = -n ρ) →
        ∀ b : Emb p K → H (δ χ''), IsNeg F b → ∃ S T, IsVectorFunctionOver (hol G R) S ∧ IsVectorFunctionOver (hol G R) T ∧ S χ = c.mat χ (F.exp _) ∧ T χ' = c.mat χ'' b ∧
        ∀ ψ ∈ bl G R, wq φ ψ w σ k ≠ 0 → A ψ * S ψ = T ψ * diagonal fun a => g ψ ^ 2 * wq φ ψ w σ k * if a = τ then lw φ τ ψ - lw φ τ χ else 1 := by
  obtain ⟨low, l, e₁⟩ := exists_low h τ k
  have e₂ (χ) : Shift (Pi.single σ k) (δ (χ * y)) (low χ) := shift_single.2 fun u =>
    mul_right_cancel₀ (by simp) ((e χ u).trans (by rw [shift_single.1 (e₁ χ), mul_right_comm]))
  obtain ⟨A, hA, a⟩ := c.exists_matrix (c.right hy) p2 F l e₁ e₂
  obtain ⟨A', hA', a'⟩ := (c.right hy).exists_matrix c p2 F l e₂ e₁
  have rm (χ v) : (c.right hy).mat χ v = c.mat (χ * y) v := rfl
  simp only [wtPoly_eq hw ne (e₁ _), wtPoly_eq hw ne.symm (e₂ _), rm] at a a'
  refine ⟨A, hA, ?_, ⟨_, Fintype.card (Emb p K), .det hA'.entry, fun χ m => sub_eq_zero.1 ?_⟩, ?_⟩
  · obtain ⟨κ, κ0, hκ⟩ : ∃ κ : (Emb p K → ℕ) → Emb p K → C, (∀ k a, κ k a ≠ 0) ∧
        ∀ k (δ δ' : Kˣ →ₜ* Cˣ) (h : Shift k δ' δ) a, Pos δ a → F.shift h (F.exp δ' a) = κ k a • F.exp δ a := by
      refine ⟨_, fun k a => ?_, fun k _ _ h a => F.shift_exp p2 h⟩
      simp +contextual [Finset.prod_eq_zero_iff, F.per_eq_zero p2]
    refine ⟨fun a => κ (Pi.single τ k) a / κ (Pi.single σ k) a, by simp [κ0], fun χ m po po' => a χ m (weightProd_ne_zero_of_mem po) _ _ _ fun ρ => ?_⟩
    have : Pos (low χ) ρ := by
      obtain rfl | ρτ := eq_or_ne ρ τ
      · exact (po' ρ).imp fun _ h => ⟨h.1, by rw [← h.2, ← hw, (e₂ χ).wt_eq]; simp [ne]⟩
      · exact (po ρ).imp fun _ h => ⟨h.1, by rw [← h.2, ← hw, (e₁ χ).wt_eq]; simp [ρτ]⟩
    rw [hκ _ _ _ _ _ this, hκ _ _ _ _ _ this, smul_smul, div_mul_cancel₀ _ (κ0 _ _)]
  · have s (σ) := (c.hg.pow 2).mul (isVectorFunctionOver_weightProd R φ w σ k)
    refine (((IsVectorFunctionOver.det hA.entry).mul (.det hA'.entry)).sub ((((s τ).right hy).mul (s σ)).pow _)).eq_zero (Eventually.frequently ?_) m
    filter_upwards [g0, gen_mem G R, D.eventually_weightProd_ne_zero w σ k, gen_right hy (D.eventually_weightProd_ne_zero w τ k)] with χ z m q q'
    obtain ⟨b⟩ := (offCollisions_of_mem_characterBall h m).nonempty_basis p2
    choose v hv using fun a => (F.shift_bijective p2 (e₂ χ) ((wtPoly_eq hw ne (e₁ χ)).trans_ne q).isUnit).2 (F.shift (e₁ χ) (b a))
    have h1 := congrArg Matrix.det (a χ m q b v (fun _ => 1) (by simp [hv]))
    have h2 := congrArg Matrix.det (a' χ m q' v b (fun _ => 1) (by simp [hv]))
    simp only [Matrix.det_mul, Matrix.det_diagonal, mul_one, Finset.prod_const, Finset.card_univ] at h1 h2
    apply mul_left_cancel₀ (c.det_ne m z b)
    linear_combination (A' χ).det * h1 + (g χ ^ 2 * wq φ χ w σ k) ^ Fintype.card (Emb p K) * h2
  rintro χ m po χ' m' same _ rfl n neg b hb
  choose s t pr s0 t0 using exists_frames p2 F h hw hy l ne e₁ e₂ m po m' same neg hb
  exact ⟨_, _, c.sc_mat fun a => (pr a).1, (c.right hy).sc_mat fun a => (pr a).2.1, by simp only [s0], by simp only [t0, rm],
    fun ψ m q => a ψ m q _ _ _ fun a => (pr a).2.2 ψ m⟩

end ArtinSoluble.L.Blk.Dens
