import Gln.ForMathlib.Entropy.Uniform
import Gln.ForMathlib.Probability.UniformLatticeBox

open Function Filter Discrete NumberField LatticeBox

noncomputable section

namespace HeightUpperBound

variable {Γ Γ' Δ G G' κ : Type} [AddCommGroup Γ]
  [AddCommGroup Γ'] [AddCommGroup G] [AddCommGroup G'] {e e' : ℝ} {φ : Γ → G} {ψ : Δ → Γ}
  {t : Δ → G} {E : SampleSpace → Γ} {D : SampleSpace → Δ}

theorem sqrt_entropy_le_add {α β γ : Type} {V : SampleSpace → α} {W : SampleSpace → β}
    {Z : SampleSpace → γ} (hV : IsLocal V) (hW : IsLocal W) (h : Z.FactorsThrough (pair V W)) :
    √(entropy Z) ≤ √(entropy V) + √(entropy W) := by
  grw [entropy_le_of_factorsThrough (hV.prodMk hW) h, entropy_pair_le hV hW]
  simp [Real.sqrt_le_iff, add_sq', entropy_nonneg, hV, hW, add_nonneg, mul_nonneg]

def HasSmallCarry (e : ℝ) (φ : Γ → G) (ψ : Δ → Γ) (t : Δ → G) : Prop :=
  ∀ ⦃E D⦄, Uniform (pair E D) → √(entropy (φ ∘ (E + ψ ∘ D) - (φ ∘ E + t ∘ D))) ≤ e

variable (φ ψ t) in
theorem isLocal_carry (hE : Uniform (pair E D)) : IsLocal (φ ∘ (E + ψ ∘ D) - (φ ∘ E + t ∘ D)) :=
  hE.isLocal.comp fun p => φ (p.1 + ψ p.2) - (φ p.1 + t p.2)

namespace HasSmallCarry

theorem mono (h : HasSmallCarry e φ ψ t) (he : e ≤ e') : HasSmallCarry e' φ ψ t :=
  fun _ _ hE => (h hE).trans he

theorem zero : HasSmallCarry 0 φ (0 : Δ → Γ) 0 := fun _ _ _ => by
  simp [Pi.zero_def, comp_def, Pi.add_def, entropy_const]

theorem addMonoidHom (χ : Γ →+ G) : HasSmallCarry 0 χ ψ (χ ∘ ψ) := fun _ _ _ => by
  simp [comp_def, Pi.add_def, Pi.zero_def, entropy_const]

theorem comp (h : HasSmallCarry e φ ψ t) {F : Type} [FunLike F G G'] [AddMonoidHomClass F G G']
    (T : F) : HasSmallCarry e (T ∘ φ) ψ (T ∘ t) := fun E D hE => by
  grw [← h hE]
  exact Real.sqrt_le_sqrt <| entropy_le_of_factorsThrough (isLocal_carry φ ψ t hE) fun _ _ eq => by
    simpa using congrArg T eq

theorem prod {φ' : Γ' → G'} {ψ' : Δ → Γ'} {t' : Δ → G'} (h : HasSmallCarry e φ ψ t)
    (h' : HasSmallCarry e' φ' ψ' t') :
    HasSmallCarry (e + e') (Prod.map φ φ') (fun d => (ψ d, ψ' d)) fun d => (t d, t' d) := by
  intro E D hE
  have fst : Uniform (pair (Prod.fst ∘ E) D) := hE.comp (isBalanced_fst.prodMap isBalanced_id)
  have snd : Uniform (pair (Prod.snd ∘ E) D) := hE.comp (isBalanced_snd.prodMap isBalanced_id)
  grw [← h fst, ← h' snd]
  exact sqrt_entropy_le_add (isLocal_carry φ ψ t fst) (isLocal_carry φ' ψ' t' snd) .rfl

end HasSmallCarry

variable {q m : ℕ} {τ : Δ → κ → ℤ}

variable (κ) in
def piIntCastHom (L : Type) [Field L] : (κ → ℤ) →+ κ → 𝓞 L := (Int.castAddHom (𝓞 L)).compLeft κ

def leastResidue (x : κ → ZMod q) (k : κ) : ℤ := (x k).cast

theorem abs_leastResidue_le [NeZero q] (x : κ → ZMod q) (k : κ) : |(leastResidue x k : ℝ)| ≤ q := by
  simpa [leastResidue, ← ZMod.natCast_val] using (x k).val_le

variable [Fintype κ]

abbrev cubeMod (q : ℕ) : (κ → ℤ) →+ κ → ZMod q := coordMod (Pi.basisFun ℤ κ) q

@[simp] theorem cubeMod_leastResidue (x : κ → ZMod q) : cubeMod q (leastResidue x) = x :=
  funext fun k => by simp [coordMod, leastResidue]

theorem leastResidue_eq : leastResidue = boxRep (q := q) (Pi.basisFun ℤ κ) := by
  ext
  simp [leastResidue, boxRep]

theorem leastResidue_injective : Injective (leastResidue : (κ → ZMod q) → κ → ℤ) :=
  LeftInverse.injective cubeMod_leastResidue

theorem uniformMod_leastResidue (dvd : m ∣ q) ⦃E : SampleSpace → κ → ZMod q⦄
    (hE : Uniform E) : UniformMod (Pi.basisFun ℤ κ) m (leastResidue ∘ E) :=
  leastResidue_eq (κ := κ) ▸ (uniformMod_boxRep _ hE hE.isLocal.independent_unit).mono dvd .rfl

theorem hasSmallCarry_leastResidue_of_abs_le [NeZero q] {K : ℝ} (hK : 1 ≤ K)
    (small : ∀ d k, K ^ 4 * |(τ d k : ℝ)| ≤ q) :
    HasSmallCarry (2 * √(Fintype.card κ) / K) leastResidue (cubeMod q ∘ τ) τ := fun E D hE => by
  let ω := Pi.basisFun ℤ κ
  let B := ⌊q / K ^ 4⌋₊
  have pos : 0 < K ^ 4 := by positivity
  have budget : K ^ 4 * B ≤ q := (le_div_iff₀' pos).1 (Nat.floor_le (by positivity))
  have short : CoordLE ω (τ ∘ D) B := fun o k => by
    simpa [ω, B, Int.natCast_floor_eq_floor (div_nonneg q.cast_nonneg pos.le), Int.le_floor,
      le_div_iff₀' pos] using small (D o) k
  let reduced := leastResidue ∘ (E + cubeMod q ∘ τ ∘ D)
  calc √(entropy (reduced - (leastResidue ∘ E + τ ∘ D)))
    _ = √(entropy (leastResidue ∘ E + τ ∘ D - reduced)) := by
        rw [← neg_sub]
        exact congrArg _ (entropy_comp_injective neg_injective)
    _ ≤ 2 * √(Fintype.card κ) / K := by
        simp only [reduced, leastResidue_eq]
        exact short.sqrt_entropy_carry_le hE.fst (hE.independent.comp id τ) hK budget

theorem hasSmallCarry_leastResidue_id [NeZero q] :
    HasSmallCarry (2 * √(Fintype.card κ)) (leastResidue (q := q)) id (leastResidue (κ := κ)) := by
  rw [← LeftInverse.comp_eq_id cubeMod_leastResidue, ← div_one (2 * _)]
  exact hasSmallCarry_leastResidue_of_abs_le le_rfl
    (by simpa only [one_pow, one_mul] using abs_leastResidue_le)

theorem eventually_factorsThrough_cubeMod [Finite Δ] (τ : Δ → κ → ℤ) :
    ∀ᶠ q : ℕ in atTop, τ.FactorsThrough (cubeMod q ∘ τ) := by
  have near : ∀ᶠ q : ℕ in atTop, ∀ d d' k, |τ d k - τ d' k| < q := by
    simpa only [eventually_all] using fun _ _ _ => tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [near] with q near d d' eq
  ext k
  have dvd : ↑q ∣ τ d k - τ d' k :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).1 (congrFun eq k).symm
  exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd dvd (near ..))

end HeightUpperBound
