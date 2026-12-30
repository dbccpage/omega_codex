import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Blocks
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Projection.Forms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Projection
open Matrix MvPolynomial

variable {g : ℕ} {k : Type} [Field k]

theorem isLinearFamily_riemannSum (i : Fin 4) (a : Fin 4 → Level g 16)
    {F : (Level g 16 → k) → (Level g 16 → k) → Fin 4 → Level g 16 → k} (hi : ∀ θ v, F θ v i = v)
    (hF : ∀ θ v j, F θ v (i.succAbove j) = θ) : IsLinearFamily fun θ v => riemannSum (F θ v) a := by
  refine isLinearFamily_sum fun η => isLinearFamily_single
    (∏ j, X (a (i.succAbove j) + shift 16 8 η)) (a i + shift 16 8 η) fun θ v => ?_
  rw [Fin.prod_univ_succAbove _ i, mul_comm]
  simp only [hi, hF, map_prod, eval_X]

theorem isLinearFamily_riemannSums (a : Fin 4 → Level g 16) :
    (IsLinearFamily (k := k) fun θ v => riemannSum ![v, θ, θ, θ] a) ∧
    (IsLinearFamily (k := k) fun θ v => riemannSum ![θ, v, θ, θ] a) ∧
    (IsLinearFamily (k := k) fun θ v => riemannSum ![θ, θ, v, θ] a) ∧
    (IsLinearFamily (k := k) fun θ v => riemannSum ![θ, θ, θ, v] a) := by
  refine ⟨isLinearFamily_riemannSum 0 a (fun _ _ => rfl) ?_,
    isLinearFamily_riemannSum 1 a (fun _ _ => rfl) ?_,
    isLinearFamily_riemannSum 2 a (fun _ _ => rfl) ?_,
    isLinearFamily_riemannSum 3 a (fun _ _ => rfl) ?_⟩ <;> intro θ v j <;> fin_cases j <;> rfl

theorem isLinearSystem_isHadamardPair
    {S S' : (Level g 16 → k) → (Level g 16 → k) → (Fin 4 → Level g 16) → k}
    (hS : ∀ a, IsLinearFamily fun θ v => S θ v a) (hS' : ∀ a, IsLinearFamily fun θ v => S' θ v a) :
    IsLinearSystem fun θ v => IsHadamardPair (S θ v) (S' θ v) :=
  isLinearSystem_forall fun a => isLinearSystem_forall fun _ =>
    isLinearSystem_forall fun _ => (hS a).eq (hS' _)

theorem isLinearSystem_isTangent : IsLinearSystem (IsTangent (g := g) (R := k)) := by
  choose h₀ h₁ h₂ h₃ using isLinearFamily_riemannSums (g := g) (k := k)
  exact isLinearSystem_isHadamardPair (fun a => (h₀ a).add (h₁ a)) fun a => (h₂ a).add (h₃ a)

theorem isLinearSystem_isDeformation : IsLinearSystem (IsDeformation (g := g) (R := k)) := by
  choose h₀ h₁ h₂ h₃ using isLinearFamily_riemannSums (g := g) (k := k)
  have hsum (a) := (((h₀ a).add (h₁ a)).add (h₂ a)).add (h₃ a)
  have hcoord (a : Level g 16) : IsLinearFamily (k := k) fun _ v => v a :=
    isLinearFamily_single 1 a (by simp)
  exact (isLinearSystem_forall fun a => (hcoord (-a)).eq (hcoord a)).and
    (isLinearSystem_isHadamardPair hsum hsum)

theorem isZariskiOpen_isNondegenerate :
    IsZariskiOpen (IsNondegenerate : (Level g 16 → k) → Prop) := by
  change IsZariskiOpen fun θ => IsNondegenerate θ
  simp only [isNondegenerate_iff]
  refine isZariskiOpen_forall fun c => isZariskiOpen_forall fun χ => ?_
  rintro θ ⟨a, ha⟩
  refine ⟨classPart X c χ a, ?_⟩
  simp only [← classPart_map, Function.comp_def, eval_X]
  exact ⟨ha, fun _ h => ⟨a, h⟩⟩

theorem riemannSum_smul_all (c : k) (f₀ f₁ f₂ f₃ : Level g 16 → k) :
    riemannSum ![c • f₀, c • f₁, c • f₂, c • f₃] = c ^ 4 • riemannSum ![f₀, f₁, f₂, f₃] := by
  ext a
  simp only [riemannSum_eq_pairSum, pairSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem isTangent_smul_smul (c : k) (θ v : Level g 16 → k) (h : IsTangent θ v) :
    IsTangent (c • θ) (c • v) := by
  simp only [IsTangent, riemannSum_smul_all, ← smul_add]
  exact fun a m ha => congrArg (c ^ 4 * ·) (h a m ha)

theorem isDeformation_smul_smul (c : k) (θ q : Level g 16 → k) (h : IsDeformation θ q) :
    IsDeformation (c • θ) (c • q) := by
  simp only [IsDeformation, riemannSum_smul_all, ← smul_add]
  exact ⟨fun a => congrArg (c * ·) (h.1 a), fun a m ha => congrArg (c ^ 4 * ·) (h.2 a m ha)⟩

variable {θ v : Level g 16 → k}

theorem isTangent_self (h : IsNull θ) : IsTangent θ θ := fun a m ha => by
  simp only [Pi.add_apply, h.riemann a m ha]

theorem isDeformation_self (h : IsNull θ) : IsDeformation θ θ :=
  ⟨h.even, fun a m ha => by simp only [Pi.add_apply, h.riemann a m ha]⟩

theorem classPart_mul_classPart (θ θ' : Level g 16 → k) {c : Fin g → ZMod 2} (χ : Fin g → ZMod 2)
    {a b : Level g 16} (ha : parity a = c) (hb : parity b = c) :
    classPart θ c χ a * classPart θ' c χ b =
      ∑ ε, charSign χ ε * ∑ η, θ (a + shift 16 8 η) * θ' (b + shift 16 8 ε + shift 16 8 η) := by
  simp only [Finset.mul_sum]
  rw [classPart_apply, classPart_apply, if_pos ha, if_pos hb, Finset.sum_mul_sum, eq_comm,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => Fintype.sum_equiv (Equiv.addRight η) _ _ fun ε => ?_
  simp only [Equiv.coe_addRight, Nat.reduceDiv, charSign_add_right,
    shift_add (n := 16) (k := 8) rfl, add_assoc]
  linear_combination -(charSign χ ε * θ (a + shift 16 8 η) * θ' (b + (shift 16 8 ε + shift 16 8 η))) *
    charSign_mul_self (R := k) χ η

variable [IsAlgClosed k]

theorem exists_block_eq_mul (h2 : (2 : k) ≠ 0) (hθ : IsNull θ) (hn : IsNondegenerate θ)
    (hv : IsTangent θ v) (heven : ∀ a, v (-a) = v a) : ∃ r : k, ∀ s t,
      block (fun a b => v a * θ b + θ a * v b) 0 0 s t = r * block (fun a b => θ a * θ b) 0 0 s t := by
  obtain ⟨u, -, hu⟩ := nullsLift g 16 k θ (by norm_num) (by norm_num) h2 hθ
  have hun := hn.ascend (by norm_num) hu
  obtain ⟨w, hw⟩ := (isTangent_iff h2.isUnit hun hu v).1 hv
  have hw := block_eq_mul (T := fun a b => v a * θ b + θ a * v b) (by norm_num) hw 0 0
  obtain ⟨s₀, hs₀⟩ := isNondegenerate_iff.1 hun 0 0
  refine ⟨classPart w 0 0 s₀ / classPart u 0 0 s₀, fun s t => ?_⟩
  have hswap := block_swap 0 0 (fun a b => v a * θ b + θ a * v b) s₀ s (by norm_num)
  simp only [heven, hθ.even, hw] at hswap
  rw [hw, block_eq_mul (T := fun a b => θ a * θ b) (by norm_num) hu, div_mul_eq_mul_div,
    eq_div_iff hs₀]
  linear_combination classPart u 0 0 t * hswap

theorem exists_smul_eq_of_even (h2 : (2 : k) ≠ 0) (hθ : IsNull θ) (hn : IsNondegenerate θ)
    (hv : IsTangent θ v) (heven : ∀ a, v (-a) = v a) : ∃ c : k, c • θ = v := by
  obtain ⟨r, hr⟩ := exists_block_eq_mul h2 hθ hn hv heven
  have hsum (a b : Level g 16) (hab : parity a = parity b) :
      ∑ η, v (a + shift 16 8 η) * θ (b + shift 16 8 η) +
        ∑ η, θ (a + shift 16 8 η) * v (b + shift 16 8 η) =
          r * ∑ η, θ (a + shift 16 8 η) * θ (b + shift 16 8 η) := by
    obtain ⟨a, rfl⟩ := toLevel_surjective 16 a
    obtain ⟨b, rfl⟩ := toLevel_surjective 16 b
    rw [parity_toLevel (by norm_num), parity_toLevel (by norm_num)] at hab
    have hzero : toLevel 2 (a + b) = 0 := by
      rw [toLevel_add, hab]
      exact _root_.funext fun i => CharTwo.add_self_eq_zero (toLevel 2 b i)
    have hblock (T : Level g 16 → Level g 16 → k) := block_toLevel 0 T a b
    simp only [hzero, charSign_zero_left, one_mul] at hblock
    simpa only [hblock, Finset.sum_add_distrib] using hr (toLevel _ (a + b)) (toLevel _ (a - b))
  have hclass (c χ : Fin g → ZMod 2) (a b : Level g 16) :
      classPart v c χ a * classPart θ c χ b + classPart θ c χ a * classPart v c χ b =
        r * (classPart θ c χ a * classPart θ c χ b) := by
    by_cases ha : parity a = c
    swap
    · simp [classPart_apply, ha]
    by_cases hb : parity b = c
    swap
    · simp [classPart_apply, hb]
    simp only [classPart_mul_classPart _ _ χ ha hb]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    linear_combination charSign χ ε * hsum a (b + shift 16 8 ε)
      (ha.trans ((parity_add_shift ε (by norm_num) b).trans hb).symm)
  refine ⟨r / 2, eq_of_classPart_eq h2.isUnit ?_⟩
  ext c χ a
  obtain ⟨b, hb⟩ := isNondegenerate_iff.1 hn c χ
  rw [classPart_smul, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff h2]
  refine mul_left_cancel₀ (pow_ne_zero 2 hb) ?_
  linear_combination classPart θ c χ a * hclass c χ b b - 2 * classPart θ c χ b * hclass c χ a b

end MainClauses.AnabelianReciprocity.ProP.Family.Projection
