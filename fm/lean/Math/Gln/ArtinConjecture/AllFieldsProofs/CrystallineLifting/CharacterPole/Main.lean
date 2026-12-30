import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CharacterPole.FrobeniusRoot
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CharacterPole.Descent
open PadicHodge hiding io
open ArtinSoluble.P ArtinSoluble.P.DeRhamPeriods₂
open scoped TensorProduct
noncomputable section
namespace ArtinAllFieldsProofs.CharacterPoleDescent
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Γ p)} {μ ν : Γ p → (Qp p)ˣ}

theorem isChar_mul (h : IsChar H μ) (k : IsChar H ν) : IsChar H (μ * ν) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · simp only [Pi.mul_apply, h.1 a ha b hb, k.1 a ha b hb]; exact mul_mul_mul_comm _ _ _ _
  · simpa only [Pi.mul_apply, Units.val_mul] using h.2.fun_mul k.2

theorem isChar_zpow (h : IsChar H μ) (n : ℤ) : IsChar H (μ ^ n) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · simp only [Pi.pow_apply, h.1 a ha b hb, mul_zpow]
  · simpa only [Pi.pow_apply, Units.val_zpow_eq_zpow_val] using h.2.zpow₀ n fun g _ => Or.inl (μ g).ne_zero

theorem isChar_inv (h : IsChar H μ) : IsChar H μ⁻¹ := by simpa using isChar_zpow h (-1)

theorem isChar_conj (h : IsChar H μ) (s : Γ p) (hs : ∀ g ∈ H, s⁻¹ * g * s ∈ H) :
    IsChar H (fun g => μ (s⁻¹ * g * s)) :=
  ⟨fun a ha b hb => by rw [← h.1 _ (hs a ha) _ (hs b hb)]; congr 1; group,
    h.2.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn fun g hg => hs g hg⟩

theorem isChar_of_isRep_rank_one (h : IsRepL H (dgL fun _ : Fin 1 => μ)) : IsChar H μ := by
  have e : ArtinSoluble.P.Slope.chr (dgL fun _ : Fin 1 => μ) = μ := funext fun g => Units.ext (by
    rw [ArtinSoluble.P.Slope.val_chr]; simp [dgL])
  exact e ▸ ArtinSoluble.P.Slope.isChar h

theorem pole_class (K : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] K] (hH : H = K.fixingSubgroup)
    (s : Γ p) (hs : ∀ g ∈ H, s⁻¹ * g * s ∈ H)
    (χ v₁ v₀ : Γ p → (Qp p)ˣ) (crys : Crys H (dgL fun _ : Fin 1 => χ)) (vχ : ∀ g ∈ H, (χ g : Qp p) ∈ K)
    (ht1 : HasHT H (dgL fun _ : Fin 1 => χ) 1 {-1}) (hts : HasHT H (dgL fun _ : Fin 1 => χ) s {0})
    (root : EichlerShimuraIwahori.HasFrobeniusMatrix H (dgL fun _ : Fin 1 => χ) 2 (Matrix.scalar (Fin 1) (p : Qp p)⁻¹))
    (r₁ : IsRepL H (dgL fun _ : Fin 1 => v₁)) (i₁ : ∀ g ∈ H, Deg g 0 0 → v₁ g = 1) (vv₁ : ∀ g ∈ H, (v₁ g : Qp p) ∈ K)
    (r₀ : IsRepL H (dgL fun _ : Fin 1 => v₀)) (i₀ : ∀ g ∈ H, Deg g 0 0 → v₀ g = 1) (vv₀ : ∀ g ∈ H, (v₀ g : Qp p) ∈ K)
    (a a₁ a₀ : ℤ) (wt : ℕ) (neg : 0 < a + a₁ + wt - a₀) (ne : 2 * a₁ + (wt : ℤ) - 2 * a₀ ≠ 0) :
    ∃ (b : BdRScalarExtension p) (c : Γ p → Qp p) (Ω : ℂ_[p]),
      Pole H ((χ * (fun g => χ (s⁻¹ * g * s))⁻¹) ^ a * (epsL ^ a₁ * v₁ * χ ^ (wt : ℤ)) * (epsL ^ a₀ * v₀)⁻¹) 1
          (-(a + a₁ + wt - a₀)) b c Ω ∧
        b ∈ Submodule.span ℤ_[p] {z : BdRScalarExtension p | ∃ x ∈ K, ∃ y : BdR p, z = x ⊗ₜ y} ∧ (∀ g ∈ H, c g ∈ K) ∧
        c ∉ B1 H (ofChar ((χ * (fun g => χ (s⁻¹ * g * s))⁻¹) ^ a * (epsL ^ a₁ * v₁ * χ ^ (wt : ℤ)) * (epsL ^ a₀ * v₀)⁻¹)) := by
  have ho : IsOpen (H : Set (Γ p)) := r₁.1
  have cχ : IsChar H χ := isChar_of_isRep_rank_one crys.1
  have cc := isChar_conj cχ s hs
  have ce : IsChar H (epsL (p := p)) := PadicPeriodWeights.isChar_eps
  have c₁ := isChar_of_isRep_rank_one r₁
  have c₀ := isChar_of_isRep_rank_one r₀
  have cm := isChar_mul cχ (isChar_inv cc)
  have cN := isChar_mul (isChar_mul (isChar_zpow ce a₁) c₁) (isChar_zpow cχ (wt : ℤ))
  have c0 := isChar_mul (isChar_zpow ce a₀) c₀
  have cη := isChar_mul (isChar_mul (isChar_zpow cm a) cN) (isChar_inv c0)
  have hdg : ∀ g ∈ H, ((dgL fun _ : Fin 1 => χ) g).val 0 0 = (χ g : Qp p) := fun g _ => by simp [dgL]
  have wχ1 : ArtinSoluble.P.wt χ 1 = 1 := by simpa using weight_eq_neg_of_hodgeTateWeight ho cχ hdg ht1
  have wχs : ArtinSoluble.P.wt χ s = 0 := by simpa using weight_eq_neg_of_hodgeTateWeight ho cχ hdg hts
  have wc : ArtinSoluble.P.wt (fun g => χ (s⁻¹ * g * s)) 1 = 0 := by
    have : wtHom (fun g => padicLogarithm ((χ (s⁻¹ * g * s) : (Qp p)ˣ) : Qp p)) 1 = wtHom (fun g => padicLogarithm (χ g : Qp p)) (1 * s) :=
      wtHom_conj (l := fun g => padicLogarithm (χ g : Qp p)) s
    rw [one_mul] at this
    exact this.trans wχs
  have w0 : ∀ v : Γ p → (Qp p)ˣ, IsChar H v → (∀ g ∈ H, Deg g 0 0 → v g = 1) → ArtinSoluble.P.wt v 1 = 0 := fun v hv iv =>
    HasWt.wt_eq ((PadicPeriodWeights.isHom_log hv ho).hasWt_unram ho fun g hg d => by simp [logOf, iv g hg d])
  have wη : ArtinSoluble.P.wt ((χ * (fun g => χ (s⁻¹ * g * s))⁻¹) ^ a * (epsL ^ a₁ * v₁ * χ ^ (wt : ℤ)) * (epsL ^ a₀ * v₀)⁻¹) 1
      = ((a + a₁ + wt - a₀ : ℤ) : Qp p) := by
    rw [wt_mul ho (isChar_mul (isChar_zpow cm a) cN) (isChar_inv c0), wt_mul ho (isChar_zpow cm a) cN, wt_inv ho c0,
      wt_zpow ho cm, wt_mul ho cχ (isChar_inv cc), wt_inv ho cc,
      wt_mul ho (isChar_mul (isChar_zpow ce a₁) c₁) (isChar_zpow cχ (wt : ℤ)), wt_mul ho (isChar_zpow ce a₁) c₁,
      wt_zpow ho cχ, wt_zpow ho ce, wt_mul ho (isChar_zpow ce a₀) c₀, wt_zpow ho ce, wt_eps,
      wχ1, wc, w0 v₁ c₁ i₁, w0 v₀ c₀ i₀]
    push_cast
    ring
  obtain ⟨b, c, Ω, P⟩ := exists_pole (n := -(a + a₁ + wt - a₀)) (s := 1) ho cη (by omega) (by rw [wη]; push_cast; ring)
  have hK : ∀ g ∈ H,
      ((((χ * (fun g => χ (s⁻¹ * g * s))⁻¹) ^ a * (epsL ^ a₁ * v₁ * χ ^ (wt : ℤ)) * (epsL ^ a₀ * v₀)⁻¹ :
        Γ p → (Qp p)ˣ) g : (Qp p)ˣ) : Qp p) ∈ K := fun g hg => by
    have he : ((epsL g : (Qp p)ˣ) : Qp p) ∈ K := K.algebraMap_mem _
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
    exact mul_mem (mul_mem (zpow_mem (mul_mem (vχ g hg) (inv_mem (vχ _ (hs g hg)))) a)
      (mul_mem (mul_mem (zpow_mem he a₁) (vv₁ g hg)) (zpow_mem (vχ g hg) (wt : ℤ))))
      (inv_mem (mul_mem (zpow_mem he a₀) (vv₀ g hg)))
  obtain ⟨b', c', Ω', P', hb, hc⟩ := descend K hH hK P
  refine ⟨b', c', Ω', P', hb, hc, fun hB => ?_⟩
  obtain ⟨per, -⟩ := poles_independent (ι := Unit) (s := fun _ => (1 : Γ p)) ho cη (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => P') (a := fun _ => 1) (by simpa using hB) (fun e => one_ne_zero (congrFun e ()))
  obtain ⟨g₀, hg₀, f, f0, dg⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open ho
  have rd := residueDegreeDvd_of_degree hg₀ f0 dg
  obtain ⟨pu, hpu⟩ : ∃ pu : (Qp p)ˣ, (pu : Qp p) = (p : Qp p) := ⟨Units.mk0 _ (NeZero.ne _), rfl⟩
  have hχ : HasFrobeniusRootPeriod H χ (f * 2) (pu⁻¹ ^ f) := by
    rw [mul_comm]
    exact (rt_of_frobenius_scalar (c := pu⁻¹) (by rw [Units.val_inv_eq_inv_val, hpu]; exact root)).pow_root f
  have hcj := hχ.conj s hs
  have he : HasFrobeniusRootPeriod H epsL (f * 2) (pu ^ (f * 2))⁻¹ := hasFrobeniusRootPeriod_cyclotomic pu hpu _
  have h₁ := (hasFrobeniusRootPeriod_unramified r₁ i₁ rd hg₀ dg).pow_root 2
  have h₀ := (hasFrobeniusRootPeriod_unramified r₀ i₀ rd hg₀ dg).pow_root 2
  have R := ((((hχ.mul hcj.inv).zpow a).mul (((he.zpow a₁).mul h₁).mul (hχ.zpow (wt : ℤ)))).mul ((he.zpow a₀).mul h₀).inv).eq_one
    ho rd per
  have N := congrArg (fun u : (Qp p)ˣ => ‖(u : Qp p)‖) R
  simp only [mul_inv_cancel, one_zpow, one_mul, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, Units.val_one, norm_mul, norm_zpow, norm_inv, norm_pow, norm_one, hpu,
    PadicPeriodWeights.norm_eq c₁ ho hg₀, PadicPeriodWeights.norm_eq c₀ ho hg₀, one_pow, mul_one] at N
  have q0 : 0 < ‖(p : Qp p)‖ := norm_pos_iff.2 (NeZero.ne _)
  have q1 : ‖(p : Qp p)‖ ≠ 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), norm_algebraMap']; exact Padic.norm_p_lt_one.ne
  have : ‖(p : Qp p)‖ ^ (-(f : ℤ) * (2 * a₁ + wt - 2 * a₀)) = 1 := by
    rw [← N]
    simp only [← zpow_natCast, ← zpow_neg, ← zpow_mul, inv_zpow', ← zpow_add₀ q0.ne']
    congr 1
    push_cast
    ring
  rcases mul_eq_zero.1 ((zpow_eq_one_iff_right₀ q0.le q1).1 this) with h | h <;> omega

end ArtinAllFieldsProofs.CharacterPoleDescent
