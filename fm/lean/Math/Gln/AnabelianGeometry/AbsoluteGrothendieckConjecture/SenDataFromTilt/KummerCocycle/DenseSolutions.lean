import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CyclotomicKernelFixedField.FixedElements

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem bd_smul_add (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x + y) = σ • x + σ • y :=
  map_add (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x y

theorem bd_smul_sub (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x - y) = σ • x - σ • y :=
  map_sub (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x y

theorem bd_smul_inv (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : σ • x⁻¹ = (σ • x)⁻¹ :=
  map_inv₀ (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x

theorem bd_ι_mem (a : ℤ_[p]) : (rankOneBaseCp p).ι a ∈ completedMaxUnramified p :=
  algebraMap_mem_completedMaxUnramified (a : ℚ_[p])

theorem bd_stab (m : ℕ) (hm : 1 ≤ m) (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ m) = 1) (σ : padicInertiaSubgroup p)
    (x : ℂ_[p]) (hx : x ∈ AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicLayer p ζ) :
    σ • x ∈ AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicLayer p ζ ∧ (σ ∈ cyclotomicCharKer p → σ • x = x) := by
  have : Fact (1 < p ^ m) := ⟨Nat.one_lt_pow (by omega) hp.out.one_lt⟩
  unfold AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicLayer at hx ⊢
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [inertiaCyclotomicChar_cyc m x hζ σ]
    refine ⟨pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _, fun hσ => ?_⟩
    have h1 : inertiaCyclotomicChar p σ = 1 := hσ
    rw [h1, Units.val_one, map_one, ZMod.val_one, pow_one]
  | algebraMap r =>
    have hfix : σ • (algebraMap (completedMaxUnramified p) ℂ_[p] r) = algebraMap (completedMaxUnramified p) ℂ_[p] r :=
      completedMaxUnramified_fix σ _ r.2
    exact ⟨by rw [hfix]; exact IntermediateField.algebraMap_mem _ r, fun _ => hfix⟩
  | add x y _ _ hx hy =>
    rw [bd_smul_add]
    exact ⟨add_mem hx.1 hy.1, fun hσ => by rw [hx.2 hσ, hy.2 hσ]⟩
  | inv x _ hx =>
    rw [bd_smul_inv]
    exact ⟨inv_mem hx.1, fun hσ => by rw [hx.2 hσ]⟩
  | mul x y _ _ hx hy =>
    rw [padicInertiaSubgroup_smul_mul]
    exact ⟨mul_mem hx.1 hy.1, fun hσ => by rw [hx.2 hσ, hy.2 hσ]⟩

theorem bd_onto (γ : padicInertiaSubgroup p)
    (hinj : ∀ o : ℂ_[p], isFixedBySubgroup p (cyclotomicCharKer p) o →
      (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p γ) * γ • o = o → o = 0)
    (m : ℕ) (hm : 1 ≤ m) (ζ : ℂ_[p]) (hζ : IsPrimitiveRoot ζ (p ^ m))
    (z : ℂ_[p]) (hz : z ∈ AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicLayer p ζ) :
    ∃ y ∈ AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicLayer p ζ, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p γ) * γ • y - y = z := by
  set E := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicLayer p ζ with hE
  have hfd : FiniteDimensional (completedMaxUnramified p) E := ((AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicTowerProperties_holds p).2.1 m hm ζ hζ).1
  set a := (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p γ) with ha
  have haE : a ∈ E := IntermediateField.algebraMap_mem E ⟨a, bd_ι_mem _⟩
  have hstab := fun (σ : padicInertiaSubgroup p) (x : ℂ_[p]) (hx : x ∈ E) =>
    bd_stab m hm ζ hζ.pow_eq_one σ x hx
  let T : E →ₗ[completedMaxUnramified p] E :=
    { toFun := fun x => ⟨a * γ • (x : ℂ_[p]) - x, sub_mem (mul_mem haE (hstab γ x x.2).1) x.2⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        show a * γ • ((x : ℂ_[p]) + y) - (x + y) = (a * γ • (x : ℂ_[p]) - x) + (a * γ • (y : ℂ_[p]) - y)
        rw [bd_smul_add]
        ring
      map_smul' := by
        intro r x
        apply Subtype.ext
        show a * γ • ((r : ℂ_[p]) * x) - (r : ℂ_[p]) * x = (r : ℂ_[p]) * (a * γ • (x : ℂ_[p]) - x)
        rw [padicInertiaSubgroup_smul_mul, completedMaxUnramified_fix γ _ r.2]
        ring }
  have hinjT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : a * γ • (x : ℂ_[p]) - x = 0 := congrArg Subtype.val hx
    apply Subtype.ext
    exact hinj x (fun σ hσ => (hstab σ x x.2).2 hσ) (sub_eq_zero.1 h0)
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp hinjT) ⟨z, hz⟩
  exact ⟨y, y.2, congrArg Subtype.val hy⟩

theorem bd_dense (γ : padicInertiaSubgroup p)
    (hinj : ∀ o : ℂ_[p], isFixedBySubgroup p (cyclotomicCharKer p) o →
      (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p γ) * γ • o = o → o = 0)
    (e : ℂ_[p]) (he : isFixedBySubgroup p (cyclotomicCharKer p) e) (ε : ℝ) (hε : 0 < ε) :
    ∃ e' y' : ℂ_[p], ‖e - e'‖ < ε ∧ isFixedBySubgroup p (cyclotomicCharKer p) y' ∧
      (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p γ) * γ • y' - y' = e' := by
  obtain ⟨m, hm, z, hzK, hz⟩ := AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂.ax_exists_cyclotomic_approx_of_fixed (compatRootOfUnity p)
    (fun m _ => compatRootOfUnity_prim m) e he (ε / 2) (half_pos hε)
  obtain ⟨y, hyK, hy⟩ := bd_onto γ hinj m hm _ (compatRootOfUnity_prim m) z hzK
  refine ⟨z, y, by linarith, fun σ hσ => ?_, hy⟩
  exact (bd_stab m hm _ (compatRootOfUnity_prim m).pow_eq_one σ y hyK).2 hσ

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
