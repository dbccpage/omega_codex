import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.Statement

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
section
variable (p : ℕ) [Fact p.Prime]
def continuousAdditiveSubmodule {G : Type} [Group G] [TopologicalSpace G] (S : Set G) : Submodule ℂ_[p] (G → ℂ_[p]) where
  carrier := PadicComplexHoms p S
  zero_mem' := ⟨continuous_const, fun _ _ => by simp, fun _ _ => rfl⟩
  add_mem' {a b} u v := ⟨u.1.add v.1, fun x y => by simp only [Pi.add_apply, u.2.1, v.2.1]; ring, fun x m => by simp [u.2.2 x m, v.2.2 x m]⟩
  smul_mem' c a u := ⟨u.1.const_smul c, fun x y => by simp only [Pi.smul_apply, u.2.1, smul_add], fun x m => by simp [u.2.2 x m]⟩
theorem mem_span_padicComplexHoms_iff {G : Type} [Group G] [TopologicalSpace G] (S : Set G) {l} : l ∈ Submodule.span ℂ_[p] (PadicComplexHoms p S) ↔ l ∈ PadicComplexHoms p S := by
  rw [show PadicComplexHoms p S = (continuousAdditiveSubmodule p S : Set _) from rfl, Submodule.span_eq]; rfl
end
section
variable {R G Δ : Type} [Field R] [Group G] [Group Δ] {χ : G →* R} {c : Δ →* MulAut G} (hχ : ∀ α x, χ (c α x) = χ x)
def restrictToKer (α : Δ) (x : χ.ker) : χ.ker := ⟨c α x.1, (hχ α x.1).trans x.2⟩
def stableMapsRep (U : Submodule R (χ.ker → R)) (hU : ∀ α, ∀ l ∈ U, l ∘ restrictToKer hχ α ∈ U) : Δ →* Module.End R U where
  toFun α := { toFun := fun l => ⟨l.1 ∘ restrictToKer hχ α⁻¹, hU _ _ l.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := by
    ext l y
    exact congrArg l.1 (Subtype.ext (by simp [restrictToKer]))
  map_mul' α β := by
    ext l y
    exact congrArg l.1 (Subtype.ext (by simp [restrictToKer]))
theorem stableMapsRep_ap (U hU) (α : Δ) (l y) : (stableMapsRep hχ U hU α l).1 y = l.1 (restrictToKer hχ α⁻¹ y) := rfl
theorem restrictToKer_conj (α : Δ) (d : G) (x : χ.ker) : restrictToKer hχ α (MulAut.conjNormal d x) = MulAut.conjNormal (c α d) (restrictToKer hχ α x) :=
  Subtype.ext (by simp [restrictToKer])
omit hχ in
theorem additive_conjNormal_eq_of_character_eq {l : χ.ker → R} (a : ∀ x y, l (x * y) = l x + l y) {d d' : G} (e : χ d = χ d') (x : χ.ker) :
    l (MulAut.conjNormal d x) = l (MulAut.conjNormal d' x) := by
  have m : d * d'⁻¹ ∈ χ.ker := by rw [MonoidHom.mem_ker, map_mul, e, ← map_mul]; simp
  have : MulAut.conjNormal d x * ⟨_, m⟩ = ⟨_, m⟩ * MulAut.conjNormal d' x := Subtype.ext (by simp [mul_assoc])
  have := congrArg l this
  rw [a, a, add_comm] at this
  exact add_left_cancel this
end
theorem character_part_of_additive_maps_on_ker {p : ℕ} [Fact p.Prime] {G Δ V : Type} [Group G] [TopologicalSpace G] [Group Δ] [AddCommGroup V] [Module ℂ_[p] V] (χ : G →* ℂ_[p]) (T : Set χ.ker)
    (c : Δ →* MulAut G) (hc : ∀ α, Continuous (c α)) (hχ : ∀ α x, χ (c α x) = χ x) (hT : ∀ α, ∀ x ∈ T, restrictToKer hχ α x ∈ T) (Ψ : continuousAdditiveSubmodule p T ≃ₗ[ℂ_[p]] V)
    (θ : ℂ_[p]) (q₀ : G) (hq : θ * χ q₀ = 1) (hn : ∀ d, ∃ n : ℕ, χ d = θ ^ n) :
    ∃ (H : Submodule ℂ_[p] (χ.ker → ℂ_[p])) (η : Δ →* Module.End ℂ_[p] H) (τ : Δ → Module.End ℂ_[p] V) (Φ : H →ₗ[ℂ_[p]] V),
    (∀ l, l ∈ H ↔ l ∈ PadicComplexHoms p T ∧ ∀ (d : G) x, l (MulAut.conjNormal d x) = χ d * l x) ∧
    (∀ (α : Δ) (l : H) (x y : χ.ker), y.1 = c α x.1 → (η α l).1 y = l.1 x) ∧ Function.Injective Φ ∧ (∀ α l, Φ (η α l) = τ α (Φ l)) ∧
    (∀ δ : Δ, (∀ q, c δ q = q₀ * q * q₀⁻¹) → Φ.range = (τ δ).eigenspace θ ∧ ∀ α, Commute (τ α) (τ δ)) ∧
    ∀ (α : Δ) l (x y : χ.ker), y.1 = c α x.1 → (Ψ.symm (τ α l)).1 y = (Ψ.symm l).1 x := by
  have sW : ∀ α, ∀ l ∈ continuousAdditiveSubmodule p T, l ∘ restrictToKer hχ α ∈ continuousAdditiveSubmodule p T := fun α l u =>
    ⟨u.1.comp (((hc α).comp continuous_subtype_val).subtype_mk _), fun x y => (congrArg l (Subtype.ext (map_mul (c α) x.1 y.1))).trans (u.2.1 (restrictToKer hχ α x) (restrictToKer hχ α y)),
      fun x m => u.2.2 _ (hT α x m)⟩
  let H : Submodule ℂ_[p] (χ.ker → ℂ_[p]) :=
    { carrier := {l | l ∈ continuousAdditiveSubmodule p T ∧ ∀ (d : G) x, l (MulAut.conjNormal d x) = χ d * l x}
      zero_mem' := ⟨zero_mem _, fun _ _ => by simp⟩
      add_mem' := fun u v => ⟨add_mem u.1 v.1, fun d x => by simp only [Pi.add_apply, u.2, v.2, mul_add]⟩
      smul_mem' := fun a l u => ⟨Submodule.smul_mem _ a u.1, fun d x => by simp only [Pi.smul_apply, u.2, smul_eq_mul]; ring⟩ }
  have sH : ∀ α, ∀ l ∈ H, l ∘ restrictToKer hχ α ∈ H := fun α l u => ⟨sW α l u.1, fun d x => by
    simp only [Function.comp_apply]; rw [restrictToKer_conj, u.2, hχ]⟩
  have le : H ≤ continuousAdditiveSubmodule p T := fun l u => u.1
  have bk : ∀ (α : Δ) (x y : χ.ker), y.1 = c α x.1 → restrictToKer hχ α⁻¹ y = x := fun α x y e => Subtype.ext (by simp [restrictToKer, e])
  have iq : χ q₀⁻¹ = θ := by rw [← mul_one θ, ← χ.map_one, ← mul_inv_cancel q₀, map_mul, ← mul_assoc, hq, one_mul]
  refine ⟨H, stableMapsRep hχ H sH, fun α => Ψ.conj (stableMapsRep hχ _ sW α), Ψ.toLinearMap ∘ₗ Submodule.inclusion le, fun _ => Iff.rfl, fun α l x y e => ?_,
    Ψ.injective.comp (Submodule.inclusion_injective le), fun α l => ?_, fun δ e => ?_, fun α l x y e => ?_⟩
  · rw [stableMapsRep_ap, bk α x y e]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  · have d : ∀ y, restrictToKer hχ δ⁻¹ y = MulAut.conjNormal q₀⁻¹ y := fun y => bk δ _ _ (by simp [e, mul_assoc])
    refine ⟨?_, fun α => ?_⟩
    · ext v
      obtain ⟨l, rfl⟩ := Ψ.surjective v
      rw [Module.End.mem_eigenspace_iff, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, ← map_smul, Ψ.injective.eq_iff]
      constructor
      · rintro ⟨k, f⟩
        obtain rfl := Ψ.injective f
        ext y
        rw [stableMapsRep_ap, d]
        exact (k.2.2 _ _).trans (by rw [iq]; rfl)
      · intro f
        have g : ∀ (n : ℕ) x, l.1 (MulAut.conjNormal (q₀⁻¹ ^ n) x) = θ ^ n * l.1 x := fun n x => by
          induction n with
          | zero => simp
          | succ n i =>
            rw [pow_succ', map_mul, MulAut.mul_apply, ← d, ← stableMapsRep_ap hχ _ sW, f, pow_succ', mul_assoc, ← i]
            rfl
        refine ⟨⟨l.1, l.2, fun z x => ?_⟩, rfl⟩
        obtain ⟨n, hz⟩ := hn z
        rw [hz, ← g]
        exact additive_conjNormal_eq_of_character_eq l.2.2.1 (by rw [map_pow, iq, hz]) x
    · have : Commute (stableMapsRep hχ _ sW α) (stableMapsRep hχ _ sW δ) := by
        ext l y
        simp only [Module.End.mul_apply, stableMapsRep_ap, d, restrictToKer_conj]
        exact additive_conjNormal_eq_of_character_eq l.2.2.1 (hχ _ _).symm _
      exact this.map Ψ.conjRingEquiv
  · rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, stableMapsRep_ap, bk α x y e]
end ProPGrothendieck.AbsoluteGenusZero
