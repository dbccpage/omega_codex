import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Assembly.Restriction

namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.U1
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenWeightsSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def rootPowerSubOne (m : ℕ) (ζ : ℂ_[p]) (t : ZMod (p ^ m)) : LocallyConstant ℤ_[p] ℂ_[p] :=
  ⟨fun a => (ζ ^ (t * PadicInt.toZModPow m a).val)⁻¹ - 1,
    (AbsoluteGrothendieck.SecondMomentDistributions.MM.isLocallyConstant_toZModPow₄ p m).comp fun b => (ζ ^ (t * b).val)⁻¹ - 1⟩

theorem rootPowerSubOne_apply (m : ℕ) (ζ : ℂ_[p]) (t : ZMod (p ^ m)) (a : ℤ_[p]) :
    rootPowerSubOne p m ζ t a = (ζ ^ (t * PadicInt.toZModPow m a).val)⁻¹ - 1 := rfl

theorem rootPowerSubOne_zero (m : ℕ) (ζ : ℂ_[p]) : rootPowerSubOne p m ζ 0 = 0 := by
  ext a
  simp [rootPowerSubOne_apply]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem isLocallyConstant_character_of_trivial_on_open (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (M : Subgroup F) (hM : IsOpen (M : Set F))
    (hψ : ∀ v : (⊤ : Subgroup F), (v : F) ∈ M → ψ v = 1) :
    IsLocallyConstant fun z : F => (ψ ⟨z, Subgroup.mem_top z⟩ : ℂ_[p]) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  have ho : IsOpen {y : F | z⁻¹ * y ∈ M} := hM.preimage (continuous_const.mul continuous_id)
  filter_upwards [ho.mem_nhds (by simp [M.one_mem] : z ∈ {y : F | z⁻¹ * y ∈ M})] with y hy
  have e : (⟨y, Subgroup.mem_top y⟩ : (⊤ : Subgroup F)) =
      ⟨z, Subgroup.mem_top z⟩ * ⟨z⁻¹ * y, Subgroup.mem_top _⟩ := by
    apply Subtype.ext
    simp
  rw [e, map_mul, hψ ⟨z⁻¹ * y, Subgroup.mem_top _⟩ hy, mul_one]

theorem character_padic_pow_eq_root_pow (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (M : Subgroup F) (hM : IsOpen (M : Set F))
    (hψ : ∀ v : (⊤ : Subgroup F), (v : F) ∈ M → ψ v = 1) (e : Multiplicative ℤ_[p] →* F)
    (he : Continuous e) (m : ℕ) (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ m) = 1) (t : ZMod (p ^ m))
    (h1 : (ψ ⟨e (Multiplicative.ofAdd 1), Subgroup.mem_top _⟩ : ℂ_[p]) = ζ ^ t.val) (a : ℤ_[p]) :
    (ψ ⟨e (Multiplicative.ofAdd a), Subgroup.mem_top _⟩ : ℂ_[p]) =
      ζ ^ (t * PadicInt.toZModPow m a).val := by
  have c1 : Continuous fun a : ℤ_[p] =>
      (ψ ⟨e (Multiplicative.ofAdd a), Subgroup.mem_top _⟩ : ℂ_[p]) :=
    ((isLocallyConstant_character_of_trivial_on_open p ψ M hM hψ).comp_continuous (he.comp continuous_ofAdd)).continuous
  have c2 : Continuous fun a : ℤ_[p] => ζ ^ (t * PadicInt.toZModPow m a).val :=
    ((AbsoluteGrothendieck.SecondMomentDistributions.MM.isLocallyConstant_toZModPow₄ p m).comp fun b => ζ ^ (t * b).val).continuous
  refine PadicInt.denseRange_natCast.induction_on a (isClosed_eq c1 c2) fun j => ?_
  have e1 : (Multiplicative.ofAdd (j : ℤ_[p])) = Multiplicative.ofAdd (1 : ℤ_[p]) ^ j := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  have e2 : (⟨e (Multiplicative.ofAdd (j : ℤ_[p])), Subgroup.mem_top _⟩ : (⊤ : Subgroup F)) =
      ⟨e (Multiplicative.ofAdd 1), Subgroup.mem_top _⟩ ^ j := by
    apply Subtype.ext
    rw [e1, map_pow]
    rfl
  rw [e2, map_pow, Units.val_pow_eq_pow_val, h1, ← pow_mul, pow_eq_pow_mod _ hζ, map_natCast,
    ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod]

theorem isPGroup_multiplicative_zmod_pow₄ (m : ℕ) : IsPGroup p (Multiplicative (ZMod (p ^ m))) :=
  IsPGroup.of_card (n := m) (Nat.card_zmod (p ^ m))

theorem exists_character_cusp_values_of_sum_eq_zero₂ {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hM : MarkSys p α β x) (m : ℕ)
    (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ m) = 1) (τ : Fin n → ZMod (p ^ m)) (hτ : ∑ c, τ c = 0) :
    ∃ (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (M : Subgroup F), IsOpen (M : Set F) ∧ M.Normal ∧
      (∀ v : (⊤ : Subgroup F), (v : F) ∈ M → ψ v = 1) ∧
      ∀ c, (ψ ⟨x c, Subgroup.mem_top _⟩ : ℂ_[p]) = ζ ^ (τ c).val := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hrel : rel (fun _ : Fin g => (1 : Multiplicative (ZMod (p ^ m)))) (fun _ => 1)
      (fun j => Multiplicative.ofAdd (τ j)) = 1 := by
    simp only [rel, mul_one, inv_one, List.ofFn_const, List.prod_replicate, one_pow, one_mul]
    rw [List.prod_ofFn, ← ofAdd_sum, hτ, ofAdd_zero]
  obtain ⟨T, ⟨hT, -, -, hTx⟩, -⟩ :=
    hM.2.2.2 (Multiplicative (ZMod (p ^ m))) (isPGroup_multiplicative_zmod_pow₄ p m) _ _ _ hrel
  refine ⟨((AddChar.zmodChar (p ^ m) hζ).toMonoidHom.toHomUnits).comp
    (T.comp (Subgroup.subtype ⊤)), T.ker, hT.isOpen_fiber 1, inferInstance, ?_, ?_⟩
  · intro v hv
    have hv1 : T (v : F) = 1 := hv
    simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, hv1, map_one]
  · intro c
    simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, hTx, MonoidHom.coe_toHomUnits]
    rfl

end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.U1
