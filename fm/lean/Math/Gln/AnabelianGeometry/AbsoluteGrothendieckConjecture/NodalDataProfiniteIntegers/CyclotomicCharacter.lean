import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.ProfinitePowers

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_isPrimitiveRoot_padicAlgClosure (m : ℕ+) : ∃ ζ : Qb p, IsPrimitiveRoot ζ (m : ℕ) :=
  HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) (m : ℕ)

theorem modEq_of_isPrimitiveRoot_pow_eq {K : Type} [CommMonoid K] {ζ : K} {m : ℕ+} (h : IsPrimitiveRoot ζ (m : ℕ)) {a b : ℕ}
    (e : ζ ^ a = ζ ^ b) : a ≡ b [MOD m] := by
  have hf : IsOfFinOrder ζ := h.isOfFinOrder m.ne_zero
  rw [h.eq_orderOf]
  obtain ⟨u, rfl⟩ := h.isUnit m.ne_zero
  rw [orderOf_units, ← pow_eq_pow_iff_modEq]
  exact Units.ext (by simpa using e)

variable {p}
theorem cyclotomicExponent_unique {σ : padicAbsGaloisGroup p} {a b : ProfiniteInt₂} (ha : IsChi p σ a) (hb : IsChi p σ b) : a = b :=
  profiniteInt_eq_of_residue_modEq fun m => (exists_isPrimitiveRoot_padicAlgClosure p m).elim fun ζ h => modEq_of_isPrimitiveRoot_pow_eq h ((ha m ζ h.pow_eq_one).symm.trans (hb m ζ h.pow_eq_one))

theorem exists_cyclotomicExponent (σ : padicAbsGaloisGroup p) : ∃ a : ProfiniteInt₂, IsChi p σ a := by
  choose ζ hζ using exists_isPrimitiveRoot_padicAlgClosure p
  have h1 : ∀ m : ℕ+, ∃ c : ℕ, ∀ z : Qb p, z ^ (m : ℕ) = 1 → σ z = z ^ c := fun m => by
    obtain ⟨c, -, hc⟩ := (hζ m).eq_pow_of_pow_eq_one (ξ := σ (ζ m)) (by rw [← map_pow, (hζ m).pow_eq_one, map_one])
    refine ⟨c, fun z hz => ?_⟩
    obtain ⟨i, -, rfl⟩ := (hζ m).eq_pow_of_pow_eq_one hz
    rw [map_pow, ← hc, ← pow_mul, ← pow_mul, mul_comm]
  choose c hc using h1
  obtain ⟨a, ha⟩ := exists_profiniteInt_residue_modEq c fun m m' ⟨d, hd⟩ => modEq_of_isPrimitiveRoot_pow_eq (hζ m)
    ((hc m' _ (by rw [hd, pow_mul, (hζ m).pow_eq_one, one_pow])).symm.trans (hc m _ (hζ m).pow_eq_one))
  exact ⟨a, fun m z hz => (hc m z hz).trans (pow_eq_pow_of_pow_eq_one_of_modEq hz (ha m).symm)⟩

theorem profiniteCyclotomicChar_spec (σ : padicAbsGaloisGroup p) : IsChi p σ (chA p σ) := Classical.epsilon_spec (exists_cyclotomicExponent σ)

theorem profiniteCyclotomicChar_one : chA p 1 = 1 := cyclotomicExponent_unique (profiniteCyclotomicChar_spec 1) fun m ζ h => by
  rw [pow_eq_pow_of_pow_eq_one_of_modEq h (profiniteInt_residue_one_modEq m), pow_one]; rfl

theorem profiniteCyclotomicChar_mul (σ τ : padicAbsGaloisGroup p) : chA p (σ * τ) = chA p σ * chA p τ := cyclotomicExponent_unique (profiniteCyclotomicChar_spec _) fun m ζ h => by
  rw [pow_eq_pow_of_pow_eq_one_of_modEq h (profiniteInt_residue_mul_modEq _ _ m), AlgEquiv.mul_apply, profiniteCyclotomicChar_spec τ m ζ h, map_pow, profiniteCyclotomicChar_spec σ m ζ h, pow_mul]

theorem profiniteCyclotomicChar_mul_inv (σ : padicAbsGaloisGroup p) : chA p σ * chA p σ⁻¹ = 1 := by rw [← profiniteCyclotomicChar_mul, mul_inv_cancel, profiniteCyclotomicChar_one]
def profiniteCyclotomicUnit (σ : padicAbsGaloisGroup p) : ProfiniteInt₂ˣ := Units.mkOfMulEqOne _ _ (profiniteCyclotomicChar_mul_inv σ)
theorem coe_cyclotomicUnit_eq_chA (σ : padicAbsGaloisGroup p) : (profiniteCyclotomicUnit σ : ProfiniteInt₂) = chA p σ := rfl
theorem profiniteCyclotomicChar_conj (σ τ : padicAbsGaloisGroup p) : chA p (σ * τ * σ⁻¹) = chA p τ := by
  rw [profiniteCyclotomicChar_mul, profiniteCyclotomicChar_mul, mul_right_comm, profiniteCyclotomicChar_mul_inv, one_mul]

theorem continuous_profiniteCyclotomicChar : Continuous (chA p) := continuous_of_continuous_profiniteIntToZMod fun m => by
  obtain ⟨ζ, h⟩ := exists_isPrimitiveRoot_padicAlgClosure p m
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun σ => ?_)
  have ho : IsOpen (MulAction.stabilizer (padicAbsGaloisGroup p) ζ : Set (padicAbsGaloisGroup p)) := stabilizer_isOpen_of_isIntegral ζ
  refine ⟨(fun τ => σ⁻¹ * τ) ⁻¹' _, ho.preimage (continuous_const.mul continuous_id), by simp, fun τ hτ => ?_⟩
  have e : σ ζ = τ ζ := by
    have : σ⁻¹ (τ ζ) = ζ := hτ
    rw [← this]
    conv_rhs => rw [this]
    exact σ.apply_symm_apply _
  rw [← ex_cast, ← ex_cast, ZMod.natCast_eq_natCast_iff]
  exact modEq_of_isPrimitiveRoot_pow_eq h ((profiniteCyclotomicChar_spec τ m ζ h.pow_eq_one).symm.trans (e.symm.trans (profiniteCyclotomicChar_spec σ m ζ h.pow_eq_one)))

theorem cyclotomicCharacterLaws_holds : CyclotomicCharacterLaws p :=
  ⟨fun σ _ => ⟨fun h => cyclotomicExponent_unique h (profiniteCyclotomicChar_spec σ), fun h => h ▸ profiniteCyclotomicChar_spec σ⟩, profiniteCyclotomicChar_one, profiniteCyclotomicChar_mul, continuous_profiniteCyclotomicChar⟩

theorem rootSystem_map_eq_pow_profiniteCyclotomicChar {ε : ℕ+ → Qb p} (hε : IsCompatiblePrimitiveRootSystem₃ ε) (σ : padicAbsGaloisGroup p) (m : ℕ+) : σ (ε m) = ε m ^ ex (chA p σ) m :=
  profiniteCyclotomicChar_spec σ m _ (hε.1 m).pow_eq_one
theorem eq_of_rootSystem_pow_ex_eq {K : Type} [Field K] {ε : ℕ+ → K} (hε : IsCompatiblePrimitiveRootSystem₃ ε) {a b : ProfiniteInt₂}
    (h : ∀ m : ℕ+, ε m ^ ex a m = ε m ^ ex b m) : a = b := profiniteInt_eq_of_residue_modEq fun m => modEq_of_isPrimitiveRoot_pow_eq (hε.1 m) (h m)

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
