import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CupProduct.LocallyConstant
namespace AbsoluteGrothendieck.LocalSteinbergForms.Cup
open AbsoluteGrothendieck.LocalSteinbergForms Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section kum
variable (E : IntermediateField ℚ_[p] (PadicAlgCl p)) {m : ℕ} [NeZero m] {ζ : E}

theorem isPrimitiveRoot_coe_padicAlgCl (hζ : IsPrimitiveRoot ζ m) : IsPrimitiveRoot (ζ : PadicAlgCl p) m :=
  IsPrimitiveRoot.coe_submonoidClass_iff.2 hζ

theorem exists_pow_eq_unit_padicAlgCl (x : Eˣ) : ∃ α : PadicAlgCl p, α ^ m = ((x : E) : PadicAlgCl p) :=
  IsAlgClosed.exists_pow_nat_eq _ (Nat.pos_of_ne_zero (NeZero.ne m))

theorem ne_zero_of_pow_eq_unit_padicAlgCl {x : Eˣ} {α : PadicAlgCl p} (h : α ^ m = ((x : E) : PadicAlgCl p)) : α ≠ 0 := by
  rintro rfl
  rw [zero_pow (NeZero.ne m)] at h
  exact x.ne_zero (by exact_mod_cast h.symm)

theorem fixingSubgroup_apply_rootOfUnity_pow (σ : E.fixingSubgroup) (n : ℕ) :
    σ.1 ((ζ : PadicAlgCl p) ^ n) = (ζ : PadicAlgCl p) ^ n := by
  rw [map_pow, fixingSubgroup_apply_coe_padicAlgCl]

theorem exists_fixingSubgroup_apply_root_eq_pow_mul (hζ : IsPrimitiveRoot ζ m) (σ : E.fixingSubgroup) {x : Eˣ} {α : PadicAlgCl p}
    (h : α ^ m = ((x : E) : PadicAlgCl p)) : ∃ a : ZMod m, σ.1 α = (ζ : PadicAlgCl p) ^ a.val * α :=
  exists_eq_primitiveRoot_pow_mul_of_pow_eq₂ (isPrimitiveRoot_coe_padicAlgCl E hζ) (ne_zero_of_pow_eq_unit_padicAlgCl E h) (by rw [← map_pow, h, fixingSubgroup_apply_coe_padicAlgCl])

def kummerCharacter₂ (hζ : IsPrimitiveRoot ζ m) (x : Eˣ) (σ : E.fixingSubgroup) : ZMod m :=
  Classical.choose (exists_fixingSubgroup_apply_root_eq_pow_mul E hζ σ (Classical.choose_spec (exists_pow_eq_unit_padicAlgCl E (m := m) x)))

theorem kummerCharacter_spec₂ (hζ : IsPrimitiveRoot ζ m) (x : Eˣ) (σ : E.fixingSubgroup) {α : PadicAlgCl p}
    (h : α ^ m = ((x : E) : PadicAlgCl p)) : σ.1 α = (ζ : PadicAlgCl p) ^ (kummerCharacter₂ E hζ x σ).val * α := by
  have h0 := Classical.choose_spec (exists_pow_eq_unit_padicAlgCl E (m := m) x)
  set α0 := Classical.choose (exists_pow_eq_unit_padicAlgCl E (m := m) x)
  have h1 : σ.1 α0 = (ζ : PadicAlgCl p) ^ (kummerCharacter₂ E hζ x σ).val * α0 :=
    Classical.choose_spec (exists_fixingSubgroup_apply_root_eq_pow_mul E hζ σ h0)
  obtain ⟨j, hj⟩ := exists_eq_primitiveRoot_pow_mul_of_pow_eq₂ (isPrimitiveRoot_coe_padicAlgCl E hζ) (ne_zero_of_pow_eq_unit_padicAlgCl E h0) (h.trans h0.symm)
  rw [hj, map_mul, fixingSubgroup_apply_rootOfUnity_pow, h1]; ring

theorem kummerCharacter_unique (hζ : IsPrimitiveRoot ζ m) (x : Eˣ) (σ : E.fixingSubgroup) {α : PadicAlgCl p}
    (h : α ^ m = ((x : E) : PadicAlgCl p)) {a : ZMod m} (ha : σ.1 α = (ζ : PadicAlgCl p) ^ a.val * α) :
    a = kummerCharacter₂ E hζ x σ :=
  zmod_eq_of_primitiveRoot_pow_mul_eq (isPrimitiveRoot_coe_padicAlgCl E hζ) (ne_zero_of_pow_eq_unit_padicAlgCl E h) (ha.symm.trans (kummerCharacter_spec₂ E hζ x σ h))

theorem kummerCharacter_mul_left (hζ : IsPrimitiveRoot ζ m) (x y : Eˣ) (σ : E.fixingSubgroup) :
    kummerCharacter₂ E hζ (x * y) σ = kummerCharacter₂ E hζ x σ + kummerCharacter₂ E hζ y σ := by
  obtain ⟨α, hα⟩ := exists_pow_eq_unit_padicAlgCl E (m := m) x
  obtain ⟨β, hβ⟩ := exists_pow_eq_unit_padicAlgCl E (m := m) y
  have h : (α * β) ^ m = (((x * y : Eˣ) : E) : PadicAlgCl p) := by
    rw [mul_pow, hα, hβ]; push_cast; rfl
  refine (kummerCharacter_unique E hζ _ σ h ?_).symm
  rw [map_mul, kummerCharacter_spec₂ E hζ x σ hα, kummerCharacter_spec₂ E hζ y σ hβ, primitiveRoot_pow_val_add₂ (isPrimitiveRoot_coe_padicAlgCl E hζ)]; ring

theorem kummerCharacter_pow_eq_zero (hζ : IsPrimitiveRoot ζ m) (z : Eˣ) (σ : E.fixingSubgroup) :
    kummerCharacter₂ E hζ (z ^ m) σ = 0 := by
  have h : ((z : E) : PadicAlgCl p) ^ m = (((z ^ m : Eˣ) : E) : PadicAlgCl p) := by push_cast; rfl
  refine (kummerCharacter_unique E hζ _ σ h ?_).symm
  rw [fixingSubgroup_apply_coe_padicAlgCl, pow_val_zero_zmod, one_mul]

theorem kummerCharacter_mul_right (hζ : IsPrimitiveRoot ζ m) (x : Eˣ) (σ τ : E.fixingSubgroup) :
    kummerCharacter₂ E hζ x (σ * τ) = kummerCharacter₂ E hζ x σ + kummerCharacter₂ E hζ x τ := by
  obtain ⟨α, hα⟩ := exists_pow_eq_unit_padicAlgCl E (m := m) x
  refine (kummerCharacter_unique E hζ x _ hα ?_).symm
  rw [Subgroup.coe_mul, AlgEquiv.mul_apply, kummerCharacter_spec₂ E hζ x τ hα, map_mul, fixingSubgroup_apply_rootOfUnity_pow,
    kummerCharacter_spec₂ E hζ x σ hα, primitiveRoot_pow_val_add₂ (isPrimitiveRoot_coe_padicAlgCl E hζ)]; ring

theorem kummerCharacter_isLocallyConstant (hζ : IsPrimitiveRoot ζ m) (x : Eˣ) : IsLocallyConstant (kummerCharacter₂ E hζ x) := by
  obtain ⟨α, hα⟩ := exists_pow_eq_unit_padicAlgCl E (m := m) x
  refine isLocallyConstant_of_depends_on_finite_points E _ {α} fun σ τ h => ?_
  refine kummerCharacter_unique E hζ x τ hα ?_
  rw [← h α (Finset.mem_singleton_self _)]; exact kummerCharacter_spec₂ E hζ x σ hα

def kummerMonoidHom (hζ : IsPrimitiveRoot ζ m) : Eˣ →* Multiplicative (E.fixingSubgroup → ZMod m) where
  toFun x := Multiplicative.ofAdd (kummerCharacter₂ E hζ x)
  map_one' := by
    have : kummerCharacter₂ E hζ 1 = 0 := funext fun σ => by simpa using kummerCharacter_pow_eq_zero E hζ 1 σ
    rw [this]; rfl
  map_mul' x y := by
    have : kummerCharacter₂ E hζ (x * y) = kummerCharacter₂ E hζ x + kummerCharacter₂ E hζ y := funext fun σ => kummerCharacter_mul_left E hζ x y σ
    rw [this]; rfl

theorem kummerMonoidHom_ker (hζ : IsPrimitiveRoot ζ m) :
    (powMonoidHom m : Eˣ →* Eˣ).range ≤ (kummerMonoidHom E hζ).ker := by
  rintro _ ⟨z, rfl⟩
  rw [MonoidHom.mem_ker]
  have : kummerCharacter₂ E hζ (z ^ m) = 0 := funext fun σ => kummerCharacter_pow_eq_zero E hζ z σ
  change Multiplicative.ofAdd (kummerCharacter₂ E hζ (z ^ m)) = 1
  rw [this]; rfl

def kummerMapPowerClasses (hζ : IsPrimitiveRoot ζ m) : UnitsModPowers E m →+ (E.fixingSubgroup → ZMod m) :=
  MonoidHom.toAdditive (QuotientGroup.lift _ (kummerMonoidHom E hζ) (kummerMonoidHom_ker E hζ))

theorem A_cls (hζ : IsPrimitiveRoot ζ m) (x : Eˣ) : kummerMapPowerClasses E hζ (cls m x) = kummerCharacter₂ E hζ x := rfl

theorem kum_of_isPrimitiveRoot (hζ : IsPrimitiveRoot ζ m) : IsKummerCharacterMod p E m ζ (kummerMapPowerClasses E hζ) := by
  have hA : ∀ x : Eˣ, kummerMapPowerClasses E hζ (cls m x) = kummerCharacter₂ E hζ x := fun x => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w σ τ
    obtain ⟨x, rfl⟩ := SteinbergSymbolBasics.cls_surj w
    rw [hA]; exact kummerCharacter_mul_right E hζ x σ τ
  · intro w
    obtain ⟨x, rfl⟩ := SteinbergSymbolBasics.cls_surj w
    rw [hA]; exact kummerCharacter_isLocallyConstant E hζ x
  · intro x α h σ
    rw [hA]; exact kummerCharacter_spec₂ E hζ x σ h
  · intro x α σ a h ha
    rw [hA]; exact kummerCharacter_unique E hζ x σ h ha
  · intro w w'
    constructor
    · rintro ⟨x, y, α, β, a, c, T, rfl, rfl, hα, hβ, ha, hc, hT, hcoc⟩
      refine ⟨T, hT, fun σ τ => ?_⟩
      rw [hA, hA, ← kummerCharacter_unique E hζ x σ hα (ha σ), ← kummerCharacter_unique E hζ y τ hβ (hc τ)]
      exact hcoc σ τ
    · rintro ⟨T, hT, hcoc⟩
      obtain ⟨x, rfl⟩ := SteinbergSymbolBasics.cls_surj w
      obtain ⟨y, rfl⟩ := SteinbergSymbolBasics.cls_surj w'
      obtain ⟨α, hα⟩ := exists_pow_eq_unit_padicAlgCl E (m := m) x
      obtain ⟨β, hβ⟩ := exists_pow_eq_unit_padicAlgCl E (m := m) y
      refine ⟨x, y, α, β, kummerCharacter₂ E hζ x, kummerCharacter₂ E hζ y, T, rfl, rfl, hα, hβ,
        fun σ => kummerCharacter_spec₂ E hζ x σ hα, fun σ => kummerCharacter_spec₂ E hζ y σ hβ, hT, fun σ τ => ?_⟩
      rw [hcoc, hA, hA]
end kum

theorem kummerCharacters_holds : KummerCharacters p := by
  intro E _ m ζ hm hζ
  haveI : NeZero m := ⟨hm.ne'⟩
  exact ⟨kummerMapPowerClasses E hζ, kum_of_isPrimitiveRoot E hζ⟩
end
end AbsoluteGrothendieck.LocalSteinbergForms.Cup
