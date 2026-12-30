import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CupProduct.SteinbergRelation
namespace AbsoluteGrothendieck.LocalSteinbergForms.Cup
open AbsoluteGrothendieck.LocalSteinbergForms
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section sym
variable (E : IntermediateField ℚ_[p] (PadicAlgCl p))

def galoisLocallyConstantCochains : Submodule (ZMod p) (E.fixingSubgroup → ZMod p) where
  carrier := {T | IsLocallyConstant T}
  add_mem' := fun ha hb => ha.add hb
  zero_mem' := IsLocallyConstant.const 0
  smul_mem' := fun c T hT => show IsLocallyConstant ((fun x => c • x) ∘ T) from hT.comp _

def galoisCoboundaryMap : (E.fixingSubgroup → ZMod p) →ₗ[ZMod p] (E.fixingSubgroup → E.fixingSubgroup → ZMod p) where
  toFun T := fun σ τ => T (σ * τ) - T σ - T τ
  map_add' T T' := by funext σ τ; simp only [Pi.add_apply]; ring
  map_smul' c T := by funext σ τ; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def galoisLocallyConstantCoboundaries : Submodule (ZMod p) (E.fixingSubgroup → E.fixingSubgroup → ZMod p) :=
  LinearMap.range ((galoisCoboundaryMap E).comp (galoisLocallyConstantCochains E).subtype)

abbrev twoCochainsModCoboundaries : Type := (E.fixingSubgroup → E.fixingSubgroup → ZMod p) ⧸ galoisLocallyConstantCoboundaries E

theorem mem_galoisLocallyConstantCoboundaries_iff (f : E.fixingSubgroup → E.fixingSubgroup → ZMod p) : f ∈ galoisLocallyConstantCoboundaries E ↔
    ∃ T : E.fixingSubgroup → ZMod p, IsLocallyConstant T ∧ ∀ σ τ, T (σ * τ) = T σ + T τ + f σ τ := by
  rw [galoisLocallyConstantCoboundaries, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨T, hT⟩, rfl⟩
    refine ⟨T, hT, fun σ τ => ?_⟩
    show T (σ * τ) = T σ + T τ + (T (σ * τ) - T σ - T τ)
    ring
  · rintro ⟨T, hT, h⟩
    refine ⟨⟨T, hT⟩, funext fun σ => funext fun τ => ?_⟩
    show T (σ * τ) - T σ - T τ = f σ τ
    rw [h σ τ]; ring

def characterCupProduct (A : UnitsModPowers E p →+ (E.fixingSubgroup → ZMod p)) (x y : UnitsModPowers E p) :
    E.fixingSubgroup → E.fixingSubgroup → ZMod p := fun σ τ => A x σ * A y τ

def cupProductModCoboundaries (A : UnitsModPowers E p →+ (E.fixingSubgroup → ZMod p)) : UnitsModPowers E p →+ UnitsModPowers E p →+ twoCochainsModCoboundaries E :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => Submodule.Quotient.mk (characterCupProduct E A x y))
    (fun y y' => by
      rw [← Submodule.Quotient.mk_add]; congr 1
      funext σ τ; simp only [characterCupProduct, map_add, Pi.add_apply, mul_add]))
    (fun x x' => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.add_apply, AddMonoidHom.mk'_apply]
      rw [← Submodule.Quotient.mk_add]; congr 1
      funext σ τ; simp only [characterCupProduct, map_add, Pi.add_apply, add_mul])

theorem cupProductModCoboundaries_apply (A : UnitsModPowers E p →+ (E.fixingSubgroup → ZMod p)) (x y : UnitsModPowers E p) :
    cupProductModCoboundaries E A x y = Submodule.Quotient.mk (characterCupProduct E A x y) := rfl

def dualCompCupProduct (ph : Module.Dual (ZMod p) (twoCochainsModCoboundaries E)) (A : UnitsModPowers E p →+ (E.fixingSubgroup → ZMod p)) :
    UnitsModPowers E p →+ UnitsModPowers E p →+ ZMod p :=
  (AddMonoidHom.compHom ph.toAddMonoidHom).comp (cupProductModCoboundaries E A)

theorem dualCompCupProduct_apply (ph : Module.Dual (ZMod p) (twoCochainsModCoboundaries E)) (A : UnitsModPowers E p →+ (E.fixingSubgroup → ZMod p))
    (x y : UnitsModPowers E p) : dualCompCupProduct E ph A x y = ph (cupProductModCoboundaries E A x y) := rfl

theorem cup_iff {ζ : E} {A : UnitsModPowers E p →+ (E.fixingSubgroup → ZMod p)} (K : IsKummerCharacterMod p E p ζ A)
    (x y : UnitsModPowers E p) : CupZero p E p ζ x y ↔ cupProductModCoboundaries E A x y = 0 := by
  rw [K.cup, cupProductModCoboundaries_apply, Submodule.Quotient.mk_eq_zero, mem_galoisLocallyConstantCoboundaries_iff]; rfl

theorem exists_dual_ne_zero_twoCochainsModCoboundaries {v : twoCochainsModCoboundaries E} (hv : v ≠ 0) : ∃ ph : Module.Dual (ZMod p) (twoCochainsModCoboundaries E), ph v ≠ 0 := by
  by_contra hc
  push Not at hc
  exact hv ((Module.forall_dual_apply_eq_zero_iff (ZMod p) v).1 hc)
end sym

theorem of_existsFiltration_of_moore_of_cupProductNonzero (hF : ExistsFiltration p) (hM : MooreSteinbergUniqueness p) (hN : CupProductNonzero p) : SymAuxiliaryStatement p := by
  intro hp2 E _ ζ hζ
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have K := kum_of_isPrimitiveRoot E hζ
  have hst : ∀ ph, Steinberg p (dualCompCupProduct E ph (kummerMapPowerClasses E hζ)) := fun ph u v huv => by
    rw [dualCompCupProduct_apply, (cup_iff E K _ _).1 (cupProductSteinberg_holds hp2 E ζ hζ u v huv), map_zero]
  obtain ⟨ρ, e, hFil⟩ := hF hp2 E ζ hζ
  obtain ⟨x0, y0, h0⟩ := hN E ρ e ζ hFil
  obtain ⟨ph0, hph0⟩ := exists_dual_ne_zero_twoCochainsModCoboundaries E (fun h => h0 ((cup_iff E K _ _).2 h))
  have hb0 : dualCompCupProduct E ph0 (kummerMapPowerClasses E hζ) ≠ 0 := fun h => hph0 (by
    rw [← dualCompCupProduct_apply, h]; rfl)
  refine ⟨dualCompCupProduct E ph0 (kummerMapPowerClasses E hζ), hst ph0, hb0, fun x y => ?_⟩
  rw [cup_iff E K]
  constructor
  · intro h
    by_contra hxy
    obtain ⟨ph, hph⟩ := exists_dual_ne_zero_twoCochainsModCoboundaries E hxy
    obtain ⟨c, hc⟩ := (hM hp2 E ζ hζ _ (hst ph0) hb0).2 _ (hst ph)
    exact hph (by rw [← dualCompCupProduct_apply, hc, h, mul_zero])
  · intro h
    rw [dualCompCupProduct_apply, h, map_zero]
end
end AbsoluteGrothendieck.LocalSteinbergForms.Cup
