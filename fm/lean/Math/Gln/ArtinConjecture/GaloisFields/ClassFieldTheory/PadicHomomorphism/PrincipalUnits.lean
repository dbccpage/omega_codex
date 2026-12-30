import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.PlacesAboveP
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R IsDedekindDomain NumberField PhiModuleTheory.PadicCompletionRank
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PadicHomomorphismExistence

variable {p : ℕ} [Fact p.Prime] {K : Fld} [NumberField K]

lemma p0w (w : TT p K) : (p : FinitePlaceCompletion w.1) ≠ 0 := by
  have h : (algebraMap K (FinitePlaceCompletion w.1)) (p : K) ≠ 0 :=
    (map_ne_zero _).2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  simpa using h

lemma p1w (w : TT p K) : ‖(p : FinitePlaceCompletion w.1)‖ < 1 :=
  Valued.toNormedField.norm_lt_one_iff.2 (by simpa using PhiModuleTheory.PadicCompletionRank.phi_l (mem_placesAboveP_iff.1 w.2))

abbrev LocalUnitsNearOne (w : TT p K) : Subgroup (FinitePlaceCompletion w.1)ˣ := UnitsNearOne p (p0w w) (p1w w)

lemma isOpen_localUnitsNearOne (w : TT p K) : IsOpen (LocalUnitsNearOne w : Set (FinitePlaceCompletion w.1)ˣ) :=
  isOpen_lt (f := fun u : (FinitePlaceCompletion w.1)ˣ => ‖(u : FinitePlaceCompletion w.1) - 1‖) (by fun_prop) continuous_const

lemma exists_M : ∃ M : ℕ, 0 < M ∧ ∀ (w : TT p K), ∀ b ∈ CompletionUnits w.1, b ^ M ∈ LocalUnitsNearOne w := by
  choose m m0 hm using fun w : TT p K => exists_pow_units_mem_of_isOpen (isOpen_localUnitsNearOne w)
  refine ⟨∏ w, m w, Finset.prod_pos fun w _ => m0 w, fun w b hb => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ w)
  rw [hk, pow_mul]
  exact Subgroup.pow_mem _ (hm w b hb) k

lemma lg_mul_of_mem_UW (w : TT p K) {u v : (FinitePlaceCompletion w.1)ˣ} (hu : u ∈ LocalUnitsNearOne w) (hv : v ∈ LocalUnitsNearOne w) :
    lg p (((u * v : (FinitePlaceCompletion w.1)ˣ)) : FinitePlaceCompletion w.1) = lg p (u : FinitePlaceCompletion w.1) + lg p (v : FinitePlaceCompletion w.1) := by
  obtain ⟨L, hL, -, -⟩ := exists_continuous_padicLog_hom (F := FinitePlaceCompletion w.1) p (p0w w) (p1w w)
  have := congrArg Multiplicative.toAdd (L.map_mul ⟨u, hu⟩ ⟨v, hv⟩)
  rw [toAdd_mul, hL, hL, hL] at this
  exact this

def globalUnitToLocal (w : HeightOneSpectrum (𝓞 K)) : (𝓞 K)ˣ →* (FinitePlaceCompletion w)ˣ :=
  Units.map ((algebraMap K (FinitePlaceCompletion w)).toMonoidHom.comp (algebraMap (𝓞 K) K).toMonoidHom)

lemma coe_uloc_eq_algebraMap (w : HeightOneSpectrum (𝓞 K)) (x : (𝓞 K)ˣ) : ((globalUnitToLocal w x : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) = algebraMap K (FinitePlaceCompletion w) ((x : 𝓞 K) : K) := rfl

lemma uloc_mem_OU (w : HeightOneSpectrum (𝓞 K)) (x : (𝓞 K)ˣ) : globalUnitToLocal w x ∈ CompletionUnits w := by
  rw [mem_completionUnits_iff_valued, coe_uloc_eq_algebraMap, val_alg]
  have h1 : w.valuation K ((x : 𝓞 K) : K) ≤ 1 := w.valuation_le_one (x : 𝓞 K)
  have h2 : w.valuation K (((x⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ≤ 1 := w.valuation_le_one _
  have h3 : ((x : 𝓞 K) : K) * (((x⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    have := congrArg (algebraMap (𝓞 K) K) x.mul_inv
    rwa [map_mul, map_one] at this
  have h4 := congrArg (w.valuation K) h3
  rw [map_mul, map_one] at h4
  have h5 := mul_le_of_le_one_right' (a := w.valuation K ((x : 𝓞 K) : K)) h2
  rw [h4] at h5
  exact le_antisymm h1 h5

def LvU {M : ℕ} (hM : ∀ (w : TT p K), ∀ b ∈ CompletionUnits w.1, b ^ M ∈ LocalUnitsNearOne w) : (𝓞 K)ˣ →* Multiplicative (CompletionsAboveP p K) :=
  .mk' (fun x => .ofAdd (fun w => lg p (((globalUnitToLocal w.1 x) ^ M : (FinitePlaceCompletion w.1)ˣ) : FinitePlaceCompletion w.1))) fun x y => by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
    congr 1
    funext w
    rw [Pi.add_apply, map_mul, mul_pow]
    exact lg_mul_of_mem_UW w (hM w _ (uloc_mem_OU _ x)) (hM w _ (uloc_mem_OU _ y))

lemma globalUnitLog_apply {M : ℕ} (hM : ∀ (w : TT p K), ∀ b ∈ CompletionUnits w.1, b ^ M ∈ LocalUnitsNearOne w) (x : (𝓞 K)ˣ) (w : TT p K) :
    (LvU hM x).toAdd w = lg p (((globalUnitToLocal w.1 x) ^ M : (FinitePlaceCompletion w.1)ˣ) : FinitePlaceCompletion w.1) := rfl

def su (s : K ≃+* K) : (𝓞 K)ˣ →* (𝓞 K)ˣ := Units.map (RingOfIntegers.mapRingEquiv s).toRingHom.toMonoidHom

lemma coe_unitsMap_ringEquiv (s : K ≃+* K) (x : (𝓞 K)ˣ) : (((su s x : (𝓞 K)ˣ) : 𝓞 K) : K) = s ((x : 𝓞 K) : K) := rfl

lemma SS_LvU_eq_LvU_su {a : G} {s : K ≃+* K} (ha : Acts a s) {M : ℕ} (hM : ∀ (w : TT p K), ∀ b ∈ CompletionUnits w.1, b ^ M ∈ LocalUnitsNearOne w)
    (x : (𝓞 K)ˣ) : CompletionsTransport ha (LvU hM x).toAdd = (LvU hM (su s x)).toAdd := by
  refine completionsAction_eq_of_forall ha _ _ fun v => ?_
  rw [globalUnitLog_apply, globalUnitLog_apply]
  have n1 : ‖(((globalUnitToLocal v.1 x) ^ M : (FinitePlaceCompletion v.1)ˣ) : FinitePlaceCompletion v.1) - 1‖ < ‖(p : FinitePlaceCompletion v.1)‖ := hM v _ (uloc_mem_OU _ x)
  have e : trT ha v (((globalUnitToLocal v.1 x) ^ M : (FinitePlaceCompletion v.1)ˣ) : FinitePlaceCompletion v.1) = (((globalUnitToLocal (mvT ha v).1 (su s x)) ^ M : (FinitePlaceCompletion (mvT ha v).1)ˣ) : FinitePlaceCompletion (mvT ha v).1) := by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, coe_uloc_eq_algebraMap, coe_uloc_eq_algebraMap, coe_unitsMap_ringEquiv]
    exact congrArg (· ^ M) (tr_alg ha v.1 _)
  have n2 : ‖trT ha v (((globalUnitToLocal v.1 x) ^ M : (FinitePlaceCompletion v.1)ˣ) : FinitePlaceCompletion v.1) - 1‖ < ‖(p : FinitePlaceCompletion (mvT ha v).1)‖ := tr_near ha v.1 n1
  have := map_padicLog₂ p (p0w v) (p1w v) (p0w (mvT ha v)) (p1w (mvT ha v)) (trT ha v).toRingHom (tr_ex ha v.1).1 n1 n2
  rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e] at this
  exact this

end ArtinGaloisProofs.PadicHomomorphismExistence
