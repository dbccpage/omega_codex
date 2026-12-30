import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.DyadicFamilies
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.GaloisCover.HorizontalProjector
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Generic
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.ResidueDisc

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover

open MumfordTateTateForms.LG Two.Dyadic NormalisedTower Matrix

variable {K₀ K : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g}

theorem localizedIntegers_mono_field (le : K₀ ≤ K) (b : ℕ) : IntegersAwayFrom₂ K₀ b ≤ IntegersAwayFrom₂ K b :=
  Subring.closure_mono (Set.insert_subset_insert fun _ h => ⟨le h.1, h.2⟩)

theorem integersAway_one_le (b : ℕ) : IntegersAwayFrom₂ K 1 ≤ IntegersAwayFrom₂ K b := fun _ h => Subring.subset_closure (.inr (mem_localizedIntegers_one_iff.1 h))

theorem inv_natCast_mem_localizedIntegers (b : ℕ) : (b : ℂ)⁻¹ ∈ IntegersAwayFrom₂ K b := Subring.subset_closure (.inl rfl)

theorem const_mem_regularFunctions {c : ℂ} (hc : c ∈ IntegersAwayFrom₂ K Φ.b) : cst Φ c ∈ RegK Φ K :=
  (Subring.closure_le (t := (RegK Φ K).comap (cst Φ))).2
    (Set.insert_subset bi_mem fun _ h => pol_le (cst_pol (mem_localizedIntegers_one_iff.2 h))) hc

variable (Φ) in
def invDiscriminant : BaseFunction Φ := fun τ => (MvPolynomial.aeval (Φ.y τ) Φ.d)⁻¹

theorem aeval_invertTwo (y : Fin n → ℂ) :
    MvPolynomial.aeval y (invertTwo Φ).d = MvPolynomial.aeval y Φ.d :=
  MvPolynomial.eval₂_map _ _ _ _

theorem invDiscriminant_invertTwo : invDiscriminant (invertTwo Φ) = invDiscriminant Φ :=
  funext fun τ => inv_inj.2 (aeval_invertTwo (Φ.y τ))

theorem invDiscriminant_mem_regularFunctions (hb : Φ.b ≠ 0) : invDiscriminant Φ ∈ RegK Φ K := by
  convert mul_mem (inv_mem_regularFunctions (Φ := Φ) (K := K)) (pow_mem (natCast_mem _ Φ.b) (cc Φ))
  ext τ
  simp [invDiscriminant, bd, hb]

theorem regularFunctions_le_of_generators_mem {S : Subring (BaseFunction Φ)} (hc : ∀ c ∈ IntegersAwayFrom₂ K 1, cst Φ c ∈ S) (hb : cst Φ (Φ.b : ℂ)⁻¹ ∈ S)
    (hy : ∀ i, yy Φ i ∈ S) (ha : (fun τ : Φ.T => Φ.a τ) ∈ S) (hd : invDiscriminant Φ ∈ S) : RegK Φ K ≤ S := by
  refine reg_le (pol_ind hc hy) ha ?_ hb
  convert mul_mem hd (pow_mem hb (cc Φ))
  ext τ
  simp [invDiscriminant, bd, constFunction_apply_point]

theorem regularFunctions_mono_field (le : K₀ ≤ K) : RegK Φ K₀ ≤ RegK Φ K :=
  reg_le ((pol_ind (fun _ h => cst_pol (localizedIntegers_mono_field le 1 h)) coordinate_mem_polynomialSubring).trans pol_le) a_mem inv_mem_regularFunctions bi_mem

theorem regularFunctions_le_invertTwo (hb : Φ.b ≠ 0) : RegK Φ K ≤ RegK (invertTwo Φ) K :=
  regularFunctions_le_of_generators_mem (fun _ h => const_mem_regularFunctions (Φ := invertTwo Φ) (integersAway_one_le _ h))
    (const_mem_regularFunctions (Φ := invertTwo Φ) (localizedIntegers_le_two_mul _ _ (inv_natCast_mem_localizedIntegers _)))
    (fun i => pol_le (coordinate_mem_polynomialSubring (Φ := invertTwo Φ) i)) (a_mem (Φ := invertTwo Φ))
    (invDiscriminant_invertTwo (Φ := Φ) ▸ invDiscriminant_mem_regularFunctions (Φ := invertTwo Φ) (mul_ne_zero two_ne_zero hb))

theorem invertTwo_le_saturation (hb : Φ.b ≠ 0) : RegK (invertTwo Φ) K ≤ saturation (RegK Φ K) := by
  refine regularFunctions_le_of_generators_mem (fun _ h => le_saturation (const_mem_regularFunctions (Φ := Φ) (integersAway_one_le _ h))) ⟨1, ?_⟩
    (fun i => le_saturation (pol_le (coordinate_mem_polynomialSubring (Φ := Φ) i))) (le_saturation (a_mem (Φ := Φ)))
    (invDiscriminant_invertTwo (Φ := Φ) ▸ le_saturation (invDiscriminant_mem_regularFunctions hb))
  convert bi_mem (Φ := Φ) (K := K) using 1
  exact funext fun _ => show 2 ^ 1 * ((2 * Φ.b : ℕ) : ℂ)⁻¹ = (Φ.b : ℂ)⁻¹ by push_cast; ring

theorem eq_one_of_fixes (h : MumfordTateTateForms.LG.Std Φ K l) (ν : ℕ) {F : Type} [Field F] (φ : LevelRing Φ K (l ^ ν) →+* F)
    (σ : LevelRing Φ K (l ^ ν) ≃+* LevelRing Φ K (l ^ ν)) (hσ : MumfordTateTateForms.LG.Over Φ K σ) (fix : ∀ f, φ (σ f) = φ f) : σ = 1 := by
  have := isDomain_of_le_analyticSubring h.fam (levelRing_le_analyticFunctionRing (K := K) (N := l ^ ν) h.fam)
  have root := (isPrimitiveRoot_levelRootOfUnity h ν).1
  have one (e : ℕ) {f} (ne : φ f ≠ 0) (k : σ f = levelRootOfUnity₂ Φ K _ ^ e * f) : levelRootOfUnity₂ Φ K (l ^ ν) ^ e = 1 :=
    root_one φ (isUnit_level_levelRing h ν) (by rw [pow_right_comm, root, one_pow])
      ((mul_eq_right₀ ne).1 (by rw [← map_mul, ← k, fix]))
  obtain ⟨U, e, law, he, -⟩ := levelThetaJet_symplectic_similitude_law h ν σ hσ
  refine levelRing_aut_eq_one_of_fixes_generators σ hσ ?_ fun m i => ?_
  · have k : σ (levelRootOfUnity₂ Φ K _) = levelRootOfUnity₂ Φ K _ ^ (e + (l ^ ν - 1)) * levelRootOfUnity₂ Φ K _ := by
      rw [pow_add, mul_assoc, pow_sub_one_mul (level_pow_ne_zero h ν), root, mul_one, he]
    rw [k, one _ (((isPrimitiveRoot_levelRootOfUnity h ν).isUnit (level_pow_ne_zero h ν)).map φ).ne_zero k, one_mul]
  · obtain ⟨e, he⟩ := (levelThetaJet_periodic h ν).2 m (U *ᵥ m) (congr_of_map_levelThetaJet_proportional h ν φ (a := 1) fun i => by rw [← law, fix, one_mul])
    obtain ⟨j, ne⟩ := exists_map_levelThetaJet_ne_zero h ν φ m
    change σ (zs h ν m i 0) = zs h ν m i 0
    rw [law, he, one e ne ((law _ _ _).trans (he _ _)), one_mul]

def value (S : Subring (BaseFunction Φ)) (τ : Φ.T) : S →+* ℂ := (Pi.evalRingHom _ τ).comp S.subtype

theorem value_ext {S : Subring (BaseFunction Φ)} {f f' : S} (h : ∀ τ, value S τ f = value S τ f') : f = f' :=
  Subtype.ext (funext h)

section

variable {S : Subring (BaseFunction Φ)} (le : RegK Φ K ≤ S)

def constants : IntegersAwayFrom₂ K Φ.b →+* S := (cst Φ).restrict _ _ fun _ h => le (const_mem_regularFunctions h)

def coordinate (i : Fin n) : S := ⟨yy Φ i, le (pol_le (coordinate_mem_polynomialSubring i))⟩

theorem value_constants (τ c) : value S τ (constants le c) = c := rfl

theorem value_coordinate (τ i) : value S τ (coordinate le i) = Φ.y τ i := rfl

theorem value_comp (hK : K₀ ≤ K) (τ) :
    (value S τ).comp ((MvPolynomial.eval₂Hom (constants le) (coordinate le)).comp
      (MvPolynomial.map (Subring.inclusion (localizedIntegers_mono_field hK Φ.b)))) = (MvPolynomial.aeval (Φ.y τ)).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
  all_goals rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  · rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, MvPolynomial.aeval_C, value_constants,
      Subring.coe_inclusion]
    rfl
  · rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X, value_coordinate]

theorem comap_regularFunctions_le_iff (hb : Φ.b ≠ 0) {R : Subring S} : (RegK Φ K).comap S.subtype ≤ R ↔
    (∀ c, constants le c ∈ R) ∧ (∀ i, coordinate le i ∈ R) ∧ ⟨_, le a_mem⟩ ∈ R ∧
      ⟨_, le (invDiscriminant_mem_regularFunctions hb)⟩ ∈ R :=
  ⟨fun k => ⟨fun c => k (const_mem_regularFunctions c.2), fun i => k (pol_le (coordinate_mem_polynomialSubring i)), k (a_mem (Φ := Φ)),
      k (invDiscriminant_mem_regularFunctions hb)⟩,
    fun ⟨hc, hy, ha, hd⟩ f hf => (mem_map_sub f).1 (regularFunctions_le_of_generators_mem (K := K) (S := R.map S.subtype)
      (fun c k => ⟨_, hc ⟨c, integersAway_one_le _ k⟩, rfl⟩) ⟨_, hc ⟨_, inv_natCast_mem_localizedIntegers _⟩, rfl⟩
      (fun i => ⟨_, hy i, rfl⟩) ⟨_, ha, rfl⟩ ⟨_, hd, rfl⟩ hf)⟩

def galoisCover {G : Type} [Group G] [MulSemiringAction G S] (m : IsModel Φ l) (hK : K₀ ≤ K)
    (two : IsUnit (2 : S)) (fixed : ∀ f : S, (∀ σ : G, σ • f = f) ↔ f.1 ∈ saturation (RegK Φ K))
    (free : ∀ (F : Type) [Field F] (φ : S →+* F) (σ : G), (∀ f, φ (σ • f) = φ f) → σ = 1) :
    GaloisCover (IntegersAwayFrom₂ K Φ.b) S G (Fin n) where
  const := constants le
  y := coordinate le
  a := ⟨_, le a_mem⟩
  d := Φ.d.map (Subring.inclusion (localizedIntegers_mono_field hK Φ.b))
  inv := ⟨_, le (invDiscriminant_mem_regularFunctions m.odd.pos.ne')⟩
  base := (RegK Φ K).comap S.subtype
  mul_inv := value_ext fun τ => by
    have e := RingHom.congr_fun (value_comp le hK τ) Φ.d
    rw [RingHom.comp_apply, RingHom.comp_apply] at e
    rw [map_mul, e, map_one]
    exact mul_inv_cancel₀ ((aeval_invertTwo (Φ.y τ)).symm.trans_ne (m.fam.dom.2.2 τ τ.2))
  etale := by
    let j := MvPolynomial.map (σ := Fin n) (Subring.inclusion (localizedIntegers_mono_field hK Φ.b))
    obtain ⟨P, u, w, monic, e, root⟩ := m.etale
    refine ⟨P.map j, u.map j, w.map j, monic.map j, by simpa using congrArg (Polynomial.map j) e,
      value_ext fun τ => ?_⟩
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, value_comp le hK, map_zero]
    exact root τ τ.2
  base_le_iff := comap_regularFunctions_le_iff le m.odd.pos.ne'
  isUnit_two := two
  fixed_iff := fixed _
  free := free _

end

theorem isIntegral_comap_iff {A : Type} [CommRing A] {R S : Subring A} (le : R ≤ S) {f : S} :
    IsIntegral (R.comap S.subtype) f ↔ IsIntegral R f.1 := by
  refine ⟨fun h => h.map_of_comp_eq (S.subtype.restrict (R.comap S.subtype) R fun _ => id) S.subtype rfl,
    fun h => ?_⟩
  let := (Subring.inclusion le).toAlgebra
  have h : IsIntegral R f := RingHom.IsIntegralElem.of_map (g := S.subtype) Subtype.val_injective h
  exact h.map_of_comp_eq ((Subring.inclusion le).codRestrict (R.comap S.subtype) (·.2)) (.id _) rfl

theorem isUnit_two (h : MumfordTateTateForms.LG.Std Φ K l) (ν : ℕ) : IsUnit (2 : LevelRing Φ K (l ^ ν)) := by
  obtain ⟨u, e⟩ := exists_inv_two_mul_level_levelRing h ν
  rw [Nat.cast_mul, mul_left_comm] at e
  exact .of_mul_eq_one _ e

theorem mem_regularFunctions_of_fixed (h : MumfordTateTateForms.LG.Std Φ K l) (ν : ℕ) {f : LevelRing Φ K (l ^ ν)}
    (fixed : ∀ σ : ovr Φ K (l ^ ν), σ • f = f) : f.1 ∈ RegK Φ K :=
  mem_regular_of_isIntegral_of_fixed h (level_pow_ne_zero h ν) f (isIntegral_of_mem_levelRing h ν _ f.2) fun σ hσ => fixed ⟨σ, hσ⟩

variable (m : IsModel Φ l) (h : MumfordTateTateForms.LG.Std (invertTwo Φ) K l) (ν : ℕ)

include m in
theorem regularFunctions_le_levelRing : RegK Φ K ≤ LevelRing (invertTwo Φ) K (l ^ ν) :=
  (regularFunctions_le_invertTwo m.odd.pos.ne').trans (regularRing_le_levelRing (invertTwo Φ) _ _)

def tower : GaloisCover (IntegersAwayFrom₂ K Φ.b) (LevelRing (invertTwo Φ) K (l ^ ν)) (ovr (invertTwo Φ) K (l ^ ν)) (Fin n) :=
  galoisCover (regularFunctions_le_levelRing m ν) m h.le (isUnit_two h ν)
    (fun _ => ⟨fun k => invertTwo_le_saturation m.odd.pos.ne' (mem_regularFunctions_of_fixed h ν k),
      fun k σ => eq_of_mem_saturation (R := RegK Φ K) (isUnit_two h ν) σ.1.toRingHom (.id _)
        (fun f hf => σ.2 f (regularFunctions_le_invertTwo m.odd.pos.ne' hf)) k⟩)
    fun _ _ φ σ k => Subtype.ext (eq_one_of_fixes h ν φ σ.1 σ.2 k)

theorem mem_normalisation {f : LevelRing (invertTwo Φ) K (l ^ ν)} :
    f ∈ (tower m h ν).normalisation ↔ IsIntegral (RegK Φ K) f.1 :=
  isIntegral_comap_iff (regularFunctions_le_levelRing m ν)

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover
