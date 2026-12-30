import Gln.ArtinConjecture.GaloisFields.Families.OperatorsBaseChange.GaloisConjugation
set_option autoImplicit false
open NumberField IsDedekindDomain CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OperatorsCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat)

variable {B : Base} {D : Datum B}

theorem v_map {w w' : RamanujanSelberg.Pl D.K} (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K) {x : w.adicCompletion D.K}
    (hx : Valued.v x = 1) : Valued.v (φ x) = 1 := by
  have h1 : Valued.v x = Valued.v (1 : w.adicCompletion D.K) := by rw [hx, map_one]
  refine le_antisymm ?_ ?_
  · have := ArtinGaloisProofs.LevelGaloisStability.map_mono φ h1.le
    rwa [map_one, map_one] at this
  · have := ArtinGaloisProofs.LevelGaloisStability.map_mono φ h1.ge
    rwa [map_one, map_one] at this

theorem ord_p {w : RamanujanSelberg.Pl D.K} (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ π : w.adicCompletion D.K, IsUnif π → Valued.v (π ^ e / (B.p : w.adicCompletion D.K)) = 1 := by
  have hv : Valued.v (B.p : w.adicCompletion D.K) < 1 := by
    have h1 : ((B.p : 𝓞 D.K) : D.K) = (B.p : D.K) := map_natCast (algebraMap (𝓞 D.K) D.K) B.p
    have h2 : (B.p : w.adicCompletion D.K) = algebraMap D.K (w.adicCompletion D.K) (B.p : D.K) :=
      (map_natCast (algebraMap D.K (w.adicCompletion D.K)) B.p).symm
    rw [h2, ← h1]
    show Valued.v ((((B.p : 𝓞 D.K) : D.K)) : w.adicCompletion D.K) < 1
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', RingOfIntegers.coe_eq_algebraMap]
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 hp
  have h0 : Valued.v (B.p : w.adicCompletion D.K) ≠ 0 := by
    rw [Valuation.ne_zero_iff, ← map_natCast (algebraMap D.K (w.adicCompletion D.K)) B.p]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 B.fp.out.ne_zero)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v (B.p : w.adicCompletion D.K) = WithZero.exp k := ⟨_, (WithZero.exp_log h0).symm⟩
  rw [hk, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hv
  refine ⟨(-k).toNat, by omega, fun π hπ => ?_⟩
  rw [map_div₀, map_pow, show Valued.v π = _ from hπ, hk, ← WithZero.exp_nsmul,
    show (-k).toNat • (-1 : ℤ) = k by rw [nsmul_eq_mul]; omega, div_self WithZero.exp_ne_zero]

theorem absNorm_isUnit {c : Coef B} {n : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
    (hun : ∀ a : (chS f).range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) :
    IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : (chS f).range) := by
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above hw
  have hnp : (B.p : 𝓞 D.K) ∉ w.asIdeal := fun h => ArtinGaloisProofs.AuxiliaryPlaceOperator.not_p hi ⟨w, h⟩ rfl
  haveI : Finite (𝓞 D.K ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  haveI := w.isPrime
  have hcop : Nat.Coprime B.p (Ideal.absNorm w.asIdeal) := by
    refine (Nat.Prime.coprime_iff_not_dvd B.fp.out).2 fun hd => hnp ?_
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' B.p hd
    have hx0 : x ≠ 0 := fun e => by
      rw [e, addOrderOf_zero] at hx
      exact B.fp.out.ne_one hx.symm
    have h : (B.p : 𝓞 D.K ⧸ w.asIdeal) * x = 0 := by
      rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
    haveI := Ideal.Quotient.isDomain w.asIdeal
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact (mul_eq_zero.1 h).resolve_right hx0
  refine hun _ ?_
  show ‖((Ideal.absNorm w.asIdeal : ℕ) : Ql B.p)‖ = 1
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  exact hcop

theorem mem_ramified_set_of_mem_places_above_p {w : RamanujanSelberg.Pl D.K} (h : D.LiesAbovePlaceSet₂ D.P w) : D.LiesAbovePlaceSet₂ (↑D.S0 : Set (RamanujanSelberg.Pl D.F)) w := by
  obtain ⟨v, hv, hov⟩ := h
  exact ⟨v, ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv, hov⟩

theorem rn_not_P {n : ℕ} {w : RamanujanSelberg.Pl D.K} (hr : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) (hp : D.LiesAbovePlaceSet₂ D.P w) : False := by
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above hr
  exact ArtinGaloisProofs.AuxiliaryPlaceOperator.not_p hi ⟨w, ArtinGaloisProofs.LevelGaloisStability.p_mem hp⟩ rfl

theorem intertwining_pow_smul {A : Type} [CommRing A] {C : Type*} [Category C] [Preadditive C] [Linear A C] {X : C}
    (g U U' : X ⟶ X) (k : A) (h : g ≫ U' = k • (U ≫ g)) :
    ∀ i : ℕ, g ≫ FiniteModelHeckeGalois.pw U' i = k ^ i • (FiniteModelHeckeGalois.pw U i ≫ g)
  | 0 => by simp [FiniteModelHeckeGalois.pw]
  | i + 1 => by
    show g ≫ (FiniteModelHeckeGalois.pw U' i ≫ U') = k ^ (i + 1) • ((FiniteModelHeckeGalois.pw U i ≫ U) ≫ g)
    rw [← Category.assoc, intertwining_pow_smul g U U' k h i, Linear.smul_comp, Category.assoc, h, Linear.comp_smul, smul_smul,
      Category.assoc, pow_succ]

theorem u_rel {A : Type} [CommRing A] {C : Type*} [Category C] [Preadditive C] [Linear A C] {X : C}
    (g U U' : X ⟶ X) (k s s' : A) (e : ℕ) (h : g ≫ U' = k • (U ≫ g)) (hs : s = s' * k ^ e) :
    (s • FiniteModelHeckeGalois.pw U e) ≫ g = g ≫ (s' • FiniteModelHeckeGalois.pw U' e) := by
  rw [Linear.comp_smul, intertwining_pow_smul g U U' k h, Linear.smul_comp, smul_smul, hs]

theorem linear_smul_sub_id_comp_intertwines {A : Type} [CommRing A] {C : Type*} [Category C] [Preadditive C] [Linear A C] {X : C}
    (g U U' : X ⟶ X) (a b : A) (h : g ≫ U' = U ≫ g) :
    (a • U - b • 𝟙 X) ≫ g = g ≫ (a • U' - b • 𝟙 X) := by
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
    Category.id_comp, h]

theorem linear_smul_sub_smul_comp_intertwines {A : Type} [CommRing A] {C : Type*} [Category C] [Preadditive C] [Linear A C] {X : C}
    (g U U' V V' : X ⟶ X) (a b : A) (h : g ≫ U' = U ≫ g) (h2 : g ≫ V' = V ≫ g) :
    (a • U - b • V) ≫ g = g ≫ (a • U' - b • V') := by
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp, h, h2]

theorem n_perms {A : Type} [CommRing A] {κ : Type} {C : Type*} [Category C] [Preadditive C] [Linear A C] {X : C}
    (g : X ⟶ X) {b : ℕ} (eR : Equiv.Perm κ) (sP : κ × Fin (b + 2) → A) (sM : κ × Fin (b + 1) → A)
    (kP : κ × Fin (b + 2) → A) (kM : κ × Fin (b + 1) → A) (P : κ → Fin (b + 2) → (X ⟶ X)) (M : κ → Fin (b + 1) → (X ⟶ X))
    (hsP : ∀ w i, sP (eR w, i) = sP (w, i)) (hsM : ∀ w i, sM (eR w, i) = sM (w, i))
    (hkP : ∀ w i, kP (eR w, i) = kP (w, i)) (hkM : ∀ w i, kM (eR w, i) = kM (w, i))
    (cP : ∀ w i, g ≫ P (eR w) i = P w i ≫ g) (cM : ∀ w i, g ≫ M (eR w) i = M w i ≫ g) :
    (∀ w i, (sP (w, i) • P w i - kP (w, i) • 𝟙 X) ≫ g = g ≫ (sP (eR w, i) • P (eR w) i - kP (eR w, i) • 𝟙 X)) ∧
      ∀ w i, (sM (w, i) • M w i - kM (w, i) • P w ⟨b + 1, Nat.lt_succ_self _⟩) ≫ g =
        g ≫ (sM (eR w, i) • M (eR w) i - kM (eR w, i) • P (eR w) ⟨b + 1, Nat.lt_succ_self _⟩) := by
  refine ⟨fun w i => ?_, fun w i => ?_⟩
  · rw [hsP, hkP]; exact linear_smul_sub_id_comp_intertwines g _ _ _ _ (cP w i)
  · rw [hsM, hkM]; exact linear_smul_sub_smul_comp_intertwines g _ _ _ _ _ _ (cM w i) (cP w _)

theorem cochain_smul_sub_id_comp_intertwines {A : Type} [CommRing A] {X : CochainComplex (ModuleCat.{0} A) ℕ}
    (g U U' : X ⟶ X) (a b : A) (h : g ≫ U' = U ≫ g) :
    (a • U - b • 𝟙 X) ≫ g = g ≫ (a • U' - b • 𝟙 X) :=
  linear_smul_sub_id_comp_intertwines g U U' a b h

theorem cochain_smul_sub_smul_comp_intertwines {A : Type} [CommRing A] {X : CochainComplex (ModuleCat.{0} A) ℕ}
    (g U U' V V' : X ⟶ X) (a b : A) (h : g ≫ U' = U ≫ g) (h2 : g ≫ V' = V ≫ g) :
    (a • U - b • V) ≫ g = g ≫ (a • U' - b • V') :=
  linear_smul_sub_smul_comp_intertwines g U U' V V' a b h h2

def galoisChainMap {c : Coef B} {n cc : ℕ} {W0 : BasicWeightData D} {R : Type} [CommRing R] [Algebra c.O R] {ε : FiniteAdelicGL₁₁ D → Rˣ}
    {γ : AbsGaloisRat} {hγ' : GalK D γ⁻¹} (φ : Rep.res (gK D γ⁻¹ hγ') (TwistedWeightCochains c W0 n cc ε) ⟶ TwistedWeightCochains c W0 n cc ε) :
    LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) :=
  groupCohomology.cochainsMap (gK D γ⁻¹ hγ') φ

end ArtinGaloisProofs.OperatorsCoefficientChange
