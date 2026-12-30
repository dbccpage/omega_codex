import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Quartering
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.IsobaricTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.UnramifiedSupports
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.EulerPolynomials
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicExtensionCharacter
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.S1
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem sph_unr (gl : Glob) {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) (η : Hecke k) {v : AutomorphicTensorProduct.Pl k} (s : (π.loc v).Sph)
    (s' : ((π.tw η).loc v).Sph) : η.Unr v := by
  obtain ⟨Z, -, a⟩ := BaseChangeAndInduction.SupportCharacterSeparation.sat_ex gl π hn s
  obtain ⟨Z', -, a'⟩ := BaseChangeAndInduction.SupportCharacterSeparation.sat_ex gl (π.tw η) hn s'
  obtain ⟨-, -, -, d, -, -, -, t, -⟩ := gl k n π v hn
  have c : Continuous (lch η v) := continuous_heckeChar_localChar η v
  have hd : 0 < dm (localComponentClass π v) := hn.trans_eq d.symm
  rw [(t η).1, supp_tw c hd, a] at a'
  have ne : Z ≠ 0 := fun e => (BaseChangeAndInduction.CyclicBaseChange₃.supp_ne_zero hd) (by rw [a, e]; rfl)
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero ne
  have m : tw (lch η v) (ch (nu _ z)) ∈ Z'.map fun z => ch (nu _ z) := by
    rw [← a']; exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hz)
  obtain ⟨z', -, e⟩ := Multiset.mem_map.1 m
  rw [twist_charClass] at e
  have e2 := congrArg cc e
  rw [centralChar_charClass (nu_cont _), centralChar_charClass (χ := lch η v * nu _ z) (c.mul (nu_cont _))] at e2
  have e3 : (nu (ptV k v) (z' - z)) * nu (ptV k v) z = nu (ptV k v) z' := by
    rw [← nu_add]; congr 1; ring
  have e4 : lch η v = nu _ (z' - z) := mul_right_cancel (e2.symm.trans e3.symm)
  intro u hu
  exact (DFunLike.congr_fun e4 u).trans (BaseChangeAndInduction.TwistActionPoleCount.absValuePow_unramified v _ u hu)
theorem sph_tw {n : ℕ} {π : Cusp k (Fin n)} (χ : Hecke k) {v : AutomorphicTensorProduct.Pl k} (hχ : χ.Unr v) (h : (π.loc v).Sph) :
    ((π.tw χ).loc v).Sph := by
  obtain ⟨e, he⟩ := (LocalCoefficients.locF_holds k n (π.tw χ) v).2.2.1 _ ((LocalCoefficients.locF_holds k n π v).2.2.2.1 χ)
  obtain ⟨y, a, b⟩ := h
  refine ⟨e y, fun z => a (e.injective (z.trans e.map_zero.symm)), fun κ hκ => (he κ y).symm.trans (congrArg e ?_)⟩
  show (((((χ.loc v).comp Matrix.GeneralLinearGroup.det) κ : _) : ℂ) • (π.loc v).π κ) y = y
  have d : ‖((Matrix.GeneralLinearGroup.det κ : (AdelicSymplecticBasics.Fv k v)ˣ) : AdelicSymplecticBasics.Fv k v)‖ = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]; exact (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hκ).2
  have d' : χ.loc v (Matrix.GeneralLinearGroup.det κ) = 1 := hχ _ d
  rw [MonoidHom.comp_apply, d', Units.val_one]; simpa using b κ hκ
def UnitaryHeckeCharacters (K : Fld) [NumberField K] : Subgroup (IdeleGroup₃ K →* ℂˣ) where
  carrier := {χ | Continuous χ ∧ (∀ a, χ (principalIdele₂ K a) = 1) ∧ ∀ a, ‖(χ a : ℂ)‖ = 1}
  one_mem' := ⟨continuous_const, fun _ => rfl, fun _ => by simp⟩
  mul_mem' {a b} ha hb := ⟨ha.1.mul hb.1, fun x => by simp [ha.2.1, hb.2.1], fun x => by simp [ha.2.2, hb.2.2]⟩
  inv_mem' {a} ha := ⟨ha.1.inv, fun x => by simp [ha.2.1], fun x => by simp [ha.2.2]⟩
def toH (ψ : UnitaryHeckeCharacters K) : Hecke K := ⟨ψ.1, ψ.2.1, ψ.2.2.1⟩
def ofH (ψ : Hecke K) (u : UH ψ) : UnitaryHeckeCharacters K := ⟨ψ.χ, ψ.cont, ψ.triv, u⟩
theorem uh (ψ : UnitaryHeckeCharacters K) : UH (toH ψ) := ψ.2.2.2
instance act : MulAction (UnitaryHeckeCharacters K) (CF K) where
  smul ψ ρ := cf (ρ.f.tw (toH ψ)) ρ.2
  one_smul ρ := by
    show cf (ρ.f.tw (toH 1)) ρ.2 = ρ
    rw [Cusp.tw_triv ρ.f (χ := toH 1) fun _ => rfl]; rfl
  mul_smul a b ρ := by
    show cf (ρ.f.tw (toH (a * b))) ρ.2 = cf ((ρ.f.tw (toH b)).tw (toH a)) ρ.2
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.tw_mul, show toH (a * b) = (toH b).mul (toH a) from
      Hecke.ext' fun x => congrArg Units.val (mul_comm (a.1 x) (b.1 x))]
def lv (w : AutomorphicTensorProduct.Pl K) (u : (AdelicSymplecticBasics.Fv K w)ˣ) : UnitaryHeckeCharacters K →* ℂˣ where
  toFun ψ := (toH ψ).loc w u
  map_one' := Hecke.loc_apply _ _ _
  map_mul' a b := by simp only [Hecke.loc_apply]; rfl
def UnramifiedUnitaryHeckeCharacters (w : AutomorphicTensorProduct.Pl K) : Subgroup (UnitaryHeckeCharacters K) where
  carrier := {ψ | (toH ψ).Unr w}
  one_mem' u _ := map_one (lv w u)
  mul_mem' {a b} ha hb u hu := (map_mul (lv w u) a b).trans (by
    rw [show lv w u a = 1 from ha u hu, show lv w u b = 1 from hb u hu, one_mul])
  inv_mem' {a} ha u hu := (map_inv (lv w u) a).trans (by rw [show lv w u a = 1 from ha u hu, inv_one])
theorem mem_unramified_iff_trivial_on_units {w : AutomorphicTensorProduct.Pl K} {ψ : UnitaryHeckeCharacters K} : ψ ∈ UnramifiedUnitaryHeckeCharacters w ↔ ∀ u : (AdelicSymplecticBasics.Fv K w)ˣ, ‖u.val‖ = 1 → lv w u ψ = 1 := Iff.rfl
def cjP (σ : K ≃+* K) : UnitaryHeckeCharacters K →* UnitaryHeckeCharacters K where
  toFun ψ := ofH (LocalCoefficients.BaseChangeRankOne.cjH σ (toH ψ)) fun _ => uh ψ _
  map_one' := rfl
  map_mul' _ _ := rfl
def pl (σ : K ≃+* K) (v : AutomorphicTensorProduct.Pl K) : AutomorphicTensorProduct.Pl K := (plE σ).symm v
theorem exists_localUnits_equiv_conj (σ : K ≃+* K) {v w : AutomorphicTensorProduct.Pl K} (h : v = plE σ w) : ∃ E : (AdelicSymplecticBasics.Fv K v)ˣ ≃* (AdelicSymplecticBasics.Fv K w)ˣ,
    (∀ u, ‖(E u).val‖ = ‖u.val‖) ∧ SymplecticTransfer.qv w = SymplecticTransfer.qv v ∧ ∀ ψ u, lv v u (cjP σ ψ) = lv w (E u) ψ := by
  subst h
  refine ⟨Units.mapEquiv (completionTransportEquiv σ w).toMulEquiv, fun u => norm_completionTransportEquiv w _, Over.residue_card_eq_of_over (over_placeTransport σ w), fun ψ u => ?_⟩
  show (LocalCoefficients.BaseChangeRankOne.cjH σ (toH ψ)).loc _ u = (toH ψ).loc w _
  rw [Hecke.loc_apply, Hecke.loc_apply]
  exact congrArg ψ.1 (LocalCoefficients.Lift.cjI_jI_of_eq_plE σ rfl (f := (completionTransportEquiv σ w).toRingHom) ⟨continuous_completionTransportEquiv w, completionTransportEquiv_toV w⟩ u)
theorem conj_localChar_and_unramified (σ : K ≃+* K) (v : AutomorphicTensorProduct.Pl K) : ∃ E : (AdelicSymplecticBasics.Fv K v)ˣ ≃* (AdelicSymplecticBasics.Fv K (pl σ v))ˣ,
    (∀ u, ‖(E u).val‖ = ‖u.val‖) ∧ (∀ ψ u, lv v u (cjP σ ψ) = lv (pl σ v) (E u) ψ) ∧
    ∀ ψ ∈ UnramifiedUnitaryHeckeCharacters (pl σ v), cjP σ ψ ∈ UnramifiedUnitaryHeckeCharacters v ∧ lv v (SymplecticTransfer.unif v) (cjP σ ψ) = lv _ (SymplecticTransfer.unif (pl σ v)) ψ := by
  obtain ⟨E, a, b, c⟩ := exists_localUnits_equiv_conj σ (v := v) (w := pl σ v) ((plE σ).apply_symm_apply v).symm
  refine ⟨E, a, c, fun ψ h => ⟨fun u hu => (c ψ u).trans (h _ ((a u).trans hu)), ?_⟩⟩
  rw [c]
  have := LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar.val (c := (toH ψ).loc (pl σ v)) h (x := E (SymplecticTransfer.unif v)) (k := 1) (by rw [a, b, SymplecticTransfer.norm_unif]; simp)
  rw [zpow_one] at this
  exact this
theorem exG (hg : GalOver k K) : ∃ (Γ : Type) (_ : Fintype Γ) (t : Γ → K ≃+* K) (g₁ : Γ), (∀ v, pl (t g₁) v = v) ∧
    (∀ g v, und hg.1 (pl (t g) v) = und hg.1 v) ∧ ∀ v, SplitIn hg.1 (und hg.1 v) → Function.Injective (fun g => pl (t g) v) ∧
      Finset.univ.image (fun g => pl (t g) v) = ov hg.1 (und hg.1 v) := by
  let _ := ClassFieldsTheory.I.alg hg.1
  have gal := (ClassFieldsTheory.I.gal_res hg).1
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  have u : ∀ (g : K ≃ₐ[k] K) v, und hg.1 (pl g.toRingEquiv v) = und hg.1 v := fun g v => by
    rw [← TotallyRealFunctoriality.und_plE_eq_und_of_fixF (σ := g.toRingEquiv) (RingHom.ext fun a => g.commutes a), pl, Equiv.apply_symm_apply]
  refine ⟨K ≃ₐ[k] K, Fintype.ofFinite _, fun g => g.toRingEquiv, 1, fun v => ?_, u, fun v s => ?_⟩
  · exact (Equiv.symm_apply_eq _).2 (Over.eq fun a => Iff.rfl)
  let _ : Fintype (K ≃ₐ[k] K) := Fintype.ofFinite _
  have im : Finset.univ.image (fun g : K ≃ₐ[k] K => pl g.toRingEquiv v) = ov hg.1 (und hg.1 v) := by
    ext x
    rw [BaseChangeAndInduction.mem_placesOver₆, Finset.mem_image]
    refine ⟨fun ⟨g, _, e⟩ => e ▸ u g v, fun e => ?_⟩
    obtain ⟨σ, f, e'⟩ := TotallyRealFunctoriality.orb_gal hg.1 hg x v e
    exact ⟨{ σ with commutes' := fun a => DFunLike.congr_fun f a }, Finset.mem_univ _, (Equiv.symm_apply_eq _).2 e'.symm⟩
  refine ⟨?_, im⟩
  have c : (Finset.univ.image (fun g : K ≃ₐ[k] K => pl g.toRingEquiv v)).card = (Finset.univ : Finset (K ≃ₐ[k] K)).card := by
    rw [im, Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, ← Set.ncard_coe_finset, ← setOf_placeUnder_eq_placesOver₂, s,
      (CharactersWithLocalConditions.relfinrank_eq hg.1).1]
    exact (BaseChangeAndInduction.Q.finrank_eq hg.1).symm
  intro a b e
  exact Finset.card_image_iff.1 c (Finset.mem_univ a) (Finset.mem_univ b) e
theorem key {x y : ℂˣ} {M N α β : ℕ} (M0 : 0 < M) (hx : x ^ M = 1) (b0 : 0 < β) (hb : β ≤ N) (hy : N * M < orderOf y)
    (e : x⁻¹ ^ α * y⁻¹ ^ β = 1) : False := by
  have : y ^ (β * M) = 1 := by
    have h := congrArg (· ^ M) e
    simp only [mul_pow, one_pow, inv_pow, ← pow_mul] at h
    rw [mul_comm α, pow_mul, hx] at h
    simpa using h
  exact absurd (orderOf_le_of_pow_eq_one (Nat.mul_pos b0 M0) this) (not_le.2 ((Nat.mul_le_mul_right M hb).trans_lt hy))
theorem key0 {x : ℂˣ} {N α : ℕ} (a0 : 0 < α) (ha : α ≤ N) (hx : N < orderOf x) (e : x⁻¹ ^ α = 1) : False :=
  absurd (orderOf_le_of_pow_eq_one a0 (by simpa using e)) (not_le.2 (ha.trans_lt hx))
end SolubleTowers.S1
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.S1
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
variable {F k K : Fld} [NumberField F] [NumberField k] [NumberField K]
theorem ex_pt (v : AutomorphicTensorProduct.Pl K) : ∃ P hP, (PolarisedDeformation.pt K P hP).v = v :=
  ⟨(ptV K v).P, (ptV K v).max, IsDedekindDomain.HeightOneSpectrum.ext (ptV K v).ov⟩
theorem under_place_eq (h : k ≤ K) (P hP) : und h (PolarisedDeformation.pt K P hP).v = (PolarisedDeformation.pt k P hP).v :=
  ((CMBaseChange.f1 k k ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩).2.2.2.1 k K h P hP).1
theorem spherical_of_good_place {H : F ≤ K} {A : Isob K} {w x} (g : Gd H A w) (e : und H x = und H w) : SphI A x := by
  obtain ⟨P, hP, rfl⟩ := ex_pt x
  exact (g P hP ((under_place_eq H P hP).symm.trans e)).2
theorem unramifiedIn_of_good_place (h : F ≤ k) (hg : GalOver k K) {A : Isob K} {w v} (g : Gd (h.trans hg.1) A w)
    (e : und h v = und (h.trans hg.1) w) : UnrIn hg.1 v := by
  obtain ⟨P, hP, rfl⟩ := ex_pt v
  exact ((CMBaseChange.f1 k K hg).2.1 P hP).2 ((inf_le_inf_left _ (Gal_anti h)).trans (g P hP ((under_place_eq h P hP).symm.trans e)).1)
theorem ev_fib (H : F ≤ K) {p : AutomorphicTensorProduct.Pl K → Prop} (e : ∀ᶠ x in cofinite, p x) :
    ∀ᶠ w in cofinite, ∀ x, und H x = und H w → p x := BaseChangeAndInduction.eventually_placeUnder (P := fun v => ∀ x, und H x = v → p x) ((BaseChangeAndInduction.ev_ov' (h := H)).1 e)
theorem eventually_good_place₂ (gl : Glob) (H : F ≤ K) (A : Isob K) : ∀ᶠ w in cofinite, Gd H A w := by
  have s1 : ∀ᶠ w : AutomorphicTensorProduct.Pl K in cofinite, SphI A w :=
    ((Filter.eventually_all_finset A.toFinset).2 fun π _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph gl π).mono
      fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
  filter_upwards [ev_fib H s1, BaseChangeAndInduction.eventually_placeUnder (h := H) (ClassFieldsTheory.A.ram_ae F K)] with w a b P hP e
  exact ⟨inf_le_left.trans (b P (((PolarisedDeformation.pt F P hP).ov).trans (congrArg (·.asIdeal) e))), a _ ((under_place_eq H P hP).trans e)⟩
def U (H : F ≤ K) (w : AutomorphicTensorProduct.Pl K) : Subgroup (UnitaryHeckeCharacters K × UnitaryHeckeCharacters K) where
  carrier := {p | ∀ x, und H x = und H w → p.1 ∈ UnramifiedUnitaryHeckeCharacters x ∧ p.2 ∈ UnramifiedUnitaryHeckeCharacters x}
  one_mem' x _ := ⟨one_mem _, one_mem _⟩
  mul_mem' ha hb x e := ⟨mul_mem (ha x e).1 (hb x e).1, mul_mem (ha x e).2 (hb x e).2⟩
  inv_mem' ha x e := ⟨inv_mem (ha x e).1, inv_mem (ha x e).2⟩
theorem U_ae (H : F ≤ K) (p : UnitaryHeckeCharacters K × UnitaryHeckeCharacters K) : ∀ᶠ w in cofinite, p ∈ U H w :=
  ev_fib H ((BaseChangeAndInduction.eta_unr_ae (toH p.1)).and (BaseChangeAndInduction.eta_unr_ae (toH p.2)))
theorem satake_ne_zero_of_spherical (gl : Glob) {A : Isob K} {x} (s : SphI A x) : ∀ a ∈ satI A x, a ≠ 0 := fun a ha => by
  obtain ⟨π, m, ha⟩ := Multiset.mem_bind.1 ha
  exact BaseChangeAndInduction.SupportCharacterSeparation.sat_ne gl π.f π.2 (s π m) a ha
theorem tw_at (gl : Glob) {A : Isob K} {x} (s : SphI A x) {ψ : UnitaryHeckeCharacters K} (u : ψ ∈ UnramifiedUnitaryHeckeCharacters x) : SphI (twI (toH ψ) A) x ∧
    satI (twI (toH ψ) A) x = (satI A x).map (· * (lv x (SymplecticTransfer.unif x) ψ : ℂ)) := by
  refine ⟨fun π m => ?_, ?_⟩
  · obtain ⟨ρ, m', rfl⟩ := Multiset.mem_map.1 m
    exact sph_tw _ u (s ρ m')
  · simp only [satI, twI, Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr fun ρ m => BaseChangeAndInduction.SupportCharacterSeparation.sat_tw gl ρ.f ρ.2 _ (s ρ m) (sph_tw _ u (s ρ m))
theorem tens_sum {Γ : Type} [Fintype Γ] (a b : Γ → Multiset ℂ) :
    tens (∑ g, a g) (∑ g, b g) = ∑ i : Γ × Γ, tens (a i.1) (b i.2) := by
  rw [Fintype.sum_prod_type]
  exact CMBaseChange.tens_bind Finset.univ.val Finset.univ.val a b
variable {d : ℕ} {s : G} {σ : K ≃+* K} {η : Hecke k} {Γ : Type} [Fintype Γ] {t : Γ → K ≃+* K}
theorem exists_induction_satake_of_split (gl : Glob) (hN : NonUnitaryIsobaricCyclicTransfer) (C : CycExt k K d s σ η) (hd : d.Prime) (ai : AllAutomorphicInduction C.le) (h : F ≤ k)
    (h3 : ∀ v, SplitIn C.le (und C.le v) → Function.Injective (fun g => pl (t g) v) ∧
      Finset.univ.image (fun g => pl (t g) v) = ov C.le (und C.le v))
    (X : Isob K) (uX : AutomorphicTensorProduct.Unit X) (ψ : UnitaryHeckeCharacters K) : ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ ∀ (Y : Isob K) w, Gd (h.trans C.le) Y w →
      (∀ x, und (h.trans C.le) x = und (h.trans C.le) w → SphI X x ∧ ψ ∈ UnramifiedUnitaryHeckeCharacters x) →
      (∀ v, und h v = und (h.trans C.le) w → SphI A v) ∧ (SplitIn C.le (und C.le w) →
        satI A (und C.le w) = ∑ g, (satI X (pl (t g) w)).map (· * (lv _ (SymplecticTransfer.unif (pl (t g) w)) ψ : ℂ))) := by
  obtain ⟨A, uA, hA⟩ := (hN k K d s σ η C hd).2 ai (twI (toH ψ) X)
  refine ⟨A, uA (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricTwist (uh ψ) uX), fun Y w g hx => ?_⟩
  have T : ∀ v, und h v = und (h.trans C.le) w → ∀ x, und C.le x = v → SphI (twI (toH ψ) X) x ∧
      satI (twI (toH ψ) X) x = (satI X x).map (· * (lv x (SymplecticTransfer.unif x) ψ : ℂ)) := fun v e x ex =>
    have a := hx x ((BaseChangeAndInduction.placeUnder_trans₂ h C.le x).trans ((congrArg (und h) ex).trans e)); tw_at gl a.1 a.2
  have R := fun v e => hA v (unramifiedIn_of_good_place h (AutomorphicTensorProduct.galOver_of_cyc C) g e) fun x ex => (T v e x ex).1
  refine ⟨fun v e => (R v e).1, fun sp => ?_⟩
  have e0 := (BaseChangeAndInduction.placeUnder_trans₂ h C.le w).symm
  obtain ⟨r1, r2⟩ := R _ e0
  obtain ⟨inj, im⟩ := h3 w sp
  have m : ∀ g, und C.le (pl (t g) w) = und C.le w := fun g =>
    BaseChangeAndInduction.mem_placesOver₆.1 (im ▸ Finset.mem_image_of_mem _ (Finset.mem_univ g))
  refine BaseChangeAndInduction.eq_of_eulerPoly_eq (satake_ne_zero_of_spherical gl r1) (fun a ha => ?_) ?_
  · obtain ⟨g, -, ha⟩ := Multiset.mem_sum.1 ha
    rw [← (T _ e0 _ (m g)).2] at ha
    exact satake_ne_zero_of_spherical gl (T _ e0 _ (m g)).1 a ha
  rw [r2, CMBaseChange.inducedEulerFactor, ← im, Finset.prod_image fun a _ b _ e => inj e, BaseChangeAndInduction.eulerPoly_sum₃]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [(((AutomorphicTensorProduct.places k K d s σ η C hd _).2.2.2.2.2.1 _ (m g)).2.2.2 sp).1, Polynomial.expand_one, (T _ e0 _ (m g)).2]
def lam (t : Γ → K ≃+* K) (i : Γ × Γ) : UnitaryHeckeCharacters K × UnitaryHeckeCharacters K →* UnitaryHeckeCharacters K := (cjP (t i.1)).coprod (cjP (t i.2))
theorem conjProd_unramified_and_value {H : F ≤ K} (h2 : ∀ g v, und H (pl (t g) v) = und H v) {w p} (u : p ∈ U H w) (i : Γ × Γ) :
    lam t i p ∈ UnramifiedUnitaryHeckeCharacters w ∧ lv w (SymplecticTransfer.unif w) (lam t i p) =
      lv _ (SymplecticTransfer.unif (pl (t i.1) w)) p.1 * lv _ (SymplecticTransfer.unif (pl (t i.2) w)) p.2 := by
  obtain ⟨_, -, -, a⟩ := conj_localChar_and_unramified (t i.1) w
  obtain ⟨_, -, -, b⟩ := conj_localChar_and_unramified (t i.2) w
  have a' := a _ (u _ (h2 i.1 w)).1
  have b' := b _ (u _ (h2 i.2 w)).2
  exact ⟨mul_mem a'.1 b'.1, by rw [← a'.2, ← b'.2, ← map_mul]; rfl⟩
theorem exS (gl : Glob) (hN : NonUnitaryIsobaricCyclicTransfer) (C : CycExt k K d s σ η) (hd : d.Prime) (ai : AllAutomorphicInduction C.le) (bc : AllUnitaryCuspFormsHaveBaseChange C.le) (h : F ≤ k)
    (tp : HasTensorProducts h) (h2 : ∀ g v, und (h.trans C.le) (pl (t g) v) = und (h.trans C.le) v)
    (h3 : ∀ v, SplitIn C.le (und C.le v) → Function.Injective (fun g => pl (t g) v) ∧
      Finset.univ.image (fun g => pl (t g) v) = ov C.le (und C.le v))
    (X Z : Isob K) (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (p : UnitaryHeckeCharacters K × UnitaryHeckeCharacters K) : ∃ B : Isob K, ∀ w, Gd (h.trans C.le) (X + Z) w →
      p ∈ U (h.trans C.le) w → SphI B w ∧ (SplitIn C.le (und C.le w) → satI B w = ∑ i : Γ × Γ,
        (tens (satI X (pl (t i.1) w)) (satI Z (pl (t i.2) w))).map ((lv w (SymplecticTransfer.unif w) (lam t i p) : ℂ) * ·)) := by
  obtain ⟨A₁, u₁, a₁⟩ := exists_induction_satake_of_split gl hN C hd ai h h3 X uX p.1
  obtain ⟨A₂, u₂, a₂⟩ := exists_induction_satake_of_split gl hN C hd ai h h3 Z uZ p.2
  obtain ⟨T, hT⟩ := tp A₁ A₂ u₁ u₂
  obtain ⟨B, -, -, hB⟩ := (hN k K d s σ η C hd).1 bc T
  refine ⟨B, fun w g u => ?_⟩
  obtain ⟨b₁, c₁⟩ := a₁ _ w g fun x e => ⟨fun π m => spherical_of_good_place g e π (Multiset.mem_add.2 (.inl m)), (u x e).1⟩
  obtain ⟨b₂, c₂⟩ := a₂ _ w g fun x e => ⟨fun π m => spherical_of_good_place g e π (Multiset.mem_add.2 (.inr m)), (u x e).2⟩
  obtain ⟨t1, t2⟩ := hT (und C.le w) trivial fun P hP e => by
    rw [← BaseChangeAndInduction.placeUnder_trans₂ h C.le] at e
    have e' := (under_place_eq h P hP).trans e
    exact ⟨(g P hP e).1.trans (Gal_anti C.le), fun π m => (Multiset.mem_add.1 m).elim (b₁ _ e' π) (b₂ _ e' π)⟩
  refine ⟨(hB w t1).1, fun sp => ?_⟩
  rw [(hB w t1).2, (((AutomorphicTensorProduct.places k K d s σ η C hd _).2.2.2.2.2.1 _ rfl).2.2.2 sp).1, t2, c₁ sp, c₂ sp, tens_sum]
  simp only [pow_one, Multiset.map_id']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CMBaseChange.tens_map, (conjProd_unramified_and_value h2 u i).2, Units.val_mul]
end SolubleTowers.S1
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.S1
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {F k K : Fld} [NumberField F] [NumberField k] [NumberField K] {Γ : Type} [Fintype Γ] {t : Γ → K ≃+* K} {H : F ≤ K}
theorem fin_of {ψ : Hecke K} (f : Fin0 ψ) (u : UH ψ) : ∃ M, 0 < M ∧ ofH ψ u ^ M = 1 := by
  obtain ⟨M, M0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 f.1
  exact ⟨M, M0, Subtype.ext e⟩
theorem off (h2 : ∀ g v, und H (pl (t g) v) = und H v) {w} (inj : Function.Injective fun g => pl (t g) w) {g₀ : Γ} {ψ : Hecke K}
    (u : UH ψ) (h : ∀ x, x ≠ pl (t g₀) w → und H x = und H (pl (t g₀) w) → lch ψ x = 1) :
    ∀ g, g ≠ g₀ → ∀ y, lv w y (cjP (t g) (ofH ψ u)) = 1 := fun g ne y => by
  obtain ⟨E, -, c, -⟩ := conj_localChar_and_unramified (t g) w
  rw [c]
  exact DFunLike.congr_fun (h _ (fun e => ne (inj e)) ((h2 g w).trans (h2 g₀ w).symm)) _
theorem mkR (hM : Mark) (h2 : ∀ g v, und H (pl (t g) v) = und H v) {w} (inj : Function.Injective fun g => pl (t g) w)
    (T : Finset (AutomorphicTensorProduct.Pl K)) (hT : ∀ x ∈ T, und H w ≠ und H x) (g₀ : Γ) (N : ℕ) : ∃ (ψ : UnitaryHeckeCharacters K) (M : ℕ), 0 < M ∧ ψ ^ M = 1 ∧
      (∀ x, (∃ y ∈ T, und H x = und H y) → ψ ∈ UnramifiedUnitaryHeckeCharacters x) ∧ (∀ g, g ≠ g₀ → ∀ y, lv w y (cjP (t g) ψ) = 1) ∧
      ∃ y : (AdelicSymplecticBasics.Fv K w)ˣ, ‖y.val‖ = 1 ∧ N < orderOf (lv w y (cjP (t g₀) ψ)) := by
  obtain ⟨ψ, f, u, a, b, y, y1, c⟩ := (hM F K H T (pl (t g₀) w) N).2 fun x m => (h2 g₀ w).symm ▸ hT x m
  obtain ⟨M, M0, e⟩ := fin_of f u
  obtain ⟨E, n, l, -⟩ := conj_localChar_and_unramified (t g₀) w
  refine ⟨ofH ψ u, M, M0, e, a, off h2 inj u b, E.symm y, ?_, ?_⟩
  · rw [← n, E.apply_symm_apply]; exact y1
  · rw [l, E.apply_symm_apply]; exact c
theorem mkU (hM : Mark) (h2 : ∀ g v, und H (pl (t g) v) = und H v) {w} (inj : Function.Injective fun g => pl (t g) w)
    (w₀ : AutomorphicTensorProduct.Pl K) (g₀ : Γ) (N : ℕ) : ∃ (ψ : UnitaryHeckeCharacters K) (M : ℕ), 0 < M ∧ ψ ^ M = 1 ∧
      (∀ x, und H x = und H w ∨ und H x = und H w₀ → ψ ∈ UnramifiedUnitaryHeckeCharacters x) ∧ (∀ g, g ≠ g₀ → ∀ y, lv w y (cjP (t g) ψ) = 1) ∧
      N < orderOf (lv w (SymplecticTransfer.unif w) (cjP (t g₀) ψ)) := by
  obtain ⟨ψ, f, u, a, c, b⟩ := (hM F K H {w₀} (pl (t g₀) w) N).1
  obtain ⟨M, M0, e⟩ := fin_of f u
  obtain ⟨E, -, -, l⟩ := conj_localChar_and_unramified (t g₀) w
  refine ⟨ofH ψ u, M, M0, e, fun x hx => a x (hx.imp (fun e => e.trans (h2 g₀ w).symm) fun e => ⟨_, Finset.mem_singleton_self _, e⟩),
    off h2 inj u b, ?_⟩
  rw [(l (ofH ψ u) (a _ (.inl rfl))).2]; exact c
theorem ratio {w : AutomorphicTensorProduct.Pl K} {i₀ : Γ × Γ} {p : UnitaryHeckeCharacters K × UnitaryHeckeCharacters K} (a : ∀ g, g ≠ i₀.1 → ∀ y, lv w y (cjP (t g) p.1) = 1)
    (b : ∀ g, g ≠ i₀.2 → ∀ y, lv w y (cjP (t g) p.2) = 1) (y) (i : Γ × Γ) : lv w y (lam t i p / lam t i₀ p) =
      (lv w y (cjP (t i₀.1) p.1))⁻¹ ^ (if i.1 = i₀.1 then 0 else 1) * (lv w y (cjP (t i₀.2) p.2))⁻¹ ^ (if i.2 = i₀.2 then 0 else 1) := by
  simp only [lam, MonoidHom.coprod_apply, map_div, map_mul]
  rw [mul_div_mul_comm]
  congr 1 <;> split_ifs with e
  · rw [e]; simp
  · rw [a _ e]; simp
  · rw [e]; simp
  · rw [b _ e]; simp
theorem pw {w : AutomorphicTensorProduct.Pl K} {y} {σ : K ≃+* K} {ψ : UnitaryHeckeCharacters K} {M : ℕ} (e : ψ ^ M = 1) : lv w y (cjP σ ψ) ^ M = 1 := by
  rw [← map_pow, ← map_pow, e, map_one, map_one]
theorem exists_heckePair_ratio_prod_ramified (hM : Mark) (h2 : ∀ g v, und H (pl (t g) v) = und H v) {w} (inj : Function.Injective fun g => pl (t g) w)
    (T : Finset (AutomorphicTensorProduct.Pl K)) (hT : ∀ x ∈ T, und H w ≠ und H x) (i₀ : Γ × Γ) : ∃ p : UnitaryHeckeCharacters K × UnitaryHeckeCharacters K, (∀ x ∈ T, p ∈ U H x) ∧
      ∀ J : Finset (Γ × Γ), J.Nonempty → i₀ ∉ J → ∏ i ∈ J, (lam t i p / lam t i₀ p) ∉ UnramifiedUnitaryHeckeCharacters w := by
  obtain ⟨ψ, M, M0, e, a, b, y, y1, c⟩ := mkR hM h2 inj T hT i₀.1 (Fintype.card (Γ × Γ))
  obtain ⟨ψ', M', -, -, a', b', y', y1', c'⟩ := mkR hM h2 inj T hT i₀.2 (Fintype.card (Γ × Γ) * M)
  refine ⟨(ψ, ψ'), fun x m z ez => ⟨a z ⟨x, m, ez⟩, a' z ⟨x, m, ez⟩⟩, fun J ⟨j, hj⟩ n un => ?_⟩
  have le : ∀ q : Γ × Γ → Prop, ∑ i ∈ J, (if q i then 0 else 1) ≤ Fintype.card (Γ × Γ) := fun q =>
    (Finset.sum_le_card_nsmul J _ 1 fun i _ => by split_ifs <;> simp).trans (by simpa using Finset.card_le_univ J)
  have R : ∀ y : (AdelicSymplecticBasics.Fv K w)ˣ, ‖y.val‖ = 1 → (lv w y (cjP (t i₀.1) ψ))⁻¹ ^ (∑ i ∈ J, if i.1 = i₀.1 then 0 else 1) *
      (lv w y (cjP (t i₀.2) ψ'))⁻¹ ^ (∑ i ∈ J, if i.2 = i₀.2 then 0 else 1) = 1 := fun y hy => by
    rw [← mem_unramified_iff_trivial_on_units.1 un y hy, map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (ratio (p := (ψ, ψ')) b b' y i).symm
  rcases Nat.eq_zero_or_pos (∑ i ∈ J, if i.2 = i₀.2 then 0 else 1) with z | z
  · have r := R y y1
    rw [z, pow_zero, mul_one] at r
    refine key0 (Nat.pos_of_ne_zero fun z' => n ?_) (le _) c r
    have e1 := Finset.sum_eq_zero_iff.1 z' j hj
    have e2 := Finset.sum_eq_zero_iff.1 z j hj
    have : j = i₀ := Prod.ext (by simpa using e1) (by simpa using e2)
    exact this ▸ hj
  · exact key M0 (pw e) z (le _) c' (R y' y1')
theorem exists_heckePair_ratio_orderOf_gt (hM : Mark) (h2 : ∀ g v, und H (pl (t g) v) = und H v) {w} (inj : Function.Injective fun g => pl (t g) w)
    (w₀ : AutomorphicTensorProduct.Pl K) (i₀ : Γ × Γ) (N : ℕ) : ∃ p ∈ U H w ⊓ U H w₀,
      ∀ i, i ≠ i₀ → N < orderOf (lv w (SymplecticTransfer.unif w) (lam t i p / lam t i₀ p)) := by
  obtain ⟨ψ, M, M0, e, a, b, c⟩ := mkU hM h2 inj w₀ i₀.1 N
  obtain ⟨ψ', M', M0', e', a', b', c'⟩ := mkU hM h2 inj w₀ i₀.2 (N * M)
  refine ⟨(ψ, ψ'), ⟨fun x h => ⟨a x (.inl h), a' x (.inl h)⟩, fun x h => ⟨a x (.inr h), a' x (.inr h)⟩⟩, fun i ne => ?_⟩
  rw [ratio (p := (ψ, ψ')) b b']
  have f1 : IsOfFinOrder (lv w (SymplecticTransfer.unif w) (cjP (t i₀.1) ψ)) := isOfFinOrder_iff_pow_eq_one.2 ⟨M, M0, pw e⟩
  have f2 : IsOfFinOrder (lv w (SymplecticTransfer.unif w) (cjP (t i₀.2) ψ')) := isOfFinOrder_iff_pow_eq_one.2 ⟨M', M0', pw e'⟩
  by_contra hn
  have le := not_lt.1 hn
  have po := ((f1.inv.pow (n := if i.1 = i₀.1 then 0 else 1)).mul (f2.inv.pow (n := if i.2 = i₀.2 then 0 else 1))).orderOf_pos
  obtain ⟨m, hm⟩ : ∃ m, m = orderOf ((lv w (SymplecticTransfer.unif w) (cjP (t i₀.1) ψ))⁻¹ ^ (if i.1 = i₀.1 then 0 else 1) *
    (lv w (SymplecticTransfer.unif w) (cjP (t i₀.2) ψ'))⁻¹ ^ (if i.2 = i₀.2 then 0 else 1)) := ⟨_, rfl⟩
  have r := orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq hm.symm)
  rw [← hm] at po le
  by_cases q : i.2 = i₀.2
  · rw [if_pos q, if_neg fun q' => ne (Prod.ext q' q), pow_zero, mul_one, pow_one] at r
    exact key0 po le c r
  · rw [if_neg q, pow_one, mul_pow, ← pow_mul] at r
    exact key M0 (pw e) po le c' r
end SolubleTowers.S1
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.S1
theorem step1 (I : AutomorphicTensorProduct.In) (hS : AlgebraicTwistSeparation) (hM : Mark) (hC : SplitC) (hA : CyclicInductionAndBaseChange) (hN : NonUnitaryIsobaricCyclicTransfer) : Step1 := by
  intro k K _ _ d s σ η C hd adm F _ h tp X Z uX uZ
  have gl := I.glob
  obtain ⟨ai, bc, -⟩ := hA k K d s σ η C hd adm
  obtain ⟨Γ, _, t, g₁, h1, h2', h3⟩ := exG (AutomorphicTensorProduct.galOver_of_cyc C)
  have h2 : ∀ g v, und (h.trans C.le) (pl (t g) v) = und (h.trans C.le) v := fun g v => by
    rw [BaseChangeAndInduction.placeUnder_trans₂ h C.le, BaseChangeAndInduction.placeUnder_trans₂ h C.le]; exact congrArg _ (h2' g v)
  choose S hSS using exS gl hN C hd ai bc h tp h2 h3 X Z uX uZ
  let W := {w : AutomorphicTensorProduct.Pl K // SplitIn C.le (und C.le w) ∧ Gd (h.trans C.le) (X + Z) w}
  have dn : ∀ {q : AutomorphicTensorProduct.Pl K → Prop}, (∀ᶠ w in cofinite, q w) → ∀ᶠ w : W in cofinite, q w.1 := fun e =>
    Subtype.val_injective.tendsto_cofinite.eventually e
  obtain ⟨B, b1, b2⟩ := hS (UnitaryHeckeCharacters K) (UnitaryHeckeCharacters K × UnitaryHeckeCharacters K) (CF K) W (Γ × Γ) (lam t) (fun w => UnramifiedUnitaryHeckeCharacters w.1) (fun w => U (h.trans C.le) w.1)
    (fun w => lv w.1 (SymplecticTransfer.unif w.1)) (fun w ρ => (ρ.f.loc w.1).Sph) (fun w ρ => sat (ρ.f.loc w.1))
    (fun i w => tens (satI X (pl (t i.1) w.1)) (satI Z (pl (t i.2) w.1))) S
    (fun w p i u => (conjProd_unramified_and_value h2 u i).1) (fun p => dn (U_ae _ p)) (fun ρ => dn (BaseChangeAndInduction.UnitarityOfLifts.glob_sph gl ρ))
    (fun w ρ χ sp => ⟨⟨sph_unr gl ρ.f ρ.2 _ sp, fun u => sph_tw _ u sp⟩, fun u =>
      (BaseChangeAndInduction.SupportCharacterSeparation.sat_tw gl ρ.f ρ.2 _ sp (sph_tw _ u sp)).trans (Multiset.map_congr rfl fun _ _ => mul_comm _ _)⟩)
    (fun w ρ sp m => BaseChangeAndInduction.SupportCharacterSeparation.sat_ne gl ρ.f ρ.2 sp 0 m rfl)
    (fun i w m => by
      obtain ⟨a, ha, m⟩ := Multiset.mem_bind.1 m
      obtain ⟨b, hb, m⟩ := Multiset.mem_map.1 m
      exact mul_ne_zero (satake_ne_zero_of_spherical gl (fun π m => spherical_of_good_place w.2.2 (h2 i.1 w.1) π (Multiset.mem_add.2 (.inl m))) a ha)
        (satake_ne_zero_of_spherical gl (fun π m => spherical_of_good_place w.2.2 (h2 i.2 w.1) π (Multiset.mem_add.2 (.inr m))) b hb) m)
    (fun A B e => hC k K d s σ η C hd A B (by
      filter_upwards [((Filter.eventually_cofinite.1 e).image Subtype.val).compl_mem_cofinite,
        eventually_good_place₂ gl (h.trans C.le) (X + Z)] with w a g sp
      by_contra n
      exact a ⟨⟨w, sp, g⟩, n, rfl⟩))
    (fun p w u => ⟨(hSS p w.1 w.2.2 u).1, (hSS p w.1 w.2.2 u).2 w.2.1⟩)
    (fun i₀ T => by
      have fr : ∃ᶠ w in cofinite, SplitIn C.le (und C.le w) := fun e =>
        Multiset.singleton_ne_zero _ (hC k K d s σ η C hd (CMBaseChange.heckeCharIsobaric (Hecke.one K)) 0 (e.mono fun w n sp => absurd sp n))
      have ev := BaseChangeAndInduction.eventually_placeUnder (h := h.trans C.le)
        ((T.image fun x => und (h.trans C.le) x.1).finite_toSet.eventually_cofinite_notMem)
      obtain ⟨w, sp, g, n⟩ := (fr.and_eventually ((eventually_good_place₂ gl (h.trans C.le) (X + Z)).and ev)).exists
      obtain ⟨p, a, b⟩ := exists_heckePair_ratio_prod_ramified hM h2 (h3 w sp).1 (T.image Subtype.val) (fun x m e => by
        obtain ⟨y, m', rfl⟩ := Finset.mem_image.1 m
        exact n (Finset.mem_coe.2 (Finset.mem_image.2 ⟨y, m', e.symm⟩))) i₀
      exact ⟨⟨w, sp, g⟩, fun m => n (Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, m, rfl⟩)), p,
        fun x m => a _ (Finset.mem_image_of_mem _ m), b⟩)
    (fun i₀ w w₀ N => exists_heckePair_ratio_orderOf_gt hM h2 (h3 w.1 w.2.1).1 w₀.1 i₀ N)
  refine ⟨B (g₁, g₁), fun w sp g => ?_, fun w g π m => (hSS 1 w g (one_mem _)).1 π ?_⟩
  · have := b2 (g₁, g₁) ⟨w, sp, g⟩
    simp only [h1] at this
    exact this
  · rw [b1]; exact Multiset.mem_sum.2 ⟨_, Finset.mem_univ _, m⟩
end SolubleTowers
end
end
