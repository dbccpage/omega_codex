import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.RamificationResidueDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.UnitarityCriterion
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanMultisets
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.CharacterParameters
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
namespace E3
open AutomorphicRepresentationsGL hiding WBC
def RepresentationTensorProductClause (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] : Prop :=
  ∀ π π' : UC K, ∃ S : RamanujanSelberg.IsobaricMultiset K, RamanujanSelberg.rkS S = π.1.1 * π'.1.1 ∧
    (∀ w : RamanujanSelberg.Pl K, (∀ x : RamanujanSelberg.Pl K, x.under (𝓞 F) = w.under (𝓞 F) →
        x.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ RamanujanSelberg.sph π x ∧ RamanujanSelberg.sph π' x) →
      RamanujanSelberg.HasIsobaricSatake S w ((RamanujanSelberg.sat π w).bind fun z => (RamanujanSelberg.sat π' w).map (z * ·))) ∧
    (RamanujanSelberg.IsTemperedAlmostEverywhere₄ π ∨ RamanujanSelberg.IsTemperedAlmostEverywhere₄ π' → RamanujanSelberg.IsUnitaryIsobaric S ∧
      (∀ w, RamanujanSelberg.sph π w → RamanujanSelberg.sph π' w → RamanujanSelberg.HasIsobaricSatake S w ((RamanujanSelberg.sat π w).bind fun z => (RamanujanSelberg.sat π' w).map (z * ·))) ∧
      ∀ τ, RamanujanSelberg.isobaricInfChar S τ = (RamanujanSelberg.inf π τ).bind fun z => (RamanujanSelberg.inf π' τ).map (z + ·))
theorem tensor_of {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (T : AutomorphicTransferInputs) (H : RepresentationTensorProductClause F K) :
    Tensor F K := by
  intro f f'
  obtain ⟨π, n1, hs, hi, -, -⟩ := T.dn K f
  obtain ⟨π', n2, hs', hi', -, -⟩ := T.dn K f'
  obtain ⟨S, r0, h1, h2⟩ := H π π'
  obtain ⟨S', r, u, s, i⟩ := T.isobaricSumRealization₂ T.up K S
  refine ⟨S', r.trans (r0.trans (by rw [n1, n2])), fun w a a' hw ha ha' => ?_, fun ht => ?_⟩
  · obtain ⟨p, e⟩ := hs w a ha
    obtain ⟨p', e'⟩ := hs' w a' ha'
    have := h1 w fun x hx => by
      obtain ⟨e1, ⟨b, hb⟩, b', hb'⟩ := hw x hx
      exact ⟨e1, (hs x b hb).1, (hs' x b' hb').1⟩
    rw [e, e'] at this
    exact s _ _ this
  · obtain ⟨u1, u2, u3⟩ := h2 (ht.imp (RamanujanSelberg.TemperedAlmostEverywhereComparison.isTemperedAlmostEverywhere_of_form hs) (RamanujanSelberg.TemperedAlmostEverywhereComparison.isTemperedAlmostEverywhere_of_form hs'))
    refine ⟨u u1, fun w a a' ha ha' => ?_, fun τ l l' hl hl' => ?_⟩
    · obtain ⟨p, e⟩ := hs w a ha
      obtain ⟨p', e'⟩ := hs' w a' ha'
      have := u2 w p p'
      rw [e, e'] at this
      exact s _ _ this
    · have e := u3 τ
      rw [hi τ l hl, hi' τ l' hl'] at e
      rw [← e]; exact i τ
theorem towerTensorProduct_transport_ringEquiv {f k F K : Type} [Field f] [NumberField f] [Field k] [NumberField k] [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra f k] [Algebra F K] (s : f ≃+* F) (σ : k ≃+* K)
    (hc : ∀ x, σ (algebraMap f k x) = algebraMap F K (s x)) (T : AutomorphicTransferInputs) (H : RepresentationTensorProductClause f k) : RepresentationTensorProductClause F K := by
  obtain ⟨plF, hF, -, -⟩ := RamanujanSelberg.RamificationInertiaTransport.tr2 T.tr s
  obtain ⟨plK, hK, fw, bw⟩ := RamanujanSelberg.RamificationInertiaTransport.tr2 T.tr σ
  intro π π'
  obtain ⟨a, da⟩ := fw π
  obtain ⟨a', da'⟩ := fw π'
  obtain ⟨S, r, h1, h2⟩ := H a a'
  choose U hU using bw
  have rkl := T.rkl T.up
  have τ₀ : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  have hn : ∀ x : UC k, (U x).1.1 = x.1.1 := fun x => by
    rw [← ((rkl K).1 (U x)).1 τ₀, ← (hU x).hinf τ₀, ((rkl k).1 x).1]
  have hn' : ∀ {y : UC K} {x : UC k}, RamanujanSelberg.RamificationInertiaTransport.Dat σ plK y x → x.1.1 = y.1.1 := fun {y x} d => by
    rw [← ((rkl K).1 y).1 τ₀, ← d.hinf τ₀, ((rkl k).1 x).1]
  have hu := RamanujanSelberg.RamificationInertiaTransport.under_placeTransport s σ hc plF plK hF hK
  have he : ∀ w : RamanujanSelberg.Pl K, (plK w).asIdeal.ramificationIdx (𝓞 f) = w.asIdeal.ramificationIdx (𝓞 F) := fun w => by
    rw [hK]; exact RamanujanSelberg.RamificationInertiaTransport.e_eq s σ hc w
  have tae : ∀ {y : UC K} {x : UC k}, RamanujanSelberg.RamificationInertiaTransport.Dat σ plK y x → RamanujanSelberg.IsTemperedAlmostEverywhere₄ y → RamanujanSelberg.IsTemperedAlmostEverywhere₄ x := fun {y x} d h =>
    (plK.symm.injective.tendsto_cofinite.eventually h).mono fun w hw => by
      obtain ⟨w, rfl⟩ := plK.surjective w
      simp only [Equiv.symm_apply_apply] at hw
      exact ⟨(d.hsph w).2 hw.1, by rw [d.hsat w hw.1]; exact hw.2⟩
  have sat' : ∀ w (p : RamanujanSelberg.sph π w) (p' : RamanujanSelberg.sph π' w),
      ((RamanujanSelberg.sat a (plK w)).bind fun z => (RamanujanSelberg.sat a' (plK w)).map (z * ·)) =
        (RamanujanSelberg.sat π w).bind fun z => (RamanujanSelberg.sat π' w).map (z * ·) := fun w p p' => by
    rw [da.hsat w p, da'.hsat w p']
  refine ⟨RamanujanSelberg.RamificationInertiaTransport.tS U S, ?_, fun w hw => ?_, fun ht => ?_⟩
  · have : RamanujanSelberg.rkS (RamanujanSelberg.RamificationInertiaTransport.tS U S) = RamanujanSelberg.rkS S := by
      simp only [RamanujanSelberg.rkS, RamanujanSelberg.RamificationInertiaTransport.tS, Multiset.map_map, Function.comp_def, hn]
    rw [this, r, hn' da, hn' da']
  · have h3 := h1 (plK w) fun x₀ hx => by
      obtain ⟨x, rfl⟩ := plK.surjective x₀
      have e : x.under (𝓞 F) = w.under (𝓞 F) := plF.injective (by rw [← hu, ← hu]; exact hx)
      obtain ⟨e1, p, p'⟩ := hw x e
      exact ⟨by rw [he]; exact e1, (da.hsph x).2 p, (da'.hsph x).2 p'⟩
    have hw' := hw w rfl
    rw [sat' w hw'.2.1 hw'.2.2] at h3
    exact RamanujanSelberg.RamificationInertiaTransport.hasIsobaricSatake_transport σ plK hK U hU h3
  · obtain ⟨u1, u2, u3⟩ := h2 (ht.imp (tae da) (tae da'))
    refine ⟨RamanujanSelberg.RamificationInertiaTransport.isUnitaryIsobaric_transport U u1, fun w p p' => ?_, fun τ => ?_⟩
    · have h3 := u2 (plK w) ((da.hsph w).2 p) ((da'.hsph w).2 p')
      rw [sat' w p p'] at h3
      exact RamanujanSelberg.RamificationInertiaTransport.hasIsobaricSatake_transport σ plK hK U hU h3
    · rw [RamanujanSelberg.RamificationInertiaTransport.isobaricInfChar_transport σ plK U hU, u3, da.hinf, da'.hinf]
end E3
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
namespace E3
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (ofUnitaryCusp)
section
variable {F K : Fld} [NumberField F] [NumberField K]
theorem gal_self (k : Fld) : GalOver k k :=
  ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
theorem under_pointPlace_eq (h : F ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) : und h (PolarisedDeformation.pt K P hP).v = (PolarisedDeformation.pt F P hP).v :=
  ((CMBaseChange.f1 F F (gal_self F)).2.2.2.1 F K h P hP).1
theorem eventually_good_place_cofinite (I : AutomorphicTensorProduct.In) (h : F ≤ K) (A : Isob K) : ∀ᶠ w in cofinite, Gd h A w := by
  obtain ⟨L, fL, le, st, -⟩ := CMBaseChange.exists_normalClosure_rat K
  have g : GalOver F L := ⟨h.trans le, fun g _ h hh => mem_Gal.2 fun x hx => by
    have e := mem_Gal.1 hh (g⁻¹ x) (st _ x hx)
    show g (h (g⁻¹ x)) = x
    rw [e]
    show (g * g⁻¹) x = x
    simp⟩
  have : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fL }
  obtain ⟨-, f1b, f1c, f1d, -⟩ := CMBaseChange.f1 F L g
  have e2 : ∀ᶠ v : AutomorphicTensorProduct.Pl F in cofinite, ∀ x : AutomorphicTensorProduct.Pl K, und h x = v → SphI A x := by
    have fin : {x : AutomorphicTensorProduct.Pl K | ¬ SphI A x}.Finite := Filter.eventually_cofinite.1 (sph_ev I A)
    refine Filter.eventually_cofinite.2 ((fin.image (und h)).subset fun v hv => ?_)
    simp only [Set.mem_ofPred_eq, not_forall] at hv
    obtain ⟨x, e, n⟩ := hv
    exact ⟨x, n, e⟩
  filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) f1c, BaseChangeAndInduction.eventually_placeUnder (h := h) e2] with w a b P hP e
  exact ⟨((f1b P hP).1 (e ▸ a)).trans (Gal_anti le), b _ ((f1d F K h P hP).1.trans e)⟩
theorem card_tens (a b : Multiset ℂ) : (tens a b).card = a.card * b.card := by
  unfold tens
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih => simp [Multiset.cons_bind, ih, add_mul, add_comm]
theorem tens_comm (a b : Multiset ℂ) : tens a b = tens b a := by
  unfold tens
  refine (Multiset.bind_map_comm a b).trans ?_
  congr 1; funext z
  exact Multiset.map_congr rfl fun x _ => mul_comm _ _
theorem add_comm' (a b : Multiset ℂ) : (a.bind fun z => b.map (z + ·)) = b.bind fun z => a.map (z + ·) := by
  refine (Multiset.bind_map_comm a b).trans ?_
  congr 1; funext z
  exact Multiset.map_congr rfl fun x _ => add_comm _ _
theorem weakTensorProduct_comm {A B C : Isob K} (h : IsWeakTensorProduct₂ A B C) : IsWeakTensorProduct₂ B A C := h.mono fun v hv => hv.trans (tens_comm _ _)
theorem tensor_of_tempered_ae (I : AutomorphicTensorProduct.In) (hA : TemperedAtSphericalPlaces₂) (hx : WXt) (hi : InfCharTensorAdmissible) {X Z B : Isob K} (adm : Adm K) (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z)
    (tX : CMBaseChange.IsTemperedAlmostEverywhere₃ X) (W : IsWeakTensorProduct₂ X Z B) : AutomorphicTensorProduct.Unit B ∧
      (∀ v, SphI X v → SphI Z v → SphI B v ∧ satI B v = tens (satI X v) (satI Z v)) ∧
      ∀ φ, isobaricInfinitesimalCharacter B φ = (isobaricInfinitesimalCharacter X φ).bind fun p => (isobaricInfinitesimalCharacter Z φ).map (p + ·) := by
  have uB := CMBaseChange.uni I K X Z B uX uZ tX W
  exact ⟨uB, fun v s s' => hx K X Z B v uX uZ uB W (hA K X adm uX tX v s) s', hi K X Z B adm uX uZ uB W⟩
theorem spherical_singleton_add_singleton {π π' : CF K} {w : AutomorphicTensorProduct.Pl K} (a : (π.f.loc w).Sph) (b : (π'.f.loc w).Sph) : SphI ({π} + {π'} : Isob K) w := fun ρ m =>
  (Multiset.mem_add.1 m).elim (fun m => by rw [Multiset.mem_singleton.1 m]; exact a)
    fun m => by rw [Multiset.mem_singleton.1 m]; exact b
theorem temperedAE_ofUnitaryCusp {π : UC K} (h : RamanujanSelberg.IsTemperedAlmostEverywhere₄ π) : CMBaseChange.IsTemperedAlmostEverywhere₃ {ofUnitaryCusp π} := h.mono fun v hv =>
  ⟨isobaric_spherical_singleton_iff.2 hv.1, fun α m => hv.2 α (by rw [isobaric_satake_singleton] at m; exact m)⟩
theorem infChar_singleton_ofUnitaryCusp (π : UC K) (φ : K →+* ℂ) : isobaricInfinitesimalCharacter {ofUnitaryCusp π} φ = RamanujanSelberg.inf π φ := Multiset.singleton_bind _ _
end
theorem tensorTower_fld (I : AutomorphicTensorProduct.In) (T : AutomorphicTransferInputs) (hp : PlaceDictionary₃) (hW : TwF) (tp : TensorProductsOverTowers) (hA : TemperedAtSphericalPlaces₂) (hx : WXt) (hi : InfCharTensorAdmissible)
    {F K : Fld} [NumberField F] [NumberField K] [Algebra F K] (h : F ≤ K) (inc : RamanujanSelberg.Inc F K) (tr : IsTotallyReal F) {n : ℕ}
    (t : PrimeCyclicTowerLe n F K) : RepresentationTensorProductClause F K := by
  intro π π'
  have uX : AutomorphicTensorProduct.Unit {ofUnitaryCusp π} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp π
  have uZ : AutomorphicTensorProduct.Unit {ofUnitaryCusp π'} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp π'
  obtain ⟨B, hB⟩ := tp n F K h tr t {ofUnitaryCusp π} {ofUnitaryCusp π'} uX uZ
  obtain ⟨c1, -, c3, -, -⟩ := hp F K h inc
  obtain ⟨-, -, -, -, c5⟩ := hp K K le_rfl fun _ => rfl
  obtain ⟨S, rS, hU, hS⟩ := c5 B
  have adm : Adm K := (hW.2.2.2.2.2.1 K).2.1 (.inl ⟨F, inferInstance, n, tr, t⟩)
  have W : IsWeakTensorProduct₂ {ofUnitaryCusp π} {ofUnitaryCusp π'} B := by
    filter_upwards [eventually_good_place_cofinite I h (({ofUnitaryCusp π} : Isob K) + {ofUnitaryCusp π'})] with w g using (hB w trivial g).2
  have rkl := T.rkl T.up K
  have hrk : RamanujanSelberg.rkS S = π.1.1 * π'.1.1 := by
    have : Infinite (AutomorphicTensorProduct.Pl K) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
    obtain ⟨w, ⟨g, s⟩, s'⟩ := (((eventually_good_place_cofinite I h (({ofUnitaryCusp π} : Isob K) + {ofUnitaryCusp π'})).and
      ((rkl.1 π).2.2)).and (rkl.1 π').2.2).exists
    obtain ⟨b1, b2⟩ := hB w trivial g
    rw [← (rkl.2 S).2 _ _ (hS w b1), b2, card_tens, isobaric_satake_singleton, isobaric_satake_singleton]
    exact congrArg₂ (· * ·) ((rkl.1 π).2.1 w s) ((rkl.1 π').2.1 w s')
  refine ⟨S, hrk, fun w hw => ?_, fun ht => ?_⟩
  · have g : Gd h (({ofUnitaryCusp π} : Isob K) + {ofUnitaryCusp π'}) w := fun P hP e => by
      have e1 := (c1 w).1
      refine ⟨(c3 (w.under (𝓞 F)) fun x hx => (hw x hx).1).2 P hP (e.trans e1), ?_⟩
      have hx := hw (PolarisedDeformation.pt K P hP).v (by rw [← (c1 _).1, under_pointPlace_eq, e, e1])
      exact spherical_singleton_add_singleton hx.2.1 hx.2.2
    obtain ⟨b1, b2⟩ := hB w trivial g
    have := hS w b1
    rw [b2, isobaric_satake_singleton, isobaric_satake_singleton] at this
    exact this
  · have H : AutomorphicTensorProduct.Unit B ∧ (∀ v, SphI {ofUnitaryCusp π} v → SphI {ofUnitaryCusp π'} v → SphI B v ∧ satI B v = tens (satI {ofUnitaryCusp π} v) (satI {ofUnitaryCusp π'} v)) ∧
        ∀ φ, isobaricInfinitesimalCharacter B φ = (isobaricInfinitesimalCharacter {ofUnitaryCusp π} φ).bind fun p => (isobaricInfinitesimalCharacter {ofUnitaryCusp π'} φ).map (p + ·) := by
      rcases ht with t1 | t2
      · exact tensor_of_tempered_ae I hA hx hi adm uX uZ (temperedAE_ofUnitaryCusp t1) W
      · obtain ⟨a, b, c⟩ := tensor_of_tempered_ae I hA hx hi adm uZ uX (temperedAE_ofUnitaryCusp t2) (weakTensorProduct_comm W)
        exact ⟨a, fun v s s' => by rw [tens_comm]; exact b v s' s, fun φ => by rw [add_comm']; exact c φ⟩
    obtain ⟨u1, u2⟩ := hU H.1
    refine ⟨u1, fun w p p' => ?_, fun τ => ?_⟩
    · obtain ⟨b1, b2⟩ := H.2.1 w (isobaric_spherical_singleton_iff.2 p) (isobaric_spherical_singleton_iff.2 p')
      have := hS w b1
      rw [b2, isobaric_satake_singleton, isobaric_satake_singleton] at this
      exact this
    · rw [u2, H.2.2, infChar_singleton_ofUnitaryCusp, infChar_singleton_ofUnitaryCusp]
end E3
end SolubleTowers
end
end
