import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ConductorBounds.ConductorGammaDecay
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ConductorBounds.IsobaricSums
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.StepLemmas
noncomputable section
namespace ArtinSoluble.X.ConductorStepBounds
open NumberField
namespace Cond
open LocalCorrespondence (lf WD)
open WeilDeligneDictionary (FinPar ptOf)
open AutomorphicRepresentationsGL (plE)
open AutomorphicTensorProduct BaseChangeAndInduction
open ArtinGalois.AutomorphicAnalyticInputs (weilDeligneArtinConductor)
variable {f k : CharactersWithLocalConditions.Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {a ε r}

theorem finiteParameter_of_isobaricSum {S : RamanujanSelberg.RealIsobaricSum F} {φ} (hS : ArtinGalois.Pair.IsSum S) (h : ArtinGalois.Par.OfSum r S φ) (v) : ArtinGalois.Aut.IsobaricHasFiniteParameter r v S (φ.fin v) := by
  obtain ⟨θ, h, sum, -⟩ := h
  obtain ⟨l, l₂, -⟩ := ArtinGalois.EJ.jLent_holds
  choose e π ψ rep rc iso using h
  refine (?_ : ∀ (d : _ → ℕ) (e : ∀ i, (S.f i).n = d i) (U : ∀ i, WD (lf v) (d i)), (∀ i, (U i).Iso ((e i ▸ ψ i : AutomorphicRepresentation.Fam F (d i)).fin v)) →
    WD.IsSum U (fun i => (S.x i : ℂ)) (φ.fin v) → ArtinGalois.Aut.IsobaricHasFiniteParameter r v S (φ.fin v)) _ e _ (fun i => (iso i).1 v) (sum v)
  intro d e U iso sum
  obtain rfl : (fun i => (S.f i).n) = d := funext e
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds (lf v)
  have I {n} {V U} := (WeilDeligneDictionary.pIso _ M n).1 V U
  exact ⟨U, fun i => ((rc i).1 v).imp fun τ h => ⟨((ArtinGalois.ComparisonReductions.finitePlaceComparisonOfLocalGlobal_holds l₂ l F _ (hS.2 i)).2 _ (rep i) v τ).2 h.1,
    I.2 ((I.1 h.2).trans (I.1 (iso i)).symm)⟩, sum⟩

def Conds {I : Type*} (A : I → Isob k) (v : AutomorphicTensorProduct.Pl k) (c : I → ℝ) : Prop := ∀ ψ (μ : Chr (WeilDeligneTheory.ptV k v)), WeilDeligneTheory.GoodPsi _ ψ → Continuous μ →
  ∃ C, ∀ i, About (Ideal.absNorm v.asIdeal) (multisetGammaFactor ((isobaricSupport (A i) v).map (tw μ)) {ch 1} ψ) (c i) C

theorem conds (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {I : Type*} {A : I → Isob f} {s : f ≃+* F} {v n} {V : I → WD (lf v) n}
    (h : ∀ i, FinPar s v (V i) (LocalLanglandsCorrespondence.parI (ptOf s v) (A i))) : Conds A (plE s v) fun i => weilDeligneArtinConductor ε (V i) := fun ψ μ good hμ => by
  obtain ⟨M, e, E⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds f F s v
  rw [Bridge.absNorm_placeEquiv₂ s v]
  exact (about_gam L M e good hμ n).imp fun C k i => k _ _ (h i M e E)

theorem rank_eq {A : Isob f} {s : f ≃+* F} {v n S} {V : WD (lf v) n} (o : Bridge.OfSum s r S A) (h : ArtinGalois.Aut.IsobaricHasFiniteParameter r v S V) : n = rank A := by
  obtain ⟨ρ, -, rfl⟩ := o.mem
  obtain ⟨U, -, e, -⟩ := h
  rw [e, rank, Multiset.map_map]; rfl

section
variable {d t σ η} (C : AutomorphicRepresentationsGL.CycExt f k d t σ η) (pr : d.Prime) {A : Isob f} {A' : Isob k}
include pr

theorem baseChange_of_weakBaseChange₂ (tc : CyclicBaseChange.C.TCx f) (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit A') (h : WBC C.le A A') : IsExactAtSplitPlaces C.le A A' := by
  obtain ⟨B, uB, w, ex⟩ : HasBaseChange C.le A := by
    clear h
    induction A using Multiset.induction with
    | empty => exact ⟨0, by simp [AutomorphicTensorProduct.Unit], .of_forall fun _ => rfl, fun _ _ _ _ => rfl⟩
    | cons π A ih =>
      obtain ⟨u, v⟩ := Multiset.forall_mem_cons.1 u
      obtain ⟨B, u₁, w₁, e₁⟩ := (CyclicBaseChange.C.arthurClozel_totallyComplex _ _ _ _ _ _ C pr tc).2.1 π u
      obtain ⟨D, u₂, w₂, e₂⟩ := ih v
      refine ⟨B + D, fun x m => (Multiset.mem_add.1 m).elim (u₁ x) (u₂ x), ((BaseChangeAndInduction.Main.wOps _ _ C.le {π} A B D).2 w₁).1 w₂, fun v w e h => ?_⟩
      simpa only [isobaricSupport, Multiset.add_bind, Multiset.cons_bind, Multiset.singleton_bind, Multiset.map_add] using congrArg₂ (· + ·) (e₁ v w e h) (e₂ v w e h)
  rwa [BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ k A' B u' uB ((h.and w).mono fun _ e => e.1.trans e.2.symm)]

theorem gam_eq (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit A') (h : WBC C.le A A') {v w} (hw : ov C.le v = {w}) :
    ∃ c ≠ 0, MeromorphicEq (multisetGammaFactor (isobaricSupport A' w) {ch 1} (ψv w)) fun s => c * multisetGammaFactor (isobaricSupport (twistOrbitSum η d A) v) {ch 1} (ψv v) s := by
  have key := LocalBaseChange₃.pairs BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds BaseChangeAndInduction.Main.glob (h := C.le) (B' := dualI {LocalBaseChange₃.trivialCuspForm k}) (Y := dualI {LocalBaseChange₃.trivialCuspForm f}) (X := twistOrbitSum η d A) u'
  simp only [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricDual_isobaricDual] at key
  obtain ⟨c, c0, e⟩ := key LocalBaseChange₃.unitary_trivialCuspForm (LocalBaseChange₃.unitary_twistOrbit₂ BaseChangeAndInduction.Main.glob (LocalBaseChange₃.isUnitaryHeckeCharacter_of_cyclic C pr.ne_zero) d u) LocalBaseChange₃.unitary_trivialCuspForm
    (LocalBaseChange₃.eu1 ((BaseChangeAndInduction.Main.p1 _ _ _ _ _ _ C pr A A A' A' u u u' u').1 h).2.2.2.2 (LocalBaseChange₃.weakBaseChange_one₃ _))
  exact ⟨c v, c0 v, by simpa only [hw, Finset.prod_singleton, cN, MonoidHom.one_comp, LocalBaseChange₃.map_tw_one, LocalBaseChange₃.isobaricSupport_trivialCuspForm] using e v 1 continuous_const⟩

theorem step (tc : CyclicBaseChange.C.TCx f) {I : Type*} {A : I → Isob f} {A' : I → Isob k} (u : ∀ i, AutomorphicTensorProduct.Unit (A i)) (u' : ∀ i, AutomorphicTensorProduct.Unit (A' i))
    (h : ∀ i, WBC C.le (A i) (A' i)) {v w c c'} (hc : Conds A v c) (hc' : Conds A' w c') (o : und C.le w = v) {e : ℕ}
    (efg : (ov C.le v).card * (e * fd C.le w) = d) : ∃ B, ∀ i, |c' i - e * c i| ≤ B := by
  obtain ⟨mem, -, one, -, -, P, -⟩ := AutomorphicTensorProduct.places _ _ _ _ _ _ C pr v
  obtain ⟨q, -, -, spl⟩ := P w o
  have q1 : 1 < Ideal.absNorm v.asIdeal := HeightOneSpectrum.one_lt_absNorm v
  have good : WeilDeligneTheory.GoodPsi _ (ψv v) := WeilDeligneTheory.F.psi_good _
  rw [Conds, show Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ fd C.le w from Nat.cast_injective (q.trans (Nat.cast_pow ..).symm)] at hc'
  by_cases sp : SplitIn C.le v
  · obtain ⟨f1, j, hj⟩ := spl sp
    rw [f1] at q hc' efg
    have g := (pr.eq_one_or_self_of_dvd _ ⟨_, efg.symm⟩).resolve_left fun g => one.2 (Finset.card_eq_one.1 g) sp
    obtain rfl : e = 1 := by simpa [g, pr.ne_zero] using efg
    have tp := (of_splE hj (by rw [q, pow_one])).symm
    obtain ⟨B, b⟩ := hc _ 1 good continuous_const
    obtain ⟨B', b'⟩ := hc' _ 1 (goodPsi_pull tp good) continuous_const
    refine ⟨B' + B, fun i => ?_⟩
    specialize b i; specialize b' i
    rw [LocalBaseChange₃.map_tw_one] at b b'
    have ok {S : Multiset (LocalHarmonicAnalysis.LinkedSegments.Cl (WeilDeligneTheory.ptV f v))} (h : AllCuspidal S) (a) (m : a ∈ S) := And.intro (h a m).pos (LocalHarmonicAnalysis.LinkedSegments.Cu.gp good (h a m))
    rw [← multisetGammaFactor_pull tp good (ok (LocalBaseChange₃.allCuspidal_isobaricSupport_of_global BaseChangeAndInduction.Main.glob _ _)) (ok fun a m => by rw [Multiset.mem_singleton.1 m]; open LocalBaseChange₃ in exact cuspidal_charClass continuous_const),
      ← baseChange_of_weakBaseChange₂ C pr tc (u i) (u' i) (h i) v w j hj, Multiset.map_singleton, pull_character_class] at b
    simpa using b'.unique q1 b
  obtain ⟨w', hw⟩ := one.1 sp
  obtain rfl : w = w' := by simpa [hw] using (mem w).2 o
  rw [hw, Finset.card_singleton, one_mul] at efg
  have cη : Continuous (lch η v) := open LocalBaseChange₃ in continuous_heckeChar_localChar η v
  choose B b using fun j : ℕ => hc _ (lch η v ^ j) good (cη.pow j)
  obtain ⟨B', b'⟩ := hc' (ψv w) 1 (WeilDeligneTheory.F.psi_good _) continuous_const
  refine ⟨fd C.le w * B' + ∑ j ∈ .range d, B j, fun i => ?_⟩
  have sum (d : ℕ) : About (Ideal.absNorm v.asIdeal) (multisetGammaFactor (isobaricSupport (twistOrbitSum η d (A i)) v) {ch 1} (ψv v)) (d * c i) (∑ j ∈ .range d, B j) := by
    rw [LocalBaseChange₃.isobaricSupport_twistOrbit_eq_sum BaseChangeAndInduction.Main.glob]
    induction d with
    | zero => exact (About.const one_ne_zero).mono (by simp [multisetGammaFactor]) (by simp)
    | succ d ih =>
      exact (ih.mul (b d i)).mono (fun s => by simp only [Finset.sum_range_succ, multisetGammaFactor, Multiset.map_add, Multiset.prod_add])
        (by simp [Finset.sum_range_succ, add_mul])
  obtain ⟨z, z0, eq⟩ := gam_eq C pr (u i) (u' i) (h i) hw
  simp only [LocalBaseChange₃.map_tw_one] at b'
  refine le_trans ?_ ((b' i).unique q1 ((sum d).congr z0 eq))
  generalize fd C.le w = m at efg
  rw [← efg, Nat.cast_mul, mul_comm (e : ℝ) m, mul_assoc, ← mul_sub, abs_mul, Nat.abs_cast]
  exact le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.2 (Nat.pos_of_mul_pos_left (pr.pos.trans_eq efg.symm)))

end

theorem efg [Algebra F K] [IsGalois F K] {s : f ≃+* F} {σ : k ≃+* K} {h : f ≤ k} (sq : ∀ x, σ (AutomorphicRepresentationsGL.incl h x) = algebraMap F K (s x)) (w : RamanujanSelberg.Pl K) :
    (ov h (plE s (w.under (𝓞 F)))).card * (w.asIdeal.ramificationIdx (𝓞 F) * fd h (plE σ w)) = Module.finrank F K := by
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  generalize w.under (𝓞 F) = v at this
  rw [← IsGalois.card_aut_eq_finrank, ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 K) (K ≃ₐ[F] K), Bridge.inertiaDeg_placeEquiv sq,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal (K ≃ₐ[F] K), Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal (K ≃ₐ[F] K), ← Set.ncard_coe_finset]
  have m (u) : plE σ u ∈ ov h (plE s v) ↔ u.asIdeal.LiesOver v.asIdeal := by
    rw [BaseChangeAndInduction.mem_placesOver₆]; erw [Bridge.under_placeEquiv sq]
    rw [(plE s).injective.eq_iff, Ideal.liesOver_iff, eq_comm]; exact IsDedekindDomain.HeightOneSpectrum.ext_iff
  exact congrArg (· * _) (Set.ncard_congr (fun u _ => ((plE σ).symm u).asIdeal) (fun u i => ⟨inferInstance, (m _).1 (by rwa [Equiv.apply_symm_apply])⟩)
    (fun _ _ _ _ e => (plE σ).symm.injective (IsDedekindDomain.HeightOneSpectrum.ext e))
    fun P i => ⟨plE σ ⟨P, i.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot i⟩, (m _).2 i.2, by simp⟩)

structure Case (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K) (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl K) (n : ℕ) where
  (A : Isob f) (A' : Isob k) (V : WD (lf v) n) (V' : WD (lf w) n) (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit A') (bc : WBC h A A')
  par : FinPar s v V (LocalLanglandsCorrespondence.parI (ptOf s v) A)
  par' : FinPar σ w V' (LocalLanglandsCorrespondence.parI (ptOf σ w) A')

end Cond

open Cond in
theorem StepCond_holds : ArtinGalois.BoundedStepLemmas.StepCond := by
  intro a ε r L F K _ _ _ _ _ _ gal pr n w
  obtain ⟨f, k, _, _, _, s, σ, le, inc, sq, -, -, -, cyc⟩ := SolubleTowers.modelsInAlgClosure_of_towers SolubleTowers.twF F K
  obtain ⟨t, τ, η, C⟩ := cyc gal pr
  replace sq (x) : σ (AutomorphicRepresentationsGL.incl le x) = algebraMap F K (s x) := .trans (congrArg σ (Subtype.ext (inc x).symm)) (sq x)
  have tc : CyclicBaseChange.C.TCx f := fun φ h => IsTotallyComplex.complexEmbedding_not_isReal _ (h.comp s.symm.toRingHom)
  obtain ⟨B, b⟩ := step C pr tc (I := Case le s σ (w.under (𝓞 F)) w n) Case.u Case.u' Case.bc (conds L Case.par) (conds L Case.par') (Bridge.under_placeEquiv sq w) (efg sq w)
  refine ⟨⌊B⌋₊, fun S S' φ X hS hS' ae hφ hX e => Nat.le_floor ?_⟩
  obtain ⟨A, o⟩ := Bridge.exists_sum s L hS
  obtain ⟨A', o'⟩ := Bridge.exists_sum σ L hS'
  have bc := Bridge.wbc sq o o' ae
  replace hφ := finiteParameter_of_isobaricSum hS hφ (w.under (𝓞 F))
  replace hX := finiteParameter_of_isobaricSum hS' hX w
  have e' := (rank_eq o' hX).trans (((BaseChangeAndInduction.Main.wOps _ _ le A A A' A').2 bc).2.1.trans (rank_eq o hφ).symm)
  obtain ⟨m, V⟩ := φ
  obtain ⟨m', V'⟩ := X
  dsimp only at e e'
  subst e e'
  simpa using b ⟨A, A', _, _, o.unit, o'.unit, bc, (o.par _ _).1 hφ, (o'.par _ _).1 hX⟩

end ArtinSoluble.X.ConductorStepBounds
