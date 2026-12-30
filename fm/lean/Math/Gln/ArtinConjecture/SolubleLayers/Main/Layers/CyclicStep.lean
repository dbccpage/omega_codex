import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SplitPlaces.Main
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.SolvableCase
set_option autoImplicit false
open NumberField
namespace ArtinSoluble.Main.Wide.LayerCyclicStep
open ArtinGalois.Par ArtinGalois.Pair ArtinGalois.Aut ArtinGaloisProofs.SplitPlaceBaseChange

theorem all_sum {ι α : Type} [Fintype ι] (s : ι → Multiset α) (P : α → Prop) : (∀ x ∈ ∑ i, s i, P x) ↔ ∀ i, ∀ x ∈ s i, P x := by
  simp only [Multiset.mem_sum, Finset.mem_univ, true_and, forall_exists_index]; exact forall_comm

section
variable {F : Type} [Field F] [NumberField F] {P : ℝ → Prop} {φ : Fam F}

variable (P φ) in
def AllInf : Prop := (∀ w hw, ∀ c ∈ φ.re w hw, P c.2) ∧ ∀ w hw, ∀ c ∈ φ.co w hw, P c.2.re

theorem allInf_sum {n} {θ : Fin n → Fam F} {x : Fin n → ℝ} (hx : ∀ i, x i = 0) (re : ∀ w hw, φ.re w hw = ∑ i, ((θ i).re w hw).map fun c => (c.1, c.2 + x i))
    (co : ∀ w hw, φ.co w hw = ∑ i, ((θ i).co w hw).map fun c => (c.1, c.2 + (x i : ℂ))) : AllInf P φ ↔ ∀ i, AllInf P (θ i) := by
  simp only [AllInf, re, co, all_sum, Multiset.forall_mem_map_iff, hx, Complex.ofReal_zero, add_zero]
  exact ⟨fun h i => ⟨(h.1 · · i), (h.2 · · i)⟩, fun h => ⟨fun w k i => (h i).1 w k, fun w k i => (h i).2 w k⟩⟩

theorem allInf_iff_forall_re {n} (h : n = φ.n) {ψ : AutomorphicRepresentation.Fam F n} (hX : IsSameParameterFamily φ (h ▸ ψ)) {E : (F →+* ℂ) → ComplexParameter₅}
    (hE : ∀ τ b l u, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (ψ.inf τ) b l u → E τ = Finset.univ.val.map fun i : Fin n => (l i, u i))
    (sym : ∀ τ, (InfinitePlace.mk τ).IsReal → ∃ R, E τ = AutomorphicRepresentationsGL.restrictRealParameterToComplex R) : AllInf P φ ↔ ∀ τ, ∀ x ∈ E τ, P x.2.re := by
  subst h
  rw [AllInf, ← forall_and, (Function.LeftInverse.surjective (InfinitePlace.mk_embedding (K := F))).forall]
  refine forall_congr' fun τ => ?_
  rcases (InfinitePlace.mk τ).isReal_or_isComplex with h | h
  swap
  · obtain ⟨b, l, u, wt, e⟩ := hX.2.2 τ h
    rw [hE τ b l u wt, ← sum_single, ← e, forall_prop_of_true h, forall_prop_of_false (InfinitePlace.not_isReal_iff_isComplex.2 h), true_and]
    split_ifs <;> simp only [Multiset.forall_mem_map_iff]
  obtain ⟨b, l, u, _, -, -, wt, -, e⟩ := hX.2.1 τ h
  have neg : ∀ x ∈ E τ, (-x.1, x.2) ∈ E τ := by
    obtain ⟨R, e⟩ := sym τ h
    simp only [e, AutomorphicRepresentationsGL.restrictRealParameterToComplex, Multiset.mem_bind]
    rintro x ⟨⟨a | a, t⟩, m, k⟩ <;> refine ⟨_, m, ?_⟩ <;> simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at k
    · simp [k]
    · rcases k with rfl | rfl <;> simp
  refine .trans (b := ∀ x ∈ E τ, 0 ≤ x.1 → P x.2.re) ?_ ⟨fun k x m => (le_total 0 x.1).elim (k x m) fun l => k (-x.1, x.2) (neg x m) (neg_nonneg.2 l), fun k x m _ => k x m⟩
  rw [forall_prop_of_true h, forall_prop_of_false (InfinitePlace.not_isComplex_iff_isReal.2 h), and_true, e, hE τ b l u wt, all_sum, Multiset.forall_mem_map_iff]
  refine forall_congr' fun i => ?_
  split_ifs
  iterate 2 simp [show 0 ≤ l i by omega, -Prod.forall]
  simp [show ¬ 0 ≤ l i by omega]

theorem ofSum_single {r} {σ : RamanujanSelberg.Form F} (h : OfForm r σ φ) : OfSum r ⟨1, fun _ => σ, fun _ => 0⟩ φ := by
  refine ⟨fun _ => φ, fun _ => h, fun v => ?_, by simp, by simp⟩
  exact ⟨by simp, fun _ => (1 : Matrix (Fin φ.n) (Fin φ.n) ℂ), by simp, fun _ => by simp [LocalCorrespondence.LF.nrm]⟩
end

theorem lift_form (L2 : ArtinGalois.LocalGlobalInputs.Lent2) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F : Type} [Field F] [NumberField F] (k : CharactersWithLocalConditions.Fld) [NumberField k] (s : k ≃+* F) (f : RamanujanSelberg.Form F) (θ : Fam F)
    (hf : OfForm r f θ) :
    ∃ π' : AutomorphicRepresentationsGL.Cusp k (Fin f.n), π'.Unitary ∧
      (∀ v, WeilDeligneDictionary.FinPar s v (θ.fin v) (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE s v)) π')) ∧
      (∀ P, AllInf P θ ↔ ∀ τ : F →+* ℂ, ∀ x ∈ π'.parameterAtEmbedding (τ.comp s.toRingHom), P x.2.re) ∧
      (∀ᶠ v in Filter.cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a ∧ (π'.loc (AutomorphicRepresentationsGL.plE s v)).Sph ∧
        AutomorphicTensorProduct.sat (π'.loc (AutomorphicRepresentationsGL.plE s v)) = a) := by
  obtain ⟨h, π, ψ, hRep, hRec, hX⟩ := hf
  obtain ⟨π', hLk⟩ := (L2.liftC a ε r hL k F s f.n).1 π hRep.1
  have hFP := (hLk.rc ψ).1 hRec
  refine ⟨π', hLk.uni.1 hRep.2.1, fun v => ?_, fun P => ?_, ?_⟩
  · have h1 : WeilDeligneDictionary.FinPar s v ((h ▸ ψ).fin v) (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE s v)) π') := by
      rw [fin_cast, finite_parameter_cast]; exact hFP.1 v
    have h2 : (θ.fin v).Iso ((h ▸ ψ).fin v) := hX.1 v
    generalize (h ▸ ψ).fin v = V at h1 h2
    have G := L2.auxiliaryHypotheses₃.df.ex k F s v θ.n
    obtain ⟨⟨φ0, h0⟩, H⟩ := G.2 (θ.fin v)
    have h3 : WeilDeligneDictionary.FinPar s v V φ0 := ((H φ0 h0).2.2 V).2 h2
    have e := (G.2 V).2 φ0 h3
    rw [← e.2.1 _ h1]; exact h0
  · refine allInf_iff_forall_re h hX (fun τ => ((L2.auxiliaryHypotheses₃.di.ex k F τ (τ.comp s.toRingHom) f.n (AutomorphicRepComparison.famC π')
      (by rw [InfinitePlace.isReal_mk_iff, isReal_comp])).2 (ψ.inf τ) (hFP.2 τ)).2.2) fun τ h => ⟨_, dif_pos ?_⟩
    rwa [InfinitePlace.isReal_mk_iff, isReal_comp, ← InfinitePlace.isReal_mk_iff]
  · filter_upwards [hRep.2.2] with v hv
    obtain ⟨a, hS, hπ⟩ := hv
    obtain ⟨h1, h2⟩ := (hLk.sat v a).1 hπ
    exact ⟨a, hS, h1, h2⟩

theorem lift_sum (L2 : ArtinGalois.LocalGlobalInputs.Lent2) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F : Type} [Field F] [NumberField F] (k : CharactersWithLocalConditions.Fld) [NumberField k] (s : k ≃+* F) (A : RamanujanSelberg.RealIsobaricSum F) (hA : IsSum A)
    (φ : Fam F) (hφ : OfSum r A φ) :
    ∃ π' : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (A.f i).n), (∀ i, (π' i).Unitary) ∧
      (∀ v, WeilDeligneDictionary.FinPar s v (φ.fin v) (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE s v)) (liftedIsobaricSum A π'))) ∧
      (∀ P, AllInf P φ ↔ ∀ τ : F →+* ℂ, ∀ x ∈ BaseChangeAndInduction.pE (liftedIsobaricSum A π') (τ.comp s.toRingHom), P x.2.re) ∧
      (∀ᶠ v in Filter.cofinite, ∀ i, ((π' i).loc (AutomorphicRepresentationsGL.plE s v)).Sph ∧
        AutomorphicTensorProduct.sat ((π' i).loc (AutomorphicRepresentationsGL.plE s v)) = ArtinGalois.Pair.sat (A.f i).φ v) := by
  obtain ⟨θ, hθ, hfin, hre, hco⟩ := hφ
  choose π' hπ using fun i => lift_form L2 hL k s (A.f i) (θ i) (hθ i)
  have hx : ∀ i, A.x i = 0 := hA.1
  refine ⟨π', fun i => (hπ i).1, fun v => ?_, fun P => ?_, ?_⟩
  · have G := ((L2.auxiliaryHypotheses₃.df.lc k F s v).1 (Fin A.r) _ (fun i => (θ i).fin v) A.x
      (fun i => AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE s v)) (π' i)) φ.n (φ.fin v) (fun i => (hπ i).2.1 v)).2 (hfin v)
    rw [parameter_liftedIsobaricSum]
    simpa only [hx, shift_zero] using G
  · simp only [allInf_sum hx hre hco, fun i => (hπ i).2.2.1, pE_hatA_eq_sum, all_sum]; exact forall_comm
  · filter_upwards [Filter.eventually_all.2 fun i => (hπ i).2.2.2] with v hv i
    obtain ⟨a, hS, hSph, hsat⟩ := hv i
    exact ⟨hSph, hsat.trans (satake_parameter_eq (A.f i) v a hS).symm⟩

theorem main (L2 : ArtinGalois.LocalGlobalInputs.Lent2) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {𝒜} (ac : CyclicBaseChange.C.ArthurClozel₂ 𝒜) (ia : CyclicBaseChange.C.InfCharCompatibility 𝒜)
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (ha : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], k ≃+* F → 𝒜 k)
    (hGal : IsGalois F K) (hp : (Module.finrank F K).Prime) {A : RamanujanSelberg.RealIsobaricSum F} {A' : RamanujanSelberg.RealIsobaricSum K} {φ : Fam F}
    {θ X : Fam K} (hA : IsSum A) (hA' : IsSum A') (hAE : EqAtAlmostAllPlaces (isobaricSumDatum A') (res K (isobaricSumDatum A))) (hφ : OfSum r A φ)
    (hRes : ArtinGalois.Par.Res φ θ) (hX : OfSum r A' X) (small : ArtinGalois.Par.Small φ) :
    (AllInf (· = 0) X → AllInf (· = 0) φ) ∧ ∀ w : RamanujanSelberg.Pl K, w.asIdeal.ramificationIdx (𝓞 F) = 1 → w.asIdeal.inertiaDeg (𝓞 F) = 1 →
      (X.fin w).tr = (θ.fin w).tr := by
  obtain ⟨k0, k1, _, _, _, s, σ, -, hinc, hc, -, -, -, hCy⟩ := SolubleTowers.modelsInAlgClosure_of_towers SolubleTowers.twF F K
  obtain ⟨t, τ, η, C⟩ := hCy hGal hp
  have P := SolubleTowers.plD L2.inn k0 k1 C.le hinc
  have hc' : ∀ x, σ (AutomorphicRepresentationsGL.incl C.le x) = algebraMap F K (s x) := fun x => by rw [P.2.1]; exact hc x
  obtain ⟨π', uπ, finπ, coπ, satπ⟩ := lift_sum L2 hL k0 s A hA φ hφ
  obtain ⟨ρ', uρ, finρ, coρ, satρ⟩ := lift_sum L2 hL k1 σ A' hA' X hX
  have uA := unit_hat A π' uπ
  have uB := unit_hat A' ρ' uρ
  have W := weakBaseChange_of_data_eq L2.inn.glob C.le s σ hc (fun w => P.1 w) A A' hA hA' hAE π' ρ' satπ satρ
  have EX : BaseChangeAndInduction.IsExactAtSplitPlaces C.le (liftedIsobaricSum A π') (liftedIsobaricSum A' ρ') := BaseChangeAndInduction.TwistActionPoleCount.exactBaseChange_of_weakBaseChange L2.inn.smo C
    (BaseChangeAndInduction.TwistActionPoleCount.hasBaseChange_of_unitary_of_cusp L2.inn.wops C.le fun b ub => (ac k0 k1 _ t τ η C hp (ha _ s)).2.1 b ub) uA uB W
  obtain ⟨hn, hres, -⟩ := hRes
  refine ⟨fun temp => (coπ _).2 fun j x m => ?_, ?_⟩
  · have e := (ia k0 k1 _ t τ η C hp (ha _ s) _ _ uA uB).1 W ((ComplexEmbedding.lift K j).comp σ.toRingHom)
    rw [show ((ComplexEmbedding.lift K j).comp σ.toRingHom).comp (AutomorphicRepresentationsGL.incl C.le) = j.comp s.toRingHom by ext; simp [hc'], BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart] at e
    obtain ⟨y, my, e⟩ := Multiset.mem_map.1 (Multiset.mem_of_le e.ge (Multiset.mem_map_of_mem _ m))
    have lt := abs_lt.1 ((coπ (|·| < 1 / 2)).1 ⟨fun w h => (small.2.1 w h).1, fun w h => (small.2.2 w h).1⟩ j x m)
    have e : (y.1 : ℝ) / 2 = x.2.re + x.1 / 2 := by simpa [show y.2.re = 0 from (coρ _).1 temp _ y my] using congrArg Complex.re e
    have : |(y.1 : ℝ) - x.1| < 1 := abs_lt.2 ⟨by linarith only [e, lt.1], by linarith only [e, lt.2]⟩
    rw [show y.1 = x.1 from sub_eq_zero.1 (Int.abs_lt_one_iff.1 (mod_cast this))] at e
    exact right_eq_add.1 e
  · intro w he hf
    obtain ⟨hsp, hund⟩ := split_of L2.inn C hp hinc s σ hc w he hf
    obtain ⟨e0, he0⟩ := (L2.auxiliaryHypotheses₃.df.ext F K).1 w
    have hR := hres w e0 he0
    have hV := (finite_parameter_cast s (w.under (𝓞 F)) hn (φ.fin (w.under (𝓞 F))) _).2 (finπ (w.under (𝓞 F)))
    obtain ⟨hov, hθ⟩ := finite_parameter_restrict C.le s σ hc' (w.under (𝓞 F)) w e0 he0 _ _ _ hV hR
    have hsplE := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hp hund hsp
    have exX : LocalLanglandsCorrespondence.ExX := (LocalLanglandsCorrespondence.fin3 (ClosedImplications.SO.M.O ModusPonensForm.ga1).core BaseChangeAndInduction.Main.archimedeanBaseChange_holds (ClosedImplications.SO.M.O ModusPonensForm.ga1).gal).2.2.2.1
    have hexx := exX k0 k1 C.le (liftedIsobaricSum A π') (liftedIsobaricSum A' ρ') _ _ uA uB EX hov hsplE
    have e : LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k1 (AutomorphicRepresentationsGL.plE σ w)) (liftedIsobaricSum A' ρ') = AutomorphicRepresentationsGL.resP (WeilDeligneDictionary.ptOf s (w.under (𝓞 F))) (WeilDeligneDictionary.ptOf σ w)
        (WeilDeligneTheory.mv (WeilDeligneDictionary.ptOf s (w.under (𝓞 F))) (WeilDeligneDictionary.ptOf σ w)) (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k0 (AutomorphicRepresentationsGL.plE s (w.under (𝓞 F)))) (liftedIsobaricSum A π')) :=
      hexx
    rw [← e] at hθ
    exact tr_of_par σ w (X.fin w) (θ.fin w) _ (finρ w) hθ

end ArtinSoluble.Main.Wide.LayerCyclicStep
