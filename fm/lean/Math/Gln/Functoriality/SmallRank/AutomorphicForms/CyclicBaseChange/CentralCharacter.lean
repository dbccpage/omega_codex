import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ExponentFunction
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.SplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.MackeyIdentity
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.Main
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open BaseChangeAndInduction.Ar (negateWeights₃ wOf)
open BaseChangeAndInduction.LocalBaseChange₃ (om1 omL omI)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso)
section inf
variable {k : Fld} [NumberField k] [IsTotallyComplex k]
theorem sum_fst {n : ℕ} (A : Fin n → ℤ × ℂ) : ((Finset.univ.val.map A).map Prod.fst).sum = ∑ i, (A i).1 := by
  rw [Multiset.map_map]; rfl
theorem sum_snd {n : ℕ} (A : Fin n → ℤ × ℂ) : ((Finset.univ.val.map A).map Prod.snd).sum = ∑ i, (A i).2 := by
  rw [Multiset.map_map]; rfl
theorem centralCharacter_at_embedding (π : CF k) (φ : k →+* ℂ) (y : ℂˣ) :
    ((om1 π).χ (iE φ y) : ℂ) = chC ((π.f.parameterAtEmbedding φ).map Prod.fst).sum ((π.f.parameterAtEmbedding φ).map Prod.snd).sum y := by
  have cc : π.f.IsCC (om1 π) := π.f.exists_cc.choose_spec
  obtain ⟨A, -, hA⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 π.f
  rw [TotallyRealFunctoriality.InductionCentralCharacter.chi_iE_eq_chC_sum π.f cc (w := wOf φ) rfl (A _) (hA _) y, BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ π.f φ (wOf φ) rfl, hA, TotallyRealFunctoriality.InductionCentralCharacter.sg]
  split_ifs with e
  · rw [sum_fst, sum_snd, one_mul]
  · have e1 : ((negateWeights₃ (Finset.univ.val.map (A (wOf φ)))).map Prod.fst).sum = -∑ i, (A (wOf φ) i).1 := by
      simp only [negateWeights₃, Multiset.map_map, Function.comp_def]
      rw [← Finset.sum_neg_distrib]; rfl
    have e2 : ((negateWeights₃ (Finset.univ.val.map (A (wOf φ)))).map Prod.snd).sum = ∑ i, (A (wOf φ) i).2 := by
      simp only [negateWeights₃, Multiset.map_map, Function.comp_def]; rfl
    rw [e1, e2, neg_one_mul]
theorem listCentralCharacter_at_embedding (l : List (CF k)) (φ : k →+* ℂ) (y : ℂˣ) : ((omL l).χ (iE φ y) : ℂ) =
    chC (((l : Multiset (CF k)).bind fun π => π.f.parameterAtEmbedding φ).map Prod.fst).sum
      (((l : Multiset (CF k)).bind fun π => π.f.parameterAtEmbedding φ).map Prod.snd).sum y := by
  induction l with
  | nil => simp [omL, Hecke.one, chC]
  | cons π l ih =>
    rw [← Multiset.cons_coe, Multiset.cons_bind, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
      ← Loc.chC_mul _ _ _ _ y.ne_zero, ← ih, ← centralCharacter_at_embedding]
    show (((om1 π).χ _ * (omL l).χ _ : ℂˣ) : ℂ) = _
    rw [Units.val_mul]
theorem isobaricCentralCharacter_at_embedding (A : Isob k) (φ : k →+* ℂ) (y : ℂˣ) :
    ((omI A).χ (iE φ y) : ℂ) = chC ((BaseChangeAndInduction.pE A φ).map Prod.fst).sum ((BaseChangeAndInduction.pE A φ).map Prod.snd).sum y := by
  rw [omI, listCentralCharacter_at_embedding, Multiset.coe_toList, BaseChangeAndInduction.pE]
theorem card_embeddingParameter (π : CF k) (φ : k →+* ℂ) : Multiset.card (π.f.parameterAtEmbedding φ) = π.rk := by
  obtain ⟨A, -, hA⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 π.f
  rw [BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ π.f φ (wOf φ) rfl, hA]
  split_ifs <;> simp [negateWeights₃]
theorem card_isobaricEmbeddingParameter (A : Isob k) (φ : k →+* ℂ) : Multiset.card (BaseChangeAndInduction.pE A φ) = rank A := by
  simp [BaseChangeAndInduction.pE, Multiset.card_bind, rank, card_embeddingParameter]
theorem abs_re_isobaricEmbeddingParameter_lt_half {A : Isob k} (uA : AutomorphicTensorProduct.Unit A) (φ : k →+* ℂ) : ∀ x ∈ BaseChangeAndInduction.pE A φ, |x.2.re| < 1 / 2 := fun x hx => by
  obtain ⟨a, ha, hx⟩ := Multiset.mem_bind.1 hx
  have ms : ∀ y ∈ a.f.parC (wOf φ), |y.2.re| < 1 / 2 := fun y hy =>
    (RankinSelbergTheory.H.MS_holds k a.rk a.f a.2 (uA a ha)).2 _ _ ((LocalHarmonicAnalysis.parC_jC_iff_eq a.f _ _).2 rfl) y hy
  rw [BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ a.f φ (wOf φ) rfl] at hx
  split_ifs at hx
  · exact ms x hx
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact ms y hy
end inf
section uh
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem unitary_listCentralCharacter (l : List (CF k)) (u : ∀ π ∈ l, π.f.Unitary) : UH (omL l) := by
  induction l with
  | nil => intro x; simp [omL, Hecke.one]
  | cons π l ih =>
    intro x
    show ‖(((om1 π).χ x * (omL l).χ x : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_mul, norm_mul, TotallyRealFunctoriality.InductionCentralCharacter.centralCharacter_unitary_of_unitary π (u π (by simp)), ih (fun a m => u a (by simp [m])), one_mul]
theorem unitary_isobaricCentralCharacter {A : Isob k} (u : AutomorphicTensorProduct.Unit A) : UH (omI A) := unitary_listCentralCharacter _ fun π m => u π (by simpa using m)
theorem UH_nmH (h : k ≤ k') {χ : Hecke k} (u : UH χ) : UH (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ) := fun _ => u _
end uh
section fin
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k')
theorem cN_multiset_prod {v : AutomorphicTensorProduct.Pl k} (w : AutomorphicTensorProduct.Pl k') (M : Multiset (Chr (ptV k v))) : cN h w M.prod = (M.map (cN h w)).prod := by
  induction M using Multiset.induction_on with
  | empty => simp [characterCompNorm_one]
  | cons a M ih => simp [compNorm_mul₂, ih]
theorem centralCharacter_bind_supp {I : Type} {x : Pt} (A : Multiset I) (f : I → Multiset (Cl x)) :
    ccM ((A.bind f).bind supp) = (A.map fun a => ccM ((f a).bind supp)).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [ccM]
  | cons a A ih => rw [Multiset.cons_bind, Multiset.add_bind, multisetCentralChar_add, ih, Multiset.map_cons, Multiset.prod_cons]
theorem centralCharacter_localBaseChangeDatum (a : CF k) (w : AutomorphicTensorProduct.Pl k') (hs : SplitIn h (und h w) ∨ (a.f.loc (und h w)).Sph) :
    ccM ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).bind supp) = cN h w (cc (localComponentClass a.f (und h w))) := by
  have gl := BaseChangeAndInduction.Main.glob
  have p := (BaseChangeAndInduction.LocalBaseChange₃.gl_pos gl a (und h w)).1
  have sg := TotallyRealFunctoriality.split_places_finite_extension k k' h
  by_cases sp : (a.f.loc (und h w)).Sph
  · rw [CyclicBaseChange₃.BaseChangeLocalDatum, if_pos sp, Ai.bind_supp_chars, TotallyRealFunctoriality.InductionCentralCharacter.centralChar_map_unramifiedChar, ← multisetCentralChar_support p, (CyclicBaseChange₃.formUnramifiedExponents_spec gl a _ sp).2, TotallyRealFunctoriality.InductionCentralCharacter.centralChar_map_unramifiedChar, cN_multiset_prod, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => ((sg.2.2.1 w).2 z).symm)
  · obtain ⟨hf, hx⟩ := sg.2.1 _ (hs.resolve_right sp) w rfl
    have tp : IsNormPreservingLocalIso hx.choose.symm := (splE_incl hx.choose_spec hf).symm
    rw [CyclicBaseChange₃.BaseChangeLocalDatum, if_neg sp, dif_pos hx, Multiset.singleton_bind, multisetCentralChar_support (by rw [rank_pull_class tp]; exact p), cc_pull tp p,
      BaseChangeAndInduction.CompositumBaseChange.cN_eq_cU_symm_of_split hx.choose_spec]
theorem cc_good (A : Isob k) (w : AutomorphicTensorProduct.Pl k') (hg : IsSplitOrSphericalAt h A (und h w)) :
    ccM ((DwI h A w).bind supp) = lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (omI A)) w := by
  rw [DwI, centralCharacter_bind_supp, BaseChangeAndInduction.localCharacter_nmH_eq_characterCompNorm rfl, BaseChangeAndInduction.LocalBaseChange₃.localChar_isobaricCentralChar BaseChangeAndInduction.Main.glob, BaseChangeAndInduction.LocalBaseChange₃.multisetCentralChar_isobaricSupport BaseChangeAndInduction.Main.glob, cN_multiset_prod, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a m => centralCharacter_localBaseChangeDatum h a w ?_)
  rcases hg with g | g
  · exact .inl g
  · exact .inr (g a m)
end fin
end UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (MbX IsExactInductionWithConstants)
open BaseChangeAndInduction.Ar (negateWeights₃ wOf wb φb)
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyComplex k] [IsTotallyComplex k']
theorem isobaricEmbeddingParameter_embedding (A : Isob k) (u : CP k) : BaseChangeAndInduction.pE A u.1.embedding = A.bind fun a => a.f.parC u :=
  Multiset.bind_congr fun a _ => embeddingParameter_embedding a.f u
theorem pairs (hx : MbX) {X A : Isob k} {G : ℂ → ℂ} (uX : AutomorphicTensorProduct.Unit X) (uA : AutomorphicTensorProduct.Unit A) (hG : IsIsobaricArchimedeanGamma X A G) :
    MeromorphicEq G fun s => ∏ u : CP k, PairExponentFunction (BaseChangeAndInduction.pE X u.1.embedding) (BaseChangeAndInduction.pE A u.1.embedding) s := by
  obtain ⟨a, b, hab, rfl⟩ := hG
  have e1 := MeromorphicEq.mprod X (F := fun σ s => (A.map fun π => a σ π s / b σ π s).prod)
    (G := fun σ s => (A.map fun π => ∏ u : CP k, PairExponentFunction (σ.f.parC u) (π.f.parC u) s).prod) fun σ hσ =>
    MeromorphicEq.mprod A (F := fun π s => a σ π s / b σ π s) (G := fun π s => ∏ u : CP k, PairExponentFunction (σ.f.parC u) (π.f.parC u) s) fun π hπ =>
      gam_pair hx σ π (uX σ hσ) (uA π hπ) (hab σ hσ π hπ)
  refine e1.trans (MeromorphicEq.of_eq fun s => ?_)
  simp only [Multiset.prod_map_prod, isobaricEmbeddingParameter_embedding, Ps_bind]
theorem complexParameter_trivial_character (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (w : CP K) : (Hecke.one K).cusp.parC w = {(0, 0)} :=
  Hecke.complexParam_cusp_eq LocalHarmonicAnalysis.locAll.2.1 _ w 0 0 fun z => by simp [Hecke.co, Hecke.one, chC]
theorem embeddingParameter_trivial_character (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (φ : K →+* ℂ) : (Hecke.one K).cusp.parameterAtEmbedding φ = {(0, 0)} := by
  rw [BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ _ φ (wOf φ) rfl, complexParameter_trivial_character]
  split_ifs <;> simp [negateWeights₃]
theorem prodc (hx : MbX) (h : k ≤ k') {τ : CF k'} {X : Isob k} {c : AutomorphicTensorProduct.Pl k → ℂ} (hGI : IsExactInductionWithConstants h τ X c)
    (hi : ∀ φ, isobaricInfinitesimalCharacter X φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter {τ} φ') : ∏ᶠ v, c v = 1 := by
  have uτ := hGI.1
  have uX := hGI.2.1
  have FE := RankinSelbergTheory.Main.fe
  obtain ⟨x, y, hab⟩ := FE k' τ.rk 1 τ.f (Hecke.one k').cusp τ.2 one_pos uτ BaseChangeAndInduction.Ar.one_unitary
  have hxy := hab τ.f (Hecke.one k').cusp uτ BaseChangeAndInduction.Ar.one_unitary (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  have ex : ∀ π : CF k, ∃ x' y' : ℂ → ℂ, π ∈ X → RankinSelbergTheory.Gam π.f (Hecke.one k).cusp x' y' := fun π => by
    by_cases m : π ∈ X
    · obtain ⟨a, b, H⟩ := FE k π.rk 1 π.f (Hecke.one k).cusp π.2 one_pos (uX π m) BaseChangeAndInduction.Ar.one_unitary
      exact ⟨a, b, fun _ => H _ _ (uX π m) BaseChangeAndInduction.Ar.one_unitary (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
    · exact ⟨0, 0, fun h => absurd h m⟩
  choose x' y' hG using ex
  have H := hGI.2.2.2.2.2.2.2.2 (Hecke.one k) x y x' y' (fun a => by simp [Hecke.one])
    (by rw [AutomorphicTensorProduct.ComplexGammaQuotient.heckeCharCompNorm_one, Hecke.one_cusp_twist]; exact hxy) (fun π m => by rw [Hecke.one_cusp_twist]; exact hG π m)
  let o : CF k := cf (Hecke.one k).cusp one_pos
  let o' : CF k' := cf (Hecke.one k').cusp one_pos
  have uo : AutomorphicTensorProduct.Unit ({o} : Isob k) := fun a m => by rw [Multiset.mem_singleton.1 m]; exact BaseChangeAndInduction.Ar.one_unitary
  have gI : IsIsobaricArchimedeanGamma X {o} fun s => (X.map fun π => x' π s / y' π s).prod := by
    refine ⟨fun π _ => x' π, fun π _ => y' π, fun π m a ma => ?_, ?_⟩
    · rw [Multiset.mem_singleton.1 ma]; exact hG π m
    · simp
  have e1 := pairs hx uX uo gI
  have e2 := reg h hi fun u => BaseChangeAndInduction.pE {o} u.1.embedding
  have e3 : MeromorphicEq (x / y) fun s => ∏ w : CP k', PairExponentFunction (τ.f.parC w) (rd h (fun u => BaseChangeAndInduction.pE {o} u.1.embedding) w) s := by
    refine (gam_pair hx τ o' uτ BaseChangeAndInduction.Ar.one_unitary hxy).trans (MeromorphicEq.of_eq fun s => Finset.prod_congr rfl fun w _ => ?_)
    have q1 : o'.f.parC w = {(0, 0)} := complexParameter_trivial_character k' w
    have q2 : BaseChangeAndInduction.pE {o} (φb h w) = {(0, 0)} := by
      simp only [BaseChangeAndInduction.pE, Multiset.singleton_bind]; exact embeddingParameter_trivial_character k _
    rw [rd_pE_embedding_eq, q1, q2]
  have e4 := e1.trans (e2.trans e3.symm)
  have dx : ∀ᶠ s in codiscrete ℂ, x s ≠ 0 := TotallyRealFunctoriality.InductionCentralCharacter.nz_ev hxy.1 hxy.2.2.1
  have dy : ∀ᶠ s in codiscrete ℂ, y s ≠ 0 := TotallyRealFunctoriality.InductionCentralCharacter.nz_ev hxy.2.1 hxy.2.2.2.1
  have dY : ∀ᶠ s in codiscrete ℂ, ∀ π ∈ X.toFinset, y' π s ≠ 0 :=
    (eventually_all_finset _).2 fun π m => TotallyRealFunctoriality.InductionCentralCharacter.nz_ev (hG π (Multiset.mem_toFinset.1 m)).2.1 (hG π (Multiset.mem_toFinset.1 m)).2.2.2.1
  have ev : ∀ᶠ s in codiscrete ℂ, x s ≠ 0 ∧ y s ≠ 0 ∧ (∀ π ∈ X.toFinset, y' π s ≠ 0) ∧
      (X.map fun π => x' π s / y' π s).prod = (x / y) s := by
    filter_upwards [dx, dy, dY, e4] with s a b c d
    exact ⟨a, b, c, d⟩
  obtain ⟨s, a1, a2, a3, a4⟩ := (BaseChangeAndInduction.ev_cod.1 ev 0).exists
  have hs := H s
  have nY : (X.map fun π => y' π s).prod ≠ 0 := fun e => by
    obtain ⟨π, m, e0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 e)
    exact a3 π (Multiset.mem_toFinset.2 m) e0
  rw [Multiset.prod_map_div, Pi.div_apply, div_eq_div_iff nY a2] at a4
  have : ((∏ᶠ v, c v) - 1) * (x s * (X.map fun π => y' π s).prod) = 0 := by linear_combination hs + a4
  rcases mul_eq_zero.1 this with t | t
  · exact sub_eq_zero.1 t
  · exact absurd t (mul_ne_zero a1 nY)
end UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange
end
end
