import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.ArchimedeanFactors
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealFunctoriality.Rx
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct Ba AutomorphicTensorProduct.Ar
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {F : Fld} [NumberField F]
theorem sat_one' (v : AutomorphicTensorProduct.Pl F) : sat ((Hecke.one F).cusp.loc v) = {1} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, cl2, -⟩ := BaseChangeAndInduction.Main.glob F 1 (Hecke.one F).cusp v one_pos
  have l1 : lch (Hecke.one F) v = 1 := MonoidHom.ext fun x => (Hecke.loc_apply (Hecke.one F) v x).trans rfl
  have e : localComponentClass (Hecke.one F).cusp v = ch 1 := by
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.loc_uniq _ v (Hecke.isLoc (Hecke.one F) v)]
    have := tw_cl (x := ptV F v) (lch (Hecke.one F) v) (AutomorphicRepresentationsGL.triv (AutomorphicComparison.GLv (Fin 1) v))
    refine this.symm.trans ?_
    rw [l1, tw_one]; exact cl_triv1
  have := cl2 {0} (by rw [e, Multiset.map_singleton, AutomorphicTensorProduct.nu_zero]; exact (cuspidal_charClass continuous_const).supp) (by simp)
  simpa using this.2
theorem gam_ex (A B : Isob F) (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) : ∃ g, IsIsobaricArchimedeanGamma A B g := by
  have : ∀ π π' : CF F, ∃ a b : ℂ → ℂ, π ∈ A → π' ∈ B → RankinSelbergTheory.Gam π.f π'.f a b := fun π π' => by
    by_cases h : π ∈ A ∧ π' ∈ B
    · obtain ⟨a, b, hab⟩ := RankinSelbergTheory.Main.fe F _ _ π.f π'.f π.2 π'.2 (uA π h.1) (uB π' h.2)
      exact ⟨a, b, fun _ _ => hab _ _ (uA π h.1) (uB π' h.2) (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose a b hab using this
  exact ⟨_, a, b, fun π h π' h' => hab π π' h h', rfl⟩
def sh {n : ℕ} (D : InducedArchimedeanData F n) (q : ArchimedeanDiscreteParameter F) (p : ArchimedeanContinuousParameter F) : InducedArchimedeanData F n :=
  ⟨fun w i => D.e w i + q.1 w, fun w i => D.u w i + p.1 w, fun w i => D.l w i + q.2 w, fun w i => D.z w i + p.2 w⟩
theorem gN_sh_comm {n : ℕ} (D : InducedArchimedeanData F n) (q q' p p' s) : gN (sh D q p) q' p' s = gN (sh D q' p') q p s := by
  simp only [gN, sh]
  congr 1 <;> refine Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun i _ => ?_
  · rw [add_right_comm (D.e w i), add_right_comm (D.u w i)]
  · rw [add_right_comm (D.l w i), add_right_comm (D.z w i)]
theorem gD_sh_comm {n : ℕ} (D : InducedArchimedeanData F n) (q q' p p' s) : gD (sh D q p) q' p' s = gD (sh D q' p') q p s := by
  simp only [gD, sh]
  congr 1 <;> refine Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun i _ => ?_
  · rw [add_right_comm (D.e w i), add_right_comm (D.u w i)]
  · rw [add_right_comm (D.l w i), add_right_comm (D.z w i)]
abbrev RankedArchimedeanData (F : Fld) [NumberField F] := Σ n, InducedArchimedeanData F n
abbrev UnderlyingArchimedeanData : ∀ σ : RankedArchimedeanData F, InducedArchimedeanData F σ.1 := Sigma.snd
def A₁ (X Z : Isob F) (d : ∀ σ : CF F, InducedArchimedeanData F σ.rk) : Multiset (RankedArchimedeanData F) :=
  X.bind fun π => Z.bind fun π' => Finset.univ.val.map fun j => ⟨π.rk, sh (d π) (Ba.qj (d π') j) (Ba.pj (d π') j)⟩
def A₂ (B : Isob F) (d : ∀ σ : CF F, InducedArchimedeanData F σ.rk) : Multiset (RankedArchimedeanData F) := B.map fun β => ⟨β.rk, d β⟩
theorem mq (A : Multiset (RankedArchimedeanData F)) (q p s) : mN A UnderlyingArchimedeanData q p s / multisetDenominatorProduct A UnderlyingArchimedeanData q p s = (A.map fun σ => gN σ.2 q p s / gD σ.2 q p s).prod := by
  rw [mN, multisetDenominatorProduct, Multiset.prod_map_div]
theorem gamma_twist_pair_eq_ratio (hx : MbX) {X Z : Isob F} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (d : ∀ σ : CF F, InducedArchimedeanData F σ.rk)
    (hd : ∀ σ : CF F, RankinSelbergTheory.Ind σ.f (d σ).e (d σ).u (d σ).l (d σ).z) (χ : Hecke F) (uχ : UH χ) (q : ArchimedeanDiscreteParameter F) (p : ArchimedeanContinuousParameter F)
    (ic : RankinSelbergTheory.Ind χ.cusp (fun w _ => q.1 w) (fun w _ => p.1 w) (fun w _ => q.2 w) fun w _ => p.2 w) {g}
    (hg : IsIsobaricArchimedeanGamma (twI χ X) Z g) : MeromorphicEq g fun s => mN (A₁ X Z d) UnderlyingArchimedeanData q p s / multisetDenominatorProduct (A₁ X Z d) UnderlyingArchimedeanData q p s := by
  obtain ⟨a, b, hab, rfl⟩ := hg
  have e : ∀ π ∈ X, ∀ π' ∈ Z, MeromorphicEq (fun s => a (cf (π.f.tw χ) π.2) π' s / b (cf (π.f.tw χ) π.2) π' s)
      fun s => ∏ j, gN (sh (d π) (Ba.qj (d π') j) (Ba.pj (d π') j)) q p s / gD (sh (d π) (Ba.qj (d π') j) (Ba.pj (d π') j)) q p s :=
    fun π hπ π' hπ' =>
    (hx F π.rk π'.rk (π.f.tw χ) π'.f _ _ _ _ _ _ _ _ _ _ π.2 π'.2 (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ uχ (uX π hπ)) (uZ π' hπ')
      (RankinSelbergTheory.CuspFormTwists.ind_tw (hd π) ic) (hd π') (hab _ (Multiset.mem_map_of_mem _ hπ) π' hπ')).trans (MeromorphicEq.of_eq fun s =>
      (gammaPair_eq_prod_gammaNum_div_gammaDen (sh (d π) q p) (d π') s).trans (Finset.prod_congr rfl fun j _ => by rw [gN_sh_comm, gD_sh_comm]))
  filter_upwards [MeromorphicEq.mprod X fun π hπ => MeromorphicEq.mprod Z fun π' hπ' => e π hπ π' hπ'] with s h
  rw [mq]
  simp only [twI, Multiset.map_map, Function.comp_def] at h ⊢
  rw [h]
  simp only [A₁, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map, Function.comp_def]
  rfl
theorem gamma_twist_one_eq_ratio (hx : MbX) {B : Isob F} (uB : AutomorphicTensorProduct.Unit B) (d : ∀ σ : CF F, InducedArchimedeanData F σ.rk)
    (hd : ∀ σ : CF F, RankinSelbergTheory.Ind σ.f (d σ).e (d σ).u (d σ).l (d σ).z) (χ : Hecke F) (uχ : UH χ) (q : ArchimedeanDiscreteParameter F) (p : ArchimedeanContinuousParameter F)
    (ic : RankinSelbergTheory.Ind χ.cusp (fun w _ => q.1 w) (fun w _ => p.1 w) (fun w _ => q.2 w) fun w _ => p.2 w) {g}
    (hg : IsIsobaricArchimedeanGamma (twI χ B) (oneI F) g) : MeromorphicEq g fun s => mN (A₂ B d) UnderlyingArchimedeanData q p s / multisetDenominatorProduct (A₂ B d) UnderlyingArchimedeanData q p s := by
  obtain ⟨a, b, hab, rfl⟩ := hg
  obtain ⟨u1, i1⟩ := ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.hInd F (Hecke.one F) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun x => by simp [Hecke.one])
    (fun x => by simp [Hecke.one, chR, chC])
  let o : InducedArchimedeanData F 1 := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩
  have e : ∀ β ∈ B, MeromorphicEq (fun s => a (cf (β.f.tw χ) β.2) (cf (Hecke.one F).cusp one_pos) s / b (cf (β.f.tw χ) β.2) (cf (Hecke.one F).cusp one_pos) s)
      fun s => gN (d β) q p s / gD (d β) q p s := fun β hβ =>
    (hx F β.rk 1 (β.f.tw χ) (Hecke.one F).cusp _ _ _ _ _ _ _ _ _ _ β.2 one_pos (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ uχ (uB β hβ)) u1
      (RankinSelbergTheory.CuspFormTwists.ind_tw (hd β) ic) i1 (hab _ (Multiset.mem_map_of_mem _ hβ) _ (Multiset.mem_singleton_self _))).trans (MeromorphicEq.of_eq fun s =>
      (gammaPair_eq_prod_gammaNum_div_gammaDen (sh (d β) q p) o s).trans (by simp [gN, gD, sh, Ba.qj, Ba.pj, o]))
  filter_upwards [MeromorphicEq.mprod B e] with s h
  rw [mq]
  simp only [twI, oneI, Multiset.map_singleton, Multiset.prod_singleton, Multiset.map_map, Function.comp_def] at h ⊢
  rw [h]
  simp only [A₂, Multiset.map_map, Function.comp_def]
theorem glob_id (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) {X Z B : Isob F} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (uB : AutomorphicTensorProduct.Unit B) (hw : IsWeakTensorProduct₂ X Z B)
    (d : ∀ σ : CF F, InducedArchimedeanData F σ.rk) (hdd : ∀ σ : CF F, RankinSelbergTheory.Ind σ.f (d σ).e (d σ).u (d σ).l (d σ).z) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ q p, MeromorphicEq (fun s => C * (mN (A₁ X Z d) UnderlyingArchimedeanData q p s / multisetDenominatorProduct (A₁ X Z d) UnderlyingArchimedeanData q p s))
      fun s => 1 * (mN (A₂ B d) UnderlyingArchimedeanData q p s / multisetDenominatorProduct (A₂ B d) UnderlyingArchimedeanData q p s) := by
  obtain ⟨c, S, c0, -, -, L⟩ := BaseChangeAndInduction.Main.gammaComparison_oneField F X Z B (oneI F) uX uZ uB Ar.unit_one (hw.mono fun v h => by
    rw [show satI (oneI F) v = {1} by simp only [satI, oneI, Multiset.singleton_bind]; exact sat_one' v, AutomorphicTensorProduct.Ar.tens_one]; exact h.symm)
  refine ⟨∏ v ∈ S, c v, Finset.prod_ne_zero_iff.2 fun v _ => c0 v, fun q p => key _ _ UnderlyingArchimedeanData 1 _ q _ (hd F q.1 q.2) (fun t ht => ?_) p⟩
  obtain ⟨χ, uχ, iχ⟩ := ht
  obtain ⟨uc, ic⟩ := ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.hInd F χ _ _ _ _ uχ iχ
  obtain ⟨g, hg⟩ := gam_ex (twI χ X) Z (Ar.unit_tw uχ uX) uZ
  obtain ⟨g', hg'⟩ := gam_ex (twI χ B) (oneI F) (Ar.unit_tw uχ uB) Ar.unit_one
  have E := L χ g g' uχ hg hg'
  filter_upwards [E, gamma_twist_pair_eq_ratio hx uX uZ d hdd χ uχ q (ip t) ic hg, gamma_twist_one_eq_ratio hx uB d hdd χ uχ q (ip t) ic hg'] with s a b c'
  rw [one_mul, ← b, ← c', a]
end TotallyRealFunctoriality.Rx
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealFunctoriality.Rx
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct Ba
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem IsProportional₂.symm {f g : ℂ → ℂ} (h : IsProportional₂ f g) : IsProportional₂ g f := by
  obtain ⟨c, c0, e⟩ := h
  refine ⟨c⁻¹, inv_ne_zero c0, ?_⟩
  filter_upwards [e] with s x
  rw [x]; field_simp
theorem IsProportional₂.order {f g : ℂ → ℂ} (h : IsProportional₂ f g) (x : ℂ) : meromorphicOrderAt f x = meromorphicOrderAt g x := by
  obtain ⟨c, c0, e⟩ := h
  rw [e.order x]
  exact meromorphicOrderAt_smul_of_ne_zero (f := g) (g := fun _ => c) analyticAt_const c0
variable {F : Fld} [NumberField F]
theorem G_sh {n m : ℕ} (D : InducedArchimedeanData F n) (D' : InducedArchimedeanData F m) (w : RP F) (e : ℕ) (x : ℂ) :
    ∏ j, G (chM (sh D (Ba.qj D' j) (Ba.pj D' j)) w) e x = G (tn (chM D w) (chM D' w)) e x := by
  simp only [G, tn, chM, sh, Ba.qj, Ba.pj, Multiset.map_map, Multiset.map_bind, Multiset.prod_bind, Function.comp_def]
  exact Finset.prod_comm
theorem tensorParam_bind {ι κ : Type} (X : Multiset ι) (Z : Multiset κ) (f : ι → Multiset (SymmetricPowerDeduction.RI × ℝ)) (g : κ → Multiset (SymmetricPowerDeduction.RI × ℝ)) :
    SymmetricPowerDeduction.Loc.tenP (l := locR) (X.bind f) (Z.bind g) = X.bind fun π => Z.bind fun π' => SymmetricPowerDeduction.Loc.tenP (l := locR) (f π) (g π') := by
  show (X.bind f).bind (fun a => (Z.bind g).bind fun b => (SymmetricPowerDeduction.RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2)) = _
  simp only [Multiset.bind_assoc]
  refine congrArg _ (funext fun π => ?_)
  exact Multiset.bind_bind _ _
theorem global_identity_of_heckeInfinityTypesDense (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) : ReX := by
  intro F _ _ X Z B uX uZ uB hw ht w
  choose d hdd hM using fun σ : CF F => ind_blk σ.f
  choose M hM1 hM2 using hM
  obtain ⟨C, C0, H⟩ := glob_id hx hd uX uZ uB hw d hdd
  have P : ∀ j : Bool, IsProportional₂ (fun x => realPlaceNumeratorProduct (A₁ X Z d) UnderlyingArchimedeanData w j.toNat x / dW (A₁ X Z d) UnderlyingArchimedeanData w j.toNat x)
      fun x => realPlaceNumeratorProduct (A₂ B d) UnderlyingArchimedeanData w j.toNat x / dW (A₂ B d) UnderlyingArchimedeanData w j.toNat x := fun j =>
    sep _ _ UnderlyingArchimedeanData C 1 C0 one_ne_zero H w j.toNat
  have L₁ : ∀ j : Bool, IsProportional₂ (fun x => realPlaceNumeratorProduct (A₁ X Z d) UnderlyingArchimedeanData w j.toNat x / dW (A₁ X Z d) UnderlyingArchimedeanData w j.toNat x)
      (gW (SymmetricPowerDeduction.Loc.tenP (l := locR) (realParameterOfSum X w) (realParameterOfSum Z w)) j) := fun j => by
    refine (IsProportional₂.of_eq fun x => ?_).trans ((IsProportional₂.mprod X fun π _ => IsProportional₂.mprod Z fun π' _ => isProportional_tensor_signedBlocks (M π w) (M π' w) j).trans
      (IsProportional₂.of_eq fun s => ?_))
    · rw [nW_div_dW_eq_prod]
      simp only [A₁, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map, Function.comp_def]
      refine congrArg _ (Multiset.map_congr rfl fun π _ => congrArg _ (Multiset.map_congr rfl fun π' _ => ?_))
      rw [← hM2 π w, ← hM2 π' w, ← G_sh]
      rfl
    · refine Eq.trans ?_ (congrArg (fun m => gW m j s) (tensorParam_bind X Z (fun π => π.f.parR w) fun π => π.f.parR w).symm)
      show _ = gW (X.bind fun π => Z.bind fun π' => SymmetricPowerDeduction.Loc.tenP (l := locR) (π.f.parR w) (π'.f.parR w)) j s
      rw [gW_bind_eq_prod]
      refine congrArg _ (Multiset.map_congr rfl fun π _ => ?_)
      refine Eq.trans ?_ (gW_bind_eq_prod Z (fun π' => SymmetricPowerDeduction.Loc.tenP (l := locR) (π.f.parR w) (π'.f.parR w)) j s).symm
      refine congrArg _ (Multiset.map_congr rfl fun π' _ => ?_)
      exact congrArg₂ (fun a b => gW (SymmetricPowerDeduction.Loc.tenP (l := locR) a b) j s) (hM1 π w) (hM1 π' w)
  have L₂ : ∀ j : Bool, IsProportional₂ (fun x => realPlaceNumeratorProduct (A₂ B d) UnderlyingArchimedeanData w j.toNat x / dW (A₂ B d) UnderlyingArchimedeanData w j.toNat x) (gW (realParameterOfSum B w) j) := fun j => by
    refine (IsProportional₂.of_eq fun x => ?_).trans ((IsProportional₂.mprod B fun β _ => one_M (M β w) j).trans (IsProportional₂.of_eq fun s => ?_))
    · rw [nW_div_dW_eq_prod]
      simp only [A₂, Multiset.map_map, Function.comp_def]
      refine congrArg _ (Multiset.map_congr rfl fun β _ => ?_)
      rw [← hM2 β w]
    · rw [realParameterOfSum, gW_bind_eq_prod]
      refine congrArg _ (Multiset.map_congr rfl fun β _ => ?_)
      rw [hM1]
  have O : ∀ j x, meromorphicOrderAt (gW (SymmetricPowerDeduction.Loc.tenP (l := locR) (realParameterOfSum X w) (realParameterOfSum Z w)) j) x = meromorphicOrderAt (gW (realParameterOfSum B w) j) x :=
    fun j x => (((L₁ j).symm.trans (P j)).trans (L₂ j)).order x
  have sm : ∀ A : Isob F, AutomorphicTensorProduct.Unit A → ∀ a ∈ realParameterOfSum A w, |a.2| < 1 / 2 := fun A uA a ha => by
    obtain ⟨π, hπ, h⟩ := Multiset.mem_bind.1 ha
    exact (hm F π.rk π.f π.2 (uA π hπ)).1 w _ ((LocalHarmonicAnalysis.parR_iff π.f w _).2 rfl) a h
  have sT : ∀ a ∈ SymmetricPowerDeduction.Loc.tenP (l := locR) (realParameterOfSum X w) (realParameterOfSum Z w), |a.2| < 1 / 2 := fun a ha => by
    obtain ⟨x, hx', h⟩ := Multiset.mem_bind.1 ha
    obtain ⟨y, hy, h⟩ := Multiset.mem_bind.1 h
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 h
    simpa [ht w x hx'] using sm Z uZ y hy
  have := DirichletSeriesPositivity.lemma102 (SymmetricPowerDeduction.toRealWeilRep (SymmetricPowerDeduction.Loc.tenP (l := locR) (realParameterOfSum X w) (realParameterOfSum Z w))) (SymmetricPowerDeduction.toRealWeilRep (realParameterOfSum B w)) O
  exact (SymmetricPowerDeduction.toRealWeilRep_inj (this.2 (SymmetricPowerDeduction.smallExp sT) (SymmetricPowerDeduction.smallExp (sm B uB)))).symm
end TotallyRealFunctoriality.Rx
namespace TotallyRealFunctoriality
theorem auxiliaryDatum (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) : ReX := Rx.global_identity_of_heckeInfinityTypesDense hx hd hm
end TotallyRealFunctoriality
end
end
