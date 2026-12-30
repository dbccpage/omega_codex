import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SplitPlaceIdentity
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.Statement
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pψ)

variable [Fact AutomorphicRepresentationsGL.CharCusp] {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}

def pmap (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k') : Cl (ptV k' w) → Cl (ptV k v) :=
  if he : ∃ e, IsSplitCompletionIso (incl h) v w e then pull he.choose.toRingHom else fun _ => ch 1

def pchar (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) (τ : Hecke k') (w : AutomorphicTensorProduct.Pl k') : Chr (ptV k v) :=
  if he : ∃ e, IsSplitCompletionIso (incl h) v w e then cU he.choose (lch τ w) else 1

theorem supp_hecke (χ : Hecke k') (w : AutomorphicTensorProduct.Pl k') : supp (localComponentClass χ.cusp w) = {ch (lch χ w)} := by
  rw [BaseChangeAndInduction.Ar.localComponentClass_heckeChar₂]; exact (cuspidal_charClass (continuous_heckeChar_localChar χ w)).supp

theorem localChar_mul (θ μ : Hecke k') (w : AutomorphicTensorProduct.Pl k') : lch (θ.hmul μ) w = lch θ w * lch μ w := localCharacter_mul θ μ w

theorem supp_sigma (hP : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) {τ : Hecke k'} {Sg : Cusp k (Fin 2)}
    (hX : ExactInductionAtSplit C.le {cf τ.cusp one_pos} {cf Sg two_pos}) {v : AutomorphicTensorProduct.Pl k} (hv : SplitIn C.le v) :
    supp (localComponentClass Sg v) = (ov C.le v).val.map (fun w => pmap C.le v w (ch (lch τ w))) ∧
    supp (localComponentClass Sg v) = (ov C.le v).val.map (fun w => ch (pchar C.le v τ w)) := by
  have hsp : ∀ w ∈ ov C.le v, ∃ e, IsSplitCompletionIso (incl C.le) v w e := fun w hw =>
    exists_isSplitCompletionIso_of_splitIn hP C Nat.prime_two (mem_placesOver₆.1 hw) hv
  have hX' := hX v (pmap C.le v) fun w hw => ⟨(hsp w hw).choose, (hsp w hw).choose_spec, by
    simp only [pmap, dif_pos (hsp w hw)]⟩
  simp only [isobaricSupport, Multiset.singleton_bind] at hX'
  have hX'' : supp (localComponentClass Sg v) = ∑ w ∈ ov C.le v, (supp (localComponentClass τ.cusp w)).map (pmap C.le v w) := hX'
  simp only [supp_hecke, Multiset.map_singleton] at hX''
  rw [sum_single] at hX''
  clear hX'
  have hX' := hX''
  refine ⟨hX', hX'.trans (Multiset.map_congr rfl fun w hw => ?_)⟩
  simp only [pmap, pchar, dif_pos (hsp w hw), pull_character_class]

theorem continuous_transportChar {x y : Pt} {e : y.K ≃+* x.K} (h : IsNormPreservingLocalIso e) {χ : Chr x} (hχ : Continuous χ) :
    Continuous (cU e χ) := by
  show Continuous fun u => χ (Units.map e.toRingHom.toMonoidHom u)
  exact hχ.comp (Units.continuous_iff.2 ⟨h.cont.comp Units.continuous_val, h.cont.comp Units.continuous_coe_inv⟩)

theorem irr_sigma (hP : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) {τ : Hecke k'} (hτ : UH τ) {v : AutomorphicTensorProduct.Pl k}
    (hv : SplitIn C.le v) : IrrM (ψv v) ((ov C.le v).val.map fun w => ch (pchar C.le v τ w)) := by
  have hsp : ∀ w ∈ ov C.le v, ∃ e, IsSplitCompletionIso (incl C.le) v w e := fun w hw =>
    exists_isSplitCompletionIso_of_splitIn hP C Nat.prime_two (mem_placesOver₆.1 hw) hv
  have := irreducible_product_chars_of_small_exponent (ψ := ψv v) (WeilDeligneTheory.F.psi_good _) ((ov C.le v).val.map fun w => pchar C.le v τ w)
    (fun χ hχ => by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hχ
      have tp := splE_incl (hsp w hw).choose_spec (fd_split hP C Nat.prime_two (mem_placesOver₆.1 hw) hv)
      simp only [pchar, dif_pos (hsp w hw)]
      exact continuous_transportChar tp (continuous_heckeChar_localChar τ w))
    fun χ hχ => by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hχ
      refine ⟨0, by norm_num, fun u => ?_⟩
      simp only [pchar, dif_pos (hsp w hw), Real.rpow_zero]
      exact norm_localCharacter_eq_one hτ w _
  rwa [Multiset.map_map] at this
end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pψ)

variable [Fact AutomorphicRepresentationsGL.CharCusp] {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem pmap_eq (hP : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η)
    (hU : ∀ v w e e', IsSplitCompletionIso (incl C.le) v w e → IsSplitCompletionIso (incl C.le) v w e' → e' = e) {w : AutomorphicTensorProduct.Pl k'}
    {e : (ptV k (und C.le w)).K ≃+* (ptV k' w).K} (he : IsSplitCompletionIso (incl C.le) (und C.le w) w e) :
    pmap C.le (und C.le w) w = pull e.toRingHom := by
  have hx : ∃ e, IsSplitCompletionIso (incl C.le) (und C.le w) w e := ⟨e, he⟩
  simp only [pmap, dif_pos hx]; rw [hU _ _ _ _ he hx.choose_spec]

theorem split_place_L (hG : Glob) (hE : LocalExponentBounds) (hP : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η)
    (hU : ∀ v w e e', IsSplitCompletionIso (incl C.le) v w e → IsSplitCompletionIso (incl C.le) v w e' → e' = e)
    {π Sg : Cusp k (Fin 2)} (hu : π.Unitary) {θ μ : Hecke k'} (hθ : UH θ) (hμ : UH μ)
    (hX : ExactInductionAtSplit C.le {cf (θ.hmul μ).cusp one_pos} {cf Sg two_pos}) {v : AutomorphicTensorProduct.Pl k} (hv : SplitIn C.le v) (s' : ℂ) :
    ∏ w ∈ ov C.le v, ((TwistedBaseChangeLocalDatum C.le π θ w).map fun a => evq w (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv w) (ch (lch μ w)) a) s').prod =
      evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (localComponentClass Sg v) (localComponentClass π v)) s' := by
  obtain ⟨hs1, hs2⟩ := supp_sigma hP C hX hv
  have hτ : UH (θ.hmul μ) := fun a => by simp [Hecke.hmul, hθ a, hμ a]
  have per : ∀ w ∈ ov C.le v, ((TwistedBaseChangeLocalDatum C.le π θ w).map fun a => evq w (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv w) (ch (lch μ w)) a) s').prod =
      evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (pmap C.le v w (ch (lch (θ.hmul μ) w))) (localComponentClass π v)) s' := by
    intro w hw
    have hwv := mem_placesOver₆.1 hw; subst hwv
    obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn hP C Nat.prime_two rfl hv
    have hf := fd_split hP C Nat.prime_two rfl hv
    rw [pmap_eq hP C hU he, localChar_mul]
    by_cases hs : (π.loc (und C.le w)).Sph
    · exact (split_w_sph hG hE C hu he hf hs s').1
    · exact (dualL_split_place_nonspherical hG C he (fun e' h' => hU _ _ _ _ he h') hf hs s').1
  rw [Finset.prod_congr rfl per]
  obtain ⟨-, -, -, hdmS, hgpS, -⟩ := hG k 2 Sg v two_pos
  obtain ⟨-, -, -, hdm, hgp, -⟩ := hG k 2 π v two_pos
  exact comb_L (WeilDeligneTheory.F.psi_good _) (ov C.le v) _ (by rw [hdm]; norm_num) hgp (by rw [hdmS]; norm_num) hgpS hs1
    (by rw [hs2]; exact irr_sigma hP C hτ hv) s'

theorem irr_sigma_inv (hP : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) {τ : Hecke k'} (hτ : UH τ) {v : AutomorphicTensorProduct.Pl k}
    (hv : SplitIn C.le v) : IrrM (ψv v) ((ov C.le v).val.map fun w => ch (pchar C.le v τ w)⁻¹) := by
  have hsp : ∀ w ∈ ov C.le v, ∃ e, IsSplitCompletionIso (incl C.le) v w e := fun w hw =>
    exists_isSplitCompletionIso_of_splitIn hP C Nat.prime_two (mem_placesOver₆.1 hw) hv
  have := irreducible_product_chars_of_small_exponent (ψ := ψv v) (WeilDeligneTheory.F.psi_good _) ((ov C.le v).val.map fun w => (pchar C.le v τ w)⁻¹)
    (fun χ hχ => by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hχ
      have tp := splE_incl (hsp w hw).choose_spec (fd_split hP C Nat.prime_two (mem_placesOver₆.1 hw) hv)
      simp only [pchar, dif_pos (hsp w hw)]
      exact cont_inv' (continuous_transportChar tp (continuous_heckeChar_localChar τ w)))
    fun χ hχ => by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hχ
      refine ⟨0, by norm_num, fun u => ?_⟩
      simp only [pchar, dif_pos (hsp w hw), Real.rpow_zero]
      show ‖(((lch τ w) (Units.map _ u))⁻¹ : ℂˣ).val‖ = 1
      rw [Units.val_inv_eq_inv_val, norm_inv, norm_localCharacter_eq_one hτ w, inv_one]
  rwa [Multiset.map_map] at this

theorem dualL_prod_split_place (hG : Glob) (hE : LocalExponentBounds) (hP : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η)
    (hU : ∀ v w e e', IsSplitCompletionIso (incl C.le) v w e → IsSplitCompletionIso (incl C.le) v w e' → e' = e)
    {π Sg : Cusp k (Fin 2)} (hu : π.Unitary) {θ μ : Hecke k'} (hθ : UH θ) (hμ : UH μ)
    (hX : ExactInductionAtSplit C.le {cf (θ.hmul μ).cusp one_pos} {cf Sg two_pos}) {v : AutomorphicTensorProduct.Pl k} (hv : SplitIn C.le v) (s' : ℂ) :
    ∏ w ∈ ov C.le v, ((TwistedBaseChangeLocalDatum C.le π θ w).map fun a => evq w (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv w) (mirrorClass (ch (lch μ w))) (mirrorClass a)) s').prod =
      evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (mirrorClass (localComponentClass Sg v)) (mirrorClass (localComponentClass π v))) s' := by
  obtain ⟨hs1, hs2⟩ := supp_sigma hP C hX hv
  have hτ : UH (θ.hmul μ) := fun a => by simp [Hecke.hmul, hθ a, hμ a]
  have hsp : ∀ w ∈ ov C.le v, ∃ e, IsSplitCompletionIso (incl C.le) v w e := fun w hw =>
    exists_isSplitCompletionIso_of_splitIn hP C Nat.prime_two (mem_placesOver₆.1 hw) hv
  have per : ∀ w ∈ ov C.le v, ((TwistedBaseChangeLocalDatum C.le π θ w).map fun a => evq w (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv w) (mirrorClass (ch (lch μ w))) (mirrorClass a)) s').prod =
      evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (mirrorClass (pmap C.le v w (ch (lch (θ.hmul μ) w)))) (mirrorClass (localComponentClass π v))) s' := by
    intro w hw
    have hwv := mem_placesOver₆.1 hw; subst hwv
    obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn hP C Nat.prime_two rfl hv
    have hf := fd_split hP C Nat.prime_two rfl hv
    rw [pmap_eq hP C hU he, localChar_mul, ← pull_classDual, classDual_character (lch θ w * lch μ w), mul_inv (lch θ w) (lch μ w)]
    by_cases hs : (π.loc (und C.le w)).Sph
    · exact (split_w_sph hG hE C hu he hf hs s').2
    · exact (dualL_split_place_nonspherical hG C he (fun e' h' => hU _ _ _ _ he h') hf hs s').2
  rw [Finset.prod_congr rfl per]
  obtain ⟨-, -, -, hdmS, hgpS, -⟩ := hG k 2 Sg v two_pos
  obtain ⟨-, -, -, hdm, hgp, -⟩ := hG k 2 π v two_pos
  have G := WeilDeligneTheory.F.psi_good (ptV k v)
  have hdS : 0 < dm (localComponentClass Sg v) := by rw [hdmS]; norm_num
  have hs3 : supp (mirrorClass (localComponentClass Sg v)) = (ov C.le v).val.map fun w => mirrorClass (pmap C.le v w (ch (lch (θ.hmul μ) w))) := by
    rw [support_classDual hdS, hs1, Multiset.map_map]; rfl
  have hs4 : supp (mirrorClass (localComponentClass Sg v)) = (ov C.le v).val.map fun w => ch (pchar C.le v (θ.hmul μ) w)⁻¹ := by
    rw [support_classDual hdS, hs2, Multiset.map_map]
    exact Multiset.map_congr rfl fun w _ => by simp only [Function.comp, classDual_character]
  exact comb_L G (ov C.le v) _ (by rw [rank_classDual, hdm]; norm_num) (hgp.dualClass_generic G) (by rw [rank_classDual]; exact hdS)
    (hgpS.dualClass_generic G) hs3 (by rw [hs4]; exact irr_sigma_inv hP C hτ hv) s'
end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pψ)

variable [Fact AutomorphicRepresentationsGL.CharCusp] {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem split_place_gam (hG : Glob) (hE : LocalExponentBounds) (hP : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η)
    (hU : ∀ v w e e', IsSplitCompletionIso (incl C.le) v w e → IsSplitCompletionIso (incl C.le) v w e' → e' = e)
    {π Sg : Cusp k (Fin 2)} (hu : π.Unitary) {θ μ : Hecke k'}
    (hX : ExactInductionAtSplit C.le {cf (θ.hmul μ).cusp one_pos} {cf Sg two_pos}) {v : AutomorphicTensorProduct.Pl k} (hv : SplitIn C.le v) :
    MeromorphicEq (fun s' => ∏ w ∈ ov C.le v, ((TwistedBaseChangeLocalDatum C.le π θ w).map fun a => gam (ch (lch μ w)) a (ψv w) s').prod)
      (gam (localComponentClass Sg v) (localComponentClass π v) (ψv v)) := by
  obtain ⟨hs1, -⟩ := supp_sigma hP C hX hv
  have per : ∀ w ∈ ov C.le v, MeromorphicEq (fun s' => ((TwistedBaseChangeLocalDatum C.le π θ w).map fun a => gam (ch (lch μ w)) a (ψv w) s').prod)
      (gam (pmap C.le v w (ch (lch (θ.hmul μ) w))) (localComponentClass π v) (ψv v)) := by
    intro w hw
    have hwv := mem_placesOver₆.1 hw; subst hwv
    obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn hP C Nat.prime_two rfl hv
    have hf := fd_split hP C Nat.prime_two rfl hv
    rw [pmap_eq hP C hU he, localChar_mul]
    exact split_w_gam hG hE C hu he (fun e' h' => hU _ _ _ _ he h') hf
  obtain ⟨-, -, -, hdmS, hgpS, -⟩ := hG k 2 Sg v two_pos
  obtain ⟨-, -, -, hdm, hgp, -⟩ := hG k 2 π v two_pos
  exact (MeromorphicEq.prod _ per).trans (comb_gam (WeilDeligneTheory.F.psi_good _) (ov C.le v) _ (by rw [hdm]; norm_num) hgp
    (by rw [hdmS]; norm_num) hgpS hs1)
end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pψ)

def Ep {x : Pt} (ψ : AddChar x.K Circle) (a b : Cl x) : ℂ → ℂ :=
  Classical.epsilon fun ε => BaseChangeAndInduction.G.IsClassRankinSelbergData ψ a b (AutomorphicTensorProduct.InverseLocalLPolynomial ψ a b) (AutomorphicTensorProduct.InverseLocalLPolynomial ψ (mirrorClass a) (mirrorClass b)) ε
theorem gammaData_classEpsilonFactor {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {a b : Cl x} (ha : 0 < dm a) (hb : 0 < dm b)
    (ka : IsGenericClass ψ a) (kb : IsGenericClass ψ b) : BaseChangeAndInduction.G.IsClassRankinSelbergData ψ a b (AutomorphicTensorProduct.InverseLocalLPolynomial ψ a b) (AutomorphicTensorProduct.InverseLocalLPolynomial ψ (mirrorClass a) (mirrorClass b)) (Ep ψ a b) :=
  Classical.epsilon_spec (AutomorphicTensorProduct.lp_spec' G ha hb ka kb)
def FunctionalEquationWithoutAuxFactor : Prop := ∀ (k : Fld) [NumberField k] (n m : ℕ) (ρ : Cusp k (Fin n)) (π : Cusp k (Fin m)) (a b f fd : ℂ → ℂ),
  0 < n → 0 < m → RankinSelbergTheory.Gam ρ π a b → Differentiable ℂ f → Differentiable ℂ fd →
  (∀ s : ℂ, 1 < s.re → HasProd (fun v : AutomorphicTensorProduct.Pl k => (evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (localComponentClass ρ v) (localComponentClass π v)) s)⁻¹) (f s) ∧
    HasProd (fun v : AutomorphicTensorProduct.Pl k => (evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (mirrorClass (localComponentClass ρ v)) (mirrorClass (localComponentClass π v))) s)⁻¹) (fd s)) →
  (∀ᶠ v in cofinite, Ep (ψv v) (localComponentClass ρ v) (localComponentClass π v) = 1) ∧
  ∀ s, f s * b s = a s * (∏ᶠ v, Ep (ψv v) (localComponentClass ρ v) (localComponentClass π v) s) * fd (1 - s)
def InducedPairNoPole [Fact AutomorphicRepresentationsGL.CharCusp] : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (s : G) (σ : k' ≃+* k')
  (η : Hecke k) (C : CycExt k k' 2 s σ η) (π Sg : Cusp k (Fin 2)) (θ μ : Hecke k') (w₀ : AutomorphicTensorProduct.Pl k'), π.Unitary →
  SplitIn C.le (und C.le w₀) → (π.loc (und C.le w₀)).Sph → (∀ z, lch θ w₀ ≠ nu (ptV k' w₀) z) → μ.Unr w₀ →
  ExactInductionAtSplit C.le {cf (θ.hmul μ).cusp one_pos} {cf Sg two_pos} → ∀ t, ¬ RankinSelbergTheory.Du Sg π t
def SplFd : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (h : k ≤ k') v w e,
  IsSplitCompletionIso (incl h) v w e → fd h w = 1
def GamCont : Prop := ∀ (u₁ u₂ : ℂ) (k : Fld) [NumberField k] (w : CP k) (l : ℤ) (t : ℝ),
  ContinuousOn (datumArchGammaFactor u₁ u₂ w l t) {s | max |u₁.re| |u₂.re| < s.re ∧ s.re < 1 - max |u₁.re| |u₂.re|}
end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
