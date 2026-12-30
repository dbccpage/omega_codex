import Gln.Functoriality.TensorProducts.Statements.TensorRigidity
import Gln.Functoriality.TensorProducts.Assembly.SphericalInducingData
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.EssentiallySquareIntegrable
import Gln.Functoriality.Statements.LocalFields.Transport.HarrisTaylor
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.HarrisTaylorCharacterisation
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.Statement
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Functoriality
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.TemperedInfinitePlace
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.Admissibility
import Gln.Functoriality.Statements.AutomorphicRepresentations.GaloisParameterUniqueness
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
namespace TensorRigidity
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK Pl IsAdelicModelComparison)
open CharactersWithLocalConditions (Fld)
open LocalCorrespondence (lf)
open WeilDeligneDictionary (FinPar ptOf)
open AutomorphicRepComparison (Fa famC sumParameterFamily FamPar IsRepresentationOfModelCuspForm InIndI IsIrreducibleAdelicSubquotient IsSubquotientLocalComponent InfPar IsFiniteVectorModuleOf)
open SymmetricPowerDeduction.Loc (sup tenP)

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} {F : Type} [Field F] [NumberField F]

theorem key (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) {k : Fld} [NumberField k] (s : k ≃+* F) {N : ℕ} (Q : Rep F N)
    (ψ : Fam F N) (hQ : Q.RecFin rec ψ) :
    ∃ (r : ℕ) (m : Fin r → ℕ) (τ : ∀ j, Rep F (m j)) (e : N = ∑ j, m j), (∀ j, (τ j).Cuspidal) ∧
      (e ▸ Q).Constituent τ ∧ ∃ τ' : ∀ j, Cusp k (Fin (m j)), (∀ j, IsRepresentationOfModelCuspForm rec s (τ j) (τ' j)) ∧
      ∀ v A, FinPar s v (ψ.fin v) A → sup A = sup (∑ j, (τ' j).par (ptOf s v)) := by
  have K := AutomorphicRepComparison.automorphicHypotheses_of_assumption hG
  have AC := AutomorphicRepresentation.allChecksOf hG
  obtain ⟨r, m, τ, e, hτ, hcons⟩ := AutomorphicRepComparison.langlandsConv F N Q
  subst e
  refine ⟨r, m, τ, rfl, hτ, hcons, ?_⟩
  have hc := AutomorphicRepComparison.cuspidalModelLifting_holds K a ε rec hL k F s
  choose τ' Lτ using fun j => (hc (m j)).1 (τ j) (hτ j)
  choose e he using RamanujanSelberg.exists_adelicModelComparison F
  have h2 : ∀ j, ∃ p, IsFiniteVectorModuleOf (e _) (τ j) p ∧ IsConj s (τ' j) p := fun j => by
    obtain ⟨e', p, he', ho, hj⟩ := (Lτ j).of
    rw [← AutomorphicRepComparison.Iso.e_unique (he _) he'] at ho
    exact ⟨p, ho, hj⟩
  choose p hp using h2
  have hm : ∀ j, 0 < m j := fun j => (Lτ j).cusp.1
  have hOf := fun j => K.of F (m j) (e _) (he _) (hm j) (τ j) (p j) (hp j).1
  have hind := K.e3 K.e0 K.e1 F r m e he τ p fun j => (hOf j).2.1
  have H2 := K.e2 K.e0 F (∑ j, m j) (e _) (he _)
  obtain ⟨X₀, X₁, hJ, hf, hiso⟩ := hcons
  obtain ⟨U₀, rfl⟩ := H2.1 X₀
  obtain ⟨U₁, rfl⟩ := H2.1 X₁
  obtain ⟨W, hW⟩ := H2.1 Q.W
  obtain ⟨V, hV⟩ := H2.1 Q.V
  have HP := (H2.2 W V).2.2 Q hW hV
  have hI := (H2.2 U₀ U₁).2.1.1 hJ
  have hIso := (HP.2.2.2.1 U₀ U₁).1 hiso
  have hIn : ∀ f ∈ U₁, InIndI p f := fun f h => (hind f).1 (hf _ (AutomorphicRepComparison.Up.mem_pullbackSubmodule_iff.2 ⟨f, h, rfl⟩))
  refine ⟨τ', Lτ, fun v A hA => ?_⟩
  obtain ⟨ρ, hg, hl, hsup⟩ := InducedModule.lSup K.sch F r m p U₀ U₁ hm hI hIn v
  obtain ⟨hg1, -, hg3⟩ := K.gm
  obtain ⟨⟨c, hc'⟩, hr⟩ := hg1 a ε rec hL k F s v
  obtain ⟨t, rfl⟩ := (hg3 (lf v) (∑ j, m j)).1 ρ hg
  have hQl : Q.Loc v t.π := (HP.1 v _ _).2 ((AutomorphicRepComparison.isoP F _ U₀ U₁ W V hI hIso).1 v _ _ hl)
  obtain ⟨t₀, hl₀, i₀⟩ := hQ v
  have ti : t₀.Iso t := AC.1.1 F _ Q v t₀ t hl₀ hQl
  have ri := (hL.2.2.inj _ _ t₀ t).1 ti
  have h1 : FinPar s v (rec _ _ t) (rec' (ptOf s v) _ (AutomorphicRepresentationsGL.Ld.pull c t.rp)) := hr c _ t hc'
  obtain ⟨⟨B, hB⟩, -⟩ := (K.df.ex k F s v _).2 (rec _ _ t₀)
  have D := ((K.df.ex k F s v _).2 (rec _ _ t₀)).2 B hB
  have e1 : rec' (ptOf s v) _ (AutomorphicRepresentationsGL.Ld.pull c t.rp) = B :=
    (((K.df.ex k F s v _).2 (rec _ _ t)).2 _ h1).2.1 B ((D.2.2 _).2 ri)
  have e2 : A = B := (((K.df.ex k F s v _).2 (ψ.fin v)).2 _ hA).2.1 B ((D.2.2 _).2 i₀)
  rw [e2, ← e1]
  exact hsup k s τ' c (fun j => (hp j).2) hc'

omit [NumberField F] in
theorem eventually_cofinite_of_placeEquiv {k : Fld} [NumberField k] (s : k ≃+* F) {Q : RamanujanSelberg.Pl k → Prop}
    (h : ∀ᶠ v : Pl F in cofinite, Q (plE s v)) : ∀ᶠ u in cofinite, Q u := by
  filter_upwards [(plE s).symm.injective.tendsto_cofinite.eventually h] with u hu
  simpa using hu

theorem realParameter_isobaricSumOfCuspidal {k : Fld} [NumberField k] {r : ℕ} {m : Fin r → ℕ} (hm : ∀ i, 0 < m i) (σ : ∀ i, Cusp k (Fin (m i)))
    (w : RP k) : ((SphericalInducingData.isobaricSumOfCuspidal hm σ).map fun p => p.f.parR w).sum = ∑ i, (σ i).parR w := by
  unfold SphericalInducingData.isobaricSumOfCuspidal
  rw [Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

theorem complexParameter_isobaricSumOfCuspidal {k : Fld} [NumberField k] {r : ℕ} {m : Fin r → ℕ} (hm : ∀ i, 0 < m i) (σ : ∀ i, Cusp k (Fin (m i)))
    (w : CP k) : ((SphericalInducingData.isobaricSumOfCuspidal hm σ).map fun p => p.f.parC w).sum = ∑ i, (σ i).parC w := by
  unfold SphericalInducingData.isobaricSumOfCuspidal
  rw [Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

theorem parameterFamily_sum_eq_of_isobaricSum_eq {k : Fld} [NumberField k] {r r' : ℕ} {m : Fin r → ℕ} {m' : Fin r' → ℕ} (hm : ∀ i, 0 < m i)
    (hm' : ∀ j, 0 < m' j) (σ : ∀ i, Cusp k (Fin (m i))) (τ : ∀ j, Cusp k (Fin (m' j)))
    (h : SphericalInducingData.isobaricSumOfCuspidal hm σ = SphericalInducingData.isobaricSumOfCuspidal hm' τ) : (sumParameterFamily fun i => famC (σ i)) = sumParameterFamily fun j => famC (τ j) := by
  have e1 : ∀ v, ∑ i, (σ i).par (WeilDeligneTheory.ptV k v) = ∑ j, (τ j).par (WeilDeligneTheory.ptV k v) := fun v => by
    rw [← SphericalInducingData.parameter_isobaricSumOfCuspidal hm σ v, ← SphericalInducingData.parameter_isobaricSumOfCuspidal hm' τ v, h]
  have e2 : ∀ w, ∑ i, (σ i).parR w = ∑ j, (τ j).parR w := fun w => by
    rw [← realParameter_isobaricSumOfCuspidal hm σ w, ← realParameter_isobaricSumOfCuspidal hm' τ w, h]
  have e3 : ∀ w, ∑ i, (σ i).parC w = ∑ j, (τ j).parC w := fun w => by
    rw [← complexParameter_isobaricSumOfCuspidal hm σ w, ← complexParameter_isobaricSumOfCuspidal hm' τ w, h]
  show (⟨fun v => ∑ i, (σ i).par (WeilDeligneTheory.ptV k v), fun w => ∑ i, (σ i).parR w, fun w => ∑ i, (σ i).parC w⟩ : TotallyRealAndCMFunctoriality.Fam k) =
    ⟨fun v => ∑ j, (τ j).par (WeilDeligneTheory.ptV k v), fun w => ∑ j, (τ j).parR w, fun w => ∑ j, (τ j).parC w⟩
  rw [funext e1, funext e2, funext e3]

theorem centralExponent_of_cuspForm_eq {k : Fld} [NumberField k] {x : ℝ} {a b : ℕ} {p : Cusp k (Fin a)} {q : Cusp k (Fin b)} (ha : 0 < a)
    (hb : 0 < b) (h : AutomorphicTensorProduct.cf p ha = AutomorphicTensorProduct.cf q hb) (hx : AutomorphicRepComparison.HasDeterminantExponent p x) : AutomorphicRepComparison.HasDeterminantExponent q x := by
  have h' := congrArg Subtype.val h
  obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.1 h'
  obtain rfl := eq_of_heq h''
  exact hx

def tprodCongr {G V₁ V₂ W₁ W₂ : Type} [Monoid G] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂] {ρ₁ : Representation ℂ G V₁}
    {ρ₂ : Representation ℂ G V₂} {σ₁ : Representation ℂ G W₁} {σ₂ : Representation ℂ G W₂}
    (e : ρ₁.Equiv ρ₂) (e' : σ₁.Equiv σ₂) : (ρ₁.tprod σ₁).Equiv (ρ₂.tprod σ₂) :=
  Representation.Equiv.mk (TensorProduct.congr e.toLinearEquiv e'.toLinearEquiv) fun g => by
    apply TensorProduct.ext'
    intro y z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul, Representation.tprod_apply,
      TensorProduct.map_tmul, Representation.Equiv.toLinearEquiv_apply]
    rw [e.toIntertwiningMap.isIntertwining, e'.toIntertwiningMap.isIntertwining]

theorem strong (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) {k : Fld} [NumberField k] (s : k ≃+* F) {N : ℕ} (P : Rep F N)
    (ψ ψ₀ : Fam F N) (hP : P.Rec rec ψ) {r : ℕ} {m : Fin r → ℕ} (σ : ∀ i, Rep F (m i)) (x : ℝ)
    (hψ₀ : ψ₀.IsIsobaricSum rec σ fun _ => x) (σ' : ∀ i, Cusp k (Fin (m i))) (Lσ : ∀ i, IsRepresentationOfModelCuspForm rec s (σ i) (σ' i))
    (hsup : ∀ᶠ v in cofinite, ∀ A, FinPar s v (ψ.fin v) A → sup A = sup (∑ i, (σ' i).par (ptOf s v))) :
    (∀ v A, FinPar s v (ψ.fin v) A → FinPar s v (ψ₀.fin v) A) ∧ ∀ t, Nonempty ((ψ.inf t).Equiv (ψ₀.inf t)) := by
  have K := AutomorphicRepComparison.automorphicHypotheses_of_assumption hG
  have AC := AutomorphicRepresentation.allChecksOf hG
  have hS := AutomorphicRepComparison.formalSumModelLifting_holds K a ε rec hL k F s
  have LP := LocalLanglandsCorrespondence.recs.locP (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
  obtain ⟨r', m', τ, e, hτc, hcons, τ', Lτ, hτs⟩ := key hG hL s P ψ hP.1
  subst e
  have hmσ : ∀ i, 0 < m i := fun i => (Lσ i).cusp.1
  have hmτ : ∀ j, 0 < m' j := fun j => (Lτ j).cusp.1
  have par₀ : FamPar s ψ₀ (sumParameterFamily fun i => famC (σ' i)) := (hS.2.2 _ ψ₀ r m σ σ' Lσ hψ₀.1).2
  have ae1 : ∀ᶠ v : Pl F in cofinite, ∑ i, (σ' i).par (ptOf s v) = ∑ j, (τ' j).par (ptOf s v) := by
    have hu : ∀ᶠ v : Pl F in cofinite, (∀ i, ((σ' i).loc (plE s v)).Sph) ∧ ∀ j, ((τ' j).loc (plE s v)).Sph :=
      (plE s).injective.tendsto_cofinite.eventually
        ((eventually_all.2 fun i => BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae (σ' i)).and (eventually_all.2 fun j => BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae (τ' j)))
    filter_upwards [hsup, hu] with v h1 h2
    obtain ⟨⟨A, hA⟩, -⟩ := (K.df.ex k F s v _).2 (ψ.fin v)
    have u1 : SymmetricPowerDeduction.Loc.Unr (∑ i, (σ' i).par (ptOf s v)) := AutomorphicComparison.unr_sum.2 fun i =>
      (LP.cas (ptOf s v) (Fin (m i)) ((σ' i).loc _) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good (σ' i) _)).1 (h2.1 i)
    have u2 : SymmetricPowerDeduction.Loc.Unr (∑ j, (τ' j).par (ptOf s v)) := AutomorphicComparison.unr_sum.2 fun j =>
      (LP.cas (ptOf s v) (Fin (m' j)) ((τ' j).loc _) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good (τ' j) _)).1 (h2.2 j)
    rw [← AutomorphicRepresentationsGL.Lc.sup_unr u1, ← AutomorphicRepresentationsGL.Lc.sup_unr u2, ← h1 A hA, hτs v A hA]
  have hAB : SphericalInducingData.isobaricSumOfCuspidal hmσ σ' = SphericalInducingData.isobaricSumOfCuspidal hmτ τ' := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds (AdmissibleField.prerequisites_holds hG).I k _ _ (by
    have h := eventually_cofinite_of_placeEquiv s (Q := fun u => ∑ i, (σ' i).par (WeilDeligneTheory.ptV k u) = ∑ j, (τ' j).par (WeilDeligneTheory.ptV k u)) ae1
    filter_upwards [h, eventually_all.2 fun i => BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae (σ' i), eventually_all.2 fun j => BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae (τ' j)]
      with u h0 h1 h2
    rw [SphericalInducingData.satake_isobaricSumOfCuspidal hG hmσ σ' u h1, SphericalInducingData.satake_isobaricSumOfCuspidal hG hmτ τ' u h2, h0])
  have hfam : (sumParameterFamily fun j => famC (τ' j)) = sumParameterFamily fun i => famC (σ' i) := (parameterFamily_sum_eq_of_isobaricSum_eq hmσ hmτ σ' τ' hAB).symm
  have hexτ : ∀ j, AutomorphicRepComparison.HasDeterminantExponent (τ' j) x := fun j => by
    have hmem : AutomorphicTensorProduct.cf (τ' j) (hmτ j) ∈ SphericalInducingData.isobaricSumOfCuspidal hmσ σ' := by
      rw [hAB]; unfold SphericalInducingData.isobaricSumOfCuspidal; exact Multiset.mem_map.2 ⟨j, by simp, rfl⟩
    unfold SphericalInducingData.isobaricSumOfCuspidal at hmem
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hmem
    exact centralExponent_of_cuspForm_eq (hmσ i) (hmτ j) hi (((Lσ i).expo x).1 (hψ₀.2 i))
  have hsum : AutomorphicRepComparison.IsSumOfCuspidalParameters (sumParameterFamily fun j => famC (τ' j)) (∑ j, m' j) {x} :=
    ⟨r', m', τ', fun _ => x, rfl, fun j => ⟨hmτ j, hexτ j, rfl⟩, rfl⟩
  obtain ⟨ψτ, hψτ⟩ := (hS.1 _ _ _ hsum).1
  choose φτ hφτ using fun j => (Lτ j).ex
  have hIsob : ψτ.IsIsobaricSum rec τ fun _ => x := by
    refine ⟨⟨φτ, fun j => ⟨hτc j, ((Lτ j).rc _).2 (hφτ j)⟩, fun v => ?_, fun t => ?_⟩, fun j => ((Lτ j).expo x).2 (hexτ j)⟩
    · have h := ((K.df.lc k F s v).1 (Fin r') m' (fun j => (φτ j).fin v) (fun _ => 0) (fun j => (τ' j).par (ptOf s v)) _
        (ψτ.fin v) fun j => (hφτ j).1 v).1
      simp only [SymmetricPowerDeduction.Loc.shift_zero] at h
      have h' := h (hψτ.1 v)
      simp only [Complex.ofReal_zero] at h'
      exact h'
    · exact ((K.di.lc k F s t).1 r' m' _ (fun j => (φτ j).inf t) (ψτ.inf t) (fun j => famC (τ' j))
        fun j => (hφτ j).2 t).1 (hψτ.2 t)
  have hPτ : P.Rec rec ψτ := AutomorphicRepresentation.rigidOf hG a ε rec hL F r' m' τ x ψτ P hIsob hcons
  obtain ⟨u1, u2⟩ := AC.2.1.2.1 a ε rec hL F _ P ψ ψτ hP hPτ
  rw [hfam] at hψτ
  refine ⟨fun v A hA => ?_, fun t => ?_⟩
  · have hA' : FinPar s v (ψτ.fin v) A := ((((K.df.ex k F s v _).2 (ψ.fin v)).2 A hA).2.2 _).2 (u1 v)
    have eA := (((K.df.ex k F s v _).2 (ψτ.fin v)).2 _ (hψτ.1 v)).2.1 A hA'
    rw [← eA]
    exact par₀.1 v
  · obtain ⟨E⟩ := u2 t
    have hb := ((K.di.ex k F t (t.comp s.toRingHom) _ _ (AutomorphicRepComparison.Iso.real_iff s t)).2 (ψτ.inf t) (hψτ.2 t)).1 (ψ₀.inf t)
    obtain ⟨E'⟩ := hb.1 (par₀.2 t)
    exact ⟨E.trans E'⟩
theorem _root_.FontaineMazurTheory.tensorRigid_of (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) {a ε rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (F : Type) [Field F] [NumberField F]
    (h : AutomorphicRepresentation.TensorAll F rec) : AutomorphicRepresentation.TensorRigid F rec := by
  intro n n' π π' φ φ' hc hc' hφ hφ' r m σ x ψ₀ hψ₀ htr
  have K := AutomorphicRepComparison.automorphicHypotheses_of_assumption hG
  have AC := AutomorphicRepresentation.allChecksOf hG
  obtain ⟨φ₁, φ₁', ψ, P, r1, r2, ten, hP⟩ := h n n' π π' hc hc'
  obtain ⟨k, hk, ⟨s⟩⟩ := AutomorphicRepComparison.models.1 F
  have hC := AutomorphicRepComparison.cuspidalModelLifting_holds K a ε rec hL k F s
  have hS := AutomorphicRepComparison.formalSumModelLifting_holds K a ε rec hL k F s
  obtain ⟨p1, L1⟩ := (hC n).1 π hc
  obtain ⟨p2, L2⟩ := (hC n').1 π' hc'
  have hσc : ∀ i, (σ i).Cuspidal := fun i => by
    obtain ⟨φs, hφs, -⟩ := hψ₀.1
    exact (hφs i).1
  choose σ' Lσ using fun i => (hC (m i)).1 (σ i) (hσc i)
  have par₀ : FamPar s ψ₀ (sumParameterFamily fun i => famC (σ' i)) := (hS.2.2 _ ψ₀ r m σ σ' Lσ hψ₀.1).2
  have f1 := (L1.rc φ₁).1 r1
  have f2 := (L2.rc φ₁').1 r2
  have g1 := (L1.rc φ).1 hφ
  have g2 := (L2.rc φ').1 hφ'
  have tenA : ∀ v A, FinPar s v (ψ.fin v) A → A = tenP (p1.par (ptOf s v)) (p2.par (ptOf s v)) := fun v A hA =>
    (((K.df.lc k F s v).2.1 _ _ _ _ _ _ _ _ _ (f1.1 v) (f2.1 v) hA).1).2 (ten.1 v)
  have hsup : ∀ᶠ v in cofinite, ∀ A, FinPar s v (ψ.fin v) A → sup A = sup (∑ i, (σ' i).par (ptOf s v)) := by
    filter_upwards [htr] with v hv A hA
    rw [tenA v A hA]
    exact ((((K.df.lc k F s v).2.1 _ _ _ _ _ _ _ _ _ (g1.1 v) (g2.1 v) (par₀.1 v)).2).2 hv).symm
  obtain ⟨sf, si⟩ := strong hG hL s P ψ ψ₀ hP σ x hψ₀ σ' Lσ hsup
  refine ⟨fun v => ?_, fun t => ?_⟩
  · obtain ⟨⟨A, hA⟩, -⟩ := (K.df.ex k F s v _).2 (ψ.fin v)
    exact (((K.df.lc k F s v).2.1 _ _ _ _ _ _ _ _ _ (g1.1 v) (g2.1 v) (sf v A hA)).1).1 (tenA v A hA)
  · obtain ⟨E⟩ := si t
    obtain ⟨T⟩ := ten.2 t
    obtain ⟨-, i1⟩ := AC.2.1.2.1 a ε rec hL F n π φ₁ φ r1 hφ
    obtain ⟨-, i2⟩ := AC.2.1.2.1 a ε rec hL F n' π' φ₁' φ' r2 hφ'
    obtain ⟨E1⟩ := i1 t
    obtain ⟨E2⟩ := i2 t
    exact ⟨E.symm.trans (T.trans (tprodCongr E1 E2))⟩

theorem _root_.FontaineMazurTheory.mainTensorRigid_of (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (h : AutomorphicRepresentation.TensorProductsAdmissible) : AutomorphicRepresentation.TensorRigidityAdmissible :=
  fun a ε rec hL F _ _ hF => FontaineMazurTheory.tensorRigid_of hG hL F (h.2 a ε rec hL F hF)
end TensorRigidity
end FontaineMazurTheory
