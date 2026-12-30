import Gln.Functoriality.TensorProducts.Statements.AssemblyDefs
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
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (rt)
open CyclicBaseChange.C (CriticalStripHolomorphy)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsRep IsSubquotientLocalComponent SubquotientReceivesModule HasSubquotientSatakeParameter StdAt AtI famC InIndI HasDeterminantExponent MatchI ExtendsToCompletion FamPar tw)
open ArchimedeanWeilGroup (IsStandardRealParameter IsStandardComplexParameter RealParameter₃ ComplexParameter₄)
open AdmissibleField.In (atEm cjC)
namespace T3
section
variable {k : Fld} [NumberField k]
theorem off_iso {N : ℕ} {S : Finset (AutomorphicTensorProduct.Pl k)} {ψ : TotallyRealAndCMFunctoriality.Fam k} {V₀ V₁ W V : Submodule ℂ (Fa k N)} (hI : IsIrreducibleAdelicSubquotient V₀ V₁)
    (i : AutomorphicRepComparison.IsAdelicSubquotientIso V₀ V₁ W V) (h : HasOff S V₀ V₁ ψ) : HasOff S W V ψ :=
  ⟨fun v hv => by
    obtain ⟨ρ, g, l, e⟩ := h.1 v hv
    exact ⟨ρ, g, (AutomorphicRepComparison.isoP k N _ _ _ _ hI i).1 v _ _ l, e⟩, fun w => (AutomorphicRepComparison.isoP k N _ _ _ _ hI i).2 w _ _ (h.2 w)⟩
theorem cons_of {N : ℕ} {S : Finset (AutomorphicTensorProduct.Pl k)} {ψ : TotallyRealAndCMFunctoriality.Fam k} {W V : Submodule ℂ (Fa k N)} (r : IsRep W V) (h : HasOff S W V ψ) :
    ∃ (r : ℕ) (m : Fin r → ℕ) (σ : ∀ i, Cusp k (Fin (m i))) (V₀ V₁ : Submodule ℂ (Fa k (∑ i, m i))),
      N = ∑ i, m i ∧ (∀ i, 0 < m i) ∧ IsIrreducibleAdelicSubquotient V₀ V₁ ∧ (∀ f ∈ V₁, InIndI σ f) ∧ HasOff S V₀ V₁ ψ := by
  obtain ⟨r', m, e, σ, V₀, V₁, hm, hI, hf, -, i2⟩ := AutomorphicRepComparison.V.convI k N W V r
  subst e
  exact ⟨r', m, σ, V₀, V₁, rfl, hm, hI, hf, off_iso r.1 i2 h⟩
theorem rep_of {N : ℕ} {ψ : TotallyRealAndCMFunctoriality.Fam k} (h : Cons N ψ) : ∃ W V : Submodule ℂ (Fa k N), IsRep W V ∧ HasOff ∅ W V ψ := by
  obtain ⟨r, m, σ, V₀, V₁, rfl, hm, hI, hf, h⟩ := h
  obtain ⟨W, V, hR, i⟩ := (IsobaricSumTheory.a2I k r m σ hm).1 V₀ V₁ hI hf
  exact ⟨W, V, hR, off_iso hI i h⟩
theorem isTen (φ φ' : TotallyRealAndCMFunctoriality.Fam k) : AdmissibleField.In.IsTensorFamily₂ φ φ' (tensorFamily₄ φ φ') := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
end
theorem card_R {n : ℕ} {R : Set (GL (Fin n) ℝ → ℂ) → Prop} {φ : RealParameter₃} (h : IsStandardRealParameter R φ) : (restrictRealParameterToComplex φ).card = n := by
  obtain ⟨β, a, -, h, -, rfl, -⟩ := h
  rw [restrictRealParameterToComplex, Multiset.card_bind, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
  conv_rhs => rw [← Fintype.card_fin n, ← Fintype.card_congr (Equiv.sigmaFiberEquiv β.blk), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i, Function.comp, Function.comp]
  rcases a i with ⟨c | c, x⟩ <;> rfl
theorem card_C {n : ℕ} {R : Set (GL (Fin n) ℂ → ℂ) → Prop} {φ : ComplexParameter₄} (h : IsStandardComplexParameter R φ) : φ.card = n := by
  obtain ⟨a, -, rfl, -⟩ := h
  simp
theorem card_at {k : Fld} [NumberField k] {N : ℕ} {S} {W V : Submodule ℂ (Fa k N)} {ψ : TotallyRealAndCMFunctoriality.Fam k} (h : HasOff S W V ψ)
    (t : k →+* ℂ) : (atEm ψ t).card = N := by
  unfold atEm
  split_ifs with h1 h2
  · exact card_R ((h.2 _).1 h1)
  · exact card_C ((h.2 _).2 _)
  · rw [cjC, Multiset.card_map]; exact card_C ((h.2 _).2 _)
theorem cast_rec {rec : LocalCorrespondence.Rec} {F : Type} [Field F] [NumberField F] {N M : ℕ} (e : N = M) (P : AutomorphicRepresentation.Rep F M) (ψ : AutomorphicRepresentation.Fam F N)
    (h : P.Rec rec (e ▸ ψ)) : ∃ P' : AutomorphicRepresentation.Rep F N, P'.Rec rec ψ := by
  subst e; exact ⟨P, h⟩
end T3
open T3
theorem asCore : AsCore := by
  intro hG hA hJ hB hN hE hM hS hU k _ hk hZ n n' π π' hn hn' uπ uπ'
  have sch := ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG
  have h4 : 2 * 2 ≤ n * n' := Nat.mul_le_mul hn hn'
  obtain ⟨N, eN⟩ : ∃ N, n * n' = N + 1 := ⟨n * n' - 1, by omega⟩
  have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨α, hα⟩ := RankinSelbergTheory.C4.ae_hecke π
  obtain ⟨α', hα'⟩ := RankinSelbergTheory.C4.ae_hecke π'
  obtain ⟨u, h1, h2⟩ := (hα.and hα').exists
  obtain ⟨t, d, ω, e, l, kk, c, uh, hv, bd, par, ord, hre, hco, hω, hnice⟩ :=
    hN hG hB k hk hZ n n' N π π' _ u hn hn' eN uπ uπ' (isTen _ _) h1.1 h2.1
  obtain ⟨P, Q, 𝒲, J, hP, hQ, fam, jm, aT⟩ := hJ k N e l kk c ω (by omega) uh bd par ord hω
  obtain ⟨x₀, nice⟩ := hnice 𝒲 aT
  obtain ⟨lf, T, hT⟩ := hA sch (ModusPonensForm.tensorProduct_hypotheses_of hG) k N
    ⟨{u}, t, d, ω, 𝒲, x₀, by omega, Finset.singleton_nonempty u, uh, fun v h => (hv v h).1, fam, nice⟩
  obtain ⟨W, V, rep, off⟩ := hE sch k (N + 1) {u} d 𝒲 T P Q J (tensorFamily₄ (famC π) (famC π')) (by omega) lf hT jm
    (fun w => by rw [hre w]; exact hP w) (fun w => by rw [hco w]; exact hQ w) fun v h => (hv v h).2
  obtain ⟨r, m, σ, V₀, V₁, em, hm, hI, hf, off⟩ := cons_of rep off
  obtain ⟨sp, eu⟩ := hS hG k hk n n' r m π π' σ u V₀ V₁ (by omega) (by omega) hm uπ uπ' h1.1 h2.1 hI hf off
  obtain ⟨U₀, U₁, hI', hf', sat, pf, pi⟩ := hM k r m hm σ u V₀ V₁ sp hI hf
  refine ⟨r, m, σ, U₀, U₁, eN.trans em, hm, hI', hf', fun v _ => ?_, fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
  · by_cases hv : v = u
    · subst hv
      obtain ⟨ρ, g, lo, e⟩ := hU hG k r m σ v U₀ U₁ (fun i => ⟨hm i, sp i⟩) hI' hf' sat
      exact ⟨ρ, g, lo, e.trans eu⟩
    · obtain ⟨ρ, g, lo, e⟩ := off.1 v (by simpa using hv)
      exact ⟨ρ, g, pf v hv ρ g lo, e⟩
  · obtain ⟨β, a, ε, a1, a2, a3, a4⟩ := (off.2 w).1 hw
    exact ⟨β, a, ε, a1, a2, a3, pi.1 ⟨w, hw⟩ _ (AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span β a ε ▸ AutomorphicRepresentationsGL.Loc.isLieKModule_span_standard) a4⟩
  · obtain ⟨a, a2, a3, a4⟩ := (off.2 w).2 hw
    exact ⟨a, a2, a3, pi.2 ⟨w, hw⟩ _ AutomorphicRepresentationsGL.Loc.isGK_span_prin a4⟩
theorem asTop : AsTop := by
  intro hG hT hR hP a ε rec hL k _ F _ _ σ hF hC n n' π π' hc hc'
  have K := AutomorphicRepComparison.automorphicHypotheses_of_assumption hG
  by_cases small : n ≤ 6 ∨ n' ≤ 6
  · obtain ⟨-, -, M⟩ := AutomorphicRepresentation.mainOf hG
    obtain ⟨wd, -, cl, -⟩ := M a ε rec hL
    obtain ⟨x, hx⟩ := (wd F n π hc).1
    obtain ⟨x', hx'⟩ := (wd F n' π' hc').1
    obtain ⟨φ, φ', ψ, r1, r2, -, -, -, h⟩ := (cl F hF).1 n n' π π' x x' hc hc' hx hx'
    obtain ⟨t, r, m, s, y, e, P, -, -, -, -, hp⟩ := h (small.imp_right .inl)
    obtain ⟨P', hp'⟩ := cast_rec e P ψ hp
    exact ⟨φ, φ', ψ, P', r1, r2, t, hp'⟩
  obtain ⟨π₁, L⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds K a ε rec hL k F σ n).1 π hc
  obtain ⟨π₂, L'⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds K a ε rec hL k F σ n').1 π' hc'
  obtain ⟨φ, hφ⟩ := L.ex
  obtain ⟨φ', hφ'⟩ := L'.ex
  obtain ⟨t1, t2, t3⟩ := hT hG k
  obtain ⟨x, ρ₁, u₁, e₁⟩ := t2 n π₁ hc.1
  obtain ⟨x', ρ₂, u₂, e₂⟩ := t2 n' π₂ hc'.1
  have c0 := t1 _ _ (x + x') (hC n n' ρ₁ ρ₂ (by omega) (by omega) u₁ u₂)
  rw [← t3, ← e₁, ← e₂] at c0
  obtain ⟨W, V, rep, off⟩ := rep_of c0
  obtain ⟨pf, re, co, mt, st⟩ := hP k F σ _ W V _ off
  have rep' := hR k F σ _ W V rep
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F (n * n')
  have H2 := K.e2 K.e0 F _ e he
  obtain ⟨P, hW, hV⟩ := AutomorphicRepComparison.Up.rep_of (fun φ => (K.e1 K.e0 F _ e he φ).2.1) (H2.2 _ _).2.1 rep'
  have HP := (H2.2 _ _).2.2 P hW hV
  obtain ⟨hg1, -, hg3⟩ := K.gm
  have fi : ∀ v, ∃ t : LocalCorrespondence.Irr (LocalCorrespondence.lf v) (n * n'), P.Loc v t.π ∧
      WeilDeligneDictionary.FinPar σ v (rec _ _ t) ((tensorFamily₄ (famC π₁) (famC π₂)).fin (plE σ v)) := fun v => by
    obtain ⟨⟨c, hc⟩, hr⟩ := hg1 a ε rec hL k F σ v
    obtain ⟨ρ, g, l, e⟩ := pf v c hc
    obtain ⟨t, rfl⟩ := (hg3 (LocalCorrespondence.lf v) (n * n')).1 ρ g
    exact ⟨t, (HP.1 v _ _).2 l, e ▸ hr c _ t hc⟩
  choose t t1 t2 using fi
  have ii : ∀ τ : F →+* ℂ, ∃ b : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin (n * n') → ℂ),
      AutomorphicRepComparison.InfPar (τ.comp σ.toRingHom) b (tensorFamily₄ (famC π₁) (famC π₂)) := fun τ =>
    (K.di.ex k F τ _ _ _ (AutomorphicRepComparison.Iso.real_iff σ τ)).1 (card_at off _)
  choose b hb using ii
  refine ⟨φ, φ', ⟨fun v => rec _ _ (t v), b⟩, P, (L.rc φ).2 hφ, (L'.rc φ').2 hφ', ⟨fun v => ?_, fun τ => ?_⟩, fun v => ?_, fun τ => ?_⟩
  · exact ((K.df.lc k F σ v).2.1 _ _ _ _ _ _ _ _ _ (hφ.1 v) (hφ'.1 v) (t2 v)).1.1 rfl
  · exact (K.di.lc k F σ τ).2.1 _ _ _ _ _ _ _ _ _ (hφ.2 τ) (hφ'.2 τ) (hb τ) (isTen _ _)
  · exact ⟨t v, t1 v, ((((K.df.ex k F σ v _).2 _).2 _ (t2 v)).2.2 _).1 (t2 v)⟩
  · exact K.di.std K.e0 K.e2 k F σ _ e P _ _ _ _ _ τ (b τ) he hW hV mt (hb τ) (st _)
structure Blocks : Prop where
  aut : StandardModuleConverseTheorem
  jac : JacquetMapOnStandardModule
  blk : BlkEx
  nice : TensorDatumIsNice
  exa : ExactU
  sphericalReplacement : SphericalComponentReplacement
  sph : InducingDataSpherical
  unr : SphericalConstituentParameter
  tw : TwistCompatibility
  trR : TrRep
  trP : TrPar
theorem tensorAll (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (B : Blocks) {a ε rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (F : Type) [Field F] [NumberField F] (hF : SolubleTowers.Admissible F)
    (hZ : ∀ (k : Fld) [NumberField k], (k ≃+* F) → CriticalStripHolomorphy k) : AutomorphicRepresentation.TensorAll F rec := by
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  exact asTop hG B.tw B.trR B.trP a ε rec hL k F σ hF
    (asCore hG B.aut B.jac B.blk B.nice B.exa B.sphericalReplacement B.sph B.unr k (AutomorphicRepComparison.models.2.2.1 k F σ hF) (hZ k σ))
end FontaineMazurTheory
