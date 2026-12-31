import Gln.Functoriality.SmallRank.LFunctions.ExteriorSquare.LittlewoodIdentity
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement02
import Gln.Functoriality.SmallRank.LFunctions.Asai.Main
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Gln.Functoriality.SmallRank.LFunctions.Asai.HeckeCharacterExtension
import Gln.Functoriality.SmallRank.LFunctions.Asai.SymmetricSquareMultisets
import Gln.Functoriality.SmallRank.LFunctions.Asai.OrderCaseAnalysis
import Gln.Functoriality.SmallRank.LFunctions.Asai.PoleTransport
import Gln.Functoriality.SmallRank.Statements.Ramanujan.AsaiPoles
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.CuspFormStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.A.AsaiPoleTheorem
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem eventually_under_of_eventually₂ {h : k ≤ k'} {p : AutomorphicTensorProduct.Pl k → Prop} (hp : ∀ᶠ v in cofinite, p v) : ∀ᶠ w in cofinite, p (und h w) := by
  refine Filter.eventually_cofinite.2 (((Filter.eventually_cofinite.1 hp).toFinset.biUnion (BaseChangeAndInduction.ov h)).finite_toSet.subset fun w hw => ?_)
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨und h w, (Set.Finite.mem_toFinset _).2 hw, AutomorphicTensorProduct.mem_placesOver₅.2 rfl⟩)
theorem key {s : G} {σ : k' ≃+* k'} {η : Hecke k} (hG : CyclicBaseChange.A.FlickerIntegralContinuation) (hD : CyclicBaseChange.A.Dist) (C : CycExt k k' 2 s σ η) (hT : IsTotallyComplex k)
    (r : ℕ) (π : Cusp k' (Fin r)) (hr : 0 < r) (z : ℂ) (zr : z.re = 0) (zc : Cen π.1 z) :
    ∃ (t : ℝ) (S : Finset (AutomorphicTensorProduct.Pl k)), ∀ S' ⊇ S, ∃ (f : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ f ∧
      (∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v : {v // v ∉ S'} =>
        ((CMBaseChange.asaiEulerPolynomial (BaseChangeAndInduction.ov C.le v.1) fun w => AutomorphicTensorProduct.sat (π.loc w)).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) a ∧ f s = (s - 1 - t * Complex.I) * a) ∧
      (f (1 + t * Complex.I) ≠ 0 → ∀ᶠ w in cofinite, CMBaseChange.tau σ w ≠ w →
        AutomorphicTensorProduct.sat (π.loc (CMBaseChange.tau σ w)) = (AutomorphicTensorProduct.sat (π.loc w)).map fun a => (SymplecticTransfer.qv w : ℂ) ^ (t * Complex.I) * a⁻¹) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  let _ := (incl C.le).toAlgebra
  obtain ⟨E⟩ := CMBaseChange.embEx k k' hT (AutomorphicTensorProduct.finrank_cyc C Nat.prime_two)
  obtain ⟨S, α, h, H⟩ := partialL_continuation_period_of_ne_zero E hG CMBaseChange.cmp CMBaseChange.conj (CMBaseChange.locU CMBaseChange.lit) (CMBaseChange.asaiLocalIntegralAnyPlace_holds CMBaseChange.cmp) (RankinSelbergTheory.ArchimedeanIwasawa.arch CMBaseChange.cmp) zr zc
  have N0 : (RankinSelbergTheory.nd k (Fin (n + 1)) : ℂ) ≠ 0 := by exact_mod_cast (RankinSelbergTheory.archimedeanDimension_pos (K := k) (ι := Fin (n + 1))).ne'
  have ht : ((-z.im / RankinSelbergTheory.nd k (Fin (n + 1)) : ℝ) : ℂ) * Complex.I = -(z / RankinSelbergTheory.nd k (Fin (n + 1))) := by
    have e : z = z.im * Complex.I := by apply Complex.ext <;> simp [zr]
    push_cast
    nth_rw 2 [e]
    field_simp
  refine ⟨-z.im / RankinSelbergTheory.nd k (Fin (n + 1)), S, fun S' sub => ?_⟩
  obtain ⟨f, x, d, p, per⟩ := H S' sub
  refine ⟨f, x, d, fun s hs => ?_, fun hf => ?_⟩
  · have e : ∀ v : {v // v ∉ S'}, (CMBaseChange.asaiEulerPolynomial (BaseChangeAndInduction.ov C.le v.1) fun w => AutomorphicTensorProduct.sat (π.loc w)) = CMBaseChange.asaiEulerPolynomial (placesOver₃ k' v.1) fun w => ms (α w) :=
      fun v => CMBaseChange.AsaiHolomorphy.asaiEulerPolynomial_congr (O := placesOver₃ k' v.1) fun w hw => AutomorphicTensorProduct.sat_of_hecke (h v.1 (fun z => v.2 (sub z)) w hw)
    simp only [e]
    obtain ⟨a, pa, fa⟩ := p s hs
    exact ⟨a, pa, by rw [fa, ht]; ring⟩
  · have P := per (by rw [ht] at hf; rwa [sub_eq_add_neg])
    have Dd := hD k k' E (n + 1) π z n.succ_pos zr zc P
    filter_upwards [eventually_under_of_eventually₂ (h := C.le) ((CMBaseChange.eventually_goodPlace_quadratic AutomorphicTensorProduct.fl.1 C).and (E.ae.and (Dd.and S.eventually_cofinite_notMem)))]
      with w ⟨g, sp, dd, ns⟩ tw
    have mw : w ∈ placesOver₃ k' (und C.le w) := AutomorphicTensorProduct.mem_placesOver₅.2 rfl
    have sat_eq : ∀ w' ∈ placesOver₃ k' (und C.le w), AutomorphicTensorProduct.sat (π.loc w') = ms (α w') := fun w' hw' => AutomorphicTensorProduct.sat_of_hecke (h _ ns w' hw')
    rcases g with ⟨w₁, w₂, ne, e, f1, f2, t1, t2⟩ | ⟨u, e, f, t⟩
    · have e' : placesOver₃ k' (und C.le w) = {w₁, w₂} := e
      have mt : CMBaseChange.tau σ w ∈ placesOver₃ k' (und C.le w) := by
        have m := mw
        rw [e', Finset.mem_insert, Finset.mem_singleton] at m
        rw [e']
        rcases m with m | m <;> simp [m, t1, t2]
      have spl : CMBaseChange.Spl k' (und C.le w) := sp.resolve_right fun i => by
        have := i.1
        rw [e', Finset.card_pair ne] at this
        omega
      have q := dd spl w mw _ mt (Ne.symm tw) _ _ (h _ ns w mw) (h _ ns _ mt)
      rw [sat_eq w mw, sat_eq _ mt, q, (spl.2 ⟨w, mw⟩).1, ht]
    · exact absurd (by
        have e' : placesOver₃ k' (und C.le w) = {u} := e
        have m := mw
        rw [e', Finset.mem_singleton] at m
        rw [m, t]) tw
end CyclicBaseChange.A.AsaiPoleTheorem
namespace CyclicBaseChange.A
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
theorem asP (hG : FlickerIntegralContinuation) (hD : Dist) : FlickerIntegralPole := by
  intro k k' _ _ s σ η C hT ρ u
  obtain ⟨z, zr, zc⟩ := u
  obtain ⟨t, S, H⟩ := AsaiPoleTheorem.key hG hD C hT ρ.rk ρ.f ρ.2 z zr zc
  refine ⟨t, S, fun S' sub => ?_⟩
  obtain ⟨f, x, d, p, q⟩ := H S' sub
  refine ⟨f, x, d, fun s hs => ?_, fun hf => ?_⟩
  · simp only [AutomorphicRepresentationsGL.evq, CMBaseChange.asaiEulerFactor_eq_asaiEulerPolynomial, funext (BaseChangeAndInduction.QuadraticCharacterInduction.satake_isobaric_singleton₃ ρ)]
    exact p s hs
  · have := q hf
    simpa only [IsConjugateSelfDualTwist₂, funext (BaseChangeAndInduction.QuadraticCharacterInduction.satake_isobaric_singleton₃ ρ), one_pow, one_mul, Multiset.map_id'] using this
end CyclicBaseChange.A
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
namespace AsaiPoleEmbedding
def QuadraticAdeleEmbeddingExists : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
  Module.finrank K L = 2 → Nonempty (CMBaseChange.Emb K L)
def AsaiPoleAnyBase : Prop := Quad fun k k' _ _ _ σ _ C => ∀ ρ : CF k', ρ.f.Unitary → ∃ (t : ℝ) (S : Finset (AutomorphicTensorProduct.Pl k)), ∀ S' ⊇ S,
  ∃ (f : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ f ∧ (∀ z : ℂ, x₀ < z.re → ∃ a,
    HasProd (fun v : {v // v ∉ S'} => (evq v.1 (CMBaseChange.asE C.le {ρ} v.1) z)⁻¹) a ∧ f z = (z - 1 - t * Complex.I) * a) ∧
    (f (1 + t * Complex.I) ≠ 0 → IsConjugateSelfDualTwist₂ (fun w => CMBaseChange.tau σ w ≠ w) C.le σ ρ (fun _ => 1) t)
def UnramifiedHeckeExtensionAnyBase : Prop := Quad fun k k' _ _ _ _ _ C => ∀ χ : Hecke k, UH χ → ∃ χ' : Hecke k', UH χ' ∧
  ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx χ' w = cx χ v
def SplitStrongMultiplicityOneAnyBase : Prop := Quad fun k k' _ _ _ σ _ _ => ∀ a b : CF k', a.f.Unitary → b.f.Unitary →
  (∀ᶠ w in cofinite, CMBaseChange.tau σ w ≠ w → satI {a} w = satI {b} w) → a = b
def TwistedAsaiOrdersAnyBase : Prop := Quad fun k k' _ _ _ σ η C => ∀ (ρ : CF k') (χ : Hecke k), ρ.f.Unitary → UH χ →
  ∃ S : Finset (AutomorphicTensorProduct.Pl k), ∀ S' ⊇ S,
    ((∀ t, ¬ IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ ρ (cx χ) t) → AsL C.le ρ (cx χ) S' 1 ∧ AsL C.le ρ (fun v => cx χ v * cx η v) S' 1) ∧
    ∀ t : ℝ, IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ ρ (cx χ) t →
      (AsL C.le ρ (cx χ) S' (fun s => s - 1 - t * Complex.I) ∧ AsL C.le ρ (fun v => cx χ v * cx η v) S' 1) ∨
      (AsL C.le ρ (cx χ) S' 1 ∧ AsL C.le ρ (fun v => cx χ v * cx η v) S' fun s => s - 1 - t * Complex.I)
def QuadraticModelAnyBase : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (σ : K ≃ₐ[F] K), Module.finrank F K = 2 → σ ≠ 1 → ∃ (k k' : Fld) (_ : NumberField k) (_ : NumberField k') (s : _) (σ' : k' ≃+* k')
    (η : Hecke k) (C : CycExt k k' 2 s σ' η) (e : k ≃+* F) (e' : k' ≃+* K),
    (∀ x, e' (incl C.le x) = algebraMap F K (e x)) ∧ ∀ x, e' (σ' x) = σ (e' x)
section
open AsaiPoleTheorem
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem key {s : G} {σ : k' ≃+* k'} {η : Hecke k} (hG : CyclicBaseChange.A.FlickerIntegralContinuation) (hD : CyclicBaseChange.A.Dist) (C : CycExt k k' 2 s σ η) (hE : QuadraticAdeleEmbeddingExists)
    (r : ℕ) (π : Cusp k' (Fin r)) (hr : 0 < r) (z : ℂ) (zr : z.re = 0) (zc : Cen π.1 z) :
    ∃ (t : ℝ) (S : Finset (AutomorphicTensorProduct.Pl k)), ∀ S' ⊇ S, ∃ (f : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ f ∧
      (∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v : {v // v ∉ S'} =>
        ((CMBaseChange.asaiEulerPolynomial (BaseChangeAndInduction.ov C.le v.1) fun w => AutomorphicTensorProduct.sat (π.loc w)).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) a ∧ f s = (s - 1 - t * Complex.I) * a) ∧
      (f (1 + t * Complex.I) ≠ 0 → ∀ᶠ w in cofinite, CMBaseChange.tau σ w ≠ w →
        AutomorphicTensorProduct.sat (π.loc (CMBaseChange.tau σ w)) = (AutomorphicTensorProduct.sat (π.loc w)).map fun a => (SymplecticTransfer.qv w : ℂ) ^ (t * Complex.I) * a⁻¹) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  let _ := (incl C.le).toAlgebra
  obtain ⟨E⟩ := hE k k' (AutomorphicTensorProduct.finrank_cyc C Nat.prime_two)
  obtain ⟨S, α, h, H⟩ := partialL_continuation_period_of_ne_zero E hG CMBaseChange.cmp CMBaseChange.conj (CMBaseChange.locU CMBaseChange.lit) (CMBaseChange.asaiLocalIntegralAnyPlace_holds CMBaseChange.cmp) (RankinSelbergTheory.ArchimedeanIwasawa.arch CMBaseChange.cmp) zr zc
  have N0 : (RankinSelbergTheory.nd k (Fin (n + 1)) : ℂ) ≠ 0 := by exact_mod_cast (RankinSelbergTheory.archimedeanDimension_pos (K := k) (ι := Fin (n + 1))).ne'
  have ht : ((-z.im / RankinSelbergTheory.nd k (Fin (n + 1)) : ℝ) : ℂ) * Complex.I = -(z / RankinSelbergTheory.nd k (Fin (n + 1))) := by
    have e : z = z.im * Complex.I := by apply Complex.ext <;> simp [zr]
    push_cast
    nth_rw 2 [e]
    field_simp
  refine ⟨-z.im / RankinSelbergTheory.nd k (Fin (n + 1)), S, fun S' sub => ?_⟩
  obtain ⟨f, x, d, p, per⟩ := H S' sub
  refine ⟨f, x, d, fun s hs => ?_, fun hf => ?_⟩
  · have e : ∀ v : {v // v ∉ S'}, (CMBaseChange.asaiEulerPolynomial (BaseChangeAndInduction.ov C.le v.1) fun w => AutomorphicTensorProduct.sat (π.loc w)) = CMBaseChange.asaiEulerPolynomial (placesOver₃ k' v.1) fun w => ms (α w) :=
      fun v => CMBaseChange.AsaiHolomorphy.asaiEulerPolynomial_congr (O := placesOver₃ k' v.1) fun w hw => AutomorphicTensorProduct.sat_of_hecke (h v.1 (fun z => v.2 (sub z)) w hw)
    simp only [e]
    obtain ⟨a, pa, fa⟩ := p s hs
    exact ⟨a, pa, by rw [fa, ht]; ring⟩
  · have P := per (by rw [ht] at hf; rwa [sub_eq_add_neg])
    have Dd := hD k k' E (n + 1) π z n.succ_pos zr zc P
    filter_upwards [eventually_under_of_eventually₂ (h := C.le) ((CMBaseChange.eventually_goodPlace_quadratic AutomorphicTensorProduct.fl.1 C).and (E.ae.and (Dd.and S.eventually_cofinite_notMem)))]
      with w ⟨g, sp, dd, ns⟩ tw
    have mw : w ∈ placesOver₃ k' (und C.le w) := AutomorphicTensorProduct.mem_placesOver₅.2 rfl
    have sat_eq : ∀ w' ∈ placesOver₃ k' (und C.le w), AutomorphicTensorProduct.sat (π.loc w') = ms (α w') := fun w' hw' => AutomorphicTensorProduct.sat_of_hecke (h _ ns w' hw')
    rcases g with ⟨w₁, w₂, ne, e, f1, f2, t1, t2⟩ | ⟨u, e, f, t⟩
    · have e' : placesOver₃ k' (und C.le w) = {w₁, w₂} := e
      have mt : CMBaseChange.tau σ w ∈ placesOver₃ k' (und C.le w) := by
        have m := mw
        rw [e', Finset.mem_insert, Finset.mem_singleton] at m
        rw [e']
        rcases m with m | m <;> simp [m, t1, t2]
      have spl : CMBaseChange.Spl k' (und C.le w) := sp.resolve_right fun i => by
        have := i.1
        rw [e', Finset.card_pair ne] at this
        omega
      have q := dd spl w mw _ mt (Ne.symm tw) _ _ (h _ ns w mw) (h _ ns _ mt)
      rw [sat_eq w mw, sat_eq _ mt, q, (spl.2 ⟨w, mw⟩).1, ht]
    · exact absurd (by
        have e' : placesOver₃ k' (und C.le w) = {u} := e
        have m := mw
        rw [e', Finset.mem_singleton] at m
        rw [m, t]) tw
theorem asaiPoleAnyBase_of_flicker_distinction (hE : QuadraticAdeleEmbeddingExists) (hG : FlickerIntegralContinuation) (hD : Dist) : AsaiPoleAnyBase := by
  intro k k' _ _ s σ η C ρ u
  obtain ⟨z, zr, zc⟩ := u
  obtain ⟨t, S, H⟩ := key hG hD C hE ρ.rk ρ.f ρ.2 z zr zc
  refine ⟨t, S, fun S' sub => ?_⟩
  obtain ⟨f, x, d, p, q⟩ := H S' sub
  refine ⟨f, x, d, fun s hs => ?_, fun hf => ?_⟩
  · simp only [AutomorphicRepresentationsGL.evq, CMBaseChange.asaiEulerFactor_eq_asaiEulerPolynomial, funext (BaseChangeAndInduction.QuadraticCharacterInduction.satake_isobaric_singleton₃ ρ)]
    exact p s hs
  · have := q hf
    simpa only [IsConjugateSelfDualTwist₂, funext (BaseChangeAndInduction.QuadraticCharacterInduction.satake_isobaric_singleton₃ ρ), one_pow, one_mul, Multiset.map_id'] using this
end
theorem splitStrongMultiplicityOneAnyBase_of (h : SolubleTowers.SplitC) : SplitStrongMultiplicityOneAnyBase := fun k k' _ _ s σ η C a b ua ub H =>
  Multiset.singleton_inj.1 (h k k' 2 s σ η C Nat.prime_two {a} {b}
    (H.mono fun w hw hs => hw (CMBaseChange.tau_ne C _ hs w (BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.2 rfl))))
theorem unramifiedHeckeExtensionAnyBase_of (hE : QuadraticAdeleEmbeddingExists) (h : SolubleTowers.IdeleClassUnitaryCharacterExtension) : UnramifiedHeckeExtensionAnyBase := by
  intro k k' _ _ s σ η C χ hU
  let _ := (incl C.le).toAlgebra
  obtain ⟨E⟩ := hE k k' (AutomorphicTensorProduct.finrank_cyc C Nat.prime_two)
  obtain ⟨χ', u, e⟩ := HeckeCharacterExtension.main E χ hU fun H μ a b c d => h k' H μ a b c d
  refine ⟨χ', u, ?_⟩
  filter_upwards [E.ae, CMBaseChange.AsaiHolomorphy.eventually_forall_placesOver (LocalCoefficients.BaseChangeRankOne.unr_ae χ')] with v hv hu
  exact HeckeCharacterExtension.prod_loc_unif_over_eq_loc_unif E e hv hu
open FieldModels in
theorem quadraticModelAnyBase_holds : QuadraticModelAnyBase := fun F K _ _ _ _ _ σ h2 hσ => by
  obtain ⟨k, k', n1, n2, e, e', le, he, hi⟩ := exQ (F := F) (K := K) h2
  have : FiniteDimensional F K := Module.finite_of_finrank_pos (by omega)
  have nm : GalOver k k' := ⟨le, fun g hg h hh => by
    have N : ((Gal k').subgroupOf (Gal k)).Normal := Subgroup.normal_of_index_eq_two hi
    have := N.conj_mem ⟨h, Gal_anti le hh⟩ (Subgroup.mem_subgroupOf.2 hh) ⟨g, hg⟩
    exact Subgroup.mem_subgroupOf.1 this⟩
  obtain ⟨s, σ', η, C⟩ := CMBaseChange.cyc_of le Nat.prime_two nm hi
  have fix : ∀ x : k, σ' (incl le x) = incl le x := fun x =>
    Subtype.ext ((C.res _).trans (mem_Gal.1 C.mem x x.2))
  let τ : K ≃ₐ[F] K := AlgEquiv.ofRingEquiv (f := (e'.symm.trans σ').trans e') fun x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [← he y]
    simp [fix]
  have ht : ∀ x, τ x = e' (σ' (e'.symm x)) := fun x => rfl
  have hτ : τ ≠ 1 := fun c => by
    obtain ⟨ξ, h1, h3⟩ := C.hom
    have f : ∀ a : k', σ' a = a := fun a => e'.injective (by
      have := ht (e' a)
      rw [c] at this
      simpa using this.symm)
    have m : s ∈ Gal k' := mem_Gal.2 fun x hx => by
      rw [← C.res ⟨x, hx⟩, f]
    have := (h1 ⟨s, C.mem⟩).2 m
    rw [h3] at this
    exact absurd this (by decide)
  have eq := aut_eq h2 τ σ hτ hσ
  refine ⟨k, k', n1, n2, s, σ', η, C, e, e', he, fun x => ?_⟩
  rw [← eq, ht]
  simp
end AsaiPoleEmbedding
end CyclicBaseChange.A
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
namespace AsaiPoleEmbedding
open AsaiOrderAnalysis
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem E_du' (I : In) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (hS : SplitStrongMultiplicityOneAnyBase) (ρ₁ : CF k') (u : ρ₁.f.Unitary) (t : ℝ)
    (h : E (fun w => CMBaseChange.tau σ w ≠ w) σ ρ₁ t) : RankinSelbergTheory.Du ρ₁.f (ρ₁.f.cj σ) t := by
  have key := hS k k' s σ η C (cf ((ρ₁.f.cj σ).twAbs ((t : ℂ) * Complex.I)) ρ₁.2) (cf ρ₁.f.dual ρ₁.2)
    ((AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary u σ).abs t) u.dual (by
      unfold E at h
      filter_upwards [sides I hPl C ρ₁ u t, h] with w a b n
      rw [isobaricSatake_singleton₄, isobaricSatake_singleton₄]
      exact a.1.trans ((b n).trans a.2.symm))
  have e1 := congrArg Subtype.val key
  exact ⟨rfl, eq_of_heq (Sigma.mk.inj e1).2⟩
theorem fin' (I : In) (hPl : AutomorphicTensorProduct.Places) {s} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' 2 s σ η) (hS : SplitStrongMultiplicityOneAnyBase)
    (ρ : CF k') (g g₂ : Hecke k') (u₁ : (CuspFormTwist ρ g).f.Unitary) (c : AutomorphicTensorProduct.Pl k → ℂ)
    (hg : ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx g w = c v) (hg₂ : ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx g₂ w = c v * cx η v)
    (S' : Finset (AutomorphicTensorProduct.Pl k)) {t₁ t₂ x₁ x₂ : ℝ} {f₁ f₂ : ℂ → ℂ} (d₁ : Differentiable ℂ f₁) (d₂ : Differentiable ℂ f₂)
    (p₁ : ∀ z : ℂ, x₁ < z.re → ∃ a, HasProd (fun v : {v // v ∉ S'} => (evq v.1 (CMBaseChange.asE C.le {CuspFormTwist ρ g} v.1) z)⁻¹) a ∧ f₁ z = (z - 1 - t₁ * Complex.I) * a)
    (p₂ : ∀ z : ℂ, x₂ < z.re → ∃ a, HasProd (fun v : {v // v ∉ S'} => (evq v.1 (CMBaseChange.asE C.le {CuspFormTwist ρ g₂} v.1) z)⁻¹) a ∧ f₂ z = (z - 1 - t₂ * Complex.I) * a)
    (n₁ : f₁ (1 + t₁ * Complex.I) ≠ 0 → IsConjugateSelfDualTwist₂ (fun w => CMBaseChange.tau σ w ≠ w) C.le σ (CuspFormTwist ρ g) (fun _ => 1) t₁)
    (n₂ : f₂ (1 + t₂ * Complex.I) ≠ 0 → IsConjugateSelfDualTwist₂ (fun w => CMBaseChange.tau σ w ≠ w) C.le σ (CuspFormTwist ρ g₂) (fun _ => 1) t₂)
    (b1 : ∀ v ∉ S', ∀ z : ℂ, evq v (CMBaseChange.asE C.le {CuspFormTwist ρ g} v) z = (CMBaseChange.asE C.le {ρ} v).eval (c v * (SymplecticTransfer.qv v : ℂ) ^ (-z)))
    (b2 : ∀ v ∉ S', ∀ z : ℂ, evq v (CMBaseChange.asE C.le {CuspFormTwist ρ g₂} v) z = (CMBaseChange.asE C.le {ρ} v).eval (c v * cx η v * (SymplecticTransfer.qv v : ℂ) ^ (-z)))
    (b3 : ∀ v ∉ S', ∀ z : ℂ, ∏ w ∈ ov C.le v, (RankinSelbergTheory.eul (UnitarityOfLifts.sa I.glob (CuspFormTwist ρ g) w) (UnitarityOfLifts.sa I.glob (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2) w) ((SymplecticTransfer.qv w : ℂ) ^ (-z)))⁻¹ =
      ((CMBaseChange.asE C.le {ρ} v).eval (c v * (SymplecticTransfer.qv v : ℂ) ^ (-z)))⁻¹ * ((CMBaseChange.asE C.le {ρ} v).eval (c v * cx η v * (SymplecticTransfer.qv v : ℂ) ^ (-z)))⁻¹)
    (b4 : ∀ v ∉ S', ∀ w ∈ ov C.le v, ((CuspFormTwist ρ g).f.loc w).Sph ∧ ((cf ((CuspFormTwist ρ g).f.cj σ) ρ.2).f.loc w).Sph) :
    ((∀ t, ¬ IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ ρ c t) → AsL C.le ρ c S' 1 ∧ AsL C.le ρ (fun v => c v * cx η v) S' 1) ∧
    ∀ t : ℝ, IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ ρ c t →
      (AsL C.le ρ c S' (fun s => s - 1 - t * Complex.I) ∧ AsL C.le ρ (fun v => c v * cx η v) S' 1) ∨
      (AsL C.le ρ c S' 1 ∧ AsL C.le ρ (fun v => c v * cx η v) S' fun s => s - 1 - t * Complex.I) := by
  have uc : (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2).f.Unitary := AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary u₁ σ
  have hG := I.glob
  let S'' := S'.biUnion (ov C.le)
  have good : ∀ w ∉ S'', ((CuspFormTwist ρ g).f.loc w).Sph ∧ ((cf ((CuspFormTwist ρ g).f.cj σ) ρ.2).f.loc w).Sph := fun w hw =>
    b4 (und C.le w) (fun m => hw (Finset.mem_biUnion.2 ⟨_, m, BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.2 rfl⟩)) w (BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.2 rfl)
  have sA : RankinSelbergTheory.Sat (CuspFormTwist ρ g).f S'' (UnitarityOfLifts.sa hG (CuspFormTwist ρ g)) := fun w hw => (UnitarityOfLifts.sa_spec hG _ w (good w hw).1).1
  have sB : RankinSelbergTheory.Sat (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2).f S'' (UnitarityOfLifts.sa hG (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2)) := fun w hw => (UnitarityOfLifts.sa_spec hG _ w (good w hw).2).1
  have P := I.part k' _ _ (CuspFormTwist ρ g).f (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2).f S'' _ _ ρ.2 ρ.2 u₁ uc sA sB
  have A := pa p₁ b1
  have B := pa (c := fun v => c v * cx η v) p₂ b2
  let X : ℝ := max 1 (max x₁ x₂)
  have y0 : ∀ z : ℂ, X < z.re → 1 < z.re := fun z hz => lt_of_le_of_lt (le_max_left _ _) hz
  have y1 : ∀ z : ℂ, X < z.re → x₁ < z.re := fun z hz => lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hz
  have y2 : ∀ z : ℂ, X < z.re → x₂ < z.re := fun z hz => lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hz
  have LS : ∀ L, RankinSelbergTheory.IsPartialRankinSelbergL S'' (UnitarityOfLifts.sa hG (CuspFormTwist ρ g)) (UnitarityOfLifts.sa hG (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2)) L → ∀ z : ℂ, X < z.re →
      L z = PartialAsaiProduct C.le ρ c S' z * PartialAsaiProduct C.le ρ (fun v => c v * cx η v) S' z := by
    intro L hL z hz
    have h1 := BaseChangeAndInduction.UnitarityOfLifts.regroup C.le S' (fun w => (RankinSelbergTheory.eul (UnitarityOfLifts.sa hG (CuspFormTwist ρ g) w) (UnitarityOfLifts.sa hG (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2) w) ((SymplecticTransfer.qv w : ℂ) ^ (-z)))⁻¹) _ (hL z (y0 z hz))
    have h2 := (A z (y1 z hz)).1.mul (B z (y2 z hz)).1
    have e : (fun v : {v // v ∉ S'} => ∏ w ∈ ov C.le v.1, (RankinSelbergTheory.eul (UnitarityOfLifts.sa hG (CuspFormTwist ρ g) w) (UnitarityOfLifts.sa hG (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2) w) ((SymplecticTransfer.qv w : ℂ) ^ (-z)))⁻¹) =
        fun v : {v // v ∉ S'} => ((CMBaseChange.asE C.le {ρ} v.1).eval (c v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)))⁻¹ * ((CMBaseChange.asE C.le {ρ} v.1).eval (c v.1 * cx η v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)))⁻¹ :=
      funext fun v => b3 v.1 v.2 z
    rw [e] at h1
    exact h1.unique h2
  have T1 := fun (G : AutomorphicTensorProduct.Pl k' → Prop) (t : ℝ) => E_tw hG hPl C ρ g c (eventually_cx_tau_mul_cx hPl C g c hg) G t
  have D1 : f₁ (1 + t₁ * Complex.I) ≠ 0 → RankinSelbergTheory.Du (CuspFormTwist ρ g).f ((CuspFormTwist ρ g).f.cj σ) t₁ := fun h =>
    E_du' I hPl C hS _ u₁ t₁ ((E_one C.le _ _ _).2 (n₁ h))
  have D2 : f₂ (1 + t₂ * Complex.I) ≠ 0 → RankinSelbergTheory.Du (CuspFormTwist ρ g).f ((CuspFormTwist ρ g).f.cj σ) t₂ := fun h =>
    E_du' I hPl C hS _ u₁ t₂ ((T1 _ t₂).2 (isConjugateSelfDualTwist_of_mul_quadraticChar hPl C ρ c t₂
      ((E_tw hG hPl C ρ g₂ _ (eventually_cx_tau_mul_cx hPl C g₂ _ hg₂) _ t₂).1 ((E_one C.le _ _ _).2 (n₂ h)))))
  have ha : ∀ z : ℂ, X < z.re → f₁ z = (z - (1 + t₁ * Complex.I)) * PartialAsaiProduct C.le ρ c S' z := fun z hz => (A z (y1 z hz)).2
  have hb : ∀ z : ℂ, X < z.re → f₂ z = (z - (1 + t₂ * Complex.I)) * PartialAsaiProduct C.le ρ (fun v => c v * cx η v) S' z := fun z hz => (B z (y2 z hz)).2
  have qa : ∀ z : ℂ, X < z.re → _ := fun z hz => (A z (y1 z hz)).1
  have qb : ∀ z : ℂ, X < z.re → _ := fun z hz => (B z (y2 z hz)).1
  refine ⟨fun hno => ?_, fun t hC => ?_⟩
  · have nd : ∀ t, ¬ RankinSelbergTheory.Du (CuspFormTwist ρ g).f ((CuspFormTwist ρ g).f.cj σ) t := fun t d => hno t ((T1 _ t).1 (satake_relation_of_dual_conj I hPl C _ u₁ t _ d))
    obtain ⟨L, dL, -, hL, hL0⟩ := P.1 nd
    have R := core_none d₁ d₂ ha hb dL hL0 (fun z hz => LS L hL z hz)
      (by_contra fun h => nd _ (D1 h)) (by_contra fun h => nd _ (D2 h))
    exact ⟨asaiL_of_hasProd R.1 qa, asaiL_of_hasProd R.2 qb⟩
  · have d : RankinSelbergTheory.Du (CuspFormTwist ρ g).f ((CuspFormTwist ρ g).f.cj σ) t := E_du' I hPl C hS _ u₁ t ((T1 _ t).2 (isConjugateSelfDualTwist_of_all_places hC))
    obtain ⟨F, L, dF, -, hL, hF0, e⟩ := P.2 t d
    have eP : (fun s : ℂ => s - 1 - t * Complex.I) = fun s => s - (1 + t * Complex.I) := by funext s; ring
    have R := core_pole (c := 1 + t * Complex.I) (by simp) d₁ d₂ ha hb dF hF0
      (fun z hz => by rw [e z (y0 z hz), LS L hL z hz]; ring)
      (fun h => by rw [dual_twist_parameter_unique I.part _ _ S'' _ _ ρ.2 ρ.2 u₁ uc sA sB (D1 h) d])
      (fun h => by rw [dual_twist_parameter_unique I.part _ _ S'' _ _ ρ.2 ρ.2 u₁ uc sA sB (D2 h) d])
    rw [eP]
    rcases R with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · exact Or.inl ⟨asaiL_of_hasProd r1 qa, asaiL_of_hasProd r2 qb⟩
    · exact Or.inr ⟨asaiL_of_hasProd r1 qa, asaiL_of_hasProd r2 qb⟩
end
theorem twistedAsaiOrdersAnyBase_of (I : AutomorphicTensorProduct.In) (hP : AsaiPoleAnyBase) (hE : UnramifiedHeckeExtensionAnyBase) (hS : SplitStrongMultiplicityOneAnyBase) : TwistedAsaiOrdersAnyBase := by
  intro k k' _ _ s σ η C ρ χ uρ uχ
  have hPl : AutomorphicTensorProduct.Places := AutomorphicTensorProduct.places
  have uη : UH η := BaseChangeAndInduction.isUnitaryHeckeCharacter_of_cyclic_prime C Nat.prime_two
  have uχη : UH (χ.mul η) := fun a => by
    show ‖(((χ.χ * η.χ) a : ℂˣ) : ℂ)‖ = 1
    rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, uχ a, uη a, one_mul]
  obtain ⟨g, ug, hg⟩ := hE k k' s σ η C χ uχ
  obtain ⟨g₂, ug₂, hg₂'⟩ := hE k k' s σ η C (χ.mul η) uχη
  have hg₂ : ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx g₂ w = cx χ v * cx η v := hg₂'.mono fun v e => e.trans (by
    rw [cx, localCharacter_mul]; rfl)
  have u₁ : (CuspFormTwist ρ g).f.Unitary := CuspFormLocalComponents₂.tw_unitary _ _ ug uρ
  have u₂ : (CuspFormTwist ρ g₂).f.Unitary := CuspFormLocalComponents₂.tw_unitary _ _ ug₂ uρ
  obtain ⟨t₁, S₁, H₁⟩ := hP k k' s σ η C (CuspFormTwist ρ g) u₁
  obtain ⟨t₂, S₂, H₂⟩ := hP k k' s σ η C (CuspFormTwist ρ g₂) u₂
  have hQ := (eval_tw I.glob hPl C ρ g _ hg).and ((eval_tw I.glob hPl C ρ g₂ _ hg₂).and ((eulerFactor_eq_asai_mul_twisted_asai I hPl C ρ g u₁ _ hg).and
    (BaseChangeAndInduction.UnitarityOfLifts.eventually_forall_placesOver₂ C.le ((UnitarityOfLifts.glob_sph I.glob (CuspFormTwist ρ g)).and (UnitarityOfLifts.glob_sph I.glob (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2))))))
  have fn := Filter.eventually_cofinite.1 hQ
  refine ⟨S₁ ∪ S₂ ∪ fn.toFinset, fun S' hS' => ?_⟩
  have gd := fun v (hv : v ∉ S') => by_contra fun c => hv (hS' (Finset.mem_union_right _ (fn.mem_toFinset.2 c)))
  obtain ⟨f₁, x₁, d₁, p₁, n₁⟩ := H₁ S' (fun a m => hS' (Finset.mem_union_left _ (Finset.mem_union_left _ m)))
  obtain ⟨f₂, x₂, d₂, p₂, n₂⟩ := H₂ S' (fun a m => hS' (Finset.mem_union_left _ (Finset.mem_union_right _ m)))
  exact fin' I hPl C hS ρ g g₂ u₁ _ hg hg₂ S' d₁ d₂ p₁ p₂ n₁ n₂ (fun v hv => (gd v hv).1) (fun v hv => (gd v hv).2.1)
    (fun v hv => (gd v hv).2.2.1) (fun v hv => (gd v hv).2.2.2)
open AsaiPoleTransport in
theorem asaiPole' (hA : TwistedAsaiOrdersAnyBase) (hC : FieldModelCorrespondenceExists) (hM : QuadraticModelAnyBase) : CyclicBaseChange.AsaiPoleAll := by
  intro F K _ _ _ _ _ σ h2 hσ f b hb
  obtain ⟨k, k', _, _, s, σ', η, C, e, e', c1, c2⟩ := hM F K σ h2 hσ
  obtain ⟨pl, q1, i1, -⟩ := hC F k e
  obtain ⟨pl', q2, i2, c3, -⟩ := hC K k' e'
  obtain ⟨π, -, hs, -⟩ := c3 f
  have hb' : ∀ᶠ w in cofinite, satI {(⟨π.1, π.2.1⟩ : CF k')} (pl' w) = b w := hb.mono fun w h =>
    (isobaricSatake_singleton_eq_satake_local _ _).trans (hs w _ h).2
  obtain ⟨S0, H⟩ := hA k k' s σ' η C ⟨π.1, π.2.1⟩ (Hecke.one k) π.2.2 unitary_hecke_one₂
  exact core C q1 q2 i1 i2 c1 c2 _ b hb' S0 H
end AsaiPoleEmbedding
end CyclicBaseChange.A
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.SymSquareTwistedExteriorOrders
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open CyclicBaseChange.RamanujanGL6 CyclicBaseChange.RamanujanGL6.CuspFormSystem CyclicBaseChange.RamanujanGL6.TensorSquareSelfDual
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
def SymExtSquareOrders (η : Hecke k) : Prop := (∀ᶠ v in cofinite, A.cx η v = 1 ∨ A.cx η v = -1) ∧ ∀ ρ : CF k, ρ.f.Unitary → twI η {ρ} ≠ {ρ} →
    ∃ a ≤ 1, Reg (qq k) (fun v => s2 (A.cx η v) (satI {ρ} v)) a ∧ (a = 1 → dualI {ρ} = {ρ} ∨ dualI {ρ} = twI η {ρ})
theorem symExtSquareOrders_of_asai (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) (h : CyclicBaseChange.A.AsaiPoleEmbedding.TwistedAsaiOrdersAnyBase) (C : CycExt k k' 2 s σ η) (hb : UnitaryConverseTheorem.SolubleBaseChangeInduction.AllUnitaryCuspFormsHaveBaseChange C.le) : SymExtSquareOrders η := by
  refine ⟨(sign F.places C).mono fun v hv => hv.imp (·.1) (·.1), fun ρ u ne => ?_⟩
  have U : AutomorphicTensorProduct.Unit ({ρ} : Isob k) := fun π m => by rw [Multiset.mem_singleton.1 m]; exact u
  obtain ⟨X, uX, W, -⟩ := hb ρ u
  obtain ⟨c, -, ip, -⟩ := (I.p1 k k' 2 s σ η C Nat.prime_two {ρ} {ρ} X X U U uX uX).1 W
  have i1 := ip W
  have : ipI {ρ} (twistOrbitSum η 2 {ρ}) = 1 := by
    rw [twistOrbit_two, twI, Multiset.map_singleton] at *
    rw [ipI, Multiset.map_singleton, Multiset.sum_singleton, Multiset.count_add, Multiset.count_singleton_self,
      Multiset.count_singleton, if_neg fun e => ne (by rw [← e])]
  rw [this] at i1
  obtain ⟨ρ', rfl⟩ := single X (by convert i1 using 1; rw [ipI])
  have u' : ρ'.f.Unitary := uX _ (Multiset.mem_singleton_self _)
  obtain ⟨S₀, hS⟩ := h k k' s σ η C ρ' (Hecke.one k) u' unitary_hecke_one₃
  have L := lq_of F.places C W
  have E := (eventually_ge_atTop S₀).and L
  by_cases cd : ∃ t, A.IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ ρ' (A.cx (Hecke.one k)) t
  swap
  · exact ⟨0, zero_le_one, reg_const (E.mono fun S ⟨a, b⟩ => b _ ((hS S a).1 (not_exists.1 cd)).1), fun e => by omega⟩
  obtain ⟨t, cd⟩ := cd
  have sd : t = 0 → dualI {ρ} = {ρ} ∨ dualI {ρ} = twI η {ρ} := by
    rintro rfl
    have W' := ((I.wops k k' C.le {ρ} {ρ} {ρ'} {ρ'}).2 W).2.2.1
    rw [self_dual I C u' c cd] at W'
    have uD : AutomorphicTensorProduct.Unit (dualI {ρ}) := fun π m => by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 m
      exact (U b hb).dual
    have o := ((I.p1 k k' 2 s σ η C Nat.prime_two {ρ} (dualI {ρ}) {ρ'} {ρ'} U uD uX uX).1 W).2.2.2.1 W'
    rw [twistOrbit_two, twistOrbit_two] at o
    have m : cf ρ.f.dual ρ.2 ∈ ({ρ} : Isob k) + twI η {ρ} := by
      rw [o]; exact Multiset.mem_add.2 (.inl (by simp [dualI]))
    simp only [dualI, twI, Multiset.map_singleton, Multiset.singleton_inj]
    simpa only [twI, Multiset.map_singleton, Multiset.mem_add, Multiset.mem_singleton] using m
  have D : ∀ᶠ S in atTop, IsEntireNonvanishingPartialL (qq k) (fun v => s2 (A.cx η v) (satI {ρ} v)) S (fun s => s - 1 - t * Complex.I) ∨
      IsEntireNonvanishingPartialL (qq k) (fun v => s2 (A.cx η v) (satI {ρ} v)) S 1 :=
    E.mono fun S ⟨a, b⟩ => ((hS S a).2 t cd).imp (fun x => b _ x.1) fun x => b _ x.1
  have b : ∀ᶠ v in cofinite, ∀ a ∈ s2 (A.cx η v) (satI {ρ} v), ‖a‖ < qq k v := by
    filter_upwards [sign F.places C, BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob ρ] with v hv sp
    refine s2_lt (hv.imp (·.1) (·.1)) fun a m => ?_
    rw [satI, Multiset.singleton_bind] at m
    exact (((I.exp k _ ρ.f v ρ.2 u).1 sp).1 a m).1
  rcases lq_or D (fun v => (BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v).le) b with x | x
  · refine ⟨_, ?_, reg_pole t x, fun e => sd ?_⟩
    · split_ifs <;> omega
    · by_contra c'
      rw [if_neg c'] at e
      omega
  · exact ⟨0, zero_le_one, reg_const x, fun e => by omega⟩
def mkSys (I : AutomorphicTensorProduct.In) (r : RankinSelbergRegularity) (a : SymExtSquareOrders η) (s0 : CyclicBaseChange.ExtremalShiftBound) (sh : CyclicBaseChange.Sh) {g : Isob k → AutomorphicTensorProduct.Pl k → Prop} (t : GoodPlacesWithTensor g)
    (hη : UH η) {p : AutomorphicTensorProduct.Pl k} (hr : ¬ η.Unr p) {X : Isob k} (gp : g X p) : Sys where
  P := AutomorphicTensorProduct.Pl k
  C := SymSquareTwistedExteriorOrders.UnitaryGoodForms g p
  q := qq k
  η := CyclicBaseChange.A.cx η
  sa ρ := satI {ρ.1}
  rk ρ := ρ.1.rk
  du ρ := ⟨dF ρ.1, unitary_dualForm ρ.2.1, goodPlace_dualForm I t ρ.2.1 ρ.2.2⟩
  o := ⟨BaseChangeAndInduction.LocalBaseChange₃.trivialCuspForm k, BaseChangeAndInduction.LocalBaseChange₃.unitary_trivialCuspForm _ (Multiset.mem_singleton_self _), t.loc gp fun _ _ => spherical_singleton_iff₃.2 (sph_one I _)⟩
  plc := (r k).1
  eta := a.1
  pos ρ := ρ.1.2
  loc ρ := loc_ev I ρ.1 ρ.2.1
  dd ρ := Subtype.ext (dualForm_dualForm ρ.1)
  one := Eventually.of_forall fun v => BaseChangeAndInduction.LocalBaseChange₃.isobaricSatake_trivialCuspForm v
  rs ρ ρ' := by
    have h := ((r k).2 ρ.1 ρ'.1 ρ.2.1 ρ'.2.1).1
    by_cases e : ρ = ρ'
    · rw [if_pos e]; rw [if_pos (congrArg Subtype.val e)] at h; exact h
    · rw [if_neg e]; rw [if_neg (fun h' => e (Subtype.ext h'))] at h; exact h
  twistedRankinSelbergRegular ρ ρ' := by
    have h := ((r k).2 (tF η ρ.1) (dF ρ'.1) (tw_unit I hη ρ.2.1 p) (unitary_dualForm ρ'.2.1)).1
    rw [if_neg (tw_ne I hr (spherical_singleton_iff₃.1 (t.sph ρ.2.2)) (spherical_dualForm I ρ'.2.1 (spherical_singleton_iff₃.1 (t.sph ρ'.2.2))))] at h
    exact reg_congr h (eventually_tensor_satake_twist_dual I η ρ.1 ρ'.1 ρ'.2.1)
  twistedSquareRegular ρ := by
    have ne : twI η {ρ.1} ≠ {ρ.1} := fun e => by
      rw [twist_singleton] at e
      exact tw_ne I hr (spherical_singleton_iff₃.1 (t.sph ρ.2.2)) (spherical_singleton_iff₃.1 (t.sph ρ.2.2)) (Multiset.singleton_inj.1 e)
    obtain ⟨b, hb, R, t'⟩ := a.2 ρ.1 ρ.2.1 ne
    refine ⟨b, hb, R, fun h => ?_⟩
    rcases t' h with e | e
    · rw [dualI1] at e
      exact Subtype.ext (Multiset.singleton_inj.1 e)
    · rw [dualI1, twist_singleton] at e
      exact absurd (Multiset.singleton_inj.1 e).symm (tw_ne I hr (spherical_singleton_iff₃.1 (t.sph ρ.2.2)) (spherical_dualForm I ρ.2.1 (spherical_singleton_iff₃.1 (t.sph ρ.2.2))))
  ent ρ h := ((r k).2 ρ.1 ρ.1 ρ.2.1 ρ.2.1).2 h
  ex ρ := SymSquareTwistedExteriorOrders.ex_ev I t ρ.2.1 ρ.2.2
  ten ρ := SymSquareTwistedExteriorOrders.exists_tensor_shift_bound₂ I t s0 sh ρ
def UnitaryPairLiesInSystem (k : Fld) [NumberField k] : Prop := ∀ π κ : CF k, π.f.Unitary → κ.f.Unitary →
  ∃ (A : Sys) (i : A.P ≃ AutomorphicTensorProduct.Pl k) (a b : A.C), (∀ v, A.q v = SymplecticTransfer.qv (i v)) ∧ A.rk a = π.rk ∧
    (∀ v, A.sa a v = satI {π} (i v)) ∧ ∀ v, A.sa b v = satI {κ} (i v)
theorem unitaryPairLiesInSystem_of_symExtSquareOrders (I : AutomorphicTensorProduct.In) (r : RankinSelbergRegularity) (s0 : CyclicBaseChange.ExtremalShiftBound) (sh : CyclicBaseChange.Sh) {g : Isob k → AutomorphicTensorProduct.Pl k → Prop} (t : GoodPlacesWithTensor g)
    (q : ∀ S : Finset (AutomorphicTensorProduct.Pl k), ∃ (η : Hecke k) (p : AutomorphicTensorProduct.Pl k), SymExtSquareOrders η ∧ UH η ∧ p ∉ S ∧ ¬ η.Unr p) : UnitaryPairLiesInSystem k := by
  intro π κ uπ uκ
  have fin : {v | ¬ (g {π} v ∧ g {κ} v)}.Finite := (t.ev {π}).and (t.ev {κ})
  obtain ⟨η, p, a, hη, hp, hr⟩ := q fin.toFinset
  have gp : g {π} p ∧ g {κ} p := by
    by_contra n
    exact hp (fin.mem_toFinset.2 n)
  exact ⟨mkSys I r a s0 sh t hη hr gp.1, Equiv.refl _, ⟨π, uπ, gp.1⟩, ⟨κ, uκ, gp.2⟩, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl⟩
end CyclicBaseChange.SymSquareTwistedExteriorOrders
end
end
