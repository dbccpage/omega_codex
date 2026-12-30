import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.RankinSelbergPair
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Niceness
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.FunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.EnlargingTypes
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FunctionalEquation
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl cl_out supp Cu dm IsGenericClass)
namespace Pn
variable {k : Fld} [NumberField k] {N : ℕ}
abbrev one (k : Fld) [NumberField k] : Cusp k (Fin 1) := (Hecke.one k).cusp
theorem gammaData_of_local_factors (hS : RankinSelbergTheory.Sha) (τ : Cusp k (Fin N)) (hN : 0 < N) (v : AutomorphicTensorProduct.Pl k) {a : Cl (ptV k v)} (ha : 0 < dm a)
    (hg : IsGenericClass (ψv v) a) {P Pd ε} (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc v) a.out.2 (ψv v) P Pd ε) : G.IsClassRankinSelbergData (ψv v) (localComponentClass τ v) a P Pd ε :=
  ⟨_, _, _, _, ⟨hN, CuspFormLocalComponents₂.loc_good τ v, CuspFormLocalComponents₂.loc_gen hS τ v hN⟩,
    G.irreducibleGeneric_of_generic_class (by rw [cl_out]; exact ha) (by rw [cl_out]; exact hg), rfl, cl_out a, L⟩
theorem gammaData_trivial_char (hS : RankinSelbergTheory.Sha) (τ : Cusp k (Fin N)) (hN : 0 < N) {P0 Pd0 ε0} (J : RankinSelbergTheory.AreFiniteLocalFactors τ (one k) P0 Pd0 ε0)
    (v : AutomorphicTensorProduct.Pl k) : G.IsClassRankinSelbergData (ψv v) (localComponentClass τ v) (ch 1) (P0 v) (Pd0 v) (ε0 v) :=
  ⟨_, _, _, _, ⟨hN, CuspFormLocalComponents₂.loc_good τ v, CuspFormLocalComponents₂.loc_gen hS τ v hN⟩,
    ⟨one_pos, CuspFormLocalComponents₂.loc_good _ v, CuspFormLocalComponents₂.loc_gen hS _ v one_pos⟩, rfl, TowerSupportLifts.localClass_hecke_one_eq_trivial v, J v⟩
theorem gammaData_unramified_shift (hS : RankinSelbergTheory.Sha) (τ : Cusp k (Fin N)) (hN : 0 < N) {P0 Pd0 ε0} (J : RankinSelbergTheory.AreFiniteLocalFactors τ (one k) P0 Pd0 ε0)
    (v : AutomorphicTensorProduct.Pl k) (z : ℂ) : G.IsClassRankinSelbergData (ψv v) (localComponentClass τ v) (ch (nu _ z)) (Ld.sh v z (P0 v)) (Ld.sh v (-z) (Pd0 v))
      fun s => ε0 v (s + z) := by
  have := (gammaData_trivial_char hS τ hN J v).tw (χ := 1) (χ' := nu (ptV k v) z) (z := z) (by ext u; simp) continuous_const (nu_cont z)
  rw [tw_one, twist_charClass] at this
  have e : nu (ptV k v) z * 1 = nu _ z := by ext u; simp
  rw [e] at this
  exact this
theorem loc_eq (hS : RankinSelbergTheory.Sha) (τ : Cusp k (Fin N)) (hN : 0 < N) {P0 Pd0 ε0} (J : RankinSelbergTheory.AreFiniteLocalFactors τ (one k) P0 Pd0 ε0)
    (v : AutomorphicTensorProduct.Pl k) (z : ℂ) {P Pd ε} (hg : IsGenericClass (ψv v) (ch (nu (ptV k v) z)))
    (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc v) (ch (nu (ptV k v) z)).out.2 (ψv v) P Pd ε) :
    P = Ld.sh v z (P0 v) ∧ Pd = Ld.sh v (-z) (Pd0 v) ∧ ε = fun s => ε0 v (s + z) :=
  G.uniq_aux (CuspFormLocalComponents₂.psi_good v) (gammaData_of_local_factors hS τ hN v (by rw [dim_charClass (nu_cont z)]; exact one_pos) hg L)
    (.inl (gammaData_unramified_shift hS τ hN J v z))
theorem epsFin (glob : Glob) (hS : RankinSelbergTheory.Sha) : EpsFin := by
  intro k _ S n φ N τ P Pd ε hN hL s
  obtain ⟨P0, Pd0, ε0, J⟩ := Ai.localFactors_ex' glob τ (one k) hN one_pos
  obtain ⟨F, hF, -⟩ := CuspFormLocalComponents₂.eps_fin hS hN one_pos J
  obtain ⟨b, hb⟩ := φ.unr
  have hfin := (eventually_cofinite.1 hb).union F.finite_toSet
  refine (hfin.preimage Subtype.val_injective.injOn).subset fun v hv => ?_
  by_contra h
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe] at h
  apply hv
  have e : ((φ.D v.1).map fun a => ε v a s) = (φ.D v.1).map fun _ => (1 : ℂ) := Multiset.map_congr rfl fun a ha => by
    obtain ⟨z, -, rfl⟩ := h.1 a ha
    obtain ⟨-, -, e⟩ := loc_eq hS τ hN J v.1 z ((φ.gen v v.2).1 _ ha).2 (hL v v.2 _ ha)
    rw [e, hF v h.2]; rfl
  show (Multiset.map _ _).prod = 1
  rw [e]; simp
end Pn
end BaseChangeAndInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl cl_out supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
namespace Pn
theorem gam_mono {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {a : Cl x} (h : Cu a) (h1 : dm a ≠ 1) :
    LocalHarmonicAnalysis.Ja.Mono x.v (gam a (ch 1) ψ) := by
  have := (BaseChangeAndInduction.G.gammaOrderProperties_singleton G h (cuspidal_charClass (χ := (1 : Chr x)) continuous_const)).2.2.1 fun s => by
    rw [twistDualCount_singleton, if_neg]
    intro e
    have := congrArg dm e
    rw [rank_class_twist (nu_cont s), rank_classDual, dim_charClass continuous_const] at this
    exact h1 this
  rwa [multisetGamma_singleton] at this
theorem gam_q {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {a : Cl x} (h : Cu a) (h1 : dm a ≠ 1) :
    ∃ f : ℤ, ∀ (Δ t : ℂ), gam (tw (nu x Δ) a) (ch 1) ψ t = gam a (ch 1) ψ t * (SymplecticTransfer.qv x.v : ℂ) ^ (-(f * Δ)) := by
  obtain ⟨c, f, -, e⟩ := gam_mono G h h1
  refine ⟨f, fun Δ t => ?_⟩
  have hb : Cu (ch (1 : Chr x)) := cuspidal_charClass continuous_const
  rw [gam_nu G Δ h.pos hb.pos (h.gp G) (hb.gp G)]
  simp only [e]
  rw [mul_assoc, ← Complex.cpow_add _ _ (by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ x.v)]
  ring_nf
theorem poly_sh {f : ℂ → ℂ} (h : RankinSelbergTheory.Poly f) (c : ℝ) : RankinSelbergTheory.Poly fun t => f (t + c) := fun a b => by
  obtain ⟨C, N, e⟩ := h (a + c) (b + c)
  refine ⟨C, N, fun s h1 h2 => ?_⟩
  have := e (s + c) (by simpa using h1) (by simpa using h2)
  simpa using this
variable {k : Fld} [NumberField k] {n : ℕ}
theorem functional_equation_tensor_one (glob : Glob) (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) {π : Cusp k (Fin n)}
    (hn : 0 < n) (h1 : n ≠ 1) (u : π.Unitary) {a b : ℂ → ℂ} (hG : RankinSelbergTheory.Gam π (one k) a b) {P Pd ε}
    (J : RankinSelbergTheory.AreFiniteLocalFactors π (one k) P Pd ε) :
    ∃ (f fd : ℂ → ℂ) (F : Finset (AutomorphicTensorProduct.Pl k)), Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ Differentiable ℂ fd ∧
      (∀ s : ℂ, 2 ≤ s.re → HasProd (fun w => (evq w (P w) s)⁻¹) (f s) ∧
        HasProd (fun w => (evq w (Pd w) s)⁻¹) (fd s) ∧ fd s ≠ 0 ∧ ∀ w, evq w (P w) s ≠ 0 ∧ evq w (Pd w) s ≠ 0) ∧
      (∀ s, f (1 - s) * b (1 - s) = a (1 - s) * (∏ᶠ w, ε w (1 - s)) * fd s) ∧
      (∀ w ∉ F, ∀ s, ε w s = 1) ∧ (∀ w, Continuous (ε w) ∧ ∀ s, ε w s ≠ 0) := by
  have u' : (one k).Unitary := Ar.unitary_cusp_hecke_one
  obtain ⟨f, fd, d1, p1, d2, -, g1, g2, fe⟩ := CuspFormLocalComponents₂.fe2 hS hP hE hN hn one_pos u u' J (fun t ⟨e, _⟩ => h1 e) hG
  obtain ⟨F, hF, hc⟩ := CuspFormLocalComponents₂.eps_fin hS hn one_pos J
  obtain ⟨Pd', ε', J'⟩ := CuspFormLocalComponents₂.exists_rankinSelbergData_dual hS hn one_pos J
  refine ⟨f, fd, F, d1, p1, d2, fun s hs => ⟨g1 s (by linarith), g2 s (by linarith),
    Ai.fd_ne glob hS hP hN hn one_pos h1 u u' J s (by linarith) (g2 s (by linarith)), fun w => ⟨?_, ?_⟩⟩,
    fe, fun w hw s => by rw [hF w hw]; rfl, fun w => ⟨hc w, Ai.eps_ne glob hn one_pos J w⟩⟩
  · exact hN k n 1 π (one k) P Pd ε hn one_pos u u' J w s (by linarith)
  · exact hN k n 1 π.dual (one k).dual Pd Pd' ε' hn one_pos u.dual u'.dual J' w s (by linarith)
theorem placesOver_refl₅ (v : AutomorphicTensorProduct.Pl k) : ov (le_refl k) v = {v} := Finset.ext fun w => by
  rw [Finset.mem_singleton, AutomorphicTensorProduct.mem_placesOver₅, placeUnder_refl₃]
end Pn
end BaseChangeAndInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl cl_out supp Cu dm IsGenericClass)
namespace Pn
variable {k : Fld} [NumberField k] [IsCMField k] {m : ℕ}
theorem cl_S (hT : TwistComponentsAgree) {T : Types k (2 * m + 1)} {l : ArithProgressionWeights k} {τ₀ τ z₀ z} (h₀ : TwZ T l τ₀ z₀) (h : TwZ T l τ z) :
    ∃ Δ : AutomorphicTensorProduct.Pl k → ℂ, (∀ w ∈ T.S1, Δ w = z w - z₀ w) ∧ (∀ w ∈ T.S1, Δ (cv w) = -(z w - z₀ w)) ∧
      ∀ w ∈ T.S, Cu (localComponentClass τ₀ w) ∧ localComponentClass τ w = tw (nu _ (Δ w)) (localComponentClass τ₀ w) := by
  have hD := hT k m T l τ₀ z₀ τ z h₀ h
  refine ⟨fun w => if w ∈ T.S1 then z w - z₀ w else -(z (cv w) - z₀ (cv w)), fun w hw => if_pos hw, fun w hw => ?_,
    fun w hw => ?_⟩
  · simp only [if_neg (T.sp w hw), conjPlace_conjPlace₂]
  rcases Types.mem_S.1 hw with a | a
  · simp only [if_pos a]
    refine ⟨?_, ?_⟩
    · rw [h₀.2.2.2 w a]; exact (T.cu w a).1.tw (nu_cont _)
    · rw [h.2.2.2 w a, h₀.2.2.2 w a, tw_nu_nu, sub_add_cancel]
  · obtain ⟨u, hu, rfl⟩ : ∃ u ∈ T.S1, w = cv u := ⟨cv w, a, (conjPlace_conjPlace₂ w).symm⟩
    obtain ⟨-, c2, c3⟩ := hD.2 u hu
    refine ⟨c2, ?_⟩
    simp only [if_neg (T.sp u hu), conjPlace_conjPlace₂, neg_sub]
    exact c3
theorem padNice (glob : Glob) (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) (hF : RankinSelbergTheory.GlobalFunctionalEquation₂) (hT : TwistComponentsAgree) :
    PadNice := by
  intro k _ _ m T l A hU hm hp hA
  by_cases hex : ∃ τ z, TwZ T l τ z
  swap
  · exact ⟨0, 0, fun τ z h => (hex ⟨τ, z, h⟩).elim⟩
  obtain ⟨τ₀, z₀, h₀⟩ := hex
  have pos : 0 < 2 * m + 1 := by omega
  have h1 : 2 * m + 1 ≠ 1 := by omega
  obtain ⟨a, b, hab⟩ := hF k _ 1 τ₀ (one k) pos one_pos h₀.1 Ar.unitary_cusp_hecke_one
  have hGam : ∀ τ z, TwZ T l τ z → RankinSelbergTheory.Gam τ (one k) a b := fun τ z h =>
    hab τ (one k) h.1 Ar.unitary_cusp_hecke_one (hT k m T l τ₀ z₀ τ z h₀ h).1 (SupportCharacterSeparation.same_self _)
  have hmono : ∀ w ∈ T.S, ∃ f : ℤ, ∀ (Δ t : ℂ), gam (tw (nu _ Δ) (localComponentClass τ₀ w)) (ch 1) (ψv w) t =
      gam (localComponentClass τ₀ w) (ch 1) (ψv w) t * (SymplecticTransfer.qv w : ℂ) ^ (-(f * Δ)) := fun w hw => by
    obtain ⟨_, _, _, c⟩ := cl_S hT h₀ h₀
    exact gam_q (CuspFormLocalComponents₂.psi_good w) (c w hw).1 (by rw [CuspFormLocalComponents₂.rank_localComponent]; exact h1)
  choose! f hf using hmono
  obtain ⟨-, hbd, -, hb0, -⟩ := hGam τ₀ z₀ h₀
  have dsub : ∀ c : ℂ, Differentiable ℂ fun t : ℂ => t + c := fun c => differentiable_id.add_const c
  refine Ai.nice_automorphicInduction_datum (le_refl k) T l (paddingConverseDatum T.S A) (A + 2) (fun t => a (t + -(A : ℂ))) (fun t => b (t + -(A : ℂ)))
    (hbd.comp (dsub _)) (fun e => hb0 (funext fun t => by simpa using congrFun e (t + A))) conjPlace_conjPlace₂ qv_conjPlace_eq f z₀
    (fun w t => gam (localComponentClass τ₀ w) (ch 1) (ψv w) (t + -(A : ℂ))) 1 fun τ z hz => ?_
  obtain ⟨Δ, D1, D2, D3⟩ := cl_S hT h₀ hz
  obtain ⟨P0, Pd0, ε0, J⟩ := Ai.localFactors_ex' glob τ (one k) pos one_pos
  obtain ⟨f0, fd0, F, d1, p1, d2, e1, fe, e3, e4⟩ := functional_equation_tensor_one glob hS hP hE hN pos h1 hz.1 (hGam τ z hz) J
  have hb2 : ∀ s : ℂ, A + 2 ≤ s.re → 2 ≤ (s + -(A : ℂ)).re ∧ 2 ≤ (s + (A : ℂ)).re := fun s hs => by
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]; constructor <;> linarith
  have hS' : T.S.biUnion (ov (le_refl k)) = T.S := Finset.ext fun w => by
    simp only [Finset.mem_biUnion, placesOver_refl₅, Finset.mem_singleton]
    exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨w, h, rfl⟩⟩
  refine ⟨fun t => f0 (t + -(A : ℂ)), fun t => fd0 (t + A), fun w => Ld.sh w (-(A : ℂ)) (P0 w),
    fun w => Ld.sh w A (Pd0 w), fun w t => ε0 w (t + -(A : ℂ)), F, fun _ => 1, Δ, d1.comp (dsub _), ?_, d2.comp (dsub _),
    fun s hs => ?_, Eventually.of_forall fun s => ?_, fun w hw s => e3 w hw _, fun w => ⟨?_, fun s => (e4 w).2 _⟩,
    fun _ => one_ne_zero, by simp, fun P Pd ε hL v hv s => ?_, by simp, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · simpa [sub_eq_add_neg] using poly_sh p1 (-A)
  · obtain ⟨g1, g2⟩ := hb2 s hs
    obtain ⟨x1, -, -, x4⟩ := e1 _ g1
    obtain ⟨-, y2, y3, y4⟩ := e1 _ g2
    simp only [Ld.evalQPowNeg_shift]
    exact ⟨x1, y2, y3, fun w _ => ⟨(x4 w).1, (y4 w).2⟩⟩
  · have e : (1 - s) + -(A : ℂ) = 1 - (s + A) := by ring
    simp only [e]
    exact fe _
  · exact (e4 w).1.comp (dsub _).continuous
  · have hv' := hv
    have hg := ((paddingConverseDatum T.S A).gen v hv).1 _ (Multiset.mem_singleton_self _)
    obtain ⟨q1, q2, q3⟩ := loc_eq hS τ pos J v _ hg.2 (hL v hv _ (Multiset.mem_singleton_self _))
    simp only [paddingConverseDatum, Multiset.map_singleton, Multiset.prod_singleton, placesOver_refl₅, Finset.prod_singleton, one_mul]
    rw [q1, q2, q3]
    simp
  · rw [placeUnder_refl₃] at hw ⊢; exact D1 _ hw
  · rw [placeUnder_refl₃] at hw ⊢
    have := D2 _ hw
    rwa [conjPlace_conjPlace₂] at this
  · rw [hS'] at hw
    refine MeromorphicEq.of_eq fun t => ?_
    have g := (gammaData_trivial_char hS τ pos J w).gam (CuspFormLocalComponents₂.psi_good w)
    have g2 := congrFun g (t + -(A : ℂ))
    obtain ⟨-, e⟩ := D3 w hw
    rw [e, hf w hw] at g2
    simp only [Ld.evalQPowNeg_shift]
    rw [show (1 - t) + (A : ℂ) = 1 - (t + -(A : ℂ)) by ring]
    exact g2.symm
end Pn
end BaseChangeAndInduction
end
end
section
namespace BaseChangeAndInduction
theorem padNice (glob : Glob) (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) (hF : RankinSelbergTheory.GlobalFunctionalEquation₂) (hT : TwistComponentsAgree) :
    PadNice := Pn.padNice glob hS hP hE hN hF hT
theorem epsFin (glob : Glob) (hS : RankinSelbergTheory.Sha) : EpsFin := Pn.epsFin glob hS
end BaseChangeAndInduction
end
