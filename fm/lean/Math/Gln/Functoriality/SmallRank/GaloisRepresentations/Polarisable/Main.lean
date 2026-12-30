import Gln.Functoriality.SmallRank.GaloisRepresentations.Polarisable.Twists
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.RankOneForms
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.RamifiedCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ModelOverSubfield
import Gln.Functoriality.SmallRank.Statements.GaloisRepresentations.Polarisable
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.PrescribedNorm
import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.PadicWeight
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.Rationality
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.TraceField
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FrobeniusElements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.IndexTwoSubgroups
import Gln.Functoriality.SmallRank.Statements.GaloisRepresentations.HeckePolynomialRationality
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.QuadraticFields
import Gln.Functoriality.SmallRank.Assembly.UnitaryGroups.GaloisRepresentations
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.FromTwistedTraceFormula
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.Main
section
open NumberField Filter Polynomial
open scoped Classical
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt Hecke incl)
open AutomorphicTensorProduct (sat satI und fd)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.PolarisableRepresentation
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
theorem step_rep (hW : WeakGaloisRepresentationsOfCuspForms) {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyReal k] [IsCMField k'] {s σ η}
    (C : CycExt k k' 2 s σ η) (h2 : (Gal k').relIndex (Gal k) = 2) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ} (hN : 0 < N)
    {P : Cusp k (Fin N)} (uP : P.Unitary) {e : ℤ}
    (hreg : ∀ τ, Multiset.card (P.inf τ) = N ∧ (P.inf τ).Nodup ∧ ∀ z ∈ P.inf τ, ∃ m : ℤ, z + (e : ℂ) / 2 = m + ((N : ℂ) - 1) / 2)
    {χ : Hecke k} (hu : ∀ x, ‖(χ.χ x : ℂ)‖ = 1) {ε : ℤ} (hs : ∀ w : RP k, χ.re w (-1) = (-1) ^ ε) (hd : P.dual.tw χ = P)
    (hv : ∃ v, (P.loc v).Sph ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1) (T : Finset (AutomorphicTensorProduct.Pl k'))
    (hT : ∀ w ∈ T, AutomorphyLiftingStatement.conjPlace k' w ≠ w ∧ (P.loc (und C.le w)).Sph) :
    ∃ (r' : Rep N (Ol p)) (U : AutomorphicTensorProduct.Pl k' → Prop), IsRep (Gal k') r' ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k') (gen r') ∧ (∀ᶠ w in cofinite, U w) ∧ (∀ w ∈ T, U w) ∧
      ∀ (w : AutomorphicTensorProduct.Pl k') (v : UnitarySimilitudeShimura.Over k' w), w ∉ ovP k' p → U w → (P.loc (und C.le w)).Sph → fd C.le w = 1 → SymplecticTransfer.qv w = SymplecticTransfer.qv (und C.le w) →
        UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' v.P r' (NormalisedFrobeniusPolynomial N e (und C.le w) (sat (P.loc (und C.le w)))) := by
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  obtain ⟨P', uP', W, hinf, bc⟩ := exists_baseChange_lift_of_ramified C hN uP hv
  have hp : ∀ (w : RP k) (y : ℝˣ), 0 < (y : ℝ) → χ.re w y = 1 := by
    have rel : P'.cj (IsCMField.complexConj k').toRingEquiv = P'.dual.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le χ) :=
      GaloisRepBaseChangeInduction.rel_tw hN uP' (fun x => hu _) ((s12 I C.le hN uP uP' W h2 hd bc).mono fun w t =>
        ⟨_, _, t.1, rfl, t.2.1, t.2.2.1.trans t.2.2.2.2.symm, t.2.2.2.1, rfl⟩)
    refine GaloisRepBaseChangeInduction.pos_of C.le hN hu rel (fun τ z hz => ?_) (fun τ c => ?_)
    · rw [hinf] at hz
      obtain ⟨m, hm⟩ := (hreg _).2.2 z hz
      have := congrArg Complex.im hm
      simpa using this
    · rw [hinf] at c
      have := (hreg (τ.comp (incl C.le))).1
      rw [c] at this
      simp at this
      omega
  obtain ⟨θ, uθ, tθ, nθ, rθ⟩ := UnitaryTraceFormula.theta C.le h2 χ hu ε hs hp e T fun w hw =>
    ⟨(hT w hw).1, fun _ => (chi_unr I hN uP hd (hT w hw).2).1⟩
  obtain ⟨uQ, cQ⟩ := twist_unitary_and_conjSelfDual I C.le hN uP uP' W h2 hd bc uθ rθ
  have ra := regularAlgebraic_twist_of_baseChange C.le hreg hinf tθ
  obtain ⟨r₁, g1, g2, -, g3⟩ := hW k' p ι N (P'.tw θ) hN ⟨ra, cQ⟩
  let Ψ : Hecke k' := (θ.pow (-1)).hmul (Hecke.abs k' ((e : ℂ) / 2))
  have Ψv : ∀ x, (Ψ.χ x : ℂ) = ((θ.χ x : ℂ))⁻¹ * (abI x : ℂ) ^ ((e : ℂ) / 2) := fun x => by
    show (((θ.χ x) ^ (-1 : ℤ) * (Hecke.abs k' ((e : ℂ) / 2)).χ x : ℂˣ) : ℂ) = _
    rw [Units.val_mul, zpow_neg_one, Units.val_inv_eq_inv_val]
    rfl
  obtain ⟨f, f1, f2, f3⟩ := nu_ex ι Ψ (fun _ => e) (fun _ => 0) (fun i z => by
    have n0 : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 z.ne_zero
    have t1 : (θ.χ ((1, Pi.mulSingle i z), 1) : ℂ) = (UnramifiedReciprocity.sI z ^ e : ℂˣ) := congrArg Units.val (tθ i z)
    rw [Ψv, ideleNorm_complexIdele, t1, half_z (norm_pos_iff.2 z.ne_zero), Units.val_zpow_eq_zpow_val, UnramifiedReciprocity.val_normDivSelf, zpow_zero, mul_one, ← inv_zpow, inv_div,
      div_zpow, div_mul_cancel₀ _ (zpow_ne_zero _ (by exact_mod_cast n0))])
  refine ⟨UnitarySimilitudeShimura.E.tw f r₁, θ.Unr, UnitarySimilitudeShimura.E.isRep_tw f r₁ g1 f1 f2, UnitarySimilitudeShimura.E.semisimple_twist₂ f r₁ g2, LocalCoefficients.BaseChangeRankOne.unr_ae θ, nθ, fun w v hw uw sw f1' hq => ?_⟩
  have hUΨ : Ψ.Unr w := fun x hx => Units.ext (by
    have t1 : (θ.χ (localIdeleEmbedding₂ w x) : ℂ) = 1 := by
      have := uw x hx
      rw [Hecke.loc_apply] at this
      rw [this]; rfl
    rw [Hecke.loc_apply, Ψv, t1, ideleNorm_localIdeleInclusion, hx]
    simp)
  obtain ⟨s1, s2⟩ := bc w sw
  obtain ⟨t1, t2⟩ := sph_tw I hN uP' s1 uw
  have h3 := g3 w v hw t1
  obtain ⟨i1, i2⟩ := f3 w v hw hUΨ
  set a := sat (P.loc (und C.le w)) with ha
  have sa : sat (P'.loc w) = a := by rw [s2, f1']; simp
  have q0 : 0 < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ w
  set A : ℂ := ((√(SymplecticTransfer.qv w) : ℝ) : ℂ) ^ ((N : ℤ) - 1 - e) with hA
  have A0 : A ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 q0).ne')
  set Q : ℂ := (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) with hQ
  set t : ℂ := (θ.loc w (SymplecticTransfer.unif w) : ℂ) with ht
  have t0 : t ≠ 0 := Units.ne_zero _
  have pol1 : NormalisedFrobeniusPolynomial N e (und C.le w) a = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (a.map (A * ·)) := by
    simp only [NormalisedFrobeniusPolynomial, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map, Function.comp_def]
    rw [← hq]
  have pol2 : NormalizedHeckePolynomial N w (sat ((P'.tw θ).loc w)) = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((a.map (A * ·)).map ((Q * t / A) * ·)) := by
    rw [t2, sa]
    simp only [NormalizedHeckePolynomial, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map, Function.comp_def]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun α _ => ?_)
    have e4 : Q * (α * t) = Q * t / A * (A * α) := by field_simp
    rw [e4]
  rw [pol1]
  refine frob_m ι f r₁ _ (Q * t / A) (by rw [← pol2]; exact h3) i1 fun φ hφ => ?_
  rw [i2 φ hφ, Hecke.loc_apply, Ψv, ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, ← Hecke.loc_apply]
  have e3 := half_pow q0 e N
  rw [← hA, ← hQ] at e3
  rw [← ht]
  generalize ((((SymplecticTransfer.qv w)⁻¹ : ℝ) : ℂ)) ^ ((e : ℂ) / 2) = B at e3 ⊢
  have e5 : t⁻¹ * B * (Q * t / A) = (B * Q) / A := by field_simp
  rw [e5, e3, div_self A0]
end UnitaryTraceFormula.PolarisableRepresentation
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt Hecke)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace PolarisableRepresentation
open GaloisPatchingTotallyReal
def FrobeniusPolynomialUnderPrime {k : Fld} [NumberField k] (N : ℕ) (e : ℤ) (Pi : Cusp k (Fin N)) (Q : Ideal Zb) : ℂ[X] :=
  if h : ∃ (w : Pl k), ∃ v : UnitarySimilitudeShimura.Over k w, v.P = Q then NormalisedFrobeniusPolynomial N e h.choose (AutomorphicTensorProduct.sat (Pi.loc h.choose)) else 0
theorem hq_eq (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] (N : ℕ) (e : ℤ) (Pi : Cusp k (Fin N)) {w : Pl k}
    (v : UnitarySimilitudeShimura.Over k w) : FrobeniusPolynomialUnderPrime N e Pi v.P = NormalisedFrobeniusPolynomial N e w (AutomorphicTensorProduct.sat (Pi.loc w)) := by
  have h : ∃ (w : Pl k), ∃ v' : UnitarySimilitudeShimura.Over k w, v'.P = v.P := ⟨w, v, rfl⟩
  obtain ⟨v', hv'⟩ := h.choose_spec
  have e' : h.choose = w := (hL.2.2.1 k).2.1 _ _ v' v hv'
  rw [FrobeniusPolynomialUnderPrime, dif_pos h, e']
def gP (k : Fld) [NumberField k] (Q : Ideal Zb) : Pl k :=
  if h : ∃ (w : Pl k), ∃ v : UnitarySimilitudeShimura.Over k w, v.P = Q then h.choose else Classical.arbitrary _
theorem placeUnder_eq_of_over (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) : gP k v.P = w := by
  have h : ∃ (w : Pl k), ∃ v' : UnitarySimilitudeShimura.Over k w, v'.P = v.P := ⟨w, v, rfl⟩
  obtain ⟨v', hv'⟩ := h.choose_spec
  rw [gP, dif_pos h]
  exact (hL.2.2.1 k).2.1 _ _ v' v hv'
theorem int_tr (hW : WeakGaloisRepresentationsOfCuspForms) {k : Fld} [NumberField k] [IsTotallyReal k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ} (hN : 0 < N)
    {Pi : Cusp k (Fin N)} (uP : Pi.Unitary) {e : ℤ}
    (hreg : ∀ τ, Multiset.card (Pi.inf τ) = N ∧ (Pi.inf τ).Nodup ∧ ∀ z ∈ Pi.inf τ, ∃ m : ℤ, z + (e : ℂ) / 2 = m + ((N : ℂ) - 1) / 2)
    {χ : Hecke k} (hu : ∀ x, ‖(χ.χ x : ℂ)‖ = 1) {ε : ℤ} (hs : ∀ w : AutomorphicRepresentationsGL.RP k, χ.re w (-1) = (-1) ^ ε) (hd : Pi.dual.tw χ = Pi) :
    ∃ r : Rep N (Ol p), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧ ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p → (Pi.loc w).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalisedFrobeniusPolynomial N e w (AutomorphicTensorProduct.sat (Pi.loc w))) := by
  have hL : PlaceSplittingProperties := pLC
  have hC := hL.2.2.1 k
  have hG : BaseChangeAndInduction.Glob := CyclicBaseChange.Top.inn.glob
  obtain ⟨Q₀, hQ₀⟩ := Ideal.exists_maximal Zb
  obtain ⟨w₀, -, -⟩ := hC.1 Q₀ hQ₀
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hcof⟩ := hG k N Pi w₀ hN
  have hfin : {w : Pl k | ¬ (Pi.loc w).Sph}.Finite := Filter.eventually_cofinite.1 hcof
  obtain ⟨T₀, hT1, hT2, hT3⟩ := hC.2.2.2.2 _ hfin
  have hpr : ∀ Q : Ideal Zb, ∃ l : ℕ, Q.IsMaximal → l.Prime ∧ (l : Zb) ∈ Q := by
    intro Q
    by_cases hQ : Q.IsMaximal
    · obtain ⟨w, v, rfl⟩ := hC.1 Q hQ
      obtain ⟨T, h1, h2, -⟩ := hC.2.2.2.2 {w} (Set.finite_singleton w)
      obtain ⟨l, hl, hlw⟩ := h2 w rfl
      exact ⟨l, fun _ => ⟨h1 l hl, (hC.2.2.2.1 w v l).1 hlw⟩⟩
    · exact ⟨0, fun h => absurd h hQ⟩
  choose f hf using hpr
  obtain ⟨r, h1, h2, h3⟩ := patching_holds k p ι N (FrobeniusPolynomialUnderPrime N e Pi) (SphericalPrimesAway Pi p) (by
    intro B X hX hGX
    obtain ⟨k', i1, i2, m, δ, η, q⟩ := qFT k (B.image f) T₀ X hX hGX
    obtain ⟨s, σ, C⟩ := q.cyc
    obtain ⟨v, hmv, x, hx, hne⟩ := q.ram
    have hC' := hL.2.2.1 k'
    have hsq : δ ^ 2 = -(m : Qb) := by
      have := q.sq
      simpa using this
    have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, q.pr.1.pos, hsq, rfl⟩
    have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
      intro y hy
      rw [Set.mem_singleton_iff.1 hy]
      exact q.mem)
    let T : Finset (Pl k') := (B.filter fun Q => Q ∈ SphericalPrimesAway Pi p ∧ Q.IsMaximal).image (gP k')
    have hT : ∀ w ∈ T, AutomorphyLiftingStatement.conjPlace k' w ≠ w ∧ (Pi.loc (AutomorphicTensorProduct.und C.le w)).Sph := by
      intro w hw
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨hB, hG', hM⟩ := Finset.mem_filter.1 hQ |>.imp_right id |> fun t => (⟨t.1, t.2.1, t.2.2⟩ : _ ∧ _ ∧ _)
      obtain ⟨w', v', rfl⟩ := hC'.1 Q hM
      obtain ⟨⟨u, hu'⟩, -, -⟩ := hL.2.2.2 k k' C.le w' v'
      rw [placeUnder_eq_of_over hL v']
      have h8 := q.spl _ (Finset.mem_image_of_mem f hB) (hf _ hM).1 _ hM (hf _ hM).2
      have h9 := hL.2.1 k' _ w' v' iq hE0
      exact ⟨h9.2 (h9.1 h8), (spherical_of_mem_sphericalPrimesAway hL hG' _ u hu').1⟩
    obtain ⟨r', U, a1, a2, a3, a4, a5⟩ := step_rep hW C q.idx ι hN uP hreg hu hs hd
      ⟨v, sph_m q.pr hT1 hT2 hmv, x, hx, hne⟩ T hT
    obtain ⟨T₁, -, -, hT₃⟩ := hC'.2.2.2.2 _ (Filter.eventually_cofinite.1 a3)
    refine ⟨k', i1, r', insert p (T₀ ∪ T₁), C.le, q.idx, q.dis, a1, a2, ?_, ?_⟩
    · intro Q hQ hOff hDec
      obtain ⟨w', v', rfl⟩ := hC'.1 Q hQ
      obtain ⟨⟨u, hu'⟩, h2', -⟩ := hL.2.2.2 k k' C.le w' v'
      have hsp : (Pi.loc (AutomorphicTensorProduct.und C.le w')).Sph := by
        by_contra hn
        refine hT3 _ u ?_ hn
        rw [hu']
        exact fun l hl hlp => hOff l (Finset.mem_insert_of_mem (Finset.mem_union_left _ hl)) hlp
      have hU : U w' := by
        by_contra hn
        refine hT₃ _ v' (fun l hl hlp => hOff l (Finset.mem_insert_of_mem (Finset.mem_union_right _ hl)) hlp) hn
      have hnp : w' ∉ ovP k' p := fun h => hOff p (Finset.mem_insert_self _ _) Fact.out (((hL.2.2.1 k').2.2.2.1 w' v' p).1 h)
      obtain ⟨hf1, hq1⟩ := h2' (inf_le_left.trans hDec)
      have := a5 w' v' hnp hU hsp hf1 hq1
      rw [← hu', hq_eq hL N e Pi u, hu']
      exact this
    · intro Q hB' hG' hQ
      obtain ⟨w', v', rfl⟩ := hC'.1 Q hQ
      obtain ⟨⟨u, hu'⟩, h2', -⟩ := hL.2.2.2 k k' C.le w' v'
      have h4 := spherical_of_mem_sphericalPrimesAway hL hG' _ u hu'
      have hsa : SplitAt v'.P k k' :=
        q.at' _ (q.spl _ (Finset.mem_image_of_mem f hB') (hf _ hQ).1 _ hQ (hf _ hQ).2)
      have hU : U w' := a4 w' (Finset.mem_image.2 ⟨v'.P, Finset.mem_filter.2 ⟨hB', hG', hQ⟩, placeUnder_eq_of_over hL v'⟩)
      have hnp : w' ∉ ovP k' p := fun h => h4.2 (((hL.2.2.1 k').2.2.2.1 w' v' p).1 h)
      obtain ⟨hf1, hq1⟩ := h2' hsa
      refine ⟨hsa, ?_⟩
      have := a5 w' v' hnp hU h4.1 hf1 hq1
      rw [← hu', hq_eq hL N e Pi u, hu']
      exact this)
  refine ⟨r, h1, h2, fun w v hw hsp => ?_⟩
  have := h3 _ ⟨w, v, rfl, hsp, hw⟩ v.max
  rwa [hq_eq hL N e Pi v] at this
end PolarisableRepresentation
end UnitaryTraceFormula
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryTraceFormula
namespace PolarisableRepresentation
open CharactersWithLocalConditions (Fld Qb)
open AutomorphyLiftingStatement (Ql Ol gen IsRep IsHom)
open AutomorphicRepresentationsGL (Cusp Hecke RP)
open HilbertGaloisRepresentation.ContragredientRepresentation (T T_mem T_surj T_cont T_mem_Ine_inf_Gal T_frob PrimeImageInClosure under_Pm_eq isMaximal_of_under_eq)
open WeakGaloisSubfieldModel (rho rho_cont isSemisimpleRepresentation_rho)
section
variable {F : Type} [Field F] [NumberField F] {L : Fld} [NumberField L] (e : F ≃+* L)
  (E : AlgebraicClosure F ≃+* Qb)
  (h : ∀ a, E (algebraMap F (AlgebraicClosure F) a) = algebraMap L Qb (e a))
  {l N : ℕ} [Fact l.Prime] (R : AutomorphyLiftingStatement.Rep N (Ol l))
theorem loc_e (ι : Ql l ≃+* ℂ) {Pc : Cusp L (Fin N)} (hR : IsHom (CharactersWithLocalConditions.Gal L) R) (ee : ℤ)
    (hF : ∀ (w : RamanujanSelberg.Pl L) (o : UnitarySimilitudeShimura.Over L w), w ∉ ovP L l → (Pc.loc w).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L o.P R (NormalisedFrobeniusPolynomial N ee w (AutomorphicTensorProduct.sat (Pc.loc w))))
    {v : RamanujanSelberg.Pl F} (a : Multiset ℂ) (hl : (l : 𝓞 F) ∉ v.asIdeal) (hs : (Pc.loc (AutomorphicRepresentationsGL.plE e.symm v)).Sph)
    (ha : AutomorphicTensorProduct.sat (Pc.loc (AutomorphicRepresentationsGL.plE e.symm v)) = a) :
    (∀ P' : Ideal (𝓞 (AlgebraicClosure F)), P'.IsPrime → P'.LiesOver v.asIdeal →
      ∀ σ : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ∈ P') → rho e E h R hR σ = 1) ∧
    ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, (rho e E h R hR (Φ.σ : Gal(AlgebraicClosure F/F))⁻¹).val.charpoly.map
      (ι : Ql l →+* ℂ) = (a.map fun α => X - C ((√(RamanujanSelberg.q v) : ℂ) ^ ((N : ℤ) - 1 - ee) * α)).prod := by
  have hv : AutomorphicRepresentationsGL.plE e.symm v = ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv e) v := HilbertGaloisRepresentation.ContragredientRepresentation.placeEquiv_eq_mapRingEquiv e.symm v
  have hw : AutomorphicRepresentationsGL.plE e.symm v ∉ ovP L l := fun hm => hl (by
    have := (AutomorphicRepresentationsGL.over_placeTransport e.symm v (l : 𝓞 L)).1 hm
    rwa [map_natCast] at this)
  have key : ∀ P' : Ideal (𝓞 (AlgebraicClosure F)), P'.IsPrime → P'.LiesOver v.asIdeal →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L (PrimeImageInClosure E P') R (NormalisedFrobeniusPolynomial N ee (AutomorphicRepresentationsGL.plE e.symm v) a) := fun P' hp hl' => by
    have hu := under_Pm_eq e E h hv P' hl'
    have hm := isMaximal_of_under_eq (PrimeImageInClosure E P') hu
    have := hF _ ⟨PrimeImageInClosure E P', hm, hu.symm⟩ hw hs
    rwa [ha] at this
  refine ⟨fun P' hp hl' σ hσ => ?_, fun Φ => ?_⟩
  · have h1 := (key P' hp hl').1 _ (T_mem_Ine_inf_Gal e E h P' σ hσ)
    show gen R (T e E h σ) = 1
    simp [gen, h1]
  · have h2 := (key Φ.P Φ.prime Φ.lies).2 _ (T_frob e E h hv Φ)
    have e3 : (rho e E h R hR (Φ.σ : Gal(AlgebraicClosure F/F))⁻¹).val = (gen R (T e E h Φ.σ)⁻¹).val := by
      show (gen R (T e E h _)).val = _
      rw [map_inv]
    rw [e3]
    refine h2.trans ?_
    have hq : SymplecticTransfer.qv (AutomorphicRepresentationsGL.plE e.symm v) = RamanujanSelberg.q v := (AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (AutomorphicRepresentationsGL.over_placeTransport e.symm v)).symm
    rw [NormalisedFrobeniusPolynomial, hq]
end
end PolarisableRepresentation
open PolarisableRepresentation SelfDualSubfieldModel WeakGaloisSubfieldModel in
theorem galPolTR_of (g : WeakGaloisRepresentationsOfCuspForms) : GaloisRepPolarisableTotallyReal := by
  intro K _ _ _ f e χ l _ ι hr hc hrel
  obtain ⟨L, nf, eq, E, h⟩ := HilbertGaloisRepresentation.ContragredientRepresentation.exists_pair K
  have tr : IsTotallyReal L := IsTotallyReal.ofRingEquiv eq
  obtain ⟨P, hU, hs, hi⟩ := SelfDualSubfieldModel.model1 eq f
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have hreg : ∀ τ : L →+* ℂ, Multiset.card (P.inf τ) = f.n ∧ (P.inf τ).Nodup ∧
      ∀ z ∈ P.inf τ, ∃ m : ℤ, z + (e : ℂ) / 2 = m + ((f.n : ℂ) - 1) / 2 := fun τ => by
    obtain ⟨l₀, h1, h2, h3⟩ := hr (τ.comp (eq : K →+* L))
    have e1 := hi _ l₀ h1
    have e2 : (τ.comp (eq : K →+* L)).comp (eq.symm : L →+* K) = τ := by ext x; simp
    rw [e2] at e1
    rw [e1]
    exact ⟨RamanujanSelberg.ParameterCardinality.inf_card h1, h2, h3⟩
  obtain ⟨ω, uω, sω, lω⟩ := GaloisRepBaseChangeInduction.hecke_of hc.1
  obtain ⟨s, hsg⟩ := hc.2
  let ωL : AutomorphicRepresentationsGL.Hecke L := GaloisRepBaseChangeInduction.tr eq.symm ω
  have uL : ∀ x, ‖(ωL.χ x : ℂ)‖ = 1 := fun x => uω _
  have vre : ∀ w : AutomorphicRepresentationsGL.RP L, ((ωL.re w (-1) : ℂˣ) : ℂ) = s := fun w => by
    rw [GaloisRepBaseChangeInduction.tr_re]
    exact sω _ s (hsg _ _)
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ, ∀ w : AutomorphicRepresentationsGL.RP L, ωL.re w (-1) = (-1) ^ ε := by
    by_cases hn : Nonempty (AutomorphicRepresentationsGL.RP L)
    · obtain ⟨w₀⟩ := hn
      have sq : (ωL.re w₀ (-1)) ^ 2 = 1 := by
        rw [← map_pow]
        simp
      rcases AutomorphicRepresentationsGL.sq_eq_one_iff_of_ne_zero_unit sq with e1 | e1
      · exact ⟨0, fun w => Units.ext (by rw [vre, ← vre w₀, e1]; simp)⟩
      · exact ⟨1, fun w => Units.ext (by rw [vre, ← vre w₀, e1]; simp)⟩
    · exact ⟨0, fun w => (hn ⟨w⟩).elim⟩
  have hd : P.dual.tw ωL = P := by
    have u1 : (P.dual.tw ωL).Unitary := by
      obtain ⟨v⟩ : Nonempty (AutomorphicTensorProduct.Pl L) := inferInstance
      exact ((I.glob L f.n P.dual v f.pos).2.2.2.2.2.2.2.1 ωL).2 uL hU.dual
    refine PolarisedDeformation.kb2.cusp_injective_isobaric_singleton (BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ L _ _ (PolarisedDeformation.kb2.unitary_isobaric_singleton₂ f.pos u1) (PolarisedDeformation.kb2.unitary_isobaric_singleton₂ f.pos hU) ?_)
    filter_upwards [(AutomorphicRepresentationsGL.plE eq.symm).symm.injective.tendsto_cofinite.eventually hrel] with w hw
    obtain ⟨a, c, s1, s2, s3⟩ := hw
    obtain ⟨p1, p2⟩ := hs _ a s1
    obtain ⟨u1', u2⟩ := lω _ c s2
    obtain ⟨t1, t2⟩ := GaloisRepBaseChangeInduction.tr_unr eq.symm u1'
    rw [Equiv.apply_symm_apply] at p1 p2 t1 t2
    have sd := BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp P f.pos hU w p1
    have st := PolarisableRepresentation.sph_tw I f.pos hU.dual sd.1 t1
    simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
    show AutomorphicTensorProduct.sat ((P.dual.tw ωL).loc w) = AutomorphicTensorProduct.sat (P.loc w)
    have t3 : ((ωL.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) = c := by
      rw [← u2]
      exact congrArg Units.val t2
    rw [st.2, sd.2, p2, t3, Multiset.map_map]
    conv_rhs => rw [← s3]
    exact Multiset.map_congr rfl fun z _ => mul_comm _ _
  obtain ⟨R, hR, hS, hF⟩ := int_tr g ι f.pos hU hreg uL hε hd
  refine ⟨rho eq E h R hR.1, rho_cont eq E h R hR, isSemisimpleRepresentation_rho eq E h R hR.1 hS, fun v a hl ha => ?_⟩
  obtain ⟨p, q⟩ := hs v a ha
  exact loc_e eq E h R ι hR.1 e (fun w o hw hw' => hF w o hw hw') a hl p q
end UnitaryTraceFormula
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisRepBaseChangeInduction
open CharactersWithLocalConditions (Fld Qb)
open AutomorphyLiftingStatement (Ql Ol gen IsRep IsHom)
open AutomorphicRepresentationsGL (Cusp Hecke CP RP)
open HilbertGaloisRepresentation.ContragredientRepresentation (T T_mem T_surj T_cont T_mem_Ine_inf_Gal T_frob PrimeImageInClosure under_Pm_eq isMaximal_of_under_eq)
open WeakGaloisSubfieldModel (rho rho_cont isSemisimpleRepresentation_rho)
theorem cpow_half_eq_sqrt_zpow (N : ℕ) (e : ℤ) {q : ℝ} (hq : 0 ≤ q) :
    (q : ℂ) ^ (((N : ℂ) - 1 - e) / 2) = ((√q : ℝ) : ℂ) ^ ((N : ℤ) - 1 - e) := by
  have h : ((N : ℂ) - 1 - e) / 2 = (((N : ℤ) - 1 - e : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.cpow_int_mul, ← Complex.ofReal_cpow hq, ← Real.sqrt_eq_rpow]
theorem complexCharacter_neg_zero_eq_zpow (e : ℤ) (y : ℂˣ) : AutomorphicRepresentationsGL.chC (-e) 0 y = (UnramifiedReciprocity.sI y ^ e : ℂˣ) := by
  have y0 := y.ne_zero
  rw [Units.val_zpow_eq_zpow_val, UnramifiedReciprocity.val_normDivSelf, AutomorphicRepresentationsGL.chC]
  simp only [mul_zero, Complex.cpow_zero, mul_one]
  rw [zpow_neg, ← inv_zpow]
  congr 1
  rw [inv_div]
theorem regularAlgebraic_twist_of_half_integral {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} {e : ℤ} {P : Cusp k (Fin N)}
    (hreg : ∀ τ, Multiset.card (P.inf τ) = N ∧ (P.inf τ).Nodup ∧ ∀ z ∈ P.inf τ, ∃ m : ℤ, z + (e : ℂ) / 2 = m + ((N : ℂ) - 1) / 2)
    {θ : Hecke k} (hθ : ∀ (i : CP k) (z : ℂˣ), θ.χ (AutomorphicRepresentationsGL.iC i z) = UnramifiedReciprocity.sI z ^ e) : (P.tw θ).IsRegularAlgebraic := by
  have hco : ∀ (w : CP k) (y : ℂˣ), (θ.co w y : ℂ) = AutomorphicRepresentationsGL.chC (-e) 0 y := fun w y => by
    rw [complexCharacter_neg_zero_eq_zpow, ← hθ]; rfl
  have T : ∀ τ, Multiset.card ((P.tw θ).inf τ) = N ∧ ((P.tw θ).inf τ).Nodup ∧
      ∀ x ∈ (P.tw θ).inf τ, ∃ n : ℤ, x = n + ((N : ℂ) - 1) / 2 := fun τ => by
    obtain ⟨i, rfl | rfl⟩ := TwistInfinitesimalCharacter.emb_cases' τ
    · rw [(TwistInfinitesimalCharacter.inf_tw P θ (-e) hco i).1]
      obtain ⟨a, b, c⟩ := hreg (AutomorphicRepresentationsGL.coE i)
      refine ⟨by rw [Multiset.card_map, a], Multiset.Nodup.map (add_left_injective _) b, fun x m' => ?_⟩
      obtain ⟨y, my, rfl⟩ := Multiset.mem_map.1 m'
      obtain ⟨n, hn⟩ := c y my
      refine ⟨n - e, ?_⟩
      push_cast
      linear_combination hn
    · rw [(TwistInfinitesimalCharacter.inf_tw P θ (-e) hco i).2]
      obtain ⟨a, b, c⟩ := hreg (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))
      refine ⟨by rw [Multiset.card_map, a], Multiset.Nodup.map (sub_left_injective) b, fun x m' => ?_⟩
      obtain ⟨y, my, rfl⟩ := Multiset.mem_map.1 m'
      obtain ⟨n, hn⟩ := c y my
      refine ⟨n, ?_⟩
      push_cast
      linear_combination hn
  choose a ha1 ha2 using fun τ => TwistInfinitesimalCharacter.exists_wt ((P.tw θ).inf τ) (T τ).1 (T τ).2.1 (T τ).2.2
  exact ⟨a, fun τ => ⟨ha1 τ, ha2 τ⟩⟩
theorem conj_twist_eq_dual {k F : Fld} [NumberField k] [IsCMField k] [NumberField F] (h : F ≤ k) {N : ℕ} {P : Cusp k (Fin N)} {χ : Hecke F} {θ : Hecke k}
    (rel : P.cj (IsCMField.complexConj k).toRingEquiv = P.dual.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ))
    (hθ : ∀ x, θ.χ x * θ.χ (UnramifiedReciprocity.cI k x) * (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).χ x = 1) :
    (P.tw θ).cj (IsCMField.complexConj k).toRingEquiv = (P.tw θ).dual := by
  rw [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.cusp_conj_twist, rel, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_tw, AutomorphicRepresentationsGL.dual_tw]
  congr 1
  refine Hecke.ext' fun x => ?_
  show (((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).χ x * θ.χ (AutomorphicRepresentationsGL.cjI _ x) : ℂˣ) : ℂ) = (((θ.χ x) ^ (-1 : ℤ) : ℂˣ) : ℂ)
  rw [← CMHeckeCharacter.ideleConj_eq_transport, zpow_neg_one]
  refine congrArg _ (eq_inv_of_mul_eq_one_left ?_)
  rw [← hθ x]
  ac_rfl
section
variable {F : Type} [Field F] [NumberField F] {L : Fld} [NumberField L] (e : F ≃+* L)
  (E : AlgebraicClosure F ≃+* Qb)
  (h : ∀ a, E (algebraMap F (AlgebraicClosure F) a) = algebraMap L Qb (e a))
  {l N : ℕ} [Fact l.Prime] (R : AutomorphyLiftingStatement.Rep N (Ol l))
theorem inertia_and_frobenius_charpoly_at_place [IsCMField L] (ι : Ql l ≃+* ℂ) {Pc : Cusp L (Fin N)} (hR : IsHom (CharactersWithLocalConditions.Gal L) R) (hN : 0 < N) (eI : ℤ)
    (hF : ∀ (w : RamanujanSelberg.Pl L) (o : UnitarySimilitudeShimura.Over L w), w ∉ ovP L l → (Pc.loc w).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L o.P R (ShiftedHeckePolynomial eI N w (AutomorphicTensorProduct.sat (Pc.loc w))))
    {v : RamanujanSelberg.Pl F} (a : Multiset ℂ) (hl : (l : 𝓞 F) ∉ v.asIdeal) (hs : (Pc.loc (AutomorphicRepresentationsGL.plE e.symm v)).Sph)
    (ha : AutomorphicTensorProduct.sat (Pc.loc (AutomorphicRepresentationsGL.plE e.symm v)) = a) :
    (∀ P' : Ideal (𝓞 (AlgebraicClosure F)), P'.IsPrime → P'.LiesOver v.asIdeal →
      ∀ σ : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ∈ P') → rho e E h R hR σ = 1) ∧
    ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, (rho e E h R hR (Φ.σ : Gal(AlgebraicClosure F/F))⁻¹).val.charpoly.map
      (ι : Ql l →+* ℂ) = (a.map fun α => X - C ((√(RamanujanSelberg.q v) : ℂ) ^ ((N : ℤ) - 1 - eI) * α)).prod := by
  have hv : AutomorphicRepresentationsGL.plE e.symm v = ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv e) v := HilbertGaloisRepresentation.ContragredientRepresentation.placeEquiv_eq_mapRingEquiv e.symm v
  have hw : AutomorphicRepresentationsGL.plE e.symm v ∉ ovP L l := fun hm => hl (by
    have := (AutomorphicRepresentationsGL.over_placeTransport e.symm v (l : 𝓞 L)).1 hm
    rwa [map_natCast] at this)
  have key : ∀ P' : Ideal (𝓞 (AlgebraicClosure F)), P'.IsPrime → P'.LiesOver v.asIdeal →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L (PrimeImageInClosure E P') R (ShiftedHeckePolynomial eI N (AutomorphicRepresentationsGL.plE e.symm v) a) := fun P' hp hl' => by
    have hu := under_Pm_eq e E h hv P' hl'
    have hm := isMaximal_of_under_eq (PrimeImageInClosure E P') hu
    have := hF _ ⟨PrimeImageInClosure E P', hm, hu.symm⟩ hw hs
    rwa [ha] at this
  refine ⟨fun P' hp hl' σ hσ => ?_, fun Φ => ?_⟩
  · have h1 := (key P' hp hl').1 _ (T_mem_Ine_inf_Gal e E h P' σ hσ)
    show gen R (T e E h σ) = 1
    simp [gen, h1]
  · have h2 := (key Φ.P Φ.prime Φ.lies).2 _ (T_frob e E h hv Φ)
    have e3 : (rho e E h R hR (Φ.σ : Gal(AlgebraicClosure F/F))⁻¹).val = (gen R (T e E h Φ.σ)⁻¹).val := by
      show (gen R (T e E h _)).val = _
      rw [map_inv]
    rw [e3]
    refine h2.trans ?_
    have hq : SymplecticTransfer.qv (AutomorphicRepresentationsGL.plE e.symm v) = RamanujanSelberg.q v := (AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (AutomorphicRepresentationsGL.over_placeTransport e.symm v)).symm
    have hq0 : 0 ≤ RamanujanSelberg.q v := Nat.cast_nonneg _
    rw [ShiftedHeckePolynomial, hq, cpow_half_eq_sqrt_zpow N eI hq0]
end
end GaloisRepBaseChangeInduction
open GaloisRepBaseChangeInduction in
theorem galPolCM_of (g : WeakGaloisRepresentationsOfCuspForms) : GaloisRepPolarisableCM := by
  intro K _ _ _ f e χ l _ ι hr hc hrel
  obtain ⟨L, nf, eL, E, h⟩ := HilbertGaloisRepresentation.ContragredientRepresentation.exists_pair K
  have cm : IsCMField L := GT.Tr.cm_of eL.symm
  obtain ⟨P, hU, hs, hi⟩ := WeakGaloisSubfieldModel.model1 eL f
  obtain ⟨hχ, s, hsg⟩ := hc
  obtain ⟨ω₀, u₀, s₀, S₀⟩ := hecke_of hχ
  let σ := sg eL
  let ω : AutomorphicRepresentationsGL.Hecke (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L) := tr σ ω₀
  have uω : ∀ x, ‖(ω.χ x : ℂ)‖ = 1 := fun x => u₀ _
  have hk := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ L
  have uψ : ∀ x, ‖((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm hk ω).χ x : ℂ)‖ = 1 := fun x => uω _
  have rel : P.cj (IsCMField.complexConj L).toRingEquiv = P.dual.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm hk ω) := by
    refine rel_tw f.pos hU uψ ?_
    filter_upwards [(AutomorphicRepresentationsGL.plE eL.symm).symm.injective.tendsto_cofinite.eventually hrel, LocalCoefficients.BaseChangeRankOne.unr_ae (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm hk ω)] with w hw hu
    obtain ⟨a, c, s1, s2, s3⟩ := hw
    have ep : AutomorphicRepresentationsGL.plE eL.symm ((AutomorphicRepresentationsGL.plE eL.symm).symm w) = w := Equiv.apply_symm_apply _ _
    obtain ⟨p1, p2⟩ := hs _ _ s1
    rw [ep] at p1 p2
    have cj := WeakGaloisSubfieldModel.conjPl_tr eL ((AutomorphicRepresentationsGL.plE eL.symm).symm w)
    rw [ep] at cj
    obtain ⟨p3, p4⟩ := hs _ _ (s3 _ cj)
    rw [Equiv.apply_symm_apply, UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply] at p3 p4
    obtain ⟨u1, u2⟩ := S₀ _ _ s2
    obtain ⟨u3, u4⟩ := tr_unr σ u1
    have ue := under_eq eL ((AutomorphicRepresentationsGL.plE eL.symm).symm w)
    rw [ep] at ue
    have fd := fd_eq' (L := L) eL ((AutomorphicRepresentationsGL.plE eL.symm).symm w)
    rw [ep] at fd
    have t := BaseChangeAndInduction.tw_const (h := hk) (v := AutomorphicRepresentationsGL.plE σ _) ue.symm ω u3
    refine ⟨a, c ^ ((AutomorphicRepresentationsGL.plE eL.symm).symm w).asIdeal.inertiaDeg (𝓞 (maximalRealSubfield K)), p1, p2, p3, p4, hu, ?_⟩
    rw [t, u4, u2, fd]
  have hreg : ∀ τ, Multiset.card (P.inf τ) = f.n ∧ (P.inf τ).Nodup ∧ ∀ z ∈ P.inf τ, ∃ m : ℤ, z + (e : ℂ) / 2 = m + ((f.n : ℂ) - 1) / 2 := fun τ' => by
    obtain ⟨l', h1, h2, h3⟩ := hr (τ'.comp (eL : K →+* L))
    have e1 := hi _ l' h1
    have e2 : (τ'.comp (eL : K →+* L)).comp (eL.symm : L →+* K) = τ' := by ext x; simp
    rw [e2] at e1
    rw [e1]
    exact ⟨RamanujanSelberg.ParameterCardinality.inf_card h1, h2, h3⟩
  have hre : ∀ τ, ∀ z ∈ P.inf τ, z.im = 0 := fun τ z hz => by
    obtain ⟨m, hm⟩ := (hreg τ).2.2 z hz
    have := congrArg Complex.im hm
    simpa using this
  have hne : ∀ τ, P.inf τ ≠ 0 := fun τ h0 => by
    have := (hreg τ).1
    rw [h0] at this
    have := f.pos
    simp_all
  have hp := pos_of hk f.pos uω rel hre hne
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ, ∀ w : AutomorphicRepresentationsGL.RP (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L), ω.re w (-1) = (-1) ^ ε := by
    have base : ∀ w : AutomorphicRepresentationsGL.RP (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L), ((ω.re w (-1) : ℂˣ) : ℂ) = s ∧ s ^ 2 = 1 := fun w => by
      have e1 := s₀ ((AutomorphicRepresentationsGL.rpE σ).symm w) s fun g => hsg _ _ g
      have e2 : (ω.re w (-1)) ^ 2 = 1 := by rw [← map_pow]; simp
      have e3 : ((ω.re w (-1) : ℂˣ) : ℂ) = s := by rw [tr_re]; exact e1
      refine ⟨e3, ?_⟩
      rw [← e3, ← Units.val_pow_eq_pow_val, e2]; rfl
    by_cases h1 : s = 1
    · exact ⟨0, fun w => Units.ext (by simp [(base w).1, h1])⟩
    · refine ⟨1, fun w => Units.ext ?_⟩
      have e4 : s = -1 := by
        have := (base w).2
        have e5 : (s - 1) * (s + 1) = 0 := by linear_combination this
        rcases mul_eq_zero.1 e5 with e6 | e6
        · exact absurd (sub_eq_zero.1 e6) h1
        · exact eq_neg_of_add_eq_zero_left e6
      simp [(base w).1, e4]
  obtain ⟨θ, θu, θc, -, θr⟩ := theta hk (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two L) ω uω ε hε hp e ∅ (by simp)
  have hQ : (P.tw θ).IsRegularAlgebraicConjSelfDual := ⟨regularAlgebraic_twist_of_half_integral hreg θc, conj_twist_eq_dual hk rel θr⟩
  obtain ⟨R, hR, hS, hF⟩ := core g ι f.pos P hU θ θu e θc hQ
  refine ⟨WeakGaloisSubfieldModel.rho eL E h R hR.1, WeakGaloisSubfieldModel.rho_cont eL E h R hR, WeakGaloisSubfieldModel.isSemisimpleRepresentation_rho eL E h R hR.1 hS, fun v a hl ha => ?_⟩
  obtain ⟨p, q⟩ := hs v a ha
  exact GaloisRepBaseChangeInduction.inertia_and_frobenius_charpoly_at_place eL E h R ι hR.1 f.pos e (fun w o hw hw' => hF w o hw hw') a hl p q
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.RationalDefiniteModel
theorem coeff_mem {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] (w : Pl k) {N : ℕ} {s : Multiset ℂ} (hs : s.card = N) (K : Subfield ℂ)
    (h : ∀ i ≤ N, ev w N i s ∈ K) (j : ℕ) : (NormalizedHeckePolynomial N w s).coeff j ∈ K := by
  rw [HeckePolynomialLimits.HP_eq w hs (t := fun i => ev w N i s) (fun _ _ => rfl), UnitarySimilitudeShimura.hpoly, Polynomial.finsetSum_coeff]
  refine sum_mem fun i hi => ?_
  rw [Polynomial.coeff_monomial]
  split_ifs
  · exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (pow_mem (natCast_mem _ _) _)) (h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  · exact zero_mem _
end UnitaryTraceFormula.RationalDefiniteModel
namespace UnitaryTraceFormula
open RationalDefiniteModel in
theorem rationalityDefiniteReduction_holds : RationalityDefiniteReduction := by
  intro I _ E _ _ n l D Y _ hY sY
  obtain ⟨h0, hl, -, -, -, -, -, lr, -⟩ := I
  have os := h0.2.2.1
  have hs : ∀ i a, (A0 E n).sg i a = 1 := fun _ _ => rfl
  have hc := (lat (A0 E n) n.succ_pos hs).cpt
  obtain ⟨K₀, C, C', fK, c1, c2, cK⟩ := rho_model l
  have step : ∀ y ∈ Y, y ≠ 0 → ∀ A : IntermediateField ℚ ℂ, FiniteDimensional ℚ A → K₀ ≤ A → ∀ T : Set ℂ,
      (∀ t ∈ T, ∃ J : Finset (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1))), TT J (D.i y) = t • D.i y) →
      ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ A ≤ M ∧ T ⊆ M := fun y yY y0 A fA hA T hT => by
    have fo := (D.af.2.1 _).1 ⟨y, rfl⟩
    have F0 : D.i y ≠ 0 := fun e => y0 (D.af.1 (e.trans (map_zero _).symm))
    exact nf_ext' hc (ρ := l.ρ) c1 c2 A (fun γ a b => hA (cK γ a b)) fo F0 T hT
  let ES : Pl E → Set ℂ := fun w => {t | ∃ ρ, ∃ k ≤ n + 1, cP w ≠ w ∧ IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph ∧ t = ev w (n + 1) k (AutomorphicTensorProduct.sat ρ)}
  have stepW : ∀ w, ∀ A : IntermediateField ℚ ℂ, FiniteDimensional ℚ A → K₀ ≤ A →
      ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ A ≤ M ∧ ES w ⊆ M := fun w A fA hA => by
    by_cases hE : (ES w).Nonempty
    · obtain ⟨-, ρ₀, -, -, hw, h₀, ⟨v, v0, hv⟩, -⟩ := hE
      obtain ⟨-, ir, j, j0, jN, jh⟩ := (localComponent_iff_occurs D.q hw).1 h₀
      have y0 : j v ≠ 0 := fun e => v0 (AutomorphicRepresentationsGL.Loc.inj_of ir j0 (fun g y e => by rw [jh, e, map_zero]) (e.trans (map_zero j).symm))
      refine step (j v) (jN v) y0 A fA hA _ ?_
      rintro _ ⟨ρ, k, hk, -, h1, h2, rfl⟩
      exact hecke_eigenvalue_eq_satake D.q os hl lr D.af hY (jN v) hw (fun u hu => by rw [← jh, hv u hu]) h1 h2 k hk
    · exact ⟨A, fA, le_rfl, fun t ht => absurd ⟨t, ht⟩ hE⟩
  obtain ⟨y, yY, y0, -⟩ := sY
  obtain ⟨S, hS⟩ := level D.q D.tr.1 y
  obtain ⟨M₁, f₁, k₁, m₁⟩ := step y yY y0 K₀ fK le_rfl (⋃ w ∈ {w | w ∉ S}, ES w) (fun t ht => by
    obtain ⟨w, hwS, ρ, k, hk, hw, h1, h2, rfl⟩ := Set.mem_iUnion₂.1 ht
    exact hecke_eigenvalue_eq_satake D.q os hl lr D.af hY yY hw (hS w hw hwS) h1 h2 k hk)
  have all : ∀ T : Finset (Pl E), ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ M₁ ≤ M ∧ ∀ w ∈ T, ES w ⊆ M := fun T => by
    induction T using Finset.induction_on with
    | empty => exact ⟨M₁, f₁, le_rfl, by simp⟩
    | insert w T hw ih =>
      obtain ⟨M, f, h, m⟩ := ih
      obtain ⟨M', f', h', m'⟩ := stepW w M f (k₁.trans h)
      refine ⟨M', f', h.trans h', fun u hu => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact m'
      · exact (m u hu).trans h'
  obtain ⟨M, fM, k, m⟩ := all S
  refine ⟨M.toSubfield, fM, fun w ρ hw h1 h2 j => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, h⟩ := lr os hl E (n + 1) w n.succ_pos ρ h1.1
  obtain ⟨c, -⟩ := h h2
  refine coeff_mem w c M.toSubfield (fun i hi => ?_) j
  have ht : ev w (n + 1) i (AutomorphicTensorProduct.sat ρ) ∈ ES w := ⟨ρ, i, hi, hw, h1, h2, rfl⟩
  by_cases hwS : w ∈ S
  · exact m w hwS ht
  · exact k (m₁ (Set.mem_iUnion₂.2 ⟨w, hwS, ht⟩))
end UnitaryTraceFormula
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula
namespace RationalityImaginaryTower
open AutomorphicRepresentationsGL.GaloisRepresentationBasics UnitarySimilitudeShimura.FromSplitPrimes
open CharactersWithLocalConditions (exists_frob)

theorem rat_split (I : SpectralInputs) (hDn : Down) (hR : DefiniteFormHeckeRationality) {k' E₀ : Fld} [NumberField k'] [IsCMField k'] {N p : ℕ} (hN : 0 < N)
    (hBl : IsLargeBaseField k' E₀ N p) (P : Cusp k' (Fin N)) (hrc : P.IsRegularAlgebraicConjSelfDual) (hsph : SphIn P) :
    ∃ M : Subfield ℂ, FiniteDimensional ℚ M ∧ ∀ w : Pl k', cP w ≠ w → (P.loc w).Sph → ∀ j,
      (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w))).coeff j ∈ M := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨⟨a, ha⟩, hc⟩ := id hrc
  have un : P.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC hrc
  have cj := UnitarySimilitudeShimura.HeckePolynomialTransfer.weight_conjugate_eq_neg_rev hc ha
  obtain ⟨l, hl⟩ := AttachedGaloisRepresentation.exists_algebraicWeight_of_antitone I (k := k') (n := n) (fun i => a (AutomorphicRepresentationsGL.coE i)) fun i => (ha _).1
  have e : l.a = a := AttachedGaloisRepresentation.a_eq l.cj cj fun i => congrFun hl i
  obtain ⟨D⟩ := AttachedGaloisRepresentation.ex_df I l
  have coh : Coh l.a P := e.symm ▸ ⟨un, hc, ha⟩
  obtain ⟨Y, irr, sph, bc⟩ := hDn k' n (AttachedGaloisRepresentation.baseFieldCondition_pred hBl.2.1) l D P coh hsph
  obtain ⟨M, fM, hM⟩ := hR k' n l D Y hBl.2.1.1.1 irr sph
  exact ⟨M, fM, fun w hw hs j => hM w _ hw (bc.2.2 w hw) hs j⟩

variable {p : ℕ} [Fact p.Prime]

lemma map_s (ι : Ql p ≃+* ℂ) (s : ℂ ≃+* ℂ) {A : (Ql p)[X]} {H : ℂ[X]} (h : A.map (ι.trans s.symm).toRingHom = H) :
    A.map ι.toRingHom = H.map s.toRingHom := by
  subst h
  rw [Polynomial.map_map]
  congr 1
  ext x
  simp

theorem tr_eq (hL : PlaceSplittingProperties) {k k' E₀ : Fld} [NumberField k] [IsCMField k] [NumberField k'] [IsCMField k'] {N : ℕ}
    {P : Cusp k (Fin N)} {P' : Cusp k' (Fin N)} (hle : k ≤ k') (hE : ImaginaryQuadratic E₀) (hE' : E₀ ≤ k') (bc : HeckePolynomialsAgreeDegreeOne P P')
    {M : Subfield ℂ} (hM : ∀ w : Pl k', cP w ≠ w → (P'.loc w).Sph → ∀ j, (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P'.loc w))).coeff j ∈ M)
    (T₀ : Finset ℕ) (hT : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), Off T₀ v.P → (P.loc w).Sph)
    (ι : Ql p ≃+* ℂ) (s : ℂ ≃+* ℂ) (hs : ∀ a ∈ M, s a = a) {r r' : Rep N (Ol p)}
    (hr : IsRep (Gal k) r) (hr' : IsRep (Gal k) r')
    (f : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p → (P.loc w).Sph → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w))))
    (f' : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p → (P.loc w).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly (ι.trans s.symm) k v.P r' (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)))) {g} (hg : g ∈ Gal k') :
    (gen r g).val.trace = (gen r' g).val.trace := by
  have l' : Gal k' ≤ Gal k := Gal_anti hle
  refine tr_deg1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) ⟨hr.1.mono l', hr.2.mono l'⟩ ⟨hr'.1.mono l', hr'.2.mono l'⟩ (insert p T₀) ?_ hg
  intro Q hQ hOff hDec φ hφ
  obtain ⟨w, v, rfl⟩ := (hL.2.2.1 k).1 Q hQ
  obtain ⟨w', v', e'⟩ := (hL.2.2.1 k').1 v.P hQ
  have hF : IsFrob k v.P φ := ((frob_iff hle hQ fun x hx => hDec hx.1).2 φ).1 hφ
  have hw : w ∉ ovP k p := fun h => hOff p (Finset.mem_insert_self _ _) Fact.out (((hL.2.2.1 k).2.2.2.1 w v p).1 h)
  have hsp : (P.loc w).Sph := hT w v fun l hl => hOff l (Finset.mem_insert_of_mem hl)
  obtain ⟨s', eH⟩ := bc v.P hDec w v w' v' rfl e' hsp
  have hc : cP w' ≠ w' := by
    have h := hL.2.1 k' E₀ w' v' hE hE'
    exact h.2 (h.1 (e' ▸ hDec.trans (Gal_anti hE')))
  have h1 := (f w v hw hsp).2 φ hF
  have h2 := map_s ι s ((f' w v hw hsp).2 φ hF)
  have h3 : (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w))).map s.toRingHom = NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)) := by
    ext j
    rw [Polynomial.coeff_map]
    exact hs _ (eH ▸ hM w' hc s' j)
  exact Polynomial.map_injective ι.toRingHom ι.injective (by rw [h1, h2, h3])

theorem rat_off (hQ : QuadraticStepExistence) (hB : RamifiedCuspidalBaseChange) (hL : PlaceSplittingProperties) (hD : ConjugateSelfDualPolarisation) (I : SpectralInputs) (hDn : Down) (hR : DefiniteFormHeckeRationality) (hG : WeakGaloisRepresentationsOfCuspForms)
    (ι : Ql p ≃+* ℂ) {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (hN : 0 < N) (P : Cusp k (Fin N)) (hrc : P.IsRegularAlgebraicConjSelfDual) :
    ∃ M : Subfield ℂ, FiniteDimensional ℚ M ∧ ∀ w : Pl k, w ∉ ovP k p → (P.loc w).Sph → ∀ j,
      (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w))).coeff j ∈ M := by
  obtain ⟨E₀, k', i1, i2, P', hle, rc', sp', bl, bc⟩ := tower ι hQ hB hL hD hN P hrc
  obtain ⟨M', fM, hM⟩ := rat_split I hDn hR hN bl P' rc' sp'
  have hfin := GaloisPatchingCM.finite_not_spherical hD p ι hN hrc
  obtain ⟨T₀, -, -, hT3⟩ := (hL.2.2.1 k).2.2.2.2 _ hfin
  have hT : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), Off T₀ v.P → (P.loc w).Sph := fun w v h => by
    by_contra hn
    exact hT3 w v h hn
  have fk' : FiniteDimensional ℚ k' := inferInstance
  obtain ⟨L, fL, lL, nL, -⟩ := exists_normal' fk'
  have : (Gal L).Normal := ⟨fun h hh g => nL g h hh⟩
  have := finiteIndex_gal_of_finiteDimensional L
  have lk : k ≤ L := hle.trans lL
  have lC : Gal L ≤ Gal k := Gal_anti lk
  choose r hr using fun s : ℂ ≃+* ℂ => hG k p (ι.trans s.symm) N P hN hrc
  let r₀ : Rep N (Ol p) := (hG k p ι N P hN hrc).choose
  obtain ⟨h₁, h₂, -, h₄⟩ := (hG k p ι N P hN hrc).choose_spec
  have good : ∀ s : ℂ ≃+* ℂ, (∀ a ∈ M', s a = a) → Gd (Gal k) (Gal L) (gen r₀) (gen (r s)) := fun s hs => by
    refine ⟨hom_gen (hr s).1.1, ?_⟩
    exact iso_tr (h₁.1.mono lC) ((hr s).1.1.mono lC) (cliff N p k L _ fL lk (hom_gen h₁.1) h₂)
      (cliff N p k L _ fL lk (hom_gen (hr s).1.1) (hr s).2.1) fun g hg =>
      tr_eq hL hle bl.1.iq bl.1.le bc hM T₀ hT ι s hs h₁ (hr s).1 h₄ (hr s).2.2.2 (Gal_anti lL hg)
  obtain ⟨Ix, _, x, hx, det⟩ := tr_det (Gal k) (Gal L) lC (gen r₀)
  let V : Ix → Set (Ql p) := fun i => {t | ∃ R, Gd (Gal k) (Gal L) (gen r₀) R ∧ t = (R (x i)).val.trace}
  have fV : ∀ i, Finite (V i) := fun i => (tr_fin _ _ _ (hx i)).to_subtype
  let X : Set ℂ := {y | ∃ (w : Pl k) (j : ℕ), w ∉ ovP k p ∧ (P.loc w).Sph ∧ y = (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w))).coeff j}
  let c : (ℂ ≃+* ℂ) → Option (∀ i, V i) := fun s => if h : ∀ a ∈ M', s a = a then
    some fun i => ⟨_, gen (r s), good s h, rfl⟩ else none
  obtain ⟨M, fM', hX⟩ := fld_of M' fM X c (by
    intro s t hs ht e y hy
    obtain ⟨w, j, hw, hsp, rfl⟩ := hy
    have e1 : ∀ i, (gen (r s) (x i)).val.trace = (gen (r t) (x i)).val.trace := fun i => by
      simp only [c, dif_pos hs, dif_pos ht, Option.some.injEq] at e
      exact congrArg Subtype.val (congrFun e i)
    have e2 := det _ _ (good s hs) (good t ht) e1
    obtain ⟨X', hX'⟩ := iso_tr (hr s).1.1 (hr t).1.1 (hr s).2.1 (hr t).2.1 e2
    let v : UnitarySimilitudeShimura.Over k w := Classical.choice ((hL.2.2.1 k).2.2.1 w)
    have := v.max
    obtain ⟨φ, hφ⟩ := exists_frob k v.P
    have c1 := map_s ι s (((hr s).2.2.2 w v hw hsp).2 φ hφ)
    have c2 := map_s ι t (((hr t).2.2.2 w v hw hsp).2 φ hφ)
    have e3 : (gen (r t) φ⁻¹).val.charpoly = (gen (r s) φ⁻¹).val.charpoly := by
      rw [hX' _ (inv_mem hφ.1)]
      exact charpoly_mul_mul_inv X' _
    rw [e3, c1] at c2
    have := congrArg (fun f => Polynomial.coeff f j) c2
    simpa [Polynomial.coeff_map] using this)
  exact ⟨M, fM', fun w hw hs j => hX ⟨w, j, hw, hs, rfl⟩⟩

theorem ratW_of (hQ : QuadraticStepExistence) (hB : RamifiedCuspidalBaseChange) (hL : PlaceSplittingProperties) (hD : ConjugateSelfDualPolarisation) (I : SpectralInputs) (hDn : Down) (hR : DefiniteFormHeckeRationality) (hG : WeakGaloisRepresentationsOfCuspForms) : CuspFormHeckeRationality := by
  intro k _ _ N P hN hrc
  have f2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have f3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨ι₂⟩ := CellEstimates.HeckeCongruences.exists_iota 2
  obtain ⟨ι₃⟩ := CellEstimates.HeckeCongruences.exists_iota 3
  obtain ⟨M₂, a₂, h₂⟩ := rat_off hQ hB hL hD I hDn hR hG ι₂ hN P hrc
  obtain ⟨M₃, a₃, h₃⟩ := rat_off hQ hB hL hD I hDn hR hG ι₃ hN P hrc
  have n₂ : NumberField M₂ := { to_charZero := inferInstance, to_finiteDimensional := a₂ }
  have n₃ : NumberField M₃ := { to_charZero := inferInstance, to_finiteDimensional := a₃ }
  obtain ⟨M, fM, hM⟩ := UnitaryBaseChange.ClozelConjugateForm.fld ((M₂ : Set ℂ) ∪ M₃) ((M₂ →+* ℂ) × (M₃ →+* ℂ))
    (fun s => ((s : ℂ →+* ℂ).comp M₂.subtype, (s : ℂ →+* ℂ).comp M₃.subtype)) (by
    intro s t e x hx
    rcases hx with hx | hx
    · exact congrArg (fun f : M₂ →+* ℂ => f ⟨x, hx⟩) (congrArg Prod.fst e)
    · exact congrArg (fun f : M₃ →+* ℂ => f ⟨x, hx⟩) (congrArg Prod.snd e))
  refine ⟨M, fM, fun w hs j => ?_⟩
  by_cases h : w ∈ ovP k 2
  · have h3 : w ∉ ovP k 3 := fun h' => w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
      have e : ((3 : ℕ) : 𝓞 k) - ((2 : ℕ) : 𝓞 k) = 1 := by norm_num
      rw [← e]
      exact w.asIdeal.sub_mem h' h))
    exact hM (Or.inr (h₃ w h3 hs j))
  · exact hM (Or.inl (h₂ w h hs j))
end RationalityImaginaryTower
end UnitaryTraceFormula
end
end
section
open NumberField
noncomputable section
namespace UnitaryTraceFormula
theorem rationalityWeakReduction_holds₂ : RationalityWeakReduction := fun I hD hR hG => RationalityImaginaryTower.ratW_of qF bCQ pLC conjugateSelfDualPolarisation_holds₃ I hD hR hG
open WeakGaloisSubfieldModel in
theorem rational_of (g : CuspFormHeckeRationality) : Rational := by
  intro K _ _ _ f hr hc
  obtain ⟨L, nf, e, E, h⟩ := HilbertGaloisRepresentation.ContragredientRepresentation.exists_pair K
  have cm : IsCMField L := GT.Tr.cm_of e.symm
  obtain ⟨P, hU, hs, hi⟩ := model1 e f
  have rc : P.IsRegularAlgebraicConjSelfDual := ⟨regularAlgebraic_of_regAlg e f P hi hr, conj_eq_dual_of_conjSelfDual e f P hU hs hc⟩
  obtain ⟨M, fM, hM⟩ := g L f.n P f.pos rc
  refine ⟨M, fM, fun v a ha j => ?_⟩
  obtain ⟨p, q⟩ := hs v a ha
  have hq : SymplecticTransfer.qv (AutomorphicRepresentationsGL.plE e.symm v) = RamanujanSelberg.q v := (AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (AutomorphicRepresentationsGL.over_placeTransport e.symm v)).symm
  have hq0 : 0 ≤ RamanujanSelberg.q v := Nat.cast_nonneg _
  have := hM _ p j
  rwa [q, NormalizedHeckePolynomial, hq, cpow_half_eq_sqrt_pow f.pos hq0] at this
end UnitaryTraceFormula
end
end
section
namespace UnitaryTraceFormula
theorem all_of (s : TwistedTraceFormula.TwistedTraceIdentityCMField) : GalWeak ∧ ConjSelfDualGaloisRep.GalWeak ∧ GaloisRepSelfDualTotallyReal ∧ GaloisRepPolarisableTotallyReal ∧ GaloisRepPolarisableCM :=
  have h := spec_of s
  ⟨SpectralExpansionConsequences.galWeak h, SpectralExpansionConsequences.galWeakB h, SpectralExpansionConsequences.galWeakTR h, galPolTR_of (SpectralExpansionConsequences.galW h), galPolCM_of (SpectralExpansionConsequences.galW h)⟩
end UnitaryTraceFormula
end
section
namespace UnitaryTraceFormula
theorem SpectralExpansionConsequences.ratD (s : TwistedSpectralExpansion) : DefiniteFormHeckeRationality := rationalityDefiniteReduction_holds (SpectralExpansionConsequences.in1 s) locc'
theorem SpectralExpansionConsequences.ratW (s : TwistedSpectralExpansion) : CuspFormHeckeRationality := rationalityWeakReduction_holds₂ (SpectralExpansionConsequences.in1 s) (SpectralExpansionConsequences.down s) (SpectralExpansionConsequences.ratD s) (SpectralExpansionConsequences.galW s)
theorem rat_of (s : TwistedTraceFormula.TwistedTraceIdentityCMField) : Rational := rational_of (SpectralExpansionConsequences.ratW (spec_of s))
end UnitaryTraceFormula
end
section
namespace UnitaryTraceFormula
theorem spec : TwistedSpectralExpansion := spec_of TwistedTraceFormula.spec
theorem galWeak : GalWeak := (all_of TwistedTraceFormula.spec).1
theorem galWeakB : ConjSelfDualGaloisRep.GalWeak := (all_of TwistedTraceFormula.spec).2.1
theorem galWeakTR : GaloisRepSelfDualTotallyReal := (all_of TwistedTraceFormula.spec).2.2.1
theorem galPolTR : GaloisRepPolarisableTotallyReal := (all_of TwistedTraceFormula.spec).2.2.2.1
theorem galPolCM : GaloisRepPolarisableCM := (all_of TwistedTraceFormula.spec).2.2.2.2
theorem rational : Rational := rat_of TwistedTraceFormula.spec
namespace Top
theorem in1 : SpectralInputs := SpectralExpansionConsequences.in1 spec
theorem key : Key := SpectralExpansionConsequences.key spec
theorem up : Up := SpectralExpansionConsequences.up spec
theorem down : Down := SpectralExpansionConsequences.down spec
theorem ev2 : EvenRankOccurrence := SpectralExpansionConsequences.ev2 spec
theorem galD : GaloisRepresentationsOfDefiniteForms := SpectralExpansionConsequences.galD spec
theorem galC : GaloisRepresentationsOfCuspForms := SpectralExpansionConsequences.galC spec
theorem galW : WeakGaloisRepresentationsOfCuspForms := SpectralExpansionConsequences.galW spec
theorem galoisTotallyRealSelfDual_holds₇ : GaloisTotallyRealSelfDual := SpectralExpansionConsequences.galoisTotallyRealSelfDual₂ spec
theorem upIrr : UpIrr := SpectralExpansionConsequences.upIrr spec
theorem galoisPrincipalSeriesSplit_holds₉ : GaloisPrincipalSeriesSplit := SpectralExpansionConsequences.galoisPrincipalSeriesSplit₂ spec
theorem galDall : GaloisDefiniteAllForms := SpectralExpansionConsequences.galDall spec
theorem ratD : DefiniteFormHeckeRationality := SpectralExpansionConsequences.ratD spec
theorem ratW : CuspFormHeckeRationality := SpectralExpansionConsequences.ratW spec
end Top
theorem main : GalWeak ∧ ConjSelfDualGaloisRep.GalWeak ∧ GaloisRepSelfDualTotallyReal ∧ GaloisRepPolarisableTotallyReal ∧ GaloisRepPolarisableCM ∧ Rational ∧ UnitaryFundamentalLemma ∧ UnitOrbitalIntegralBasics :=
  ⟨galWeak, galWeakB, galWeakTR, galPolTR, galPolCM, rational, fl, unitOrbitalIntegralBasics_holds⟩
end UnitaryTraceFormula
end
