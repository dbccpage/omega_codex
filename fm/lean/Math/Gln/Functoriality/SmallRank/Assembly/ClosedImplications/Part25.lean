import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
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
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.BaseChangeLifting.step_rep (hW : WeakGaloisRepresentationsOfCuspForms) {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyReal k] [IsCMField k'] {s σ η}
    (C : CycExt k k' 2 s σ η) (h2 : (Gal k').relIndex (Gal k) = 2) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ} (hN : 0 < N)
    {P : Cusp k (Fin N)} (uP : P.Unitary) {e : ℤ}
    (hreg : ∀ τ, Multiset.card (P.inf τ) = N ∧ (P.inf τ).Nodup ∧ ∀ z ∈ P.inf τ, ∃ m : ℤ, z + (e : ℂ) / 2 = m + ((N : ℂ) - 1) / 2)
    {χ : Hecke k} (hu : ∀ x, ‖(χ.χ x : ℂ)‖ = 1) {ε : ℤ} (hs : ∀ w : RP k, χ.re w (-1) = (-1) ^ ε) (hd : P.dual.tw χ = P)
    (hv : ∃ v, (P.loc v).Sph ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1) (T : Finset (AutomorphicTensorProduct.Pl k'))
    (hT : ∀ w ∈ T, AutomorphyLiftingStatement.conjPlace k' w ≠ w ∧ (P.loc (und C.le w)).Sph) :
    ∃ (r' : Rep N (Ol p)) (U : AutomorphicTensorProduct.Pl k' → Prop), IsRep (Gal k') r' ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k') (gen r') ∧ (∀ᶠ w in cofinite, U w) ∧ (∀ w ∈ T, U w) ∧
      ∀ (w : AutomorphicTensorProduct.Pl k') (v : UnitarySimilitudeShimura.Over k' w), w ∉ ovP k' p → U w → (P.loc (und C.le w)).Sph → fd C.le w = 1 → SymplecticTransfer.qv w = SymplecticTransfer.qv (und C.le w) →
        UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' v.P r' (NormalisedFrobeniusPolynomial N e (und C.le w) (sat (P.loc (und C.le w)))) := by
  have I : AutomorphicTensorProduct.In := (ClosedImplications.AutomorphicImplications.Top.inn hGA1)
  obtain ⟨P', uP', W, hinf, bc⟩ := (FurtherClosedImplications.GaloisRepImplications.BaseChangeLifting.exists_baseChange_satake_pow hGA1) C hN uP hv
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
    have t1 : (θ.χ (AutomorphicRepresentationsGL.iC i z) : ℂ) = (UnramifiedReciprocity.sI z ^ e : ℂˣ) := congrArg Units.val (tθ i z)
    rw [Ψv, ideleNorm_complexIdele]
    erw [t1]
    rw [half_z (norm_pos_iff.2 z.ne_zero), Units.val_zpow_eq_zpow_val, UnramifiedReciprocity.val_normDivSelf, zpow_zero, mul_one, ← inv_zpow, inv_div,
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
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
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
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.BaseChangeLifting.int_tr (hW : WeakGaloisRepresentationsOfCuspForms) {k : Fld} [NumberField k] [IsTotallyReal k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ} (hN : 0 < N)
    {Pi : Cusp k (Fin N)} (uP : Pi.Unitary) {e : ℤ}
    (hreg : ∀ τ, Multiset.card (Pi.inf τ) = N ∧ (Pi.inf τ).Nodup ∧ ∀ z ∈ Pi.inf τ, ∃ m : ℤ, z + (e : ℂ) / 2 = m + ((N : ℂ) - 1) / 2)
    {χ : Hecke k} (hu : ∀ x, ‖(χ.χ x : ℂ)‖ = 1) {ε : ℤ} (hs : ∀ w : AutomorphicRepresentationsGL.RP k, χ.re w (-1) = (-1) ^ ε) (hd : Pi.dual.tw χ = Pi) :
    ∃ r : Rep N (Ol p), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧ ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p → (Pi.loc w).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalisedFrobeniusPolynomial N e w (AutomorphicTensorProduct.sat (Pi.loc w))) := by
  have hL : PlaceSplittingProperties := pLC
  have hC := hL.2.2.1 k
  have hG : BaseChangeAndInduction.Glob := (ClosedImplications.AutomorphicImplications.Top.inn hGA1).glob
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
    obtain ⟨r', U, a1, a2, a3, a4, a5⟩ := (FurtherClosedImplications.GaloisRepImplications.BaseChangeLifting.step_rep hGA1) hW C q.idx ι hN uP hreg hu hs hd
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
