import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BlockTriangularMatrices
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.ConjugateStar
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.LocalOperators
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.SplitPlaceSequence
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.SplitPairComponents
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace IsotypicHarmonicDegree
namespace BelowMiddleDegree
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
section lev
variable {L L' : ArithmeticGroupCohomology.Level ℂ (UUa E)} {S : Finset (Pl E)} {v : Pl E}
theorem mem_prod {J : ∀ w : Pl E, Subgroup (GL (Fin 4) (Fv E w))} {x : UUa E} : x ∈ unitaryProductLevel₃ J ↔ ∀ w, unitaryComponent w x ∈ J w := by
  simp [unitaryProductLevel₃, Subgroup.mem_iInf]
theorem lev_ext (hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics) (hl : ProductLevelTwoTwo L S) (hv : v ∉ S) (hs : cP v ≠ v) (hL : L'.K ≤ L.K)
    (h1 : ∀ x ∈ L.K, unitaryComponent v x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v 4 1 → x ∈ L'.K) (h2 : ∀ x ∈ L'.K, unitaryComponent v x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v 4 1)
    (h3 : ∀ x : L'.K, L'.χ x = L.χ ⟨x, hL x.2⟩) : ProductLevelTwoTwo L' (insert v (insert (cP v) S)) := by
  obtain ⟨J, ⟨lo, lf⟩, eK, eJ⟩ := hl.prod
  obtain ⟨J2, l2, e2, k2⟩ := hl.ker
  have nS : ∀ w, w ∉ insert v (insert (cP v) S) → w ≠ v ∧ w ∉ S := fun w hw => by
    simp only [Finset.mem_insert, not_or] at hw
    exact ⟨hw.1, hw.2.2⟩
  refine ⟨⟨Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v 4 1), ⟨fun w => ?_, ?_⟩, ?_, fun w hw => ?_⟩,
    ⟨J2, l2, fun w hw => e2 w (nS w hw).2, fun x hx => ?_⟩, fun w hw => ?_⟩
  · by_cases e : w = v
    · subst e
      rw [Function.update_self]
      exact ⟨UnitaryTraceFormula.LocalOperatorTraces.isOpen_principalCongruenceSubgroup₄ hO _ _ _, UnitaryTraceFormula.LocalOperatorTraces.principalCongruenceSubgroup_le_maximalCompact₃ hO _ _ _⟩
    · rw [Function.update_of_ne e]; exact lo w
  · refine (lf.union (Set.finite_singleton v)).subset fun w hw => ?_
    by_cases e : w = v
    · exact Or.inr e
    · left; simpa [Function.update_of_ne e] using hw
  · ext x
    rw [mem_prod]
    constructor
    · intro hx w
      by_cases e : w = v
      · subst e
        rw [Function.update_self]; exact h2 x hx
      · rw [Function.update_of_ne e]
        have : x ∈ unitaryProductLevel₃ J := eK ▸ hL hx
        exact mem_prod.1 this w
    · intro hx
      refine h1 x (eK ▸ mem_prod.2 fun w => ?_) (by simpa using hx v)
      by_cases e : w = v
      · subst e
        rw [eJ w hv]
        have := hx w
        rw [Function.update_self] at this
        exact UnitaryTraceFormula.LocalOperatorTraces.principalCongruenceSubgroup_le_maximalCompact₃ hO _ _ _ this
      · simpa [Function.update_of_ne e] using hx w
  · rw [Function.update_of_ne (nS w hw).1]; exact eJ w (nS w hw).2
  · rw [h3]; exact k2 ⟨x, hL x.2⟩ hx
  · have cc := UnitaryLift.conjPlace_conjPlace₆ v
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | rfl | hw
    · exact ⟨hs, by simp⟩
    · exact ⟨by rw [cc]; exact hs.symm, by simp [cc]⟩
    · exact ⟨(hl.split w hw).1, by simp [(hl.split w hw).2]⟩
theorem type_ext {w : Pl E} (hl : ProductLevelTwoTwo L S) (hw : w ∈ S) (hv : v ∉ S) (hL : L'.K ≤ L.K)
    (h1 : ∀ x ∈ L.K, unitaryComponent v x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v 4 1 → x ∈ L'.K) (h3 : ∀ x : L'.K, L'.χ x = L.χ ⟨x, hL x.2⟩)
    (t : TypeAt L w) : TypeAt L' w := by
  obtain ⟨j, hj, t⟩ := t
  refine ⟨j, hj, fun z c hc => ?_⟩
  obtain ⟨x, hx, a, b⟩ := t z c hc
  have n1 : v ≠ w := fun e => hv (e ▸ hw)
  have n2 : v ≠ cP w := fun e => hv (e ▸ (hl.split w hw).2)
  have m : j x ∈ L'.K := h1 _ hx (by rw [hj.other x v n1 n2]; exact one_mem _)
  exact ⟨x, m, a, by rw [h3 ⟨_, m⟩]; exact b⟩
end lev
section hecke
variable {u : UnitaryTwoTwo E} {L : ArithmeticGroupCohomology.Level ℂ (UUa E)} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)}
theorem lift_mul (a b : MonoidAlgebra ℂ (UUa E)) : lift u (a * b) = lift u a * lift u b := by
  simp only [lift]
  exact map_mul (MonoidAlgebra.mapDomainRingHom ℂ (u.ef.symm.toMulEquiv.toMonoidHom)) a b
theorem lift_sub (a b : MonoidAlgebra ℂ (UUa E)) : lift u (a - b) = lift u a - lift u b := by
  simp only [lift]
  exact map_sub (MonoidAlgebra.mapDomainRingHom ℂ (u.ef.symm.toMulEquiv.toMonoidHom)) a b
theorem lift_add (a b : MonoidAlgebra ℂ (UUa E)) : lift u (a + b) = lift u a + lift u b := by
  simp only [lift]
  exact map_add (MonoidAlgebra.mapDomainRingHom ℂ (u.ef.symm.toMulEquiv.toMonoidHom)) a b
theorem lift_single (g : UUa E) (c : ℂ) : lift u (MonoidAlgebra.single g c) = MonoidAlgebra.single (u.ef.symm g) c := by
  simp [lift, MonoidAlgebra.mapDomain_single]
theorem ideal_kill {y : M.Y} (hy : IsIsotypicVector (u.lev L) M y) {x : MonoidAlgebra ℂ (UUa E)} (hx : x ∈ L.ideal) :
    M.π.asAlgebraHom (lift u x) y = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have m : u.ef.symm k.1 ∈ (u.lev L).K := by
      show u.ef (u.ef.symm k.1) ∈ L.K
      simp
    have q := hy ⟨_, m⟩
    have e : (((u.lev L).χ ⟨_, m⟩ : ℂˣ) : ℂ) = (L.χ k : ℂˣ) := by
      show ((L.χ ⟨u.ef (u.ef.symm k.1), _⟩ : ℂˣ) : ℂ) = _
      congr 2
      exact Subtype.ext (by simp)
    rw [e] at q
    rw [lift_sub, map_sub, LinearMap.sub_apply, lift_single, lift_single, Representation.asAlgebraHom_single,
      Representation.asAlgebraHom_single, map_one]
    simp only [one_smul, LinearMap.smul_apply, map_one, Module.End.one_apply]
    rw [sub_eq_zero]
    exact q
  | zero => simp [lift]
  | add x z _ _ hx hz => rw [lift_add, map_add, LinearMap.add_apply, hx, hz, add_zero]
  | smul a x _ hx =>
    rw [smul_eq_mul, lift_mul, map_mul, Module.End.mul_apply, hx, map_zero]
theorem iso_res {L' : ArithmeticGroupCohomology.Level ℂ (UUa E)} {y : M.Y} (hy : IsIsotypicVector (u.lev L) M y) (hL : L'.K ≤ L.K)
    (h3 : ∀ x : L'.K, L'.χ x = L.χ ⟨x, hL x.2⟩) : IsIsotypicVector (u.lev L') M y := fun x => by
  have q := hy ⟨x.1, hL x.2⟩
  have e : (((u.lev L').χ x : ℂˣ) : ℂ) = ((u.lev L).χ ⟨x.1, hL x.2⟩ : ℂˣ) := by
    show ((L'.χ ⟨u.ef x.1, _⟩ : ℂˣ) : ℂ) = ((L.χ ⟨u.ef x.1, _⟩ : ℂˣ) : ℂ)
    rw [h3]
  rw [e]; exact q
theorem sph_same (lu : ArithmeticGroupCohomology.UnitaryLocalEmbeddingExists) {L' : ArithmeticGroupCohomology.Level ℂ (UUa E)} {T T' : Type} [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T']
    {a : L.Act T} {a' : L'.Act T'} {y : M.Y} (hy : IsIsotypicVector (u.lev L) M y) (hy' : IsIsotypicVector (u.lev L') M y) {w : Pl E} {n : ℕ} {t : T} {t' : T'}
    (s : SphOp a w n t) (s' : SphOp a' w n t') :
    M.π.asAlgebraHom (lift u (a'.op t')) y = M.π.asAlgebraHom (lift u (a.op t)) y := by
  obtain ⟨c, -, j, hj, d⟩ := s
  obtain ⟨-, -, j', hj', d'⟩ := s'
  obtain rfl : j' = j := (lu E w c).unique hj' hj
  have k1 := ideal_kill hy d
  have k2 := ideal_kill hy' d'
  rw [lift_sub, map_sub, LinearMap.sub_apply, sub_eq_zero] at k1 k2
  rw [k1, k2]
end hecke
section low
variable {u : UnitaryTwoTwo E} {L : ArithmeticGroupCohomology.Level ℂ (UUa E)} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι}
theorem low_absurd (hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics) (lu : ArithmeticGroupCohomology.UnitaryLocalEmbeddingExists) (md : IsDeRhamModel₂ u h) {S : Finset (Pl E)} {T : Type} [CommRing T] [Algebra ℂ T]
    {a : L.Act T} (hl : ProductLevelTwoTwo L S) (ty : ∃ w ∈ S, TypeAt L w) {k : ℕ} {θ : T →ₐ[ℂ] ℂ} {y : M.Y} (e : Eig u a h k θ y)
    (nl : NoLow a S θ) (hk : k < 4 * Fintype.card (AutomorphicRepresentationsGL.CP E)) : False := by
  obtain ⟨v, hv, hs⟩ : ∃ v, v ∉ S ∧ cP v ≠ v := by
    obtain ⟨v, hv, n⟩ := (UnitaryTraceComparison.Gl.split_inf E).exists_notMem_finset S
    exact ⟨v, n, hv⟩
  obtain ⟨L', T', _, _, a', hL, h1, h2, h3, I, pl, n, t, t', hp, hz⟩ := nl v hv hs
  have hl' := lev_ext hO hl hv hs hL h1 h2 h3
  obtain ⟨w, hw, tw⟩ := ty
  have ty' := type_ext hl hw hv hL h1 h3 tw
  obtain ⟨ψ, hψ⟩ := md L' _ T' a' hl' ⟨w, by simp [hw], ty'⟩ k
  have iy := iso_res e.1.1 hL h3
  have vy : InV u L' h k y := ⟨iy, e.1.2⟩
  refine e.2.1 (hψ.inj y vy (hz k hk (ψ y) fun p => ?_))
  rw [← hψ.hk _ y vy, sph_same lu e.1.1 iy (hp p).2.2.2.1 (hp p).2.2.2.2, e.2.2, hψ.smul _ y vy]
end low
theorem degP_holds : EigensystemMiddleDegree₂ := by
  intro H E _ _ hB u M i I h hm hM md L S T _ _ a hl ty k θ y e nl
  obtain ⟨in0, -, -, -, -, -, -, -, -, -, -, ok, -, -, in1, -, -, -, -, -, -, tm, -, -, -, lu⟩ := H
  have hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics := in1.1.2.2.1
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact low_absurd hO lu md hl ty e nl lt
  obtain ⟨st, s, hst⟩ := ConjugateHodgeStar.star_of in0.2.1 u.ι
  have ev := (ConjugateHodgeStar.env_of_harmonicRepresentative in0 u.unitaryFiniteAdelicGroupProperty (trivialCoefficients u.S) (fun x => rfl) u.unitarySmoothness hm.harm hm.rep).1
  have ol : OpenLev (u.lev L) := ((ok in1.1 tm lu E hB.1.1 u).2 L S hl).1
  obtain ⟨y', -, n0, iy, dy, q⟩ := BelowMiddleDegree.star_vec ev hst ol e.1.1 e.1.2 e.2.1
  have := hB.2.2
  refine low_absurd hO lu md hl ty (k := Fintype.card u.ι - k) (y := y') ⟨⟨iy, dy⟩, n0, fun t => q _ _ (e.2.2 t)⟩ nl ?_
  rw [u.dim]; omega
end BelowMiddleDegree
end IsotypicHarmonicDegree
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent UnitaryBaseChange.FixedVectorTrace₂ UnitaryTraceFormula UnitaryTraceFormula.FiniteRankTraceDecomposition OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace LevelAddPlace
open IsotypicHarmonicDegree LocalVectorLemma
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {u : UnitaryTwoTwo E} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {w : Pl E} {L' : ArithmeticGroupCohomology.Level ℂ (UUa E)}
theorem cmp_of (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) (t : Pl E) :
    unitaryComponent t (u.ef g) = (cp t u.q.x₀)⁻¹ * PP u.q t g * cp t u.q.x₀ := by
  rw [localProjection_eq, u.qe g t]; group
theorem cmp_eq {g g' : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅} {t : Pl E} (h : PP u.q t g = PP u.q t g') : unitaryComponent t (u.ef g) = unitaryComponent t (u.ef g') := by
  rw [cmp_of, cmp_of, h]
theorem cmp_one {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅} {t : Pl E} (h : PP u.q t g = 1) : unitaryComponent t (u.ef g) = 1 := by
  rw [cmp_of, h]; simp
theorem localProjection_mem_level {J : ∀ w : Pl E, Subgroup (GL (Fin 4) (Fv E w))} (hK : L'.K = unitaryProductLevel₃ J) (hw : cP w ≠ w) {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅}
    (hg : u.ef g ∈ L'.K) : u.ef (jj u.q hw (PP u.q w g)) ∈ L'.K := by
  rw [hK] at hg ⊢
  rw [IsotypicHarmonicDegree.BelowMiddleDegree.mem_prod] at hg ⊢
  intro t
  by_cases e : t = w
  · subst e
    rw [cmp_eq (PP_jj_self u.q hw _)]; exact hg t
  by_cases e' : t = cP w
  · subst e'
    have : PP u.q (cP w) (jj u.q hw (PP u.q w g)) = PP u.q (cP w) g := by
      rw [PP_conjugate_place_eq_Jm u.q rfl, PP_conjugate_place_eq_Jm u.q rfl g, PP_jj_self]
    rw [cmp_eq this]; exact hg _
  · rw [cmp_one (PP_jj_eq_one_of_ne u.q hw _ e e')]; exact one_mem _
theorem isLocalPlaceDecomposition_level (hS : SimpleTraceFormula.Soft E 4) {J : ∀ w : Pl E, Subgroup (GL (Fin 4) (Fv E w))} (hK : L'.K = unitaryProductLevel₃ J) (hw : cP w ≠ w) :
    InertHeckeOperators.IsLocalProductDecomposition (u.lev L').K ((u.lev L').K.comap (jj u.q hw)) (jj u.q hw) (PP u.q w) where
  pi := PP_jj_self u.q hw
  comm s c hc := (spl u.q hS hw).comm s c hc
  iJ s hs := hs
  pJ g hg := localProjection_mem_level hK hw hg
def Tr (u : UnitaryTwoTwo E) (w : Pl E) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) : Prop := PP u.q w g = 1
theorem tr_c {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅} (h : Tr u w g) : Tr u (cP w) g := by
  show PP u.q (cP w) g = 1
  rw [PP_conjugate_place_eq_Jm u.q rfl, show PP u.q w g = 1 from h, map_one]
theorem tr_step (hw : cP w ≠ w) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) (t : Pl E) (h : Tr u t g) :
    Tr u t ((jj u.q hw (PP u.q w g))⁻¹ * g) := by
  have a : Tr u w ((jj u.q hw (PP u.q w g))⁻¹ * g) := by
    show PP u.q w _ = 1
    rw [map_mul, map_inv, PP_jj_self]; simp
  by_cases e : t = w
  · subst e; exact a
  by_cases e' : t = cP w
  · subst e'; exact tr_c a
  · show PP u.q t _ = 1
    rw [map_mul, map_inv, PP_jj_eq_one_of_ne u.q hw _ e e', inv_one, one_mul]; exact h
theorem step_split (hS : SimpleTraceFormula.Soft E 4) (hM : IsSmoothAdmissibleUnitarisable M) {J : ∀ w : Pl E, Subgroup (GL (Fin 4) (Fv E w))} (hK : L'.K = unitaryProductLevel₃ J)
    {N N' : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N) (hN' : IsIrreducibleSubrepresentation M N') (hw : cP w ≠ w) {ρ : Rp (GLv (Fin 4) w)}
    (l : IsSplitLocalComponent u.q M N w ρ) (l' : IsSplitLocalComponent u.q M N' w ρ) {z : M.Y} (zN : z ∈ N) (z0 : z ≠ 0) (iz : IsIsotypicVector (u.lev L') M z) :
    LocalVectorStep (Tr u) M N' (u.lev L') w := by
  have o := (loc_iff u.q M N hw ρ).1 l
  have o' := (loc_iff u.q M N' hw ρ).1 l'
  have sc := sch_of_occ (spl u.q hS hw) hM hN o
  have P := isLocalPlaceDecomposition_level (u := u) hS hK hw
  obtain ⟨-, -, j, j0, jN, jh⟩ := o
  obtain ⟨u₀, u0, hu⟩ := InertSplitComponents.locVec P sc hN (j := j) jh j0 jN zN z0
  refine cstep P (prj u.unitaryFiniteAdelicGroupProperty hM) hN'.2.1 (le_isotypic_top_of_occurs P hN' o') sc u0 (fun g hi => ?_) (fun c h => h) (tr_step hw)
  have e := iz ⟨_, hi⟩
  have := hu (MonoidAlgebra.single (PP u.q w g) 1) _ (by
    rw [MonoidAlgebra.mapDomain_single, Representation.asAlgebraHom_single, one_smul]; exact e)
  rwa [Representation.asAlgebraHom_single, one_smul] at this
theorem step_v (hS : SimpleTraceFormula.Soft E 4) (hM : IsSmoothAdmissibleUnitarisable M) {J : ∀ w : Pl E, Subgroup (GL (Fin 4) (Fv E w))} (hK : L'.K = unitaryProductLevel₃ J)
    {N' : Submodule ℂ M.Y} (hN' : IsIrreducibleSubrepresentation M N') (hw : cP w ≠ w) {ρ : Rp (GLv (Fin 4) w)} (l' : IsSplitLocalComponent u.q M N' w ρ)
    (fix : AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ w 4 1)) (h2 : ∀ x ∈ L'.K, unitaryComponent w x ∈ PrincipalCongruenceSubgroup₆ w 4 1)
    (c1 : ∀ x (hx : x ∈ L'.K), (∀ t, t ≠ w → t ≠ cP w → unitaryComponent t x = 1) → L'.χ ⟨x, hx⟩ = 1) :
    LocalVectorStep (Tr u) M N' (u.lev L') w := by
  have o' := (loc_iff u.q M N' hw ρ).1 l'
  have sc := sch_of_occ (spl u.q hS hw) hM hN' o'
  have P := isLocalPlaceDecomposition_level (u := u) hS hK hw
  obtain ⟨e, e0, he⟩ := fix
  have u0 : ρ.π (cp w u.q.x₀) e ≠ 0 := fun h => e0 (by
    have := congrArg (ρ.π (cp w u.q.x₀)⁻¹) h
    rw [← Module.End.mul_apply, ← map_mul] at this
    simpa using this)
  refine cstep P (prj u.unitaryFiniteAdelicGroupProperty hM) hN'.2.1 (le_isotypic_top_of_occurs P hN' o') sc u0 (fun g hi => ?_) (fun c h => h) (tr_step hw)
  have m : unitaryComponent w (u.ef (jj u.q hw (PP u.q w g))) ∈ PrincipalCongruenceSubgroup₆ w 4 1 := h2 _ hi
  have eb : unitaryComponent w (u.ef (jj u.q hw (PP u.q w g))) = (cp w u.q.x₀)⁻¹ * PP u.q w g * cp w u.q.x₀ := by rw [cmp_of, PP_jj_self]
  have f := he _ m
  rw [eb] at f
  have ch : ((u.lev L').χ ⟨_, hi⟩ : ℂˣ) = 1 := c1 _ hi fun t a b => cmp_one (PP_jj_eq_one_of_ne u.q hw _ a b)
  rw [ch, Units.val_one, one_smul, ← Module.End.mul_apply, ← map_mul,
    show PP u.q w g * cp w u.q.x₀ = cp w u.q.x₀ * ((cp w u.q.x₀)⁻¹ * PP u.q w g * cp w u.q.x₀) by group,
    map_mul, Module.End.mul_apply, f]
def NoOtherDegreeBelowMiddle : Prop := Hyps → UnitaryTraceFormula.AllK fun E _ _ => UnitaryTraceFormula.IsLargeCMField E 4 → ∀ (u : UnitaryTwoTwo E) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) i I h, u.HarmonicModuleData M i I h →
  UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M → IsDeRhamModel₂ u h → ∀ (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) (S : Finset (Pl E)) (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T),
  ProductLevelTwoTwo L S → (∃ w ∈ S, TypeAt L w) → ∀ k θ y, Eig u a h k θ y → NoLow a S θ →
  ∀ (N : Submodule ℂ M.Y) (f : Module.End ℂ M.Y) (ρ : ∀ w : Pl E, Rp (GLv (Fin 4) w)), IsIrreducibleSubrepresentation M N → (∀ z ∈ N, HasDegree₂ k (h z)) →
    UnitaryBaseChange.UnitaryDescentAscent.Eqv M f → f y ≠ 0 → f y ∈ N → (∀ w, cP w ≠ w → UnitaryTraceFormula.IsSplitLocalComponent u.q M N w (ρ w)) →
  ∀ v ∉ S, cP v ≠ v → ∀ N' k', IsIrreducibleSubrepresentation M N' → (∀ z ∈ N', HasDegree₂ k' (h z)) → k' ≠ 4 * Fintype.card (AutomorphicRepresentationsGL.CP E) → UnitaryTraceFormula.IsSphericalAtInertPlaces u.q M N' →
    (∀ w, cP w ≠ w → w ≠ v → w ≠ cP v → UnitaryTraceFormula.IsSplitLocalComponent u.q M N' w (ρ w)) →
    ∀ ρ', UnitaryTraceFormula.IsSplitLocalComponent u.q M N' v ρ' → ¬ AutomorphicRepresentationsGL.Fixes ρ' (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v 4 1)
theorem noOtherDegreeBelowMiddle_holds : NoOtherDegreeBelowMiddle := by
  intro H E _ _ hB u M i I h hm hM md L S T _ _ a hl ty k θ y e nl N f ρ hN dN ef fy fN lc v hv hs N' k' hN' dN' kne sp lc' ρ' l' fix
  obtain ⟨in0, -, -, -, -, -, -, -, -, -, -, ok, -, -, in1, -, -, -, -, -, -, tm, -, -, -, lu⟩ := H
  have hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics := in1.1.2.2.1
  have hS : SimpleTraceFormula.Soft E 4 := HarmonicModuleDecomposition.soft_of in1 E
  have iz : IsIsotypicVector (u.lev L) M (f y) := HarmonicModuleDecomposition.iso_eqv ef e.1.1
  have ez : ∀ t, M.π.asAlgebraHom (lift u (a.op t)) (f y) = θ t • f y := fun t =>
    (InertSplitComponents.alg_eq (ρ := M) (ρ' := M) f ef _ y).symm.trans (by rw [e.2.2 t, map_smul])
  obtain ⟨L', T', _, _, a', hL, h1, h2, h3, Ix, pl, n, t, t', hp, hz⟩ := nl v hv hs
  have hl' := LocallySymmetricDeRham.IsotypicHarmonicDegree.BelowMiddleDegree.lev_ext hO hl hv hs hL h1 h2 h3
  obtain ⟨w0, hw0, tw⟩ := ty
  have ty' := LocallySymmetricDeRham.IsotypicHarmonicDegree.BelowMiddleDegree.type_ext hl hw0 hv hL h1 h3 tw
  obtain ⟨J', lJ, eK, eJ⟩ := hl'.prod
  obtain ⟨J2, l2, e2, k2⟩ := hl.ker
  have izp := LocallySymmetricDeRham.IsotypicHarmonicDegree.BelowMiddleDegree.iso_res iz hL h3
  obtain ⟨x, xN, x0, hx⟩ := sp
  obtain ⟨W⟩ : Nonempty (_root_.UnitaryTraceComparison.Half E) := _root_.UnitaryTraceComparison.Gl.half_ex ..
  obtain ⟨P0, hP0⟩ := exists_finset_fixed_of_split_components u.q hS W hM.1 hx
  have cc := UnitaryLift.conjPlace_conjPlace₆ v
  have nc : cP v ∉ S := fun m => hv (by have := (hl.split _ m).2; rwa [cc] at this)
  obtain ⟨y', yN, y0, iy⟩ : ∃ y' ∈ N', y' ≠ 0 ∧ IsIsotypicVector (u.lev L') M y' := by
    let P := ((P0 ∪ S ∪ {v}).filter (fun w => cP w ≠ w)).erase (cP v)
    have mP : ∀ p, p ∈ P ↔ p ≠ cP v ∧ (p ∈ P0 ∪ S ∪ {v}) ∧ cP p ≠ p := fun p => by simp [P]
    refine exists_level_eigenvector_of_steps (Tr u) P (fun p hp' => ?_) x xN x0 (fun g tg => ?_)
    · obtain ⟨p1, -, p2⟩ := (mP p).1 hp'
      by_cases e' : p = v
      · subst e'
        refine step_v hS hM eK hN' hs l' fix h2 fun z hz' tz => ?_
        rw [h3]
        refine k2 ⟨z, hL hz'⟩ (LocallySymmetricDeRham.IsotypicHarmonicDegree.BelowMiddleDegree.mem_prod.2 fun r => ?_)
        have zc : unitaryComponent r z ∈ J' r := LocallySymmetricDeRham.IsotypicHarmonicDegree.BelowMiddleDegree.mem_prod.1 (eK ▸ hz') r
        by_cases a1 : r = p
        · subst a1; rw [e2 r hv]; exact (lJ.1 r).2 zc
        by_cases a2 : r = cP p
        · subst a2; rw [e2 _ nc]; exact (lJ.1 _).2 zc
        · rw [tz r a1 a2]; exact one_mem _
      · exact step_split hS hM eK hN hN' p2 (lc p p2) (lc' p p2 e' p1) fN fy izp
    · have gm : u.ef g.1 ∈ L'.K := g.2
      have gc : ∀ w, unitaryComponent w (u.ef g.1) ∈ J' w := LocallySymmetricDeRham.IsotypicHarmonicDegree.BelowMiddleDegree.mem_prod.1 (eK ▸ gm)
      have gK : ∀ w, PP u.q w g.1 ∈ Kw w 4 := fun w => by
        have hX : cp w u.q.x₀ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := u.x0 w
        rw [localProjection_eq, u.qe g.1 w]
        exact mul_mem (mul_mem hX ((lJ.1 w).2 (gc w))) (inv_mem hX)
      have tP : ∀ p, p ∈ P0 ∪ S ∪ {v} → cP p ≠ p → Tr u p g.1 := fun p m c => by
        by_cases e' : p = cP v
        · subst e'
          exact tr_c (tg v ((mP v).2 ⟨hs.symm, by simp, hs⟩))
        · exact tg p ((mP p).2 ⟨e', m, c⟩)
      have f1 := hP0 g.1 gK (fun w m c => tP w (by simp [m]) c)
      have χ1 : (u.lev L').χ g = 1 := by
        show L'.χ ⟨u.ef g.1, _⟩ = 1
        rw [h3]
        exact k2 ⟨_, hL gm⟩ (LocallySymmetricDeRham.IsotypicHarmonicDegree.BelowMiddleDegree.mem_prod.2 fun r => by
          by_cases m : r ∈ S
          · rw [cmp_one (tP r (by simp [m]) (hl.split r m).1)]; exact one_mem _
          · rw [e2 r m]; exact (lJ.1 r).2 (gc r))
      rw [f1, χ1, Units.val_one, one_smul]
  have hE : ∀ p, M.π.asAlgebraHom (lift u (a'.op (t' p))) y' = θ (t p) • y' := fun p => by
    obtain ⟨b1, b2, b3, s1, s2⟩ := hp p
    obtain ⟨c, hn, j, hj, d⟩ := s1
    obtain ⟨-, -, j', hj', d'⟩ := s2
    obtain rfl : j' = j := (lu E _ c).unique hj' hj
    have w1 : pl p ∉ insert v (insert (cP v) S) := by simp [b1, b2, b3]
    have ez1 := HarmonicModuleDecomposition.sph_eig in1 u hM hN c (lc _ c) hj hn fN (HarmonicModuleDecomposition.fix_lev u hl' c w1 hj izp)
    have ey1 := HarmonicModuleDecomposition.sph_eig in1 u hM hN' c (lc' _ c b2 b3) hj hn yN (HarmonicModuleDecomposition.fix_lev u hl' c w1 hj iy)
    have eq1 := smul_left_injective ℂ fy ((ez (t p)).symm.trans ((HarmonicModuleDecomposition.op_act u iz d).trans ez1))
    rw [HarmonicModuleDecomposition.op_act u iy d', ey1, eq1]
  have close : ∀ k₀ y₀, k₀ < 4 * Fintype.card (AutomorphicRepresentationsGL.CP E) → y₀ ≠ 0 → IsIsotypicVector (u.lev L') M y₀ → HasDegree₂ k₀ (h y₀) →
      (∀ p, M.π.asAlgebraHom (lift u (a'.op (t' p))) y₀ = θ (t p) • y₀) → False := by
    intro k₀ y₀ lt n0 i0 d0 e0
    obtain ⟨ψ, hψ⟩ := md L' _ T' a' hl' ⟨w0, by simp [hw0], ty'⟩ k₀
    have vy : InV u L' h k₀ y₀ := ⟨i0, d0⟩
    refine n0 (hψ.inj y₀ vy (hz k₀ lt (ψ y₀) fun p => ?_))
    rw [← hψ.hk _ y₀ vy, e0 p, hψ.smul _ y₀ vy]
  have dy := dN' y' yN
  rcases lt_or_gt_of_ne kne with lt | gt
  · exact close k' y' lt y0 iy dy hE
  obtain ⟨st, s, hst⟩ := ConjugateHodgeStar.star_of in0.2.1 u.ι
  have ev := (ConjugateHodgeStar.env_of_harmonicRepresentative in0 u.unitaryFiniteAdelicGroupProperty (trivialCoefficients u.S) (fun x => rfl) u.unitarySmoothness hm.harm hm.rep).1
  have ol : OpenLev (u.lev L') := ((ok in1.1 tm lu E hB.1.1 u).2 L' _ hl').1
  obtain ⟨y₂, -, n2, i2, d2, q⟩ := LocallySymmetricDeRham.BelowMiddleDegree.star_vec ev hst ol iy dy y0
  have := hB.2.2
  exact close _ y₂ (by rw [u.dim]; omega) n2 i2 d2 fun p => q _ _ (hE p)
end LevelAddPlace
end LocallySymmetricDeRham
end
end
section
noncomputable section
namespace LocallySymmetricDeRham
theorem degP_holds : IsotypicHarmonicDegree.EigensystemMiddleDegree₂ := IsotypicHarmonicDegree.BelowMiddleDegree.degP_holds
theorem noN_holds : LevelAddPlace.NoOtherDegreeBelowMiddle := LevelAddPlace.noOtherDegreeBelowMiddle_holds
end LocallySymmetricDeRham
end
end
