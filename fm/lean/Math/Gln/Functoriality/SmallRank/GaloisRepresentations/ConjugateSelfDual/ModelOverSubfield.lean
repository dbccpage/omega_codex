import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AnisotropicGroup
import Gln.Functoriality.SmallRank.Statements.GaloisRepresentations.ConjugateSelfDual
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Contragredient
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.SquareIntegrableCoefficients
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.FrobeniusData
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.Statements.GaloisRepresentations.ConjugateSelfDualRepresentations
import Gln.Functoriality.SmallRank.Statements.GaloisRepresentations.SelfDualTotallyReal
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryTraceFormula
namespace WeakGaloisSubfieldModel
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentationsGL (Cusp)

theorem gap {n : ℕ} (f : Fin n → ℤ) (hf : StrictMono f) :
    ∀ (d : ℕ) (a b : Fin n), a.val + d = b.val → f a + d ≤ f b := by
  intro d
  induction d with
  | zero =>
    intro a b h
    have : a = b := Fin.ext (by simpa using h)
    subst this
    simp
  | succ d ih =>
    intro a b h
    have hb : b.val - 1 < n := by have := b.2; omega
    have h1 := ih a ⟨b.val - 1, hb⟩ (by simp only; omega)
    have h2 : f ⟨b.val - 1, hb⟩ < f b := hf (by show b.val - 1 < b.val; omega)
    push_cast
    linarith

theorem wt_of {n : ℕ} (l : Multiset ℂ) (hc : l.card = n) (nd : l.Nodup)
    (hz : ∀ z ∈ l, ∃ m : ℤ, z = m + ((n : ℂ) - 1) / 2) :
    ∃ a : Fin n → ℤ, Antitone a ∧ l = Finset.univ.val.map fun i => -((a i : ℂ) + AutomorphicRepresentationsGL.rhoB n i) := by
  choose! m hm using hz
  let T := l.map m
  have eT : l = T.map (fun t : ℤ => (t : ℂ) + ((n : ℂ) - 1) / 2) := by
    simp only [T, Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id l]
    exact Multiset.map_congr rfl fun z h => hm z h
  have nT : T.Nodup := nd.map_on fun x hx y hy e => by rw [hm x hx, hm y hy, e]
  let s := T.toFinset
  have hs : s.card = n := by rw [Multiset.toFinset_card_of_nodup nT, Multiset.card_map, hc]
  let f := s.orderEmbOfFin hs
  have hfm : (Finset.univ.val.map fun i => f i) = T := by
    have h1 := congrArg Finset.val (Finset.map_orderEmbOfFin_univ s hs)
    rw [Finset.map_val] at h1
    exact h1.trans (by simp [s, Multiset.toFinset_val, nT.dedup])
  refine ⟨fun i => -(f i) - ((n : ℤ) - 1) + i, fun a b hab => ?_, ?_⟩
  · have hab' : a.val ≤ b.val := hab
    have := gap f f.strictMono (b.val - a.val) a b (by omega)
    have e : ((b.val - a.val : ℕ) : ℤ) = (b.val : ℤ) - a.val := by omega
    rw [e] at this
    dsimp only
    linarith
  · rw [eT, ← hfm, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp, AutomorphicRepresentationsGL.rhoB]
    push_cast
    ring

section
variable {K : Type} [Field K] [NumberField K] [IsCMField K]

theorem conj_tr {L : Type} [Field L] [NumberField L] [IsCMField L] (e : K ≃+* L) (x : K) :
    e (IsCMField.complexConj K x) = IsCMField.complexConj L (e x) := by
  let τ : L →+* ℂ := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
  apply τ.injective
  rw [IsCMField.complexEmbedding_complexConj]
  have := IsCMField.complexEmbedding_complexConj K (τ.comp (e : K →+* L)) x
  exact this

theorem model1 {L : Fld} [NumberField L] (e : K ≃+* L) (f : RamanujanSelberg.Form K) : ∃ P : Cusp L (Fin f.n), P.Unitary ∧
    (∀ v a, RamanujanSelberg.Sat v f.φ a → (P.loc (AutomorphicRepresentationsGL.plE e.symm v)).Sph ∧ AutomorphicTensorProduct.sat (P.loc (AutomorphicRepresentationsGL.plE e.symm v)) = a) ∧
    ∀ (τ : K →+* ℂ) l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → P.inf (τ.comp (e.symm : L →+* K)) = l := by
  obtain ⟨y, hn, hs, hi, -, -⟩ := CyclicBaseChange.FormCuspidalModel.dnG f
  obtain ⟨⟨⟨N, P⟩, hN, hU⟩, r, -⟩ := CyclicBaseChange.FormCuspidalModel.rel e.symm y
  have hNf : N = f.n := r.hn.trans hn
  subst hNf
  refine ⟨P, hU, fun v a hv => ?_, fun τ l hl => (r.hinf τ).trans (hi τ l hl)⟩
  obtain ⟨p, q⟩ := hs v a hv
  exact ⟨(r.hsph v).2 p, (r.hsat v p).trans q⟩

theorem regularAlgebraic_of_regAlg {L : Fld} [NumberField L] (e : K ≃+* L) (f : RamanujanSelberg.Form K) (P : Cusp L (Fin f.n))
    (hi : ∀ (τ : K →+* ℂ) l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → P.inf (τ.comp (e.symm : L →+* K)) = l) (h : RegAlg f) : P.IsRegularAlgebraic := by
  have key : ∀ τ' : L →+* ℂ, ∃ a : Fin f.n → ℤ, Antitone a ∧
      P.inf τ' = Finset.univ.val.map fun i => -((a i : ℂ) + AutomorphicRepresentationsGL.rhoB f.n i) := fun τ' => by
    obtain ⟨l, h1, h2, h3⟩ := h (τ'.comp (e : K →+* L))
    have e1 := hi _ l h1
    have e2 : (τ'.comp (e : K →+* L)).comp (e.symm : L →+* K) = τ' := by ext x; simp
    rw [e2] at e1
    rw [e1]
    exact wt_of l (RamanujanSelberg.ParameterCardinality.inf_card h1) h2 h3
  choose a ha using key
  exact ⟨a, fun τ => ha τ⟩

theorem conjPl_tr {L : Fld} [NumberField L] [IsCMField L] (e : K ≃+* L) (v : RamanujanSelberg.Pl K) :
    IsConjugatePlace v ((AutomorphicRepresentationsGL.plE e.symm).symm (AutomorphicTensorProduct.cv (AutomorphicRepresentationsGL.plE e.symm v))) := by
  intro x y hy
  set pl := AutomorphicRepresentationsGL.plE e.symm with hpl
  have hP : ∀ (u : RamanujanSelberg.Pl K) (a : 𝓞 L), a ∈ (pl u).asIdeal ↔ RingOfIntegers.mapRingHom e.symm.toRingHom a ∈ u.asIdeal :=
    fun u a => AutomorphicRepresentationsGL.over_placeTransport e.symm u a
  let X : 𝓞 L := RingOfIntegers.mapRingHom e.toRingHom x
  let Y : 𝓞 L := RingOfIntegers.mapRingHom e.toRingHom y
  have bx : RingOfIntegers.mapRingHom e.symm.toRingHom X = x := RingOfIntegers.ext (by simp [X])
  have by' : RingOfIntegers.mapRingHom e.symm.toRingHom Y = y := RingOfIntegers.ext (by simp [Y])
  have h1 : x ∈ v.asIdeal ↔ X ∈ (pl v).asIdeal := by rw [hP, bx]
  have h2 : y ∈ (pl.symm (AutomorphicTensorProduct.cv (pl v))).asIdeal ↔ Y ∈ (AutomorphicTensorProduct.cv (pl v)).asIdeal := by
    have := hP (pl.symm (AutomorphicTensorProduct.cv (pl v))) Y
    rw [by', Equiv.apply_symm_apply] at this
    exact this.symm
  have h3 : RingOfIntegers.mapRingHom (IsCMField.complexConj L).toRingEquiv.toRingHom Y = X := RingOfIntegers.ext (by
    show IsCMField.complexConj L (e (y : K)) = e (x : K)
    rw [hy, conj_tr, IsCMField.complexConj_apply_apply])
  rw [h1, h2, AutomorphicTensorProduct.cv, AutomorphicTensorProduct.mem_below, h3]

theorem conj_eq_dual_of_satake_inv {L : Fld} [NumberField L] [IsCMField L] (e : K ≃+* L) {n : ℕ} (hn : 0 < n) (P : Cusp L (Fin n))
    (hU : P.Unitary) (h : ∀ᶠ v in cofinite, ∃ a : Multiset ℂ,
      ((P.loc (AutomorphicRepresentationsGL.plE e.symm v)).Sph ∧ AutomorphicTensorProduct.sat (P.loc (AutomorphicRepresentationsGL.plE e.symm v)) = a) ∧ ∀ v', IsConjugatePlace v v' →
        (P.loc (AutomorphicRepresentationsGL.plE e.symm v')).Sph ∧ AutomorphicTensorProduct.sat (P.loc (AutomorphicRepresentationsGL.plE e.symm v')) = a.map (·⁻¹)) :
    P.cj (IsCMField.complexConj L).toRingEquiv = P.dual := by
  have u1 : AutomorphicTensorProduct.Unit ({AutomorphicTensorProduct.cf (P.cj (IsCMField.complexConj L).toRingEquiv) hn} : AutomorphicTensorProduct.Isob L) :=
    PolarisedDeformation.kb2.unitary_isobaric_singleton₂ hn (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary hU _)
  have u2 : AutomorphicTensorProduct.Unit ({AutomorphicTensorProduct.cf P.dual hn} : AutomorphicTensorProduct.Isob L) := PolarisedDeformation.kb2.unitary_isobaric_singleton₂ hn hU.dual
  refine PolarisedDeformation.kb2.cusp_injective_isobaric_singleton (BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ L _ _ u1 u2 ?_)
  set pl := AutomorphicRepresentationsGL.plE e.symm with hpl
  filter_upwards [pl.symm.injective.tendsto_cofinite.eventually h] with w hw
  obtain ⟨a, s1, h2⟩ := hw
  have c := conjPl_tr e (pl.symm w)
  have e1 : AutomorphicRepresentationsGL.plE e.symm (pl.symm w) = w := pl.apply_symm_apply w
  rw [e1] at c
  have s2 := h2 _ c
  rw [Equiv.apply_symm_apply] at s1 s2
  have d := DworkFamily.BrauerFrobeniusData.satake_complexConj_eq_satake_dual AutomorphicTensorProduct.splitF BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds hn hU s1.1 s2.1 (by rw [s2.2, s1.2])
  simpa only [AutomorphicTensorProduct.satI, Multiset.singleton_bind] using d

theorem conj_eq_dual_of_conjSelfDual {L : Fld} [NumberField L] [IsCMField L] (e : K ≃+* L) (f : RamanujanSelberg.Form K) (P : Cusp L (Fin f.n))
    (hU : P.Unitary)
    (hs : ∀ v a, RamanujanSelberg.Sat v f.φ a → (P.loc (AutomorphicRepresentationsGL.plE e.symm v)).Sph ∧ AutomorphicTensorProduct.sat (P.loc (AutomorphicRepresentationsGL.plE e.symm v)) = a)
    (h : ConjSelfDual f) : P.cj (IsCMField.complexConj L).toRingEquiv = P.dual :=
  conj_eq_dual_of_satake_inv e f.pos P hU (h.mono fun v ⟨a, h1, h2⟩ => ⟨a, hs _ _ h1, fun v' c => hs _ _ (h2 v' c)⟩)
end
end WeakGaloisSubfieldModel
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
namespace WeakGaloisSubfieldModel
open CharactersWithLocalConditions (Fld Qb)
open AutomorphyLiftingStatement (Ql Ol gen IsRep IsHom)
open AutomorphicRepresentationsGL (Cusp)
open HilbertGaloisRepresentation.ContragredientRepresentation (T T_mem T_surj T_cont T_mem_Ine_inf_Gal T_frob PrimeImageInClosure under_Pm_eq isMaximal_of_under_eq)

theorem cpow_half_eq_sqrt_pow {N : ℕ} (hN : 0 < N) {q : ℝ} (hq : 0 ≤ q) :
    (q : ℂ) ^ (((N : ℂ) - 1) / 2) = ((√q : ℝ) : ℂ) ^ (N - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have e : (((m + 1 : ℕ) : ℂ) - 1) / 2 = (m : ℂ) * ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.cpow_nat_mul, ← Complex.ofReal_cpow hq, ← Real.sqrt_eq_rpow]
  simp

section
variable {F : Type} [Field F] [NumberField F] {L : Fld} [NumberField L] (e : F ≃+* L)
  (E : AlgebraicClosure F ≃+* Qb)
  (h : ∀ a, E (algebraMap F (AlgebraicClosure F) a) = algebraMap L Qb (e a))
  {l N : ℕ} [Fact l.Prime] (R : AutomorphyLiftingStatement.Rep N (Ol l))

def rho (hR : IsHom (CharactersWithLocalConditions.Gal L) R) : Gal(AlgebraicClosure F/F) →* GL (Fin N) (Ql l) :=
  MonoidHom.mk' (fun τ => gen R (T e E h τ)) fun a b => by
    simp only [gen, map_mul, hR _ (T_mem e E h a) _ (T_mem e E h b)]

theorem rho_cont (hR : IsRep (CharactersWithLocalConditions.Gal L) R) : Continuous (rho e E h R hR.1) := by
  have c : Continuous fun τ => (rho e E h R hR.1 τ).val := hR.2.comp_continuous (T_cont e E h) (T_mem e E h)
  refine Units.continuous_iff.2 ⟨c, ?_⟩
  have : (fun τ => ((rho e E h R hR.1 τ)⁻¹).val) = (fun τ => (rho e E h R hR.1 τ).val) ∘ fun g => g⁻¹ := by
    funext g
    simp
  show Continuous fun τ => ((rho e E h R hR.1 τ)⁻¹).val
  rw [this]
  exact c.comp continuous_inv

theorem exists_rho_invariant_isCompl (hR : IsHom (CharactersWithLocalConditions.Gal L) R) (hS : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (CharactersWithLocalConditions.Gal L) (gen R))
    (W : Submodule (Ql l) (Fin N → Ql l)) (hW : ∀ σ, ∀ y ∈ W, (rho e E h R hR σ).val.mulVec y ∈ W) :
    ∃ W' : Submodule (Ql l) (Fin N → Ql l), (∀ σ, ∀ y ∈ W', (rho e E h R hR σ).val.mulVec y ∈ W') ∧ IsCompl W W' := by
  obtain ⟨V', h1, h2⟩ := hS W fun g hg v hv => by
    obtain ⟨τ, rfl⟩ := T_surj e E h g hg
    exact hW τ v hv
  exact ⟨V', fun τ v hv => h1 _ (T_mem e E h τ) v hv, h2⟩

theorem isSemisimpleRepresentation_rho (hR : IsHom (CharactersWithLocalConditions.Gal L) R) (hS : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (CharactersWithLocalConditions.Gal L) (gen R)) :
    (rep (rho e E h R hR)).IsSemisimpleRepresentation := ⟨fun a => by
  obtain ⟨W', hW', hc⟩ := exists_rho_invariant_isCompl e E h R hR hS a.toSubmodule fun g y hy => a.apply_mem_toSubmodule g hy
  let b : Subrepresentation (rep (rho e E h R hR)) := ⟨W', fun g v hv => hW' g v hv⟩
  exact ⟨b, disjoint_iff.2 (Subrepresentation.toSubmodule_injective hc.inf_eq_bot),
    codisjoint_iff.2 (Subrepresentation.toSubmodule_injective hc.sup_eq_top)⟩⟩

theorem loc_of [IsCMField L] (ι : Ql l ≃+* ℂ) {Pc : Cusp L (Fin N)} (hR : IsHom (CharactersWithLocalConditions.Gal L) R) (hN : 0 < N)
    (hF : ∀ (w : RamanujanSelberg.Pl L) (o : UnitarySimilitudeShimura.Over L w), w ∉ ovP L l → (Pc.loc w).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L o.P R (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (Pc.loc w))))
    {v : RamanujanSelberg.Pl F} (a : Multiset ℂ) (hl : (l : 𝓞 F) ∉ v.asIdeal) (hs : (Pc.loc (AutomorphicRepresentationsGL.plE e.symm v)).Sph)
    (ha : AutomorphicTensorProduct.sat (Pc.loc (AutomorphicRepresentationsGL.plE e.symm v)) = a) :
    (∀ P' : Ideal (𝓞 (AlgebraicClosure F)), P'.IsPrime → P'.LiesOver v.asIdeal →
      ∀ σ : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ∈ P') → rho e E h R hR σ = 1) ∧
    ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, (rho e E h R hR (Φ.σ : Gal(AlgebraicClosure F/F))⁻¹).val.charpoly.map
      (ι : Ql l →+* ℂ) = (a.map fun α => X - C ((√(RamanujanSelberg.q v) : ℂ) ^ (N - 1) * α)).prod := by
  have hv : AutomorphicRepresentationsGL.plE e.symm v = ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv e) v := HilbertGaloisRepresentation.ContragredientRepresentation.placeEquiv_eq_mapRingEquiv e.symm v
  have hw : AutomorphicRepresentationsGL.plE e.symm v ∉ ovP L l := fun hm => hl (by
    have := (AutomorphicRepresentationsGL.over_placeTransport e.symm v (l : 𝓞 L)).1 hm
    rwa [map_natCast] at this)
  have key : ∀ P' : Ideal (𝓞 (AlgebraicClosure F)), P'.IsPrime → P'.LiesOver v.asIdeal →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L (PrimeImageInClosure E P') R (NormalizedHeckePolynomial N (AutomorphicRepresentationsGL.plE e.symm v) a) := fun P' hp hl' => by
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
    rw [NormalizedHeckePolynomial, hq, cpow_half_eq_sqrt_pow hN hq0]
end
end WeakGaloisSubfieldModel
end UnitaryTraceFormula
end
end
section
open NumberField
noncomputable section
namespace UnitaryTraceFormula
open WeakGaloisSubfieldModel in
theorem galWeak_of (g : WeakGaloisRepresentationsOfCuspForms) : GalWeak := by
  intro K _ _ _ f l _ ι hr hc
  obtain ⟨L, nf, e, E, h⟩ := HilbertGaloisRepresentation.ContragredientRepresentation.exists_pair K
  have cm : IsCMField L := GT.Tr.cm_of e.symm
  obtain ⟨P, hU, hs, hi⟩ := model1 e f
  have rc : P.IsRegularAlgebraicConjSelfDual := ⟨regularAlgebraic_of_regAlg e f P hi hr, conj_eq_dual_of_conjSelfDual e f P hU hs hc⟩
  obtain ⟨R, hR, hS, -, hF⟩ := g L l ι f.n P f.pos rc
  refine ⟨rho e E h R hR.1, rho_cont e E h R hR, isSemisimpleRepresentation_rho e E h R hR.1 hS, fun v a hl ha => ?_⟩
  obtain ⟨p, q⟩ := hs v a ha
  exact loc_of e E h R ι hR.1 f.pos (fun w o hw hw' => hF w o hw hw') a hl p q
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
namespace CuspFormConditionComparison
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentationsGL (Cusp)
open WeakGaloisSubfieldModel
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {L : Fld} [NumberField L] {n : ℕ}

abbrev fm (hn : 0 < n) (ψ : RamanujanSelberg.G K n → ℂ) (h : RamanujanSelberg.IsCuspForm ψ) : RamanujanSelberg.Form K := ⟨n, hn, ψ, h⟩

theorem vec_eq (e : K ≃+* L) (hn : 0 < n) {φ ψ : RamanujanSelberg.G K n → ℂ} {P Q : Cusp L (Fin n)} (hP : P.Unitary) (hQ : Q.Unitary)
    (sP : ∀ v a, RamanujanSelberg.Sat v φ a → (P.loc (AutomorphicRepresentationsGL.plE e.symm v)).Sph ∧ AutomorphicTensorProduct.sat (P.loc (AutomorphicRepresentationsGL.plE e.symm v)) = a)
    (sQ : ∀ v a, RamanujanSelberg.Sat v ψ a → (Q.loc (AutomorphicRepresentationsGL.plE e.symm v)).Sph ∧ AutomorphicTensorProduct.sat (Q.loc (AutomorphicRepresentationsGL.plE e.symm v)) = a)
    (h : ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v φ a ∧ RamanujanSelberg.Sat v ψ a) : Q = P := by
  refine PolarisedDeformation.kb2.cusp_injective_isobaric_singleton (hn := hn) (hn' := hn) (BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ L _ _ (PolarisedDeformation.kb2.unitary_isobaric_singleton₂ hn hQ) (PolarisedDeformation.kb2.unitary_isobaric_singleton₂ hn hP) ?_)
  have i := (AutomorphicRepresentationsGL.plE e.symm).symm.injective.tendsto_cofinite.eventually h
  filter_upwards [i] with w hw
  obtain ⟨a, h1, h2⟩ := hw
  have s1 := sP _ _ h1
  have s2 := sQ _ _ h2
  rw [Equiv.apply_symm_apply] at s1 s2
  simpa only [AutomorphicTensorProduct.satI, Multiset.singleton_bind] using s2.2.trans s1.2.symm

variable (π : ConjSelfDualGaloisRep.CuspRep K n)

theorem sat_of (e : K ≃+* L) (hn : 0 < n) {P : Cusp L (Fin n)} (hP : P.Unitary)
    (sP : ∀ v a, RamanujanSelberg.Sat v π.φ a → (P.loc (AutomorphicRepresentationsGL.plE e.symm v)).Sph ∧ AutomorphicTensorProduct.sat (P.loc (AutomorphicRepresentationsGL.plE e.symm v)) = a)
    {v : RamanujanSelberg.Pl K} {a : Multiset ℂ} (h : π.Sat v a) :
    (P.loc (AutomorphicRepresentationsGL.plE e.symm v)).Sph ∧ AutomorphicTensorProduct.sat (P.loc (AutomorphicRepresentationsGL.plE e.symm v)) = a := by
  obtain ⟨ψ, hψ, hs⟩ := h
  obtain ⟨Q, hQ, sQ, -⟩ := model1 e (fm hn ψ hψ.1)
  have := vec_eq e hn hP hQ sP sQ hψ.2
  subst this
  exact sQ v a hs

theorem vec_self : π.Vec π.φ := ⟨π.cusp, π.eigen.mono fun v ⟨a, h⟩ => ⟨a, h, h⟩⟩

theorem RA_of_regAlg (e : K ≃+* L) (hn : 0 < n) {P : Cusp L (Fin n)} (hP : P.Unitary)
    (sP : ∀ v a, RamanujanSelberg.Sat v π.φ a → (P.loc (AutomorphicRepresentationsGL.plE e.symm v)).Sph ∧ AutomorphicTensorProduct.sat (P.loc (AutomorphicRepresentationsGL.plE e.symm v)) = a)
    (h : π.RegAlg) : P.IsRegularAlgebraic := by
  obtain ⟨ψ, hψ, hr⟩ := h
  obtain ⟨Q, hQ, sQ, iQ⟩ := model1 e (fm hn ψ hψ.1)
  have := vec_eq e hn hP hQ sP sQ hψ.2
  subst this
  exact regularAlgebraic_of_regAlg e (fm hn ψ hψ.1) Q iQ hr

theorem cj_eq_dual_of_conjSelfDual [IsCMField L] (e : K ≃+* L) (hn : 0 < n) {P : Cusp L (Fin n)} (hP : P.Unitary)
    (sP : ∀ v a, RamanujanSelberg.Sat v π.φ a → (P.loc (AutomorphicRepresentationsGL.plE e.symm v)).Sph ∧ AutomorphicTensorProduct.sat (P.loc (AutomorphicRepresentationsGL.plE e.symm v)) = a)
    (h : π.ConjSelfDual) : P.cj (IsCMField.complexConj L).toRingEquiv = P.dual := by
  refine conj_eq_dual_of_satake_inv e hn P hP ?_
  filter_upwards [h, π.eigen] with v h1 ⟨a, ha⟩
  have s : π.Sat v a := ⟨π.φ, vec_self π, ha⟩
  refine ⟨a, sat_of π e hn hP sP s, fun v' c => sat_of π e hn hP sP (h1 v' ?_ a s)⟩
  apply Ideal.ext
  intro y
  rw [Ideal.mem_map_of_equiv]
  have cc : ((y : 𝓞 K) : K) = IsCMField.complexConj K (IsCMField.ringOfIntegersComplexConj K y : 𝓞 K) := by
    rw [IsCMField.coe_ringOfIntegersComplexConj, IsCMField.complexConj_apply_apply]
  constructor
  · intro hy
    exact ⟨_, (c _ y cc).2 hy, RingOfIntegers.ext (by
      rw [IsCMField.coe_ringOfIntegersComplexConj]; exact cc.symm)⟩
  · rintro ⟨x, hx, rfl⟩
    exact (c x _ (IsCMField.coe_ringOfIntegersComplexConj K x)).1 hx
end CuspFormConditionComparison

open WeakGaloisSubfieldModel CuspFormConditionComparison in
theorem galWeakB_of (g : WeakGaloisRepresentationsOfCuspForms) : ConjSelfDualGaloisRep.GalWeak := by
  intro K _ _ _ n hn π hr hc l _ ι
  have hn' : 0 < n := hn
  obtain ⟨L, nf, e, E, h⟩ := HilbertGaloisRepresentation.ContragredientRepresentation.exists_pair K
  have cm : IsCMField L := GT.Tr.cm_of e.symm
  obtain ⟨P, hU, hs, -⟩ := model1 e (fm hn' π.φ π.cusp)
  have rc : P.IsRegularAlgebraicConjSelfDual := ⟨RA_of_regAlg π e hn' hU hs hr, cj_eq_dual_of_conjSelfDual π e hn' hU hs hc⟩
  obtain ⟨R, hR, hS, -, hF⟩ := g L l ι n P hn' rc
  refine ⟨rho e E h R hR.1, rho_cont e E h R hR, fun W hW => exists_rho_invariant_isCompl e E h R hR.1 hS W hW, fun v hl a ha => ?_⟩
  obtain ⟨p, q⟩ := sat_of π e hn' hU hs ha
  obtain ⟨l1, l2⟩ := loc_of e E h R ι hR.1 hn' (fun w o hw hw' => hF w o hw hw') a hl p q
  refine ⟨fun P' hp hl' σ hσ => l1 P' hp hl' σ fun x => hσ x, fun Φ => ?_⟩
  apply Polynomial.map_injective (ι : AutomorphyLiftingStatement.Ql l →+* ℂ) ι.injective
  rw [l2 Φ, Polynomial.map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp [mul_comm]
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
namespace SelfDualSubfieldModel
open CharactersWithLocalConditions (Fld Qb)
open AutomorphyLiftingStatement (Ql Ol gen IsRep IsHom)
open AutomorphicRepresentationsGL (Cusp)
open HilbertGaloisRepresentation.ContragredientRepresentation (T T_mem T_surj T_cont T_mem_Ine_inf_Gal T_frob PrimeImageInClosure under_Pm_eq isMaximal_of_under_eq)
open WeakGaloisSubfieldModel (rho rho_cont isSemisimpleRepresentation_rho wt_of cpow_half_eq_sqrt_pow)

section
variable {K : Type} [Field K] [NumberField K]

theorem model1 {L : Fld} [NumberField L] (e : K ≃+* L) (f : RamanujanSelberg.Form K) : ∃ P : Cusp L (Fin f.n), P.Unitary ∧
    (∀ v a, RamanujanSelberg.Sat v f.φ a → (P.loc (AutomorphicRepresentationsGL.plE e.symm v)).Sph ∧ AutomorphicTensorProduct.sat (P.loc (AutomorphicRepresentationsGL.plE e.symm v)) = a) ∧
    ∀ (τ : K →+* ℂ) l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → P.inf (τ.comp (e.symm : L →+* K)) = l := by
  obtain ⟨y, hn, hs, hi, -, -⟩ := CyclicBaseChange.FormCuspidalModel.dnG f
  obtain ⟨⟨⟨N, P⟩, hN, hU⟩, r, -⟩ := CyclicBaseChange.FormCuspidalModel.rel e.symm y
  have hNf : N = f.n := r.hn.trans hn
  subst hNf
  refine ⟨P, hU, fun v a hv => ?_, fun τ l hl => (r.hinf τ).trans (hi τ l hl)⟩
  obtain ⟨p, q⟩ := hs v a hv
  exact ⟨(r.hsph v).2 p, (r.hsat v p).trans q⟩

theorem regularAlgebraic_model_of_regAlg {L : Fld} [NumberField L] (e : K ≃+* L) (f : RamanujanSelberg.Form K) (P : Cusp L (Fin f.n))
    (hi : ∀ (τ : K →+* ℂ) l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → P.inf (τ.comp (e.symm : L →+* K)) = l) (h : RegAlg f) : P.IsRegularAlgebraic := by
  have key : ∀ τ' : L →+* ℂ, ∃ a : Fin f.n → ℤ, Antitone a ∧
      P.inf τ' = Finset.univ.val.map fun i => -((a i : ℂ) + AutomorphicRepresentationsGL.rhoB f.n i) := fun τ' => by
    obtain ⟨l, h1, h2, h3⟩ := h (τ'.comp (e : K →+* L))
    have e1 := hi _ l h1
    have e2 : (τ'.comp (e : K →+* L)).comp (e.symm : L →+* K) = τ' := by ext x; simp
    rw [e2] at e1
    rw [e1]
    exact wt_of l (RamanujanSelberg.ParameterCardinality.inf_card h1) h2 h3
  choose a ha using key
  exact ⟨a, fun τ => ha τ⟩

theorem sd_gen {L : Fld} [NumberField L] (e : K ≃+* L) {n : ℕ} (hn : 0 < n) (P : Cusp L (Fin n))
    (hU : P.Unitary) (h : ∀ᶠ v in cofinite, ∃ a : Multiset ℂ,
      ((P.loc (AutomorphicRepresentationsGL.plE e.symm v)).Sph ∧ AutomorphicTensorProduct.sat (P.loc (AutomorphicRepresentationsGL.plE e.symm v)) = a) ∧ a.map (·⁻¹) = a) :
    P.dual = P := by
  have u1 : AutomorphicTensorProduct.Unit ({AutomorphicTensorProduct.cf P.dual hn} : AutomorphicTensorProduct.Isob L) := PolarisedDeformation.kb2.unitary_isobaric_singleton₂ hn hU.dual
  have u2 : AutomorphicTensorProduct.Unit ({AutomorphicTensorProduct.cf P hn} : AutomorphicTensorProduct.Isob L) := PolarisedDeformation.kb2.unitary_isobaric_singleton₂ hn hU
  refine PolarisedDeformation.kb2.cusp_injective_isobaric_singleton (BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ L _ _ u1 u2 ?_)
  set pl := AutomorphicRepresentationsGL.plE e.symm with hpl
  filter_upwards [pl.symm.injective.tendsto_cofinite.eventually h] with w hw
  obtain ⟨a, s1, h2⟩ := hw
  rw [Equiv.apply_symm_apply] at s1
  have d := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds P hn hU w s1.1).2
  have d' : AutomorphicTensorProduct.sat (P.dual.loc w) = AutomorphicTensorProduct.sat (P.loc w) := by rw [d, s1.2, h2]
  simpa only [AutomorphicTensorProduct.satI, Multiset.singleton_bind] using d'

theorem sd_tr {L : Fld} [NumberField L] (e : K ≃+* L) (f : RamanujanSelberg.Form K) (P : Cusp L (Fin f.n))
    (hU : P.Unitary)
    (hs : ∀ v a, RamanujanSelberg.Sat v f.φ a → (P.loc (AutomorphicRepresentationsGL.plE e.symm v)).Sph ∧ AutomorphicTensorProduct.sat (P.loc (AutomorphicRepresentationsGL.plE e.symm v)) = a)
    (h : SelfDual f) : P.dual = P :=
  sd_gen e f.pos P hU (h.mono fun v ⟨a, h1, h2⟩ => ⟨a, hs _ _ h1, h2⟩)
end

section
variable {F : Type} [Field F] [NumberField F] {L : Fld} [NumberField L] (e : F ≃+* L)
  (E : AlgebraicClosure F ≃+* Qb)
  (h : ∀ a, E (algebraMap F (AlgebraicClosure F) a) = algebraMap L Qb (e a))
  {l N : ℕ} [Fact l.Prime] (R : AutomorphyLiftingStatement.Rep N (Ol l))

theorem loc_of (ι : Ql l ≃+* ℂ) {Pc : Cusp L (Fin N)} (hR : IsHom (CharactersWithLocalConditions.Gal L) R) (hN : 0 < N)
    (hF : ∀ (w : RamanujanSelberg.Pl L) (o : UnitarySimilitudeShimura.Over L w), w ∉ ovP L l → (Pc.loc w).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L o.P R (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (Pc.loc w))))
    {v : RamanujanSelberg.Pl F} (a : Multiset ℂ) (hl : (l : 𝓞 F) ∉ v.asIdeal) (hs : (Pc.loc (AutomorphicRepresentationsGL.plE e.symm v)).Sph)
    (ha : AutomorphicTensorProduct.sat (Pc.loc (AutomorphicRepresentationsGL.plE e.symm v)) = a) :
    (∀ P' : Ideal (𝓞 (AlgebraicClosure F)), P'.IsPrime → P'.LiesOver v.asIdeal →
      ∀ σ : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ∈ P') → rho e E h R hR σ = 1) ∧
    ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, (rho e E h R hR (Φ.σ : Gal(AlgebraicClosure F/F))⁻¹).val.charpoly.map
      (ι : Ql l →+* ℂ) = (a.map fun α => X - C ((√(RamanujanSelberg.q v) : ℂ) ^ (N - 1) * α)).prod := by
  have hv : AutomorphicRepresentationsGL.plE e.symm v = ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv e) v := HilbertGaloisRepresentation.ContragredientRepresentation.placeEquiv_eq_mapRingEquiv e.symm v
  have hw : AutomorphicRepresentationsGL.plE e.symm v ∉ ovP L l := fun hm => hl (by
    have := (AutomorphicRepresentationsGL.over_placeTransport e.symm v (l : 𝓞 L)).1 hm
    rwa [map_natCast] at this)
  have key : ∀ P' : Ideal (𝓞 (AlgebraicClosure F)), P'.IsPrime → P'.LiesOver v.asIdeal →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L (PrimeImageInClosure E P') R (NormalizedHeckePolynomial N (AutomorphicRepresentationsGL.plE e.symm v) a) := fun P' hp hl' => by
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
    rw [NormalizedHeckePolynomial, hq, cpow_half_eq_sqrt_pow hN hq0]
end
end SelfDualSubfieldModel
end UnitaryTraceFormula
end
end
section
open NumberField
noncomputable section
namespace UnitaryTraceFormula
open SelfDualSubfieldModel WeakGaloisSubfieldModel in
theorem galWeakTR_of (g : GaloisTotallyRealSelfDual) : GaloisRepSelfDualTotallyReal := by
  intro K _ _ _ f l _ ι hr hc
  obtain ⟨L, nf, e, E, h⟩ := HilbertGaloisRepresentation.ContragredientRepresentation.exists_pair K
  have tr : IsTotallyReal L := IsTotallyReal.ofRingEquiv e
  obtain ⟨P, hU, hs, hi⟩ := SelfDualSubfieldModel.model1 e f
  obtain ⟨R, hR, hS, hF⟩ := g L l ι f.n P f.pos (SelfDualSubfieldModel.regularAlgebraic_model_of_regAlg e f P hi hr) (sd_tr e f P hU hs hc)
  refine ⟨rho e E h R hR.1, rho_cont e E h R hR, isSemisimpleRepresentation_rho e E h R hR.1 hS, fun v a hl ha => ?_⟩
  obtain ⟨p, q⟩ := hs v a ha
  exact SelfDualSubfieldModel.loc_of e E h R ι hR.1 f.pos (fun w o hw hw' => hF w o hw hw') a hl p q
end UnitaryTraceFormula
end
end
