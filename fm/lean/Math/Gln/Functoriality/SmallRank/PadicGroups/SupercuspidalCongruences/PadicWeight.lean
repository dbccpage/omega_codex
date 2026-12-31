import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.SplitPlaceLevels
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.PadicGroups.PrincipalSeries.IntegralModel
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.EmbeddingsAndPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.Defs
import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.FourierInversion
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZeroStatement
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.ExteriorAlgebraWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.RationalHighestWeightModel
import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.FixedFieldOfComplex
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ArbitraryWeightStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.BigCell
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ql Ol)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SmallMatrixCongruences
section wt
variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
theorem xi_mem {n d : ℕ} {a} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : ∃ s : Set ℂ, s.Finite ∧ ∀ K : Subfield ℂ, s ⊆ K →
    ∀ g : GL (Fin n) ℂ, (∀ i j, g.val i j ∈ K) → ∀ i j, ξ g i j ∈ K := by
  obtain ⟨⟨N, P, hP⟩, -⟩ := h
  refine ⟨⋃ i, ⋃ j, (P i j).coeffs, Set.finite_iUnion fun i => Set.finite_iUnion fun j => Finset.finite_toSet _,
    fun K hK g hg i j => ?_⟩
  rw [(eq_div_iff (pow_ne_zero N g.det_ne_zero)).2 (hP g i j), MvPolynomial.eval_eq, Matrix.det_apply']
  refine div_mem (sum_mem fun m hm => mul_mem (hK ?_) (prod_mem fun x _ => pow_mem (hg _ _) _))
    (pow_mem (sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun x _ => hg _ _)) _)
  exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, MvPolynomial.coeff_mem_coeffs m (MvPolynomial.mem_support_iff.1 hm)⟩⟩
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} (l : AlgebraicWeight₂ (A0 k n))
theorem rho_mem : ∃ E₀ : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E₀ ∧ ∀ γ a b, ι.symm (l.ρ γ a b) ∈ E₀ := by
  choose s sf hs using fun i => xi_mem (l.hw i)
  let b := Module.finBasis ℚ k
  let T : Set (Ql p) := ι.symm '' ((⋃ i, s i) ∪ Set.range fun x : (A0 k n).I × _ => (A0 k n).φ x.1 (b x.2))
  haveI : Finite T := ((Set.finite_iUnion sf).union (Set.finite_range _)).image _
  refine ⟨IntermediateField.adjoin ℚ_[p] T, IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
    fun γ x y => ?_⟩
  let K : Subfield ℂ := (IntermediateField.adjoin ℚ_[p] T).toSubfield.comap ι.symm.toRingHom
  show (∏ i, l.ξ i ((A0 k n).gl i γ.1) (x i) (y i)) ∈ K
  refine prod_mem fun i _ => hs i K (fun z hz => IntermediateField.subset_adjoin _ _ ⟨z, .inl (Set.mem_iUnion.2 ⟨i, hz⟩), rfl⟩) _
    (fun u v => ?_) _ _
  show (A0 k n).φ i (γ.1.val u v) ∈ K
  rw [← b.sum_repr (γ.1.val u v), map_sum]
  refine sum_mem fun z _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨_, .inr ⟨(i, z), rfl⟩, rfl⟩)
theorem tau (q : HermitianMatrixFrame (A0 k n)) (qe : q.e = e0 k (n + 1)) : ∃ τ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) →* Matrix (∀ i, Fin (l.d i)) (∀ i, Fin (l.d i)) ℂ,
    (∀ γ, τ (rationalUnitaryInclusion γ) = l.ρ γ) ∧ (∀ g, (∀ w ∈ ovP k p, pG q w g = 1) → τ g = 1) ∧ ∀ x y, Continuous fun g => ι.symm (τ g x y) := by
  obtain ⟨pl, ext, c1, c2, -, c4⟩ := (DefiniteUnitaryGroup.tEmb k).1 p
  let t : (A0 k n).I → (k →+* Ql p) := fun i => ι.symm.toRingHom.comp ((A0 k n).φ i)
  let al : (A0 k n).I → (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) →* GL (Fin (n + 1)) (Ql p)) := fun i =>
    (Matrix.GeneralLinearGroup.map (ext (t i))).comp (pG q (pl (t i)))
  refine ⟨DefiniteUnitaryGroup.piHom fun i => (l.ξ i).comp ((Matrix.GeneralLinearGroup.map ι.toRingHom).comp (al i)),
    fun γ => ?_, fun g hg => ?_, fun x y => ?_⟩
  · ext x y
    refine Finset.prod_congr rfl fun i _ => congrFun (congrFun (congrArg (l.ξ i) ?_) _) _
    ext u v
    have : (q.e (rationalUnitaryInclusion γ).1).val = γ.1.val.map (algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) := by
      rw [qe]; exact e0_rat γ.1
    show ι (ext (t i) (AutomorphicRepresentationsGL.ev _ ((q.e (rationalUnitaryInclusion γ).1).val u v))) = (A0 k n).φ i (γ.1.val u v)
    rw [this]
    exact (congrArg ι (c2 (t i) (γ.1.val u v))).trans (ι.apply_symm_apply _)
  · rw [← map_one (DefiniteUnitaryGroup.piHom fun i => (l.ξ i).comp ((Matrix.GeneralLinearGroup.map ι.toRingHom).comp (al i)))]
    ext x y
    refine Finset.prod_congr rfl fun i _ => congrFun (congrFun (congrArg (l.ξ i) ?_) _) _
    simp only [al, MonoidHom.comp_apply, hg _ ((c4 _).2 ⟨_, rfl⟩), map_one]
  · change Continuous fun g => ι.symm (∏ i, l.ξ i (Matrix.GeneralLinearGroup.map ι.toRingHom (al i g)) (x i) (y i))
    simp only [map_prod]
    refine continuous_finsetProd _ fun i _ => DefiniteUnitaryGroup.continuous_highestWeightRep_entry ι (l.hw i) _ ?_ _ _
    exact (Units.continuous_val.comp ((AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ _).comp (q.e.continuous.comp continuous_subtype_val))).matrix_map (c1 _)
end wt
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {n : ℕ} {A : Arc (E := E) 𝔅 (n + 1)} (q : HermitianMatrixFrame A)
theorem pG_jG_eq_one_of_ne {w u : Pl E} (hw : cP w ≠ w) (h1 : u ≠ w) (h2 : u ≠ cP w) (a) : pG q u (jG q hw a) = 1 := by
  rw [pG_eq_cp, frame_splitPlaceSection, component_localEmbedding_of_ne₂ h1 h2]
theorem jG_mem_U1 {w : Pl E} (hw : cP w ≠ w) {a} (ha : a ∈ Kw w (n + 1)) : jG q hw a ∈ U1 q := by
  refine (mem_U1 q).2 fun u => ?_
  rw [frame_splitPlaceSection]
  by_cases e1 : u = w
  · subst e1; rw [cp_jF_self₃ hw]; exact ha
  by_cases e2 : u = cP w
  · subst e2; rw [cp_cP_jF_eq_Jm hw]; exact conjugateTransposeInverse_mem_maximalCompact rfl ha
  · rw [component_localEmbedding_of_ne₂ e1 e2]; exact one_mem _
theorem sph_U1 {g} (hg : FixesSphericalVector q g) : g ∈ U1 q := (mem_U1 q).2 fun u => by
  have h := hg u
  split_ifs at h with e
  · exact h
  · rw [h]; exact one_mem _
theorem sph_one {g} (hg : FixesSphericalVector q g) {w} (hw : cP w ≠ w) : pG q w g = 1 := by
  have h := hg w
  rwa [if_neg hw] at h
theorem localComponent_iff_occurs {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} {Y w} (hw : cP w ≠ w) {ρ} : IsSplitLocalComponent q M Y w ρ ↔ LocA.OccursAlong (jG q hw) M Y ρ := by
  refine ⟨fun ⟨g, j, j0, jN, jh⟩ => ⟨g.1, g.2, j, j0, jN, fun a y => ?_⟩,
    fun ⟨g1, g2, j, j0, jN, jh⟩ => ⟨⟨g1, g2⟩, j, j0, jN, fun g hg y => ?_⟩⟩
  · have := jh (jG q hw a) (fun u h1 h2 => pG_jG_eq_one_of_ne q hw h1 h2 a) y
    rwa [← pG_eq_cp, (spl q hw).pj] at this
  · have := jh (pG q w g) y
    rwa [splitPlaceSection_projection q hw hg] at this
def SphericalVectorFixers (S : Set (Pl E)) : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) := {g | (g ∈ U1 q ∧ ∀ w ∈ S, pG q w g = 1) ∨ FixesSphericalVector q g}
theorem glob (os : LocalOrbitalIntegralBasics) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) {Y} (hY : IsIrreducibleSubrepresentation M Y) (sY : IsSphericalAtInertPlaces q M Y) (S : Finset (Pl E))
    (Sc : ∀ w ∈ S, cP w ∈ S) (off : ∀ w ∉ S, cP w ≠ w → ∃ ρ, IsSplitLocalComponent q M Y w ρ ∧ ρ.Sph) :
    ∃ y ∈ Y, y ≠ 0 ∧ ∀ g ∈ SphericalVectorFixers q S, M.π g y = y := by
  suffices ∀ T : Finset (Pl E), (∃ y ∈ Y, y ≠ 0 ∧ ∀ g ∈ SphericalVectorFixers q (S ∪ T), M.π g y = y) → ∃ y ∈ Y, y ≠ 0 ∧ ∀ g ∈ SphericalVectorFixers q S, M.π g y = y by
    obtain ⟨y, yY, y0, hy⟩ := sY
    obtain ⟨V, hV, sub⟩ := (mem_nhds_subtype _ _ _).1 (LocalHarmonicAnalysis.smooth_iff.1 hM.1 y)
    obtain ⟨T, V', h1, h2⟩ := SimpleTraceFormula.Soft.exists_product_nhds_one_subset (q.e.symm ⁻¹' V) (q.e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hV))
    refine this T ⟨y, yY, y0, fun g hg => hg.elim (fun h => sub ?_) (hy g)⟩
    have := h2 (q.e g.1) (fun v hv => by rw [← pG_eq_cp, h.2 v (.inr hv)]; exact mem_of_mem_nhds (h1 v))
      fun v _ => (mem_U1 q).1 h.1 v
    simpa using this
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | insert w T hw ih =>
    rintro ⟨y, yY, y0, hy⟩
    refine ih ?_
    have key : ∀ (z : M.Y) g i, g ∈ U1 q → (∀ u ∈ (S ∪ T : Set (Pl E)), pG q u g = 1) → i ∈ U1 q → pG q w i = pG q w g →
        (∀ u ∈ (S ∪ T : Set (Pl E)), pG q u i = 1) → M.π i z = z →
        (∀ b ∈ SphericalVectorFixers q (S ∪ (insert w T : Finset _)), pG q w b = 1 → M.π b z = z) → M.π g z = z := fun z g i g1 g2 i1 i2 i3 i4 h => by
      have e : pG q w (i⁻¹ * g) = 1 := by rw [map_mul, map_inv, i2, inv_mul_cancel]
      rw [← mul_inv_cancel_left i g, map_mul, Module.End.mul_apply, h _ (.inl ⟨mul_mem (inv_mem i1) g1, fun u hu => ?_⟩) e, i4]
      by_cases a : u = w
      · rw [a, e]
      · have : u ∈ (S ∪ T : Set (Pl E)) := by simpa [a] using hu
        rw [map_mul, map_inv, i3 u this, g2 u this, inv_one, mul_one]
    by_cases a : w ∈ S ∨ cP w ∈ T
    · refine ⟨y, yY, y0, fun g hg => hg.elim (fun h => key y g 1 h.1 h.2 (one_mem _) ?_ (fun _ _ => map_one _) (by simp)
        fun b hb _ => hy b hb) fun h => hy g (.inr h)⟩
      rw [map_one, eq_comm]
      refine a.elim (fun a => h.2 w (.inl a)) fun a => ?_
      have := component_conjPlace_eq_one₂ q (h.2 _ (.inr a))
      rwa [conjPlace_conjPlace_eq_self] at this
    push Not at a
    have nw : ∀ u ∈ (S ∪ T : Set (Pl E)), u ≠ w ∧ u ≠ cP w := fun u hu => ⟨fun e => hu.elim (fun h => a.1 (e ▸ h)) fun h => hw (e ▸ h),
      fun e => hu.elim (fun h => a.1 (conjPlace_conjPlace_eq_self w ▸ Sc _ (e ▸ h))) fun h => a.2 (e ▸ h)⟩
    by_cases c : cP w = w
    · refine ⟨y, yY, y0, fun g hg => hg.elim (fun h => ?_) fun h => hy g (.inr h)⟩
      have m : finiteAdelicPlaceInclusion w (pG q w g) ∈ FiniteAdelicUnitaryGroup₂ E (n + 1) := mem_finiteAdelicUnitary_iff_localComponent.2 fun u u' e => by
        by_cases b : u = w
        · subst b
          obtain rfl : u = u' := c.symm.trans e
          rw [cp_iw_self]; exact mem_finiteAdelicUnitary_iff_localComponent.1 (e_mem q g) _ _ e
        · rw [cp_iw_eq_one_of_ne _ b, cp_iw_eq_one_of_ne, map_one]
          exact fun h => b (by rw [← conjPlace_conjPlace_eq_self u, e, h, c])
      have ev : q.e ((phi q).symm ⟨_, m⟩).1 = finiteAdelicPlaceInclusion w (pG q w g) := by rw [← phi_val, MulEquiv.apply_symm_apply]
      have sp : FixesSphericalVector q ((phi q).symm ⟨_, m⟩) := fun u => by
        rw [ev]
        by_cases b : u = w
        · subst b; rw [if_pos c, cp_iw_self]; exact (mem_U1 q).1 h.1 u
        · rw [cp_iw_eq_one_of_ne _ b]; split_ifs; exacts [one_mem _, rfl]
      exact key y g _ h.1 h.2 (sph_U1 q sp) (by rw [pG_eq_cp, ev, cp_iw_self]) (fun u hu => by rw [pG_eq_cp, ev, cp_iw_eq_one_of_ne _ (nw u hu).1])
        (hy _ (.inr sp)) fun b hb _ => hy b hb
    obtain ⟨ρ, hρ, v, v0, hv⟩ := off w a.1 c
    obtain ⟨-, ir, j, j0, jN, jh⟩ := (localComponent_iff_occurs q c).1 hρ
    obtain ⟨z, zY, z0, z1, z2⟩ := step (spl q c) hM hY (os E w (n + 1)).2.2.1 (jN v)
      (fun e => v0 (AutomorphicRepresentationsGL.Loc.inj_of ir j0 (fun g y e => by rw [jh, e, map_zero]) (e.trans (map_zero j).symm)))
      (fun k hk => by rw [← jh, hv k hk]) yY y0
    refine ⟨z, zY, z0, fun g hg => hg.elim (fun h => ?_) fun h => z2 g (sph_one q h c) (hy g (.inr h))⟩
    have gk : pG q w g ∈ Kw w (n + 1) := (mem_U1 q).1 h.1 w
    exact key z g (jG q c (pG q w g)) h.1 h.2 (jG_mem_U1 q c gk) ((spl q c).pj _) (fun u hu => pG_jG_eq_one_of_ne q c (nw u hu).1 (nw u hu).2 _)
      (z1 _ gk) fun b hb e => z2 b e (hy b hb)
end UnitaryTraceFormula.SmallMatrixCongruences
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ql Ol)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SmallMatrixCongruences
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {n : ℕ} {A : Arc (E := E) 𝔅 (n + 1)} (q : HermitianMatrixFrame A)
theorem exists_local_eigenvector {w} (hw : cP w ≠ w) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) {Y} (hY : IsIrreducibleSubrepresentation M Y) {y} (yY : y ∈ Y) (y0 : y ≠ 0)
    (J : Subgroup (GLv (Fin (n + 1)) w)) (c : GLv (Fin (n + 1)) w → ℂ) (h : ∀ k ∈ J, M.π (jG q hw k) y = c k • y) :
    ∃ ρ, IsSplitLocalComponent q M Y w ρ ∧ ∃ v, v ≠ 0 ∧ ∀ k ∈ J, ρ.π k v = c k • v := by
  obtain ⟨ρ, ho, -, t', t0, ht⟩ := exists_admissible_constituent_of_ne_zero (spl q hw) hY hM (LinearMap.toSpanSingleton ℂ _ y) (fun c => Y.smul_mem c yY) (x₀ := 1)
    (by simpa using y0) J (fun k => c k • LinearMap.id) fun k hk x => by
      show (c k • x) • y = M.π _ (x • y)
      rw [map_smul, h k hk, smul_smul, smul_eq_mul, mul_comm]
  refine ⟨ρ, (localComponent_iff_occurs q hw).2 ho, t' 1, fun e => t0 (LinearMap.ext_ring e), fun k hk => ?_⟩
  rw [← ht k hk 1, ← map_smul]; rfl
def HeckeCosetImages (S : Finset (Pl E)) (x : Ix (n + 1) S) : Finset (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) :=
  if h : (UnitaryTraceComparison.dc (Kw x.1.1 (n + 1)) (tk x.1.1 (n + 1) x.2)).Finite then h.toFinset.image fun c => jG q x.1.2.2 c.out else ∅
variable {S : Finset (Pl E)} (Sc : ∀ w ∈ S, cP w ∈ S)
include Sc
theorem pG_jG_eq_one_of_mem {w} (h : w ∉ S) (hw : cP w ≠ w) (a) : ∀ u ∈ S, pG q u (jG q hw a) = 1 := fun u hu =>
  pG_jG_eq_one_of_ne q hw (fun e => h (e ▸ hu)) (fun e => h (conjPlace_conjPlace_eq_self w ▸ Sc _ (e ▸ hu))) a
theorem pG_eq_one_of_mem_JJ (x : Ix (n + 1) S) : ∀ g ∈ HeckeCosetImages q S x, ∀ u ∈ S, pG q u g = 1 := fun g hg => by
  unfold HeckeCosetImages at hg
  split_ifs at hg
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hg
    exact pG_jG_eq_one_of_mem q Sc x.1.2.1 _ _
  · simp at hg
theorem jG_mem_US {w} (h : w ∉ S) (hw : cP w ≠ w) {a} (ha : a ∈ Kw w (n + 1)) : jG q hw a ∈ SphericalVectorFixers q S :=
  .inl ⟨jG_mem_U1 q hw ha, pG_jG_eq_one_of_mem q Sc h hw a⟩
theorem hecke_eigenvalue_eq_satake₂ (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) {l : AlgebraicWeight₂ A} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} {i} (af : IsAlgebraicAutomorphicForms M l i) {Y} (hY : IsIrreducibleSubrepresentation M Y) {y} (yY : y ∈ Y)
    (hy : ∀ g ∈ SphericalVectorFixers q S, M.π g y = y) {lam : Pl E → Multiset ℂ}
    (off : ∀ w ∉ (S : Set (Pl E)), cP w ≠ w → ∃ ρ, IsSplitLocalComponent q M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = lam w) (x : Ix (n + 1) S) :
    (lam x.1.1).card = n + 1 ∧ TT (HeckeCosetImages q S x) (i y) = ev x.1.1 (n + 1) x.2 (lam x.1.1) • i y := by
  obtain ⟨ρ, h1, h2, h3⟩ := off _ x.1.2.1 x.1.2.2
  obtain ⟨ad, -, -, -, -, -, -, h⟩ := lr os hl E (n + 1) x.1.1 n.succ_pos ρ h1.1
  obtain ⟨c, -, -, -, h, -⟩ := h h2
  have fin := (hl os E x.1.1 (n + 1) (tk x.1.1 (n + 1) x.2)).1
  have := eig (spl q x.1.2.2) hY ((localComponent_iff_occurs q _).1 h1) ad fin (fun u hu => h u hu x.2 (Nat.lt_succ_iff.1 x.2.2)) yY
    fun k hk => hy _ (jG_mem_US q Sc x.1.2.1 _ hk)
  refine ⟨h3 ▸ c, ?_⟩
  rw [← h3, ← map_smul, ← this, map_sum, HeckeCosetImages, dif_pos fin]
  funext g
  show ∑ a ∈ _, _ = _
  rw [Finset.sum_image fun a _ b _ e => Quotient.out_injective (by
    simpa only [(spl q x.1.2.2).pj] using congrArg (pG q x.1.1) e), Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => (af.2.2 _ _ _).symm
def PP (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) (S : Finset (Pl E)) (w₀ : Pl E) (b : Submodule ℂ M.Y × (Pl E → Multiset ℂ)) (s : Ix (n + 1) S → ℂ) : Prop :=
  IsIrreducibleSubrepresentation M b.1 ∧ IsSphericalAtInertPlaces q M b.1 ∧ (∃ ρ, IsSplitLocalComponent q M b.1 w₀ ρ ∧ AutomorphicRepresentationsGL.SC ρ) ∧
    (∀ w ∉ (S : Set (Pl E)), cP w ≠ w → ∃ ρ, IsSplitLocalComponent q M b.1 w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = b.2 w) ∧
    ∀ x, (b.2 x.1.1).card = n + 1 ∧ s x = ev x.1.1 (n + 1) x.2 (b.2 x.1.1)
theorem mem_span_hecke_eigenforms (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) {l : AlgebraicWeight₂ A} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} {i} (af : IsAlgebraicAutomorphicForms M l i) (hM : IsSmoothAdmissibleUnitarisable M)
    {w₀ : Pl E} (hw : cP w₀ ≠ w₀) (U : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) (V : Subgroup (GLv (Fin (n + 1)) w₀)) (c : GLv (Fin (n + 1)) w₀ → ℂ)
    (h1 : ∀ g ∈ SphericalVectorFixers q S, g ∈ U ∧ c (pG q w₀ g) = 1) (h2 : ∀ a ∈ V, jG q hw a ∈ U)
    (sc : ∀ ρ : Rp (GLv (Fin (n + 1)) w₀), ρ.Good → ∀ v, v ≠ 0 → (∀ u ∈ V, ρ.π u v = c u • v) → AutomorphicRepresentationsGL.SC ρ)
    (y : M.Y) (hr : ∀ u ∈ U, ∀ g, i y (g * u) = c (pG q w₀ u) • i y g) : i y ∈ Submodule.span ℂ {Ψ | IsEquivariantSmoothForm rationalUnitaryInclusion l.ρ Ψ ∧ Ψ ≠ 0 ∧
          ∃ b s, PP q M S w₀ b s ∧ ∀ x, TT (HeckeCosetImages q S x) Ψ = s x • Ψ} := by
  let D : Submodule ℂ M.Y :=
    { carrier := {z | ∀ u ∈ U, M.π u z = c (pG q w₀ u) • z}
      add_mem' := fun {a b} ha hb k hk => by rw [map_add, ha k hk, hb k hk, smul_add]
      zero_mem' := fun k hk => by simp
      smul_mem' := fun c a ha k hk => by rw [map_smul, ha k hk, smul_comm] }
  have yD := (UnitaryDescentAscent.ss Sf.locallyProfinite_finAdelicUnitary hM).span_fn (Y := ⊤) (D := D) (fun _ _ _ => trivial)
    (fun f a z hz u hu => by rw [← a, hz u hu, map_smul])
    ⟨Submodule.mem_top (x := y), fun u hu => af.1 (funext fun g => by rw [af.2.2, hr u hu, map_smul]; rfl)⟩
  refine Submodule.mem_comap.1 ((iSup_le (a := Submodule.comap i _) fun N z hz => ?_) yD)
  by_cases z0 : z = 0
  · rw [z0]; exact zero_mem _
  have hN := N.2.1
  have zD : ∀ u ∈ U, M.π u z = c (pG q w₀ u) • z := hz.2
  have fz : ∀ g ∈ SphericalVectorFixers q S, M.π g z = z := fun g hg => by rw [zD g (h1 g hg).1, (h1 g hg).2, one_smul]
  have : ∀ w, ∃ s, w ∉ (S : Set (Pl E)) → cP w ≠ w → ∃ ρ, IsSplitLocalComponent q M N.1 w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = s := fun w => by
    by_cases h : w ∉ S ∧ cP w ≠ w
    · obtain ⟨ρ, a, v, v0, b⟩ := exists_local_eigenvector q h.2 hM hN hz.1 z0 (Kw w (n + 1)) (fun _ => 1) fun k hk => by
        rw [fz _ (jG_mem_US q Sc h.1 _ hk), one_smul]
      exact ⟨_, fun _ _ => ⟨ρ, a, ⟨v, v0, by simpa using b⟩, rfl⟩⟩
    · exact ⟨0, fun a b => (h ⟨a, b⟩).elim⟩
  choose lam off using this
  have hk := hecke_eigenvalue_eq_satake₂ q Sc os hl lr af hN hz.1 fz off
  obtain ⟨ρ, a, v, v0, b⟩ := exists_local_eigenvector q hw hM hN hz.1 z0 V c fun a ha => by rw [zD _ (h2 a ha), (spl q hw).pj]
  exact Submodule.subset_span ⟨(af.2.1 _).1 ⟨z, rfl⟩, fun e => z0 (af.1 (e.trans (map_zero i).symm)), (N.1, lam), _,
    ⟨hN, ⟨z, hz.1, z0, fun g hg => fz g (.inr hg)⟩, ⟨ρ, a, sc ρ a.1 v v0 b⟩, off, fun x => ⟨(hk x).1, rfl⟩⟩, fun x => (hk x).2⟩
omit Sc in
theorem kmJ (os : LocalOrbitalIntegralBasics) {w : Pl E} (hw : cP w ≠ w) (W : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) (oW : IsOpen (W : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅))) :
    ∃ m, ∀ k ≥ m, ∀ a ∈ PrincipalCongruenceSubgroup₆ w (n + 1) k, jG q hw a ∈ W ⊓ U1 q := by
  have sp := spl q hw
  obtain ⟨-, oK, -, -, -, km, bi, -⟩ := os E w (n + 1)
  obtain ⟨J, oJ, cJ, sJ⟩ := sp.lg1 _ (((oW.preimage sp.c1).inter oK).mem_nhds ⟨by simp, one_mem _⟩)
  obtain ⟨m, hm⟩ := bi (fun g => if g ∈ J then 1 else 0) ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [(oJ.preimage (continuous_const_mul x⁻¹)).mem_nhds (show x⁻¹ * x ∈ J by simp)] with y hy
    rw [← mul_inv_cancel_left x y]
    simp only [J.mul_mem_cancel_right hy], HasCompactSupport.intro' cJ (J.isClosed_of_isOpen oJ) fun x hx => if_neg hx⟩
  refine ⟨m, fun k hk a ha => ?_⟩
  have : a ∈ J := by
    have := (hm a (antitone_nat_of_succ_le (f := PrincipalCongruenceSubgroup₆ w (n + 1)) (fun m => (km m).2.1) hk ha) 1).1
    by_contra h
    simp [h] at this
  exact ⟨(sJ this).1, jG_mem_U1 q hw (sJ this).2⟩
omit Sc in
theorem free (SA : SoftAt A) (hs : ∀ i a, A.sg i a = 1) (hinj : ∀ (u : Pl E) (b : UnitarySubgroupOfUnits 𝔅), pG q u (rationalUnitaryInclusion b) = 1 → b = 1) {w : Pl E}
    {V : Subgroup (GLv (Fin (n + 1)) w)} (tf : ∀ u ∈ V, IsOfFinOrder u → u = 1) (γ g) (h1 : g⁻¹ * rationalUnitaryInclusion γ * g ∈ U1 q)
    (h2 : pG q w (g⁻¹ * rationalUnitaryInclusion γ * g) ∈ V) : γ = 1 := by
  let f : UnitarySubgroupOfUnits 𝔅 →* UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 := (MulAut.conj g⁻¹).toMonoidHom.comp rationalUnitaryInclusion
  have hf : ∀ δ, f δ = g⁻¹ * rationalUnitaryInclusion δ * g := fun δ => by simp [f]
  have fo : IsOfFinOrder γ := finite_powers.1 ((show Set.Finite {γ | g⁻¹ * rationalUnitaryInclusion γ * g ∈ U1 q} from
    (lat A n.succ_pos hs).stab (U1_cpt q SA) g).subset (by
      rintro _ ⟨r, rfl⟩
      show g⁻¹ * rationalUnitaryInclusion (γ ^ r) * g ∈ U1 q
      rw [← hf, map_pow, hf]; exact pow_mem h1 r))
  have := tf _ h2 (hf γ ▸ (pG q w).isOfFinOrder (f.isOfFinOrder fo))
  rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one] at this
  exact hinj _ _ (mul_eq_right.1 this.symm)
theorem lev (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) (car : SupercuspidalForcingCharacters) (SA : SoftAt A) (hs : ∀ i a, A.sg i a = 1)
    (hinj : ∀ (u : Pl E) (b : UnitarySubgroupOfUnits 𝔅), pG q u (rationalUnitaryInclusion b) = 1 → b = 1) {l : AlgebraicWeight₂ A} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} {i} (af : IsAlgebraicAutomorphicForms M l i) (hM : IsSmoothAdmissibleUnitarisable M)
    {p : ℕ} (pp : p.Prime) {w₀ : Pl E} (h0 : w₀ ∈ ovP E p) (hw : cP w₀ ≠ w₀) (wS : w₀ ∈ S)
    (W : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) (oW : IsOpen (W : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅))) (uW : SphericalVectorFixers q S ⊆ W) (k₀ : ℕ) :
    ∃ (U : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) (k : ℕ) (χ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 → ZMod (p ^ k)), U ≤ W ∧
      k₀ ≤ k ∧ (∀ γ g, g⁻¹ * rationalUnitaryInclusion γ * g ∈ U → γ = 1) ∧ (∀ u ∈ U, ∀ v ∈ U, χ (u * v) = χ u + χ v) ∧
      ∀ ψ : AddChar (ZMod (p ^ k)) ℂ, ψ ≠ 1 → ∀ Φ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 → (∀ i, Fin (l.d i)) → ℂ, (∀ γ g, Φ (rationalUnitaryInclusion γ * g) = l.ρ γ *ᵥ Φ g) →
        (∀ u ∈ U, ∀ g, Φ (g * u) = ψ (χ u) • Φ g) → Φ ∈ Submodule.span ℂ {Ψ | IsEquivariantSmoothForm rationalUnitaryInclusion l.ρ Ψ ∧ Ψ ≠ 0 ∧
          ∃ b s, PP q M S w₀ b s ∧ ∀ x, TT (HeckeCosetImages q S x) Ψ = s x • Ψ} := by
  have sp := spl q hw
  obtain ⟨m, hm⟩ := kmJ q os hw W oW
  obtain ⟨V, k, χ, kk, VK, oV, oχ, tf, sc⟩ := car os E w₀ (n + 1) p (max k₀ m) n.succ_pos pp h0
  obtain ⟨c, hc⟩ : ∃ c : GLv (Fin (n + 1)) w₀ → ZMod (p ^ k), ∀ a : V, c a = (χ a).toAdd :=
    ⟨fun a => if h : a ∈ V then (χ ⟨a, h⟩).toAdd else 0, fun a => dif_pos a.2⟩
  have c1 : c 1 = 0 := (hc 1).trans (congrArg _ (map_one χ))
  have cm' : ∀ a ∈ V, ∀ b ∈ V, c (a * b) = c a + c b := fun a ha b hb => by
    have := hc (⟨a, ha⟩ * ⟨b, hb⟩)
    rwa [map_mul, toAdd_mul, ← hc, ← hc] at this
  have US1 : ∀ g ∈ SphericalVectorFixers q S, pG q w₀ g = 1 := fun g hg => hg.elim (fun h => h.2 _ wS) fun h => sph_one q h hw
  refine ⟨W ⊓ U1 q ⊓ V.comap (pG q w₀), k, fun g => c (pG q w₀ g), fun g hg => hg.1.1, (le_max_left _ _).trans kk,
    fun γ g h => free q SA hs hinj tf γ g h.1.2 h.2, fun u hu v hv => ?_, fun ψ h1 Φ hl' hr => ?_⟩
  · have a : pG q w₀ u ∈ V := hu.2
    have b : pG q w₀ v ∈ V := hv.2
    beta_reduce
    rw [map_mul]
    exact cm' _ a _ b
  beta_reduce at hr
  obtain ⟨y, rfl⟩ := (af.2.1 Φ).2 ⟨hl', W ⊓ U1 q ⊓ V.comap (pG q w₀) ⊓ (χ.ker.map V.subtype).comap (pG q w₀),
    (((oW.inter (U1_open q SA)).inter (oV.preimage sp.cp))).inter (oχ.preimage sp.cp), fun u hu g => by
      obtain ⟨a, ha, e⟩ := hu.2
      have : c (pG q w₀ u) = 0 := by
        rw [← e]; exact (hc a).trans (congrArg _ ha)
      rw [hr u hu.1, this, ψ.map_zero_eq_one, one_smul]⟩
  refine mem_span_hecke_eigenforms q Sc os hl lr af hM hw (W ⊓ U1 q ⊓ V.comap (pG q w₀)) V (fun a => ψ (c a)) (fun g hg => ⟨⟨⟨uW hg, hg.elim (·.1) (sph_U1 q)⟩, ?_⟩, ?_⟩)
    (fun a ha => ⟨hm _ (le_max_right k₀ m) a (VK ha), ?_⟩)
    (fun ρ a v v0 b => sc ψ.toMonoidHom.toHomUnits (fun e => h1 ?_) ρ a ⟨v, v0, fun u => ?_⟩) y hr
  · show pG q w₀ g ∈ V
    rw [US1 g hg]; exact one_mem _
  · beta_reduce
    rw [US1 g hg, c1, ψ.map_zero_eq_one]
  · show pG q w₀ _ ∈ V
    rwa [sp.pj]
  · ext z
    simpa using congrArg Units.val (DFunLike.congr_fun e (Multiplicative.ofAdd z))
  · rw [b u u.2, hc]; rfl
end UnitaryTraceFormula.SmallMatrixCongruences
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ql Ol)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SmallMatrixCongruences
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem rat_inj {A : Arc (E := E) (StandardMatrixAlgebra E (n + 1)) (n + 1)} (q : HermitianMatrixFrame A) (qe : q.e = e0 E (n + 1)) (u : Pl E)
    (b : UnitarySubgroupOfUnits (StandardMatrixAlgebra E (n + 1))) (h : pG q u (rationalUnitaryInclusion b) = 1) : b = 1 := by
  let f : E →+* Fv E u := (AutomorphicRepresentationsGL.ev u).comp (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
  have e1 : (cp u (q.e (rationalUnitaryInclusion b).1)).val = b.1.val.map f := by
    have : (q.e (rationalUnitaryInclusion b).1).val = b.1.val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
      rw [qe]; exact e0_rat b.1
    show (q.e (rationalUnitaryInclusion b).1).val.map (AutomorphicRepresentationsGL.ev u) = _
    rw [this]; rfl
  have e2 : b.1.val.map f = (1 : StandardMatrixAlgebra E (n + 1)).map f := by
    rw [← e1, Matrix.map_one _ (map_zero f) (map_one f)]
    exact congrArg Units.val h
  exact Subtype.ext (Units.ext (Matrix.map_injective f.injective e2))
end SmallMatrixCongruences
open SmallMatrixCongruences in
theorem fS : SupercuspidalCongruencesOfInputs := by
  intro h0 hl lr _ car k _ _ p _ ι n l l' D D' Y S lam w₀ _ hp hw₀ Sc hY sY off
  have os := h0.2.2.1
  have SA : SoftAt (A0 k n) := h0.2.2.2.2.1 k (StandardMatrixAlgebra k (n + 1)) (n + 1) (A0 k n) n.succ_pos
  have hs : ∀ i a, (A0 k n).sg i a = 1 := fun _ _ => rfl
  have qq : D.q.e = D'.q.e := D.qe.trans D'.qe.symm
  unfold IsSphericalAtInertPlaces at sY
  unfold DefiniteUnitaryForms₂.Off IsSplitLocalComponent at off
  rw [qq] at sY off
  set q := D'.q
  obtain ⟨y, yY, y0, hy⟩ := glob q os D.tr.1 hY sY S Sc fun w a b => (off w a b).imp fun ρ h => ⟨h.1, h.2.1⟩
  have hk := hecke_eigenvalue_eq_satake₂ q Sc os hl lr D.af hY yY hy off
  obtain ⟨τ, t1, t2, t3⟩ := tau ι l q D'.qe
  obtain ⟨τ', s1, s2, s3⟩ := tau ι l' q D'.qe
  have hc := (lat (A0 k n) n.succ_pos hs).cpt
  have fo := (D.af.2.1 _).1 ⟨y, rfl⟩
  have F0 : D.i y ≠ 0 := fun e => y0 (D.af.1 (e.trans (map_zero _).symm))
  have e' : τ'.comp rationalUnitaryInclusion = l'.ρ := MonoidHom.ext s1
  have one : ∀ g ∈ SphericalVectorFixers q S, ∀ w ∈ ovP k p, pG q w g = 1 := fun g hg w h =>
    hg.elim (fun a => a.2 w (hp w h).2) fun a => sph_one q a (hp w h).1
  haveI : Nonempty (∀ i, Fin (l'.d i)) := ⟨fun i => Classical.choice (by
    obtain ⟨v, v0, -⟩ := (l'.hw i).2.2
    exact ⟨(Function.ne_iff.1 v0).choose⟩)⟩
  obtain ⟨α, a1, a2⟩ := core (ι := ι) hc t3 s3 (F := D.i y) (fun γ g => by rw [t1]; exact fo.1 γ g) F0 (LocalHarmonicAnalysis.stab D.M.π y) (D.tr.1.1 y)
    (fun u hu g => by rw [← D.af.2.2, show D.M.π u y = y from hu]) (SphericalVectorFixers q S)
    (fun g hg => ⟨hy g hg, t2 g (one g hg), s2 g (one g hg)⟩) (HeckeCosetImages q S)
    (fun x g hg => ⟨t2 g fun w h => pG_eq_one_of_mem_JJ q Sc x g hg w (hp w h).2, s2 g fun w h => pG_eq_one_of_mem_JJ q Sc x g hg w (hp w h).2⟩) _
    (fun x => (hk x).2) (PP q D'.M S w₀) (fun W oW uW k₀ => by
      simp only [e', s1]
      exact lev q Sc os hl lr car SA hs (rat_inj q D'.qe) D'.af D'.tr.1 Fact.out hw₀ (hp _ hw₀).1 (hp _ hw₀).2 W oW uW k₀)
  obtain ⟨E₀, f0, r0⟩ := rho_mem ι l
  obtain ⟨E', f1, r1⟩ := eigenvalues_mem_finite_extension (ι := ι) hc E₀ r0 fo F0 (HeckeCosetImages q S) _ fun x => (hk x).2
  refine ⟨α, fun x => ⟨(hk x).1, a1 x⟩, ⟨E', f1, fun x => by simpa [← a1] using r1 x⟩, fun m => ?_⟩
  obtain ⟨J, _, Z, b, b1, b2⟩ := a2 m
  exact ⟨J, inferInstance, fun j => (Z j).1, fun j => (Z j).2, b, b1, b2⟩
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ql Ol)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SmallMatrixCongruences
theorem xi_one {n d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep (0 : Fin n → ℤ) ξ) (g) : ξ g = 1 := by
  obtain ⟨rfl, h2⟩ := UnitaryBaseChange.ExteriorWeightCohomology.hw0 (UnitaryBaseChange.Wt.isHW_xiU h) (UnitaryBaseChange.Wt.xiU_unitary h)
  have := UnitaryBaseChange.Wt.trace_xiU h g
  rw [h2] at this
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simpa [Matrix.trace] using this.symm
end SmallMatrixCongruences
open SmallMatrixCongruences in
theorem fS0 : Crystallinity.WeightZeroCongruenceReduction := by
  intro h0 hl lr _ car k _ _ p _ ι n l D Y S lam w₀ a0 _ hw₀ hw wS Sc hY sY off
  have os := h0.2.2.1
  have SA : SoftAt (A0 k n) := h0.2.2.2.2.1 k (StandardMatrixAlgebra k (n + 1)) (n + 1) (A0 k n) n.succ_pos
  have hs : ∀ i a, (A0 k n).sg i a = 1 := fun _ _ => rfl
  obtain ⟨y, yY, y0, hy⟩ := glob D.q os D.tr.1 hY sY S Sc fun w a b => (off w a b).imp fun ρ h => ⟨h.1, h.2.1⟩
  have hk := hecke_eigenvalue_eq_satake₂ D.q Sc os hl lr D.af hY yY hy off
  have r1 : ∀ γ, l.ρ γ = 1 := fun γ => by
    rw [← map_one l.ρ]
    ext x y
    refine Finset.prod_congr rfl fun i _ => ?_
    have := l.hw i
    rw [a0] at this
    simp only [MonoidHom.comp_apply, xi_one this]
  have hc := (lat (A0 k n) n.succ_pos hs).cpt
  have fo := (D.af.2.1 _).1 ⟨y, rfl⟩
  have F0 : D.i y ≠ 0 := fun e => y0 (D.af.1 (e.trans (map_zero _).symm))
  let τ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) →* Matrix (∀ i, Fin (l.d i)) (∀ i, Fin (l.d i)) ℂ := 1
  have s1 : ∀ γ, τ (rationalUnitaryInclusion γ) = l.ρ γ := fun γ => (r1 γ).symm
  have s3 : ∀ x y, Continuous fun g => ι.symm (τ g x y) := fun x y =>
    continuous_const (y := ι.symm ((1 : Matrix (∀ i, Fin (l.d i)) (∀ i, Fin (l.d i)) ℂ) x y))
  have e' : τ.comp rationalUnitaryInclusion = l.ρ := MonoidHom.ext s1
  haveI : Nonempty (∀ i, Fin (l.d i)) := ⟨fun i => Classical.choice (by
    obtain ⟨v, v0, -⟩ := (l.hw i).2.2
    exact ⟨(Function.ne_iff.1 v0).choose⟩)⟩
  obtain ⟨α, a1, a2⟩ := core (ι := ι) hc s3 s3 (F := D.i y) (fun γ g => by rw [s1]; exact fo.1 γ g) F0 (LocalHarmonicAnalysis.stab D.M.π y) (D.tr.1.1 y)
    (fun u hu g => by rw [← D.af.2.2, show D.M.π u y = y from hu]) (SphericalVectorFixers D.q S)
    (fun g hg => ⟨hy g hg, rfl, rfl⟩) (HeckeCosetImages D.q S) (fun x g hg => ⟨rfl, rfl⟩) _
    (fun x => (hk x).2) (PP D.q D.M S w₀) (fun W oW uW k₀ => by
      simp only [e', s1]
      exact lev D.q Sc os hl lr car SA hs (rat_inj D.q D.qe) D.af D.tr.1 Fact.out hw₀ hw wS W oW uW k₀)
  refine ⟨α, fun x => ⟨(hk x).1, a1 x⟩, fun m => ?_⟩
  obtain ⟨J, _, Z, b, b1, b2⟩ := a2 m
  exact ⟨J, inferInstance, fun j => (Z j).1, fun j => (Z j).2, b, b1, b2⟩
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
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
section abs
variable {G Γ κ : Type} [Group G] [Group Γ] [Fintype κ] [DecidableEq κ] [TopologicalSpace G] [IsTopologicalGroup G] {j : Γ →* G}
theorem nf_ext' (hc : ∃ Q : Set G, IsCompact Q ∧ ∀ g, ∃ γ, ∃ q ∈ Q, g = j γ * q) {ρ : Γ →* Matrix κ κ ℂ} {C C' : Matrix κ κ ℂ}
    (h1 : C * C' = 1) (h2 : C' * C = 1) (A : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A] (hρ : ∀ γ a b, (C * ρ γ * C') a b ∈ A)
    {F : G → κ → ℂ} (hF : IsEquivariantSmoothForm j ρ F) (F0 : F ≠ 0) (T : Set ℂ) (ht : ∀ t ∈ T, ∃ J : Finset G, TT J F = t • F) :
    ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ A ≤ M ∧ T ⊆ M := by
  let ρ' : Γ →* Matrix κ κ ℂ :=
    { toFun := fun γ => C * ρ γ * C'
      map_one' := by simp [h1]
      map_mul' := fun x y => by
        rw [map_mul]
        calc C * (ρ x * ρ y) * C' = C * ρ x * 1 * ρ y * C' := by simp only [Matrix.mul_assoc, Matrix.mul_one]
          _ = C * ρ x * C' * (C * ρ y * C') := by rw [← h2]; simp only [Matrix.mul_assoc] }
  refine nf_ext hc (ρ := ρ') A hρ (F := fun g => C *ᵥ F g) ⟨fun γ g => ?_, ?_⟩ (fun e => F0 ?_) T fun t h => ?_
  · show C *ᵥ F (j γ * g) = (C * ρ γ * C') *ᵥ (C *ᵥ F g)
    rw [hF.1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (C * ρ γ), h2, Matrix.mul_one]
  · obtain ⟨U, oU, hU⟩ := hF.2
    exact ⟨U, oU, fun u hu g => by simp only [hU u hu]⟩
  · funext g
    have this : C *ᵥ F g = 0 := congrFun e g
    have e2 : C' *ᵥ (C *ᵥ F g) = F g := by rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    rw [← e2]
    rw [this]
    simp
  · obtain ⟨J, hJ⟩ := ht t h
    refine ⟨J, funext fun g => ?_⟩
    have e : ∑ a ∈ J, F (g * a) = t • F g := congrFun hJ g
    show ∑ a ∈ J, C *ᵥ F (g * a) = t • C *ᵥ F g
    rw [← Matrix.mulVec_smul, ← e]
    exact (map_sum (Matrix.mulVecLin C) _ _).symm
end abs
section wt
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem rho_model (l : AlgebraicWeight₂ (A0 E n)) : ∃ (K₀ : IntermediateField ℚ ℂ) (C C' : Matrix (∀ i, Fin (l.d i)) (∀ i, Fin (l.d i)) ℂ),
    FiniteDimensional ℚ K₀ ∧ C * C' = 1 ∧ C' * C = 1 ∧ ∀ γ a b, (C * l.ρ γ * C') a b ∈ K₀ := by
  choose X X' h1 h2 h3 using fun i => model (l.hw i)
  let b := Module.finBasis ℚ E
  let T : Set ℂ := Set.range fun x : (A0 E n).I × _ => (A0 E n).φ x.1 (b x.2)
  haveI : Finite T := Set.finite_range _
  have fd := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := T) fun x hx => by
    obtain ⟨p, rfl⟩ := hx
    exact (Algebra.IsIntegral.isIntegral (R := ℚ) (b p.2)).map ((A0 E n).φ p.1).toRatAlgHom
  refine ⟨IntermediateField.adjoin ℚ T, UClH.kron X, UClH.kron X', fd, ?_, ?_, fun γ x y => ?_⟩
  · rw [UClH.kron_mul]; simp only [h1]; exact UClH.kron_one
  · rw [UClH.kron_mul]; simp only [h2]; exact UClH.kron_one
  let K : Subfield ℂ := (IntermediateField.adjoin ℚ T).toSubfield
  rw [show l.ρ γ = UClH.kron fun i => l.ξ i ((A0 E n).gl i γ.1) from rfl, UClH.kron_mul, UClH.kron_mul]
  show (∏ i, (X i * l.ξ i ((A0 E n).gl i γ.1) * X' i) (x i) (y i)) ∈ K
  refine prod_mem fun i _ => h3 i K _ (fun u v => ?_) _ _
  show (A0 E n).φ i (γ.1.val u v) ∈ K
  rw [← b.sum_repr (γ.1.val u v), map_sum]
  refine sum_mem fun z _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨(i, z), rfl⟩)
end wt
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {n : ℕ} {A : Arc (E := E) 𝔅 (n + 1)} (q : HermitianMatrixFrame A)
theorem hecke_eigenvalue_eq_satake (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) {l : AlgebraicWeight₂ A} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} {i} (af : IsAlgebraicAutomorphicForms M l i) {Y} (hY : IsIrreducibleSubrepresentation M Y) {y} (yY : y ∈ Y)
    {w : Pl E} (hw : cP w ≠ w) (hy : ∀ k ∈ Kw w (n + 1), M.π (jG q hw k) y = y) {ρ} (h1 : IsSplitLocalComponent q M Y w ρ) (h2 : ρ.Sph) (k : ℕ) (hk : k ≤ n + 1) :
    ∃ J : Finset (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), TT J (i y) = ev w (n + 1) k (AutomorphicTensorProduct.sat ρ) • i y := by
  obtain ⟨ad, -, -, -, -, -, -, h⟩ := lr os hl E (n + 1) w n.succ_pos ρ h1.1
  obtain ⟨c, -, -, -, h, -⟩ := h h2
  have fin := (hl os E w (n + 1) (tk w (n + 1) k)).1
  have := eig (spl q hw) hY ((localComponent_iff_occurs q _).1 h1) ad fin (fun u hu => h u hu k hk) yY hy
  refine ⟨fin.toFinset.image fun c => jG q hw c.out, ?_⟩
  rw [← map_smul, ← this, map_sum]
  funext g
  show ∑ a ∈ _, _ = _
  rw [Finset.sum_image fun a _ b _ e => Quotient.out_injective (by
    simpa only [(spl q hw).pj] using congrArg (pG q w) e), Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => (af.2.2 _ _ _).symm
theorem level {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) (y : M.Y) :
    ∃ S : Finset (Pl E), ∀ (w : Pl E) (hw : cP w ≠ w), w ∉ S → ∀ k ∈ Kw w (n + 1), M.π (jG q hw k) y = y := by
  obtain ⟨V, hV, sub⟩ := (mem_nhds_subtype _ _ _).1 (LocalHarmonicAnalysis.smooth_iff.1 hM.1 y)
  obtain ⟨T, V', h1, h2⟩ := SimpleTraceFormula.Soft.exists_product_nhds_one_subset (q.e.symm ⁻¹' V) (q.e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hV))
  refine ⟨T ∪ T.image cP, fun w hw hS k hk => sub ?_⟩
  have nT : w ∉ T := fun h => hS (Finset.mem_union_left _ h)
  have nT' : cP w ∉ T := fun h => hS (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, conjPlace_conjPlace_eq_self w⟩))
  have := h2 (q.e (jG q hw k).1) (fun v hv => by
      rw [← pG_eq_cp, pG_jG_eq_one_of_ne q hw (fun e => nT (e ▸ hv)) (fun e => nT' (e ▸ hv))]
      exact mem_of_mem_nhds (h1 v))
    fun v _ => (mem_U1 q).1 (jG_mem_U1 q hw hk) v
  simpa using this
end UnitaryTraceFormula.RationalDefiniteModel
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ql Ol)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace Crystallinity.PadicWeightPlaces
variable {p : ℕ} [Fact p.Prime] {k : CharactersWithLocalConditions.Fld} [NumberField k]
theorem mem_iff {w : Pl k} {τ : k →+* Ql p} (f : w.adicCompletion k →+* Ql p) (c2 : ∀ x, f (algebraMap k _ x) = τ x)
    (c3 : ∀ x, Valued.v x ≤ 1 ↔ ‖f x‖ ≤ 1) (x : 𝓞 k) : x ∈ w.asIdeal ↔ ‖τ (x : k)‖ < 1 := by
  by_cases x0 : x = 0
  · subst x0; simp
  have y0 : (x : k) ≠ 0 := fun e => x0 (by exact_mod_cast e)
  have a0 : algebraMap k (w.adicCompletion k) (x : k) ≠ 0 := fun e => y0 ((map_eq_zero_iff _ (algebraMap k (w.adicCompletion k)).injective).1 e)
  have e : Valued.v (algebraMap k (w.adicCompletion k) (x : k)) = w.valuation k (x : k) :=
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
  have h := c3 (algebraMap k (w.adicCompletion k) (x : k))⁻¹
  rw [map_inv₀, map_inv₀, norm_inv, inv_le_one₀ (by simpa [zero_lt_iff] using a0),
    inv_le_one₀ (norm_pos_iff.2 ((map_ne_zero f).2 a0)), c2, e] at h
  refine (w.valuation_lt_one_iff_mem (K := k) x).symm.trans ?_
  exact not_le.symm.trans (h.not.trans not_le)
theorem plOf_of_completion_hom [IsCMField k] (ι : Ql p ≃+* ℂ) (i : AutomorphicRepresentationsGL.CP k) {w : Pl k} (f : w.adicCompletion k →+* Ql p)
    (c2 : ∀ x, f (algebraMap k _ x) = ι.symm (AutomorphicRepresentationsGL.coE i x)) (c3 : ∀ x, Valued.v x ≤ 1 ↔ ‖f x‖ ≤ 1) : IsPlaceOfEmbedding ι i w :=
  fun x => mem_iff (τ := ι.symm.toRingHom.comp (AutomorphicRepresentationsGL.coE i)) f c2 c3 x
theorem place_mem_placesOver [IsCMField k] {ι : Ql p ≃+* ℂ} {i : AutomorphicRepresentationsGL.CP k} {w : Pl k} (h : IsPlaceOfEmbedding ι i w) : w ∈ ovP k p := by
  refine (h (p : 𝓞 k)).2 ?_
  simpa using DefiniteUnitaryGroup.norm_prime_lt_one₇ (l := p)
theorem exists_padicWeight_continuous [IsCMField k] (ι : Ql p ≃+* ℂ) {n : ℕ} (l : AlgebraicWeight₂ (A0 k n)) (q : HermitianMatrixFrame (A0 k n)) (qe : q.e = e0 k (n + 1)) :
    ∃ τ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) →* Matrix (∀ i, Fin (l.d i)) (∀ i, Fin (l.d i)) ℂ,
    (∀ γ, τ (rationalUnitaryInclusion γ) = l.ρ γ) ∧ (∀ g, (∀ i, UnitaryTraceFormula.wt l i ≠ 0 → ∀ w, IsPlaceOfEmbedding ι i w → pG q w g = 1) → τ g = 1) ∧
    ∀ x y, Continuous fun g => ι.symm (τ g x y) := by
  obtain ⟨pl, ext, c1, c2, c3, c4⟩ := (DefiniteUnitaryGroup.tEmb k).1 p
  let t : (A0 k n).I → (k →+* Ql p) := fun i => ι.symm.toRingHom.comp ((A0 k n).φ i)
  let al : (A0 k n).I → (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) →* GL (Fin (n + 1)) (Ql p)) := fun i =>
    (Matrix.GeneralLinearGroup.map (ext (t i))).comp (pG q (pl (t i)))
  refine ⟨DefiniteUnitaryGroup.piHom fun i => (l.ξ i).comp ((Matrix.GeneralLinearGroup.map ι.toRingHom).comp (al i)),
    fun γ => ?_, fun g hg => ?_, fun x y => ?_⟩
  · ext x y
    refine Finset.prod_congr rfl fun i _ => congrFun (congrFun (congrArg (l.ξ i) ?_) _) _
    ext u v
    have : (q.e (rationalUnitaryInclusion γ).1).val = γ.1.val.map (algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) := by
      rw [qe]; exact e0_rat γ.1
    show ι (ext (t i) (AutomorphicRepresentationsGL.ev _ ((q.e (rationalUnitaryInclusion γ).1).val u v))) = (A0 k n).φ i (γ.1.val u v)
    rw [this]
    exact (congrArg ι (c2 (t i) (γ.1.val u v))).trans (ι.apply_symm_apply _)
  · rw [← map_one (DefiniteUnitaryGroup.piHom fun i => (l.ξ i).comp ((Matrix.GeneralLinearGroup.map ι.toRingHom).comp (al i)))]
    ext x y
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases z : UnitaryTraceFormula.wt l i = 0
    · have hz : DefiniteUnitaryGroup.IsHighestWeightRep (0 : Fin (n + 1) → ℤ) (l.ξ i) := by
        have := l.hw i
        rw [show l.a ((A0 k n).φ i) = 0 from z] at this
        exact this
      simp only [MonoidHom.comp_apply, xi_one hz]
    · refine congrFun (congrFun (congrArg (l.ξ i) ?_) _) _
      simp only [al, MonoidHom.comp_apply, hg i z _ (plOf_of_completion_hom ι i (ext (t i)) (c2 (t i)) (c3 (t i))), map_one]
  · change Continuous fun g => ι.symm (∏ i, l.ξ i (Matrix.GeneralLinearGroup.map ι.toRingHom (al i g)) (x i) (y i))
    simp only [map_prod]
    refine continuous_finsetProd _ fun i _ => DefiniteUnitaryGroup.continuous_highestWeightRep_entry ι (l.hw i) _ ?_ _ _
    exact (Units.continuous_val.comp ((AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ _).comp (q.e.continuous.comp continuous_subtype_val))).matrix_map (c1 _)
end Crystallinity.PadicWeightPlaces
namespace Crystallinity
theorem placeOfEmbeddingExists_holds : PlaceOfEmbeddingExists := by
  intro k _ _ p _ ι w hw
  obtain ⟨pl, ext, c1, c2, c3, c4⟩ := (DefiniteUnitaryGroup.tEmb k).1 p
  obtain ⟨τ, rfl⟩ := (c4 w).1 hw
  have key : ∀ x : 𝓞 k, x ∈ (pl τ).asIdeal ↔ ‖τ (x : k)‖ < 1 := PadicWeightPlaces.mem_iff (ext τ) (c2 τ) (c3 τ)
  let φ : k →+* ℂ := ι.toRingHom.comp τ
  have hc : (InfinitePlace.mk φ).IsComplex := IsTotallyComplex.isComplex _
  refine ⟨⟨InfinitePlace.mk φ, hc⟩, ?_⟩
  rcases InfinitePlace.embedding_mk_eq φ with e | e
  · left
    intro x
    have e1 : AutomorphicRepresentationsGL.coE ⟨_, hc⟩ (x : k) = ι (τ x) := RingHom.congr_fun e _
    rw [key, e1, ι.symm_apply_apply]
  · right
    intro x
    have e1 : AutomorphicRepresentationsGL.coE ⟨_, hc⟩ (x : k) = ι (τ (IsCMField.complexConj k x)) := by
      have := IsCMField.complexEmbedding_complexConj (K := k) φ (x : k)
      exact (RingHom.congr_fun e _).trans this.symm
    rw [e1, ι.symm_apply_apply]
    show IsCMField.ringOfIntegersComplexConj k x ∈ (pl τ).asIdeal ↔ _
    rw [key]
    rfl
open PadicWeightPlaces in
theorem fSK : SpectralExpansionReductionWeightZero := by
  intro h0 hl lr _ car k _ _ p _ ι n l l' D D' Y S lam w₀ _ hp hw₀ wS Sc hi hY sY off
  have os := h0.2.2.1
  have SA : SoftAt (A0 k n) := h0.2.2.2.2.1 k (StandardMatrixAlgebra k (n + 1)) (n + 1) (A0 k n) n.succ_pos
  have hs : ∀ i a, (A0 k n).sg i a = 1 := fun _ _ => rfl
  have qq : D.q.e = D'.q.e := D.qe.trans D'.qe.symm
  unfold IsSphericalAtInertPlaces at sY
  unfold DefiniteUnitaryForms₂.Off IsSplitLocalComponent at off
  rw [qq] at sY off
  set q := D'.q
  obtain ⟨y, yY, y0, hy⟩ := glob q os D.tr.1 hY sY S Sc fun w a b => (off w a b).imp fun ρ h => ⟨h.1, h.2.1⟩
  have hk := hecke_eigenvalue_eq_satake₂ q Sc os hl lr D.af hY yY hy off
  obtain ⟨τ, t1, t2, t3⟩ := exists_padicWeight_continuous ι l q D'.qe
  obtain ⟨τ', s1, s2, s3⟩ := exists_padicWeight_continuous ι l' q D'.qe
  have hc := (lat (A0 k n) n.succ_pos hs).cpt
  have fo := (D.af.2.1 _).1 ⟨y, rfl⟩
  have F0 : D.i y ≠ 0 := fun e => y0 (D.af.1 (e.trans (map_zero _).symm))
  have e' : τ'.comp rationalUnitaryInclusion = l'.ρ := MonoidHom.ext s1
  have inS : ∀ i w, IsPlaceOfEmbedding ι i w → (UnitaryTraceFormula.wt l i ≠ 0 ∨ UnitaryTraceFormula.wt l' i ≠ 0) → w ∈ S := fun i w h c =>
    (hi i).elim (fun a => c.elim (fun b => (b a.1).elim) fun b => (b a.2).elim) fun a => a w h
  have one : ∀ g ∈ SphericalVectorFixers q S, ∀ i w, IsPlaceOfEmbedding ι i w → (UnitaryTraceFormula.wt l i ≠ 0 ∨ UnitaryTraceFormula.wt l' i ≠ 0) → pG q w g = 1 := fun g hg i w h c =>
    hg.elim (fun a => a.2 w (inS i w h c)) fun a => sph_one q a (hp w (place_mem_placesOver h))
  haveI : Nonempty (∀ i, Fin (l'.d i)) := ⟨fun i => Classical.choice (by
    obtain ⟨v, v0, -⟩ := (l'.hw i).2.2
    exact ⟨(Function.ne_iff.1 v0).choose⟩)⟩
  obtain ⟨α, a1, a2⟩ := core (ι := ι) hc t3 s3 (F := D.i y) (fun γ g => by rw [t1]; exact fo.1 γ g) F0 (LocalHarmonicAnalysis.stab D.M.π y) (D.tr.1.1 y)
    (fun u hu g => by rw [← D.af.2.2, show D.M.π u y = y from hu]) (SphericalVectorFixers q S)
    (fun g hg => ⟨hy g hg, t2 g fun i z w h => one g hg i w h (.inl z), s2 g fun i z w h => one g hg i w h (.inr z)⟩) (HeckeCosetImages q S)
    (fun x g hg => ⟨t2 g fun i z w h => pG_eq_one_of_mem_JJ q Sc x g hg w (inS i w h (.inl z)),
      s2 g fun i z w h => pG_eq_one_of_mem_JJ q Sc x g hg w (inS i w h (.inr z))⟩) _
    (fun x => (hk x).2) (PP q D'.M S w₀) (fun W oW uW k₀ => by
      simp only [e', s1]
      exact lev q Sc os hl lr car SA hs (rat_inj q D'.qe) D'.af D'.tr.1 Fact.out hw₀ (hp _ hw₀) wS W oW uW k₀)
  refine ⟨α, fun x => ⟨(hk x).1, a1 x⟩, fun m => ?_⟩
  obtain ⟨J, _, Z, b, b1, b2⟩ := a2 m
  exact ⟨J, inferInstance, fun j => (Z j).1, fun j => (Z j).2, b, b1, b2⟩
end Crystallinity
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ql Ol)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace Crystallinity.HeckeEigenvalueField₂
theorem piA {G J : Type} [Group G] [Fintype J] [DecidableEq J] {d d' : J → ℕ} (ρ : ∀ i, G →* WeilDeligneTheory.Mat (d i) ℂ)
    (ρ' : ∀ i, G →* WeilDeligneTheory.Mat (d' i) ℂ) (U : Set G) (z : ∀ i, Fin (d' i))
    (h : ∀ i, (∃ (T : Matrix (Fin (d' i)) (Fin (d i)) ℂ) (T' : Matrix (Fin (d i)) (Fin (d' i)) ℂ), T' * T = 1 ∧
      ∀ g, T * ρ i g = ρ' i g * T) ∨ ∀ g ∈ U, ρ i g = 1 ∧ ρ' i g = 1) (v : (∀ i, Fin (d i)) → ℂ) (v0 : v ≠ 0) :
    ∃ A : Matrix (∀ i, Fin (d' i)) (∀ i, Fin (d i)) ℂ, A *ᵥ v ≠ 0 ∧ ∀ g ∈ U, A * DefiniteUnitaryGroup.piHom ρ g = DefiniteUnitaryGroup.piHom ρ' g * A := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 v0
  have ex : ∀ i, ∃ (B : Matrix (Fin (d' i)) (Fin (d i)) ℂ) (c : Fin (d' i) → ℂ),
      (∀ x, ∑ t, c t * B t x = if a i = x then 1 else 0) ∧ ∀ g ∈ U, B * ρ i g = ρ' i g * B := fun i => by
    rcases h i with ⟨T, T', h1, h2⟩ | h
    · exact ⟨T, T' (a i), fun x => (congrFun (congrFun h1 (a i)) x).trans Matrix.one_apply, fun g _ => h2 g⟩
    · exact ⟨Matrix.of fun _ x => if a i = x then 1 else 0, Pi.single (z i) 1, fun x => by simp [Pi.single_apply],
        fun g hg => by rw [(h g hg).1, (h g hg).2, Matrix.mul_one, Matrix.one_mul]⟩
  choose B c h1 h2 using ex
  refine ⟨Matrix.of fun y x => ∏ i, B i (y i) (x i), fun e => ha ?_, fun g hg => ?_⟩
  · have : (fun y : ∀ i, Fin (d' i) => ∏ i, c i (y i)) ᵥ* (Matrix.of fun y (x : ∀ i, Fin (d i)) => ∏ i, B i (y i) (x i)) =
        Pi.single a 1 := funext fun x => by
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, ← Finset.prod_mul_distrib]
      rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun i => Finset.univ) fun i t => c i t * B i t (x i)]
      simp only [h1, Pi.single_apply, Finset.prod_ite_zero, Finset.mem_univ, true_imp_iff, Finset.prod_const_one, funext_iff, eq_comm]
    have e2 := congrArg (fun w => (fun y : ∀ i, Fin (d' i) => ∏ i, c i (y i)) ⬝ᵥ w) e
    simpa [Matrix.dotProduct_mulVec, this] using e2
  · ext y x
    simp only [Matrix.mul_apply, Matrix.of_apply, DefiniteUnitaryGroup.piHom, MonoidHom.coe_mk, OneHom.coe_mk, ← Finset.prod_mul_distrib]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun i => Finset.univ) fun i t => B i (y i) t * ρ i g t (x i),
      ← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun i => Finset.univ) fun i t => ρ' i g (y i) t * B i t (x i)]
    exact Finset.prod_congr rfl fun i _ => congrFun (congrFun (h2 i g hg) _) _
variable {p : ℕ} [Fact p.Prime] {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k]
theorem exists_piHom_continuous (ι : Ql p ≃+* ℂ) {n : ℕ} (q : HermitianMatrixFrame (A0 k n)) (qe : q.e = e0 k (n + 1)) :
    ∃ al : AutomorphicRepresentationsGL.CP k → (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) →* GL (Fin (n + 1)) ℂ),
    (∀ i, ∃ w, IsPlaceOfEmbedding ι i w ∧ ∀ g, pG q w g = 1 → al i g = 1) ∧ ∀ l : AlgebraicWeight₂ (A0 k n),
    (∀ γ, DefiniteUnitaryGroup.piHom (fun i => (l.ξ i).comp (al i)) (rationalUnitaryInclusion γ) = l.ρ γ) ∧
    ∀ x y, Continuous fun g => ι.symm (DefiniteUnitaryGroup.piHom (fun i => (l.ξ i).comp (al i)) g x y) := by
  obtain ⟨pl, ext, c1, c2, c3, c4⟩ := (DefiniteUnitaryGroup.tEmb k).1 p
  let t : (A0 k n).I → (k →+* Ql p) := fun i => ι.symm.toRingHom.comp ((A0 k n).φ i)
  let al : (A0 k n).I → (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) →* GL (Fin (n + 1)) (Ql p)) := fun i =>
    (Matrix.GeneralLinearGroup.map (ext (t i))).comp (pG q (pl (t i)))
  refine ⟨fun i => (Matrix.GeneralLinearGroup.map ι.toRingHom).comp (al i),
    fun i => ⟨_, PadicWeightPlaces.plOf_of_completion_hom ι i (ext (t i)) (c2 (t i)) (c3 (t i)), fun g hg => ?_⟩, fun l => ⟨fun γ => ?_, fun x y => ?_⟩⟩
  · simp only [al, MonoidHom.comp_apply, hg, map_one]
  · ext x y
    refine Finset.prod_congr rfl fun i _ => congrFun (congrFun (congrArg (l.ξ i) ?_) _) _
    ext u v
    have : (q.e (rationalUnitaryInclusion γ).1).val = γ.1.val.map (algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) := by
      rw [qe]; exact e0_rat γ.1
    show ι (ext (t i) (AutomorphicRepresentationsGL.ev _ ((q.e (rationalUnitaryInclusion γ).1).val u v))) = (A0 k n).φ i (γ.1.val u v)
    rw [this]
    exact (congrArg ι (c2 (t i) (γ.1.val u v))).trans (ι.apply_symm_apply _)
  · change Continuous fun g => ι.symm (∏ i, l.ξ i (Matrix.GeneralLinearGroup.map ι.toRingHom (al i g)) (x i) (y i))
    simp only [map_prod]
    refine continuous_finsetProd _ fun i _ => DefiniteUnitaryGroup.continuous_highestWeightRep_entry ι (l.hw i) _ ?_ _ _
    exact (Units.continuous_val.comp ((AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ _).comp (q.e.continuous.comp continuous_subtype_val))).matrix_map (c1 _)
theorem pi_one {G J : Type} [Group G] [Fintype J] [DecidableEq J] {d : J → ℕ} (ρ : ∀ i, G →* WeilDeligneTheory.Mat (d i) ℂ) {g}
    (h : ∀ i, ρ i g = 1) : DefiniteUnitaryGroup.piHom ρ g = 1 := by
  rw [← map_one (DefiniteUnitaryGroup.piHom ρ)]
  ext x y
  exact Finset.prod_congr rfl fun i _ => by rw [h, map_one]
theorem exists_local_intertwiner_mulVec_ne_zero (ι : Ql p ≃+* ℂ) {n : ℕ} (l l' : AlgebraicWeight₂ (A0 k n)) (q : HermitianMatrixFrame (A0 k n)) (qe : q.e = e0 k (n + 1)) (T : Finset (Pl k))
    (hi : ∀ i w, IsPlaceOfEmbedding ι i w → w ∈ T → UnitaryTraceFormula.wt l i = UnitaryTraceFormula.wt l' i) (U : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1))))
    (hU : ∀ g ∈ U, ∀ w ∈ ovP k p, w ∉ T → pG q w g = 1) :
    ∃ (τ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) →* Matrix (∀ i, Fin (l.d i)) (∀ i, Fin (l.d i)) ℂ)
      (τ' : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) →* Matrix (∀ i, Fin (l'.d i)) (∀ i, Fin (l'.d i)) ℂ),
    (∀ γ, τ (rationalUnitaryInclusion γ) = l.ρ γ) ∧ (∀ x y, Continuous fun g => ι.symm (τ g x y)) ∧
    (∀ γ, τ' (rationalUnitaryInclusion γ) = l'.ρ γ) ∧ (∀ x y, Continuous fun g => ι.symm (τ' g x y)) ∧
    (∀ g, (∀ w ∈ ovP k p, pG q w g = 1) → τ g = 1 ∧ τ' g = 1) ∧
    ∀ v : (∀ i, Fin (l.d i)) → ℂ, v ≠ 0 → ∃ A : Matrix (∀ i, Fin (l'.d i)) (∀ i, Fin (l.d i)) ℂ,
      A *ᵥ v ≠ 0 ∧ ∀ g ∈ U, A * τ g = τ' g * A := by
  obtain ⟨al, a0, hal⟩ := exists_piHom_continuous ι q qe
  refine ⟨_, _, (hal l).1, (hal l).2, (hal l').1, (hal l').2, fun g hg => ?_, piA _ _ U (fun i => Classical.choice (by
      obtain ⟨v, v0, -⟩ := (l'.hw i).2.2
      exact ⟨(Function.ne_iff.1 v0).choose⟩)) fun i => ?_⟩
  · have : ∀ i, al i g = 1 := fun i => (a0 i).elim fun w h => h.2 g (hg w (PadicWeightPlaces.place_mem_placesOver h.1))
    exact ⟨pi_one _ fun i => by simp only [MonoidHom.comp_apply, this i, map_one],
      pi_one _ fun i => by simp only [MonoidHom.comp_apply, this i, map_one]⟩
  obtain ⟨w, h1, h2⟩ := a0 i
  by_cases c : w ∈ T
  · have := l'.hw i
    rw [← show l.a ((A0 k n).φ i) = l'.a ((A0 k n).φ i) from hi i w h1 c] at this
    obtain ⟨B, B', -, b1, b2⟩ := UnitaryBaseChange.UClH.iso_of_same_highestWeight (l.hw i) this
    exact .inl ⟨B, B', b1, fun g => b2 _⟩
  · refine .inr fun g hg => ?_
    have : al i g = 1 := h2 g (hU g hg w (PadicWeightPlaces.place_mem_placesOver h1) c)
    simp only [MonoidHom.comp_apply, this, map_one, and_self]
end Crystallinity.HeckeEigenvalueField₂
namespace Crystallinity
set_option maxHeartbeats 800000 in
open HeckeEigenvalueField₂ in
theorem fSE : CrystallineFamilyArbitraryWeight := by
  intro h0 hl lr _ car k _ _ p _ ι n l l' D D' Y S T lam w₀ _ hp hw₀ wT Sc hT hi hY sY off offT
  have os := h0.2.2.1
  have SA : SoftAt (A0 k n) := h0.2.2.2.2.1 k (StandardMatrixAlgebra k (n + 1)) (n + 1) (A0 k n) n.succ_pos
  have hs : ∀ i a, (A0 k n).sg i a = 1 := fun _ _ => rfl
  have qq : D.q.e = D'.q.e := D.qe.trans D'.qe.symm
  unfold IsSphericalAtInertPlaces at sY
  unfold DefiniteUnitaryForms₂.Off IsSplitLocalComponent at off
  unfold IsSplitLocalComponent at offT
  rw [qq] at sY off offT
  set q := D'.q
  obtain ⟨R, hR⟩ : ∃ R : Finset (Pl k), ∀ {w}, w ∈ R ↔ w ∈ S ∧ w ∉ T := ⟨S \ T, Finset.mem_sdiff⟩
  have Sc' : ∀ w ∈ R, cP w ∈ R := fun w hw => hR.2
    ⟨Sc w (hR.1 hw).1, fun h => (hR.1 hw).2 (conjPlace_conjPlace_eq_self w ▸ (hT _ h).2)⟩
  obtain ⟨y, yY, y0, hy⟩ := glob q os D.tr.1 hY sY R Sc' fun w a b => by
    by_cases c : w ∈ T
    · exact offT w c
    · exact (off w (fun h => a (hR.2 ⟨h, c⟩)) b).imp fun ρ h => ⟨h.1, h.2.1⟩
  have hk := hecke_eigenvalue_eq_satake₂ q Sc os hl lr D.af hY yY (fun g hg => hy g (hg.imp_left fun h =>
    ⟨h.1, fun w hw => h.2 w (hR.1 hw).1⟩)) off
  obtain ⟨τ, τ', t1, t3, s1, s3, t2, hA⟩ := exists_local_intertwiner_mulVec_ne_zero ι l l' q D'.qe T hi (SphericalVectorFixers q R) fun g hg w o c =>
    hg.elim (fun a => a.2 w (hR.2 ⟨(hp w o).2, c⟩)) fun a => sph_one q a (hp w o).1
  have hc := (lat (A0 k n) n.succ_pos hs).cpt
  have fo := (D.af.2.1 _).1 ⟨y, rfl⟩
  have F0 : D.i y ≠ 0 := fun e => y0 (D.af.1 (e.trans (map_zero _).symm))
  have e' : τ'.comp rationalUnitaryInclusion = l'.ρ := MonoidHom.ext s1
  have hU : ∀ g ∈ SphericalVectorFixers q R, g ∈ LocalHarmonicAnalysis.stab D.M.π y ∧ g ∈ U1 q := fun g hg => ⟨hy g hg, hg.elim (fun h => h.1) (sph_U1 q)⟩
  let inc : Ix (n + 1) S → Ix (n + 1) R := fun x => (⟨x.1.1, fun h => x.1.2.1 (hR.1 h).1, x.1.2.2⟩, x.2)
  obtain ⟨α, a1, a2⟩ := HeckeEigenvalueField₂.core (ι := ι) hc t3 s3 (F := D.i y) (fun γ g => by rw [t1]; exact fo.1 γ g) F0 (LocalHarmonicAnalysis.stab D.M.π y)
    (D.tr.1.1 y) (fun u hu g => by rw [← D.af.2.2, show D.M.π u y = y from hu]) (U1 q) (U1_cpt q SA) (U1_open q SA)
    (SphericalVectorFixers q R) hU
    hA (HeckeCosetImages q S) (fun x g hg => t2 g fun w h => pG_eq_one_of_mem_JJ q Sc x g hg w (hp w h).2) _
    (fun x => (hk x).2) (fun b s => ∃ s', PP q D'.M R w₀ b s' ∧ s = s' ∘ inc) (fun W oW uW k₀ => by
      simp only [e', s1]
      obtain ⟨U, k, χ, u1, u2, u3, u4, u5⟩ := lev q Sc' os hl lr car SA hs (rat_inj q D'.qe) D'.af D'.tr.1 Fact.out hw₀ (hp _ hw₀).1
        (hR.2 ⟨(hp _ hw₀).2, wT⟩) W oW uW k₀
      refine ⟨U, k, χ, u1, u2, u3, u4, fun ψ h1 Φ h2 h3 => Submodule.span_mono ?_ (u5 ψ h1 Φ h2 h3)⟩
      rintro Ψ ⟨b1, b2, b, s, b3, b4⟩
      exact ⟨b1, b2, b, _, ⟨s, b3, rfl⟩, fun x => b4 (inc x)⟩)
  refine ⟨α, fun x => ⟨(hk x).1, a1 x⟩, fun m => ?_⟩
  obtain ⟨J, _, Z, b, b1, b2⟩ := a2 m
  refine ⟨J, inferInstance, fun j => (Z j).1, fun j => (Z j).2, b, fun j => ?_, b2⟩
  obtain ⟨s, ⟨c1, c2, c3, c4, c5⟩, e⟩ := b1 j
  exact ⟨c1, c2, c3, fun w hw => c4 w fun h => hw (hR.1 h).1,
    fun w hw => (c4 w (fun h => (hR.1 h).2 hw) (hp w (hT w hw).1).1).imp fun ρ h => ⟨h.1, h.2.1⟩,
    fun x => ⟨(c5 (inc x)).1, (congrFun e x).trans (c5 (inc x)).2⟩⟩
end Crystallinity
end
end
