import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalEulerProduct.LocalUnitaryGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.CuspidalTestFunctions
import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
import Gln.Functoriality.SmallRank.AutomorphicForms.CocompactLattices.SingleCosetForms
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.SplitPlaceSequence
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.InertExponentBound
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.SplitPlaceFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {n : ℕ} {A : Arc (E := E) 𝔅 (n + 1)} (q : HermitianMatrixFrame A)
theorem conjPlace_conjPlace_eq_self (w : Pl E) : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
section jt
variable {w : Pl E} (hw : cP w ≠ w)
def splitPlaceSection (a : GLv (Fin (n + 1)) w) : SimpleTraceFormula.GF E (n + 1) := finiteAdelicPlaceInclusion w a * finiteAdelicPlaceInclusion (cP w) (ConjugateTransposeInverse rfl a)
include hw
theorem cp_jF_self₃ (a : GLv (Fin (n + 1)) w) : cp w (splitPlaceSection a) = a := by
  rw [splitPlaceSection, map_mul, cp_iw_self, cp_iw_eq_one_of_ne _ (Ne.symm hw), mul_one]
theorem cp_cP_jF_eq_Jm (a : GLv (Fin (n + 1)) w) : cp (cP w) (splitPlaceSection a) = ConjugateTransposeInverse rfl a := by
  rw [splitPlaceSection, map_mul, cp_iw_self, cp_iw_eq_one_of_ne _ hw, one_mul]
omit hw in
theorem component_localEmbedding_of_ne₂ {u : Pl E} (h1 : u ≠ w) (h2 : u ≠ cP w) (a : GLv (Fin (n + 1)) w) : cp u (splitPlaceSection a) = 1 := by
  rw [splitPlaceSection, map_mul, cp_iw_eq_one_of_ne _ h1, cp_iw_eq_one_of_ne _ h2, one_mul]
theorem localEmbedding_mul (a b : GLv (Fin (n + 1)) w) : splitPlaceSection (a * b) = splitPlaceSection a * splitPlaceSection b := finiteAdelicGL_ext₂ fun u => by
  rw [map_mul]
  by_cases e1 : u = w
  · subst e1; simp only [cp_jF_self₃ hw]
  by_cases e2 : u = cP w
  · subst e2; simp only [cp_cP_jF_eq_Jm hw, map_mul]
  · simp only [component_localEmbedding_of_ne₂ e1 e2, one_mul]
theorem jF_map_one : splitPlaceSection (1 : GLv (Fin (n + 1)) w) = 1 := by
  simp [splitPlaceSection]
theorem jF_mem_UF (a : GLv (Fin (n + 1)) w) : splitPlaceSection a ∈ FiniteAdelicUnitaryGroup₂ E (n + 1) := by
  refine mem_finiteAdelicUnitary_iff_localComponent.2 fun w' u h => ?_
  by_cases e1 : w' = w
  · subst e1; subst h; rw [cp_cP_jF_eq_Jm hw, cp_jF_self₃ hw]
  by_cases e2 : w' = cP w
  · subst e2
    obtain rfl : w = u := (conjPlace_conjPlace_eq_self w).symm.trans h
    rw [cp_jF_self₃ hw, cp_cP_jF_eq_Jm hw, Jm_Jm_eq_self]
  · have n1 : u ≠ w := fun e => e2 (by rw [← conjPlace_conjPlace_eq_self w', h, e])
    have n2 : u ≠ cP w := fun e => e1 (by rw [← conjPlace_conjPlace_eq_self w', h, e, conjPlace_conjPlace_eq_self])
    rw [component_localEmbedding_of_ne₂ n1 n2, component_localEmbedding_of_ne₂ e1 e2, map_one]
theorem jF_eq_iw_mul_star_inv (a : GLv (Fin (n + 1)) w) : splitPlaceSection a = finiteAdelicPlaceInclusion w a * (star (finiteAdelicPlaceInclusion w a))⁻¹ := by
  rw [splitPlaceSection]
  congr 1
  refine finiteAdelicGL_ext₂ fun u => ?_
  have key : ∀ w' (h : cP w' = u), cp u (star (finiteAdelicPlaceInclusion w a))⁻¹ = ConjugateTransposeInverse h (cp w' (finiteAdelicPlaceInclusion w a)) := fun w' h => by
    rw [map_inv, localComponent_star h, inv_inv]
  by_cases e : u = cP w
  · subst e
    rw [key w rfl, cp_iw_self, cp_iw_self]
  · rw [key (cP u) (conjPlace_conjPlace_eq_self u), cp_iw_eq_one_of_ne _ e, cp_iw_eq_one_of_ne, map_one]
    exact fun h => e (by rw [← h, conjPlace_conjPlace_eq_self])
end jt
variable {w : Pl E} (hw : cP w ≠ w)
def jG : GLv (Fin (n + 1)) w →* UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 where
  toFun a := (phi q).symm ⟨splitPlaceSection a, jF_mem_UF hw a⟩
  map_one' := by
    rw [← map_one (phi q).symm]
    congr 1
    exact Subtype.ext (jF_map_one hw)
  map_mul' a b := by
    rw [← map_mul (phi q).symm]
    congr 1
    exact Subtype.ext (localEmbedding_mul hw a b)
theorem frame_splitPlaceSection (a : GLv (Fin (n + 1)) w) : q.e (jG q hw a).1 = splitPlaceSection a := by
  have := phi_val q (jG q hw a)
  rw [← this]
  show ((phi q) ((phi q).symm _)).1 = _
  rw [MulEquiv.apply_symm_apply]
def pG (w : Pl E) : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 →* GLv (Fin (n + 1)) w := (cp w).comp ((FiniteAdelicUnitaryGroup₂ E (n + 1)).subtype.comp (phi q).toMonoidHom)
theorem pG_eq_cp (w : Pl E) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) : pG q w g = cp w (q.e g.1) := rfl
theorem e_mem (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) : q.e g.1 ∈ FiniteAdelicUnitaryGroup₂ E (n + 1) := (phi q g).2
theorem component_conjPlace_eq_one₂ {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅} (h : pG q w g = 1) : cp (cP w) (q.e g.1) = 1 := by
  have := mem_finiteAdelicUnitary_iff_localComponent.1 (e_mem q g) w _ rfl
  rw [this, show cp w (q.e g.1) = 1 from h, map_one]
include q in
theorem cont_star : Continuous (star : SimpleTraceFormula.GF E (n + 1) → SimpleTraceFormula.GF E (n + 1)) := by
  have e : (star : SimpleTraceFormula.GF E (n + 1) → SimpleTraceFormula.GF E (n + 1)) = fun x => q.e (star (q.e.symm x)) := funext fun x => by
    rw [q.e_star]; simp
  rw [e]
  exact q.e.continuous.comp (LocB.continuous_star_finiteAdelicUnits.comp q.e.symm.continuous)
theorem spl : LocA.Spl (jG q hw) (pG q w) where
  c1 := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
    have e : ∀ a, q.e.symm (splitPlaceSection a) = (jG q hw a).1 := fun a => by
      rw [← frame_splitPlaceSection q hw a]; simp
    refine Continuous.congr (f := fun a => q.e.symm (splitPlaceSection a)) ?_ e
    refine q.e.symm.continuous.comp ?_
    have e2 : (splitPlaceSection : GLv (Fin (n + 1)) w → _) = fun a => finiteAdelicPlaceInclusion w a * (star (finiteAdelicPlaceInclusion w a))⁻¹ := funext (jF_eq_iw_mul_star_inv hw)
    rw [e2]
    exact (continuous_placeInclusion w).mul ((cont_star q |>.comp (continuous_placeInclusion w)).inv)
  cp := (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ w).comp (q.e.continuous.comp continuous_subtype_val)
  pj a := by rw [pG_eq_cp, frame_splitPlaceSection, cp_jF_self₃ hw]
  comm a b hb := Subtype.ext (q.e.injective (by
    show q.e ((jG q hw a).1 * b.1) = q.e (b.1 * (jG q hw a).1)
    rw [map_mul, map_mul, frame_splitPlaceSection]
    refine finiteAdelicGL_ext₂ fun u => ?_
    rw [map_mul, map_mul]
    by_cases e1 : u = w
    · subst e1
      rw [show cp u (q.e b.1) = 1 from hb, mul_one, one_mul]
    by_cases e2 : u = cP w
    · subst e2
      rw [component_conjPlace_eq_one₂ q hb, mul_one, one_mul]
    · rw [component_localEmbedding_of_ne₂ e1 e2, mul_one, one_mul]))
  lg := Sf.locallyProfinite_finAdelicUnitary
theorem splitPlaceSection_projection {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅} (h : ∀ u, u ≠ w → u ≠ cP w → cp u (q.e g.1) = 1) : jG q hw (pG q w g) = g :=
  Subtype.ext (q.e.injective (by
    rw [frame_splitPlaceSection]
    refine finiteAdelicGL_ext₂ fun u => ?_
    by_cases e1 : u = w
    · subst e1
      rw [cp_jF_self₃ hw]; rfl
    by_cases e2 : u = cP w
    · subst e2
      rw [cp_cP_jF_eq_Jm hw]
      exact (mem_finiteAdelicUnitary_iff_localComponent.1 (e_mem q g) w _ rfl).symm
    · rw [component_localEmbedding_of_ne₂ e1 e2, h u e1 e2]))
end UnitaryTraceFormula.SplitPlaceFrame
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.SplitPlaceFrame
section occ
variable {H G1 : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1] {j1 : G1 →* H} {p : H →* G1}
theorem exists_admissible_constituent_of_ne_zero (hs : LocA.Spl j1 p) {M : AutomorphicComparison.Rp H} {N : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N) (hM : IsSmoothAdmissibleUnitarisable M) {X : Type}
    [AddCommGroup X] [Module ℂ X] (t : X →ₗ[ℂ] M.Y) (tN : ∀ x, t x ∈ N) {x₀ : X} (h0 : t x₀ ≠ 0) (J : Subgroup G1)
    (r : G1 → X →ₗ[ℂ] X) (hJ : ∀ k ∈ J, ∀ x, t (r k x) = M.π (j1 k) (t x)) :
    ∃ ρ : AutomorphicComparison.Rp G1, LocA.OccursAlong j1 M N ρ ∧ SymplecticTransfer.Admis ρ.π ∧ ∃ t' : X →ₗ[ℂ] ρ.Y, t' ≠ 0 ∧ ∀ k ∈ J, ∀ x, t' (r k x) = ρ.π k (t' x) := by
  obtain ⟨ip, i1, i2, i3⟩ := hM.2.2
  let τ := LocA.invariantSubrepresentation₂ M N hN.2.1
  let ipN : N →ₗ⋆[ℂ] N →ₗ[ℂ] ℂ := (ip.comp N.subtype).compl₂ N.subtype
  have pd : LocalHarmonicAnalysis.PD ipN := ⟨fun x hx => i1 x.1 (by simpa using hx), fun x y => i2 x.1 y.1⟩
  have inv : ∀ g x y, ipN (τ g x) (τ g y) = ipN x y := fun g x y => i3 g x.1 y.1
  obtain ⟨⟨U, _, _, υ, u1, u2⟩, h2⟩ := LocalHarmonicAnalysis.smoothFlathProperty_holds _ _ _ _ hs.fl2 N τ ipN (LocA.sub_adm M N hN hM) (LocA.sub_irr M N hN) pd inv
  obtain ⟨ipU, ipH, pk⟩ := h2 U υ u1 u2
  obtain ⟨T, hT, T0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot u2
  let y : N := ⟨t x₀, tN x₀⟩
  obtain ⟨m, ι, q, -, q1, -, -, q4⟩ := pk.split {y}
  have q4' := q4 y (by simp)
  obtain ⟨a, ha⟩ : ∃ a, q a y ≠ 0 := by
    by_contra h
    push Not at h
    have e0 : y = 0 := q4'.symm.trans (by simp [h])
    exact h0 (congrArg Subtype.val e0)
  refine ⟨⟨U, υ⟩, ⟨pk.admU.1, u1, N.subtype ∘ₗ T, fun e => T0 ?_, fun y => (T y).2, fun a y => ?_⟩, pk.admU,
    q a ∘ₗ LinearMap.codRestrict N t tN, fun e => ha ?_, fun k hk x => ?_⟩
  · exact LinearMap.ext fun y => Subtype.ext (by simpa using LinearMap.congr_fun e y)
  · show (T (υ a y)).1 = _; rw [hT a y]; rfl
  · exact LinearMap.congr_fun e x₀
  · show q a _ = υ k (q a _)
    rw [← q1]
    congr 1
    exact Subtype.ext (hJ k hk x)
end occ
section ty
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {N : ℕ} (t : SimpleSupercuspidalType v N)
theorem chi_one : t.χ 1 = 1 := t.one.self_of_nhds
def kS : Subgroup (GLv (Fin N) v) where
  carrier := {a | a ∈ t.J ∧ t.χ a = 1}
  one_mem' := ⟨one_mem _, chi_one t⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by rw [t.mul a ha.1 b hb.1, ha.2, hb.2, one_mul]⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by
    have := t.mul a⁻¹ (inv_mem ha.1) a ha.1
    rwa [inv_mul_cancel, chi_one, ha.2, mul_one, eq_comm] at this⟩
theorem isOpen_kS : IsOpen (kS t : Set (GLv (Fin N) v)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [t.op.mem_nhds (one_mem t.J), t.one] with a h1 h2 using ⟨h1, h2⟩
theorem in_of (ρ : Rp (GLv (Fin N) v)) (ad : SymplecticTransfer.Admis ρ.π) {y : ρ.Y} (y0 : y ≠ 0) (hy : ∀ a ∈ t.J, ρ.π a y = t.χ a • y) :
    ∃ l, t.In ρ l := by
  let X : Submodule ℂ ρ.Y :=
    { carrier := {z | ∀ a ∈ t.J, ρ.π a z = t.χ a • z}
      add_mem' := fun {a b} ha hb k hk => by rw [map_add, ha k hk, hb k hk, smul_add]
      zero_mem' := fun k hk => by simp
      smul_mem' := fun c a ha k hk => by rw [map_smul, ha k hk, smul_comm] }
  obtain ⟨W, fW, hW⟩ := ad.2 (kS t) (isOpen_kS t)
  have hle : X ≤ W := fun z hz => hW z fun j hj => by
    rw [hz j hj.1, hj.2, one_smul]
  haveI : FiniteDimensional ℂ X := Submodule.finiteDimensional_of_le hle
  have hX : ∀ z ∈ X, ρ.π t.g z ∈ X := fun z hz a ha => by
    have e : a * t.g = t.g * (t.g⁻¹ * a * t.g) := by group
    have ha' := ((t.nrm a).1).2 ha
    have e2 : ρ.π a (ρ.π t.g z) = ρ.π (a * t.g) z := by rw [map_mul]; rfl
    rw [e2, e, map_mul, Module.End.mul_apply, hz _ ha', (t.nrm a).2 ha, map_smul]
  let T : Module.End ℂ X := (ρ.π t.g).restrict hX
  haveI : Nontrivial X := ⟨⟨⟨y, hy⟩, 0, fun e => y0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
  refine ⟨c, u.1, fun e => hu.2 (Subtype.ext e), u.2, ?_⟩
  exact congrArg Subtype.val hu.apply_eq_smul
end ty
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {n : ℕ} {A : Arc (E := E) 𝔅 (n + 1)} (q : HermitianMatrixFrame A)
variable {w : Pl E} (hw : cP w ≠ w)
theorem lvl_ex (S : SoftAt A) (hs : ∀ i a, A.sg i a = 1) (hinj : ∀ (u : Pl E) (b : UnitarySubgroupOfUnits 𝔅), pG q u (rationalUnitaryInclusion b) = 1 → b = 1)
    (J : Subgroup (GLv (Fin (n + 1)) w)) (oJ : IsOpen (J : Set (GLv (Fin (n + 1)) w))) (hJK : J ≤ Kw w (n + 1)) :
    ∃ U : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), IsOpen (U : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) ∧ (∀ γ, rationalUnitaryInclusion γ ∈ U → γ = 1) ∧ (∀ u ∈ U, pG q w u ∈ J) ∧
      (∀ a ∈ J, jG q hw a ∈ U) ∧
      ∀ g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅, (∀ u, if cP u = u then cp u (q.e g.1) ∈ Kw u (n + 1) else cp u (q.e g.1) = 1) → g ∈ U := by
  obtain ⟨w₀, hw₀, h1⟩ := (UnitaryTraceComparison.Gl.split_inf E).exists_notMem_finset {w, cP w}
  have hw₀' : cP w₀ ≠ w₀ := hw₀
  have n1 : w₀ ≠ w := fun e => h1 (by simp [e])
  have n2 : w₀ ≠ cP w := fun e => h1 (by simp [e])
  have c₀ := U1_cpt q S
  have o₀ := U1_open q S
  have L := lat A (Nat.succ_pos n) hs
  let S' := (L.disc _ c₀).toFinset
  have sp := spl q hw₀'
  let jw := jG q hw₀'
  let pw := pG q w₀
  let B : Finset (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) := (S'.filter (· ≠ 1)).image fun γ => jw (pw (rationalUnitaryInclusion γ))
  have oO : IsOpen (jw ⁻¹' (B : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅))ᶜ) := (B.finite_toSet.isClosed.isOpen_compl).preimage sp.c1
  have one : (1 : GLv (Fin (n + 1)) w₀) ∈ jw ⁻¹' (B : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅))ᶜ := fun hB => by
    obtain ⟨γ, hγ, e⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB)
    have e1 : pw (rationalUnitaryInclusion γ) = 1 := by
      have := congrArg pw e
      rw [map_one, map_one] at this
      rwa [sp.pj] at this
    exact (Finset.mem_filter.1 hγ).2 (hinj w₀ γ e1)
  obtain ⟨J₀, oJ₀, cJ, sJ⟩ := sp.lg1 _ (oO.mem_nhds one)
  refine ⟨U1 q ⊓ J₀.comap pw ⊓ J.comap (pG q w), (o₀.inter (oJ₀.preimage sp.cp)).inter (oJ.preimage (spl q hw).cp),
    fun γ hγ => ?_, fun u hu => hu.2, fun a ha => ⟨⟨?_, ?_⟩, ?_⟩, fun g hg => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · by_contra ne
    have m : γ ∈ S' := by
      rw [Set.Finite.mem_toFinset]
      exact hγ.1.1
    exact sJ hγ.1.2 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨γ, Finset.mem_filter.2 ⟨m, ne⟩, rfl⟩))
  · refine (mem_U1 q).2 fun u => ?_
    rw [frame_splitPlaceSection]
    by_cases e1 : u = w
    · subst e1; rw [cp_jF_self₃ hw]; exact hJK ha
    by_cases e2 : u = cP w
    · subst e2; rw [cp_cP_jF_eq_Jm hw]; exact conjugateTransposeInverse_mem_maximalCompact rfl (hJK ha)
    · rw [component_localEmbedding_of_ne₂ e1 e2]; exact one_mem _
  · show pw _ ∈ J₀
    have : pw (jG q hw a) = 1 := by
      rw [show pw (jG q hw a) = cp w₀ (q.e (jG q hw a).1) from rfl, frame_splitPlaceSection, component_localEmbedding_of_ne₂ n1 n2]
    rw [this]; exact one_mem _
  · show pG q w _ ∈ J
    rw [(spl q hw).pj]; exact ha
  · refine (mem_U1 q).2 fun u => ?_
    have h := hg u
    split_ifs at h with e
    · exact h
    · rw [h]; exact one_mem _
  · show pw g ∈ J₀
    have h := hg w₀
    rw [if_neg hw₀'] at h
    rw [show pw g = 1 from h]; exact one_mem _
  · show pG q w g ∈ J
    have h := hg w
    rw [if_neg hw] at h
    rw [show pG q w g = 1 from h]; exact one_mem _
end UnitaryTraceFormula.SplitPlaceFrame
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.SplitPlaceFrame
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {n : ℕ} {A : Arc (E := E) 𝔅 (n + 1)} (q : HermitianMatrixFrame A)
variable {w : Pl E} (hw : cP w ≠ w)
def FixesSphericalVector (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) : Prop :=
  ∀ u, if cP u = u then cp u (q.e g.1) ∈ Kw u (n + 1) else cp u (q.e g.1) = 1
theorem form_ex (l : AlgebraicWeight₂ A) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} {i : M.Y →ₗ[ℂ] (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 → (∀ i, Fin (l.d i)) → ℂ)} (af : IsAlgebraicAutomorphicForms M l i)
    (t : SimpleSupercuspidalType w (n + 1)) {U : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} (oU : IsOpen (U : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅))) (hU : ∀ γ, rationalUnitaryInclusion γ ∈ U → γ = 1)
    (hpJ : ∀ u ∈ U, pG q w u ∈ t.J) (hjU : ∀ a ∈ t.J, jG q hw a ∈ U) (hin : ∀ g, FixesSphericalVector q g → g ∈ U) :
    ∃ m : M.Y, m ≠ 0 ∧ (∀ a ∈ t.J, M.π (jG q hw a) m = t.χ a • m) ∧ ∀ g, FixesSphericalVector q g → M.π g m = m := by
  have sp := UnitaryTraceFormula.SplitPlaceFrame.spl q hw
  let κ := ∀ i, Fin (l.d i)
  have ne₀ : ∀ i, Nonempty (Fin (l.d i)) := fun i => by
    obtain ⟨v, v0, -⟩ := (l.hw i).2.2
    obtain ⟨k, -⟩ := Function.ne_iff.1 v0
    exact ⟨k⟩
  have ne : Nonempty κ := ⟨fun i => Classical.choice (ne₀ i)⟩
  let ξ : κ → ℂ := fun _ => 1
  have ξ0 : ξ ≠ 0 := fun e => one_ne_zero (congrFun e (Classical.arbitrary κ))
  let φ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 → ℂ := fun g => t.χ (pG q w g)
  have φ1 : ∀ x ∈ U, ∀ u ∈ U, φ (x * u) = φ x * φ u := fun x hx u hu => by
    show t.χ (pG q w (x * u)) = _
    rw [map_mul]; exact t.mul _ (hpJ x hx) _ (hpJ u hu)
  let F := SingleCosetForm rationalUnitaryInclusion l.ρ U ξ φ
  let U₁ : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) := U ⊓ (kS t).comap (pG q w)
  have oU₁ : IsOpen (U₁ : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) := oU.inter ((isOpen_kS t).preimage sp.cp)
  have inF : F ∈ LinearMap.range i := (af.2.1 F).2 ⟨fun γ g => Fo_mul_left_eq_mulVec hU ξ _ γ g, U₁, oU₁, fun u hu g => by
    show SingleCosetForm rationalUnitaryInclusion l.ρ U ξ φ (g * u) = _
    rw [Fo_mul_right_of_mem hU ξ _ hu.1 g]
    refine congrFun (Fo_congr_of_eqOn hU ξ fun x hx => ?_) g
    rw [φ1 x hx u hu.1]
    have : φ u = 1 := hu.2.2
    rw [this, mul_one]⟩
  obtain ⟨m, hm⟩ := inF
  have inj := af.1
  have act : ∀ x y g, i (M.π x y) g = i y (g * x) := af.2.2
  have F1 : F 1 = ξ := by
    have := singleCosetForm_apply (ρ := l.ρ) hU ξ φ 1 (one_mem U)
    rw [map_one, one_mul, map_one, Matrix.one_mulVec] at this
    refine this.trans ?_
    have e : φ 1 = 1 := by
      show t.χ (pG q w 1) = 1
      rw [map_one]; exact chi_one t
    rw [e, one_smul]
  have m0 : m ≠ 0 := fun e => ξ0 (by
    rw [← F1, ← hm, e, map_zero]
    rfl)
  refine ⟨m, m0, fun a ha => inj (funext fun g => ?_), fun g hg => inj (funext fun x => ?_)⟩
  · rw [act, map_smul, Pi.smul_apply, hm]
    show SingleCosetForm rationalUnitaryInclusion l.ρ U ξ φ (g * _) = t.χ a • SingleCosetForm rationalUnitaryInclusion l.ρ U ξ φ g
    rw [Fo_mul_right_of_mem hU ξ _ (hjU a ha) g]
    have e1 : SingleCosetForm rationalUnitaryInclusion l.ρ U ξ (fun x => φ (x * jG q hw a)) = t.χ a • SingleCosetForm rationalUnitaryInclusion l.ρ U ξ φ := by
      rw [← Fo_const_mul_eq_smul hU ξ φ (t.χ a)]
      refine Fo_congr_of_eqOn hU ξ fun x hx => ?_
      rw [φ1 x hx _ (hjU a ha), mul_comm]
      congr 1
      show t.χ (pG q w _) = _
      rw [sp.pj]
    rw [e1]; rfl
  · rw [act, hm]
    show SingleCosetForm rationalUnitaryInclusion l.ρ U ξ φ (x * g) = SingleCosetForm rationalUnitaryInclusion l.ρ U ξ φ x
    rw [Fo_mul_right_of_mem hU ξ _ (hin g hg) x]
    refine congrFun (Fo_congr_of_eqOn hU ξ fun u hu => ?_) x
    have h1 := hg w
    rw [if_neg hw] at h1
    show t.χ (pG q w (u * g)) = t.χ (pG q w u)
    rw [map_mul, show pG q w g = 1 from h1, mul_one]
theorem cons_ex {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) (t : SimpleSupercuspidalType w (n + 1)) {m : M.Y} (m0 : m ≠ 0)
    (eig : ∀ a ∈ t.J, M.π (jG q hw a) m = t.χ a • m) (fix : ∀ g, FixesSphericalVector q g → M.π g m = m) :
    ∃ Y ρ, IsIrreducibleSubrepresentation M Y ∧ IsSphericalAtInertPlaces q M Y ∧ IsSplitLocalComponent q M Y w ρ ∧ ∃ c, t.In ρ c := by
  have sp := UnitaryTraceFormula.SplitPlaceFrame.spl q hw
  obtain ⟨Y, p, hY, pe, pN, p0⟩ := ex_irr Sf.locallyProfinite_finAdelicUnitary hM m0
  let tt : ℂ →ₗ[ℂ] M.Y := LinearMap.toSpanSingleton ℂ _ (p m)
  have h1 : ∀ c, tt c ∈ Y := fun c => Y.smul_mem c (pN m)
  have h2 : tt 1 ≠ 0 := by simpa [tt] using p0
  have h3 : ∀ k ∈ t.J, ∀ c, tt ((t.χ k • LinearMap.id : ℂ →ₗ[ℂ] ℂ) c) = M.π (jG q hw k) (tt c) := fun k hk c => by
    show (t.χ k • c) • p m = M.π _ (c • p m)
    rw [map_smul, ← pe, eig k hk, map_smul, smul_smul, smul_eq_mul, mul_comm]
  obtain ⟨ρ, ho, ad, t', t0, ht⟩ := exists_admissible_constituent_of_ne_zero sp hY hM tt h1 h2 t.J (fun k => t.χ k • LinearMap.id) h3
  have y0 : t' 1 ≠ 0 := fun e => t0 (LinearMap.ext_ring e)
  have hy : ∀ a ∈ t.J, ρ.π a (t' 1) = t.χ a • t' 1 := fun a ha => by
    have e : (t.χ a • LinearMap.id : ℂ →ₗ[ℂ] ℂ) 1 = t.χ a • (1 : ℂ) := rfl
    rw [← ht a ha 1, e, map_smul]
  obtain ⟨j, j0, jN, jh⟩ := ho.2.2
  refine ⟨Y, ρ, hY, ⟨p m, pN m, p0, fun g hg => by rw [← pe, fix g hg]⟩,
    ⟨⟨ho.1, ho.2.1⟩, j, j0, jN, fun g hg y => ?_⟩, in_of t ρ ad y0 hy⟩
  have := jh (pG q w g) y
  rwa [splitPlaceSection_projection q hw hg] at this
end UnitaryTraceFormula.SplitPlaceFrame
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.SmallMatrixCongruences
section occ
variable {H G1 : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1] {j1 : G1 →* H} {p : H →* G1} {M : Rp H} {N : Submodule ℂ M.Y}
theorem dec (hs : LocA.Spl j1 p) (g : H) : ∃ a b, p b = 1 ∧ g = j1 a * b := ⟨p g, (j1 (p g))⁻¹ * g, by simp [hs.pj], by simp⟩
theorem cm (hs : LocA.Spl j1 p) (a) {b} (hb : p b = 1) (y : M.Y) : M.π (j1 a) (M.π b y) = M.π b (M.π (j1 a) y) := by
  rw [← Module.End.mul_apply, ← map_mul, hs.comm a b hb, map_mul, Module.End.mul_apply]
theorem step (hs : LocA.Spl j1 p) (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N) {K : Subgroup G1} (cK : IsCompact (K : Set G1)) {v} (vN : v ∈ N)
    (v0 : v ≠ 0) (hv : ∀ k ∈ K, M.π (j1 k) v = v) {y} (yN : y ∈ N) (y0 : y ≠ 0) :
    ∃ z ∈ N, z ≠ 0 ∧ (∀ k ∈ K, M.π (j1 k) z = z) ∧ ∀ g, p g = 1 → M.π g y = y → M.π g z = z := by
  obtain ⟨ip, i1, i2, i3⟩ := hM.2.2
  have mv : ∀ g x z, ip x (M.π g z) = ip (M.π g⁻¹ x) z := fun g x z => by
    rw [← i3 g (M.π g⁻¹ x), ← Module.End.mul_apply, ← map_mul]; simp
  obtain ⟨g, hg⟩ : ∃ g, ip v (M.π g y) ≠ 0 := by
    by_contra! h
    rcases hN.2.2 (N ⊓ ⨅ g, LinearMap.ker (ip v ∘ₗ M.π g)) inf_le_left (fun g x hx => ⟨hN.2.1 g x hx.1, by
      have := hx.2
      simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at this ⊢
      intro a
      rw [← Module.End.mul_apply, ← map_mul, this]⟩) with e | e
    · exact y0 ((Submodule.eq_bot_iff _).1 e y ⟨yN, (Submodule.mem_iInf _).2 h⟩)
    · have : ip v (M.π 1 v) = 0 := (Submodule.mem_iInf _).1 (e.ge vN).2 1
      have h1 := i1 v v0
      rw [map_one, Module.End.one_apply] at this
      simp [this] at h1
  obtain ⟨a, b, hb, rfl⟩ := dec hs g
  have hb' : p b⁻¹ = 1 := by rw [map_inv, hb, inv_one]
  let Wt : Submodule ℂ M.Y := N ⊓ ⨅ g : {g // p g = 1 ∧ M.π g y = y}, LinearMap.eqLocus (M.π g.1) LinearMap.id
  have sm : SymplecticTransfer.Smooth (M.π.comp j1) := LocalHarmonicAnalysis.smooth_iff.2 fun x =>
    hs.c1.continuousAt.preimage_mem_nhds (t := {h | M.π h x = x}) (by rw [map_one]; exact LocalHarmonicAnalysis.smooth_iff.1 hM.1 x)
  have iv : ∀ h, ∀ x ∈ Wt, (M.π.comp j1) h x ∈ Wt := fun h x hx => ⟨hN.2.1 _ x hx.1, (Submodule.mem_iInf _).2 fun g => by
    have : M.π g.1 x = x := (Submodule.mem_iInf _).1 hx.2 g
    show M.π g.1 (M.π (j1 h) x) = M.π (j1 h) x
    rw [← cm hs h g.2.1, this]⟩
  obtain ⟨z, z1, z2⟩ := LocalHarmonicAnalysis.exists_fixed_average_mem_invariant sm cK iv (iv a y ⟨yN, (Submodule.mem_iInf _).2 fun g => g.2.2⟩)
  have := z2 (ip (M.π b⁻¹ v)) fun k hk x => by
    show ip _ (M.π (j1 k) x) = _
    rw [mv, ← map_inv, cm hs _ hb', hv _ (inv_mem hk)]
  refine ⟨z, z1.1.1, fun e => hg ?_, z1.2, fun g h1 h2 => (Submodule.mem_iInf _).1 z1.1.2 ⟨g, h1, h2⟩⟩
  rw [hs.comm a b hb, map_mul, Module.End.mul_apply, mv]
  exact this.symm.trans (by rw [e, map_zero])
theorem eig (hs : LocA.Spl j1 p) (hN : IsIrreducibleSubrepresentation M N) {ρ : Rp G1} (ho : LocA.OccursAlong j1 M N ρ) (ad : SymplecticTransfer.Admis ρ.π) {K : Subgroup G1} {t : G1}
    (fin : (UnitaryTraceComparison.dc K t).Finite) {c : ℂ} (hc : ∀ u ∈ fx ρ K, hk ρ K t u = c • u) {y} (yN : y ∈ N) (hy : ∀ k ∈ K, M.π (j1 k) y = y) :
    ∑ x ∈ fin.toFinset, M.π (j1 x.out) y = c • y := by
  obtain ⟨Λ, L⟩ := UnitaryDescentAscent.lift (M := M) (i := j1) ⟨ho.2.1, LocalHarmonicAnalysis.schur_adm ad ho.2.1⟩
  obtain ⟨f, f0, fN, hf⟩ := ho.2.2
  have up : y ∈ UnitaryDescentAscent.up M j1 (⊤ : Submodule ℂ ρ.Y) := by
    rcases hN.2.2 (N ⊓ UnitaryDescentAscent.up M j1 (⊤ : Submodule ℂ ρ.Y)) inf_le_left (fun g x hx => ⟨hN.2.1 g x hx.1, by
      obtain ⟨a, b, hb, rfl⟩ := dec hs g
      refine UnitaryDescentAscent.up_le (X := (UnitaryDescentAscent.up M j1 (⊤ : Submodule ℂ ρ.Y)).comap (M.π (j1 a * b))) (fun f hf u _ => ?_) hx.2
      have := UnitaryDescentAscent.mem_up (D := ⊤) (j := M.π b ∘ₗ f) (u := ρ.π a u) (fun a' y => by
        show M.π b (f _) = M.π _ (M.π b (f y))
        rw [hf, cm hs _ hb]) trivial
      show M.π (j1 a * b) (f u) ∈ UnitaryDescentAscent.up M j1 (⊤ : Submodule ℂ ρ.Y)
      rw [map_mul, Module.End.mul_apply, cm hs _ hb, ← hf]
      exact this⟩) with e | e
    · obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 f0
      exact absurd ((Submodule.eq_bot_iff _).1 e (f u) ⟨fN u, UnitaryDescentAscent.mem_up hf trivial⟩) hu
    · exact (e.ge yN).2
  have := UnitaryDescentAscent.up_ext (f := ∑ x ∈ fin.toFinset, M.π (j1 x.out)) (g := c • LinearMap.id) (fun f hf u hu => by
    have := congrArg f (hc u hu)
    rw [hk, finsum_mem_eq_finite_toFinset_sum _ fin, map_sum, map_smul] at this
    simpa [← hf _ u] using this) y ((L.fx up).2 hy)
  simpa using this
end occ
end UnitaryTraceFormula.SmallMatrixCongruences
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphyLifting.U.LocalAveragingEigenvector
variable {H G1 : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1] {j1 : G1 →* H} {p : H →* G1} {M : Rp H} {N : Submodule ℂ M.Y}
theorem exists_eigenvector_of_level (hs : LocA.Spl j1 p) (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N) {K : Subgroup G1} (cK : IsCompact (K : Set G1))
    {c : G1 → ℂ} (c1 : c 1 = 1) (cmul : ∀ x ∈ K, ∀ y ∈ K, c (x * y) = c x * c y) (cl : ∀ᶠ k in 𝓝 (1 : G1), c k = 1)
    {v} (vN : v ∈ N) (v0 : v ≠ 0) (hv : ∀ k ∈ K, M.π (j1 k) v = c k • v) {y} (yN : y ∈ N) (y0 : y ≠ 0) :
    ∃ z ∈ N, z ≠ 0 ∧ (∀ k ∈ K, M.π (j1 k) z = c k • z) ∧
      ∀ g (a : ℂ), p g = 1 → M.π g y = a • y → M.π g z = a • z := by
  obtain ⟨ip, i1, i2, i3⟩ := hM.2.2
  have mv : ∀ g x z, ip x (M.π g z) = ip (M.π g⁻¹ x) z := fun g x z => by
    rw [← i3 g (M.π g⁻¹ x), ← Module.End.mul_apply, ← map_mul]; simp
  obtain ⟨g, hg⟩ : ∃ g, ip v (M.π g y) ≠ 0 := by
    by_contra! h
    rcases hN.2.2 (N ⊓ ⨅ g, LinearMap.ker (ip v ∘ₗ M.π g)) inf_le_left (fun g x hx => ⟨hN.2.1 g x hx.1, by
      have := hx.2
      simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at this ⊢
      intro a
      rw [← Module.End.mul_apply, ← map_mul, this]⟩) with e | e
    · exact y0 ((Submodule.eq_bot_iff _).1 e y ⟨yN, (Submodule.mem_iInf _).2 h⟩)
    · have : ip v (M.π 1 v) = 0 := (Submodule.mem_iInf _).1 (e.ge vN).2 1
      have h1 := i1 v v0
      rw [map_one, Module.End.one_apply] at this
      simp [this] at h1
  obtain ⟨a, b, hb, rfl⟩ := UnitaryTraceFormula.SmallMatrixCongruences.dec hs g
  have hb' : p b⁻¹ = 1 := by rw [map_inv, hb, inv_one]
  have ci : ∀ k ∈ K, c k * c k⁻¹ = 1 := fun k hk => by
    rw [← cmul k hk _ (inv_mem hk), mul_inv_cancel, c1]
  have cc : ∀ k ∈ K, starRingEnd ℂ (c k⁻¹) = c k := fun k hk => by
    have e1 := i3 (j1 k⁻¹) v v
    rw [hv _ (inv_mem hk)] at e1
    simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] at e1
    have h0 : ip v v ≠ 0 := fun e => by
      have := i1 v v0
      simp [e] at this
    have e2 : starRingEnd ℂ (c k⁻¹) * c k⁻¹ = 1 := mul_right_cancel₀ h0 (by rw [one_mul, mul_assoc, mul_left_comm]; exact e1)
    calc starRingEnd ℂ (c k⁻¹) = starRingEnd ℂ (c k⁻¹) * (c k * c k⁻¹) := by rw [ci k hk, mul_one]
      _ = c k * (starRingEnd ℂ (c k⁻¹) * c k⁻¹) := by ring
      _ = c k := by rw [e2, mul_one]
  let Wt : Submodule ℂ M.Y := N ⊓ ⨅ g : {g : H × ℂ // p g.1 = 1 ∧ M.π g.1 y = g.2 • y},
    LinearMap.eqLocus (M.π g.1.1) (g.1.2 • LinearMap.id)
  let π' : Representation ℂ K M.Y :=
    { toFun := fun k => (c k.1)⁻¹ • M.π (j1 k.1)
      map_one' := by simp [c1]
      map_mul' := fun x y => by
        show (c (x.1 * y.1))⁻¹ • M.π (j1 (x.1 * y.1)) = _
        rw [cmul _ x.2 _ y.2, map_mul, map_mul, mul_inv, smul_mul_smul_comm] }
  have pa : ∀ (k : K) x, π' k x = (c k.1)⁻¹ • M.π (j1 k.1) x := fun _ _ => rfl
  have sm : SymplecticTransfer.Smooth π' := LocalHarmonicAnalysis.smooth_iff.2 fun x => by
    have t : Tendsto (fun k : K => k.1) (𝓝 1) (𝓝 (1 : G1)) := continuous_subtype_val.tendsto' _ _ rfl
    have h1 : ∀ᶠ h in 𝓝 (1 : G1), M.π (j1 h) x = x :=
      hs.c1.continuousAt.preimage_mem_nhds (t := {h | M.π h x = x}) (by rw [map_one]; exact LocalHarmonicAnalysis.smooth_iff.1 hM.1 x)
    filter_upwards [t.eventually cl, t.eventually h1] with k e1 e2
    rw [pa, e1, e2]; simp
  have iv : ∀ h, ∀ x ∈ Wt, π' h x ∈ Wt := fun h x hx => by
    rw [pa]
    refine Wt.smul_mem _ ⟨hN.2.1 _ x hx.1, (Submodule.mem_iInf _).2 fun g => ?_⟩
    have : M.π g.1.1 x = g.1.2 • x := (Submodule.mem_iInf _).1 hx.2 g
    show M.π g.1.1 (M.π (j1 h.1) x) = g.1.2 • M.π (j1 h.1) x
    rw [← UnitaryTraceFormula.SmallMatrixCongruences.cm hs h.1 g.2.1, this, map_smul]
  have cU : IsCompact ((⊤ : Subgroup K) : Set K) := by
    have := isCompact_iff_compactSpace.1 cK
    simpa using isCompact_univ (X := K)
  have w0 : M.π (j1 a) y ∈ Wt := ⟨hN.2.1 _ y yN, (Submodule.mem_iInf _).2 fun g => by
    show M.π g.1.1 (M.π (j1 a) y) = g.1.2 • M.π (j1 a) y
    rw [← UnitaryTraceFormula.SmallMatrixCongruences.cm hs a g.2.1, g.2.2, map_smul]⟩
  obtain ⟨z, z1, z2⟩ := LocalHarmonicAnalysis.exists_fixed_average_mem_invariant sm cU iv w0
  have := z2 (ip (M.π b⁻¹ v)) fun k _ x => by
    rw [pa, map_smul, mv, ← map_inv, UnitaryTraceFormula.SmallMatrixCongruences.cm hs _ hb', hv _ (inv_mem k.2), map_smul, map_smulₛₗ,
      LinearMap.smul_apply, cc _ k.2, smul_smul, inv_mul_cancel₀ (fun e => by simpa [e] using ci _ k.2), one_smul]
  refine ⟨z, z1.1.1, fun e => hg ?_, fun k hk => ?_, fun g a h1 h2 =>
    (Submodule.mem_iInf _).1 z1.1.2 ⟨(g, a), h1, h2⟩⟩
  · rw [hs.comm a b hb, map_mul, Module.End.mul_apply, mv]
    exact this.symm.trans (by rw [e, map_zero])
  · have e1 : π' ⟨k, hk⟩ z = z := z1.2 _ trivial
    rw [pa] at e1
    have h0 : c k ≠ 0 := fun e => by simpa [e] using ci k hk
    calc M.π (j1 k) z = c k • ((c k)⁻¹ • M.π (j1 k) z) := by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
      _ = c k • z := by rw [e1]
end AutomorphyLifting.U.LocalAveragingEigenvector
end
end
