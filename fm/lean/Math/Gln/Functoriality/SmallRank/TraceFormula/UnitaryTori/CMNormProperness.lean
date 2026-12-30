import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.HermitianSigns
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CMCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryTorusNorm
section grp
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem nrm_cpt (N : G →* G) (U : Subgroup G) (ho : IsOpen (U : Set G)) (hc : IsCompact (U : Set G))
    (h : ∀ s, N s ∈ U → ∃ t ∈ N.ker, ∃ q ∈ U, s = t * q) {Q : Set G} (hQ : IsCompact Q) :
    ∃ Q', IsCompact Q' ∧ ∀ s, N s ∈ Q → ∃ t ∈ N.ker, ∃ q ∈ Q', s = t * q := by
  obtain ⟨F, -, hF⟩ := hQ.elim_nhds_subcover (fun a => (a * ·) '' (U : Set G)) fun a _ =>
    ((Homeomorph.mulLeft a).isOpenMap _ ho).mem_nhds ⟨1, U.one_mem, mul_one a⟩
  let sel : G → G := fun a => if h : ∃ s, a⁻¹ * N s ∈ U then h.choose else 1
  refine ⟨⋃ a ∈ F, (sel a * ·) '' (U : Set G), F.isCompact_biUnion fun a _ => hc.image (continuous_const.mul continuous_id),
    fun s hs => ?_⟩
  obtain ⟨a, ha, hu⟩ : ∃ a ∈ F, a⁻¹ * N s ∈ U := by simpa using hF hs
  obtain ⟨u, e0⟩ : ∃ u, u = a⁻¹ * N s := ⟨_, rfl⟩
  rw [← e0] at hu
  have e : a * u = N s := by rw [e0, mul_inv_cancel_left]
  have ex : ∃ s, a⁻¹ * N s ∈ U := ⟨s, by rw [← e, inv_mul_cancel_left]; exact hu⟩
  have e1 : a⁻¹ * N (sel a) ∈ U := by
    simp only [sel, dif_pos ex]; exact ex.choose_spec
  have e2 : N (s * (sel a)⁻¹) ∈ U := by
    have : N (s * (sel a)⁻¹) = u * (a⁻¹ * N (sel a))⁻¹ := by
      rw [map_mul, map_inv, ← e]; simp only [mul_inv_rev, inv_inv]
      rw [mul_comm a u, mul_assoc, mul_comm _ a]
    rw [this]; exact U.mul_mem hu (U.inv_mem e1)
  obtain ⟨t, ht, q, hq, e3⟩ := h _ e2
  refine ⟨t, ht, sel a * q, Set.mem_biUnion ha ⟨q, hq, rfl⟩, ?_⟩
  rw [mul_comm (sel a), ← mul_assoc, ← e3]; simp
end grp
variable {K : Type} [Field K] [NumberField K] [IsCMField K] (C : AdConj K)
theorem mem_integralUnits_iff_valued_eq_one {a : (Ad K)ˣ} : a ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K ↔ ∀ w : Pl K, Valued.v (a.val w) = 1 := by
  rw [AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff]
  refine forall_congr' fun w => ?_
  have a' := Valued.toNormedField.norm_le_one_iff (x := a.val w)
  have b' := Valued.toNormedField.norm_lt_one_iff (x := a.val w)
  exact ⟨fun h => le_antisymm (a'.1 h.le) (not_lt.1 fun h' => (b'.2 h').ne h),
    fun h => le_antisymm (a'.2 h.le) (not_lt.1 fun h' => (b'.1 h').ne h)⟩
def adeleTruncation (R : Set (Pl K)) (x : Ad K) : Ad K := AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun w => if w ∈ R then x w else 1)
  ((AutomorphicRepresentationsGL.ev_int x).mono fun w hw => by
    split_ifs
    · exact hw
    · simp)
theorem adeleTruncation_apply (R : Set (Pl K)) (x : Ad K) (w : Pl K) : adeleTruncation R x w = if w ∈ R then x w else 1 := rfl
def cut (R : Set (Pl K)) (x : (Ad K)ˣ) : (Ad K)ˣ where
  val := adeleTruncation R x.val
  inv := adeleTruncation R (x⁻¹).val
  val_inv := FiniteAdeleRing.ext _ fun w => by
    change adeleTruncation R x.val w * adeleTruncation R (x⁻¹).val w = 1
    rw [adeleTruncation_apply, adeleTruncation_apply]; split_ifs
    · exact congrArg (· w) x.mul_inv
    · simp
  inv_val := FiniteAdeleRing.ext _ fun w => by
    change adeleTruncation R (x⁻¹).val w * adeleTruncation R x.val w = 1
    rw [adeleTruncation_apply, adeleTruncation_apply]; split_ifs
    · exact congrArg (· w) x.inv_mul
    · simp
theorem v_ne (z : (Ad K)ˣ) (w : Pl K) : Valued.v (z.val w) ≠ 0 := by
  have : z.val w * (z⁻¹).val w = 1 := congrArg (· w) z.mul_inv
  intro h
  have h0 : z.val w = 0 := (Valuation.zero_iff _).1 h
  simp [h0] at this
theorem v_mul (a b : (Ad K)ˣ) (w : Pl K) : Valued.v ((a * b).val w) = Valued.v (a.val w) * Valued.v (b.val w) :=
  map_mul _ _ _
theorem v_inv (a : (Ad K)ˣ) (w : Pl K) : Valued.v ((a⁻¹).val w) = (Valued.v (a.val w))⁻¹ := by
  have : Valued.v (a.val w) * Valued.v ((a⁻¹).val w) = 1 := by rw [← v_mul, mul_inv_cancel]; exact map_one _
  exact (inv_eq_of_mul_eq_one_right this).symm
theorem v_c (a : (Ad K)ˣ) (w : Pl K) : Valued.v ((C.u a).val w) = Valued.v (a.val (conjPlace K w)) := by
  have := C.val a.val (conjPlace K w)
  rw [AutomorphyLiftingStatement.cPl_cPl] at this; exact this
theorem u_u (a : (Ad K)ˣ) : C.u (C.u a) = a := Units.ext (C.invol _)
theorem exists_normOne_mul_unit_of_norm_unit (s : (Ad K)ˣ) (hs : C.u s * s ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K) : ∃ t ∈ U1 C, ∃ q ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K, s = t * q := by
  let _ : LinearOrder (Pl K) := linearOrderOfSTO WellOrderingRel
  let R : Set (Pl K) := {w | w < conjPlace K w}
  let y := cut R s
  have hR : ∀ w, w ∈ R ↔ w < conjPlace K w := fun _ => Iff.rfl
  have fy : ∀ w, Valued.v (y.val w) = if w ∈ R then Valued.v (s.val w) else 1 := fun w => by
    change Valued.v (adeleTruncation R s.val w) = _
    rw [adeleTruncation_apply]; split_ifs
    · rfl
    · exact map_one _
  have hs' : ∀ w, Valued.v (s.val (conjPlace K w)) * Valued.v (s.val w) = 1 := fun w => by
    rw [← v_c C, ← v_mul]; exact mem_integralUnits_iff_valued_eq_one.1 hs w
  refine ⟨y * (C.u y)⁻¹, ?_, s * y⁻¹ * C.u y, mem_integralUnits_iff_valued_eq_one.2 fun w => ?_, ?_⟩
  · change y * (C.u y)⁻¹ * C.u (y * (C.u y)⁻¹) = 1
    rw [map_mul, map_inv, u_u]
    rw [mul_comm y, mul_assoc, ← mul_assoc y, mul_comm y, mul_assoc]
    simp
  · rw [v_mul, v_mul, v_inv, v_c, fy, fy]
    have c2 : conjPlace K (conjPlace K w) = w := AutomorphyLiftingStatement.cPl_cPl w
    rcases lt_trichotomy w (conjPlace K w) with h | h | h
    · have h1 : w ∈ R := h
      have h2 : conjPlace K w ∉ R := fun e => lt_asymm h (by rwa [hR, c2] at e)
      rw [if_pos h1, if_neg h2, mul_one, mul_inv_cancel₀ (v_ne s w)]
    · have h1 : w ∉ R := fun e => (lt_irrefl w) (by rw [hR, ← h] at e; exact e)
      have h2 : conjPlace K w ∉ R := by rwa [← h]
      have e := hs' w
      rw [← h] at e
      have e1 : Valued.v (s.val w) = 1 := by
        have : Valued.v (s.val w) ^ 2 = 1 := by rw [sq]; exact e
        exact (pow_left_inj₀ zero_le (zero_le_one' _) two_ne_zero).1 (this.trans (one_pow 2).symm)
      rw [if_neg h1, if_neg h2, e1]; simp
    · have h1 : w ∉ R := fun e => lt_asymm h e
      have h2 : conjPlace K w ∈ R := by rw [hR, c2]; exact h
      rw [if_neg h1, if_pos h2, inv_one, mul_one, mul_comm]; exact hs' w
  · rw [mul_comm s, mul_assoc, mul_assoc, mul_comm s, ← mul_assoc, ← mul_assoc, ← mul_assoc]; simp [mul_comm]
def sK : K ≃+* K := starRingAut
theorem conj_eq_adeleMap : (C.c : Ad K → Ad K) = AutomorphicRepresentationsGL.afH (sK (K := K)) :=
  AutomorphicRepresentationsGL.ring_ext (DefiniteUnitaryGroup.cont_c C) AutomorphicRepresentationsGL.continuous_finiteAdeleTransport fun a => (C.ext a).trans (AutomorphicRepresentationsGL.finiteAdeleTransport_algebraMap (σ := sK) a).symm
theorem unitsConj_eq_map_adeleMap (u : (Ad K)ˣ) : C.u u = Units.map (AutomorphicRepresentationsGL.afH (sK (K := K))).toMonoidHom u :=
  Units.ext (congrFun (conj_eq_adeleMap C) u.val)
theorem finiteIdeleNorm_eq_one_of_normOne {u : (Ad K)ˣ} (hu : u ∈ U1 C) : AutomorphicRepresentationsGL.abF u = 1 := by
  have h1 : u * C.u u = 1 := hu
  have h2 := congrArg AutomorphicRepresentationsGL.abF h1
  rw [AutomorphicRepresentationsGL.finiteIdelicNorm_mul, AutomorphicRepresentationsGL.finiteIdelicNorm_one, unitsConj_eq_map_adeleMap, AutomorphicRepresentationsGL.finiteIdelicNorm_finiteAdeleTransport] at h2
  have := AutomorphicRepresentationsGL.finiteIdeleNorm_pos₂ u
  nlinarith
theorem U1_cpt : ∃ Q : Set (Ad K)ˣ, IsCompact Q ∧ ∀ u ∈ U1 C, ∃ t : Kˣ, star t.val * t.val = 1 ∧ ∃ q ∈ Q,
    u = (AutomorphicRepresentationsGL.principalIdele₂ K t).2 * q := by
  obtain ⟨C₀, hC₀, -, h₀⟩ := AutomorphicRepresentationsGL.idele1_cpt (K := K)
  let σ : K ≃+* K := sK
  let C₁ : Set (AutomorphicRepresentationsGL.IdeleGroup₃ K) := (fun p : AutomorphicRepresentationsGL.IdeleGroup₃ K × AutomorphicRepresentationsGL.IdeleGroup₃ K => AutomorphicRepresentationsGL.ideleConjHom σ p.1 * p.2) '' (C₀ ×ˢ C₀)
  have hC₁ : IsCompact C₁ := (hC₀.prod hC₀).image
    (((AutomorphicRepresentationsGL.continuous_ideleConj σ).comp continuous_fst).mul continuous_snd)
  have fin := AutomorphicRepresentationsGL.finite_principalIdele_mem_compact hC₁
  let nm : Kˣ →* Kˣ := (Units.map σ.toMonoidHom) * MonoidHom.id _
  let sel : Kˣ → Kˣ := fun a => if h : ∃ q, nm q = a then h.choose else 1
  refine ⟨⋃ a ∈ fin.toFinset, (fun y : AutomorphicRepresentationsGL.IdeleGroup₃ K => ((AutomorphicRepresentationsGL.principalIdele₂ K (sel a)⁻¹).2 * y.2)) '' C₀,
    fin.toFinset.isCompact_biUnion fun a _ => hC₀.image (continuous_const.mul continuous_snd), fun u hu => ?_⟩
  let x : AutomorphicRepresentationsGL.IdeleGroup₃ K := (1, u)
  have hx : AutomorphicRepresentationsGL.abI x = 1 := by rw [AutomorphicRepresentationsGL.ideleNorm_eq_prod]; simp [x, finiteIdeleNorm_eq_one_of_normOne C hu]
  obtain ⟨q, hq⟩ := h₀ x hx
  have hxx : AutomorphicRepresentationsGL.ideleConjHom σ x * x = 1 := Prod.ext (by
      change (AutomorphicRepresentationsGL.cjI σ x).1 * 1 = 1
      simp [AutomorphicRepresentationsGL.cjI, x]; exact ⟨rfl, rfl⟩) (by
    change Units.map (AutomorphicRepresentationsGL.afH σ).toMonoidHom u * u = 1
    rw [← unitsConj_eq_map_adeleMap C, mul_comm]; exact hu)
  have ha : AutomorphicRepresentationsGL.principalIdele₂ K (nm q) ∈ C₁ := ⟨(_, _), ⟨hq, hq⟩, by
    change AutomorphicRepresentationsGL.ideleConjHom σ (AutomorphicRepresentationsGL.principalIdele₂ K q * x) * (AutomorphicRepresentationsGL.principalIdele₂ K q * x) = _
    rw [map_mul, mul_mul_mul_comm, hxx, mul_one, show AutomorphicRepresentationsGL.ideleConjHom σ (AutomorphicRepresentationsGL.principalIdele₂ K q) = AutomorphicRepresentationsGL.principalIdele₂ K (Units.map σ.toMonoidHom q) from
      AutomorphicRepresentationsGL.ideleConj_principal σ q, ← map_mul]; rfl⟩
  have ex : ∃ r, nm r = nm q := ⟨q, rfl⟩
  have hs : nm (sel (nm q)) = nm q := by simp only [sel, dif_pos ex]; exact ex.choose_spec
  obtain ⟨r, er⟩ : ∃ r, r = sel (nm q) := ⟨_, rfl⟩
  rw [← er] at hs
  refine ⟨r * q⁻¹, ?_, (AutomorphicRepresentationsGL.principalIdele₂ K r⁻¹).2 * (AutomorphicRepresentationsGL.principalIdele₂ K q * x).2, Set.mem_biUnion (fin.mem_toFinset.2 ha) ⟨_, hq, by rw [er]⟩, ?_⟩
  · have : nm (r * q⁻¹) = 1 := by rw [map_mul, map_inv, hs, mul_inv_cancel]
    exact congrArg Units.val this
  · have : ∀ a b : Kˣ, (AutomorphicRepresentationsGL.principalIdele₂ K (a * b)).2 = (AutomorphicRepresentationsGL.principalIdele₂ K a).2 * (AutomorphicRepresentationsGL.principalIdele₂ K b).2 := fun a b => by rw [map_mul]; rfl
    have e : (AutomorphicRepresentationsGL.principalIdele₂ K q * x).2 = (AutomorphicRepresentationsGL.principalIdele₂ K q).2 * u := rfl
    rw [e, ← mul_assoc, ← mul_assoc, ← this, ← this]; simp
end UnitaryBaseChange.UnitaryTorusNorm
end
end
section
open scoped NumberField TensorProduct Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement UnitaryTraceComparison.CMClassFieldTheory WeilDeligneTheory.F WeilDeligneTheory.A
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryTorusNorm
open UnitaryBaseChange.Sf
section
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
theorem continuous_adeleBaseChangeHom : Continuous (FiniteAdeleInclusion₃ E K) := by
  refine continuous_of_continuousAt_zero (FiniteAdeleInclusion₃ E K) (ContinuousOn.continuousAt ?_ (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.mem_nhds (zero_mem _)))
  rw [continuousOn_iff_continuous_domRestrict]
  exact AutomorphicRepresentationsGL.continuous_finiteAdeles_of_components₃ ∅ (fun x w _ => Valued.toNormedField.norm_le_one_iff.2 (ex_le (ex_algebraMap_fu w) (liesOver_placeBelow₂ _ w)
    (Valued.toNormedField.norm_le_one_iff.1 (x.2 _)))) fun w =>
    (ex_algebraMap_fu w).1.comp ((AutomorphicRepresentationsGL.ev_cont _).comp continuous_subtype_val)
variable [IsCMField E] [IsCMField K] [StarModule E K] [FiniteDimensional E K]
theorem Ps_sum (x : FiniteAdelicAlgebra E K) : AdeleTensorHom E K x = ∑ i, FiniteAdeleInclusion₃ E K (((Module.finBasis E K).baseChange (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).repr x i) *
    algebraMap K _ (Module.finBasis E K i) := by
  conv_lhs => rw [← ((Module.finBasis E K).baseChange (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one, Ps_tmul]
theorem Ps_cont : Continuous (AdeleTensorHom E K : FiniteAdelicAlgebra E K → Ad K) := by
  rw [show (AdeleTensorHom E K : FiniteAdelicAlgebra E K → Ad K) = _ from funext Ps_sum]
  exact continuous_finsetSum _ fun i _ => (continuous_adeleBaseChangeHom.comp (Sf.cont_repr _ i)).mul continuous_const
theorem Ps_open : IsOpenMap (AdeleTensorHom E K : FiniteAdelicAlgebra E K → Ad K) :=
  AddMonoidHom.isOpenMap_of_sigmaCompact (AdeleTensorHom E K).toAddMonoidHom Ps_bij.2 Ps_cont
def PsE : FiniteAdelicAlgebra E K ≃+* Ad K := RingEquiv.ofBijective (AdeleTensorHom E K) Ps_bij
theorem continuous_adeleBaseChangeEquiv : Continuous (PsE (E := E) (K := K)) := Ps_cont
theorem continuous_adeleBaseChangeEquiv_symm : Continuous (PsE (E := E) (K := K)).symm := by
  refine continuous_def.2 fun U hU => ?_
  have : (PsE (E := E) (K := K)).symm ⁻¹' U = AdeleTensorHom E K '' U := by
    ext y
    constructor
    · intro h
      exact ⟨_, h, (PsE (E := E) (K := K)).apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      change (PsE (E := E) (K := K)).symm (PsE x) ∈ U
      rwa [RingEquiv.symm_apply_apply]
  rw [this]; exact Ps_open U hU
end
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {J : Type} [Fintype J] [DecidableEq J] {K : J → Type}
  [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, IsCMField (K j)] [∀ j, Algebra E (K j)] [∀ j, StarModule E (K j)]
  [∀ j, FiniteDimensional E (K j)]
def Th : FiniteAdelicAlgebra E (∀ j, K j) ≃+* ∀ j, Ad (K j) :=
  (Algebra.TensorProduct.piRight E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) K).toRingEquiv.trans
    (RingEquiv.piCongrRight fun _ => PsE)
theorem continuous_piRight_adele : Continuous (Algebra.TensorProduct.piRight E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) K : FiniteAdelicAlgebra E (∀ j, K j) → ∀ j, FiniteAdelicAlgebra E (K j)) :=
  IsModuleTopology.continuous_of_linearMap (Algebra.TensorProduct.piRight E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) K).toLinearMap
theorem continuous_piRight_symm_finiteAdele : Continuous (Algebra.TensorProduct.piRight E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) K).symm :=
  IsModuleTopology.continuous_of_linearMap (Algebra.TensorProduct.piRight E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) K).symm.toLinearMap
theorem Th_cont : Continuous (Th (E := E) (K := K)) :=
  continuous_pi fun j => continuous_adeleBaseChangeEquiv.comp ((continuous_apply j).comp continuous_piRight_adele)
theorem Th_symm_cont : Continuous (Th (E := E) (K := K)).symm :=
  continuous_piRight_symm_finiteAdele.comp (continuous_pi fun j => continuous_adeleBaseChangeEquiv_symm.comp (continuous_apply j))
theorem Th_tmul (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (y : ∀ j, K j) (j : J) : Th (a ⊗ₜ[E] y) j = FiniteAdeleInclusion₃ E (K j) a * algebraMap (K j) _ (y j) := rfl
end
end UnitaryBaseChange.UnitaryTorusNorm
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryTorusNorm
variable {J : Type} [Fintype J] [DecidableEq J] {K : J → Type}
  [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, IsCMField (K j)]
variable (K) in
abbrev ProductFiniteAdeles : Type := ∀ j, Ad (K j)
def hP : (ProductFiniteAdeles K)ˣ ≃ₜ ∀ j, (Ad (K j))ˣ where
  toEquiv := MulEquiv.piUnits.toEquiv
  continuous_toFun := continuous_pi fun j => Units.continuous_iff.2
    ⟨(continuous_apply j).comp Units.continuous_val, (continuous_apply j).comp Units.continuous_coe_inv⟩
  continuous_invFun := Units.continuous_iff.2
    ⟨continuous_pi fun j => Units.continuous_val.comp (continuous_apply j),
      continuous_pi fun j => Units.continuous_coe_inv.comp (continuous_apply j)⟩
theorem hP_mul (a b : (ProductFiniteAdeles K)ˣ) (j : J) : hP (a * b) j = hP a j * hP b j := rfl
theorem hP_inv (a : (ProductFiniteAdeles K)ˣ) (j : J) : hP a⁻¹ j = (hP a j)⁻¹ := congrFun (map_inv MulEquiv.piUnits a) j
theorem hP_one (j : J) : hP (1 : (ProductFiniteAdeles K)ˣ) j = 1 := rfl
variable (K) in
def componentwiseAdelicConjugation : ProductFiniteAdeles K ≃+* ProductFiniteAdeles K := RingEquiv.piCongrRight fun j => (UnitaryLift.cA (K j)).c
variable (K) in
def ConjugateNormHom : (ProductFiniteAdeles K)ˣ →* (ProductFiniteAdeles K)ˣ := Units.map (componentwiseAdelicConjugation K).toRingHom.toMonoidHom * MonoidHom.id _
theorem hP_NF (s : (ProductFiniteAdeles K)ˣ) (j : J) : hP (ConjugateNormHom K s) j = (UnitaryLift.cA (K j)).u (hP s j) * hP s j := rfl
variable (K) in
def IntegralUnitIdeles : Subgroup (ProductFiniteAdeles K)ˣ where
  carrier := {s | ∀ j, hP s j ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits (K j)}
  mul_mem' {a b} ha hb j := by rw [hP_mul]; exact mul_mem (ha j) (hb j)
  one_mem' j := by rw [hP_one]; exact one_mem _
  inv_mem' {a} ha j := by rw [hP_inv]; exact inv_mem (ha j)
theorem isOpen_WU : IsOpen (IntegralUnitIdeles K : Set (ProductFiniteAdeles K)ˣ) := by
  have : (IntegralUnitIdeles K : Set (ProductFiniteAdeles K)ˣ) = hP ⁻¹' Set.pi Set.univ fun j => (AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits (K j) : Set _) := by ext s; simp [IntegralUnitIdeles]
  rw [this]; exact (isOpen_set_pi Set.finite_univ fun j _ => AutomorphicRepresentationsGL.isOpen_integralFiniteAdeleUnits).preimage hP.continuous
theorem isCompact_WU : IsCompact (IntegralUnitIdeles K : Set (ProductFiniteAdeles K)ˣ) := by
  have : (IntegralUnitIdeles K : Set (ProductFiniteAdeles K)ˣ) = hP ⁻¹' Set.pi Set.univ fun j => (AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits (K j) : Set _) := by ext s; simp [IntegralUnitIdeles]
  rw [this]; exact hP.isCompact_preimage.2 (isCompact_univ_pi fun j => AutomorphicRepresentationsGL.isCompact_UO)
theorem hP_ext {a b : (ProductFiniteAdeles K)ˣ} (h : ∀ j, hP a j = hP b j) : a = b := hP.injective (funext h)
theorem hP_symm (t : ∀ j, (Ad (K j))ˣ) (j : J) : hP (hP.symm t) j = t j := by rw [Homeomorph.apply_symm_apply]
theorem exists_ker_mul_integralUnitIdeles (s : (ProductFiniteAdeles K)ˣ) (hs : ConjugateNormHom K s ∈ IntegralUnitIdeles K) : ∃ t ∈ (ConjugateNormHom K).ker, ∃ q ∈ IntegralUnitIdeles K, s = t * q := by
  choose t ht q hq e using fun j => exists_normOne_mul_unit_of_norm_unit (UnitaryLift.cA (K j)) (hP s j) (hs j)
  refine ⟨hP.symm t, MonoidHom.mem_ker.2 (hP_ext fun j => ?_), hP.symm q, fun j => ?_, hP_ext fun j => ?_⟩
  · have : t j * (UnitaryLift.cA (K j)).u (t j) = 1 := ht j
    rw [hP_NF, hP_symm, hP_one, mul_comm]; exact this
  · rw [hP_symm]; exact hq j
  · rw [hP_mul, hP_symm, hP_symm]; exact e j
def rationalUnitsPi : (∀ j, K j)ˣ →* (ProductFiniteAdeles K)ˣ := Units.map (Pi.ringHom fun j => (algebraMap (K j) (Ad (K j))).comp (Pi.evalRingHom K j)).toMonoidHom
theorem conjugateNormHom_ker_cocompact : ∃ Q : Set (ProductFiniteAdeles K)ˣ, IsCompact Q ∧ ∀ u ∈ (ConjugateNormHom K).ker, ∃ t : (∀ j, K j)ˣ, star t.val * t.val = 1 ∧ ∃ q ∈ Q,
    u = rationalUnitsPi t * q := by
  choose Q hQ h using fun j => U1_cpt (UnitaryLift.cA (K j))
  refine ⟨hP ⁻¹' Set.pi Set.univ Q, hP.isCompact_preimage.2 (isCompact_univ_pi hQ), fun u hu => ?_⟩
  have hu' : ∀ j, hP u j ∈ U1 (UnitaryLift.cA (K j)) := fun j => by
    have e := congrArg (fun x => hP x j) (MonoidHom.mem_ker.1 hu)
    simp only [hP_NF, hP_one] at e
    change hP u j * (UnitaryLift.cA (K j)).u (hP u j) = 1
    rw [mul_comm]; exact e
  choose t ht q hq e using fun j => h j _ (hu' j)
  refine ⟨MulEquiv.piUnits.symm t, funext ht, hP.symm q, fun j _ => ?_, hP_ext fun j => ?_⟩
  · rw [hP_symm]; exact hq j
  · rw [hP_mul, hP_symm, e j]; congr 1
end UnitaryBaseChange.UnitaryTorusNorm
end
end
