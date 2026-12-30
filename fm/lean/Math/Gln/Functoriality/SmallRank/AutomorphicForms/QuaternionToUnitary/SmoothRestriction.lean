import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.UnitaryDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.LatticeDiscreteness
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.DeterminantCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.CMEmbeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.OneDimensionalConstituents
section
open scoped NumberField Classical Topology
open NumberField Matrix Filter Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.UnitaryRestriction
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
  {C : AdConj L} {Q : Quat F}
theorem gl_cont {A B : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] (f : A →+* B) (hf : Continuous f) :
    Continuous (GeneralLinearGroup.map (n := Fin 2) f : GL (Fin 2) A → GL (Fin 2) B) :=
  Continuous.units_map _ (Continuous.matrix_map continuous_id hf)
theorem hecke_trivial_on_nhds_one_finiteIdeles (χ : Hecke L) : ∃ U : Set (FiniteAdeles₄ L)ˣ, IsOpen U ∧ (1 : (FiniteAdeles₄ L)ˣ) ∈ U ∧ ∀ z ∈ U, χ.χ (1, z) = 1 := by
  obtain ⟨K, hK, hc⟩ := QuaternionJacquetLanglands.OneDimensionalForms.cG_open χ
  refine ⟨QuaternionJacquetLanglands.OneDimensionalForms.dgU ⁻¹' (K : Set (FiniteAdelicGL2 L)), hK.preimage QuaternionJacquetLanglands.OneDimensionalForms.continuous_diagonalIdele, by simp [K.one_mem], fun z hz => ?_⟩
  have := hc _ hz
  simpa [QuaternionJacquetLanglands.OneDimensionalForms.cG, QuaternionJacquetLanglands.OneDimensionalForms.cF, QuaternionJacquetLanglands.OneDimensionalForms.det_diagonalIdele] using this
theorem fin_ord (χ : Hecke L) (h1 : ∀ x, χ.χ (x, 1) = 1) : IsOfFinOrder χ.χ := by
  obtain ⟨U, hU, hU1, hc⟩ := hecke_trivial_on_nhds_one_finiteIdeles χ
  have hZ : IsOpen (χ.χ.ker : Set (AutomorphicRepresentationsGL.IdeleGroup₃ L)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    refine Filter.mem_of_superset ((hU.preimage continuous_snd).mem_nhds (by simpa using hU1)) fun x hx => ?_
    have e : x = (x.1, 1) * (1, x.2) := by simp
    show χ.χ x = 1
    rw [e, map_mul, h1, one_mul]
    exact hc _ hx
  have hp : (WeilDeligneTheory.principalIdele₄ L).range ≤ χ.χ.ker := by
    rintro _ ⟨a, rfl⟩; exact χ.triv a
  have := ClassFieldsTheory.B.fin_idx hZ hp
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨χ.χ.ker.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero,
    MonoidHom.ext fun x => ?_⟩
  have := Subgroup.pow_index_mem χ.χ.ker x
  rw [MonoidHom.mem_ker, map_pow] at this
  simpa using this
theorem continuous_ideleConj₂ (hc : Continuous C.c) : Continuous (C.u : (FiniteAdeles₄ L)ˣ → (FiniteAdeles₄ L)ˣ) := Continuous.units_map _ hc
theorem exists_open_nhds_cz_eq_one (hc : Continuous C.c) (χ : Hecke L) :
    ∃ V : Set (FiniteAdeles₄ L)ˣ, IsOpen V ∧ (1 : (FiniteAdeles₄ L)ˣ) ∈ V ∧ ∀ z ∈ V, cz C χ z = 1 := by
  obtain ⟨U, hU, hU1, h⟩ := hecke_trivial_on_nhds_one_finiteIdeles χ
  exact ⟨C.u ⁻¹' U, hU.preimage (continuous_ideleConj₂ hc), by simpa using hU1, fun z hz => h _ hz⟩
theorem ent_cont (i j : Fin 2) : Continuous fun g : FiniteAdelicGL2 L => g.val i j :=
  Continuous.matrix_elem (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ L))) i j
theorem ent_cont' (i j : Fin 2) : Continuous fun g : FiniteAdelicGL2 L => (g⁻¹).val i j :=
  Continuous.matrix_elem ((Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ L))).comp continuous_inv) i j
theorem sc_ind : IsInducing (sc : (FiniteAdeles₄ L)ˣ → FiniteAdelicGL2 L) := by
  let E : FiniteAdelicGL2 L → FiniteAdeles₄ L × (FiniteAdeles₄ L)ᵐᵒᵖ := fun g => (g.val 0 0, MulOpposite.op ((g⁻¹).val 0 0))
  have hE : Continuous E := by
    exact Continuous.prodMk (ent_cont 0 0) (MulOpposite.continuous_op.comp (ent_cont' 0 0))
  refine IsInducing.of_comp QuaternionJacquetLanglands.FixedVectorFiniteness.sc_cont hE ?_
  have : E ∘ sc = Units.embedProduct (FiniteAdeles₄ L) := funext fun z => by
    show ((sc z).val 0 0, MulOpposite.op ((sc z)⁻¹.val 0 0)) = _
    rw [← map_inv, sc_apply, sc_apply]; rfl
  rw [this]
  exact Units.isInducing_embedProduct
theorem sc_iff (g : FiniteAdelicGL2 L) : (∃ z, g = sc z) ↔ g.val 0 1 = 0 ∧ g.val 1 0 = 0 ∧ g.val 0 0 = g.val 1 1 := by
  constructor
  · rintro ⟨z, rfl⟩; simp [sc_apply]
  · rintro ⟨a, b, c⟩
    have e1 : g.val * (g⁻¹).val = 1 := g.mul_inv
    have e2 : (g⁻¹).val * g.val = 1 := g.inv_mul
    have h1 : g.val 0 0 * (g⁻¹).val 0 0 = 1 := by
      have := congrFun (congrFun e1 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, a] using this
    refine ⟨⟨g.val 0 0, (g⁻¹).val 0 0, h1, by rw [mul_comm]; exact h1⟩, Units.ext (Matrix.ext fun i j => ?_)⟩
    rw [sc_apply]
    fin_cases i <;> fin_cases j <;> simp [a, b, c]
theorem theta_cont (hc : Continuous C.c) : Continuous (θ C : FiniteAdelicGL2 L → FiniteAdelicGL2 L) := by
  change Continuous fun g : FiniteAdelicGL2 L => GeneralLinearGroup.scalar (Fin 2)
    (GeneralLinearGroup.det (GeneralLinearGroup.map C.c.toRingHom g))⁻¹ * GeneralLinearGroup.map C.c.toRingHom g
  have h2 := gl_cont C.c.toRingHom hc
  exact (QuaternionJacquetLanglands.FixedVectorFiniteness.sc_cont.comp ((QuaternionJacquetLanglands.OneDimensionalForms.det_cont.comp h2).inv)).mul h2
theorem U2_closed (hc : Continuous C.c) : IsClosed (U2 C : Set (FiniteAdelicGL2 L)) :=
  isClosed_eq (theta_cont hc) continuous_id
theorem mul_scalar_mul_mul_scalar (a d : FiniteAdelicGL2 L) (b c : (FiniteAdeles₄ L)ˣ) : a * sc b * (d * sc c) = a * d * sc (b * c) := by
  rw [map_mul, mul_assoc, ← mul_assoc (sc b), ← sc_comm]; simp only [mul_assoc]
variable (C) in
def MM : Subgroup (FiniteAdelicGL2 F × FiniteAdelicGL2 L) where
  carrier := {p | (∃ z, p.2 = sc z) ∧ bc F L p.1 * p.2 ∈ U2 C}
  mul_mem' := by
    rintro p q ⟨⟨z, hz⟩, hp⟩ ⟨⟨z', hz'⟩, hq⟩
    refine ⟨⟨z * z', by simp [hz, hz']⟩, ?_⟩
    have := mul_mem hp hq
    rw [hz, hz', mul_scalar_mul_mul_scalar] at this
    simpa [hz, hz'] using this
  one_mem' := ⟨⟨1, by simp⟩, by simp [one_mem]⟩
  inv_mem' := by
    rintro p ⟨⟨z, hz⟩, hp⟩
    refine ⟨⟨z⁻¹, by simp [hz]⟩, ?_⟩
    have e : bc F L p⁻¹.1 * p⁻¹.2 = (bc F L p.1 * sc z)⁻¹ := by
      rw [Prod.fst_inv, Prod.snd_inv, hz, _root_.mul_inv_rev, map_inv (bc F L), ← map_inv sc, sc_comm]
    rw [e, ← hz]; exact inv_mem hp
variable (C) in
def mm : MM (F := F) C →* U2 C where
  toFun p := ⟨bc F L p.1.1 * p.1.2, p.2.2⟩
  map_one' := by ext1; simp
  map_mul' p q := by
    obtain ⟨z, hz⟩ := p.2.1
    obtain ⟨z', hz'⟩ := q.2.1
    ext1
    show bc F L (p.1.1 * q.1.1) * (p.1.2 * q.1.2) = bc F L p.1.1 * p.1.2 * (bc F L q.1.1 * q.1.2)
    rw [hz, hz', mul_scalar_mul_mul_scalar, map_mul, map_mul sc]
theorem isClosed_MM (hc : Continuous C.c) (hP : Continuous (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L)) : IsClosed (MM (F := F) C : Set (FiniteAdelicGL2 F × FiniteAdelicGL2 L)) := by
  have h1 : IsClosed {g : FiniteAdelicGL2 L | ∃ z, g = sc z} := by
    simp_rw [sc_iff]
    have e := ent_cont (L := L)
    exact (isClosed_eq (e 0 1) continuous_const).inter ((isClosed_eq (e 1 0) continuous_const).inter
      (isClosed_eq (e 0 0) (e 1 1)))
  exact (h1.preimage continuous_snd).inter ((U2_closed hc).preimage
    (((gl_cont _ hP).comp continuous_fst).mul continuous_snd))
theorem isOpenMap_mm (hc : Continuous C.c) (hP : Continuous (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L))
    (hd : ∀ g : U2 C, ∃ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), g.1 = bc F L d * sc z) : IsOpenMap (mm (F := F) C) := by
  have : LocallyCompactSpace (MM (F := F) C) := (isClosed_MM hc hP).locallyCompactSpace
  have : LocallyCompactSpace (U2 C) := (U2_closed hc).locallyCompactSpace
  refine MonoidHom.isOpenMap_of_sigmaCompact _ (fun g => ?_) ?_
  · obtain ⟨d, z, e⟩ := hd g
    exact ⟨⟨(d, sc z), ⟨z, rfl⟩, e ▸ g.2⟩, Subtype.ext e.symm⟩
  · exact Continuous.subtype_mk ((((gl_cont _ hP).comp continuous_fst).mul continuous_snd).comp
      continuous_subtype_val) _
theorem smooth (hB : AdelicConjugationConditions C Q) (χ : Hecke L) {f : FiniteAdelicGL2 F → ℂ} (hf : f ∈ FormsOfOpenLevel Q.Γ ℂ) {Φ : U2 C → ℂ}
    (hE : Ext F C χ f Φ) : ∃ H : Subgroup (U2 C), IsOpen (H : Set (U2 C)) ∧ ∀ k ∈ H, ∀ x, Φ (x * k) = Φ x := by
  have hd : ∀ g : U2 C, ∃ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), g.1 = bc F L d * sc z := fun g => by
    obtain ⟨d, z, e, -⟩ := hB.2.2.2.2.2.2.2.1 g; exact ⟨d, z, e⟩
  obtain ⟨K, hK, hfK⟩ := (QuaternionJacquetLanglands.QuaternionInnerProduct.mem_formsOfOpenLevel_iff Q.Γ).1 hf
  obtain ⟨V, hV, hV1, hcz⟩ := exists_open_nhds_cz_eq_one hB.1 χ
  obtain ⟨W, hW, hWV⟩ := sc_ind.isOpen_iff.1 hV
  let H : Subgroup (U2 C) :=
    { carrier := {k | ∀ x, Φ (x * k) = Φ x}
      mul_mem' := fun {a b} ha hb x => by rw [← mul_assoc, hb, ha]
      one_mem' := fun x => by rw [mul_one]
      inv_mem' := fun {a} ha x => by rw [← ha (x * a⁻¹), inv_mul_cancel_right] }
  refine ⟨H, Subgroup.isOpen_of_mem_nhds H (g := 1) ?_, fun k hk => hk⟩
  let O : Set (MM (F := F) C) := {p | p.1.1 ∈ K ∧ p.1.2 ∈ W}
  have hO : IsOpen O := (hK.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (hW.preimage (continuous_snd.comp continuous_subtype_val))
  have h1 : (1 : U2 C) ∈ mm C '' O := ⟨1, ⟨K.one_mem, by rw [← hWV] at hV1; simpa using hV1⟩, map_one _⟩
  refine Filter.mem_of_superset ((isOpenMap_mm hB.1 hB.2.1 hd _ hO).mem_nhds h1) ?_
  rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩ x
  obtain ⟨z, hz⟩ := p.2.1
  have hzV : z ∈ V := by rw [← hWV]; show sc z ∈ W; rw [← hz]; exact hp2
  obtain ⟨d, z', e⟩ := hd x
  have e' : (x * mm C p).1 = bc F L (d * p.1.1) * sc (z' * z) := by
    show x.1 * (bc F L p.1.1 * p.1.2) = _
    rw [e, hz, mul_scalar_mul_mul_scalar, map_mul, map_mul]
  have a1 := hE _ _ _ e'
  have a2 := hE _ _ _ e
  rw [hfK.2 _ hp1, hecke_conj_unit_eq_cz, map_mul, hcz z hzV, mul_one, ← hecke_conj_unit_eq_cz, ← a2] at a1
  exact mul_right_cancel₀ (Units.ne_zero _) a1
end QuaternionJacquetLanglands.UnitaryRestriction
end
end
section
open scoped NumberField Classical Topology
open NumberField Matrix Filter Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke ev)
open WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.UnitaryRestriction
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
  {C : AdConj L}
theorem localIdele_apply_self {K : Type} [Field K] [NumberField K] (w : Pl K) (z : (Fv K w)ˣ) :
    ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 : FiniteAdeles₄ K) w = z := AutomorphicRepresentationsGL.ev_update_self w 1 z.val
theorem localIdele_apply_of_ne {K : Type} [Field K] [NumberField K] {w u : Pl K} (h : u ≠ w) (z : (Fv K w)ˣ) :
    ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 : FiniteAdeles₄ K) u = 1 := (AutomorphicRepresentationsGL.ev_update_ne h 1 z.val).trans (by rfl)
def cwU {w u : Pl L} (C : AdConj L) (h : conjPlace L w = u) : (Fv L w)ˣ →* (Fv L u)ˣ := Units.map (cw C h).toMonoidHom
theorem adConj_unit_jI {w w' : Pl L} (h : conjPlace L w = w') (z : (Fv L w)ˣ) :
    C.u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 = (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w' (cwU C h z)).2 := by
  refine Units.ext (IsDedekindDomain.FiniteAdeleRing.ext _ fun u => ?_)
  show C.c ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 : FiniteAdeles₄ L) u = ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w' (cwU C h z)).2 : FiniteAdeles₄ L) u
  by_cases hu : u = w'
  · subst hu; rw [c_apply C h, localIdele_apply_self, localIdele_apply_self]; rfl
  · have : conjPlace L u ≠ w := fun e => hu (by rw [← h, ← e, AutomorphyLiftingStatement.cPl_cPl])
    rw [c_apply C (AutomorphyLiftingStatement.cPl_cPl u), localIdele_apply_of_ne this, map_one, localIdele_apply_of_ne hu]
theorem adConj_unit_involutive (z : (FiniteAdeles₄ L)ˣ) : C.u (C.u z) = z := Units.ext (C.invol _)
theorem Ph_apply_eq_fu (x : FiniteAdeles₄ F) (u : Pl L) : UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L x u = fu (E := F) u (x (und (algebraMap F L) u)) := rfl
theorem ideleBaseChange_localIdele_apply_of_over {v : Pl F} {u : Pl L} {f : Fv F v →+* Fv L u} (hf : Ex (algebraMap F L) f) (h : PlaceLiesOverAlong₂ (algebraMap F L) v u)
    (t : (Fv F v)ˣ) : ((bcI F L (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v t).2 : (FiniteAdeles₄ L)ˣ) : FiniteAdeles₄ L) u = f t := by
  show UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L _ u = _
  rw [Ph_apply_place hf h]; exact congrArg f (localIdele_apply_self v t)
theorem ideleBaseChange_localIdele_apply_of_not_over {v : Pl F} {u : Pl L} (h : und (algebraMap F L) u ≠ v) (t : (Fv F v)ˣ) :
    ((bcI F L (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v t).2 : (FiniteAdeles₄ L)ˣ) : FiniteAdeles₄ L) u = 1 := by
  show UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L _ u = _
  rw [Ph_apply_eq_fu, localIdele_apply_of_ne h, map_one]
theorem place_over_eq_or_eq_conj [IsTotallyReal F] (hd : Module.finrank F L = 2) {v : Pl F} {w u : Pl L} (hw : PlaceLiesOverAlong₂ (algebraMap F L) v w)
    (hu : PlaceLiesOverAlong₂ (algebraMap F L) v u) : u = w ∨ u = conjPlace L w := by
  by_contra hne
  rw [not_or] at hne
  have n1 : ¬ u.asIdeal ≤ w.asIdeal := fun h => hne.1 (IsDedekindDomain.HeightOneSpectrum.ext
    (u.isMaximal.eq_of_le w.isPrime.ne_top h))
  have n2 : ¬ u.asIdeal ≤ (conjPlace L w).asIdeal := fun h => hne.2 (IsDedekindDomain.HeightOneSpectrum.ext
    (u.isMaximal.eq_of_le (conjPlace L w).isPrime.ne_top h))
  obtain ⟨x, hxu, hx1, hx2⟩ : ∃ x ∈ u.asIdeal, x ∉ w.asIdeal ∧ x ∉ (conjPlace L w).asIdeal := by
    by_contra! h
    rcases Ideal.subset_union.1 (fun y hy => (em (y ∈ w.asIdeal)).elim Or.inl fun h' => Or.inr (h y hy h'))
      with h | h
    · exact n1 h
    · exact n2 h
  let σ := IsCMField.ringOfIntegersComplexConj L
  obtain ⟨δ, s, e, hs, -, sp⟩ := QuaternionJacquetLanglands.AdelicConjugation₂.gen hd
  obtain ⟨a, b, hab⟩ := sp (x : L)
  have hN : ((x * σ x : 𝓞 L) : L) = algebraMap F L (a ^ 2 - b ^ 2 * δ) := by
    show (x : L) * star (x : L) = _
    rw [hab, star_add, star_mul', QuaternionJacquetLanglands.AdelicConjugation₂.star_alg, QuaternionJacquetLanglands.AdelicConjugation₂.star_alg, hs, map_sub, map_mul, map_pow, map_pow, ← e]
    ring
  have ia : IsIntegral ℤ (a ^ 2 - b ^ 2 * δ) :=
    (isIntegral_algHom_iff (algebraMap F L).toIntAlgHom (algebraMap F L).injective).1 (by
      change IsIntegral ℤ (algebraMap F L _); rw [← hN]; exact (x * σ x).2)
  obtain ⟨a', ea⟩ : ∃ a' : 𝓞 F, RingOfIntegers.mapRingHom (algebraMap F L) a' = x * σ x :=
    ⟨⟨_, ia⟩, RingOfIntegers.ext hN.symm⟩
  have h1 : a' ∈ v.asIdeal := by rw [← hu, Ideal.mem_comap, ea]; exact Ideal.mul_mem_right _ _ hxu
  rw [← hw, Ideal.mem_comap, ea] at h1
  rcases w.isPrime.mem_or_mem h1 with h | h
  · exact hx1 h
  · exact hx2 h
theorem spl_bij (hc : ∀ x, C.c x = x ↔ x ∈ (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L).range) {w : Pl L} (hw : conjPlace L w ≠ w) :
    Function.Bijective (fu (E := F) w) := by
  refine ⟨(fu (E := F) w).injective, fun y => ?_⟩
  let X : FiniteAdeles₄ L := singleTerm₂ w y + C.c (singleTerm₂ w y)
  have hX : C.c X = X := by simp only [X, map_add, C.invol, add_comm]
  obtain ⟨a, ha⟩ := (hc X).1 hX
  refine ⟨a (und (algebraMap F L) w), ?_⟩
  rw [← Ph_apply_eq_fu, ha]
  show singleTerm₂ w y w + C.c (singleTerm₂ w y) w = y
  rw [c_apply C (AutomorphyLiftingStatement.cPl_cPl w), singleAdele_apply_of_ne hw, map_zero, add_zero, singleAdele_apply_self]
end QuaternionJacquetLanglands.UnitaryRestriction
end
end
