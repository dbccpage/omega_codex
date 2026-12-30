import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.TransportSurjective
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.LieAlgebraDecomposition
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.ProductFormula
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator Topology
noncomputable section
namespace ArtinGaloisProofs.CochainSurjectivityFrame
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

section dense
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] {m : ℕ}

theorem finiteAdele_GL_ext {g g' : GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (h : ∀ w : Pl E, ArithmeticGroupCohomology.localComponentGL w g = ArithmeticGroupCohomology.localComponentGL w g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w =>
    congrArg (fun x : GL (Fin m) (Fv E w) => x.val a b) (h w))

theorem cmp_loc (w : Pl E) (x : GL (Fin m) (Fv E w)) : ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)

theorem cmp_loc_ne {w w' : Pl E} (h : w' ≠ w) (x : GL (Fin m) (Fv E w)) : ArithmeticGroupCohomology.localComponentGL w' (ArithmeticGroupCohomology.localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))

theorem eq_of_loc (Φ : GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) →* GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (hc : Continuous Φ)
    (hl : ∀ (w : Pl E) t, Φ (ArithmeticGroupCohomology.localToAdelicGL w t) = ArithmeticGroupCohomology.localToAdelicGL w t) (g : GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : Φ g = g := by
  have hp : ∀ F : Finset (Pl E), ∃ p, Φ p = p ∧
      ∀ v, ArithmeticGroupCohomology.localComponentGL v p = if v ∈ F then ArithmeticGroupCohomology.localComponentGL v g else 1 := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨1, map_one _, fun v => by simp⟩
    | @insert a F ha ih =>
      obtain ⟨p, hp, hpv⟩ := ih
      refine ⟨p * ArithmeticGroupCohomology.localToAdelicGL a (ArithmeticGroupCohomology.localComponentGL a g), by rw [map_mul, hp, hl], fun v => ?_⟩
      by_cases h : v = a
      · subst h; rw [map_mul, hpv, cmp_loc]; simp [ha]
      · rw [map_mul, hpv, cmp_loc_ne h]; simp [h]
  let W : Set (GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := {r | Φ (g * r⁻¹) = g * r⁻¹}
  have hW : IsClosed W := isClosed_eq (hc.comp (continuous_const.mul continuous_inv))
    (continuous_const.mul continuous_inv)
  suffices h1 : (1 : GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) ∈ closure W by
    rw [hW.closure_eq] at h1
    simpa [W] using h1
  rw [mem_closure_iff_nhds]
  intro U hU
  have hi : Topology.IsInducing (fun x : GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) =>
      ((x.val, (x⁻¹).val) : Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) × Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) := by
    refine ⟨?_⟩
    rw [Units.topology_eq_inf, instTopologicalSpaceProd, induced_inf, induced_compose, induced_compose]
    rfl
  rw [hi.nhds_eq_comap, nhds_prod_eq] at hU
  obtain ⟨t, ht, htU⟩ := Filter.mem_comap.1 hU
  obtain ⟨t1, ht1, t2, ht2, hts⟩ := Filter.mem_prod_iff.1 ht
  have hnb : ∀ (X : Fin m → Fin m → AutomorphicRepresentationsGL.FiniteAdeles₄ E), ∀ T0 ∈ 𝓝 X, ∃ T : Finset (Pl E), ∀ Y : Fin m → Fin m → AutomorphicRepresentationsGL.FiniteAdeles₄ E,
      (∀ a b v, v ∈ T → AutomorphicRepresentationsGL.ev v (Y a b) = AutomorphicRepresentationsGL.ev v (X a b)) →
      (∀ a b v, ‖AutomorphicRepresentationsGL.ev v (Y a b) - AutomorphicRepresentationsGL.ev v (X a b)‖ ≤ 1) → Y ∈ T0 := by
    intro X T0 hT0
    rw [nhds_pi, Filter.mem_pi'] at hT0
    obtain ⟨I, t, ht, hsub⟩ := hT0
    choose J s hs hsub2 using fun a => Filter.mem_pi'.1 (nhds_pi (a := X a) ▸ ht a)
    choose T ε hε hTε using fun a b => WeightedShifting.KernelNeighbourhood.exists_nhds (hs a b)
    refine ⟨Finset.univ.biUnion fun a => Finset.univ.biUnion fun b => T a b, fun Y h1 h2 => hsub fun a _ => hsub2 a fun b _ => ?_⟩
    refine hTε a b _ (fun v hv => ?_) (h2 a b)
    rw [h1 a b v (by simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨a, b, hv⟩), sub_self, norm_zero]
    exact (hε a b).le
  obtain ⟨T1, hT1⟩ := hnb _ t1 ht1
  obtain ⟨T2, hT2⟩ := hnb _ t2 ht2
  have hbad : ∀ᶠ v : Pl E in cofinite, ∀ a b, ‖AutomorphicRepresentationsGL.ev v (g.val a b)‖ ≤ 1 ∧ ‖AutomorphicRepresentationsGL.ev v ((g⁻¹).val a b)‖ ≤ 1 := by
    refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
    filter_upwards [(g.val a b).2, ((g⁻¹).val a b).2] with v h1 h2
    exact ⟨(Valued.toNormedField.norm_le_one_iff).2 h1, (Valued.toNormedField.norm_le_one_iff).2 h2⟩
  let F := T1 ∪ T2 ∪ (Filter.eventually_cofinite.1 hbad).toFinset
  obtain ⟨p, hp, hpv⟩ := hp F
  refine ⟨p⁻¹ * g, ?_, ?_⟩
  swap
  · show Φ (g * (p⁻¹ * g)⁻¹) = g * (p⁻¹ * g)⁻¹
    rw [mul_inv_rev, inv_inv, mul_inv_cancel_left, hp]
  have hr : ∀ v, ArithmeticGroupCohomology.localComponentGL v (p⁻¹ * g) = if v ∈ F then 1 else ArithmeticGroupCohomology.localComponentGL v g := by
    intro v
    rw [map_mul, map_inv, hpv]
    split_ifs <;> simp
  have hri : ∀ v, ArithmeticGroupCohomology.localComponentGL v (p⁻¹ * g)⁻¹ = if v ∈ F then 1 else ArithmeticGroupCohomology.localComponentGL v g⁻¹ := by
    intro v
    rw [map_inv, hr, map_inv]
    split_ifs <;> simp
  have hone : ∀ (v : Pl E) a b, AutomorphicRepresentationsGL.ev v ((1 : Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b) = (1 : Matrix (Fin m) (Fin m) (Fv E v)) a b :=
    fun v a b => by simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev v)]
  have key : ∀ (x x' : GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), (∀ v, ArithmeticGroupCohomology.localComponentGL v x' = if v ∈ F then 1 else ArithmeticGroupCohomology.localComponentGL v x) →
      (∀ v, v ∉ F → ∀ a b, ‖AutomorphicRepresentationsGL.ev v (x.val a b)‖ ≤ 1) →
      (∀ a b v, v ∈ F → AutomorphicRepresentationsGL.ev v (x'.val a b) = AutomorphicRepresentationsGL.ev v ((1 : Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b)) ∧
      (∀ a b v, ‖AutomorphicRepresentationsGL.ev v (x'.val a b) - AutomorphicRepresentationsGL.ev v ((1 : Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b)‖ ≤ 1) := by
    intro x x' hx hb
    have e1 : ∀ a b v, v ∈ F → AutomorphicRepresentationsGL.ev v (x'.val a b) = AutomorphicRepresentationsGL.ev v ((1 : Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b) := by
      intro a b v hv
      have := congrArg (fun z : GL (Fin m) (Fv E v) => z.val a b) (hx v)
      rw [if_pos hv] at this
      rw [hone]; exact this
    refine ⟨e1, fun a b v => ?_⟩
    by_cases hv : v ∈ F
    · rw [e1 a b v hv, sub_self, norm_zero]; exact zero_le_one
    · have := congrArg (fun z : GL (Fin m) (Fv E v) => z.val a b) (hx v)
      rw [if_neg hv] at this
      change AutomorphicRepresentationsGL.ev v (x'.val a b) = AutomorphicRepresentationsGL.ev v (x.val a b) at this
      rw [this, hone]
      refine SymplecticTransfer.norm_sub_le_of_le_local (hb v hv a b) ?_
      rw [Matrix.one_apply]; split_ifs <;> simp
  have hnot : ∀ v, v ∉ F → ∀ a b, ‖AutomorphicRepresentationsGL.ev v (g.val a b)‖ ≤ 1 ∧ ‖AutomorphicRepresentationsGL.ev v ((g⁻¹).val a b)‖ ≤ 1 := fun v hv => by
    simp only [F, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_or, not_not] at hv
    exact hv.2
  have k1 := key g (p⁻¹ * g) hr fun v hv a b => (hnot v hv a b).1
  have k2 := key g⁻¹ (p⁻¹ * g)⁻¹ hri fun v hv a b => (hnot v hv a b).2
  refine htU (hts (Set.mk_mem_prod (hT1 _ (fun a b v hv => ?_) (fun a b v => ?_)) (hT2 _ (fun a b v hv => ?_) (fun a b v => ?_))))
  · exact k1.1 a b v (by simp [F, hv])
  · exact k1.2 a b v
  · simpa using k2.1 a b v (by simp [F, hv])
  · simpa using k2.2 a b v

end dense

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}
variable {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}

theorem cG_inj {N n : ℕ} (h : N = n + 1) (R : Type) [CommRing R] : Function.Injective (ArtinGalois.HarmonicCochainModel.cG h R) :=
  Units.map_injective (Matrix.reindexAlgEquiv R R (finCongr h)).injective

theorem fin_eq (hi : IsStandardIdentification j M ι) (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) :
    ArtinGalois.HarmonicCochainModel.cG M.hN _ (adelicFinitePart D (ι x)) = AutomorphicCohomology.eN D.K M.n x.2 := by
  let Φ : GL (Fin (M.n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K) →* GL (Fin (M.n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K) :=
    (((ArtinGalois.HarmonicCochainModel.cG M.hN _).comp (adelicFinitePart D)).comp ι.toMonoidHom).comp
      ((MonoidHom.inr _ _).comp (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.symm.toMonoidHom)
  have hc : Continuous Φ := by
    have c1 : Continuous (ArtinGalois.HarmonicCochainModel.cG M.hN (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K)) := Continuous.units_map _
      (continuous_pi fun a => continuous_pi fun b => Continuous.matrix_elem continuous_id _ _)
    have c2 : Continuous (adelicFinitePart D) := Continuous.units_map _
      (continuous_pi fun a => continuous_pi fun b => continuous_snd.comp (Continuous.matrix_elem continuous_id a b))
    exact c1.comp (c2.comp (hi.cont.1.comp (continuous_const.prodMk (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm.continuous)))
  have hl : ∀ (w : RamanujanSelberg.Pl D.K) t, Φ (ArithmeticGroupCohomology.localToAdelicGL w t) = ArithmeticGroupCohomology.localToAdelicGL w t := by
    intro w t
    obtain ⟨t0, rfl⟩ : ∃ t0, ArtinGalois.HarmonicCochainModel.cG M.hN _ t0 = t :=
      ⟨Units.map (Matrix.reindexAlgEquiv (w.adicCompletion D.K) (w.adicCompletion D.K) (finCongr M.hN)).symm.toMonoidHom t,
        Units.ext ((Matrix.reindexAlgEquiv (w.adicCompletion D.K) (w.adicCompletion D.K) (finCongr M.hN)).apply_symm_apply _)⟩
    obtain ⟨h1, h2⟩ := hi.loc w t0
    refine finiteAdele_GL_ext fun v => ?_
    by_cases h : v = w
    · subst h
      rw [cmp_loc]
      exact Units.ext (congrArg (Matrix.reindexAlgEquiv (v.adicCompletion D.K) (v.adicCompletion D.K) (finCongr M.hN)) h2)
    · rw [cmp_loc_ne h]
      refine Units.ext ((congrArg (Matrix.reindexAlgEquiv (v.adicCompletion D.K) (v.adicCompletion D.K) (finCongr M.hN)) (h1 v h)).trans ?_)
      rw [map_one]; rfl
  have h := eq_of_loc Φ hc hl (UnitaryTraceFormula.e0 D.K (M.n + 1) x.2)
  have hx : ι x = ι (x.1, 1) * ι (1, x.2) := by rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  rw [hx, map_mul, hi.fin1, one_mul]
  refine Eq.trans ?_ h
  show _ = ArtinGalois.HarmonicCochainModel.cG M.hN _ (adelicFinitePart D (ι (1, (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.symm _)))
  erw [MulEquiv.symm_apply_apply]

theorem snd_one (hi : IsStandardIdentification j M ι) {h : RamanujanSelberg.G D.K D.N} (hh : adelicFinitePart D h = 1) : (ι.symm h).2 = 1 := by
  have h1 := fin_eq hi (ι.symm h)
  rw [MulEquiv.apply_symm_apply, hh, map_one] at h1
  exact (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.injective (h1.symm.trans (map_one _).symm)

theorem fst_mk (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) (hx : x.2 = 1) :
    x = (x.1, 1) := Prod.ext rfl hx

theorem lev_mem (hi : IsStandardIdentification j M ι) {U : Subgroup (FiniteAdelicGL₁₁ D)} (hU : IsProd D U Uw) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ U)
    {h : RamanujanSelberg.G D.K D.N} (hh : adelicFinitePart D h = u) (h1 : (ι.symm h).1 = 1) :
    ∃ v : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K, ι.symm h = (1, (v : AutomorphicCohomology.GfN D.K M.n)) ∧ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).χ v = 1 := by
  have he := fin_eq hi (ι.symm h)
  rw [MulEquiv.apply_symm_apply, hh] at he
  have hm : AutomorphicCohomology.eN D.K M.n (ι.symm h).2 ∈ ArithmeticGroupCohomology.prodGL fun w => (Uw w).map (ArtinGalois.HarmonicCochainModel.cG M.hN _) := by
    rw [← he]
    refine (Subgroup.mem_iInf).2 fun w => ?_
    obtain ⟨a, ha, e⟩ := (hU.1 u).1 hu w
    exact Subgroup.mem_comap.2 ⟨a, ha, Units.ext (congrArg (Matrix.reindexAlgEquiv (w.adicCompletion D.K) (w.adicCompletion D.K) (finCongr M.hN)) e)⟩
  have hL : AutomorphicCohomology.pulledBackGeneralLinearLevel M.L = AutomorphicCohomology.pulledBackGeneralLinearLevel (ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodGL fun w => (Uw w).map (ArtinGalois.HarmonicCochainModel.cG M.hN _))) := by
    rw [M.hL]
  rw [hL]
  exact ⟨⟨(ι.symm h).2, hm⟩, Prod.ext h1 rfl, rfl⟩

theorem phi_surj (j : DworkFamily.St.Qb →+* ℂ) (l : AutomorphicRepresentationsGL.CP D.K) : ∃ ι0 : D.K →+* ℂ, Phi D j ι0 ∧ plQ (D := D) ι0 = l := by
  by_cases h : Phi D j l.1.embedding
  · exact ⟨_, h, Subtype.ext (InfinitePlace.mk_embedding _)⟩
  · refine ⟨cj D l.1.embedding, not_not.1 ((ArtinGaloisProofs.CochainHeckeDifferential.phi_xor D j _).not.1 h), Subtype.ext ?_⟩
    show InfinitePlace.mk _ = l.1
    rw [ArtinGaloisProofs.CochainHeckeDifferential.conjEmbedding_eq_conjugate, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]

theorem coord (hi : IsStandardIdentification j M ι) (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (l : AutomorphicRepresentationsGL.CP D.K) :
    ∃ ι0 : D.K →+* ℂ, Phi D j ι0 ∧ plQ (D := D) ι0 = l ∧
      ((g l).val = Matrix.reindexAlgEquiv ℂ ℂ (finCongr M.hN) (twistedInfiniteCoordinate D j ι0 (ι (g, 1))).val ∨
       (g l).val = (Matrix.reindexAlgEquiv ℂ ℂ (finCongr M.hN) (twistedInfiniteCoordinate D j ι0 (ι (g, 1))).val).map (starRingEnd ℂ)) := by
  obtain ⟨ι0, h0, e⟩ := phi_surj (D := D) j l
  obtain ⟨sg, hsg⟩ := hi.inf
  have := congrArg (fun u : GL (Fin (M.n + 1)) ℂ => u.val) (hsg g ι0 h0)
  subst e
  refine ⟨ι0, h0, rfl, ?_⟩
  cases hs : sg ι0
  · right
    rw [hs] at this
    change (Matrix.reindexAlgEquiv ℂ ℂ (finCongr M.hN) (twistedInfiniteCoordinate D j ι0 (ι (g, 1))).val) = (g _).val.map (starRingEnd ℂ) at this
    rw [this]; ext a b; simp
  · left
    rw [hs] at this
    exact this.symm

end ArtinGaloisProofs.CochainSurjectivityFrame
