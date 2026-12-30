import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.LargeGroupOfPairs.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SmallGroups.AbsoluteGroupNotSmall
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.MatchingValues.Transport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.ClassesWithoutForms

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂ ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves IntermediateField Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem index_ne_zero_of_index_of_relIndex_ne_zero {G : Type} [Group G] {H K : Subgroup G} (a : K.index ≠ 0) (b : H.relIndex K ≠ 0) : H.index ≠ 0 := fun o =>
  mul_ne_zero (by rwa [Subgroup.inf_relIndex_right]) a ((Subgroup.relIndex_mul_index inf_le_right).trans (Nat.eq_zero_of_zero_dvd (o ▸ Subgroup.index_dvd_of_le (inf_le_left (b := K)))))
def normalizedSubgroupProduct {G : Type} [Group G] (U D : Subgroup G) (n : ∀ d ∈ D, ∀ u ∈ U, d * u * d⁻¹ ∈ U) : Subgroup G :=
  ⟨⟨⟨{x | ∃ u ∈ U, u * x ∈ D}, fun ⟨u, a, b⟩ ⟨v, c, d⟩ => ⟨_, mul_mem (n _ b v c) a, by simpa [mul_assoc] using mul_mem b d⟩⟩, 1, one_mem _, by simp⟩,
    fun ⟨u, a, b⟩ => ⟨_, n _ (inv_mem b) _ (inv_mem a), by simpa [mul_assoc] using inv_mem b⟩⟩
theorem exists_zmod_two_hom_normalizedSubgroupProduct {G : Type} [Group G] {U D : Subgroup G} (n) {h : G → ZMod 2} (a : ∀ s ∈ U, ∀ t ∈ U, h (s * t) = h s + h t) (b : ∀ d ∈ D, ∀ u, h (d * u * d⁻¹) = h u) (c : ∀ u ∈ U, u ∈ D → h u = 0) :
    ∃ φ : normalizedSubgroupProduct U D n →* Multiplicative (ZMod 2), ∀ x : normalizedSubgroupProduct U D n, ∀ u ∈ U, u * x ∈ D → φ x = .ofAdd (h u) := by
  choose f f1 f2 using fun x : normalizedSubgroupProduct U D n => x.2
  have k : ∀ x : normalizedSubgroupProduct U D n, ∀ u ∈ U, u * x ∈ D → h (f x) = h u := fun x u i j => by
    rw [← inv_mul_cancel_right (f x) u, a _ (mul_mem (f1 x) (inv_mem i)) u i, c _ (mul_mem (f1 x) (inv_mem i)) (by simpa [mul_assoc] using mul_mem (f2 x) (inv_mem j)), zero_add]
  exact ⟨.mk' (fun x => .ofAdd (h (f x))) fun x y => by
    rw [k _ _ (mul_mem (n _ (f2 x) _ (f1 y)) (f1 x)) (by simpa [mul_assoc] using mul_mem (f2 x) (f2 y)), a _ (n _ (f2 x) _ (f1 y)) _ (f1 x), b _ (f2 x), add_comm, ofAdd_add], fun x u i j => congrArg Multiplicative.ofAdd (k x u i j)⟩
variable {p n : ℕ} [hp : Fact p.Prime]
theorem encard_open_zmod_two_characters_le (tt : CurvesOverTowers.TT) (p2 : p ≠ 2) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (F : G →* padicAbsGaloisGroup p) (c : Continuous F) (o : IsOpen (F.range : Set (padicAbsGaloisGroup p))) (K : Subgroup G) [K.Normal]
    (T : Finset G) (t : ∀ x ∈ T, F x = 1) (g : F.ker ≤ (Subgroup.closure T ⊔ K).topologicalClosure) (P : Subgroup G) (op : IsOpen (P : Set G)) : ∃ B : ℕ, ∀ Q ≤ P, IsOpen (Q : Set G) → F.ker ⊓ P ≤ Q →
    {φ : Q →* Multiplicative (ZMod 2) | IsOpen (φ.ker : Set Q) ∧ K ≤ φ.ker.map Q.subtype}.encard ≤ B := by
  classical
  have : T2Space (padicAbsGaloisGroup p) := krullTopology_t2
  have := P.quotient_finite_of_isOpen op
  have : (P.subgroupOf (Subgroup.closure (T : Set G))).FiniteIndex := ⟨mt Subgroup.index_eq_zero_of_relIndex_eq_zero P.index_ne_zero_of_finite⟩
  obtain ⟨S, s⟩ := (Subgroup.fg_of_index_ne_zero (P.subgroupOf (Subgroup.closure (T : Set G)))).out
  have l : Subgroup.closure (T : Set G) ≤ F.ker := (Subgroup.closure_le _).2 t
  refine ⟨Fintype.card (S → Multiplicative (ZMod 2)) * 4, fun Q q1 q2 q3 => ?_⟩
  let i : P.subgroupOf (Subgroup.closure (T : Set G)) →* Q := ((Subgroup.subtype _).comp (Subgroup.subtype _)).codRestrict Q fun x => q3 ⟨l x.1.2, x.2⟩
  have : CompactSpace Q := isCompact_iff_compactSpace.1 (Q.isClosed_of_isOpen q2).isCompact
  let U : OpenSubgroup (padicAbsGaloisGroup p) := ⟨Q.map F, hs_map F c o Q q2⟩
  have su := F.subgroupMap_surjective Q
  generalize hA : {φ : Q →* Multiplicative (ZMod 2) | IsOpen (φ.ker : Set Q) ∧ K ≤ φ.ker.map Q.subtype} = A
  have k : ∀ v : S → Multiplicative (ZMod 2), (A ∩ {φ | (fun x : S => φ (i x)) = v}).encard ≤ 4 := fun v => by
    rcases (A ∩ {φ | (fun x : S => φ (i x)) = v}).eq_empty_or_nonempty with e | ⟨ψ, a, b⟩
    · simp [e]
    refine le_trans (Set.encard_le_encard fun φ m => ?_) ((Set.encard_image_le (fun χ : U →* _ => χ.comp (F.subgroupMap Q) * ψ) _).trans (tt p p2 U))
    obtain ⟨a1, a2⟩ := hA.ge a
    obtain ⟨m1, m2⟩ := hA.ge m.1
    have le : φ.ker ⊓ ψ.ker ≤ (φ / ψ).ker := fun x h => by simp [show φ x = 1 from h.1, show ψ x = 1 from h.2]
    have w := Subgroup.isOpen_mono le (m1.inter a1)
    have z : (F.subgroupMap Q).ker ≤ (φ / ψ).ker := fun x h => by
      obtain ⟨_, ⟨y, y1, rfl⟩, y2⟩ := mem_closure_iff.1 (g (show x.1 ∈ F.ker from congrArg Subtype.val h)) _ (q2.isOpenMap_subtype_val _ (w.preimage (continuous_const_mul x⁻¹))) ⟨x, by simp, rfl⟩
      obtain ⟨u, u1, r, r1, e⟩ := (Subgroup.mul_normal _ K).le y2
      obtain ⟨r, r2, rfl⟩ := m2 r1
      obtain ⟨r', r3, r4⟩ := a2 r1
      obtain rfl : r' = r := Subtype.ext r4
      have u2 : u ∈ P := q1 ((eq_mul_inv_of_mul_eq e : u = _) ▸ mul_mem y.2 (inv_mem r'.2))
      have : i ⟨⟨u, u1⟩, u2⟩ ∈ (φ / ψ).ker := ((Subgroup.closure_le ((φ / ψ).ker.comap i)).2 fun x h => div_eq_one.2 (congrFun (m.2.trans b.symm) ⟨x, h⟩)) (s.ge trivial)
      have y3 : y ∈ (φ / ψ).ker := (Subtype.ext e : i ⟨⟨u, u1⟩, u2⟩ * r' = y) ▸ mul_mem this (le ⟨r2, r3⟩)
      exact inv_mem_iff.1 ((mul_mem_cancel_right y3).1 y1)
    have e := (F.subgroupMap Q).liftOfRightInverse_comp _ (Function.rightInverse_surjInv su) ⟨φ / ψ, z⟩
    have cs : Continuous (F.subgroupMap Q) := (c.comp continuous_subtype_val).subtype_mk _
    exact ⟨_, (cs.isClosedMap.isQuotientMap cs su).isOpen_preimage.1 (by rw [← Subgroup.coe_comap, MonoidHom.comap_ker, e]; exact w), (congrArg (· * ψ) e).trans (div_mul_cancel φ ψ)⟩
  have : ∀ V : Finset (S → Multiplicative (ZMod 2)), (A ∩ {φ | (fun x : S => φ (i x)) ∈ V}).encard ≤ (V.card * 4 : ℕ) := fun V => by
    induction V using Finset.induction_on with
    | empty => simp
    | insert v V h j =>
      simp only [Finset.mem_insert, Set.setOf_or, Set.inter_union_distrib_left, Finset.card_insert_of_notMem h]
      exact (Set.encard_union_le _ _).trans ((add_le_add (k v) j).trans_eq (by push_cast; ring))
  simpa using this Finset.univ
variable {X : HyperbolicCurve} {Z : ClosedCurveField p} {A : CurveWithCusps Z} {ω ι} (M : tbM n X A ω ι)
include M
theorem range_res_comp_index_ne_zero (p2 : p ≠ 2) (s : Birational₂.IsGaloisOrFiniteTower ℚ_[p] 0 X.L) : (Z.res.comp ι).range.index ≠ 0 := by
  obtain ⟨_, _⟩ := s
  obtain ⟨E, e, s⟩ : ∃ (E : IntermediateField ℚ_[p] (Qb p)) (_ : X.L ≃+* E), E.fixingSubgroup.index ≠ 0 := by
    let e : X.L ≃ₐ[ℚ_[p]] (IsAlgClosed.lift : X.L →ₐ[ℚ_[p]] Qb p).fieldRange := AlgEquiv.ofInjectiveField _
    have := e.toLinearEquiv.finiteDimensional
    have := Subgroup.quotient_finite_of_isOpen _ (fixingSubgroup_isOpen (IsAlgClosed.lift : X.L →ₐ[ℚ_[p]] Qb p).fieldRange)
    exact ⟨_, e.toRingEquiv, Subgroup.index_ne_zero_of_finite⟩
  obtain ⟨k, hk⟩ := exists_ringEquiv_constants_compatible M
  have : IsAlgClosure E (Qb p) := ⟨inferInstance, inferInstance⟩
  obtain ⟨τ, t⟩ : ∃ τ : Qb p ≃+* Qb p, ∀ y a, Z.c a = ω (algebraMap X.L _ y) → τ a = e y := ⟨k.trans (IsAlgClosure.equivOfEquiv X.kb (Qb p) e), fun y a r =>
    (congrArg _ (Subtype.ext (ω.injective ((hk a).trans r)) : k a = algebraMap X.L X.kb y)).trans (IsAlgClosure.equivOfEquiv_algebraMap _ _ e y)⟩
  have cL : ∀ y, ∃ a, Z.c a = ω (algebraMap X.L _ y) := fun y => (M.c _).2 (isAlgebraic_algebraMap y)
  have fx : ∀ g (x : E), τ (Z.res (ι g) (τ.symm x)) = x := fun g x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨a, r⟩ := cL y
    rw [← t y a r, τ.symm_apply_apply, show Z.res (ι g) a = a from Z.c.injective ((c_res_eq_apply_c _ a).trans (by rw [r, M.i]; exact congrArg ω (g.commutes (algebraMap X.L X.F y))))]
  obtain ⟨f, hf⟩ : ∃ f : X.G →* padicAbsGaloisGroup p, ∀ g a, f g (τ a) = τ (Z.res (ι g) a) := ⟨.mk' (fun g => .ofRingEquiv (f := (τ.symm.trans (Z.res (ι g)).toRingEquiv).trans τ) fun y => fx g (algebraMap _ E y))
    fun a b => AlgEquiv.ext fun x => show τ (Z.res (ι (a * b)) _) = τ (Z.res (ι a) (τ.symm (τ _))) by rw [τ.symm_apply_apply, map_mul, map_mul]; rfl,
    fun g a => congrArg (fun y => τ (Z.res (ι g) y)) (τ.symm_apply_apply a)⟩
  have sf : f.range.index ≠ 0 := index_ne_zero_of_index_of_relIndex_ne_zero s fun o => by
    obtain ⟨D, a, b⟩ := openImage_empty_top X.toFd
    have := isAlgebraic_adjoin (K := X.L) (S := ((∅ : Finset X.Ω) : Set X.Ω)) (by simp)
    choose l hl using fun z : D => (M.c z).2 (isIntegral_trans _ (a z z.2).isIntegral).isAlgebraic
    let U := ⨅ z : D, MulAction.stabilizer (padicAbsGaloisGroup p) (τ (l z))
    have := U.quotient_finite_of_isOpen (by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun z => stabilizer_isOpen_of_isIntegral _)
    refine U.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero ((Subgroup.inf_relIndex_right U _).symm.trans (Subgroup.relIndex_eq_zero_of_le_left ?_ o)))
    rintro σ ⟨u, v⟩
    obtain ⟨θ, c⟩ := exists_ringEquiv_extend_of_isAlgClosed (K := Z.Ω) ((τ.trans σ.toRingEquiv).trans τ.symm)
    replace c : ∀ z, θ (Z.c z) = Z.c (τ.symm (σ (τ z))) := c
    obtain ⟨s, -, j⟩ := b (.ofRingEquiv (f := (ω.trans θ).trans ω.symm) fun y => ω.symm_apply_eq.2 ((cL y).elim fun z r => show θ (ω _) = _ by
      rw [← r, c, t y z r, show σ (e y) = e y from v (e y), ← t y z r, τ.symm_apply_apply])) (by simp) fun x m => ω.symm_apply_eq.2 (show θ (ω x) = ω x by
        rw [← show _ = ω x from hl ⟨x, m⟩, c, show σ (τ _) = _ from Subgroup.mem_iInf.1 u ⟨x, m⟩, τ.symm_apply_apply])
    refine ⟨s, AlgEquiv.ext (τ.surjective.forall.2 fun z => (hf s z).trans (τ.eq_symm_apply.1 (Z.c.injective ((c_res_eq_apply_c _ z).trans ?_))))⟩
    obtain ⟨x, r⟩ := ω.surjective (Z.c z)
    exact (congrArg (ι s) r.symm).trans ((M.i s x).trans ((congrArg ω (j x (((M.c x).1 ⟨z, r.symm⟩).tower_top _))).trans ((ω.apply_symm_apply _).trans ((congrArg θ r).trans (c z)))))
  have : T2Space (padicAbsGaloisGroup p) := krullTopology_t2
  have nb : (Z.res.comp ι).range ≠ ⊥ := fun o => by
    have : f.range = ⊥ := eq_bot_iff.2 (by
      rintro _ ⟨g, rfl⟩
      exact AlgEquiv.ext (τ.surjective.forall.2 fun z => by rw [hf, show Z.res (ι g) = 1 from o.le ⟨g, rfl⟩]; rfl))
    exact not_small_bot ((smallGroupProperties_holds p p2).1 ⊤ ⊥ (smallGroupProperties_holds p p2).2.2.1 (by rwa [Subgroup.relIndex_top_right, ← this]))
  have : IsAlgClosed (⊤ : Subfield (Qb p)) := .of_ringEquiv _ _ Subfield.topEquiv.symm
  obtain ⟨σ, h⟩ := et_of t3_holds auxiliary_statement_holds₅ p (Qb p) _ _ M.sn nb (Qb p) ⊤ (τ.toRingHom.comp (Subfield.subtype _)) (by rintro _ ⟨g, rfl⟩; exact ⟨f g, fun x => ⟨⟨_, trivial⟩, rfl, (hf g x).symm⟩⟩)
  have q : ∀ g, f g * σ = σ * Z.res (ι g) := fun g => AlgEquiv.ext fun x => (congrArg (f g) (h ⟨x, trivial⟩)).trans ((hf g x).trans (h ⟨_, trivial⟩).symm)
  rwa [show (Z.res.comp ι).range = f.range.comap (MulAut.conj σ).toMonoidHom from Subgroup.ext fun u => exists_congr fun g => show Z.res (ι g) = u ↔ f g = σ * u * σ⁻¹ by rw [eq_mul_inv_iff_mul_eq, q, mul_right_inj],
    Subgroup.index_comap_of_surjective _ (MulAut.conj σ).surjective]
end ProPGrothendieck.CurvesOverTowers
