import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
open Function Topology Filter IntermediateField OnePoint ProPGrothendieck.SurfaceActionLimitTower.A
variable {k F : Type} [Field k] [Field F] [Algebra k F] (ι : k →+* ℂ)
variable (F) in
def SphereValuedPlaces : Set (F → OnePoint ℂ) := {P | (∀ c, P (algebraMap k F c) = ι c) ∧ (∀ a, P a ∈ (↑) '' Metric.closedBall (0 : ℂ) 1 ∨ P a⁻¹ ∈ (↑) '' Metric.closedBall (0 : ℂ) 1) ∧ ∀ a b (x y : ℂ), P a = x → P b = y → P (a + b) = ↑(x + y) ∧ P (a * b) = ↑(x * y)}
def re (z : OnePoint ℂ) : ℂ := z.elim 0 id
theorem tendsto_finite_part_onePoint {A : Type} {l : Filter A} {f : A → OnePoint ℂ} {x : ℂ} (h : Tendsto f l (𝓝 x)) : Tendsto (re ∘ f) l (𝓝 x) ∧ ∀ᶠ a in l, f a = re (f a) :=
  ⟨(continuousAt_coe.2 continuousAt_id : ContinuousAt re x).tendsto.comp h, (h.eventually_mem (isOpen_range_coe.mem_nhds ⟨x, rfl⟩)).mono fun _ ⟨_, o⟩ => o ▸ rfl⟩
instance : CompactSpace (SphereValuedPlaces F ι) := isCompact_iff_compactSpace.1 (isClosed_iff_forall_filter.2 fun P l _ m n => by
  have e a : Tendsto (· a) l (𝓝 (P a)) := (continuous_apply a).continuousAt.mono_left n
  have c := ((isCompact_closedBall (0 : ℂ) 1).image continuous_coe).isClosed
  replace m : ∀ᶠ Q in l, Q ∈ SphereValuedPlaces F ι := le_principal_iff.1 m
  refine ⟨fun c => tendsto_nhds_unique_of_eventuallyEq (e _) tendsto_const_nhds (m.mono fun Q o => o.1 c), fun a => (frequently_or_distrib.1 (m.mono fun Q o => o.2.1 a).frequently).imp (c.mem_of_frequently_of_tendsto · (e _)) (c.mem_of_frequently_of_tendsto · (e _)), fun a b x y u v => ?_⟩
  obtain ⟨u, u'⟩ := tendsto_finite_part_onePoint (u ▸ e a)
  obtain ⟨v, v'⟩ := tendsto_finite_part_onePoint (v ▸ e b)
  have := (m.and (u'.and v')).mono fun Q o => o.1.2.2 a b _ _ o.2.1 o.2.2
  exact ⟨tendsto_nhds_unique_of_eventuallyEq (e _) (continuous_coe.continuousAt.tendsto.comp (u.add v)) (this.mono fun _ => And.left), tendsto_nhds_unique_of_eventuallyEq (e _) (continuous_coe.continuousAt.tendsto.comp (u.mul v)) (this.mono fun _ => And.right)⟩).isCompact
variable {ι} {t : F}
instance : MulAction (F ≃ₐ[k⟮t⟯] F) (SphereValuedPlaces F ι) where
  smul g P := ⟨P.1 ∘ g.symm, fun c => (congrArg P.1 (g.symm.commutes (algebraMap k _ c))).trans (P.2.1 c), fun a => by simpa using P.2.2.1 (g.symm a), fun a b => by simpa using P.2.2.2 (g.symm a) (g.symm b)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
instance [Algebra.IsAlgebraic k⟮t⟯ F] : ContinuousSMul (F ≃ₐ[k⟮t⟯] F) (SphereValuedPlaces F ι) := ⟨.subtype_mk (continuous_pi fun z => continuous_iff_continuousAt.2 fun u => ((continuous_apply (u.1⁻¹ z)).comp (continuous_subtype_val.comp continuous_snd)).continuousAt.congr
  ((((CurveTowers.e1_gal z).comp_continuous continuous_fst.inv).eventually_eq u).mono fun v o => congrArg v.2.1 o.symm)) _⟩
def em (φ : F →+* ℂ) (h : φ.comp (algebraMap k F) = ι) : SphereValuedPlaces F ι := ⟨fun z => φ z, fun c => congrArg _ (DFunLike.congr_fun h c), fun a => (le_total ‖φ a‖ 1).imp (fun o => ⟨_, by simpa, rfl⟩) fun o => ⟨_, by simpa using inv_le_one_of_one_le₀ o, rfl⟩,
  fun a b x y u v => by simp [← coe_eq_coe.1 u, ← coe_eq_coe.1 v]⟩
theorem exists_valuationSubring_of_sphereValuedPlace (P : SphereValuedPlaces F ι) : ∃ (V : ValuationSubring F) (r : V →+* ℂ), (∀ z : V, P.1 z = r z ∧ (V.valuation z < 1 ↔ r z = 0)) ∧ (∀ c, algebraMap k F c ∈ V) ∧ ∀ z ∉ V, P.1 z = ∞ := by
  obtain ⟨P, c, i, a⟩ := P
  have c' (n : ℤ) : P n = (n : ℂ) := by simpa using c n
  let V : ValuationSubring F := ⟨⟨⟨⟨⟨{z | ∃ x : ℂ, P z = x}, fun ⟨_, u⟩ ⟨_, v⟩ => ⟨_, (a _ _ _ _ u v).2⟩⟩, _, by simpa using c' 1⟩, fun ⟨_, u⟩ ⟨_, v⟩ => ⟨_, (a _ _ _ _ u v).1⟩, _, by simpa using c' 0⟩, fun ⟨_, u⟩ => ⟨_, by simpa using (a _ _ _ _ (c' (-1)) u).2⟩⟩,
    fun z => (i z).imp (.imp fun _ o => o.2.symm) (.imp fun _ o => o.2.symm)⟩
  choose r e using fun z : V => z.2
  let r' : V →+* ℂ := ⟨⟨⟨r, coe_eq_coe.1 ((e 1).symm.trans (by simpa using c' 1))⟩, fun x y => coe_eq_coe.1 ((e _).symm.trans (a _ _ _ _ (e x) (e y)).2)⟩, coe_eq_coe.1 ((e 0).symm.trans (by simpa using c' 0)), fun x y => coe_eq_coe.1 ((e _).symm.trans (a _ _ _ _ (e x) (e y)).1)⟩
  refine ⟨V, r', fun z => ⟨e z, fun o => by_contra fun n => o.ne ?_, fun o => (V.valuation_le_one z).lt_of_ne fun n => (((V.valuation_eq_one_iff z).2 n).map r').ne_zero o⟩, fun x => ⟨_, c x⟩, fun z m => by_contra fun n => m ((ne_infty_iff_exists.1 n).imp fun _ => .symm)⟩
  obtain ⟨m, o⟩ := exists_nat_gt ‖r' z‖⁻¹
  have u : ((m : V) * z).1⁻¹ ∈ V := ((i _).resolve_left fun ⟨x, u, v⟩ => by
    rw [e, coe_eq_coe, show r _ = m * r' z from (r'.map_mul ..).trans (by rw [map_natCast])] at v
    rw [inv_lt_iff_one_lt_mul₀ (norm_pos_iff.2 n)] at o
    exact o.not_ge (by simpa [v] using u)).imp fun _ o => o.2.symm
  refine (V.valuation_eq_one_iff z).1 (isUnit_of_mul_isUnit_right (x := (m : V)) (.of_mul_eq_one ⟨_, u⟩ (Subtype.ext (mul_inv_cancel₀ fun w => ?_))))
  have := congrArg r' (Subtype.ext w : m * z = 0)
  rw [map_mul, map_natCast, map_zero, mul_eq_zero, or_iff_left n, Nat.cast_eq_zero] at this
  exact o.not_ge (by simp [this])
variable [IsAlgClosed k] [Algebra.IsAlgebraic k⟮t⟯ F]
theorem sphereValuedPlace_embedding_or_centred (P : SphereValuedPlaces F ι) : (∃ φ h, P = em φ h) ∨ ∃ V, IsPlaceTrivialOnConstants k V ∧ (∀ z c, P.1 z = ι c ↔ V.valuation (z - algebraMap k F c) < 1) ∧ ∀ z, P.1 z = ∞ ↔ z ∉ V := by
  obtain ⟨V, r, e, c, n⟩ := exists_valuationSubring_of_sphereValuedPlace P
  have rc x : r ⟨_, c x⟩ = ι x := coe_eq_coe.1 ((e _).1.symm.trans (P.2.1 x))
  obtain rfl | o := eq_or_ne V ⊤
  · exact .inl ⟨r.comp ((RingHom.id F).codRestrict _ fun _ => trivial), RingHom.ext rc, Subtype.ext (funext fun z => (e ⟨z, trivial⟩).1)⟩
  have u z (m : z ∈ V) x : P.1 z = ι x ↔ V.valuation (z - algebraMap k F x) < 1 := .trans (by rw [(e ⟨z, m⟩).1, coe_eq_coe, map_sub, rc, sub_eq_zero]) (e (⟨z, m⟩ - ⟨_, c x⟩)).2.symm
  exact .inr ⟨V, place_of_ne_top_of_isAlgClosed o c, fun z x => ⟨fun w => (u z (by_contra fun m => by simp [n z m] at w) x).1 w, fun w => (u z (mem_place_of_valuation_sub_lt_one₃ (place_of_ne_top_of_isAlgClosed o c) w) x).2 w⟩, fun z => ⟨fun w m => by simp [(e ⟨z, m⟩).1] at w, n z⟩⟩
theorem valuation_algEquiv_lt_one_iff₂ (g : F ≃ₐ[k⟮t⟯] F) {V W : ValuationSubring F} (h : ∀ x, g x ∈ W ↔ x ∈ V) (x) : W.valuation (g x) < 1 ↔ V.valuation x < 1 := by
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h, map_eq_zero]
theorem sphereValuedPlace_eq_embedding_of_not_mem_range {P : SphereValuedPlaces F ι} (m : P.1 t ∈ (↑) '' (Set.range ι)ᶜ) : ∃ φ h, P = em φ h := (sphereValuedPlace_embedding_or_centred P).resolve_right fun ⟨V, p, a, b⟩ => by
  obtain ⟨u, n, e⟩ := m
  obtain ⟨c, o⟩ := place_exists_residue t p (x := t) (by_contra fun m => by simp [(b t).2 m] at e)
  exact n ⟨c, coe_eq_coe.1 (e.trans ((a ..).2 o)).symm⟩
variable (tr : Transcendental k t)
include tr
theorem embedding_place_apply_mem_compl_range (φ h) : (em φ h : SphereValuedPlaces F ι).1 t ∈ (↑) '' (Set.range ι)ᶜ := ⟨φ t, fun ⟨c, o⟩ => tr (φ.injective ((DFunLike.congr_fun h c).trans o) ▸ isAlgebraic_algebraMap c), rfl⟩
theorem exists_stabilizer_iff_inertiaOverPoint {P : SphereValuedPlaces F ι} {a} (m : P.1 t = ι a) : ∃ V, ∀ g : F ≃ₐ[k⟮t⟯] F, g • P = P ↔ g ∈ InertiaOverPoint t a V := by
  obtain ⟨φ, h, rfl⟩ | ⟨V, p, u, v⟩ := sphereValuedPlace_embedding_or_centred P
  · obtain ⟨_, n, e⟩ := embedding_place_apply_mem_compl_range tr φ h
    exact (n ⟨a, coe_eq_coe.1 (e.trans m).symm⟩).elim
  refine ⟨V, fun g => ⟨fun o => ⟨p, (u ..).1 m, fun x w => (place_exists_residue t p w).elim fun c q => ?_⟩, fun o => inv_smul_eq_iff.1 ?_ |>.symm⟩⟩
  · simpa using V.valuation.map_sub_lt ((u (g x) c).1 (o ▸ (congrArg P.1 (g.symm_apply_apply x)).trans ((u ..).2 q))) q
  refine Subtype.ext (funext fun x => show P.1 (g x) = _ from (_root_.em (x ∈ V)).elim (fun w => (place_exists_residue t p w).elim fun c q => ((u ..).2 (by simpa using V.valuation.map_add_lt (o.2.2 x w) q)).trans ((u ..).2 q).symm) fun w => ((v _).2 fun n => ?_).trans ((v _).2 w).symm)
  have q : V.valuation x⁻¹ < 1 := V.mem_nonunits_iff.1 (V.mem_nonunits_iff_or.2 (.inr (by simpa)))
  have := V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 (V.valuation.map_add_lt (o.2.2 _ ((V.valuation_le_one_iff _).1 q.le)) q))
  simp only [sub_add_cancel, map_inv₀, inv_inv, n, not_true, or_false, inv_eq_zero, map_eq_zero] at this
  exact w (this ▸ V.zero_mem)
variable [IsAlgClosed F]
theorem sphereValuedPlace_apply_eq_iff_exists_smul (P Q : SphereValuedPlaces F ι) : P.1 t = Q.1 t ↔ ∃ g : F ≃ₐ[k⟮t⟯] F, g • P = Q := by
  refine ⟨fun e => ?_, by rintro ⟨g, rfl⟩; exact congrArg P.1 (algEquiv_apply_eq_of_mem_adjoin g.symm (mem_adjoin_simple_self k t)).symm⟩
  have := ι.charZero
  have := isGalois_adjoin_simple_of_isAlgClosed (k := k) t
  obtain ⟨φ, h, rfl⟩ | ⟨V, p, u, v⟩ := sphereValuedPlace_embedding_or_centred P
  · obtain ⟨ψ, h', rfl⟩ := sphereValuedPlace_eq_embedding_of_not_mem_range (e ▸ embedding_place_apply_mem_compl_range tr φ h)
    let := φ.toAlgebra
    let χ : F →ₐ[k⟮t⟯] ℂ := ⟨ψ, fun z => (adjoin_le_iff (T := (ψ.eqLocusField φ).toIntermediateField fun c => DFunLike.congr_fun (h'.trans h.symm) c)).2 (by rintro _ rfl; exact coe_eq_coe.1 e.symm) z.2⟩
    exact ⟨(χ.restrictNormal' F).symm, Subtype.ext (funext fun z => congrArg _ (χ.restrictNormal_commutes F z))⟩
  obtain ⟨φ, h, rfl⟩ | ⟨W, p', u', v'⟩ := sphereValuedPlace_embedding_or_centred Q
  · obtain ⟨ψ, h', rfl⟩ := sphereValuedPlace_eq_embedding_of_not_mem_range (e ▸ embedding_place_apply_mem_compl_range tr φ h)
    exact (p.1 (top_unique fun z _ => by_contra fun n => by simpa [em] using (v z).2 n)).elim
  obtain ⟨g, o⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := k⟮t⟯) V W ((_root_.em (t ∈ V)).elim (fun m => (place_exists_residue t p m).elim fun c q => place_comap_adjoin_eq_of_same_residue tr p p' q ((u' ..).1 (e ▸ (u ..).2 q))) fun m => SetLike.ext fun z =>
    SetLike.ext_iff.1 (place_comap_adjoin_eq_of_same_residue (t := t⁻¹) (c := 0) (fun n => tr (IsAlgebraic.inv_iff.1 n)) p p' (V.mem_nonunits_iff.1 (V.mem_nonunits_iff_or.2 (.inr (by simpa)))) (W.mem_nonunits_iff.1 (W.mem_nonunits_iff_or.2 (.inr (by simpa using (v' t).1 (e ▸ (v t).2 m))))))
      ⟨z, adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)) z.2⟩)
  refine ⟨g, Subtype.ext (funext (g.surjective.forall.2 fun x => (congrArg P.1 (g.symm_apply_apply x)).trans ((_root_.em (x ∈ V)).elim (fun w => (place_exists_residue t p w).elim fun c q => ((u ..).2 q).trans ((u' ..).2 ?_).symm) fun w => ((v _).2 w).trans ((v' _).2 (mt (o x).1 w)).symm)))⟩
  rwa [← valuation_algEquiv_lt_one_iff₂ g o, map_sub, algEquiv_apply_eq_of_mem_adjoin g (IntermediateField.algebraMap_mem _ c)] at q
theorem surjective_sphereValuedPlace_apply [Countable k] : Surjective fun P : SphereValuedPlaces F ι => P.1 t := by
  have c : Continuous fun P : SphereValuedPlaces F ι => P.1 t := (continuous_apply t).comp continuous_subtype_val
  refine fun b => (isCompact_range c).isClosed.closure_subset_iff.2 ?_ (denseRange_coe.dense_image continuous_coe ((Set.countable_range ι).dense_compl ℝ) b)
  rintro _ ⟨u, n, rfl⟩
  let := ι.toAlgebra
  have tu : Transcendental k u := fun o => n (minpoly.mem_range_of_degree_eq_one k u (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible o.isIntegral)))
  let e := k⟮u⟯.val.comp ((RatFunc.algEquivOfTranscendental t tr).symm.trans (RatFunc.algEquivOfTranscendental u tu)).toAlgHom
  let := e.toRingHom.toAlgebra
  let φ : F →ₐ[k⟮t⟯] ℂ := IsAlgClosed.lift
  exact ⟨em φ (RingHom.ext fun c => (φ.commutes (algebraMap k _ c)).trans (e.commutes c)), congrArg _ ((φ.commutes (AdjoinSimple.gen k t)).trans (show e _ = _ by simp [e]))⟩
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
