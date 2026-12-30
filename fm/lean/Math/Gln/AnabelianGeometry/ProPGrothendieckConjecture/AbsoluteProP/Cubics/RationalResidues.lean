import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.CubicSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ResidueFieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.Directions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.ValuationsAndInertia.Extension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.TowerMaps.PPowerRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint PreservesValuationSubring₃ valuation_eq_one_iff_mem_and_ne_zero_and_inv_mem residue_eq_iff_valuation_sub_lt_one₃ exists_residue_ringAut_of_preserves exists_fixed_lift_of_fixed_residue)
theorem exists_equiv_of_closed_correspondence {G G₀ Q Q₀ : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group G₀] [TopologicalSpace G₀] [CompactSpace G₀] [Group Q] [TopologicalSpace Q] [T2Space Q] [Group Q₀] [TopologicalSpace Q₀] [T2Space Q₀]
    (H : Subgroup (G × G₀)) (c : IsClosed (H : Set (G × G₀))) {h : G →* Q} {h₀ : G₀ →* Q₀} (c1 : Continuous h) (c2 : Continuous h₀) (s1 : Function.Surjective h) (s2 : Function.Surjective h₀)
    (o1 : ∀ u, ∃ u₀, (u, u₀) ∈ H) (o2 : ∀ u₀, ∃ u, (u, u₀) ∈ H) (k : ∀ x ∈ H, h x.1 = 1 ↔ h₀ x.2 = 1) (k₀ : ∀ u₀, h₀ u₀ = 1 → (1, u₀) ∈ H) : ∃ i : Q ≃ₜ* Q₀, ∀ u u₀, (u, u₀) ∈ H ↔ i (h u) = h₀ u₀ := by
  have := isCompact_iff_compactSpace.1 c.isCompact
  let a : H →* Q := (h.comp (MonoidHom.fst _ _)).comp H.subtype
  let b : H →* Q₀ := (h₀.comp (MonoidHom.snd _ _)).comp H.subtype
  have a1 : Function.Surjective a := s1.forall.2 fun u => let ⟨u₀, m⟩ := o1 u; ⟨⟨_, m⟩, rfl⟩
  have b1 : Function.Surjective b := s2.forall.2 fun u => let ⟨u₀, m⟩ := o2 u; ⟨⟨_, m⟩, rfl⟩
  have a2 : Continuous a := (c1.comp continuous_fst).comp continuous_subtype_val
  have b2 : Continuous b := (c2.comp continuous_snd).comp continuous_subtype_val
  let e : Q ≃* Q₀ := (QuotientGroup.quotientKerEquivOfSurjective a a1).symm.trans ((QuotientGroup.quotientMulEquivOfEq (Subgroup.ext fun x => k x.1 x.2)).trans (QuotientGroup.quotientKerEquivOfSurjective b b1))
  have e1 : ∀ x, e (a x) = b x := fun x => by
    rw [MulEquiv.trans_apply, ((QuotientGroup.quotientKerEquivOfSurjective a a1).symm_apply_eq (x := a x) (y := (x : H ⧸ a.ker))).2 rfl]
    rfl
  refine ⟨⟨e, (a2.isClosedMap.isQuotientMap a2 a1).continuous_iff.2 (b2.congr fun x => (e1 x).symm), (b2.isClosedMap.isQuotientMap b2 b1).continuous_iff.2 (a2.congr fun x => e.eq_symm_apply.2 (e1 x))⟩,
    fun u u₀ => ⟨fun m => e1 ⟨_, m⟩, fun m => ?_⟩⟩
  obtain ⟨v, n⟩ := o1 u
  simpa using mul_mem n (k₀ (v⁻¹ * u₀) (by rw [map_mul, map_inv, inv_mul_eq_one]; exact (e1 ⟨_, n⟩).symm.trans m))
section
variable {K Ω K₀ Ω₀ : Type} [Field K] [Field Ω] [Algebra K Ω] [Field K₀] [Field Ω₀] [Algebra K₀ Ω₀] {t : Ω} {O : ValuationSubring K} {π : K → K₀} {R : ValuationSubring Ω} {r : Ω → Ω₀}
theorem mem_of_gs (g : LiesOverGaussPoint O t R) : t ∈ R := (valuation_eq_one_iff_mem_and_ne_zero_and_inv_mem.1 (by simpa using g.2 0 O.zero_mem)).1
theorem residue_mem_adjoin_residue_of_gs [IsAlgClosed K] (g : LiesOverGaussPoint O t R) (hr : NodalCurveReduction.IsResidueMap₂ R r) (hc : ∀ a ∈ O, r (algebraMap K Ω a) = algebraMap K₀ Ω₀ (π a)) {y : Ω} (m : y ∈ K⟮t⟯) (n : y ∈ R) : r y ∈ K₀⟮r t⟯ := by
  let P : Ω → Prop := fun y => ∃ c w, y = algebraMap K Ω c * w ∧ R.valuation w = 1 ∧ r w ∈ K₀⟮r t⟯
  have u : ∀ w, R.valuation w = 1 → w ∈ R := fun w h => (R.valuation_le_one_iff _).1 h.le
  have p1 : ∀ x y, P x → P y → P (x * y) := by
    rintro _ _ ⟨c, w, rfl, a, b⟩ ⟨c', w', rfl, a', b'⟩
    exact ⟨c * c', w * w', by rw [map_mul]; ring, by rw [map_mul, a, a', one_mul], by rw [hr.mul _ (u _ a) _ (u _ a')]; exact mul_mem b b'⟩
  have p2 : ∀ x, P x → P x⁻¹ := by
    rintro _ ⟨c, w, rfl, a, b⟩
    have a' : R.valuation w⁻¹ = 1 := by rw [map_inv₀, a, inv_one]
    exact ⟨c⁻¹, w⁻¹, by rw [map_inv₀, mul_inv], a', by rw [(CurveFamilyReduction.residue_inv_and_ne_zero hr (u _ a) (u _ a')).1]; exact inv_mem b⟩
  have p3 : ∀ c, P (algebraMap K Ω c) := fun c => ⟨c, 1, (mul_one _).symm, map_one _, hr.one ▸ one_mem _⟩
  have p4 : ∀ c, P (t + algebraMap K Ω c) := fun c => by
    by_cases o : c ∈ O
    · exact ⟨1, t + algebraMap K Ω c, by simp, by simpa using g.2 (-c) (neg_mem o), by rw [hr.add _ (mem_of_gs g) _ ((g.1 c).2 o), hc c o]; exact add_mem (mem_adjoin_simple_self _ _) (_root_.algebraMap_mem _ _)⟩
    have c0 : algebraMap K Ω c ≠ 0 := fun e => o ((g.1 c).1 (e ▸ R.zero_mem))
    have l : R.valuation (t / algebraMap K Ω c) < 1 := by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 c0))]
      exact ((R.valuation_le_one_iff _).2 (mem_of_gs g)).trans_lt (not_le.1 fun e => o ((g.1 c).1 ((R.valuation_le_one_iff _).1 e)))
    have v := R.valuation.map_one_add_of_lt l
    exact ⟨c, 1 + t / algebraMap K Ω c, by field_simp; ring, v, by rw [(residue_eq_iff_valuation_sub_lt_one₃ hr (u _ v) R.one_mem).2 (by simpa only [add_sub_cancel_left] using l), hr.one]; exact one_mem _⟩
  have p5 : ∀ f : K[X], P (aeval t f) := fun f => by
    have := IsAlgClosed.splits f
    induction this using Submonoid.closure_induction with
    | mem x h => rcases h with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> simp [p3, p4]
    | one => simpa using p3 1
    | mul x y _ _ a b => rw [map_mul]; exact p1 _ _ a b
  obtain ⟨f, h, rfl⟩ := (mem_adjoin_simple_iff _ _).1 m
  obtain ⟨c, w, e, a, b⟩ := p1 _ _ (p5 f) (p2 _ (p5 h))
  rw [div_eq_mul_inv, e] at n ⊢
  have o : algebraMap K Ω c ∈ R := by rwa [← R.valuation_le_one_iff, map_mul, a, mul_one, R.valuation_le_one_iff] at n
  rw [hr.mul _ o _ (u _ a), hc c ((g.1 c).1 o)]
  exact mul_mem (_root_.algebraMap_mem _ _) b
theorem gs_comap_of_affine (g : LiesOverGaussPoint O t R) (s : Ω ≃+* Ω) (σ : K → K) {a b : K} (h : ∀ c, s (algebraMap K Ω c) = algebraMap K Ω (σ c)) (o : PreservesValuationSubring₃ σ O) (ha : O.valuation a = 1) (hb : b ∈ O)
    (e : s t = algebraMap K Ω a * t + algebraMap K Ω b) : LiesOverGaussPoint O t (R.comap s.toRingHom) := by
  have m : ∀ z, s.toRingHom z ∈ R ↔ z ∈ R.comap s.toRingHom := fun _ => Iff.rfl
  refine ⟨fun c => (m _).symm.trans (by rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, h, g.1, o]), fun c n => (SurfaceActionWeightCriterion.valuation_map_eq_one_iff m _).1 ?_⟩
  obtain ⟨a0, a1⟩ := not_or.1 (valuation_eq_one_iff_mem_and_ne_zero_and_inv_mem.1 ha).2
  have : s.toRingHom (t - algebraMap K Ω c) = algebraMap K Ω a * (t - algebraMap K Ω (a⁻¹ * (σ c - b))) := by
    rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_sub, h, e, mul_sub, ← map_mul, mul_inv_cancel_left₀ a0, map_sub]
    ring
  rw [this, map_mul, (SurfaceActionWeightCriterion.valuation_map_eq_one_iff g.1 a).2 ha, g.2 _ (mul_mem (not_not.1 a1) (sub_mem ((o c).2 n) hb)), one_mul]
end
theorem rationalResidues_of_proPGroup (pg : NormalClosedSubgroupCover) (g1 : G1) (g2 : G2) (g4 : G4) : FX := by
  intro p _ K Ω _ _ _ _ _ t B hp ne tr al p' _ K₀ Ω₀ _ _ _ _ _ t₀ B₀ hp' ne' tr' al' O π e c c' hπ hB bj bn
  obtain ⟨R, r, g, hr, rt, hc⟩ := g1 p K Ω t B hp ne tr al p' K₀ Ω₀ t₀ B₀ hp' ne' tr' al' O π e c c' hπ hB bj bn
  obtain ⟨u1, u2⟩ := g2 p K Ω t B hp ne tr al p' K₀ Ω₀ t₀ B₀ hp' ne' tr' al' O π e c c' hπ hB bj bn R g
  have hM := g4 p K Ω t B hp ne tr al p' K₀ Ω₀ t₀ B₀ hp' ne' tr' al' O π e c c' hπ hB bj bn R r g hr rt hc
  have nm := (pg p K Ω t B hp ne tr al (pb B) (monic_prod_X_sub_C id B).ne_zero).1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : CharZero Ω₀ := charZero_of_injective_algebraMap (algebraMap K₀ Ω₀).injective
  have := isGalois_of_isAlgClosed_of_charZero K⟮t⟯
  have := isGalois_of_isAlgClosed_of_charZero K₀⟮t₀⟯
  set M := ProPTowerField p t (pb B)
  let E := fixedField (PuncturedLineProPKernel p t (pb B))
  have mE : ∀ z, z ∈ E.toSubfield ↔ z ∈ M := fun z => mem_fixedField_iff _ z
  have : Algebra.IsAlgebraic E.toSubfield Ω := inferInstanceAs (Algebra.IsAlgebraic E Ω)
  have mK : ∀ z ∈ K⟮t⟯, z ∈ M := fun z m s _ => s.commutes ⟨z, m⟩
  have red : ∀ (s : Ω ≃+* Ω) (σ : K → K) a b, (∀ c, s (algebraMap K Ω c) = algebraMap K Ω (σ c)) → PreservesValuationSubring₃ σ O → O.valuation a = 1 → b ∈ O → s t = algebraMap K Ω a * t + algebraMap K Ω b → (∀ z, s z ∈ M ↔ z ∈ M) →
      (∀ z ∈ M, z ∈ R ↔ s z ∈ R) ∧ ∃ s₀ : Ω₀ ≃+* Ω₀, (∀ c ∈ O, s₀ (algebraMap K₀ Ω₀ (π c)) = algebraMap K₀ Ω₀ (π (σ c))) ∧ s₀ t₀ = algebraMap K₀ Ω₀ (π a) * t₀ + algebraMap K₀ Ω₀ (π b) ∧
        ∀ z ∈ M, z ∈ R → s₀ (r z) = r (s z) := fun s σ a b h o ha hb e m => by
    have k := u1 _ (gs_comap_of_affine g s σ h o ha hb e)
    obtain ⟨τ, k1, k2⟩ := Birational₂.liftingStatement_holds Ω E.toSubfield R s (fun z => by rw [mE, mE, m]) fun z n => (k z ((mE z).1 n)).symm
    obtain ⟨s₀, k3⟩ := exists_residue_ringAut_of_preserves hr τ k1
    have k4 : ∀ z ∈ M, z ∈ R → s₀ (r z) = r (s z) := fun z n n' => by rw [k3 z n', k2 z ((mE z).2 n)]
    have a1 := (valuation_eq_one_iff_mem_and_ne_zero_and_inv_mem.1 ha).1
    refine ⟨k, s₀, fun c n => by rw [← hc c n, k4 _ (mK _ (_root_.algebraMap_mem _ c)) ((g.1 c).2 n), h, hc _ ((o c).2 n)], ?_, k4⟩
    rw [← rt, k4 _ (mK _ (mem_adjoin_simple_self _ _)) (mem_of_gs g), e, hr.add _ (mul_mem ((g.1 a).2 a1) (mem_of_gs g)) _ ((g.1 b).2 hb), hr.mul _ ((g.1 a).2 a1) _ (mem_of_gs g), hc a a1, hc b hb]
  have st : ∀ u : Ω ≃ₐ[K⟮t⟯] Ω, ∀ z ∈ M, u z ∈ M := fun u z m s n => u.symm_apply_eq.1 (m _ (nm.conj_mem' s n u))
  have ru := fun u : Ω ≃ₐ[K⟮t⟯] Ω => red u.toRingEquiv id 1 0 (u.restrictScalars K).commutes (fun _ => Iff.rfl) (map_one _) O.zero_mem (by simpa using u.commutes (AdjoinSimple.gen K t))
    fun z => ⟨fun m => u.symm_apply_apply z ▸ st u⁻¹ _ m, st u z⟩
  have sR : ∀ u : Ω ≃ₐ[K⟮t⟯] Ω, ∀ z ∈ M, z ∈ R → u z ∈ R := fun u z m => ((ru u).1 z m).1
  let H : Subgroup ((Ω ≃ₐ[K⟮t⟯] Ω) × (Ω₀ ≃ₐ[K₀⟮t₀⟯] Ω₀)) := ⟨⟨⟨{x | ∀ z ∈ M, z ∈ R → x.2 (r z) = r (x.1 z)}, fun {x y} a b z m n => (congrArg x.2 (b z m n)).trans (a _ (st _ z m) (sR _ z m n))⟩, fun _ _ _ => rfl⟩,
    fun {x} a z m n => x.2.symm_apply_eq.2 ((a _ (st x.1⁻¹ z m) (sR _ z m n)).trans (congrArg r (x.1.apply_symm_apply z))).symm⟩
  have o : ∀ z, IsOpen {f : Ω ≃ₐ[K⟮t⟯] Ω | MulSemiringAction.toRingAut _ Ω f z = z} := isOpen_stabilizer_algEquiv _
  have o₀ : ∀ z, IsOpen {f : Ω₀ ≃ₐ[K₀⟮t₀⟯] Ω₀ | MulSemiringAction.toRingAut _ Ω₀ f z = z} := isOpen_stabilizer_algEquiv _
  have cl : IsClosed (H : Set ((Ω ≃ₐ[K⟮t⟯] Ω) × (Ω₀ ≃ₐ[K₀⟮t₀⟯] Ω₀))) := by
    change IsClosed {x : (Ω ≃ₐ[K⟮t⟯] Ω) × (Ω₀ ≃ₐ[K₀⟮t₀⟯] Ω₀) | ∀ z ∈ M, z ∈ R → x.2 (r z) = r (x.1 z)}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      ⟨((isLocallyConstant_orbit_map₂ o z).comp_continuous continuous_fst).prodMk ((isLocallyConstant_orbit_map₂ o₀ (r z)).comp_continuous continuous_snd) {y | y.2 ≠ r y.1}⟩
  have k₀ : ∀ u₀ : Ω₀ ≃ₐ[K₀⟮t₀⟯] Ω₀, (∀ y ∈ ProPTowerField p t₀ (pb B₀), u₀ y = y) → (1, u₀) ∈ H := fun u₀ h z m n => h _ (hM.le ⟨z, ⟨m, n⟩, rfl⟩)
  have o1 : ∀ u, ∃ u₀, (u, u₀) ∈ H := fun u => by
    obtain ⟨s₀, a, b, c⟩ := (ru u).2
    have : K₀⟮t₀⟯ ≤ (s₀.toRingHom.eqLocusField (RingHom.id _)).toIntermediateField (fun y => by obtain ⟨x, n, rfl⟩ := hπ.sur y; exact a x n) :=
      adjoin_simple_le_iff.2 (show s₀ t₀ = t₀ by simpa [hπ.one, hπ.zero] using b)
    exact ⟨AlgEquiv.ofRingEquiv (f := s₀) fun y => this y.2, c⟩
  refine ⟨fun u u₀ => (u, u₀) ∈ H, fun Q Q₀ _ _ _ _ _ _ h h₀ c1 c2 s1 s2 k1 k2 => exists_equiv_of_closed_correspondence H cl c1 c2 s1 s2 o1 (fun u₀ => ?_) (fun x a => ?_) fun u₀ m => k₀ u₀ ((_root_.mem_fixingSubgroup_iff _).1 (k2.le m)),
    fun s σ a b h o ha hb e m => ?_⟩
  · obtain ⟨x, a, rfl⟩ := HyperbolicCurves.n4_gal (H.map (MonoidHom.snd (Ω ≃ₐ[K⟮t⟯] Ω) (Ω₀ ≃ₐ[K₀⟮t₀⟯] Ω₀))) (by exact (cl.isCompact.image continuous_snd).isClosed) u₀ fun y f => by
      obtain ⟨z, ⟨m, n⟩, rfl⟩ := hM.ge (show y ∈ ProPTowerField p t₀ (pb B₀) from fun s n => f s ⟨_, k₀ s fun y m => m s n, rfl⟩)
      obtain ⟨w, a, b, c⟩ := exists_fixed_lift_of_fixed_residue o hr ⊤ z fun d _ => ⟨sR d z m n, by
        obtain ⟨d₀, c⟩ := o1 d
        exact (c z m n).symm.trans (f d₀ ⟨(d, d₀), c, rfl⟩)⟩
      obtain ⟨w, rfl⟩ := (InfiniteGalois.mem_bot_iff_fixed w).2 fun d => c d trivial
      exact b ▸ u₀.commutes ⟨_, rt ▸ residue_mem_adjoin_residue_of_gs g hr hc w.2 a⟩
    exact ⟨x.1, a⟩
  · rw [← MonoidHom.mem_ker, ← MonoidHom.mem_ker, k1, k2, _root_.mem_fixingSubgroup_iff, _root_.mem_fixingSubgroup_iff, ← hM]
    exact ⟨by rintro f _ ⟨z, ⟨m, n⟩, rfl⟩; exact (a z m n).trans (congrArg r (f z m)),
      fun f => u2 x.1 fun z m n => (residue_eq_iff_valuation_sub_lt_one₃ hr (sR _ z m n) n).1 ((a z m n).symm.trans (f _ ⟨z, ⟨m, n⟩, rfl⟩))⟩
  obtain ⟨k, s₀, a1, a2, a3⟩ := red s σ a b h o ha hb e fun z => by rw [← s.injective.mem_set_image (s := M) (a := z), m]
  refine ⟨s₀, a1, a2, fun u v u₀ v₀ e1 e2 T z n₀ n' => ?_⟩
  obtain ⟨w, n, rfl⟩ := m.ge n₀
  have := (k w n).2 n'
  change v₀ _ = r (v _)
  rw [← a3 w n this, e2, e1, ← a3 _ (st u w n) (sR u w n this)]
  exact congrArg s₀ (T w n this)
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
