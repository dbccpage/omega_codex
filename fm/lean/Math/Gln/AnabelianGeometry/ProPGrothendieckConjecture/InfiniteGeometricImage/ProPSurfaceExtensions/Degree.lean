import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.OpenCentralizer

noncomputable section
namespace ProPGrothendieck.SO.D
open ProPGrothendieck.SO.V ProPGrothendieck.SO.U ProPGrothendieck.SO.C MulAction Multiplicative Subgroup
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
theorem exists_pullback_transfer_eq {G B A : Type} [Group G] [TopologicalSpace G] [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B] [AddCommGroup A] [TopologicalSpace A] (π : G →* B) (c : Continuous π) (s : Function.Surjective π) {O : Subgroup B} [O.FiniteIndex]
    (O' : Subgroup G) [O'.FiniteIndex] (e : O' = O.comap π) (o : IsOpen (O : Set B)) {m : O →* Multiplicative A} (d : Continuous m) : ∃ m' : O' →* Multiplicative A, Continuous m' ∧ (∀ x : O', π x = 1 → m' x = 1) ∧ ∀ g, m'.transfer g = m.transfer (π g) := by
  subst e
  exact ⟨_, d.comp ((c.comp continuous_subtype_val).subtype_mk _), fun x q => (congrArg m (Subtype.ext q)).trans (map_one m), transfer_comp_subgroupComap π c s o d⟩
theorem totallySeparatedSpace_quotient_finite {B : Type} [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B] (K : Subgroup B) [Finite K] : TotallySeparatedSpace (B ⧸ K) := totallySeparatedSpace_iff_exists_isClopen.2 fun x y n => by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  have := profinite_t2Space (B := B)
  obtain ⟨O, o, _, l⟩ := exists_open_normal_subset₂ ((Set.toFinite (K : Set B)).isClosed.isOpen_compl.preimage (continuous_mul_right (x⁻¹ * y))) (by simpa [QuotientGroup.eq] using n)
  have := QuotientGroup.discreteTopology (isOpen_mono (le_sup_left (b := K)) o)
  refine ⟨quotientMapOfLE (le_sup_right (a := O)) ⁻¹' {(x : B ⧸ O ⊔ K)}, (isClopen_discrete _).preimage (continuous_id.quotient_map' _), rfl, fun e => ?_⟩
  obtain ⟨a, m, b, k, e'⟩ := mem_sup_of_normal_left.1 (QuotientGroup.eq.1 (Eq.symm e))
  exact l (inv_mem m) (show a⁻¹ * (x⁻¹ * y) ∈ K by rwa [← show a * b = x⁻¹ * y from e', inv_mul_cancel_left])
set_option maxHeartbeats 400000 in
theorem degreeIsUnit_of_dualOfFormAlongLevels (ci : InfiniteIndexClosedSubgroups) (tr : ProductIsTransfer) (dy : DualOfFormAlongLevels) (mx : MaximalFiniteSubgroups) : DegreeIsUnit := by
  intro p hp B _ _ _ _ pr Y' j c i o n f Y U π α u cπ sπ cα α1 fr O oO
  obtain ⟨r, M, m1, m2⟩ := mx p B pr Y' j c i o n f α cα α1
  obtain ⟨α, σ, cα, e⟩ := exists_continuous_hom_eq_ofAdd_one cα α1
  obtain ⟨σ, rfl⟩ := sπ σ
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have := profinite_t2Space (B := B)
  have := profinite_of_isClosed₃ (isClosed_of_isOpen U u)
  have := profinite_of_isClosed₃ (U := α.ker) (isClosed_singleton.preimage cα)
  obtain ⟨y, y1, y2, y3⟩ := dy p Y U (α.comp π) u (cα.comp cπ) (surjective_of_eq_ofAdd_one (cα.comp cπ) e)
  obtain ⟨I, pa⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  obtain ⟨a, y1⟩ := (isPairingDual_iff pa u y.1.2 _).1 y1
  obtain ⟨b, hb⟩ := exists_monoidHom_eq_form (u_ho pa u σ.2)
  let ζ := AddMonoidHom.toMultiplicative (PadicInt.toZMod (p := p)).toAddMonoidHom
  have cb : Continuous (ζ.comp b) := continuous_padicInt_toZMod₂.comp (((u_ho pa u σ.2).1.comp continuous_subtype_val).congr hb)
  obtain ⟨β, cβ, hβ⟩ := exists_continuous_factor_of_ker_le π cπ sπ _ cb (fr _ cb)
  obtain ⟨F, f1, f2, f3⟩ := exists_open_normal_subset₂ (oO.inter o) ⟨one_mem _, one_mem _⟩
  have fo : IsOpen ((F.subgroupOf α.ker : Subgroup _) : Set α.ker) := f1.preimage continuous_subtype_val
  have := finiteIndex_of_isOpen_subgroup fo
  have := finiteIndex_of_isOpen_subgroup (U := F.comap π) (f1.preimage cπ)
  have := profinite_of_isClosed₃ (isClosed_of_isOpen _ fo)
  let M' : Option (Fin r) → Subgroup B := fun x => x.elim ⊥ M
  have m3 : ∀ x, Finite (M' x) := fun x => x.rec (inferInstanceAs (Finite (⊥ : Subgroup B))) m1
  have := fun x => totallySeparatedSpace_quotient_finite (M' x)
  have : ContinuousSMul B (Σ x, B ⧸ M' x) := ⟨(Homeomorph.sigmaProdDistrib.symm.trans (.prodComm _ _)).comp_continuous_iff'.1 (continuous_sigma fun x => continuous_sigmaMk.comp (continuous_snd.smul continuous_fst))⟩
  have st : ∀ (x : Σ x, B ⧸ M' x) g, g ∈ stabilizer B x ↔ g ∈ stabilizer B x.2 := fun x g => sigma_mk_injective.eq_iff
  have cj : ∀ x (t g : B), g ∈ stabilizer B (t : B ⧸ M' x) → t⁻¹ * g * t ∈ M' x := fun x t g h => mul_assoc _ g t ▸ QuotientGroup.eq.1 (Eq.symm h)
  obtain ⟨γ, δ, cγ, cδ, h⟩ := tr p B pr (Σ x, B ⧸ M' x) F f1 f2 ⟨⟨none, (1 : B)⟩⟩ (fun A a b => by
      obtain ⟨s, s1, s2⟩ := m2 A a b
      refine ⟨⟨some s.1, s.2⟩, fun g m => (st ..).2 (s1 m), ?_⟩
      rintro ⟨_ | x, ⟨t⟩⟩ h
      · exact (b (eq_bot_iff.2 fun g m => by simpa [M', mul_assoc, inv_mul_eq_one] using cj _ t g ((st ..).1 (h m)))).elim
      · rw [← s2 ⟨x, t⟩ fun g m => (st ..).1 (h m)]; rfl) α β _ cα cβ e
    (openCentralizer_h2 c i o ci (α.ker.subtype.comp (Subgroup.subtype _)) (continuous_subtype_val.comp continuous_subtype_val) (Subtype.val_injective.comp Subtype.val_injective) (fun g => (f3 g.2).2) fun q => by
      obtain ⟨k, k0, -, x, w⟩ := exists_pow_mem_of_index_ne_zero (finiteIndex_of_isOpen_subgroup q).1 (π σ)
      exact one_ne_zero (α := ℤ_[p]) (e.symm.trans (multiplicative_padicInt_eq_one_of_pow k0.ne' ((map_pow ..).symm.trans (w ▸ x.1.2))))) fun ⟨x, t⟩ => ⟨0, .const 0, fun g m k _ => by
      obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective t
      have := multiplicative_padicInt_eq_one_of_pow (Nat.card_pos (α := M' x)).ne' ((map_pow (α.comp (M' x).subtype) ⟨_, cj _ t g ((st ..).1 m)⟩ _).symm.trans (by rw [pow_card_eq_one', map_one]))
      simp [show α g = 1 by simpa using this]⟩
  let ρ : (α.comp π).ker →* α.ker := π.subgroupComap α.ker
  have cρ : Continuous ρ := (cπ.comp continuous_subtype_val).subtype_mk _
  let y' : (α.comp π).ker := ⟨_, (α.comp π).normal_ker.conj_mem' _ y.2 σ⟩
  obtain ⟨δ', cd, d1, d2⟩ := exists_pullback_transfer_eq ρ cρ (π.subgroupComap_surjective_of_surjective _ sπ) ((F.comap π).subgroupOf (α.comp π).ker) rfl fo cδ
  obtain ⟨W, z, l, m, w1, w2, w3, w4, w5, w6⟩ := y3 (F.comap π) δ' inferInstance (f1.preimage cπ) cd fun q => by
    have := h (ρ y) (ρ y') (show π (_ * _ * _) = _ * π _ * _ by simp)
    rw [show γ (ρ y') = γ (ρ y) from y2 (MulAut.conj σ.1⁻¹) (γ.comp ρ) y' (hasMultiplier_conj_one _) (fun z => (U.le_normalizer σ⁻¹.2 z).symm) (fun z z' w => by
      rw [show z' = σ⁻¹ * z * σ⁻¹⁻¹ from Subtype.ext w]; simp) (cγ.comp cρ) (by simp [y']), div_self', one_mul, ← d2, q] at this
    have x := congrArg PadicInt.toZMod ((congrArg toAdd e).symm.trans (y1 σ))
    rw [(pa U u).2.1, hb, map_mul, map_neg, show PadicInt.toZMod (b y.1).toAdd = 0 from (hβ y.1).symm.trans this] at x
    simp at x
  have wu := w2.trans (map_subtype_le _)
  have := profinite_of_isClosed₃ (isClosed_of_isOpen W w1)
  obtain ⟨θ, t1, t2⟩ := exists_continuous_lift_of_mem_range c i (π.comp (inclusion wu)) (cπ.comp (continuous_inclusion wu)) fun g => (f3 ((mem_map_iff_mem U.subtype_injective).1 (w2 g.2))).2
  replace w6 := fun v : π.ker => w6 ⟨⟨v, (congrArg α v.2).trans (map_one α)⟩, show π v ∈ F from v.2 ▸ one_mem F⟩
  obtain ⟨μ, n1, n2⟩ := exists_continuous_factor_of_ker_le θ.rangeRestrict (t1.subtype_mk _) θ.rangeRestrict_surjective m w4 fun g q => (w6 ⟨_, (t2 g).symm.trans ((congrArg (j ·.1) q).trans (map_one j))⟩).elim fun w x =>
    (congrArg m (Subtype.ext x.1.symm)).trans (x.2.2.trans (d1 _ (Subtype.ext ((t2 g).symm.trans ((congrArg (j ·.1) q).trans (map_one j))))))
  obtain ⟨L, l1, l2⟩ := exists_padicInt_lift_of_zmod_character₂ (U := θ.range) (by
    convert (MonoidHom.isOpenQuotientMap_of_isQuotientMap (cπ.isClosedMap.isQuotientMap cπ sπ)).isOpenMap _ (w1.preimage continuous_subtype_val) |>.preimage c using 1
    exact Set.ext fun x => ⟨fun ⟨g, q⟩ => ⟨_, g.2, q ▸ (t2 g).symm⟩, fun ⟨g, a, q⟩ => ⟨⟨_, a⟩, i ((t2 _).trans q)⟩⟩) μ n1
  obtain ⟨ν, l3⟩ := exists_monoidHom_eq_form l1
  refine ⟨W, z, l, ν.comp θ.rangeRestrict, w1, w2.trans (map_mono fun g q => (f3 q).1), w3, (l1.1.comp t1).congr fun g => l3 (θ.rangeRestrict g), by_contra fun q => w5 ((n2 z).symm.trans ((l2 _).symm.trans ?_)),
    fun v => (w6 v).imp fun w x => ⟨x.1, x.2.1, (congrArg ν (Subtype.ext (i ((t2 w).trans ((congrArg π (Subtype.ext x.1)).trans (v.2.trans (map_one j).symm)))))).trans (map_one ν)⟩⟩
  rw [l3]; exact PadicInt.ker_toZMod.ge q
end ProPGrothendieck.SO.D
