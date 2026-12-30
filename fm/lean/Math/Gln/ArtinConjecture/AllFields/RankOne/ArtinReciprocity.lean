import Gln.ArtinConjecture.AllFields.RankOne.IdeleTransport
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.IdeleNorms.LocalNormIndexStatement
noncomputable section
open scoped Classical Pointwise Topology
namespace ArtinAllFields.RankOneForms.ArtinReciprocity₂
open NumberField Function WeilDeligneTheory.F
open WeilDeligneTheory (IdeleGroup₄ evI principalIdele₄)
open ArtinAllFieldsProofs.Z (FinitePlaceType FiniteAdeles₆ locNorm)
variable {K K₁ : Type} [Field K] [NumberField K] [Field K₁] [NumberField K₁] [Algebra K K₁] [IsAbelianGalois K K₁]
local instance instCommGroupAlgEquiv : CommGroup (K₁ ≃ₐ[K] K₁) := { (inferInstance : Group (K₁ ≃ₐ[K] K₁)) with mul_comm := IsMulCommutative.is_comm.comm }

structure IsLoc (Q : FinitePlaceType K₁) (w : FinitePlaceType K) (θ : (w.adicCompletion K)ˣ →* (K₁ ≃ₐ[K] K₁)) : Prop where
  ker : ∀ b, θ b = 1 ↔ ∃ x, x ≠ 0 ∧ locNorm K K₁ Q w x = b.1
  ne : ∀ x : (Q.adicCompletion K₁)ˣ, locNorm K K₁ Q w x.1 ≠ 0
  range : θ.range = MulAction.stabilizer _ Q.asIdeal
  unr : Q.asIdeal.inertia (K₁ ≃ₐ[K] K₁) = ⊥ → ∃ φ : K₁ ≃ₐ[K] K₁, (∀ b, θ b = φ ^ od b) ∧ ∀ x : 𝓞 K₁, φ • x - x ^ ArtinAllFieldsProofs.Z.nrm K w ∈ Q.asIdeal

set_option maxHeartbeats 600000 in
open ClassFieldsTheory.B in
theorem isLoc {k L : CharactersWithLocalConditions.Fld} [NumberField k] [NumberField L] {e : K ≃+* k} {e₁ : K₁ ≃+* L} (hc : ∀ x, (e₁ (algebraMap K K₁ x)).1 = (e x).1)
    {χ : CharactersWithLocalConditions.Gal k →* (K₁ ≃ₐ[K] K₁)} (su : Surjective χ) (hχ : ∀ g x, (e₁ (χ g x)).1 = g.1 (e₁ x).1) (ker : ∀ g, χ g = 1 ↔ g.1 ∈ CharactersWithLocalConditions.Gal L) (ab : WeilDeligneTheory.AbG k L)
    {ω} (art : ClassFieldsTheory.IsArt k χ ω) (Q w) (o : ArtinAllFieldsProofs.Z.Over K K₁ Q w) : IsLoc Q w ((ω.comp (up e)).comp (sg w)) := by
  obtain ⟨u, rfl⟩ := (dn_bij e₁).2 Q
  obtain ⟨P, hP, hu⟩ := WeilDeligneTheory.exists_over L u
  obtain ⟨v, hv⟩ : ∃ v : FinitePlaceType k, P.under (𝓞 k) = v.asIdeal := ⟨CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P, rfl⟩
  let j : 𝓞 K₁ →+* CharactersWithLocalConditions.Zb := (algebraMap (𝓞 L) _).comp (RingOfIntegers.mapRingEquiv e₁).toRingHom
  have mem (x) : x ∈ (dn e₁ u).asIdeal ↔ j x ∈ P := SetLike.ext_iff.1 hu.symm (RingOfIntegers.mapRingEquiv e₁ x)
  have eqv (g x) : j (χ g • x) = g.1 • j x := RingOfIntegers.ext (hχ g x)
  obtain rfl : dn e v = w := IsDedekindDomain.HeightOneSpectrum.ext <| .trans (Ideal.ext fun x => by
    rw [Ideal.mem_comap, mem, show j (algebraMap _ _ x) = algebraMap _ _ (RingOfIntegers.mapRingEquiv e x) from RingOfIntegers.ext (hc x)]
    exact SetLike.ext_iff.1 hv.symm (RingOfIntegers.mapRingEquiv e x)) o
  have ov := ClassFieldsTheory.R.mem_plOver_of_under_eq ab.1 hv hu
  obtain ⟨h1, h2⟩ := (ClassFieldsTheory.S.hy ClassFieldsTheory.firstInequality_holds ClassFieldsTheory.heckeFunctionalEquation_holds₃).lg ⟨k, inferInstance, v, P, hP, hv⟩ ⟨L, inferInstance, u, P, hP, hu⟩ ⟨ab.1, rfl⟩ ab _ χ ω ker art
  rw [show (ω.comp (up e)).comp (sg (dn e v)) = (ω.comp (atI v)).comp (lm e v) from MonoidHom.ext fun b => congrArg ω (up_singleIdele e v b)]
  refine ⟨fun b => ?_, fun x => ne_zero_of_map ((lm_norm hc ov o x).trans_ne (Units.ne_zero _)), Subgroup.ext fun σ => ?_, fun un => ?_⟩
  · refine ((h1 (lm e v b)).trans (Set.ext_iff.1 (range_localUnitNorm ov) (lm e v b)).symm).trans ((lm_surj e₁ u).exists.trans (.trans (exists_congr fun x => ?_)
      (Units.exists_iff_ne_zero (p := fun x => locNorm K K₁ (dn e₁ u) (dn e v) x = b.1))))
    rw [Units.ext_iff, ← lm_norm hc ov o]; exact (RingHom.injective _).eq_iff
  · refine ((lm_surj e v).exists.symm.trans (h2 σ)).trans ?_
    have I (g) : χ g ∈ MulAction.stabilizer _ (dn e₁ u).asIdeal ↔ ∀ x, j x ∈ g.1 • P ↔ j x ∈ P := by
      simp only [MulAction.mem_stabilizer_iff, Ideal.ext_iff, Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← χ.map_inv, mem, eqv, Subgroup.coe_inv]
    refine ⟨fun ⟨g, m, q⟩ => q ▸ (I g).2 fun x => SetLike.ext_iff.1 (show g.1 • P = P from m.1) _, fun m => ?_⟩
    obtain ⟨g, rfl⟩ := su σ
    obtain ⟨t, ht, q⟩ := CharactersWithLocalConditions.trans_primes L (g.1 • P) P (Ideal.ext ((RingOfIntegers.mapRingEquiv e₁).surjective.forall.2 ((I g).1 m)))
    obtain ⟨t, rfl⟩ : ∃ s : CharactersWithLocalConditions.Gal k, s.1 = t := ⟨⟨t, IntermediateField.fixingSubgroup_le ab.1 ht⟩, rfl⟩
    rw [smul_smul, ← Subgroup.coe_mul] at q
    have : χ (t * g) = χ g := by rw [χ.map_mul, (ker t).2 ht, one_mul]
    generalize t * g = s at q this
    exact ⟨s, ⟨MulAction.mem_stabilizer_iff.2 q.symm, s.2⟩, this⟩
  obtain ⟨φ, hφ⟩ := open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory in ex_frob k P
  refine ⟨χ ⟨φ, hφ.1⟩, fun b => od_lm_eq_od e v b ▸ art.2 v P hP hv (fun g m => un.le fun x => (mem _).2 ?_) ⟨φ, hφ.1⟩ hφ _, fun x => ?_⟩
  · rw [j.map_sub, eqv]; exact m _
  rw [mem, j.map_sub, j.map_pow, eqv, show ArtinAllFieldsProofs.Z.nrm K (dn e v) = Nat.card (𝓞 k ⧸ v.asIdeal) from Nat.card_congr (Ideal.quotientEquiv (dn e v).asIdeal v.asIdeal
    (RingOfIntegers.mapRingEquiv e) (Ideal.map_comap_of_surjective _ (RingOfIntegers.mapRingEquiv e).surjective _).symm).toEquiv, ← hv]
  exact hφ.2 _

variable (K K₁) in
theorem exists_model : ∃ (k L : CharactersWithLocalConditions.Fld) (e : K ≃+* k) (e₁ : K₁ ≃+* L), ∀ x, (e₁ (algebraMap K K₁ x)).1 = (e x).1 :=
  let i : K₁ →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let j := i.comp (IsScalarTower.toAlgHom ℚ K K₁)
  ⟨j.fieldRange, i.fieldRange, (AlgEquiv.ofInjectiveField j).toRingEquiv, (AlgEquiv.ofInjectiveField i).toRingEquiv, fun _ => rfl⟩

variable (K K₁) in
open ClassFieldsTheory.B in
theorem exists_artin : ∃ θ : (FiniteAdeles₆ K)ˣ →* (K₁ ≃ₐ[K] K₁), IsOpen (θ.ker : Set (FiniteAdeles₆ K)ˣ) ∧ (∀ Q w, ArtinAllFieldsProofs.Z.Over K K₁ Q w → IsLoc Q w (θ.comp (sg w))) ∧
    (IsTotallyComplex K → Surjective θ ∧ (∀ a, θ (Cx.princ a) = 1) ∧ ∀ y, θ y = 1 → ∃ a, ∀ w, θ (sg w (co w (y / Cx.princ a))) = 1) := by
  obtain ⟨k, L, e, e₁, hc⟩ := exists_model K K₁
  have := NumberField.of_ringEquiv _ _ e
  have := NumberField.of_ringEquiv _ _ e₁
  obtain ⟨χ, su, hχ⟩ := exists_res hc
  have ker (g) : χ g = 1 ↔ g.1 ∈ CharactersWithLocalConditions.Gal L := by
    rw [CharactersWithLocalConditions.mem_Gal, Subtype.forall', e₁.surjective.forall, AlgEquiv.ext_iff]; simp [← hχ]
  have ab : WeilDeligneTheory.AbG k L := ⟨le_of hc, inferInstance, Subtype.forall'.2 fun a => Subtype.forall'.2 fun b => (ker (a * b * a⁻¹ * b⁻¹)).1 (by simp)⟩
  have go : CharactersWithLocalConditions.GalOver k L := ⟨ab.1, fun a m b n => by simpa using mul_mem (ab.2.2 a m b (IntermediateField.fixingSubgroup_le ab.1 n)) n⟩
  obtain ⟨ω, art, ng, rg⟩ := ClassFieldsTheory.recip' k L ab _ χ ker
  refine ⟨ω.comp (up e), art.1.1.preimage (f := up e) (continuous_const.prodMk ((Cx.continuous_finiteAdeleEmbeddingMap e.toRingHom).units_map _)), isLoc hc su hχ ker ab art, fun tc => ?_⟩
  have eq {a b : IdeleGroup₄ k} (h : a.2 = b.2) : ω a = ω b := ω.div_mem_ker_iff.1 <| ClassFieldsTheory.R.identityComponent_le_ker_heckeCharacter ClassFieldsTheory.openSub art.1
    ⟨div_eq_one.2 h, fun v => (InfinitePlace.not_isReal_iff_isComplex.2 (tc.isComplex _) (v.2.comap e.toRingHom)).elim⟩
  have pr (a) : (up e (Cx.princ a)).2 = (principalIdele₄ k (Units.mapEquiv e.toMulEquiv a)).2 := Units.ext (Cx.finiteAdeleEmbeddingMap_algebraMap e.toRingHom a.1)
  refine ⟨fun σ => ?_, fun a => (eq (pr a)).trans (art.1.2 _), fun y h => ?_⟩
  · obtain ⟨a, rfl⟩ := rg.ge (su σ)
    exact (up_surj e a.2).imp fun y h => eq (by rw [h])
  replace h : up e y ∈ ClassFieldsTheory.IdeleNormGroup k L := ng.le h
  rw [ClassFieldsTheory.IdeleNormGroup, closure_ideleNorms_eq_range_sup go] at h
  simp only [Subgroup.mem_sup] at h
  obtain ⟨_, ⟨_, ⟨b, rfl⟩, c, m, rfl⟩, _, ⟨a, rfl⟩, h⟩ := h
  obtain ⟨a, rfl⟩ := (Units.mapEquiv e.toMulEquiv).surjective a
  have q : (up e (y / Cx.princ a)).2 = (nI go.1 b).2 := by rw [MonoidHom.map_div, Prod.snd_div, pr, ← h, Prod.snd_mul, Prod.snd_mul, m.1, mul_one, mul_div_cancel_right]
  refine ⟨a, (dn_bij e).2.forall.2 fun v => ng.ge ?_⟩
  rw [up_singleIdele, ← ev_up, show evI v (up e (y / Cx.princ a)) = evI v (nI go.1 b) from congrArg (co v) q, finiteComponent_ideleNormMap, map_prod]
  exact prod_mem fun u m => by rw [← ideleNormMap_localIdele m]; exact ClassFieldsTheory.R.norm_mem_ideleNormGroup (isN _) go _

theorem inputLocIndex : ArtinAllFieldsProofs.Z.B.InputLocIndex := by
  intro K _ _ K₁ _ _ _ _ Q w o
  obtain ⟨θ, -, h, -⟩ := exists_artin K K₁
  have : Q.asIdeal.LiesOver w.asIdeal := ⟨o.symm⟩
  rw [show ArtinAllFieldsProofs.Z.B.locNormGroup K K₁ Q w = (θ.comp (sg w)).ker by simp only [ArtinAllFieldsProofs.Z.B.locNormGroup, ← (h Q w o).ker, ← MonoidHom.mem_ker, SetLike.setOf_mem_eq, Subgroup.closure_eq],
    Subgroup.index_ker, (h Q w o).range, Ideal.card_stabilizer_eq (G := K₁ ≃ₐ[K] K₁) w.asIdeal Q.asIdeal, Ideal.ramificationIdxIn_eq_ramificationIdx _ Q.asIdeal (K₁ ≃ₐ[K] K₁),
    Ideal.inertiaDegIn_eq_inertiaDeg _ Q.asIdeal (K₁ ≃ₐ[K] K₁)]

theorem inputRec : ArtinAllFieldsProofs.Z.B.InputRec := by
  intro K _ _ K₁ _ _ _ _ tc S _ un N hN
  obtain ⟨θ, op, loc, h⟩ := exists_artin K K₁
  obtain ⟨su, pr, ker⟩ := h tc
  have ex (w) : ∃ Q, ArtinAllFieldsProofs.Z.Over K K₁ Q w := by
    obtain ⟨Q, rfl⟩ := Cx.FieldEmbedding.exists_above (algebraMap K K₁) w
    exact ⟨Q, Ideal.ext fun _ => Iff.rfl⟩
  have fr {Q w} (o : ArtinAllFieldsProofs.Z.Over K K₁ Q w) (m : w ∉ S) := (loc Q w o).unr <| Subgroup.eq_bot_of_card_eq _ <| by
    have : Q.asIdeal.LiesOver w.asIdeal := ⟨o.symm⟩
    rw [Ideal.card_inertia_eq_ramificationIdxIn w.asIdeal, Ideal.ramificationIdxIn_eq_ramificationIdx _ Q.asIdeal (K₁ ≃ₐ[K] K₁)]
    exact un Q fun ⟨w', n, e⟩ => m (IsDedekindDomain.HeightOneSpectrum.ext (e.symm.trans o) ▸ n)
  have cl := θ.ker.isClosed_of_isOpen op
  have le : ArtinAllFieldsProofs.Z.clKer K S ≤ θ.ker := by
    refine Subgroup.topologicalClosure_minimal _ (sup_le (by rintro _ ⟨a, rfl⟩; exact pr a) ((Subgroup.closure_le _).2 fun y h => mem_of_local cl fun w => ?_)) cl
    by_cases m : w ∈ S
    · rw [show co w y = 1 from Units.ext ((h w).1 m), map_one]; exact one_mem _
    obtain ⟨φ, e, -⟩ := fr (ex w).choose_spec m
    exact (e _).trans (by rw [(completion_ord_eq_iff (a := co w y) (n := 0)).2 ((h w).2 m), zpow_zero])
  have nm {Q w} (o : ArtinAllFieldsProofs.Z.Over K K₁ Q w) (x b) (e : locNorm K K₁ Q w (Units.val x) = Units.val b) : N (ArtinAllFieldsProofs.Z.cls K₁ _ (sg Q x)) = ArtinAllFieldsProofs.Z.cls K S (sg w b) :=
    ArtinAllFieldsProofs.Z.B.headNormLocal_holds K K₁ S N hN Q w o _ _ (singleIdele_val_of_ne _ _) (by rw [singleIdele_val_same, singleIdele_val_same, e]) (singleIdele_val_of_ne _ _)
  let r := QuotientGroup.lift _ θ le
  have cr : IsClosed (r.ker : Set (ArtinAllFieldsProofs.Z.Gal K S)) := (QuotientGroup.isQuotientMap_mk _).isClosed_preimage.1 cl
  refine ⟨r⁻¹, inv_surjective.comp (QuotientGroup.lift_surjective_of_surjective _ θ su le), fun g => (inv_eq_one (a := r g)).trans
    ⟨fun h => ?_, fun h => Subgroup.topologicalClosure_minimal _ ?_ cr h⟩, fun w m y u Q o x => ?_, fun w Q o y h => ?_⟩
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨a, k⟩ := ker y h
    rw [show (y : ArtinAllFieldsProofs.Z.Gal K S) = QuotientGroup.mk (y / Cx.princ a) from QuotientGroup.eq_iff_div_mem.2
      (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ⟨a, (div_div_cancel y (Cx.princ a)).symm⟩))]
    refine mem_of_local (Z := N.toMonoidHom.range.topologicalClosure.comap (QuotientGroup.mk' _)) (isClosed_closure.preimage QuotientGroup.continuous_mk) fun w => ?_
    obtain ⟨Q, o⟩ := ex w
    obtain ⟨x, ne, e⟩ := ((loc Q w o).ker _).1 (k w)
    exact N.toMonoidHom.range.le_topologicalClosure ⟨_, nm o (.mk0 x ne) _ e⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    refine mem_of_local (y := y) (Z := r.ker.comap (N.toMonoidHom.comp (QuotientGroup.mk' _))) (cr.preimage (N.continuous.comp QuotientGroup.continuous_mk)) fun Q => ?_
    have o : ArtinAllFieldsProofs.Z.Over K K₁ Q (Q.under (𝓞 K)) := rfl
    exact (congrArg r (nm o _ (.mk0 _ ((loc _ _ o).ne (co Q y))) rfl)).trans (((loc _ _ o).ker _).2 ⟨_, (co Q y).ne_zero, rfl⟩)
  · obtain ⟨φ, e, f⟩ := fr o m
    have := e (co w y)
    rw [θ.comp_apply, sg_co_eq_self_of_supported_at u.2, (completion_ord_eq_iff (a := co w y) (n := 1)).2 u.1, zpow_one] at this
    exact ⟨_, by rw [MonoidHom.inv_apply, inv_inv, ← this]; rfl, f x⟩
  have := (loc Q w o).ker (co w y)
  rw [θ.comp_apply, sg_co_eq_self_of_supported_at h] at this
  exact inv_eq_one.trans this

end ArtinAllFields.RankOneForms.ArtinReciprocity₂
