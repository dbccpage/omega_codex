import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.HomCoordinates
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.IsomorphismInvariance
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.DualSpace
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.Endomorphisms
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
open Matrix ArtinAllFields.Cx Function NumberField Topology
variable {p N : ℕ} [Fact p.Prime]

theorem exists_extend {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z] {j : Y → Z} (o : IsOpenEmbedding j) {O : Set Z} (le : ∀ y, j y ∈ O) :
    ∃ x : Sc p Y → EisensteinKronecker₂.SchwartzSubmodule₂ (ZMod p) (ZMod p) O, (∀ a y, (x a).1 (j y) = a.1 y) ∧ ∀ a, ∀ z ∉ Set.range j, (x a).1 z = 0 := by
  have out (a : Sc p Y) (z) (n : z ∉ j '' tsupport a.1) : extend j a.1 0 z = 0 :=
    by_contra fun k => n (Set.image_mono (subset_tsupport _) (support_extend_zero_subset k))
  refine ⟨fun a => ⟨extend j a.1 0, (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_, .intro (a.2.2.image o.continuous) (out a),
    fun z n => out a z fun ⟨y, _, e⟩ => n (e ▸ le y)⟩, fun _ => o.injective.extend_apply _ _, fun a => extend_apply' a.1 (0 : Z → ZMod p)⟩
  by_cases m : z ∈ j '' tsupport a.1
  · obtain ⟨y, -, rfl⟩ := m
    simpa only [← o.map_nhds_eq, Filter.eventually_map, o.injective.extend_apply] using a.2.1.eventually_eq y
  · filter_upwards [(a.2.2.image o.continuous).isClosed.compl_mem_nhds m] with w n
    rw [out a w n, out a z m]

variable [StableData p] [Stable p] {k : Type} [Field k] [CharP k p] [IsAlgClosed k] [Algebra (ZMod p) k]

theorem spherical_restrict_open {Y Z Γ H : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z] [Group Γ] [Group H] {a : H →* Z ≃ₜ Z} {O st ω L n c}
    (s : (EisensteinKronecker₂.schwartzBarResolution p a O st).Spherical (EisensteinKronecker₂.chr p (k := k) ω) L n fun _ => c) (R : Γ →* H) (one : ∀ g, ω (R g) = 1) (α : HomeomorphismAction Γ Y) {j : Y → Z}
    (o : IsOpenEmbedding j) (le : ∀ y, j y ∈ O) (eqv : ∀ g y, j (α.f g y) = a (R g) (j y)) :
    ∃ x : Sc p Y → EisensteinKronecker₂.SchwartzSubmodule₂ (ZMod p) (ZMod p) O, (∀ a y, (x a).1 (j y) = a.1 y) ∧ (∀ a, ∀ z ∉ Set.range j, (x a).1 z = 0) ∧
      Sp (bar (α.rep p)) 1 (Pic.comap R L) n fun s a => c (s.map R) (x a) := by
  obtain ⟨x, inn, off⟩ := exists_extend (p := p) o le
  have ext {f : Sc p Y} {t : EisensteinKronecker₂.SchwartzSubmodule₂ (ZMod p) (ZMod p) O} (e : ∀ y, t.1 (j y) = Subtype.val f y) (z : ∀ z ∉ Set.range j, t.1 z = 0) : x f - t = 0 :=
    sub_eq_zero.2 (Subtype.ext (funext fun w => (em (w ∈ Set.range j)).elim (by rintro ⟨y, rfl⟩; rw [e, inn]) fun n => by rw [z w n, off f w n]))
  have hom : (α.mn (p := p)).bar.fam.Hom (EisensteinKronecker₂.schwartzBarResolution p a O st) R.toFunctor R fun _ _ => x := by
    refine ⟨R.map_mul, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ f _ g _ => ext (by simp [inn]) fun z n => by simp [off _ z n], fun _ _ _ _ _ f _ => sub_self (x f),
      fun (g : Γ) _ _ f _ => ext (fun y => ?_) fun z n => off _ _ fun ⟨y, e⟩ => n ⟨α.f g y, ?_⟩,
      fun _ _ _ v _ => ext (fun y => congrArg mean (funext fun i => inn (v i) y)) fun z n => mean_eq_zero (v := fun i => (x (v i)).1 z) 0 (off _ z n)⟩
    · rintro _ _ _ _ _ rfl; exact sub_eq_zero.1 (ext (t := 0) (fun _ => rfl) fun _ _ => rfl)
    · exact .trans (by rw [eqv, map_inv, map_inv]; rfl) (inn f (α.f g⁻¹ y))
    · rw [eqv, e]; exact (a (R g)).apply_symm_apply z
  exact ⟨x, inn, off, _, fun _ _ => rfl, (s.pull hom).map (fun _ => id) (fun _ _ _ => rfl)
    (fun (g : Γ) r => show ω (R g) * r = r by rw [one, one_mul]) fun _ _ => rfl⟩

variable {E K G : Type} [Field E] [NumberField E] [IsTotallyComplex E] {Y : ArtinSoluble.Z.K.CMTypeData E p} {χ : Eˣ →* ArtinSoluble.Z.K.Witt p} {φ : ArtinSoluble.Z.K.Witt p →+* k} (q : Kron.IsQuad Y χ)
  (κ : Kron p 1 Y.conn (φ.toMonoidHom.comp χ)) {μ : Set (Af E) → k} (sy : Kron.HasSymbol Y.conn μ fun s => κ.c Unit (s.map (·, 0)))
include q sy

theorem spherical_integ {J : Type} [Fintype J] [DecidableEq J] {n z} (card : Fintype.card J = n + 1)
    (co : (Kron.lin J Y.conn (φ.toMonoidHom.comp χ)).IsCocycle (n + 1) z) (sz : Kron.HasSymbol Y.conn μ z) :
    (EisensteinKronecker₂.schwartzBarResolution p (EisensteinKronecker₂.kronAct Y.conn) (EisensteinKronecker₂.Ω p J Y.conn) EisensteinKronecker₂.mapsTo_Ω).Spherical (EisensteinKronecker₂.chr p (EisensteinKronecker₂.inverseDetCharacter (φ.toMonoidHom.comp χ))) (ratTw p J Y.connᶜ) n
      fun _ s f => integ (BrauerQuotient.absKer z s) fun y => algebraMap _ k (f.1 y) := by
  have di (s) := (EquivariantOperator.isCocycle_absLin co).dist s trivial
  have sc (f : EisensteinKronecker₂.SchwartzSubmodule₂ (ZMod p) (ZMod p) (EisensteinKronecker₂.Ω p J Y.conn)) : Lc.IsSch (Kron.punct Y.conn) fun y => algebraMap _ k (f.1 y) := by
    refine Lc.IsSch.comp ⟨f.2.1, f.2.2.1, fun y n => (not_imp_comm.1 (f.2.2.2 y) n).imp_right (mt fun e => ?_)⟩ _ (map_zero _)
    rw [← Set.inter_eq_left.2 (Set.compl_subset_compl.2 (EisensteinKronecker₂.conn_subset_wild Y)), ← idem_mul, mul_smul, e, smul_zero]
  refine EisensteinKronecker₂.spherical_abs q κ (isTwist _) card sy co sz _ (fun s f g => ?_) fun s f U _ e => ?_
  · simpa using Lc.integ_add (di s) (sc f) (sc g)
  · simpa [e, Set.indicator] using Lc.integ_ite (di s).empty U (1 : k)

theorem isSphKer [NeZero N] [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K] [Group G] [MulSemiringAction G K] [SMulCommClass G E K]
    {X : Side p K} {S : Set (Pl K)} (h : IsGalLev G X S) (B : BrauerQuotient.IsBase X Y.conn (φ.toMonoidHom.comp χ) μ) {e : EqKer N K k G}
    (ker : BrauerQuotient.IsKerOf Y.conn (φ.toMonoidHom.comp χ) μ e) : IsSphKer X S e := by
  obtain ⟨n, b, z, co, sz, rfl⟩ := ker
  have card : Fintype.card ((Fin N × Fin N) × Fin n) = Ch.dimX K N - 1 + 1 := by
    have e := Module.finrank_mul_finrank ℚ E K
    rw [B.rank, Module.finrank_eq_card_basis b, ← InfinitePlace.sum_mult_eq] at e
    have e : n = Fintype.card (InfinitePlace K) := by simpa [IsTotallyComplex.mult_eq, mul_comm] using e
    have := b.index_nonempty
    rw [show Ch.dimX K N = Fintype.card ((Fin N × Fin N) × Fin n) by simp [Ch.dimX, e]; ring, Nat.sub_add_cancel Fintype.card_pos]
  obtain ⟨α, t, hα, ht⟩ := HomCoordinates₂.exists_act N b h B.side
  obtain ⟨x, inn, off, s⟩ := spherical_restrict_open (spherical_integ q κ sy card (card ▸ co) sz) (HomCoordinates₂.res N G b) (HomCoordinates₂.ori_res_eq_one_of_odd_card b h.odd B.one) α
    (j := fun y => EquivariantOperator.matHom Y.conn b y.1) ((EquivariantOperator.matHom Y.conn b).isOpenEmbedding.comp (ArtinAllFields.Cx.Tr.isOpen_invOn h.1.1).isOpenEmbedding_subtypeVal)
    (fun y => HomCoordinates₂.matHom_ne b h B.side y.2) fun g y => (congrArg _ (hα g y)).trans (HomCoordinates₂.matHom_mv b h B.side g y.1)
  have du := ratTw_dual (J := (Fin N × Fin N) × Fin n) q κ X.odd
  let F := (((part Y.conn).comp (GeneralLinearGroup.map (algebraMap E (Af E)))).comp EisensteinKronecker₂.dual).comp (HomCoordinates₂.res N G b)
  have tw : Pic.comap F (adFrame p _ Y.conn).tw = Pic.comap (HomCoordinates₂.res N G b) (ratTw p _ Y.connᶜ) := by
    rw [Pic.comap_comp, Pic.comap_comp, Pic.comap_comp, comap_part, ← du, ratTw]
  have : LocallyCompactSpace (Mat K N N) := inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → Af K))
  have : LocallyCompactSpace (Ab.invs N S) := (ArtinAllFields.Cx.Tr.isOpen_invOn h.1.1).locallyCompactSpace
  replace s := s.pre ((adFrame p _ Y.conn).transport α ((F.comp HomCoordinates₂.dg).comp symFst) F t⁻¹ fun g y =>
    inv_mul_eq_of_eq_mul ((eq_mul_inv_of_mul_eq (ht g y).symm).trans (mul_assoc ..)))
  rw [Pic.comap_comp symFst, Pic.comap_comp HomCoordinates₂.dg, tw, ← Pic.comap_comp HomCoordinates₂.dg,
    comap_ratTw_end (HomCoordinates₂.coM b) ((HomCoordinates₂.res N G b).comp HomCoordinates₂.dg) (fun g => HomCoordinates₂.resGL_mul_galGL_mulVec_coordinates b (g.1, g.1) g.2) du, inv_mul_cancel_comm] at s
  intro A _ _ _ ρ f mn me sc eqv
  let r : A →ₗ[ZMod p] Sc p (Ab.invs N S) := (LinearMap.funLeft _ _ Subtype.val ∘ₗ f).codRestrict _ fun a =>
    ⟨(sc a).1.comp_continuous continuous_subtype_val, .intro (IsInducing.subtypeVal.isCompact_preimage' (K := support (f a))
      ((sc a).2.of_isClosed_subset ((sc a).1 {0}).isClosed_compl (subset_tsupport _)) fun y m => ⟨⟨y, (sc a).3 m⟩, rfl⟩) fun _ => not_not.1⟩
  refine ((s.comap (.id _) mn r (fun v => Subtype.ext (funext fun y => congrFun (me v) y.1)) fun g a => Subtype.ext (funext fun y =>
    .trans (by rw [← hα, α.f_inv]; rfl) (eqv g a (α.f g⁻¹ y).1))).cast (Pic.comap_id _)).congr fun s _ a _ => ?_
  have val (y) : (x (r a)).1 (EquivariantOperator.matHom Y.conn b y) = f a y := by
    by_cases m : y ∈ Ab.invs N S
    · exact inn (r a) ⟨y, m⟩
    · rw [off _ _ fun ⟨w, e⟩ => m ((EquivariantOperator.matHom Y.conn b).injective e ▸ w.2), support_subset_iff'.1 (sc a).3 y m]
  simp only [← Lc.integ_image (EquivariantOperator.matHom (N := N) Y.conn b).surjective, id, val]
  refine Lc.integ_congr ((sc a).comp _ (map_zero _)) fun U t _ => ?_
  let e : Mat K N N ≃ₜ (Fin N × Fin N → Af K) := Homeomorph.piCurry.symm
  simp only [resKer, List.map_map]
  exact congrArg (BrauerQuotient.absKer z _) ((congrArg (Kron.resSet b Y.conn) (e.image_eq_preimage_symm U)).symm.trans
    ((Kron.RestrictionOfScalars.resSet_eq b _ (Kron.RestrictionOfScalars.test_image e t)).trans (Set.image_image ..))).symm

end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
