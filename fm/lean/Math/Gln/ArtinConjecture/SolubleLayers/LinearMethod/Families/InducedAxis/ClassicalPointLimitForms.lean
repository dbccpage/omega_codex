import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.Rationality
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.HeckePolynomials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.InducedLimitForms

noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.Tr
open Filter Topology NumberField Main.LayerFamilies
open ArtinGalois.Fam (SatAt UnrAt Datum Arith WeightDiamondIwasawaAlgebra SrW AbstractLevelHeckeAlgebra EvF IsForm)
open PadicHodge (Qp)
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : ArtinGalois.Fam.Coef J} {𝔊 : ArtinGalois.Fam.Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ} {χ : Arith D}

theorem exists_proP {p : ℕ} [Fact p.Prime] (K : DworkFamily.St.Fld) [NumberField K] {α : Type} (S : QPlace → α → Prop) (z : α → ℂ_[p]) (ex : ∀ᶠ v in Z.almostAll, ∃ a, S v a) :
    ∃ N : OpenSubgroup GQ, ∀ ω, (Z.IsChar K.fixingSubgroup .univ ω ∧ ∀ᶠ v in Z.almostAll, ∀ a, S v a → ∀ g, Z.IsFrob K.fixingSubgroup v g → dist (ω g) (z a) < 1) →
      ∀ g ∈ K.fixingSubgroup, g ∈ N → ‖ω g - 1‖ < 1 := by
  by_contra! no
  obtain ⟨ω₀, c₀, -⟩ := no ⊤
  obtain ⟨O, near, o, one⟩ := eventually_nhds_iff.1
    (Metric.tendsto_nhds.1 (c₀.1.cont.continuousAt ((FrobeniusInertiaGalois₂.isOpen_Gal K).mem_nhds K.fixingSubgroup.one_mem)) 1 one_pos)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o one
  obtain ⟨ω, c, g, hg, n, big⟩ := no N.1
  have := Z.PadicHeckeCharacter.eq_of_frob (K := K) (((IsUltrametricDist.isClopen_ball (0 : ℂ_[p]) 1).continuous_indicator (continuous_const (y := (1 : ℂ_[p]))))
    |>.comp_continuousOn (c.1.cont.sub c₀.1.cont)) (continuousOn_const (c := 1)) (by
      filter_upwards [ex, c.2, c₀.2] with v ⟨a, s⟩ h k f fr
      refine Set.indicator_of_mem (mem_ball_zero_iff.2 ((dist_eq_norm (ω f) (ω₀ f)).symm.trans_lt ?_)) _
      exact (dist_triangle_max _ (z a) _).trans_lt (max_lt (h a s f fr) ((dist_comm _ _).trans_lt (k a s f fr)))) g hg
  have := (dist_eq_norm (ω g) (ω₀ g)).trans_lt (mem_ball_zero_iff.1 (Set.mem_of_indicator_ne_zero (this.trans_ne one_ne_zero)))
  rw [← c₀.1.one, ← dist_eq_norm] at big
  exact big.not_gt ((dist_triangle_max _ _ _).trans_lt (max_lt this (near g (hN n))))

theorem toPt {p : ℕ} [Fact p.Prime] {B : Z.Base p} {L A} [CommRing A] (X : Z.Family B L A) {x} (hx : x ∈ X.pts) {C : Coef p} (m : ∀ a, x a ∈ C.WW)
    (P : Coef p → Prop) (h : P C) : haveI := X.isLocalRing; ∃ y : Pt p A, y.x = x ∧ P y.C :=
  have := X.isLocalRing
  have : IsLocalHom (x.codRestrict C.WW m) := ⟨fun a u => of_not_not fun n =>
    (X.norm_lt x hx a n).not_ge (norm_one.ge.trans (C.ultralimitRing_dvd_iff.1 (u.dvd (a := 1))))⟩
  ⟨⟨C, x.codRestrict C.WW m⟩, rfl, h⟩

theorem finite_S0 (D : Datum J) : {w | D.LiesAbovePlaceSet₂ D.S0 w}.Finite :=
  (D.S0.finite_toSet.biUnion fun v _ => Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot (S := 𝓞 D.K) v.ne_bot)).subset
    fun _ ⟨_, m, _, _, a, b⟩ => Set.mem_biUnion m (Ideal.dvd_iff_le.2 (Ideal.map_le_iff_le_comap.2 (by rw [← a, ← b]; exact fun _ => id)))

theorem toral_mono {π : Z.Form} (is : π.IsUnitaryFormOf φ) {u v} (e : pl D.K u = pl _ v) {a b} (d : a ∣ b) (h : ToralAt π u a) : ToralAt π v b := by
  have h' := Eq.subst (motive := fun x => ∃ V, π.IsPar x V ∧ V.N = 0 ∧ (∀ w, (V.ρ w).IsDiag) ∧ ∀ w, LocalCorrespondence.LF.deg w = 0 → V.ρ w ^ a = 1)
    (((Pol.rank_eq_and_isCuspForm_and_place_eq_iff is).2.2 u v).2 e) h
  replace h : ToralAt π v a := h'
  obtain ⟨V, p, n, dg, o⟩ := h
  obtain ⟨k, rfl⟩ := d
  exact ⟨V, p, n, dg, fun w h => by rw [pow_mul, o w h, one_pow]⟩

theorem roots_unr {x n} {V : LocalCorrespondence.WD x n} (u : V.Unr) : ∃ a, ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = a :=
  (Z.Form.FC.exists_frob x).elim fun Ψ h => ⟨(V.ρ Ψ).charpoly.roots, fun Φ k => by
    rw [← mul_inv_cancel_left Ψ Φ, map_mul, exp_unr u (Ψ⁻¹ * Φ) (show -LocalCorrespondence.LF.deg Ψ + LocalCorrespondence.LF.deg Φ = 0 by omega), mul_one]⟩

theorem p_eq (J : ArtinGalois.Fam.Base) : J.p = 2 * J.b + 1 := by cases J; simp only; omega

theorem unrAt_of (hM : AuxiliaryFamilyStatements) {π : Z.Form} (is : π.IsUnitaryFormOf φ) (h : ∀ v : QPlace, v.char = J.p → π.Unr v) (w : RamanujanSelberg.Pl D.K) (m : ↑J.p ∈ w.asIdeal) : UnrAt w φ := by
  obtain ⟨v, rfl⟩ := place_surjective₃ w
  obtain ⟨V, ⟨ar, ε, r, σ, L, loc, iso⟩, u⟩ := h v (QPlace.char_eq_of_mem J.fp.out (natCast_mem_place_iff.1 m))
  obtain ⟨pos, cu, _, sp, _, _, rfl⟩ := is
  obtain ⟨a, e⟩ : ∃ a, ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = a := roots_unr u
  exact ⟨a, (((hM.ins.smo _ _ φ pos ⟨cu, sp⟩).1 ar ε r L _).2.2 V a ⟨σ, ⟨sp, loc⟩, iso⟩).2 ⟨u, e⟩⟩

theorem classicalPoint_limitForm (hF : Main.FamilyTheorems) (hM : AuxiliaryFamilyStatements) (inf : Arch) {B : Base J.p} {K : LimitField J.p} (hB : B.toZ.Fits)
    (hK : ∀ g, g ∈ K ↔ toAbsoluteGalois J.p g ∈ D.K.fixingSubgroup) [ov : B.Over K.toSubgroup] {X : Z.Family B.toZ K 𝓕.HeckeRingScalarExtension} (hX : X.IsClassicalPointFamily 𝓕)
    (unr : ∀ w : RamanujanSelberg.Pl D.K, ↑J.p ∈ w.asIdeal → ¬ D.LiesAbovePlaceSet₂ D.P w → UnrAt w φ) {y} (hy : y ∈ X.pts) (e : ℕ)
    (tame : ∀ v : QPlace, v.char ≠ J.p → Place.ofQ J.p v ∈ X.S₀ → ∀ᶠ m in NatHyperfilter, ToralAt (X.π y m) v (J.p ^ e)) :
    haveI := X.isLocalRing; ∃ z : Pt J.p 𝓕.HeckeRingScalarExtension, z.x = y ∧ IsLim B ⟨J.b, J.κ⟩ K (X.π y) X.S₀ z.C := by
  obtain ⟨χ, x, Fs, ext, ap, is⟩ := hX.forms y hy
  obtain ⟨C, mx, my⟩ := pt_coef hF hM ap.1 ext
  refine toPt X hy my (IsLim B ⟨J.b, J.κ⟩ K (X.π y) X.S₀) ?_
  have fld := X.field y hy
  have un := X.unr y hy
  have lv := X.level
  have off := fun v : ℕ → QPlace => (hX.level v (fun m => pl _ (v m)) fun _ => rfl).1.1
  generalize X.π y = π at is fld un tame ⊢
  generalize X.S₀ = S at un tame lv off ⊢
  clear my ext hy hX X y
  have sp := is.mono fun _ a => (euler_sat hM a).2.1
  obtain ⟨f, hf, l⟩ := ap.2.1
  have rat := appr_coef hF hM ap.1 mx sp hf l
  obtain ⟨H, Cx, rfl, h, -⟩ := hF.up.spec J D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨⟨-, -, -, -, _, pt, -, -, -, d⟩, -⟩ := (hM.fake J D c H Cx 𝓕.can h).2 φ 𝓕
  replace d := d χ (x.comp (algebraMap 𝓕.A _)) Fs ap.1 ⟨ap.2.1, sp.and ap.2.2⟩
  refine ⟨fld, ?_, lv, un, fun v nm => ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, ex, uq, -⟩ := hM.weights J D c
    obtain ⟨χ', a, b, m, -⟩ := ex χ.μ χ.δ ap.1.2.1 χ.fδ
    rw [uq _ _ a b] at m
    filter_upwards [is, hf] with n is hf
    have up : ∀ g ∈ (π n).G, ∃ x ∈ K, toAbsoluteGalois J.p x = g := fun g h =>
      ⟨ofAbsGaloisRat J.p g, (hK _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact (euler_sat hM is).1.le h), toAbsGaloisRat_ofAbsGaloisRat ..⟩
    refine ⟨fun g h => ?_, fun g h => ?_, (Pol.rank_eq_and_isCuspForm_and_place_eq_iff is).1.trans (p_eq J), wt_eq inf m hf.1.2.2.1 is ▸ weights_eq⟩ <;> obtain ⟨x, k, rfl⟩ := up g h
    exacts [ov.le_E k, ov.le_E₀ k]
  · filter_upwards [is, hf, rat, off v nm, (Ultrafilter.eventually_not (f := NatHyperfilter) (p := fun m => (v m).char = J.p)).2 fun e =>
      nm (lv.pPlaces_subset ((Place.char_ofSeq v).trans (Germ.coe_eq.2 e)))] with n is hf rat off np using form_rat hM hB is hf.1 hf.2 rat np off
  · obtain ⟨k, le, ex⟩ := ((eventually_ge_atTop e).and (exp_form hM ap.1.2.1)).exists
    have : ∀ᶠ m in NatHyperfilter, ∀ w ∈ {w | D.LiesAbovePlaceSet₂ D.S0 w}, ↑J.p ∉ w.asIdeal → ∀ v, w = pl _ v → ToralAt (π m) v (J.p ^ k) :=
      (finite_S0 D).eventually_all.2 fun w ⟨z, s, o⟩ => eventually_imp_distrib_left.2 fun np => by
        obtain ⟨u, rfl⟩ := place_surjective₃ w
        filter_upwards [is, tame u (fun e => np (natCast_mem_place_iff.2 ((u.natCast_mem_iff _).2 e.dvd)))
          (of_not_not fun nm => (Eventually.exists (off (fun _ => u) nm)).elim fun _ k => k ⟨z, .inl s, o⟩)] with m is t v e
        exact toral_mono is e (pow_dvd_pow _ le) t
    use k
    filter_upwards [this, is, hf, sp, d] with n t is hf sp d v
    by_contra no
    exact no (Like.toral ⟨_, is, .of_forall fun _ _ => .rfl⟩ sp (d.2.2 _) (ex n _ _ hf.1 sp fun s nP =>
      (d.2.1 _ s).2 (unr _ (of_not_not fun np => no (t _ (s.imp fun _ s => ⟨s.1.1, s.2⟩) np v rfl)) nP)))
  · obtain ⟨old, f₀, hf₀, -⟩ := pt.1
    obtain ⟨N, hN⟩ := exists_proP D.K (fun v => SatAt (pl _ v) φ) (fun a => algebraMap (Qp J.p) ℂ_[J.p] (J.iC.symm (a.esymm D.N)))
      ((ae_off D 0).mono fun v off => (old.1.2.2.2.1 _ off).2.elim fun ψ ⟨m, ne, a, s⟩ => ⟨a, ψ, m, ne, s⟩)
    use N
    filter_upwards [is, hf, hf₀, d] with n is hf hf₀ d ω cc g hg
    exact hN ω (form_cc hM hB is hf.1 hf.2 hf₀.2 (d.1 _ _ hf.2 hf₀.2) cc) g ((euler_sat hM is).1.le hg)

end ArtinSoluble.L.Fam.Tr
