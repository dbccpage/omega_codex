import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Family
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Crystalline
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.PolarisedDeterminants
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
noncomputable section
namespace ArtinSoluble.Main.CrystallineBoundaryPoints
open R.Construct (mem_sup samePl_iff quadChar quadChar_eq_one)
open FrobeniusInertiaGalois₂ (Gal)
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGalois.Fam (Lies Germ ToGerm)
open PadicHodge (Qp)
open Lines (inK)
open IsLocalRing Matrix TensorProduct
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : Z.Base B.p} (M : G.Model Bz)
  {A : Type} [CommRing A] [Algebra (Qp B.p) A] {τ : GQ}

variable (Bz) in
def IsCrystallineAt {K : Subgroup (𝔾 B.p)} (r : MatRep K (ZMod B.p) A) (τ : GQ) : Prop :=
  P.IsCrys (K.comap (Bz.dec τ).toMonoidHom) (P.ofMatrix fun s => r (inK _ (Bz.dec τ s)))

structure IsJet (a : A →ₐ[Qp B.p] Qp B.p) (f : M.Y.𝕋 →+* A) : Prop where
  lin : ∀ o, f (ofO M o) = algebraMap _ _ (toQ M o)
  res : ∀ t, a (f t) = toQ M (M.Y.origin t)

def JetCrys (τ : GQ) : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra (Qp B.p) A] [Module.Finite (Qp B.p) A] a (f : M.Y.𝕋 →+* A),
  IsJet M a f → ∀ ρ, R.IsRho M.Y ρ → ∀ r : MatRep M.S.GK (ZMod B.p) A, (∀ g, (r g).trace = f (ρ.trace g)) → IsCrystallineAt Bz r τ

theorem exists_off {w : Place B.p} (hw : w ∉ M.S.pR) : ∃ v u, Place.ofSeq B.p v ∈ w.prime M.S.K ∧ Place.ofSeq B.p v ∉ M.S.pR ∧
    (∀ n, Lies (v n).ideal (u n)) ∧ ArtinGalois.Fam.Off G.D u := by
  obtain ⟨v, g, hg, e⟩ := Z.exists_ofSeq_mem_prime M.S.K w
  have nm : Place.ofSeq B.p v ∉ M.S.pR := by rwa [← e, M.S.isGoodModulus_basePlaces.stable.smul_mem_iff hg]
  refine ⟨v, fun n => FrobeniusInertiaGalois₂.placeUnder₆ G.D.K (v n).ideal, ⟨g, hg, e⟩, nm, fun n => ⟨(v n).isMaximal, rfl⟩, ?_⟩
  have h1 : ∀ᶠ n in NatHyperfilter, (v n).char ≠ B.p := Ultrafilter.eventually_not.2 fun h => nm (.inl ((Place.char_ofSeq _).trans (Filter.Germ.coe_eq.2 h)))
  have h2 : ∀ᶠ n in NatHyperfilter, ∀ i, ¬ Lies (v n).ideal (G.D.q i n) :=
    Filter.eventually_all.2 fun i => Ultrafilter.eventually_not.2 fun h => nm (.inr ((M.fits.R v).2 ⟨i, h⟩))
  refine (h1.and h2).mono fun n ⟨h1, h2⟩ ⟨z, hz, P, hP, a, b⟩ => ?_
  have k := (Eq.symm (samePl_mono G.D.hFK hP (v n).isMaximal a)).trans b
  rcases hz with hz | hz
  · exact h1 (QPlace.char_eq_of_mem B.fp.out ((FrobeniusInertiaGalois₂.nat_mem_under G.D.F _ _).1 (k.ge ((G.seed.2.1 z).1 hz))))
  · rw [ArtinGalois.Fam.Datum.AuxiliaryPlaceSet₂] at hz
    split_ifs at hz
    · exact hz
    · obtain ⟨i, rfl⟩ := hz; exact h2 i ⟨(v n).isMaximal, k⟩

theorem good_of_good {p : ℕ} [Fact p.Prime] {K K' : Subgroup (𝔾 p)} (e : K' = K) {c c' : 𝔾 p} (h : c⁻¹ * c' ∈ K) {S} {g}
    (hg : ∃ h : g ∈ K, toTor K c S ⟨g, h⟩ ≠ 1) : ∃ h : g ∈ K', toTor K' c' S ⟨g, h⟩ ≠ 1 := by
  subst e
  refine ⟨hg.1, fun k => hg.2 (toTor_eq_one.2 fun a ha => toTor_eq_one.1 k a ⟨ha.continuous, ha.map_mul, ha.unram, fun x y e => ?_⟩)⟩
  have := ha.map_mul (⟨_, h⟩ * x * ⟨_, h⟩⁻¹) ⟨_, h⟩
  rw [inv_mul_cancel_right, ha.map_mul] at this
  rw [ha.conj (⟨_, h⟩ * x * ⟨_, h⟩⁻¹) y (by simp [e, mul_assoc])]
  linear_combination this

theorem c_facts : toAbsoluteGalois B.p M.S.c ∈ Gal G.D.F ∧ quadChar (-(Δ.d2.q1 : ℚ)) (toAbsoluteGalois B.p M.S.c) = -1 ∧ R.Construct.epsBar B.p (toAbsoluteGalois B.p M.S.c) = -1 :=
  ⟨(M.fits.F _).1 M.S.c_mem_F, (Int.units_eq_one_or _).resolve_left fun e =>
    M.S.c_notMem_E ((M.fits.E _).2 (by rw [Δ.base.2.2.2.2]; exact quadChar_eq_one.1 e)),
    Units.ext (show PadicInt.toZMod (eps B.p M.S.c : ℤ_[B.p]) = _ by simp)⟩

variable {M} [IsLocalRing A] {a : A →ₐ[Qp B.p] Qp B.p} {f : M.Y.𝕋 →+* A} {ρ : Det M.S.GK (ZMod B.p) M.Y.𝕋}

theorem IsJet.isUnit (h : IsJet M a f) {t} (n : M.Y.origin t ≠ 0) : IsUnit (f t) :=
  have := IsLocalHom.of_surjective a.toRingHom fun x => ⟨_, a.commutes x⟩
  isUnit_of_map_unit a.toRingHom _ ((h.res t).trans_ne ((map_ne_zero_iff _ (toQ_injective M)).2 n)).isUnit

theorem IsJet.irred (h : IsJet M a f) {U} (i : ρ.IrreducibleAt U (RingHom.ker M.Y.origin)) : (ρ.map f).IrreducibleAt U (maximalIdeal A) :=
  Det.irreducibleAt_map.2 (i.mono le_rfl fun _ k => by_contra fun n => k (h.isUnit n))

theorem jetCrys_of_statement (hR : M.Reciprocity) {H : BoundaryDataConstruction.Hyp Δ.d10 M.S Bz τ} {r} {hr : BoundaryDataConstruction.IsReg Δ.d10 r} {fin n b} {Z : D.Fam (H.fields hr)}
    (e : Z.toRings = rings M H hr fin (n := n) b) (hZ : ∀ ρ, R.IsRho Z.toFamily ρ → ρ.map (algebraMap _ _) = .of Z.ρ) (st : D.Statement Z) :
    JetCrys M τ := fun A _ _ _ _ a f j ρ hρ s hs => by
  have key : ∀ Y : D.Rings (H.fields hr), Z.toRings = Y → ∀ f : Y.𝕋 →+* A, (∀ o : Y.O, f (algebraMap _ _ o) = algebraMap (Qp B.p) A (algebraMap _ _ o)) →
      (∀ t, a (f t) = algebraMap _ _ (Y.origin t)) → (∀ t, Y.origin t ≠ 0 → IsUnit (f t)) → ∀ ρ, R.IsRho Y.toFamily ρ →
      ∃ s : MatRep M.S.GK (ZMod B.p) A, ρ.map f = .of s ∧ IsCrystallineAt Bz s τ := by
    rintro _ rfl f h1 h2 h3 ρ hρ
    have ex : Z.Extends f := fun m => (Submonoid.closure_le (S := (IsUnit.submonoid A).comap f)).2 (fun t h => h3 t h.1) m.2
    refine ⟨Z.ρ.map (IsLocalization.lift ex), ?_, ?_⟩
    · have := congrArg (Det.map · (IsLocalization.lift (S := Z.Loc) ex)) (hZ ρ hρ)
      simp only [Det.map_map, Det.map_of] at this
      exact (congrArg ρ.map (IsLocalization.lift_comp (S := Z.Loc) ex)).symm.trans this
    have c := st ⟨A, a, f, h1, h2⟩
    have k : ∀ (K : Subgroup (𝔾 B.p)) (le : K ≤ M.S.K.toSubgroup), K = M.S.K.toSubgroup → ∀ s : MatRep M.S.GK (ZMod B.p) A,
        P.IsCrys (K.comap ((MulAut.conj (1 : 𝔾 B.p)).toMonoidHom.comp (Bz.dec τ).toMonoidHom))
          (P.ofMatrix fun x => s.res le (inK K (1 * Bz.dec τ x * 1⁻¹))) → IsCrystallineAt Bz s τ := by
      rintro _ _ rfl s h
      simp only [one_mul, inv_one, mul_one, _root_.map_one] at h
      exact h
    rw [D.Fam.rep, dif_pos ex] at c
    exact k _ (H.fields hr).low.le (le_antisymm inf_le_left fun _ h => ⟨h, M.S.K_le_F h⟩) _ c
  obtain ⟨t, ht, c⟩ := key _ e f j.lin j.res (fun _ => j.isUnit) ρ hρ
  obtain ⟨X, u, k⟩ := ((Det.irreducible_iff.2 (j.irred (hR.r01.e ρ hρ).irreducible_seed)).congr (ρ' := .of s) (by simp [hs])).conj (r' := t)
    fun g => by rw [hs, ← Det.trace_map, ht, Det.trace_of]
  exact crys_conj c u fun _ _ => k _

theorem JetCrys.dual (h : JetCrys M τ) (hR : M.Reciprocity) : JetCrys M (τ * Qb.conj⁻¹) := fun A _ _ _ _ a f j ρ hρ r hr => by
  have gF : complexConjugation B.p ∈ M.S.F := by simpa using M.S.F_real 1
  have c := h A a f j ρ hρ (MonoidHom.comp r.dual (MonoidHomClass.toMonoidHom (M.S.conjGaloisGroupK _ gF))) fun g => by
    change (r (M.S.conjGaloisGroupK _ gF g)⁻¹)ᵀ.trace = _
    rw [trace_transpose, hr, ← map_inv, Det.trace, (hR.r01.a ρ hρ).conj_dual _ gF (by simpa using M.S.E.complex 1), inv_inv, Det.trace]
  have e : ∀ s, Bz.dec (τ * Qb.conj⁻¹) s = complexConjugation B.p * Bz.dec τ s * (complexConjugation B.p)⁻¹ := fun s => by
    change ofAbsGaloisRat B.p (Bz.loc _ s) = _
    rw [Bz.loc_mul_left, inv_inv, _root_.map_mul, _root_.map_mul, map_inv]; rfl
  have eH : M.S.K.toSubgroup.comap (Bz.dec (τ * Qb.conj⁻¹)).toMonoidHom = M.S.K.toSubgroup.comap (Bz.dec τ).toMonoidHom := Subgroup.ext fun s => by
    change Bz.dec _ s ∈ M.S.K ↔ Bz.dec _ s ∈ M.S.K
    rw [e]; exact ⟨fun k => by simpa [mul_assoc] using M.S.conj_mem_K (inv_mem gF) k, M.S.conj_mem_K gF⟩
  rw [IsCrystallineAt, eH]
  refine crys_dual (r' := fun s => (r (inK _ (Bz.dec (τ * Qb.conj⁻¹) s)))ᵀ) c fun s (hs : Bz.dec τ s ∈ M.S.K.toSubgroup) => ?_
  have : inK M.S.K.toSubgroup (Bz.dec (τ * Qb.conj⁻¹) s) = M.S.conjGaloisGroupK _ gF ⟨_, hs⟩ := by rw [e]; exact dif_pos (M.S.conj_mem_K gF hs)
  rw [this, inK, dif_pos hs]
  change (r (M.S.conjGaloisGroupK _ gF _)⁻¹)ᵀ * _ = _
  rw [← transpose_mul, ← _root_.map_mul, mul_inv_cancel, _root_.map_one, transpose_one]

variable [Module.Finite (Qp B.p) A]

theorem IsJet.isCont (h : IsJet M a f) (hρ : R.IsRho M.Y ρ) {O : Type} [CommRing O] [IsLocalRing O] [Algebra O A] (e : O ≃+* M.Y.O)
    (he : ∀ o, algebraMap _ A (toQ M (e o)) = algebraMap O A o) : IsCont O fun g => f (ρ.trace g) :=
  let _ := ((ofO M).comp e.toRingHom).toAlgebra
  D.isCont_jet ⟨e.symm.toRingHom.comp M.Y.origin, fun o => show e.symm (M.Y.origin (ofO M (e o))) = o by simp [R.Family.origin, axis_ofO_eq_algebraMap]⟩
    ⟨f, fun o => (h.lin (e o)).trans (he o)⟩
    (fun t (k : e.symm (M.Y.origin t) = 0) => show IsNilpotent (f t) by simpa [h.res, e.symm.map_eq_zero_iff.1 k] using nilpotent_sub a (f t))
    (fun t (k : f t = 0) => e.symm.map_eq_zero_iff.2 (toQ_injective M (by rw [← h.res, k]; simp))) (hρ.cont 1).neg

theorem isCrystallineAt_of_swap (hF : FamilyTheorems) (hS : ArtinGalois.Fam.WeightRingProperties) (hB : Claims Δ) (hR : M.Reciprocity) (low : G.D.F = Δ.d9.F) {u} (hu)
    (h : ∀ G' : Ground (CrystallineBoundaryPoints.swap Δ (u := u) hu) c, G'.D.F = Δ.d9.F → ∃ M' : G'.Model Bz, M'.Reciprocity ∧ JetCrys M' τ)
    {x} {g : G.fam.TT →+* Germ G.D c} (hx : G.fam.LiesOverAnchor x) (hg : ToGerm x g) (π : Germ G.D c →+* A)
    (π1 : ∀ e : c.Ep, π (.C e) = algebraMap (Qp B.p) A e) (π2 : ∀ z, a (π z) = (z.constantCoeff : c.Ep)) (hρ : R.IsRho M.Y ρ)
    {r : MatRep M.S.GK (ZMod B.p) A} (hr : ∀ s, (r s).trace = π (g (M.e (ρ.trace s)))) : IsCrystallineAt Bz r τ := by
  have jet : ∀ {Δ : Data B} {G' : Ground Δ c} (M : G'.Model Bz) {x} {g : G'.fam.TT →+* Germ G.D c}, G'.fam.LiesOverAnchor x →
      (∀ o : c.O, g (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G'.D c) _ (algebraMap c.O _ o)) = .C ⟨o.1, o.2.1⟩) → (∀ t, ((g t).constantCoeff : c.Ep) = x t) →
      IsJet M a (π.comp (g.comp M.e.toRingHom)) := fun M x g hx h1 h2 =>
    ⟨fun o => by change π (g (M.e _)) = _; rw [e_ofO_eq_algebraMap, h1, π1]; rfl, fun t => by
      change a (π (g (M.e t))) = _
      rw [π2, h2, (atOrigin_iff_eq_origin hF hS _).1 hx, RingHom.comp_apply, origin_e]; rfl⟩
  obtain ⟨G', x', g', eF, eK, hx', g1, g2, eR, eH⟩ := exists_swap hF Bz G hu hx hg
  obtain ⟨M', hR', cr⟩ := h G' (eF.trans low)
  obtain ⟨ρ', hρ', -⟩ := hR'.r01.existsUnique
  have j := jet M hx hg.1 hg.2.2.2
  have j' := jet M' hx' g1 g2
  have K : M'.S.K.toSubgroup = M.S.K.toSubgroup := Subgroup.ext fun s => (M'.fits.K s).trans (by rw [eK]; exact (M.fits.K s).symm)
  have back : ∀ {K K' : Subgroup (𝔾 B.p)} (e : K' = K) (r : MatRep K (ZMod B.p) A), IsCrystallineAt Bz (r.res e.le) τ → IsCrystallineAt Bz r τ := by
    rintro _ _ rfl _ h; exact h
  suffices k : ∀ s, ((ρ'.comp (Subgroup.inclusion K.ge)).map (π.comp (g'.comp M'.e.toRingHom))).trace s = (ρ.map (π.comp (g.comp M.e.toRingHom))).trace s by
    simp only [Det.trace_map] at k
    exact back K r (cr A a _ j' ρ' hρ' _ fun s => (hr _).trans (k (Subgroup.inclusion K.le s)).symm)
  obtain ⟨c1, c2, c3⟩ := c_facts M
  obtain ⟨d1, d2, d3⟩ := c_facts M'
  let _ := ((algebraMap _ A).comp (toQ M)).toAlgebra
  refine D.trace_eq M.S (O := M.Y.O) ?_ ?_ (fun s => by simp only [Det.trace, Det.map_poly, hρ.polarised]) (fun s => ?_) (j.irred ?_) fun w φ hw => ?_
  · rw [funext (Det.trace_map _ _)]; exact j.isCont hρ (.refl _) fun _ => rfl
  · rw [funext (Det.trace_map _ _)]
    exact (j'.isCont hρ' (M.eO.trans M'.eO.symm) fun o => congrArg (fun z : c.O => algebraMap _ A z.1) (M'.eO.apply_symm_apply (M.eO o))).comp
      (f := Subgroup.inclusion K.ge) (continuous_subtype_val.subtype_mk _)
  · have : ρ'.poly (Subgroup.inclusion K.ge (M.S.cK s)) = ρ'.poly (Subgroup.inclusion K.ge s⁻¹) := (hR'.r01.a ρ' hρ').conj_dual M.S.c
      ((M'.fits.F _).2 (by rw [eF]; exact c1)) (by rw [M'.fits.E, ← M.fits.E]; exact M.S.c_notMem_E) (Subgroup.inclusion K.ge s)
    simp only [Det.trace, Det.map_poly, Det.comp_poly, this]
  · obtain ⟨_, -, k, -⟩ := exists_regular M low hB hR hρ
    exact k.irred.mono (fun s hs => BoundaryDataConstruction.omega_eps Δ.d10 (g := toAbsoluteGalois B.p s) hs (mem_sup.1 ((mem_K M low).1 s.2)).2) le_rfl
  obtain ⟨v, z, ⟨k, hk, e⟩, nm, l, off⟩ := exists_off M hw.notMem
  obtain ⟨z', l', eH⟩ := eH z off
  have nm' : Place.ofSeq B.p v ∉ M'.S.pR := fun h => nm (Or.imp_right (fun h => (M.fits.R v).2 ((eR _).1 ((M'.fits.R v).1 h))) h)
  have cc : M.S.c⁻¹ * M'.S.c ∈ M.S.K := by
    rw [eF] at d1
    rw [low] at c1 d1
    rw [mem_K M low, _root_.map_mul, map_inv]
    refine hB.inOmega.mem_K.2 ⟨mul_mem (inv_mem c1) d1, mul_mem (inv_mem M.fits.c_L) M'.fits.c_L, ?_⟩
    simp only [_root_.map_mul, map_inv, inv_mul_eq_one]
    exact ⟨c2.trans d2.symm, c3.trans d3.symm⟩
  simp only [Det.trace, Det.map_poly, Det.comp_poly, ← Polynomial.map_map]
  rw [hρ.frob w (fun h => hw.notMem (.inr h)) hw.good hw.deep φ hw.frob,
    hρ'.frob w (fun h => nm' (e ▸ (M'.S.isGoodModulus_basePlaces.stable.smul_mem_iff (K.ge hk)).2 (.inr h)))
      ⟨hw.good.1, hw.good.2.imp fun _ h => ⟨h.1, good_of_good K cc h.2⟩⟩ (by rw [K]; exact hw.deep) (Subgroup.inclusion K.ge φ)
      (show w.IsFrob M'.S.K φ by rw [K]; exact hw.frob),
    ← M.H_smul w k hk, ← M'.H_smul w k (K.ge hk), e, M.H v z nm l, M'.H v z' nm' fun n => l' n _ (l n), eH]

theorem above_or (Δ : Data B) (Bz : Z.Base B.p) (τ : GQ) :
    LieOverSamePlace Δ.d2.E (Bz.inducedPlace τ).ideal Δ.d3.P ∨ LieOverSamePlace Δ.d2.E (Bz.inducedPlace (τ * Qb.conj)).ideal Δ.d3.P := by
  obtain ⟨g, -, e⟩ := exists_ind Bz Δ.d3.hP
  have k : ∀ s, quadChar (-(Δ.d2.q1 : ℚ)) s = 1 → LieOverSamePlace Δ.d2.E (Bz.inducedPlace (g * s)).ideal Δ.d3.P := fun s h => by
    rw [e, Bz.inducedPlace_mul]; exact samePl_iff.2 ⟨_, inv_mem (quadChar_eq_one.1 h), rfl⟩
  obtain ⟨s, rfl⟩ := mul_left_surjective g τ
  exact (Int.units_eq_one_or _).imp (k s) fun h => k (s * Qb.conj) (by simp [h, eta_conj])

theorem crystalline (hF : FamilyTheorems) (hS : ArtinGalois.Fam.WeightRingProperties) (hB : Claims Δ) (hR : M.Reciprocity) (low : G.D.F = Δ.d9.F)
    (h : ∀ u hu (G' : Ground (CrystallineBoundaryPoints.swap Δ (u := u) hu) c), G'.D.F = Δ.d9.F → ∀ τ, LieOverSamePlace Δ.d2.E (Bz.inducedPlace τ).ideal Δ.d3.P →
      ¬ LieOverSamePlace Δ.d7.kk (Bz.inducedPlace τ).ideal u → ∃ M' : G'.Model Bz, M'.Reciprocity ∧ JetCrys M' τ) (P : Ideal AlgebraicIntegers₃) : M.Crystalline P := by
  intro x g hx hg A _ _ _ _ π hπ ρ hρ r hr r' hr' j hj
  obtain ⟨τ, rfl, rfl⟩ := exists_ind Bz hj
  have av : ∀ P, ∃ u, (ArtinGalois.Data.Over B.p u ∧ LieOverSamePlace Δ.d2.k u Δ.d3.v0) ∧ ¬ LieOverSamePlace Δ.d7.kk P u := fun P => by
    by_cases k : LieOverSamePlace Δ.d7.kk P Δ.d7.fv
    exacts [(exists_other Δ).imp fun u h => ⟨h.1, fun e => h.2 ((Eq.symm e).trans k)⟩, ⟨_, Δ.d7.hfv, k⟩]
  obtain ⟨u, hu, h⟩ : ∃ u hu, ∀ G' : Ground (CrystallineBoundaryPoints.swap Δ (u := u) hu) c, G'.D.F = Δ.d9.F → ∃ M' : G'.Model Bz, M'.Reciprocity ∧ JetCrys M' τ := by
    rcases above_or Δ Bz τ with k | k
    · obtain ⟨u, hu, n⟩ := av (Bz.inducedPlace τ).ideal
      exact ⟨u, hu, fun G' l => h u hu G' l _ k n⟩
    · obtain ⟨u, hu, n⟩ := av (Bz.inducedPlace (τ * Qb.conj)).ideal
      exact ⟨u, hu, fun G' l => (h u hu G' l _ k n).imp fun _ h => ⟨h.1, by simpa only [mul_inv_cancel_right] using h.2.dual h.1⟩⟩
  obtain ⟨_, a, ha⟩ := exists_aug (Qp B.p) π hπ
  let i : A →ₐ[c.Ep] Qp B.p ⊗[c.Ep] A := Algebra.TensorProduct.includeRight
  have cr := isCrystallineAt_of_swap (a := a) hF hS hB hR low hu h hx hg (i.comp π).toRingHom (i.comp π).commutes ha hρ (r := r.map i.toRingHom) fun s =>
    (AddMonoidHom.map_trace i.toRingHom (r s)).symm.trans (by rw [← Det.trace_of, ← hr, Det.trace_map]; rfl)
  have d : ∀ s, Bz.dec τ s = ofAbsGaloisRat B.p (DworkFamily.St.res (Bz.emb τ) s) := fun s => congrArg (ofAbsGaloisRat B.p) (congrFun (Bz.loc_eq_res τ) s)
  have e : DworkFamily.St.localGaloisSubgroup (Bz.emb τ) G.D.K (Bz.inducedPlace τ).ideal = M.S.K.toSubgroup.comap (Bz.dec τ).toMonoidHom := Subgroup.ext fun s => by
    change _ ↔ Bz.dec τ s ∈ M.S.K
    rw [M.fits.K, d, toAbsGaloisRat_ofAbsGaloisRat]
    exact and_iff_right (((PadicHodge.trans B.p).range _ _ (Bz.ind_inducedPlace τ)).le ⟨s, rfl⟩)
  rw [e]
  refine crystalline_of_reindex (r := fun s => r (inK _ (Bz.dec τ s))) cr ⟨fun i : Fin B.p => ((i : ℕ) : ZMod B.p), fun z => ⟨z.val, z.val_lt⟩,
    fun i => Fin.ext (ZMod.val_cast_of_lt i.2), ZMod.natCast_zmod_val⟩ fun s (hs : Bz.dec τ s ∈ M.S.K.toSubgroup) x y => ?_
  rw [d] at hs ⊢
  rw [inK, dif_pos hs]
  exact hr' _ hs x y

end ArtinSoluble.Main.CrystallineBoundaryPoints
