import Gln.ArtinConjecture.GaloisFields.Families.GroundFieldChange.ResidueDegrees
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.rk_l3
open ArtinSoluble
open DworkFamily.St (Fld Qb AbsGaloisRat Gal)
open ArtinGalois.Data (CycExt Ground OmegaP)

variable {p : ℕ} [Fact p.Prime]

def OfFld (K : LimitField p) (L : Fld) : Prop := ∀ g : 𝔾 p, g ∈ K ↔ toAbsoluteGalois p g ∈ Gal L

theorem cyc_ground {F KM Ω : Fld} (hΩ : OmegaP (p := p) F KM Ω) {L : Fld} (hfd : FiniteDimensional ℚ L)
    (hFL : F ≤ L) (hLΩ : L ≤ Ω) {K : LimitField p} (hK : OfFld K L) {n : ℕ} (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc K (p ^ n)) :
    ∃ L' : Fld, CycExt (p ^ n) L L' ∧ L' ≤ Ω ∧
      ∀ g : K.toSubgroup, toAbsoluteGalois p g.1 ∈ Gal L' ↔ C.π g = 1 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hpre : ∀ g : Gal L, ofAbsGaloisRat p g.1 ∈ K.toSubgroup := fun g => (hK _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact g.2)
  let π' : Gal L →* Multiplicative (ZMod (p ^ n)) :=
    C.π.comp (((ofAbsGaloisRat p).comp (Gal L).subtype).codRestrict K.toSubgroup hpre)
  have hπ : ∀ (g : K.toSubgroup) (h : toAbsoluteGalois p g.1 ∈ Gal L), π' ⟨_, h⟩ = C.π g := fun g h => by
    show C.π ⟨ofAbsGaloisRat p (toAbsoluteGalois p g.1), _⟩ = C.π g
    refine inv_mul_eq_one.1 ?_
    rw [← map_inv, ← map_mul]
    exact C.fixed _ (by simp [map_mul, map_inv])
  have hsurj : Function.Surjective π' := fun a => by
    obtain ⟨g, rfl⟩ := C.surj a
    exact ⟨⟨_, (hK _).1 g.2⟩, hπ g _⟩
  let M : Subgroup AbsGaloisRat := π'.ker.map (Gal L).subtype
  have hMeq : (M : Set AbsGaloisRat) = toAbsoluteGalois p '' (Subtype.val '' (C.π.ker : Set K.toSubgroup)) := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ⟨⟨ofAbsGaloisRat p a.1, hpre a⟩, ha, rfl⟩, toAbsGaloisRat_ofAbsGaloisRat _⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨⟨_, (hK _).1 g.2⟩, (hπ g _).trans hg, rfl⟩
  have hKc : IsClosed (K.toSubgroup : Set (𝔾 p)) := Subgroup.isClosed_of_isOpen _ K.isOpen
  have hMc : IsClosed (M : Set AbsGaloisRat) := by
    rw [hMeq]
    have hk : IsClosed (C.π.ker : Set K.toSubgroup) := Subgroup.isClosed_of_isOpen _ C.opn
    exact (((hKc.isClosedMap_subtype_val _ hk).isCompact).image
      (toAbsoluteGalois p).continuous).isClosed
  have hMf : FiniteDimensional ℚ (IntermediateField.fixedField M : Fld) := by
    have hc : IsClosed (π'.ker : Set (Gal L)) := by
      have e : (π'.ker : Set (Gal L)) = Subtype.val ⁻¹' (M : Set AbsGaloisRat) := by
        ext a
        exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨b, hb, e⟩ => (Subtype.ext e : b = a) ▸ hb⟩
      rw [e]; exact hMc.preimage continuous_subtype_val
    have : π'.ker.FiniteIndex := ⟨by rw [Subgroup.index_ker]; exact Nat.card_pos.ne'⟩
    have ho' : IsOpen (π'.ker : Set (Gal L)) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ hc
    have ho : IsOpen (M : Set AbsGaloisRat) := (open_of_fd hfd).isOpenMap_subtype_val _ ho'
    exact fd_of_open (by rw [gal_fixed ho]; exact ho)
  have hker : ∀ g : Gal L, (g : AbsGaloisRat) ∈ Gal (IntermediateField.fixedField M : Fld) → π' g = 1 := fun g hg => by
    have e : Gal (IntermediateField.fixedField M : Fld) = M :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨M, hMc⟩
    rw [e] at hg
    obtain ⟨b, hb, eb⟩ := hg
    exact (Subtype.ext eb : b = g) ▸ hb
  let π : ∀ k, k ≤ n → (Gal L →* Multiplicative (ZMod (p ^ k))) := fun k hk =>
    (AddMonoidHom.toMultiplicative (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k))).toAddMonoidHom).comp π'
  have hlev : ∀ k (hk : k ≤ n), ∃ L' : Fld, CycExt (p ^ k) L L' ∧
      ∀ g : AbsGaloisRat, g ∈ Gal L' ↔ ∃ h : g ∈ Gal L, π k hk ⟨g, h⟩ = 1 := by
    intro k hk
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    obtain ⟨L', hc, hG, -⟩ := cyc_of_hom (π k hk) hMf (fun g hg => by
      show (AddMonoidHom.toMultiplicative _) (π' g) = 1
      rw [hker g hg, map_one])
    have hs : (π k hk).range = ⊤ := MonoidHom.range_eq_top.2
      (Function.Surjective.comp (g := AddMonoidHom.toMultiplicative
        (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k))).toAddMonoidHom)
        (ZMod.castHom_surjective (pow_dvd_pow p hk)) hsurj)
    rw [hs, Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hc
    exact ⟨L', hc, hG⟩
  have hin : ∀ k (hk : k ≤ n) (L' : Fld), CycExt (p ^ k) L L' →
      (∀ g : AbsGaloisRat, g ∈ Gal L' ↔ ∃ h : g ∈ Gal L, π k hk ⟨g, h⟩ = 1) → L' ≤ Ω := by
    intro k
    induction k with
    | zero =>
      intro hk L' hc hG
      refine (le_of_gal fun g hg => (hG g).2 ⟨hg, ?_⟩).trans hLΩ
      have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      exact Multiplicative.toAdd.injective (Subsingleton.elim _ _)
    | succ k ih =>
      intro hk L' hc hG
      obtain ⟨Lk, hck, hGk⟩ := hlev k (by omega)
      have hLk := ih (by omega) Lk hck hGk
      have := hck.2.1
      have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      have hsub : Gal Lk ≤ Gal L := gal_anti hck.1
      obtain ⟨L'', hc', hG', -⟩ := cyc_of_hom ((π (k + 1) hk).comp (Subgroup.inclusion hsub)) hc.2.1
        (fun g hg => by
          obtain ⟨_, e⟩ := (hG _).1 hg
          exact e)
      have hcomp : ∀ g : Gal L, π (k + 1) hk g = 1 → π k (by omega) g = 1 := fun g hg => by
        have hk' : p ^ k ∣ p ^ (k + 1) := pow_dvd_pow p (Nat.le_succ k)
        have e : π k (by omega) g = AddMonoidHom.toMultiplicative (ZMod.castHom hk' (ZMod (p ^ k))).toAddMonoidHom
            (π (k + 1) hk g) := by
          show Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow p (show k ≤ n by omega)) (ZMod (p ^ k))
              (Multiplicative.toAdd (π' g))) =
            Multiplicative.ofAdd (ZMod.castHom hk' (ZMod (p ^ k))
              (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ (k + 1))) (Multiplicative.toAdd (π' g))))
          rw [← RingHom.comp_apply, ZMod.castHom_comp]
        rw [e, hg, map_one]
      have heq : L'' = L' := by
        have e : Gal L'' = Gal L' := Subgroup.ext fun g => by
          rw [hG', hG]
          constructor
          · rintro ⟨h, e⟩; exact ⟨hsub h, e⟩
          · rintro ⟨h, e⟩; exact ⟨(hGk g).2 ⟨h, hcomp _ e⟩, e⟩
        exact le_antisymm (le_of_gal e.ge) (le_of_gal e.le)
      rw [heq] at hc'
      have hp : CycExt p Lk L' := by
        obtain ⟨a, b, d, r⟩ := hc'
        refine ⟨a, b, ?_, r⟩
        rw [hc.2.2.1, hck.2.2.1, pow_succ]
        ring
      exact (hΩ.2.2.2.2.2 Lk (hFL.trans hck.1) hLk hck.2.1).1 L' hp
  obtain ⟨L', hc, hG⟩ := hlev n le_rfl
  refine ⟨L', hc, hin n le_rfl L' hc hG, fun g => ?_⟩
  have hid : ∀ x, π n le_rfl x = π' x := fun x => by
    show Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow p le_rfl) (ZMod (p ^ n)) (Multiplicative.toAdd (π' x))) =
      Multiplicative.ofAdd (Multiplicative.toAdd (π' x))
    rw [ZMod.castHom_apply, ZMod.cast_id]
  rw [hG]
  constructor
  · rintro ⟨h, e⟩; rwa [hid, hπ] at e
  · intro e; exact ⟨(hK _).1 g.2, by rw [hid, hπ]; exact e⟩

theorem fixed_data {w : Place p} (h : w.IsFixed) : ∃ (v : QPlace) (f : GQ) (φ : 𝔾 p), v.IsFrob f ∧ w.IsFrobQ φ ∧
    toAbsoluteGalois p φ = f ∧ Set.MapsTo (toAbsoluteGalois p) w.I v.I ∧ Set.SurjOn (toAbsoluteGalois p) w.I v.I := by
  have hc : ∀ v : QPlace, (Place.ofQ p v).char = Filter.Germ.const v.char := fun v => Place.char_ofSeq _
  obtain ⟨v, a, ha, rfl⟩ : ∃ v g, toAbsoluteGalois p g = 1 ∧ w = g • Place.ofQ p v := by
    obtain ⟨l, hl⟩ := h
    obtain ⟨a, v, e⟩ := w.exists_eq_smul_ofSeq
    obtain ⟨m, rfl⟩ := ((Cheb.char_eq_const (p := p) (v := v) (l := l)).1 (by rw [← hl, e, Place.char_smul])).exists
    obtain ⟨g, hg⟩ := Place.char_eq_iff.1 ((hc _).trans hl.symm)
    refine ⟨toAbsoluteGalois p g • v m, g * (ofAbsGaloisRat p (toAbsoluteGalois p g))⁻¹, by simp, ?_⟩
    rw [← show ofAbsGaloisRat p (toAbsoluteGalois p g) • Place.ofQ p (v m) = Place.ofQ p (toAbsoluteGalois p g • v m) from
      Place.ofSeq_smul _ _, mul_smul, inv_smul_smul, hg]
  have hmem : ∀ x, x ∈ (a • Place.ofQ p v).I ↔ a⁻¹ * x * a ∈ limSub p fun _ => v.I := fun x => by
    rw [Place.mem_I_smul, Place.ofQ, Place.I_ofSeq]
  obtain ⟨f, hf⟩ := v.exists_isFrob
  refine ⟨v, f, a * ofAbsGaloisRat p f * a⁻¹, hf, ⟨a, fun _ => v, fun _ => f, rfl, fun _ => hf, ?_⟩, by simp [ha],
    fun x hx => ?_, fun x hx => ⟨a * ofAbsGaloisRat p x * a⁻¹, (hmem _).2 ?_, by simp [ha]⟩⟩
  · have e : (a * ofSeq p (fun _ => f) * a⁻¹)⁻¹ * (a * ofAbsGaloisRat p f * a⁻¹) = 1 := inv_mul_cancel _
    rw [e]
    exact one_mem _
  · simpa [ha] using Cheb.toAbsoluteGalois_mem_of_isClosed v.isClosed_I (Filter.Eventually.of_forall fun _ => le_rfl) ((hmem x).1 hx)
  · rw [show a⁻¹ * (a * ofAbsGaloisRat p x * a⁻¹) * a = ofAbsGaloisRat p x by group]
    exact Cheb.mem_limSub (Filter.Eventually.of_forall fun _ => hx)

theorem isDeg_resDeg {w : Place p} {v : QPlace} {φ : 𝔾 p} (hφ : w.IsFrobQ φ) (hI : Set.MapsTo (toAbsoluteGalois p) w.I v.I)
    (hI' : Set.SurjOn (toAbsoluteGalois p) w.I v.I)
    {L : Fld} {K : LimitField p} (hK : OfFld K L) : IsDeg v (toAbsoluteGalois p φ) L (w.resDeg K.toSubgroup) := fun n => by
  rw [Place.Aux.resDeg_dvd_iff hφ]
  constructor
  · rintro ⟨y, hy, hyI⟩
    obtain ⟨i, hi, e⟩ := hI' hyI
    refine ⟨φ ^ n * i, (hK _).2 ?_, by simpa using hi⟩
    rw [map_mul, map_pow, e, mul_inv_cancel_left]
    exact hy
  · rintro ⟨y, hy, hyI⟩
    exact ⟨_, (hK _).1 hy, by simpa [map_mul, map_inv, map_pow] using hI hyI⟩

theorem l3 [ArtinGalois.Fam.CanP] : ArtinGalois.ReciprocityTheoremAssembly.K_l3 := by
  intro _ _ _ _ _ B Δ _ D₀ 𝓦 W
  have hΩ := Δ.d10.hΩ
  have hgr : ∀ i, Ground Δ.d9.F Δ.d10.Ω (W.D i).F := fun i => (W.gr i).1.1
  have hof : ∀ i, OfFld (𝓦.D i).F (W.D i).F := fun i => (W.fits i).F
  have hfdi : ∀ i, FiniteDimensional ℚ (W.D i).F := fun i => by
    have : IsOpen (Gal (W.D i).F : Set AbsGaloisRat) := by
      have hcl : IsClosed (Gal (W.D i).F : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isClosed _
      have hi : ((Gal (W.D i).F).comap (toAbsoluteGalois B.p).toMonoidHom) = (𝓦.D i).F.toSubgroup :=
        Subgroup.ext fun g => (hof i g).symm
      have := Subgroup.index_comap_of_surjective (Gal (W.D i).F) (f := (toAbsoluteGalois B.p).toMonoidHom)
        (fun z => ⟨ofAbsGaloisRat B.p z, toAbsGaloisRat_ofAbsGaloisRat z⟩)
      rw [hi] at this
      have hq : (𝓦.D i).F.toSubgroup.index ≠ 0 := by
        have := Subgroup.quotient_finite_of_isOpen _ (𝓦.D i).F.isOpen
        exact Nat.card_pos.ne'
      have : (Gal (W.D i).F).FiniteIndex := ⟨this ▸ hq⟩
      exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl
    exact fd_of_open this
  have hΩi : ∀ i, (W.D i).F ≤ Δ.d10.Ω := fun i => (W.gr i).2.2.1
  constructor
  · intro i n C
    obtain ⟨L', hc, hL', hG⟩ := cyc_ground hΩ (hfdi i) (ground_le (hgr i)) (hΩi i) (hof i) C
    obtain ⟨i', hi'⟩ := W.all L' (ground_snoc (hgr i) hc hL')
    refine ⟨i', W.le i' i (W.coh i i' (hi'.symm ▸ Relation.ReflTransGen.single ⟨_, hc⟩)), fun g hg => ?_, fun g => ?_⟩
    · exact (hof i g).2 (gal_anti hc.1 (hi' ▸ (hof i' g).1 hg))
    · rw [← hG g, ← hi']; exact hof i' g
  · intro i w hw n hn
    obtain ⟨v, f, φ, hf, hφ, hφf, hI, hI'⟩ := fixed_data hw.1
    subst hφf
    have hdeg : ∀ L : Fld, FiniteDimensional ℚ L → ∃ d, IsDeg v (toAbsoluteGalois B.p φ) L d := fun L hL => by
      let K : LimitField B.p := ⟨(Gal L).comap (toAbsoluteGalois B.p).toMonoidHom, (open_of_fd hL).preimage (toAbsoluteGalois B.p).continuous⟩
      exact ⟨_, isDeg_resDeg hφ hI hI' (K := K) fun _ => Iff.rfl⟩
    obtain ⟨L', hfd', hle, hL', hdvd⟩ := inert_tower hΩ hf hdeg n hn _ _ (hfdi i) (ground_le (hgr i))
      (hΩi i) (isDeg_resDeg hφ hI hI' (hof i))
    obtain ⟨L'', hle', hg'', hr, hconj⟩ := ground_closure hΩ (fd_of_le (ground_le (hgr i)) (hfdi i)) (hgr i)
      (hfdi i) hle hfd' hL'
    obtain ⟨i', rfl⟩ := W.all L'' hg''
    refine ⟨i', W.le i' i (W.coh i i' hr), ⟨fun g hg => ?_, fun g hg x hx => ?_⟩, ?_⟩
    · exact (hof i g).2 (gal_anti (hle.trans hle') ((hof i' g).1 hg))
    · refine (hof i' _).2 ?_
      rw [map_mul, map_mul, map_inv]
      exact hconj _ ((hof i g).1 hg) _ ((hof i' x).1 hx)
    · obtain ⟨y, hy, hyI⟩ := (isDeg_resDeg hφ hI hI' (hof i') _).2 dvd_rfl
      rw [mul_comm]
      exact hdvd _ ⟨y, gal_anti hle' hy, hyI⟩

end ArtinGaloisProofs.rk_l3

theorem ArtinGalois.ReciprocityTheoremAssembly.n_K_l3_holds : ArtinGalois.ReciprocityTheoremAssembly.N_K_l3 := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.N_K_l3
  intro _
  exact ArtinGaloisProofs.rk_l3.l3
