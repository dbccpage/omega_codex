import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheorem
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.InducedEulerFactor
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.FamilyPolarisation
open Filter
open scoped Pointwise
open ArtinSoluble (GQ QPlace Qb AlgebraicIntegers₃ LimitField toAbsoluteGalois ofSeq ofAbsGaloisRat 𝔾)
open ArtinSoluble.Z (IsFieldSeq)
open DworkFamily.St (Fld Gal)
variable {p : ℕ}

theorem eps_cyc [Fact p.Prime] {g : 𝔾 p} (h : toAbsoluteGalois p g ∈ Gal (DworkFamily.St.cyc p)) :
    (p : ℤ_[p]) ∣ (ArtinSoluble.eps p g : ℤ_[p]) - 1 := by
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ 1)
  have e : toAbsoluteGalois p g z = z ^ 1 := by
    rw [pow_one]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 h z
      (IntermediateField.subset_adjoin ℚ _ (by simpa using hz.pow_eq_one))
  have := ArtinSoluble.Cheb.toZModPow_padicCyclotomicCharacter hz e
  rw [Nat.cast_one, ← (PadicInt.toZModPow (p := p) 1).map_one, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one] at this
  exact this

theorem los {α : Type*} [Nonempty α] {P : ℕ → α → Prop}
    (h : ∀ s : ℕ → α, ∀ᶠ m in ArtinSoluble.NatHyperfilter, P m (s m)) : ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∀ a, P m a := by
  classical
  by_contra hc
  have hb := (Filter.hyperfilter ℕ).eventually_not.2 hc
  let s : ℕ → α := fun m => if h : ∃ a, ¬ P m a then h.choose else Classical.arbitrary α
  obtain ⟨m, h1, h2⟩ := (hb.and (h s)).exists
  have h3 : ∃ a, ¬ P m a := not_forall.1 h1
  simp only [s, dif_pos h3] at h2
  exact h3.choose_spec h2

theorem conj_seq {L : LimitField p} {G : ℕ → Subgroup GQ} (hs : IsFieldSeq L.toSubgroup G) {d : ℕ → GQ}
    (hd : ∀ t ∈ L, ofSeq p d * t * (ofSeq p d)⁻¹ ∈ L) :
    ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∀ g ∈ G m, d m * g * (d m)⁻¹ ∈ G m := by
  classical
  refine los fun s => ?_
  let t : ℕ → GQ := fun m => if s m ∈ G m then s m else 1
  have ht : ofSeq p t ∈ L := (hs t).2 (Eventually.of_forall fun m => by
    simp only [t]; split_ifs with h; exacts [h, one_mem _])
  have h1 := hd _ ht
  rw [← map_inv, ← map_mul, ← map_mul] at h1
  filter_upwards [(hs _).1 h1] with m hm hsm
  simpa [t, if_pos hsm] using hm

theorem field_sq {L : LimitField p} {G : ℕ → Subgroup GQ} (hs : IsFieldSeq L.toSubgroup G) {c : 𝔾 p}
    (hc : ∀ t ∈ L, c * t * c⁻¹ ∈ L) (hsq : c * c ∈ L) {c' : ℕ → GQ} (h : c⁻¹ * ofSeq p c' ∈ L) :
    ∀ᶠ m in ArtinSoluble.NatHyperfilter, (∀ g, c' m * g * (c' m)⁻¹ ∈ G m ↔ g ∈ G m) ∧ c' m * c' m ∈ G m := by
  set l := c⁻¹ * ofSeq p c' with hl
  have e : ofSeq p c' = c * l := by rw [hl, mul_inv_cancel_left]
  have h1 : ∀ t ∈ L, ofSeq p c' * t * (ofSeq p c')⁻¹ ∈ L := fun t ht => by
    have := hc _ (mul_mem (mul_mem h ht) (inv_mem h))
    rw [e]; simpa [mul_assoc] using this
  have hc' : ∀ t ∈ L, c⁻¹ * t * c ∈ L := fun t ht => by
    have := mul_mem (mul_mem (inv_mem hsq) (hc t ht)) hsq
    simpa [mul_assoc] using this
  have h2 : ∀ t ∈ L, ofSeq p c'⁻¹ * t * (ofSeq p c'⁻¹)⁻¹ ∈ L := fun t ht => by
    have := mul_mem (mul_mem (inv_mem h) (hc' t ht)) h
    rw [map_inv, inv_inv, e]; simpa [mul_assoc] using this
  have h3 : ofSeq p (c' * c') ∈ L := by
    rw [map_mul, e]
    have := mul_mem (mul_mem (hc _ h) hsq) h
    simpa [mul_assoc] using this
  filter_upwards [conj_seq hs h1, conj_seq hs h2, (hs _).1 h3] with m a b d
  refine ⟨fun g => ⟨fun hg => ?_, a g⟩, d⟩
  simpa [mul_assoc] using b _ hg

theorem coset {k : Fld} [NumberField k] {c : 𝔾 p} {c' : ℕ → GQ}
    (h : toAbsoluteGalois p (c⁻¹ * ofSeq p c') ∈ Gal k) : ∀ᶠ m in ArtinSoluble.NatHyperfilter, (toAbsoluteGalois p c)⁻¹ * c' m ∈ Gal k := by
  have e : toAbsoluteGalois p (ofSeq p ((fun _ => (toAbsoluteGalois p c)⁻¹) * c')) = toAbsoluteGalois p (c⁻¹ * ofSeq p c') := by
    rw [map_mul, map_mul, map_mul, map_inv]
    exact congrArg (· * _) (ArtinSoluble.toAbsGaloisRat_ofAbsGaloisRat _)
  exact (ArtinSoluble.Z.toGQ_ofSeq_mem_iff_eventually ⟨_, ArtinSoluble.FrobeniusInertiaGalois₂.isOpen_Gal k⟩ _).1 (e ▸ h)

variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} (A : ArtinGalois.Fam.F0 D)

include A in
theorem dec_base (hp : D.S0p) {P : Ideal AlgebraicIntegers₃} {s : RamanujanSelberg.Pl D.F} (hs : s ∈ D.S0) (hl : ArtinGalois.Fam.Lies P s) :
    DworkFamily.St.DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D.K := by
  have h1 : (B.p : AlgebraicIntegers₃) ∈ P := by
    have := (hp s).1 hs
    rw [← hl.2, Ideal.under_def, Ideal.mem_comap, map_natCast] at this
    exact this
  exact (A.spl P ⟨hl.1, h1⟩).trans (IntermediateField.fixingSubgroup_antitone le_sup_left)

include A in
theorem eventually_decomposition_inf_gal_le (hp : D.S0p) {v : ℕ → QPlace} (h : ArtinSoluble.Place.ofSeq B.p v ∈ ArtinGalois.Fam.FamilyThroughAnchor.SR D) :
    ∀ᶠ m in ArtinSoluble.NatHyperfilter, (v m).D ⊓ Gal D.F ≤ Gal D.K := by
  obtain ⟨g, v', hg, e, hv'⟩ := h
  have h' : ∀ᶠ m in ArtinSoluble.NatHyperfilter, DworkFamily.St.DecompositionGroupAt (v' m).ideal ⊓ Gal D.F ≤ Gal D.K := by
    rcases hv' with ⟨s, hs, hl⟩ | ⟨i, hi⟩
    · exact Eventually.of_forall fun m => dec_base A hp hs (hl m)
    · exact hi.mono fun m hm => D.q_splitsCompletely i m _ hm.1 hm.2
  rw [← one_smul (𝔾 B.p) (ArtinSoluble.Place.ofSeq B.p v)] at e
  obtain ⟨s, hs, hd⟩ := ArtinSoluble.Place.Aux.eq_iff.1 e
  simp only [inv_one, one_mul] at hd
  let GK := LimitField.ofField B.p D.K
  have hg' : g ∈ GK := hg
  obtain ⟨t, ht, htK⟩ := ArtinSoluble.exists_ofSeq_of_mem_limSub (inv_mem hd) GK
  rw [inv_inv] at htK
  have hst : ofSeq B.p (s * t) ∈ GK := by
    have := mul_mem (inv_mem hg') htK
    rw [map_mul]; simpa [mul_assoc] using this
  have hK : ∀ᶠ m in ArtinSoluble.NatHyperfilter, s m * t m ∈ Gal D.K :=
    (ArtinSoluble.Z.toGQ_ofSeq_mem_iff_eventually ⟨_, ArtinSoluble.FrobeniusInertiaGalois₂.isOpen_Gal D.K⟩ _).1 hst
  filter_upwards [hK, hs, h'] with m hk hsm hd'
  rintro x ⟨hxD, hxF⟩
  set u := s m * t m with hu
  have huF : u ∈ Gal D.F := IntermediateField.fixingSubgroup_antitone D.hFK hk
  have huv : u • v m = v' m := by
    rw [hu, mul_smul, (MulAction.mem_stabilizer_iff.1 (ht m) : t m • v m = v m)]; exact hsm
  have hxv : x • v m = v m := MulAction.mem_stabilizer_iff.1 hxD
  have h1 : (u * x * u⁻¹) • v' m = v' m := by rw [← huv, mul_smul, mul_smul, inv_smul_smul, hxv]
  have h2 : u * x * u⁻¹ ∈ Gal D.K :=
    hd' ⟨congrArg QPlace.ideal h1, (Gal D.F).mul_mem ((Gal D.F).mul_mem huF hxF) ((Gal D.F).inv_mem huF)⟩
  have := mul_mem (mul_mem (inv_mem hk) h2) hk
  simpa [mul_assoc] using this

theorem exists_gal_smul_of_place_eq {k : Fld} [NumberField k] {v w : QPlace}
    (h : ArtinSoluble.Main.LayerFamilies.pl k v = ArtinSoluble.Main.LayerFamilies.pl k w) : ∃ g ∈ Gal k, w = g • v := by
  obtain ⟨g, hg, e⟩ := ArtinSoluble.FrobeniusInertiaGalois₂.trans_primes k v.ideal w.ideal (congrArg (·.asIdeal) h)
  refine ⟨g, hg, ?_⟩
  cases w; cases v
  simp_all
  rfl

theorem fixed_dec {k : Fld} [NumberField k] {v : QPlace} {c : GQ}
    (h : ArtinSoluble.Main.LayerFamilies.pl k (c • v) = ArtinSoluble.Main.LayerFamilies.pl k v) : ∃ g ∈ Gal k, g * c ∈ v.D := by
  obtain ⟨g, hg, e⟩ := exists_gal_smul_of_place_eq h
  exact ⟨g, hg, MulAction.mem_stabilizer_iff.2 (by rw [mul_smul]; exact e.symm)⟩

theorem place_gal_smul {k : Fld} [NumberField k] {a : GQ} (ha : a ∈ Gal k) (v : QPlace) :
    ArtinSoluble.Main.LayerFamilies.pl k (a • v) = ArtinSoluble.Main.LayerFamilies.pl k v :=
  by
  refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  change algebraMap _ AlgebraicIntegers₃ x ∈ a • v.ideal ↔ algebraMap _ AlgebraicIntegers₃ x ∈ v.ideal
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    show a⁻¹ • algebraMap _ AlgebraicIntegers₃ x = algebraMap _ AlgebraicIntegers₃ x from Subtype.ext ((inv_mem ha) x.1)]

end ArtinGaloisProofs.FamilyPolarisation
