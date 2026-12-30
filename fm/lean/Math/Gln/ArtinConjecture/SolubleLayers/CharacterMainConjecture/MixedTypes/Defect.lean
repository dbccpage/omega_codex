import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Places
noncomputable section
namespace ArtinSoluble.C.Mix
open Lines
open PadicHodge (Qp Γ)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {S T : Set (Place p)} {w : Place p}

variable (t) in
def IsOff (g : 𝔾 p) : Prop := toAbsoluteGalois p g ∉ t.Φ ∧ B.inducedPlace (toAbsoluteGalois p g) ∈ t.conn

theorem IsOff.mixed {g : 𝔾 p} (h : IsOff t g) : g⁻¹ • B.place 1 ∈ above p t.mixed :=
  base_mem_above.2 ⟨h.2, (B.placesOf_eq _).ge ⟨_, h.1, rfl⟩⟩

theorem isOff_mul (ht : t.Good) (hK : t.Over K) (g : 𝔾 p) {k} (hk : k ∈ K) : IsOff t (g * k) ↔ IsOff t g := by
  simp only [IsOff, ← base_mem_above]
  rw [map_mul, ht.mul_mem _ _ (hK k hk), mul_inv_rev, mul_smul, (stable_conn ht hK).smul_mem_iff (inv_mem hk)]

theorem isOff_out (ht : t.Good) (hK : t.Over K) (g : 𝔾 p) : IsOff t (g : 𝔾 p ⧸ K.toSubgroup).out ↔ IsOff t g := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K.toSubgroup g
  rw [e, isOff_mul ht hK g k.2]

variable (B K) in
theorem locDeg_eq_ncard (hw : w ∈ pPlaces p) : w.locDeg K = {σ : 𝔾 p ⧸ K.toSubgroup | σ.out⁻¹ • B.place 1 ∈ w.prime K}.ncard := by
  obtain ⟨g, e⟩ := exists_base B hw
  rw [eq_inv_smul_iff] at e
  have s : MulAction.stabilizer w.D ((1 : 𝔾 p) : 𝔾 p ⧸ K.toSubgroup) = K.toSubgroup.subgroupOf w.D :=
    Subgroup.ext fun x => SetLike.ext_iff.1 (MulAction.stabilizer_quotient K.toSubgroup) x.1
  rw [Place.locDeg, Subgroup.relIndex, ← s, MulAction.index_stabilizer, ← Set.ncard_image_of_injective _ (MulAction.injective g), ← e]
  congr 1; ext σ
  constructor
  · rintro ⟨_, ⟨d, rfl⟩, h⟩
    have : (σ.out : 𝔾 p ⧸ K.toSubgroup) = ↑(g * (d.1 * 1)) := σ.out_eq.trans h.symm
    exact ⟨_, QuotientGroup.eq.1 this, by simp [mul_smul, Place.mem_D.1 d.2]⟩
  · rintro ⟨k, hk, h⟩
    refine ⟨_, ⟨⟨g⁻¹ * σ.out * k, Place.mem_D.2 (by simp [mul_smul, h])⟩, rfl⟩, ?_⟩
    change ((g * (g⁻¹ * σ.out * k * 1) : 𝔾 p) : 𝔾 p ⧸ K.toSubgroup) = σ
    simp [mul_assoc, QuotientGroup.mk_mul_of_mem _ hk]

theorem defect_off (ht : t.Good) (hK : t.Over K) (hT : IsLevel K T) (hw : w ∈ etale t T) :
    Gal.Defect K T (etale t T) w (Fintype.card (t.Off K)) := by
  have cj (g) : toAbsoluteGalois p (complexConjugation p * g) ∈ t.Φ ↔ toAbsoluteGalois p g ∉ t.Φ := by simp [complexConjugation, ht.conj_mem]
  have rk (g k) (hk : k ∈ K) : toAbsoluteGalois p (g * k) ∈ t.Φ ↔ toAbsoluteGalois p g ∈ t.Φ := by rw [map_mul, ht.mul_mem _ _ (hK k hk)]
  refine ⟨fun g h => ?_, hT, (primeSet_etale ht hK hT).stable, fun _ h => h.1, hw, ?_⟩
  · have := rk g⁻¹ _ h
    rw [mul_assoc, inv_mul_cancel_left, cj] at this; exact not_iff_self this
  have P := primeSet_etale ht hK (isLevel_pPlaces K.toSubgroup)
  obtain ⟨n, v, hv⟩ := P.exists_reps
  refine ⟨n, v, by rwa [show etale t T ∩ pPlaces p = etale t (pPlaces p) from
    Set.ext fun _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hT.pPlaces_subset h.1, h.2⟩, h.1⟩⟩], ?_⟩
  let A := {σ : 𝔾 p ⧸ K.toSubgroup | toAbsoluteGalois p σ.out ∉ t.Φ}
  let N := {σ : 𝔾 p ⧸ K.toSubgroup | B.inducedPlace (toAbsoluteGalois p σ.out) ∈ t.conn}
  have mA (g : 𝔾 p) : ↑g ∈ A ↔ toAbsoluteGalois p g ∉ t.Φ := by
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K.toSubgroup g
    exact (e ▸ rk g k k.2).not
  have a : Aᶜ.ncard = A.ncard := Nat.card_congr ((MulAction.toPerm (complexConjugation p)).subtypeEquiv fun σ =>
    QuotientGroup.induction_on σ fun g => (mA g).not.trans ((mA (complexConjugation p * g)).trans (cj g).not).symm)
  have b : _ = K.toSubgroup.index := A.ncard_add_ncard_compl
  have c : Fintype.card (t.Off K) = (A ∩ N).ncard := Fintype.card_eq_nat_card
  have d : ∑ i, (v i).locDeg K = (A \ N).ncard := by
    simp only [locDeg_eq_ncard B K (hv.mem _).1]
    rw [← finsum_eq_sum_of_fintype, ← Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _)]
    · congr 1; ext σ
      rw [Set.mem_iUnion]
      refine ⟨fun ⟨i, k, hk, e⟩ => ?_, fun h => hv.surj _ ⟨Place.smul_mem_pPlaces.2 (B.place_mem 1), mt base_mem_above.1 h.2⟩⟩
      have : B.inducedPlace (toAbsoluteGalois p σ.out) ∉ t.conn := mt base_mem_above.2 (e ▸ P.stable k hk _ (hv.mem i)).2
      exact ⟨fun h => this ((B.placesOf_eq _).ge ⟨_, h, rfl⟩), this⟩
    · exact fun i j h => Set.disjoint_left.2 fun σ ⟨k, hk, e⟩ ⟨k', hk', e'⟩ =>
        h (hv.inj i j _ (mul_mem (inv_mem hk') hk) (by rw [mul_smul, e, ← e', inv_smul_smul]))
  have := A.ncard_inter_add_ncard_sdiff_eq_ncard N
  omega

theorem Frame.defect (fr : Frame t K) (ht : t.Good) (hK : t.Over K) (hT : IsLevel K T) (hw : w ∈ etale t T) :
    Gal.Defect K T (etale t T) w (Fintype.card (Fin fr.n)) := by
  rw [Fintype.card_congr fr.bij.choose]; exact defect_off ht hK hT hw

end ArtinSoluble.C.Mix
