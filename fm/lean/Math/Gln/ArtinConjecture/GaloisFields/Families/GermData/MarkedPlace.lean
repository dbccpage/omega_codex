import Gln.ArtinConjecture.GaloisFields.Families.GermData.KummerNonvanishing
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField Pointwise
open Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8
open ArtinSoluble.Main (Data MiddleAt FamilyTheorems Ground)
noncomputable section
namespace ArtinGaloisProofs.GermDataExistence
open ArtinGalois.JG ArtinSoluble

variable (U : At) (q : U.Δ.d11.gs) {i : Fin U.Gr.D.r}

theorem eventually_I_le (hm : (Place.ofSeq U.B.p (indexedPlaceOver U q)).IsMoving) :
    ∀ᶠ n in NatHyperfilter, (indexedPlaceOver U q n).I ≤ Gal U.Δ.d9.F := by
  have : NumberField U.Gr.D.F := inferInstance
  have ho : IsOpen (Gal U.Δ.d9.F : Set GQ) := gal_F U ▸ FrobeniusInertiaGalois₂.isOpen_Gal U.Gr.D.F
  obtain ⟨B, hB⟩ := QPlace.exists_ram_bound ho
  exact (Cheb.isMoving_iff.1 hm B).mono fun n h => hB _ h

theorem isUnit_ultralimit {p : ℕ} [Fact p.Prime] {a : ℕ → ℤ_[p]} (h : ∀ᶠ m in NatHyperfilter, PadicInt.toZModPow 1 (a m) ≠ 0) :
    IsUnit (ulim a) := by
  obtain ⟨m, h1, h2⟩ := (h.and (eventually_apply_ultralimit (Qb.isLocallyConstant_toZModPow 1) a)).exists
  rw [h2] at h1
  by_contra hu
  refine h1 ?_
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p]
  exact hu

theorem qN_eq_char_pow_resDeg (k : CharactersWithLocalConditions.Fld) [NumberField k] (v : QPlace) :
    DworkFamily.St.qN k v.ideal = v.char ^ Z.resDeg (Gal k) v :=
  ArtinSoluble.Main.LayerFamilies.absNorm_place (k := k) (v := v)

theorem frob_rel (n : ℕ) {s : GQ} (hs : (indexedPlaceOver U q n).IsFrob s) :
    (s ^ Z.resDeg (Gal U.Gr.D.F) (indexedPlaceOver U q n))⁻¹ * (U.Q n).φ q ∈ (indexedPlaceOver U q n).I := by
  obtain ⟨-, hx⟩ := (U.auxDataAdmissible n).frob q
  have e : DworkFamily.St.qN U.Δ.d9.F ((U.Q n).P q) = (indexedPlaceOver U q n).char ^ Z.resDeg (Gal U.Gr.D.F) (indexedPlaceOver U q n) := by
    exact U.hGr ▸ qN_eq_char_pow_resDeg U.Gr.D.F (indexedPlaceOver U q n)
  have hx' : ∀ x : CharactersWithLocalConditions.Zb, ((U.Q n).φ q)⁻¹ • x - x ^ ((indexedPlaceOver U q n).char ^ Z.resDeg (Gal U.Gr.D.F) (indexedPlaceOver U q n)) ∈ (indexedPlaceOver U q n).ideal := by
    intro x; rw [← e]; exact hx x
  have := ArtinSoluble.Main.LayerFamilies.frob_div (ArtinSoluble.Main.LayerFamilies.frob_pow (v := indexedPlaceOver U q n) hs (Z.resDeg (Gal U.Gr.D.F) (indexedPlaceOver U q n))) hx'
  rwa [inv_inv, inv_pow] at this

theorem φ_mem_K {n : ℕ} (h : ArtinGalois.Fam.Lies (indexedPlaceOver U q n).ideal (U.Gr.D.q i n)) : (U.Q n).φ q ∈ Gal U.Gr.D.K := by
  obtain ⟨s, hs⟩ := (indexedPlaceOver U q n).exists_isFrob
  refine D_inf_F_le_K U q h ?_ (gal_F U ▸ inv_inv ((U.Q n).φ q) ▸ Subgroup.inv_mem _ ((U.auxDataAdmissible n).frob q).1)
  simpa using (indexedPlaceOver U q n).D.mul_mem (pow_mem hs.mem_D (Z.resDeg (Gal U.Gr.D.F) (indexedPlaceOver U q n)))
    ((indexedPlaceOver U q n).I_le_D (frob_rel U q n hs))

theorem τ_mem_K {n : ℕ} (h : ArtinGalois.Fam.Lies (indexedPlaceOver U q n).ideal (U.Gr.D.q i n)) : (U.Q n).τ q ∈ Gal U.Gr.D.K :=
  D_inf_F_le_K U q h ((indexedPlaceOver U q n).I_le_D ((U.auxDataAdmissible n).tame q).1.1) (gal_F U ▸ ((U.auxDataAdmissible n).tame q).1.2)

theorem isTau_ofSeq_placeOver (h : ∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.Lies (indexedPlaceOver U q n).ideal (U.Gr.D.q i n)) :
    (Place.ofSeq U.B.p (indexedPlaceOver U q)).IsTau U.M.S.K (ofSeq U.B.p fun n => (U.Q n).τ q) := by
  have hm := isMoving_ofSeq_placeOver U q h
  refine ⟨⟨(Place.I_ofSeq _).ge (ofSeq_mem_limSub (.of_forall fun n => ((U.auxDataAdmissible n).tame q).1.1)),
    (fieldSeq_K U _).2 (h.mono fun n hn => τ_mem_K U q hn)⟩, fun σ _ => IsUnit.dvd ?_⟩
  rw [Place.tame_ofSeq]
  exact isUnit_ultralimit ((eventually_I_le U q hm).mono fun n hn => kummer_one_ne U q hn)

theorem isFrob_ofSeq_placeOver (h : ∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.Lies (indexedPlaceOver U q n).ideal (U.Gr.D.q i n)) :
    (Place.ofSeq U.B.p (indexedPlaceOver U q)).IsFrob U.M.S.K (ofSeq U.B.p fun n => (U.Q n).φ q) := by
  have hm := isMoving_ofSeq_placeOver U q h
  choose s hs using fun n => (indexedPlaceOver U q n).exists_isFrob
  set w := Place.ofSeq U.B.p (indexedPlaceOver U q)
  have hQ : w.IsFrobQ (ofSeq U.B.p s) := Place.isFrobQ_ofSeq hs
  have hK : ofSeq U.B.p (fun n => (U.Q n).φ q) ∈ U.M.S.K.toSubgroup :=
    (fieldSeq_K U _).2 (h.mono fun n hn => φ_mem_K U q hn)
  set R := w.resDeg U.M.S.K with hR
  obtain ⟨y, hy, hi⟩ := (Place.Aux.resDeg_dvd_iff hQ U.M.S.K R).1 dvd_rfl
  have hsR : ofSeq U.B.p (fun n => s n ^ R) ∈ U.M.S.K.toSubgroup := by
    have := U.M.S.K.toSubgroup.mul_mem hy (inv_mem (I_le_K U hm hi))
    rw [mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
    rw [← map_pow] at this
    exact this
  have hdv : ∀ᶠ n in NatHyperfilter, Z.resDeg (Gal U.Gr.D.F) (indexedPlaceOver U q n) ∣ R := ((fieldSeq_K U _).1 hsR).mono fun n hn =>
    ((ArtinSoluble.Main.LayerFamilies.resDeg_spec (k := U.Gr.D.F) (hs n)).2 R).1
      (Subgroup.mem_sup_left ⟨pow_mem (hs n).mem_D R, gal_K_le_gal_F₂ U hn⟩)
  obtain ⟨f, hf⟩ := Cheb.ae_bdd (B := R) (P := fun k n => Z.resDeg (Gal U.Gr.D.F) (indexedPlaceOver U q n) = k)
    (hdv.mono fun n hn => ⟨_, Nat.le_of_dvd (w.resDeg_pos U.M.S.K) hn, rfl⟩)
  have hI : (ofSeq U.B.p s ^ f)⁻¹ * ofSeq U.B.p (fun n => (U.Q n).φ q) ∈ w.I := by
    rw [← map_pow, ← map_inv, ← map_mul]
    refine (Place.I_ofSeq _).ge (ofSeq_mem_limSub (hf.mono fun n hn => ?_))
    have := frob_rel U q n (hs n)
    rw [hn] at this
    exact this
  have d1 : R ∣ f := (Place.Aux.resDeg_dvd_iff hQ U.M.S.K f).2 ⟨_, hK, hI⟩
  have d2 : f ∣ R := by
    obtain ⟨n, h1, h2⟩ := (hdv.and hf).exists
    exact h2 ▸ h1
  exact ⟨hK, _, hQ, by rw [← hR, Nat.dvd_antisymm d1 d2]; exact hI⟩

theorem isOver_marked_ofSeq_placeOver (h : ∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.Lies (indexedPlaceOver U q n).ideal (U.Gr.D.q i n)) :
    (⟨Place.ofSeq U.B.p (indexedPlaceOver U q), ofSeq U.B.p fun n => (U.Q n).τ q, ofSeq U.B.p fun n => (U.Q n).φ q⟩ : Marked U.B.p).IsOver
      U.M.S.K :=
  ⟨isMoving_ofSeq_placeOver U q h, isTau_ofSeq_placeOver U q h, isFrob_ofSeq_placeOver U q h⟩

end ArtinGaloisProofs.GermDataExistence
