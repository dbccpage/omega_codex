import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemLemmas
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R Filter Pointwise NumberField
noncomputable section
namespace ArtinGaloisProofs.CoordinateCoefficientChange
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Lies Off PlaceLiesAbove FamilyThroughAnchor)

theorem exists_place_lies_qPlace (K : DworkFamily.St.Fld) [NumberField K] (v : QPlace) : ∃ w : RamanujanSelberg.Pl K, Lies v.ideal w := by
  have := v.isMaximal
  refine ⟨⟨v.ideal.under (𝓞 K), inferInstance, fun h => ?_⟩, v.isMaximal, rfl⟩
  have : (v.char : 𝓞 K) ∈ v.ideal.under (𝓞 K) := by
    rw [Ideal.mem_comap, map_natCast]; exact v.char_mem

  rw [h, Ideal.mem_bot] at this
  exact v.char_prime.ne_zero (Nat.cast_eq_zero.1 this)

theorem char_of_lies {F : DworkFamily.St.Fld} [NumberField F] {v u : QPlace} {s : RamanujanSelberg.Pl F} (hv : Lies v.ideal s)
    (hu : Lies u.ideal s) : v.char = u.char := by
  refine QPlace.char_eq_of_mem u.char_prime ?_
  have h : (u.char : 𝓞 F) ∈ s.asIdeal := by
    rw [← hu.2, Ideal.mem_comap, map_natCast]; exact u.char_mem
  rw [← hv.2, Ideal.mem_comap, map_natCast] at h
  exact h

theorem nat_mem {F : DworkFamily.St.Fld} [NumberField F] {v : QPlace} {s : RamanujanSelberg.Pl F} (hv : Lies v.ideal s) (l : ℕ) :
    (l : 𝓞 F) ∈ s.asIdeal ↔ (l : DworkFamily.St.Zb) ∈ v.ideal := by
  rw [← hv.2, Ideal.mem_comap, map_natCast]

theorem lies_smul {F : DworkFamily.St.Fld} [NumberField F] {P : Ideal DworkFamily.St.Zb} {s : RamanujanSelberg.Pl F} (h : Lies P s)
    {g : GQ} (hg : g ∈ DworkFamily.St.Gal F) : Lies (g • P) s := by
  refine ⟨Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv GQ DworkFamily.St.Zb g) (hp := h.1), ?_⟩
  rw [← h.2]
  ext x
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (algebraMap (𝓞 F) DworkFamily.St.Zb x) = algebraMap (𝓞 F) DworkFamily.St.Zb x :=
    Subtype.ext ((IntermediateField.mem_fixingSubgroup_iff _ _).1 (inv_mem hg) _ (x : F).2)
  rw [this]

theorem in_iff {B : Base} (D : Datum B) {v : QPlace} {w : RamanujanSelberg.Pl D.K} (hw : Lies v.ideal w) (Z : Set (RamanujanSelberg.Pl D.F)) :
    D.LiesAbovePlaceSet₂ Z w ↔ ∃ s ∈ Z, Lies v.ideal s := by
  refine ⟨fun ⟨s, hs, P, hP, hPK, hPF⟩ => ⟨s, hs, v.isMaximal, ?_⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, _, hw.1, hw.2, h.2⟩⟩
  rw [← hPF]
  ext x
  exact SetLike.ext_iff.1 (hw.2.trans hPK.symm)
    (RingOfIntegers.mapRingHom (IntermediateField.inclusion D.hFK).toRingHom x)

theorem ev_gal {p : ℕ} {F : DworkFamily.St.Fld} [NumberField F] {s : ℕ → GQ}
    (h : toAbsoluteGalois p (ofSeq p s) ∈ DworkFamily.St.Gal F) : ∀ᶠ m in NatHyperfilter, s m ∈ DworkFamily.St.Gal F := by
  rw [toAbsGaloisRat_ofSeq] at h
  exact (tendsto_ultralimit s).eventually_mem ((IntermediateField.fixingSubgroup_isOpen F).mem_nhds h)

theorem ev_lies {B : Base} {D : Datum B} {S : Setting B.p} (hF : ∀ g, g ∈ S.F ↔ toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal D.F)
    {h : 𝔾 B.p} (hh : h ∈ S.F) {u v : ℕ → QPlace} {s : RamanujanSelberg.Pl D.F} (hu : ∀ n, Lies (u n).ideal s)
    (e : h • Place.ofSeq B.p u = Place.ofSeq B.p v) : ∀ᶠ n in NatHyperfilter, Lies (v n).ideal s := by
  rw [← one_smul (𝔾 B.p) (Place.ofSeq B.p v)] at e
  obtain ⟨a, ha, hd⟩ := Place.Aux.eq_iff.1 e
  obtain ⟨t, ht, htF⟩ := exists_ofSeq_of_mem_limSub (inv_mem hd) S.F
  have h2 : ofSeq B.p (a * t) ∈ S.F := by
    simpa [mul_assoc] using mul_mem hh htF
  filter_upwards [ha, ev_gal ((hF _).1 h2)] with n hn hg
  have ht' : t n • u n = u n := ht n
  have : (a * t) n • u n = v n := by rw [Pi.mul_apply, mul_smul, ht', hn]
  rw [← this]
  exact lies_smul (hu n) hg

theorem core {B : Base} (D : Datum B) (S : Setting B.p) (hF : ∀ g, g ∈ S.F ↔ toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal D.F)
    (hK : ∀ g, g ∈ S.K ↔ toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal D.K)
    (hR : ∀ v, Place.ofSeq B.p v ∈ S.R ↔ ∃ i, ∀ᶠ n in NatHyperfilter, Lies (v n).ideal (D.q i n)) (w : Place B.p) :
    ∃ g ∈ S.K, ∃ (v : ℕ → QPlace) (w' : ℕ → RamanujanSelberg.Pl D.K), w = g • Place.ofSeq B.p v ∧
      (∀ n, Lies (v n).ideal (w' n)) ∧ (Off D w' ↔ w ∉ S.pR ∧ ¬ (Tame w ∧ w ∈ FamilyThroughAnchor.SR D)) := by
  obtain ⟨g0, v0, rfl⟩ := w.exists_eq_smul_ofSeq
  obtain ⟨a, ha⟩ := LimitField.exists_ofSeq S.K g0⁻¹
  rw [inv_inv] at ha
  have ew : g0 • Place.ofSeq B.p v0 = (g0 * ofSeq B.p a) • Place.ofSeq B.p fun m => a⁻¹ m • v0 m := by
    rw [← Place.ofSeq_smul, map_inv, smul_smul, mul_inv_cancel_right]
  rw [ew]
  set g := g0 * ofSeq B.p a with hg
  set v : ℕ → QPlace := fun m => a⁻¹ m • v0 m
  choose w' hw' using fun n => exists_place_lies_qPlace D.K (v n)
  refine ⟨g, ha, v, w', rfl, hw', ?_⟩
  have hP : g • Place.ofSeq B.p v ∈ pPlaces B.p ↔ ∀ᶠ n in NatHyperfilter, (v n).char = B.p := by
    rw [Place.smul_mem_pPlaces]
    show (Place.ofSeq B.p v).char = _ ↔ _
    rw [Place.char_ofSeq]
    exact Germ.coe_eq
  have hR' : g • Place.ofSeq B.p v ∈ S.R ↔ ∃ i, ∀ᶠ n in NatHyperfilter, Lies (v n).ideal (D.q i n) := by
    rw [← hR]
    exact ⟨fun h => by simpa using S.R_primeSet.stable g⁻¹ (inv_mem (S.K_le_F ha)) _ h,
      S.R_primeSet.stable g (S.K_le_F ha) _⟩
  have hpos : ∀ᶠ n : ℕ in NatHyperfilter, n ≠ 0 :=
    Filter.hyperfilter_le_cofinite (Set.finite_singleton 0).compl_mem_cofinite
  have hN : ¬ Off D w' ↔ (∃ s ∈ D.S0, ∀ᶠ n in NatHyperfilter, Lies (v n).ideal s) ∨
      ∃ i, ∀ᶠ n in NatHyperfilter, Lies (v n).ideal (D.q i n) := by
    unfold Off
    rw [Ultrafilter.eventually_not, not_not]
    simp only [in_iff D (hw' _)]
    constructor
    · intro h
      have : ∀ᶠ n in NatHyperfilter, (∃ s : D.S0, Lies (v n).ideal s.1) ∨ ∃ i, Lies (v n).ideal (D.q i n) := by
        filter_upwards [h, hpos] with n ⟨s, hs, hl⟩ hn
        rcases hs with hs | hs
        · exact .inl ⟨⟨s, hs⟩, hl⟩
        · rw [Datum.AuxiliaryPlaceSet₂, if_neg hn] at hs
          obtain ⟨i, rfl⟩ := hs
          exact .inr ⟨i, hl⟩
      rcases Ultrafilter.eventually_or.1 this with h | h
      · obtain ⟨s, hs⟩ := Ultrafilter.eventually_exists_iff.1 h
        exact .inl ⟨s.1, s.2, hs⟩
      · exact .inr (Ultrafilter.eventually_exists_iff.1 h)
    · rintro (⟨s, hs, h⟩ | ⟨i, h⟩)
      · exact h.mono fun n hn => ⟨s, .inl hs, hn⟩
      · filter_upwards [h, hpos] with n hn h0
        exact ⟨_, .inr (by rw [Datum.AuxiliaryPlaceSet₂, if_neg h0]; exact ⟨i, rfl⟩), hn⟩
  rw [← not_iff_not, hN, not_and_or, not_not, not_not]
  constructor
  · rintro (⟨s, hs, h⟩ | h)
    · obtain ⟨n0, hn0⟩ := h.exists
      have hc : ∀ᶠ n in NatHyperfilter, (v n).char = (v n0).char := h.mono fun n hn => char_of_lies hn hn0
      by_cases hp : (v n0).char = B.p
      · exact .inl (.inl (hP.2 (hc.mono fun n hn => hn.trans hp)))
      refine .inr ⟨⟨⟨(v n0).char, ?_⟩, fun h' => ?_⟩, ?_⟩
      · rw [Place.char_smul, Place.char_ofSeq]
        exact Germ.coe_eq.2 hc
      · obtain ⟨n, h1, h2⟩ := ((hP.1 h').and hc).exists
        exact hp (h2.symm.trans h1)
      · classical
        refine ⟨g, fun n => if Lies (v n).ideal s then v n else v n0, (hK g).1 ha, ?_, .inl ⟨s, hs, fun n => ?_⟩⟩
        · rw [Place.ofSeq_congr (h.mono fun n hn => (if_pos hn).symm)]
        · beta_reduce
          split_ifs with hn
          exacts [hn, hn0]
    · exact .inl (.inr (hR'.2 h))
  · rintro ((h | h) | ⟨-, g', u, hg', e, ⟨s, hs, hu⟩ | hu⟩)
    · have : ∀ᶠ n in NatHyperfilter, ∃ s : D.S0, Lies (v n).ideal s.1 := (hP.1 h).mono fun n hn => by
        obtain ⟨s, hs⟩ := exists_place_lies_qPlace D.F (v n)
        exact ⟨⟨s, D.hS0 s ((nat_mem hs _).2 (hn ▸ (v n).char_mem))⟩, hs⟩
      obtain ⟨s, hs⟩ := Ultrafilter.eventually_exists_iff.1 this
      exact .inl ⟨s.1, s.2, hs⟩
    · exact .inr (hR'.1 h)
    · refine .inl ⟨s, hs, ev_lies (h := g⁻¹ * g') hF ?_ hu ?_⟩
      · exact mul_mem (inv_mem (S.K_le_F ha)) (S.K_le_F ((hK g').2 hg'))
      · rw [mul_smul, ← e, inv_smul_smul]
    · have h1 : g • Place.ofSeq B.p v ∈ S.R := by
        rw [e]
        exact S.R_primeSet.stable g' (S.K_le_F ((hK g').2 hg')) _ ((hR u).2 hu)
      exact .inr (hR'.1 h1)

end ArtinGaloisProofs.CoordinateCoefficientChange
