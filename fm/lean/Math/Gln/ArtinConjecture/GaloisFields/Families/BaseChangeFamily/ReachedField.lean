import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeFamily.PolynomialLimits
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.ConjugateWeights

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.BaseChangeFamily
open NumberField Polynomial Filter ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor F0 Axis FiniteOrderDiamondBase Slice CanP)
open DworkFamily.St (Fld Gal AbsGaloisRat cyc)
open ArtinGalois.ZW (Fits Reached RootsPow IsOf IsBase IsBaseChangeFamily)
open scoped Classical

theorem isOf_facts {π : Form} {K : Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (h : IsOf π φ) :
    π.K = K ∧ π.x = 0 ∧ π.N = n := by
  obtain ⟨pos, cusp, odd, sph, k, inf, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

variable [CanP] {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {a : Axis A 𝓕} {b : FiniteOrderDiamondBase D c} {Sl : Slice a b} {Bz : ArtinSoluble.Z.Base J.p}

theorem forms_ev {X : Family Bz (LimitField.ofField J.p D.K) Sl.Λ} (hX : IsBase Sl X) (hN : D.N = J.p)
    {x : Sl.Λ →+* Ultra ℂ_[J.p]} (hx : x ∈ X.pts) :
    ∀ᶠ m in NatHyperfilter, (X.π x m).K = D.K ∧ (X.π x m).x = 0 ∧ (X.π x m).N = J.p := by
  obtain ⟨χ, y, Fs, -, -, h⟩ := hX.forms x hx
  exact h.mono fun m hm => ⟨(isOf_facts hm).1, (isOf_facts hm).2.1, (isOf_facts hm).2.2.trans hN⟩

theorem gal_le_baseSubgroup_of_fits (hB : Fits Bz) : Gal D.K ≤ Bz.E.toSubgroup := by
  rw [hB.E]
  exact IntermediateField.fixingSubgroup_le D.hEK

theorem gal_le (hB : Fits Bz) {π : Form} (h : π.K = D.K) : π.G ≤ Bz.E.toSubgroup := by
  show π.K.fixingSubgroup ≤ _
  rw [h]
  exact gal_le_baseSubgroup_of_fits hB

theorem natDegree_H (hLW : ArtinGalois.ZZ.LocWell) {X : Family Bz (LimitField.ofField J.p D.K) Sl.Λ} (hX : IsBase Sl X)
    {w : Place J.p} (hw : w ∉ X.S₀) : (X.H w).natDegree ≤ J.p := by
  obtain ⟨v, g, hg, hv⟩ := exists_ofSeq_mem_prime (LimitField.ofField J.p D.K) w
  have hv' : Place.ofSeq J.p v ∉ X.S₀ := by
    rw [← hv]
    intro h
    exact hw (by simpa using X.level.stable g⁻¹ (inv_mem hg) _ h)
  rw [← X.H_smul w g hg, hv]
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => X.dense _ fun x hx => ?_
  refine (X.euler x hx v hv' i).unique (HasLim.zero.congr ?_)
  filter_upwards [X.rank x hx] with m hm
  refine (Polynomial.coeff_eq_zero_of_natDegree_lt ?_).symm
  refine lt_of_le_of_lt (Polynomial.natDegree_map_le.trans (hLW.2.1 _ _)) ?_
  rwa [hm, hX.rank]

def Good (X : Family Bz (LimitField.ofField J.p D.K) Sl.Λ) (R : Reached D A) (x : Sl.Λ →+* Ultra ℂ_[J.p])
    (m : ℕ) (π' : Form) : Prop :=
  π'.G = Gal (R.F R.m m) ∧ π'.x = 0 ∧ π'.N = J.p ∧ (X.π x m).IsBC π'

theorem reached_limitField_le_ofField (R : Reached D A) : R.L ≤ LimitField.ofField J.p D.K := by
  refine LimitField.le_of_ofSeq fun s hs => (ofField_seq J.p D.K s).2 ?_
  filter_upwards [(R.seq s).1 hs, R.chain] with m h1 h2
  have := chain_le (F := fun i => R.F i m) R.m h2.2.1
  rw [h2.1] at this
  exact IntermediateField.fixingSubgroup_le this h1

theorem exists_isBaseChangeFamily (hTw : ArtinGalois.Fam.BaseChangeTowerProperties) (hLW : ArtinGalois.ZZ.LocWell) (hEu : ArtinGalois.ZX.UnramifiedEulerBaseChangeSatake) (hPP : ArtinGalois.ZW.PowPolyN)
    (hN : D.N = J.p) (hB : Fits Bz) (X : Family Bz (LimitField.ofField J.p D.K) Sl.Λ) (hX : IsBase Sl X)
    (R : Reached D A) {d : Sl.Λ} (hd : d ∈ nonZeroDivisors Sl.Λ)
    (hbc : ∀ x ∈ X.pts, x d ≠ 0 → ∀ᶠ m in NatHyperfilter, ∃ π', Good X R x m π') :
    ∃ Y : Family Bz R.L Sl.Λ, IsBaseChangeFamily X R Y := by
  have hle := reached_limitField_le_ofField R
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℕ → MvPolynomial (Fin (J.p + 1)) ℤ, ∀ f, 0 < f → ∀ (S : Type) [CommRing S] (P : S[X]),
      P.natDegree ≤ J.p → RootsPow f P (∑ i ∈ Finset.range (J.p * f + 1),
        C (MvPolynomial.eval₂ (Int.castRingHom S) (fun k : Fin (J.p + 1) => P.coeff k) (Φ f i)) * Polynomial.X ^ i) :=
    ⟨fun f => if hf : 0 < f then (hPP f J.p hf).choose else fun _ => 0, fun f hf => by
      simp only [dif_pos hf]; exact (hPP f J.p hf).choose_spec⟩
  let fd : Place J.p → ℕ := fun w => w.resDeg R.L / w.resDeg (FamilyThroughAnchor.GaloisSubgroupOfK D)
  have hfd : ∀ w, 0 < fd w := fun w => Nat.div_pos
    (Nat.le_of_dvd (Place.resDeg_pos R.L w) (Place.resDeg_dvd w hle))
    (Place.resDeg_pos (LimitField.ofField J.p D.K) w)
  let Q : ∀ {S : Type} [CommRing S], ℕ → S[X] → S[X] := fun {S} _ f P => ∑ i ∈ Finset.range (J.p * f + 1),
    C (MvPolynomial.eval₂ (Int.castRingHom S) (fun k : Fin (J.p + 1) => P.coeff k) (Φ f i)) * Polynomial.X ^ i
  let πY : (Sl.Λ →+* Ultra ℂ_[J.p]) → ℕ → Form := fun x m =>
    if h : ∃ π', Good X R x m π' then h.choose else X.π x m
  have hπ : ∀ x ∈ X.pts, x d ≠ 0 → ∀ᶠ m in NatHyperfilter, Good X R x m (πY x m) := fun x hx hxd =>
    (hbc x hx hxd).mono fun m hm => by simp only [πY, dif_pos hm]; exact hm.choose_spec
  have hfield : ∀ x ∈ X.pts, x d ≠ 0 → IsFieldSeq R.L.toSubgroup fun m => (πY x m).G := fun x hx hxd s =>
    (R.seq s).trans (eventually_congr ((hπ x hx hxd).mono fun m hm => by
      show s m ∈ Gal _ ↔ s m ∈ (πY x m).G
      rw [hm.1]))
  have key : ∀ x ∈ X.pts, x d ≠ 0 → ∀ v : ℕ → QPlace, Place.ofSeq J.p v ∉ X.S₀ →
      ∀ᶠ m in NatHyperfilter, (πY x m).Unr (v m) ∧
        (πY x m).H Bz.ι (v m) = Q (fd (Place.ofSeq J.p v)) ((X.π x m).H Bz.ι (v m)) := by
    intro x hx hxd v hv
    filter_upwards [hπ x hx hxd, forms_ev hX hN hx, X.unr x hx v hv, R.chain,
      (hfield x hx hxd).resDeg v, (X.field x hx).resDeg v,
      ev_not_mem fun h => hv (X.level.pPlaces_subset h)] with m hg hf hu hc hr' hr hp
    obtain ⟨hG, hx', hN', hb⟩ := hg
    obtain ⟨hK, hx0, hNp⟩ := hf
    haveI : IsTotallyComplex (X.π x m).K := ArtinGaloisProofs.DescendedFormWeight.isTotallyComplex_of_E_le (by rw [hK]; exact D.hEK)
    have hreach : ArtinGalois.Fam.Reach (X.π x m).K (πY x m).K := by
      rw [field_eq (show (πY x m).K.fixingSubgroup = (R.F R.m m).fixingSubgroup from hG), hK, ← hc.1]
      exact chain_reach (F := fun i => R.F i m) R.m hc.2.1
    obtain ⟨hu', hroots⟩ := hEu hTw hLW J.p Bz.ι (X.π x m) (πY x m) (v m) hreach hx0 hx' hp hb hu
    rw [hr', hr] at hroots
    refine ⟨hu', rootsPow_unique ?_ hroots (hΦ _ (hfd _) _ _ ?_)⟩
    · obtain ⟨V, V', Φ', -, -, -, h0, -⟩ := hLW.1 (X.π x m) ((X.π x m).pl (v m))
        (conj_complexConjugation_not_mem_of_le Bz (gal_le hB hK))
      simp [Form.H, Polynomial.coeff_map, h0]
    · exact (Polynomial.natDegree_map_le.trans (hLW.2.1 _ _)).trans hNp.le
  refine ⟨{
    le_E := fun g hg => X.le_E g (hle hg)
    isLocalRing := X.isLocalRing
    isNoetherianRing := X.isNoetherianRing
    complete := X.complete
    pts := {x | x ∈ X.pts ∧ x d ≠ 0}
    countable := X.countable.mono fun x hx => hx.1
    dense := fun e he => (mul_right_mem_nonZeroDivisors_eq_zero_iff hd).1 (X.dense (e * d) fun x hx => by
      by_cases hxd : x d = 0
      · rw [map_mul, hxd, mul_zero]
      · rw [map_mul, he x ⟨hx, hxd⟩, zero_mul])
    norm_lt := fun x hx => X.norm_lt x hx.1
    consts := fun c => (X.consts c).imp fun b hb x hx => hb x hx.1
    residue := fun e => by
      obtain ⟨c, b, hb, hu⟩ := X.residue e
      exact ⟨c, b, fun x hx => hb x hx.1, hu⟩
    N := J.p
    S₀ := X.S₀
    level := ⟨X.level.toIsPrimeSet.mono hle, X.level.pPlaces_subset⟩
    π := πY
    field := fun x hx => hfield x hx.1 hx.2
    rank := fun x hx => (hπ x hx.1 hx.2).mono fun m hm => hm.2.2.1
    unr := fun x hx v hv => (key x hx.1 hx.2 v hv).mono fun m hm => hm.1
    H := fun w => Q (fd w) (X.H w)
    H_smul := ?_
    euler := ?_ }, ?_⟩
  · intro w g hg
    have e1 : (g • w).resDeg R.L = w.resDeg R.L := Place.Aux.resDeg_conj (Place.Aux.conj_iff hg)
    have e2 : (g • w).resDeg (FamilyThroughAnchor.GaloisSubgroupOfK D) = w.resDeg (FamilyThroughAnchor.GaloisSubgroupOfK D) := Place.Aux.resDeg_conj (Place.Aux.conj_iff (hle hg))
    simp only [fd, e1, e2, X.H_smul w g (hle hg)]
  · intro x hx v hv i
    refine HasLim.congr ?_ ((key x hx.1 hx.2 v hv).mono fun m hm => (congrArg (fun P => P.coeff i) hm.2).symm)
    simp only [Q, coeff_powSum]
    split_ifs
    · rw [eval₂_map]
      exact hasLim_eval₂ _ fun k => X.euler x hx.1 v hv k
    · rw [map_zero]
      exact HasLim.zero
  · exact
      { d := ⟨d, hd, fun x => Iff.rfl⟩
        bc := fun x hx => (hπ x hx.1 hx.2).mono fun m hm => hm.2.2.2
        rank := rfl
        level := hX.level
        roots := fun w hw => hΦ _ (hfd w) _ _ (natDegree_H hLW hX (by rw [hX.level]; exact hw)) }

end ArtinGaloisProofs.BaseChangeFamily
