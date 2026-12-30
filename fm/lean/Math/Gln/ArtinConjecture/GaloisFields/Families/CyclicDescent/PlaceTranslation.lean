import Gln.ArtinConjecture.GaloisFields.Families.GroundFieldChange.TwoGroundFields
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.GeneratorAction
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R Filter Pointwise
open scoped NumberField
noncomputable section

namespace ArtinGaloisProofs.rk5_h
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum F0 Lies Off PlaceLiesAbove)

theorem under_place {K : DworkFamily.St.Fld} [NumberField K] (v : ArtinSoluble.QPlace) :
    ∃ w : RamanujanSelberg.Pl K, Lies v.ideal w := by
  have h : (v.ideal.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) v.ideal
  exact ⟨⟨v.ideal.under (𝓞 K), h.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField h (NumberField.RingOfIntegers.not_isField K)⟩, v.isMaximal, rfl⟩

theorem under_trans {F K : DworkFamily.St.Fld} [NumberField F] [NumberField K] (h : F ≤ K) {P Q : Ideal ArtinSoluble.AlgebraicIntegers₃}
    (e : P.under (𝓞 K) = Q.under (𝓞 K)) : P.under (𝓞 F) = Q.under (𝓞 F) := by
  ext y
  let y' : 𝓞 K := NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom y
  have he : algebraMap (𝓞 K) ArtinSoluble.AlgebraicIntegers₃ y' = algebraMap (𝓞 F) ArtinSoluble.AlgebraicIntegers₃ y := NumberField.RingOfIntegers.ext rfl
  simpa only [Ideal.under_def, Ideal.mem_comap, he] using (SetLike.ext_iff.1 e y')

theorem p_mem {F : DworkFamily.St.Fld} [NumberField F] {p : ℕ} {P : Ideal ArtinSoluble.AlgebraicIntegers₃} {s : RamanujanSelberg.Pl F} (hP : Lies P s)
    (h : (p : 𝓞 F) ∈ s.asIdeal) : (p : ArtinSoluble.AlgebraicIntegers₃) ∈ P := by
  rw [← hP.2, Ideal.under_def, Ideal.mem_comap, map_natCast] at h
  exact h

variable {B : Base} {Δ : FamilySystemData B}

theorem ofSeq_pPlaces {v : ℕ → ArtinSoluble.QPlace} (h : ∀ᶠ n in NatHyperfilter, (B.p : ArtinSoluble.AlgebraicIntegers₃) ∈ (v n).ideal) :
    Place.ofSeq B.p v ∈ pPlaces B.p := by
  refine (Place.char_ofSeq v).trans (Germ.coe_eq.2 (h.mono fun n hn => ?_))
  exact CharP.ringChar_of_prime_eq_zero B.fp.out (Ideal.Quotient.eq_zero_iff_mem.2 hn)

theorem smul_pPlaces (g : 𝔾 B.p) (w : Place B.p) : g • w ∈ pPlaces B.p ↔ w ∈ pPlaces B.p := by
  have e : (g • w).char = w.char := (Place.char_eq_iff.2 ⟨g, rfl⟩).symm
  show _ = _ ↔ _ = _
  rw [e]

theorem smul_mem_pR_iff {S : Setting B.p} {g : 𝔾 B.p} (hg : g ∈ S.F) (w : Place B.p) : g • w ∈ S.pR ↔ w ∈ S.pR :=
  or_congr (smul_pPlaces g w) (ArtinGaloisProofs.rk_ext.stable_iff S.R_primeSet.stable hg w)

variable {D : Datum B} {A : F0 D} {S : Setting B.p}

theorem off_of_notMem (hA : BelongsToGroundField Δ A) (f : Fits Δ A S) {v : ℕ → ArtinSoluble.QPlace} {w : ℕ → RamanujanSelberg.Pl D.K}
    (hl : ∀ n, Lies (v n).ideal (w n)) (hv : Place.ofSeq B.p v ∉ S.pR) : Off D w := by
  by_contra hc
  have hc' : ∀ᶠ n in NatHyperfilter, D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n) :=
    (Ultrafilter.eventually_not.2 hc).mono fun n hn => not_not.1 hn
  have key : ∀ᶠ n in NatHyperfilter, (B.p : ArtinSoluble.AlgebraicIntegers₃) ∈ (v n).ideal ∨ ∃ i, Lies (v n).ideal (D.q i n) := by
    filter_upwards [hc'] with n hn
    obtain ⟨x, hx, P, hP, hPw, hPx⟩ := hn
    have hxv : Lies (v n).ideal x :=
      ⟨(v n).isMaximal, (under_trans D.hFK ((hl n).2.trans hPw.symm)).trans hPx⟩
    rcases hx with hx | hx
    · exact .inl (p_mem hxv ((hA.1.2.2.2.2.2.1 x).1 hx))
    · unfold Datum.AuxiliaryPlaceSet₂ at hx
      split at hx
      · exact hx.elim
      · obtain ⟨i, rfl⟩ := hx
        exact .inr ⟨i, hxv⟩
  rcases Ultrafilter.eventually_or.1 key with h | h
  · exact hv (.inl (ofSeq_pPlaces h))
  · exact hv (.inr ((f.R v).2 (Ultrafilter.eventually_exists_iff.1 h)))

theorem sr_sub (hA : BelongsToGroundField Δ A) (f : Fits Δ A S) {w : Place B.p} (h : w ∈ ArtinGalois.Fam.FamilyThroughAnchor.SR D) : w ∈ S.pR := by
  obtain ⟨g, v, hg, rfl, hv⟩ := h
  have hgF : g ∈ S.F := S.K_le_F ((f.K g).2 hg)
  refine (smul_mem_pR_iff hgF _).2 ?_
  rcases hv with ⟨s, hs, hl⟩ | hv
  · exact .inl (ofSeq_pPlaces (.of_forall fun n => p_mem (hl n) ((hA.1.2.2.2.2.2.1 s).1 hs)))
  · exact .inr ((f.R v).2 hv)

theorem exists_smul_ofSeq (S : Setting B.p) (w : Place B.p) :
    ∃ g ∈ S.K, ∃ v, w = g • Place.ofSeq B.p v := by
  obtain ⟨a, v, rfl⟩ := w.exists_eq_smul_ofSeq
  obtain ⟨s, hs⟩ := LimitField.exists_ofSeq S.K a⁻¹
  rw [inv_inv] at hs
  refine ⟨a * ofSeq B.p s, hs, fun m => s⁻¹ m • v m, ?_⟩
  rw [← Place.ofSeq_smul, smul_smul, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

end ArtinGaloisProofs.rk5_h

open ArtinGalois.ReciprocityTheoremAssembly ArtinGaloisProofs.rk5_h in
theorem ArtinGaloisProofs.rk_l5.forallGeneratorHeckeCompatible_holds : ArtinGaloisProofs.rk_l5.ForallGeneratorHeckeCompatible := by
  unfold ArtinGaloisProofs.rk_l5.ForallGeneratorHeckeCompatible ArtinGaloisProofs.rk_l5.GeneratorHeckeCompatible
  intro _ _fin _sin ext _coord _bc B Δ _rec D₀ 𝓦 hW _henl i' i h n C τ hP k Y g hYL hγ _hspl descentField2 w hw
  have f := hW.fits i
  have f' := hW.fits i'
  have hExt : Ext (𝓦.D i) (𝓦.D i') :=
    ext B Δ _ _ _ _ _ _ (hW.gr i) (hW.gr i') (hW.L h).hF f f'
  have hτK : (τ : 𝔾 B.p) ∈ (𝓦.D i).K := τ.2
  have hτF : (τ : 𝔾 B.p) ∈ (𝓦.D i).F := (𝓦.D i).K_le_F hτK
  have hnorm : ∀ x ∈ (𝓦.D i').K, (τ : 𝔾 B.p) * x * (τ : 𝔾 B.p)⁻¹ ∈ (𝓦.D i').K := by
    intro x hx
    rw [hExt.K] at hx ⊢
    rw [OpenSubgroup.mem_inf] at hx ⊢
    refine ⟨mul_mem (mul_mem hτK hx.1) (inv_mem hτK), ?_⟩
    have hxF : x ∈ (𝓦.D i).F := hExt.F hx.2
    let t : (𝓦.D i).F.toSubgroup := ⟨(τ : 𝔾 B.p), hτF⟩
    let y : (𝓦.D i).F.toSubgroup := ⟨x, hxF⟩
    refine (hP.1.2 (t * y * t⁻¹)).2 ?_
    rw [map_mul, map_mul, map_inv, (hP.1.2 y).1 hx.2, mul_one, mul_inv_cancel]
  obtain ⟨a, ha, v, rfl⟩ := exists_smul_ofSeq (𝓦.D i') w
  set σ : ArtinSoluble.GQ := toAbsoluteGalois B.p (τ : 𝔾 B.p) with hσ
  have hk : (τ : 𝔾 B.p) * (ofAbsGaloisRat B.p σ)⁻¹ ∈ (𝓦.D i').K := by
    refine (f'.K _).2 ?_
    rw [map_mul, map_inv, toAbsGaloisRat_ofAbsGaloisRat, ← hσ, mul_inv_cancel]
    exact one_mem _
  let v' : ℕ → ArtinSoluble.QPlace := fun m => σ • v m
  let b : 𝔾 B.p := (τ : 𝔾 B.p) * a * (τ : 𝔾 B.p)⁻¹ * ((τ : 𝔾 B.p) * (ofAbsGaloisRat B.p σ)⁻¹)
  have hb : b ∈ (𝓦.D i').K := mul_mem (hnorm a ha) hk
  have hv' : ofAbsGaloisRat B.p σ • Place.ofSeq B.p v = Place.ofSeq B.p v' := Place.ofSeq_smul (fun _ => σ) v
  have he : (τ : 𝔾 B.p) • a • Place.ofSeq B.p v = b • Place.ofSeq B.p v' := by
    rw [← hv', smul_smul, smul_smul]
    simp only [b, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  have hw' : (τ : 𝔾 B.p) • a • Place.ofSeq B.p v ∉ (𝓦.D i').pR := by
    have e : (𝓦.D i').pR = (𝓦.D i).pR := congrArg (pPlaces B.p ∪ ·) hExt.R
    rw [e] at hw ⊢
    exact fun hh => hw ((smul_mem_pR_iff hτF _).1 hh)
  have haF := (𝓦.D i').K_le_F ha
  have hbF := (𝓦.D i').K_le_F hb
  have n0 : Place.ofSeq B.p v ∉ (𝓦.D i').pR := fun hh => hw ((smul_mem_pR_iff haF _).2 hh)
  have n1 : Place.ofSeq B.p v' ∉ (𝓦.D i').pR := by
    rw [he] at hw'
    exact fun hh => hw' ((smul_mem_pR_iff hbF _).2 hh)
  have nlev : ∀ x ∉ (𝓦.D i').pR, x ∉ (𝓦.D i').pR ∪ (𝓦.Y i' k).lev := by
    intro x hx hh
    rcases hh with hh | hh
    · exact hx hh
    · exact hx (sr_sub (hW.gr i') f' (((hW.l₀ i' k).lev x).1 hh).2)
  rw [he, (𝓦.Y i' k).H_smul _ (nlev _ n0) a ha, (𝓦.Y i' k).H_smul _ (nlev _ n1) b hb]
  choose wv hwv using fun m => under_place (K := (hW.D i').K) (v m)
  choose wv' hwv' using fun m => under_place (K := (hW.D i').K) (v' m)
  have o0 := off_of_notMem (hW.gr i') f' hwv n0
  have o1 := off_of_notMem (hW.gr i') f' hwv' n1
  have h0 := (hW.l₀ i' k).H v wv hwv o0
  have h1 := (hW.l₀ i' k).H v' wv' hwv' o1
  have hg := descentField2.2 wv wv' o0 (.of_forall fun m => ⟨(v m).ideal, hwv m, by rw [hγ]; exact hwv' m⟩)
  apply Polynomial.map_injective (hW.l₀ i' k).eT.toRingHom (hW.l₀ i' k).eT.injective
  rw [Polynomial.map_map, h1, ← hg, ← h0, Polynomial.map_map]
  congr 1
  ext x
  simp [ArtinGaloisProofs.rk_l5.gOf]
