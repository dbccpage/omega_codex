import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.RegularPoint
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalRingLocalPoints
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal IsLocalRing

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : ArtinAllFields.Fld E} {n : ℕ} {b : Gal.Frame F} {S : F.Lev}

theorem p_mem (B : Type) [CommRing B] [IsCNL B] (φ : Y n b S →+* B) [IsLocalHom φ] :
    (p : B) ∈ maximalIdeal B := fun h => (isLocPt_universalPoint n b S).p_mem (isUnit_of_map_unit φ _ (by rwa [map_natCast]))

theorem padicInt_ringHom_ext_of_mem_maximalIdeal {B : Type} [CommRing B] [IsCNL B] (hp : (p : B) ∈ maximalIdeal B) (f g : ℤ_[p] →+* B) : f = g := by
  refine RingHom.ext fun x => sub_eq_zero.1 (IsHausdorff.haus (I := maximalIdeal B) inferInstance _ fun m => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec m x)
  have e : x = (x.appr m : ℤ_[p]) + (p : ℤ_[p]) ^ m * y := by rw [← hy]; ring
  rw [e]
  simp only [map_add, map_mul, map_pow, map_natCast, add_sub_add_left_eq_sub, ← mul_sub]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp m)

variable {B : Type} [CommRing B] [IsCNL B] (φ : Y n b S →+* B) [IsLocalHom φ] (h : ∀ a ∈ I0 n b S, φ a = 0)

def low : Y0 n b S →+* B := Ideal.Quotient.lift (I0 n b S) φ h

omit [IsCNL B] [IsLocalHom φ] in
theorem low_chars (i g) : low φ h ((Y0.chars n b S i g).1) = φ ((upt n b S).χ i g) := by
  rw [Y0.coe_chars]; exact Ideal.Quotient.lift_mk ..

omit [IsCNL B] [IsLocalHom φ] in
theorem ker_low {z : Point (Y n b S)} (hz : z.ker = RingHom.ker φ) : RingHom.ker (low φ h) = z.specialFibrePrime := by
  rw [Point.specialFibrePrime, hz]; exact Ideal.ker_quotient_lift φ h

theorem low_mem_max {a : Y0 n b S} (ha : a ∈ maximalIdeal (Y0 n b S)) : low φ h a ∈ maximalIdeal B := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have : low φ h (Ideal.Quotient.mk _ a) = φ a := Ideal.Quotient.lift_mk ..
  rw [this]
  exact fun hu => ha ((isUnit_of_map_unit φ a hu).map _)

include h in
theorem small_of {G : Type} {η : G → (Y0 n b S)ˣ} (he : ∀ a, (η a).1 - 1 ∈ maximalIdeal (Y0 n b S)) :
    Pt.Small p η ∧ Pt.Small p fun a => Units.map (low φ h).toMonoidHom (η a) := by
  refine ⟨⟨maximalIdeal _, inferInstance, by rw [Y0.p_eq]; exact zero_mem _, he⟩,
    maximalIdeal _, inferInstance, p_mem B φ, fun a => ?_⟩
  rw [Units.coe_map]
  change low φ h (η a).1 - 1 ∈ _
  rw [← map_one (low φ h), ← map_sub]
  exact low_mem_max φ h (he a)

theorem desc_small {χ : F.G →* (Y0 n b S)ˣ} (hh : S.Has χ) (he : ∀ g, (χ g).1 - 1 ∈ maximalIdeal (Y0 n b S)) (c : S.LevelClassGroup) :
    (S.desc χ c).1 - 1 ∈ maximalIdeal (Y0 n b S) := by
  rw [← S.toCl_out c, S.desc_toCl hh]; exact he _

theorem spots_eq {z : Point (Y n b S)} (hz : z.ker = RingHom.ker φ) (i l : Fin (n + 1)) :
    z.characterRatioPrimes i l = RingHom.ker (Pt.ofChr ((low φ h).comp (padicIntHom p _))
      ((Units.map (low φ h).toMonoidHom).comp (S.desc (Y0.chars n b S i / Y0.chars n b S l)))) := by
  have s := small_of φ h (desc_small (ArtinAllFieldsProofs.TripleLevelChange.div_has i l) (ArtinAllFieldsProofs.TripleLevelChange.div_sub_one i l))
  have m := Pt.ofChr_map (low φ h) (padicIntHom p (Y0 n b S)) (η := S.desc (Y0.chars n b S i / Y0.chars n b S l)) s.1 s.2
  rw [← m]
  change Ideal.comap (S.ev _) z.specialFibrePrime = _
  rw [← ker_low φ h hz]; rfl

theorem spots_congr (φ' : Y n b S →+* B) [IsLocalHom φ'] {z z' : Point (Y n b S)}
    (hz : z.ker = RingHom.ker φ) (hz' : z'.ker = RingHom.ker φ') (h0 : I0 n b S ≤ z.ker) (h0' : I0 n b S ≤ z'.ker)
    (e : ∀ i g, φ ((upt n b S).χ i g) = φ' ((upt n b S).χ i g)) : z.characterRatioPrimes = z'.characterRatioPrimes := by
  have h : ∀ a ∈ I0 n b S, φ a = 0 := fun a ha => RingHom.mem_ker.1 (hz ▸ h0 ha)
  have h' : ∀ a ∈ I0 n b S, φ' a = 0 := fun a ha => RingHom.mem_ker.1 (hz' ▸ h0' ha)
  funext i l
  rw [spots_eq φ h hz i l, spots_eq φ' h' hz' i l]
  refine congrArg RingHom.ker (congr (congrArg _ (padicInt_ringHom_ext_of_mem_maximalIdeal (p_mem B φ) _ _)) (MonoidHom.ext fun c => ?_))
  have u : ∀ j g, Units.map (low φ h).toMonoidHom (Y0.chars n b S j g) = Units.map (low φ' h').toMonoidHom (Y0.chars n b S j g) :=
    fun j g => Units.ext (((low_chars φ h j g).trans (e j g)).trans (low_chars φ' h' j g).symm)
  simp only [MonoidHom.comp_apply]
  rw [← S.toCl_out c, S.desc_toCl (ArtinAllFieldsProofs.TripleLevelChange.div_has i l), MonoidHom.div_apply, map_div, map_div, u, u]

omit [IsCNL B] [IsLocalHom φ] in
theorem exists_torus {z : Point (Y n b S)} (hz : z.ker = RingHom.ker φ) (hS : S.Large) (h0 : I0 n b S ≤ z.ker) :
    ∃ x : ArtinAllFields.Pt ℤ_[p] (S.Tor (n + 1)) B, (∀ g i, x.chr (S.glob i (S.toCl g)) = φ ((upt n b S).χ i g)) ∧
      S.eis ℤ_[p] _ ≤ RingHom.ker x ∧ S.ratios (RingHom.ker x) = z.characterRatioPrimes ∧ RingHom.ker x = z.specialFibrePrime.comap (Y0.torus n b S) := by
  have h : ∀ a ∈ I0 n b S, φ a = 0 := fun a ha => RingHom.mem_ker.1 (hz ▸ h0 ha)
  have hU := BaseChange₃.hypU_of_full hS.toFull
  have k : RingHom.ker ((Y0.torus n b S).map (low φ h)) = z.specialFibrePrime.comap (Y0.torus n b S) := by
    rw [← ker_low φ h hz]; rfl
  have has : ∀ i, S.Has (Y0.chars n b S i) := ArtinAllFieldsProofs.TripleLevelChange.chars_has
  have one : ∀ i g, (Y0.chars n b S i g).1 - 1 ∈ maximalIdeal (Y0 n b S) := ArtinAllFieldsProofs.TripleLevelChange.chars_sub_one
  obtain ⟨r, iu⟩ := Fld.Lev.ratios_sum hU (padicIntHom p (Y0 n b S)) has one z.specialFibrePrime
  have sm : Pt.Small p (S.sum (Y0.chars n b S)) :=
    ⟨maximalIdeal _, inferInstance, by rw [Y0.p_eq]; exact zero_mem _, fun t => Fld.Lev.sum_sub_one_mem has one t⟩
  refine ⟨(Y0.torus n b S).map (low φ h), fun g i => ?_, ?_, ?_, k⟩
  · have c : (Y0.torus n b S).chr = S.sum (Y0.chars n b S) := Pt.chr_ofChr _ sm
    have c1 := congrArg Units.val (DFunLike.congr_fun c (S.glob i (S.toCl g)))
    have g1 : S.sum (Y0.chars n b S) (S.glob i (S.toCl g)) = Y0.chars n b S i g :=
      (Fld.Lev.sum_emb (Y0.chars n b S) i (S.sec (S.toCl g))).trans (by rw [hU.artin_section, S.desc_toCl (has i)])
    rw [g1] at c1
    exact (congrArg (low φ h) c1).trans (low_chars φ h i g)
  · refine sup_le ?_ (iSup_le fun i => (iu i).trans fun a ha => ?_)
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
      rw [← map_natCast (low φ h), Y0.p_eq, map_zero]
    · exact RingHom.mem_ker.2 ((congrArg (low φ h) (RingHom.mem_ker.1 ha)).trans (map_zero _))
  · rw [k]; exact r

end ArtinAllFieldsProofs.DiagonalRingLocalPoints
