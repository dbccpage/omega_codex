import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPointDefs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TripleLevelChange
open ArtinSoluble ArtinSoluble.CA ArtinSoluble.Iwasawa IsLocalRing Module ArtinAllFields ArtinAllFields.Gal ArtinAllFields.BaseChange₃ ArtinAllFields.Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev}

theorem maximalIdeal_quotient_eq_map : maximalIdeal (Y0 n b S) = (maximalIdeal (Y n b S)).map (Ideal.Quotient.mk (I0 n b S)) := by
  refine le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun y hy => ?_)
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.mem_map_of_mem _ fun hu => hx (hu.map _)
  · intro hu
    obtain ⟨u, hu⟩ := (Ideal.Quotient.mk_surjective : Function.Surjective (Ideal.Quotient.mk (I0 n b S))) (hu.unit⁻¹ : (Y0 n b S)ˣ).1
    have : Ideal.Quotient.mk (I0 n b S) (y * u - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hu, IsUnit.mul_val_inv, sub_self]
    have := I0_le_max (Ideal.Quotient.eq_zero_iff_mem.1 this)
    exact (maximalIdeal.isMaximal (Y n b S)).ne_top ((Ideal.eq_top_iff_one (maximalIdeal (Y n b S))).2
      (by simpa using sub_mem ((maximalIdeal (Y n b S)).mul_mem_right u hy) this))

theorem natCast_mem_maximalIdeal_quotient : (p : Y0 n b S) ∈ maximalIdeal (Y0 n b S) := by rw [Y0.p_eq]; exact zero_mem _

theorem chars_sub_one (i : Fin (n + 1)) (g : F.G) : (Y0.chars n b S i g : Y0 n b S) - 1 ∈ maximalIdeal _ := by
  have h := (isLocPt_universalPoint n b S).mem (.y g i i)
  rw [maximalIdeal_quotient_eq_map, Y0.coe_chars, ← map_one (Ideal.Quotient.mk (I0 n b S)), ← map_sub]
  exact Ideal.mem_map_of_mem _ (by simpa [GPt.coord, Frame.o, GPt.χ] using h)

theorem chars_has (i : Fin (n + 1)) : S.Has (Y0.chars n b S i) := by
  refine S.has_of_adic (maximalIdeal _) natCast_mem_maximalIdeal_quotient (chars_sub_one i) (fun k => ?_) fun w hw g hg => Units.ext ?_
  · refine ((isCont_self_iff.1 ((isLocPt_universalPoint n b S).cont_y i i) k 1)).mono fun g hg => ?_
    rw [maximalIdeal_quotient_eq_map, ← Ideal.map_pow, Y0.coe_chars, ← map_one (Ideal.Quotient.mk (I0 n b S)), ← map_sub]
    refine Ideal.mem_map_of_mem _ ?_
    simpa [GPt.χ, (isLocPt_universalPoint n b S).one] using hg
  · rw [Y0.coe_chars, GPt.χ, (isLocPt_universalPoint n b S).unr g ⟨w, hw, hg⟩]; simp

theorem div_has (i l : Fin (n + 1)) : S.Has (Y0.chars n b S i / Y0.chars n b S l) :=
  fun g hg => by simp [chars_has i g hg, chars_has l g hg]

theorem units_div_sub_one {R : Type} [CommRing R] {J : Ideal R} {a c : Rˣ} (ha : (a : R) - 1 ∈ J) (hc : (c : R) - 1 ∈ J) :
    ((a / c : Rˣ) : R) - 1 ∈ J := by
  have e : ((a / c : Rˣ) : R) - 1 = (↑c⁻¹ : R) * (((a : R) - 1) - ((c : R) - 1)) := by
    rw [div_eq_mul_inv, Units.val_mul, mul_sub, mul_sub, mul_sub, Units.inv_mul]; ring
  rw [e]; exact Ideal.mul_mem_left _ _ (sub_mem ha hc)

theorem div_sub_one (i l : Fin (n + 1)) (g : F.G) :
    ((Y0.chars n b S i / Y0.chars n b S l) g : Y0 n b S) - 1 ∈ maximalIdeal _ :=
  units_div_sub_one (chars_sub_one i g) (chars_sub_one l g)

theorem desc_small {ℓ : F.G →* (Y0 n b S)ˣ} {V : F.Lev} (h : V.Has ℓ) (h1 : ∀ g, (ℓ g : Y0 n b S) - 1 ∈ maximalIdeal _) :
    Pt.Small p (V.desc ℓ) :=
  ⟨maximalIdeal _, inferInstance, natCast_mem_maximalIdeal_quotient, fun c => by rw [← V.toCl_out c, V.desc_toCl h]; exact h1 _⟩

theorem ev_of (i l : Fin (n + 1)) (g : F.G) :
    S.ev (Y0.chars n b S i / Y0.chars n b S l) (Iwasawa.of ℤ_[p] (S.toCl g)) = ((Y0.chars n b S i / Y0.chars n b S l) g : Y0 n b S) := by
  rw [Lev.ev, Pt.ofChr_of _ (desc_small (div_has i l) (div_sub_one i l)), S.desc_toCl (div_has i l)]

theorem I0_le_comap (h : S ≤ T) : I0 n b T ≤ (I0 n b S).comap (lower n b h) := by
  refine Ideal.span_le.2 (Set.insert_subset ?_ ?_)
  · change lower n b h (p : Y n b T) ∈ I0 n b S
    rw [map_natCast]; exact Ideal.subset_span (Set.mem_insert _ _)
  · rintro _ ⟨j, rfl⟩; change lower n b h ((upt n b T).t j) ∈ I0 n b S
    rw [lower_t]; exact Ideal.subset_span (.inr ⟨j, rfl⟩)

def lower0 (h : S ≤ T) : Y0 n b T →+* Y0 n b S := Ideal.quotientMap _ (lower n b h) (I0_le_comap h)

theorem lower0_chars (h : S ≤ T) (i : Fin (n + 1)) :
    (Units.map (lower0 h).toMonoidHom).comp (Y0.chars n b T i) = Y0.chars n b S i := by
  ext g
  change lower0 h (Y0.chars n b T i g).1 = _
  rw [Y0.coe_chars, Y0.coe_chars, lower0, Ideal.quotientMap_mk, ← universalPoint_map_lower (n := n) (b := b) h]
  rfl

theorem ev_down (h : S ≤ T) (i l : Fin (n + 1)) :
    (S.ev (Y0.chars n b S i / Y0.chars n b S l)).comp (down h) = (lower0 h).comp (T.ev (Y0.chars n b T i / Y0.chars n b T l)) := by
  have e : ∀ g, (lower0 h) ((Y0.chars n b T i / Y0.chars n b T l) g : (Y0 n b T)ˣ).1 = ((Y0.chars n b S i / Y0.chars n b S l) g).1 :=
    fun g => by
      rw [← lower0_chars h i, ← lower0_chars h l]
      exact congrArg Units.val ((Units.map (lower0 (n := n) (b := b) h).toMonoidHom).map_div _ _)
  have hS := desc_small (div_has i l) (div_sub_one (S := S) (b := b) i l)
  have hT := desc_small (div_has i l) (div_sub_one (S := T) (b := b) i l)
  have sm : Pt.Small p ((S.desc (Y0.chars n b S i / Y0.chars n b S l)).comp (Lev.lower h).toMonoidHom) := hS.comp _
  refine (Pt.ofChr_eq (padicIntHom p _) sm (y := (S.ev _).comp (down h)) (fun a => ?_) fun a => ?_).trans
    (Pt.ofChr_eq (padicIntHom p _) sm (y := (lower0 h).comp (T.ev _)) (fun a => ?_) fun a => ?_).symm
  · simp [Lev.ev, down]
  · simp [Lev.ev, down, Pt.ofChr_of _ hS]
  · rw [RingHom.comp_apply, Lev.ev, Pt.ofChr_algebraMap, map_padicIntHom₂]
  · obtain ⟨g, rfl⟩ := toCl_surjective _ _ a
    rw [RingHom.comp_apply, ev_of, e]
    refine congrArg Units.val ((S.desc_toCl (div_has i l) g).symm.trans (congrArg _ ?_))
    simpa [cl] using (Cl.map_cl (K := F.G) (le_refl _) (show S.set ⊆ T.set from h) g.2).symm

variable {z : Point (Y n b S)} (h0 : I0 n b S ≤ z.ker)

include h0
abbrev quotientValueHom : Y0 n b S →+* z.k := Ideal.Quotient.lift (I0 n b S) z.f h0

theorem quotientValueHom_mk (y : Y n b S) : quotientValueHom h0 (Ideal.Quotient.mk (I0 n b S) y) = z.f y := rfl

theorem ker0_eq_ker_quotientValueHom : z.specialFibrePrime = RingHom.ker (quotientValueHom h0) := by
  ext x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Point.specialFibrePrime, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective, RingHom.mem_ker, quotientValueHom_mk]
  refine ⟨fun ⟨a, ha, e⟩ => ?_, fun h => ⟨y, h, rfl⟩⟩
  have := h0 (Ideal.Quotient.eq.1 e)
  simpa [z.mem_ker.1 ha] using z.mem_ker.1 this

def pointCharacter₂ (i : Fin (n + 1)) : F.G →* z.kˣ := (Units.map (quotientValueHom h0).toMonoidHom).comp (Y0.chars n b S i)

theorem pointCharacter₂_val (i : Fin (n + 1)) (g : F.G) : (pointCharacter₂ h0 i g : z.k) = z.pt.χ i g := by
  change quotientValueHom h0 (Y0.chars n b S i g).1 = _
  rw [Y0.coe_chars, quotientValueHom_mk]
  rfl

theorem mem_spots {i l : Fin (n + 1)} {a : S.Λ} :
    a ∈ z.characterRatioPrimes i l ↔ quotientValueHom h0 (S.ev (Y0.chars n b S i / Y0.chars n b S l) a) = 0 := by
  rw [← RingHom.mem_ker, ← ker0_eq_ker_quotientValueHom h0]; rfl

theorem spots_at' (h : S ≤ T) (i l : Fin (n + 1)) : (z.at h).characterRatioPrimes i l = (z.characterRatioPrimes i l).comap (down h) := by
  have hT : I0 n b T ≤ (z.at h).ker := (I0_le_comap h).trans (Ideal.comap_mono h0)
  ext a
  rw [Ideal.mem_comap, mem_spots hT, mem_spots h0]
  rw [← RingHom.comp_apply (S.ev _) (down h), ev_down h i l, RingHom.comp_apply]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (T.ev (Y0.chars n b T i / Y0.chars n b T l) a)
  rw [← hy]
  rfl

omit h0 in
theorem dec_iff {v : F.Prime} {g : F.G} : g ∈ Dec v ↔ ↑g ∈ v.D :=
  ⟨fun h => Subgroup.mem_inf.2 ⟨h, g.2⟩, fun h => (Subgroup.mem_inf.1 h).1⟩

theorem collides_spots' (i l : Fin (n + 1)) (w : Place p) :
    S.Collides (z.characterRatioPrimes i l) w ↔ ∀ g ∈ Dec (F.prime w), z.pt.χ i g = z.pt.χ l g := by
  have key : ∀ g, Iwasawa.of ℤ_[p] (S.toCl g) - 1 ∈ z.characterRatioPrimes i l ↔ pointCharacter₂ h0 i g = pointCharacter₂ h0 l g := fun g => by
    rw [mem_spots h0, map_sub, map_one, map_sub, map_one, ev_of, sub_eq_zero]
    rw [show quotientValueHom h0 ((Y0.chars n b S i / Y0.chars n b S l) g).1 = ((pointCharacter₂ h0 i g / pointCharacter₂ h0 l g : z.kˣ) : z.k) from
      congrArg Units.val ((Units.map (quotientValueHom h0).toMonoidHom).map_div _ _), Units.val_eq_one, div_eq_one]
  simp only [Lev.Collides, key, ← pointCharacter₂_val h0, Units.val_inj]
  let m : F.G := ⟨F.mover w, F.mover_mem w⟩
  have cj : ∀ j g, pointCharacter₂ h0 j (m * g * m⁻¹) = pointCharacter₂ h0 j g := fun j g => by
    rw [map_mul, map_mul, map_inv, mul_comm (pointCharacter₂ h0 j m), mul_inv_cancel_right]
  refine ⟨fun H g hg => ?_, fun H g hg => ?_⟩
  · have e : m * (m⁻¹ * g * m) * m⁻¹ = g := by group
    rw [← e, cj, cj]
    refine H _ (Subgroup.mem_inf.1 ((Lev.mover_conj_mem (F := F)).1 ?_)).1
    have e' := congrArg Subtype.val e
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at e' ⊢
    rw [e']; exact dec_iff.1 hg
  · rw [← cj i, ← cj l]
    exact H _ (dec_iff.2 ((Lev.mover_conj_mem (F := F)).2 ⟨hg, g.2⟩))

theorem spares' {i l : Fin (n + 1)} (hδ : ∀ v j g, z.pt.δ v j g = z.pt.χ j g) (h : z.IsApartAtNewDeepPrimes T) (ne : i ≠ l) :
    Spares S T (z.characterRatioPrimes i l) := by
  intro w hT hS hc
  have := (h (F.prime w) (Finset.mem_sdiff.2 ⟨T.prime_mem_primes.2 hT, fun e => hS (S.prime_mem_primes.1 e)⟩)).2 {i} {l} rfl
    fun g hg _ => by simpa [hδ] using (collides_spots' h0 i l w).1 hc g hg
  exact ne (Finset.singleton_inj.1 this)

variable {I : S.primes → Finset (Fin (n + 1))}

omit h0 in
theorem torusElementOfFamily_loc (v : S.primes) (a : 𝔾 p) (i : Fin (n + 1)) :
    S.torusElementOfFamily I (S.loc v.1.place a) i = if i ∈ I v then S.loc v.1.place a else 1 := by
  change S.part {u | i ∈ I u} _ = _
  refine S.ext_proj fun u => ?_
  rw [Lev.proj_part]
  by_cases e : u = v
  · subst e; by_cases hi : i ∈ I u <;> simp [hi]
  · have z1 : S.proj u (S.loc v.1.place a) = 1 := by
      rw [Lev.loc_place]; exact S.proj_incl_of_ne (Subtype.coe_ne_coe.2 e) _
    split_ifs <;> simp [z1]

omit h0 in
theorem sum_small : Pt.Small p (S.sum (Y0.chars n b S)) :=
  ⟨maximalIdeal _, inferInstance, natCast_mem_maximalIdeal_quotient, Lev.sum_sub_one_mem chars_has chars_sub_one⟩

variable (I) in
def famChar : S.H →* z.kˣ := (Units.map (quotientValueHom h0).toMonoidHom).comp ((S.sum (Y0.chars n b S)).comp (S.torusElementOfFamily I))

theorem famChar_loc (v : S.primes) (g : F.G) (hg : g ∈ Dec v.1) :
    (famChar h0 I (S.loc v.1.place g) : z.k) = ∏ i ∈ I v, z.pt.χ i g := by
  have e : S.sum (Y0.chars n b S) (S.torusElementOfFamily I (S.loc v.1.place g)) = ∏ i ∈ I v, Y0.chars n b S i g := by
    rw [Lev.Sd.sum_apply, ← Finset.prod_subset (Finset.subset_univ (I v)) fun i _ hi => by rw [torusElementOfFamily_loc, if_neg hi, map_one, map_one]]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [torusElementOfFamily_loc, if_pos hi, S.artin_loc (S.mem_primes.1 v.2) g hg, S.desc_toCl (chars_has i)]
  rw [famChar, MonoidHom.comp_apply, MonoidHom.comp_apply, e, map_prod, Units.coe_prod]
  exact Finset.prod_congr rfl fun i _ => pointCharacter₂_val h0 i g

theorem contributes_iff_famChar : z.Contributes I ↔ S.IsFamily I ∧ ∀ a ∈ S.U, famChar h0 I a = 1 := by
  refine and_congr_right fun _ => ?_
  rw [ker0_eq_ker_quotientValueHom h0, Lev.famIdeal, Iwasawa.augIdeal, Ideal.span_le]
  simp only [Set.image_image, Set.image_subset_iff]
  refine forall₂_congr fun a _ => ?_
  rw [← Units.val_eq_one, ← sub_eq_zero]
  simp [Y0.torus, Pt.ofChr_of _ sum_small, famChar]

theorem contributes_of {ω : F.G →* z.k} (hH : S.Has ω.toHomUnits) (hI : S.IsFamily I)
    (e : ∀ (v : S.primes), ∀ g ∈ Dec v.1, ω g = ∏ i ∈ I v, z.pt.χ i g) : z.Contributes I := by
  refine (contributes_iff_famChar h0).2 ⟨hI, fun a ha => ?_⟩
  have : famChar h0 I = (S.desc ω.toHomUnits).comp S.art.toMonoidHom := S.hom_ext fun w hw a ha => by
    let v : S.primes := ⟨F.prime w, S.prime_mem_primes.2 hw⟩
    have hm := (Lev.mover_conj_mem (F := F)).2 ha
    let g : F.G := ⟨_, mul_mem (mul_mem (F.mover_mem w) ha.2) (inv_mem (F.mover_mem w))⟩
    have el : S.loc w a = S.loc v.1.place g := by
      rw [show v.1.place = F.mover w • w from (F.mover_smul w).symm]; exact (S.loc_smul (F.mover_mem w)).symm
    rw [el]
    refine Units.ext ?_
    rw [famChar_loc h0 v g (dec_iff.2 hm), ← e v g (dec_iff.2 hm), MonoidHom.comp_apply]
    change ω g = (S.desc ω.toHomUnits (S.art (S.loc v.1.place g)) : z.k)
    rw [S.artin_loc (S.mem_primes.1 v.2) g (Subgroup.mem_inf.1 hm).1, S.desc_toCl hH]; rfl
  rw [this, MonoidHom.comp_apply]
  change S.desc _ (S.art a) = 1
  rw [S.mem_U.1 ha, map_one]

theorem exists_global (hU : S.HasSplitArtinAndInjectiveUnits) (hc : z.Contributes I) : ∃ ω : F.G →* z.k, S.Has (ω.toHomUnits) ∧ IsCont (Y n b S) ω ∧
    ∀ (v : S.primes), ∀ g ∈ Dec v.1, ω g = ∏ i ∈ I v, z.pt.χ i g := by
  let η : S.LevelClassGroup →* (Y0 n b S)ˣ := ((S.sum (Y0.chars n b S)).comp (S.torusElementOfFamily I)).comp S.sec.toMonoidHom
  let ω : F.G →* z.k := (Units.coeHom z.k).comp ((Units.map (quotientValueHom h0).toMonoidHom).comp (η.comp S.toCl.toMonoidHom))
  have hk := ((contributes_iff_famChar h0).1 hc).2
  refine ⟨ω, fun g hg => Units.ext ?_, ?_, fun v g hg => ?_⟩
  · change ω g = 1
    simp only [ω, MonoidHom.comp_apply]
    rw [show S.toCl.toMonoidHom g = 1 from (QuotientGroup.eq_one_iff g).2 hg]
    simp
  · have hc : AdicCont (maximalIdeal (Y0 n b S)) η :=
      .of_sub_one_mem natCast_mem_maximalIdeal_quotient fun c => Lev.sum_sub_one_mem chars_has chars_sub_one _
    refine ⟨Submodule.span _ {1}, Submodule.fg_span_singleton 1, fun g => ?_, fun k g => ?_⟩
    · obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (η (S.toCl g)).1
      refine Submodule.mem_span_singleton.2 ⟨y, ?_⟩
      change z.f y * 1 = quotientValueHom h0 (η (S.toCl g)).1
      rw [mul_one, ← hy, quotientValueHom_mk]
    · obtain ⟨U, hU⟩ := hc k
      have : ∀ᶠ g' in nhds g, S.toCl (g⁻¹ * g') ∈ U :=
        (S.toCl.continuous.comp (continuous_const.mul continuous_id)).continuousAt.eventually
          (U.isOpen.mem_nhds (by simp [one_mem]))
      refine this.mono fun g' hg' => ?_
      have := hU _ hg'
      rw [maximalIdeal_quotient_eq_map, ← Ideal.map_pow] at this
      have hm : ((η (S.toCl g')).1 - (η (S.toCl g)).1) ∈ Ideal.map (Ideal.Quotient.mk (I0 n b S)) (maximalIdeal (Y n b S) ^ k) := by
        have e : η (S.toCl g') = η (S.toCl g) * η (S.toCl (g⁻¹ * g')) := by rw [← map_mul, ← map_mul, mul_inv_cancel_left]
        rw [e, Units.val_mul, ← mul_sub_one]; exact Ideal.mul_mem_left _ _ this
      obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hm
      rw [show ω g' - ω g = y • (1 : z.k) from ?_, ringJacobson_eq_maximalIdeal]
      · exact Submodule.smul_mem_smul hy (Submodule.mem_span_singleton_self _)
      · change quotientValueHom h0 (η (S.toCl g')).1 - quotientValueHom h0 (η (S.toCl g)).1 = z.f y * 1
        rw [mul_one, ← map_sub, ← e, quotientValueHom_mk]
  · rw [← famChar_loc h0 v g hg]
    change ((Units.map (quotientValueHom h0).toMonoidHom) (η (S.toCl g)) : z.k) = _
    refine congrArg Units.val ?_
    change famChar h0 I (S.sec (S.toCl g)) = _
    rw [← div_eq_one, ← map_div]
    refine hk _ (S.mem_U.2 ?_)
    rw [map_div, hU.artin_section, S.artin_loc (S.mem_primes.1 v.2) g hg, div_self']

end ArtinAllFieldsProofs.TripleLevelChange
