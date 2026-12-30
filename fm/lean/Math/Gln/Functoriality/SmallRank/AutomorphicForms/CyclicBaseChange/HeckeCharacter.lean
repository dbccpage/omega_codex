import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.UnramifiedHeckeCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.VirtualAtSplitPlaces
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicTranslation
section
open NumberField IsDedekindDomain Filter Topology WithZero
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL TotallyRealAndCMFunctoriality TotallyRealAndCMFunctoriality.CharacterBounds
variable {F L : Fld} [NumberField F] [NumberField L]
lemma exists_xi' {d r : ℕ} (hr : r.Prime) (Q : Fin d → Ideal Zb) (hQ : ∀ j, (Q j).IsMaximal)
    (inj : ∀ i j, (Q i).under (𝓞 L) = (Q j).under (𝓞 L) → i = j) (c : Fin d → ZMod r) :
    ∃ (ξ : Gal L →* Multiplicative (ZMod r)) (N : Fld), FiniteDimensional ℚ N ∧
      (∀ g : Gal L, (g : G) ∈ Gal N → ξ g = 1) ∧
      ∀ j (g : Gal L), IsFrob L (Q j) g → ξ g = Multiplicative.ofAdd (c j) := by
  let v : Fin d → HeightOneSpectrum (𝓞 L) := fun j => (ptk L (Q j) (hQ j)).v
  obtain ⟨ξ, N, hN, h0, h1, -⟩ := WeilDeligneTheory.B.grunwald_character_exists (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) ClassFieldsTheory.classFieldTheory_of_reciprocity.gr (hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) hr
    (Finset.univ.image v) (∏ j, (lg (v j) r (c j)).comp (evI (v j))) (by
      have : ∀ᶠ a : IdeleGroup₄ L in 𝓝 1, ∀ j, ∃ y, evI (v j) a = y ^ r := eventually_all.2 fun j =>
        (continuous_ideleComponent₄ _).continuousAt.eventually (by rw [map_one]; exact pow_nhds (v j) hr.ne_zero)
      filter_upwards [this] with a h
      rw [MonoidHom.finsetProd_apply]
      refine Finset.prod_eq_one fun j _ => ?_
      obtain ⟨y, e⟩ := h j
      rw [MonoidHom.comp_apply, e, map_pow]; exact pow_r _)
  refine ⟨ξ, N, hN, h0, fun j g hg => ?_⟩
  let x := ptk L (Q j) (hQ j)
  obtain ⟨a, ha⟩ := exists_isLocalIdeleAtFinitePlace (v j) (weilReciprocityMap x ⟨g, frob_W hg⟩)
  refine (h1 (v j) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Q j) (hQ j) x.ov ⟨g, frob_W hg⟩ g a
    rfl ha).trans ?_
  rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single j (fun i _ hi => by
    rw [MonoidHom.comp_apply, ha.ne fun e => hi (inj i j (congrArg HeightOneSpectrum.asIdeal e)), map_one])
    (by simp), MonoidHom.comp_apply, ha.self]
  have e := WeilDeligneTheory.F.rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity x ⟨g, frob_W hg⟩
  rw [show deg x.k x.P g = 1 from (weil.ker x g (frob_W hg)).2.2 hg] at e
  show Multiplicative.ofAdd (c j * (log (Valued.v (weilReciprocityMap x ⟨g, frob_W hg⟩ : x.K)) : ℤ)) = _
  rw [e]; simp
lemma exists_chi' (hG : GalOver F L) {d : ℕ} {s : Fin d → G} (hs : Trans F L s) :
    ∃ (χ : Gal L →* ℂˣ) (N : Fld) (g : G) (ζ : Fin d → ℂ), FiniteDimensional ℚ N ∧ GalOver F N ∧ L ≤ N ∧
      (∀ g : Gal L, (g : G) ∈ Gal N → χ g = 1) ∧ g ∈ Gal L ∧ (Function.Injective fun j => ζ j ^ 2) ∧
      (∀ j, ‖ζ j‖ = 1) ∧ ∀ j (a : Gal L), (a : G) = s j * g * (s j)⁻¹ → (χ a⁻¹ : ℂ) = ζ j := by
  have W := weil
  obtain ⟨P, hP, -, hI, g, hg, hgL⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ F L inferInstance hG 1 (one_mem _) ∅ (by simp)
  have gL : g ∈ Gal L := by simpa using hgL
  have sp : SplitAt P F L := split_of W hP hI hg gL
  obtain ⟨r, hdr, hr⟩ := Nat.exists_infinite_primes (d + 3)
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨ξ, N, hN, h0, h1⟩ := exists_xi' (L := L) hr (fun j => s j • P) (fun j => smul_max hP _)
    (fun i j e => by
      have := smul_max hP (s i)
      have := smul_max hP (s j)
      obtain ⟨t, ht, e⟩ := trans_primes L _ _ e
      have m : (s j)⁻¹ * t * s i ∈ Gal L := sp ⟨by
        show _ • P = P
        rw [mul_smul, mul_smul, ← e, inv_smul_smul],
        (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem (hs.1 j)) (Gal_anti hG.1 ht)) (hs.1 i)⟩
      have m' : s i * (s j)⁻¹ ∈ Gal L := by
        have := mul_mem (inv_mem ht) (hG.2 _ (hs.1 j) _ m)
        simpa [mul_assoc] using this
      exact (hs.2 _ (hs.1 i)).unique (by simp) m') fun j => -(j.val : ZMod r)
  obtain ⟨N', hN', le, nm⟩ := exists_normal (N ⊔ L)
  let e : Multiplicative (ZMod r) →* ℂˣ := Circle.toUnits.comp (ZMod.toCircle (N := r)).toMonoidHom
  refine ⟨e.comp ξ, N', g, fun j => ZMod.toCircle (j.val : ZMod r), hN',
    ⟨hG.1.trans (le_sup_right.trans le), fun a _ => nm a⟩, le_sup_right.trans le,
    fun a ha => by rw [MonoidHom.comp_apply, h0 a (Gal_anti (le_sup_left.trans le) ha), map_one], gL,
    fun i j h => ?_, fun j => Circle.norm_coe _, fun j a ha => ?_⟩
  · simp only [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow] at h
    have h2 := ZMod.injective_toCircle (Circle.coe_injective h)
    have : (2 : ZMod r) ≠ 0 := fun e => by
      have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 r).1 (by exact_mod_cast e))
      omega
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at h2
    have h3 := congrArg ZMod.val (mul_left_cancel₀ this h2)
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at h3
    exact Fin.ext h3
  · have f : IsFrob L (s j • P) a := ha ▸ frob_up W hG.1 (smul_max hP _) (WeilDeligneTheory.IsFrob.conj hg (hs.1 j))
      (ha ▸ a.2)
    rw [MonoidHom.comp_apply, map_inv, h1 j a f, ← ofAdd_neg, neg_neg]
    rfl
theorem val_unif {E L : Fld} [NumberField E] {χ : Gal E →* ℂˣ} {η : Hecke E} (hc : Continuous χ) (a : IsArt χ η)
    (h : ∀ g : Gal E, (g : G) ∈ Gal L → χ g = 1) {Q : Ideal Zb} (hQ : Q.IsMaximal) (hI : LocalInertiaGroup E Q ≤ Gal L)
    {φ : Gal E} (hφ : IsFrob E Q φ) :
    ((η.loc (PolarisedDeformation.pt E Q hQ).v (SymplecticTransfer.unif (PolarisedDeformation.pt E Q hQ).v) : ℂˣ) : ℂ) = (χ φ⁻¹ : ℂˣ) := by
  have ur : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (η.loc (PolarisedDeformation.pt E Q hQ).v) := fun u hu => by
    obtain ⟨g, rfl⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity (PolarisedDeformation.pt E Q hQ) u
    have e : ‖((weilReciprocityMap (PolarisedDeformation.pt E Q hQ) g : (PolarisedDeformation.pt E Q hQ).Kˣ) : (PolarisedDeformation.pt E Q hQ).K)‖ = SymplecticTransfer.qv (PolarisedDeformation.pt E Q hQ).v ^ (-(-deg (PolarisedDeformation.pt E Q hQ).k (PolarisedDeformation.pt E Q hQ).P g)) := by
      rw [neg_neg]; exact SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.F.rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity (PolarisedDeformation.pt E Q hQ) g)
    have d0 : deg (PolarisedDeformation.pt E Q hQ).k (PolarisedDeformation.pt E Q hQ).P g = 0 := by
      rw [hu, neg_neg] at e
      have q1 := SymplecticTransfer.one_lt_residueCard₇ (PolarisedDeformation.pt E Q hQ).v
      exact (zpow_eq_one_iff_right₀ (by linarith) q1.ne').1 e.symm
    have gi : (g : G) ∈ LocalInertiaGroup (PolarisedDeformation.pt E Q hQ).k (PolarisedDeformation.pt E Q hQ).P := (WeilDeligneTheory.weil.ker _ _ g.2).1.1 d0
    have gE : (g : G) ∈ Gal E := (Subgroup.mem_inf.1 gi).2
    have l := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.reciprocityChar_loc_eq_artinChar hc a hQ (g : G) g.2 gE
    rw [h ⟨g, gE⟩ (hI gi), chQ, subgroupExtendByZero_of_mem₂ _ g.2] at l
    exact Units.ext l
  have m : (φ : G) ∈ (PolarisedDeformation.pt E Q hQ).W := frob_W hφ
  have e1 : ‖((weilReciprocityMap (PolarisedDeformation.pt E Q hQ) ⟨φ, m⟩ : (PolarisedDeformation.pt E Q hQ).Kˣ) : (PolarisedDeformation.pt E Q hQ).K)‖ = SymplecticTransfer.qv (PolarisedDeformation.pt E Q hQ).v := by
    have := SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.F.rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity (PolarisedDeformation.pt E Q hQ) ⟨φ, m⟩)
    rw [show deg (PolarisedDeformation.pt E Q hQ).k (PolarisedDeformation.pt E Q hQ).P (φ : G) = 1 from (weil.ker _ _ m).2.2 hφ, zpow_one] at this
    exact this
  have e2 := ur (weilReciprocityMap (PolarisedDeformation.pt E Q hQ) ⟨φ, m⟩ * SymplecticTransfer.unif (PolarisedDeformation.pt E Q hQ).v) (by
    have q0 := (SymplecticTransfer.one_lt_residueCard₇ (PolarisedDeformation.pt E Q hQ).v).trans' one_pos
    rw [Units.val_mul, norm_mul, SymplecticTransfer.norm_unif]
    erw [e1]
    exact mul_inv_cancel₀ q0.ne')
  have l := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.reciprocityChar_loc_eq_artinChar hc a hQ (φ : G) m φ.2
  rw [chQ, subgroupExtendByZero_of_mem₂ _ m] at l
  rw [map_mul] at e2
  have e3 : η.loc (PolarisedDeformation.pt E Q hQ).v (SymplecticTransfer.unif (PolarisedDeformation.pt E Q hQ).v) = (η.loc (PolarisedDeformation.pt E Q hQ).v (weilReciprocityMap (PolarisedDeformation.pt E Q hQ) ⟨φ, m⟩))⁻¹ :=
    eq_inv_of_mul_eq_one_right e2
  rw [e3, map_inv, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
  exact congrArg _ l
end UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
variable {k k' M N : Fld} [NumberField k] [NumberField k'] [NumberField M] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem gal_cyc (C : CycExt k k' d s σ η) : GalOver k k' := ⟨C.le, fun a ha g hg => by
  obtain ⟨ξ, h, -⟩ := C.hom
  have mg := Gal_anti C.le hg
  exact (h ⟨_, mul_mem (mul_mem ha mg) (inv_mem ha)⟩).1 (by
    rw [show (⟨a * g * a⁻¹, mul_mem (mul_mem ha mg) (inv_mem ha)⟩ : Gal k) = ⟨a, ha⟩ * ⟨g, mg⟩ * ⟨a, ha⟩⁻¹ from Subtype.ext rfl,
      map_mul, map_mul, (h ⟨g, mg⟩).2 hg, map_inv, mul_one, mul_inv_cancel])⟩
theorem s_notMem (C : CycExt k k' 2 s σ η) : s ∉ Gal k' := fun m => by
  obtain ⟨ξ, h, e⟩ := C.hom
  have := (h ⟨s, C.mem⟩).2 m
  rw [e] at this
  exact absurd (congrArg Multiplicative.toAdd this) (by decide)
theorem exists_t' (C : CycExt k k' 2 s σ η) (dj : LinearlyDisjointFromGalois k k' N) (g : G) : ∃ t ∈ Gal N, g * t ∉ Gal k' := by
  by_cases m : g ∈ Gal k'
  · obtain ⟨h, hh, e⟩ := dj s C.mem
    refine ⟨h⁻¹ * s, e, fun c => s_notMem C ?_⟩
    have := mul_mem (mul_mem hh (inv_mem m)) c
    simpa [mul_assoc] using this
  · exact ⟨1, one_mem _, by simpa using m⟩
theorem vals (gal : GalOver k M) (hGN : GalOver k N) (le : M ≤ N) {d : ℕ} {s : Fin d → G} (hs : TotallyRealAndCMFunctoriality.Trans k M s)
    {χ : Gal M →* ℂˣ} {ϑ : Hecke M} (hc : Continuous χ) (art : IsArt χ ϑ) (h0 : ∀ g : Gal M, (g : G) ∈ Gal N → χ g = 1)
    {ζ : Fin d → ℂ} (inj : Function.Injective fun j => ζ j ^ 2) {g : G} (gM : g ∈ Gal M)
    (hζ : ∀ j (a : Gal M), (a : G) = s j * g * (s j)⁻¹ → (χ a⁻¹ : ℂ) = ζ j) {P : Ideal Zb} (hP : P.IsMaximal)
    (hI : LocalInertiaGroup k P ≤ Gal N) {φ : G} (hφ : IsFrob k P φ) {a : G} (ha : a ∈ Gal k) (e : φ⁻¹ * (a * g * a⁻¹) ∈ Gal N)
    (v : AutomorphicTensorProduct.Pl k) (ho : P.under (𝓞 k) = v.asIdeal) : φ ∈ Gal M ∧ ∀ w ∈ ov gal.1 v, ∀ w' ∈ ov gal.1 v, w ≠ w' →
      (lch ϑ w (SymplecticTransfer.unif w) : ℂ) ^ 2 ≠ (lch ϑ w' (SymplecticTransfer.unif w') : ℂ) ^ 2 := by
  have φM : φ ∈ Gal M := by
    have := mul_mem (gal.2 a ha g gM) (inv_mem (Gal_anti le e))
    simpa [mul_assoc] using this
  refine ⟨φM, ?_⟩
  obtain ⟨p, hp⟩ := TotallyRealAndCMFunctoriality.CharacterBounds.exists_perm hs ha
  have mx : ∀ j, (s j • P).IsMaximal := fun j => WeilDeligneTheory.max_smul _ hP
  have vj : ∀ j, ((ϑ.loc (PolarisedDeformation.pt M (s j • P) (mx j)).v (SymplecticTransfer.unif (PolarisedDeformation.pt M (s j • P) (mx j)).v) : ℂˣ) : ℂ) = ζ (p j) := fun j => by
    have m := gal.2 _ (hs.1 j) _ φM
    have fr : IsFrob M (s j • P) (s j * φ * (s j)⁻¹) :=
      TotallyRealAndCMFunctoriality.CharacterBounds.frob_up weil gal.1 (mx j) (WeilDeligneTheory.IsFrob.conj hφ (hs.1 j)) m
    have hIj : LocalInertiaGroup M (s j • P) ≤ Gal N := fun x hx => by
      have a1 : (s j)⁻¹ * x * s j ∈ LocalInertiaGroup k P := Subgroup.mem_inf.2 ⟨mem_Ine_smul.1 (by simpa [mul_assoc] using (Subgroup.mem_inf.1 hx).1),
        (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem (hs.1 j)) (Gal_anti gal.1 (Subgroup.mem_inf.1 hx).2)) (hs.1 j)⟩
      have := hGN.2 _ (hs.1 j) _ (hI a1)
      simpa [mul_assoc] using this
    rw [val_unif hc art h0 (mx j) hIj (φ := ⟨_, m⟩) fr]
    let b : Gal M := ⟨_, gal.2 _ (hs.1 (p j)) _ gM⟩
    let t : Gal M := ⟨_, hp j⟩
    rw [← hζ (p j) b rfl]
    have := h0 ((⟨_, m⟩ : Gal M)⁻¹ * (t * b * t⁻¹)) (by
      have := hGN.2 _ (hs.1 j) _ e
      convert this using 1
      simp [t, b, mul_assoc])
    rw [map_mul, map_mul, map_mul, map_inv χ t, mul_inv_cancel_comm, mul_eq_one_iff_eq_inv] at this
    rw [this, map_inv]
  have surj : ∀ w ∈ ov gal.1 v, ∃ j, w = (PolarisedDeformation.pt M (s j • P) (mx j)).v := fun w hw => by
    have hu := BaseChangeAndInduction.mem_placesOver₆.1 hw
    have e1 : (ptV M w).P.under (𝓞 k) = v.asIdeal := by
      rw [← hu]; exact under_eq_placeUnder_of_under (ptV M w).ov
    have := hP
    have := (ptV M w).max
    obtain ⟨t, ht, e⟩ := trans_primes k P (ptV M w).P (ho.trans e1.symm)
    obtain ⟨j, hj, -⟩ := hs.2 t ht
    refine ⟨j, ?_⟩
    have e2 : (t * (s j)⁻¹) • (s j • P) = (ptV M w).P := by
      rw [smul_smul, inv_mul_cancel_right]; exact e.symm
    have hq : ((t * (s j)⁻¹) • (s j • P)).IsMaximal := WeilDeligneTheory.max_smul _ (mx j)
    have e3 := CMBaseChange.place_smul_eq_of_mem_gal (E := M) (mx j) hj hq
    rw [← e3]
    refine HeightOneSpectrum.ext ?_
    have o : ((t * (s j)⁻¹) • (s j • P)).under (𝓞 M) = (PolarisedDeformation.pt M ((t * (s j)⁻¹) • (s j • P)) hq).v.asIdeal :=
      (PolarisedDeformation.pt M ((t * (s j)⁻¹) • (s j • P)) hq).ov
    rw [← o, e2]
    exact (ptV M w).ov.symm
  intro w hw w' hw' hne c
  obtain ⟨j, rfl⟩ := surj w hw
  obtain ⟨j', rfl⟩ := surj w' hw'
  have e1 : (ζ (p j)) ^ 2 = (ζ (p j')) ^ 2 := by
    rw [← vj j, ← vj j']; exact c
  exact hne (by rw [p.injective (inj e1)])
theorem chiE₀ (k : Fld) [NumberField k] [IsCMField k] (bk : Base k) (M : Fld) [NumberField M] (h : k ≤ M) (gal : GalOver k M) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (s : _) (σ : _) (η : _) (C : CycExt k k' 2 s σ η) (ϑ : Hecke M) (r : ℕ),
    IsUnramifiedCMField k' ∧ 0 < r ∧ (∀ a, ϑ.χ a ^ r = 1) ∧ ¬ Summable fun v : {v : AutomorphicTensorProduct.Pl k // SplitIn h v ∧ ¬ SplitIn C.le v ∧
      ∀ w ∈ ov h v, ∀ w' ∈ ov h v, w ≠ w' → (lch ϑ w (SymplecticTransfer.unif w) : ℂ) ^ 2 ≠ (lch ϑ w' (SymplecticTransfer.unif w') : ℂ) ^ 2} =>
      (SymplecticTransfer.qv v.1 : ℝ)⁻¹ := by
  obtain ⟨d, s, hs⟩ := TotallyRealAndCMFunctoriality.CharacterBounds.exists_trans (F := k) (L := M)
  obtain ⟨χ, N, g, ζ, hN, hGN, le, h0, gM, inj, nm, hζ⟩ := exists_chi' gal hs
  obtain ⟨k', i₁, i₂, s', σ, ξ, C, ok, dj, -, -⟩ := AutomorphicTensorProduct.fl.quad k N ∅ ∅ bk.1 hN hGN
  have gk := Gal_anti h gM
  obtain ⟨t, ht, ngt⟩ := exists_t' C dj g
  have hc : Continuous χ := cont_fin hN h0
  obtain ⟨ϑ, art⟩ := exists_artin_heckeCharacter ClassFieldsTheory.classFieldTheory_of_reciprocity hc
  obtain ⟨r, r0, hr⟩ := finOrd hN h0
  have fN' : FiniteDimensional ℚ (N ⊔ k' : Fld) := fd_sup hN inferInstance
  have gk' := gal_cyc C
  have hG' : GalOver k (N ⊔ k') := ⟨hGN.1.trans le_sup_left, fun a ha x hx =>
    mem_Gal_sup.2 ⟨hGN.2 a ha x (mem_Gal_sup.1 hx).1, gk'.2 a ha x (mem_Gal_sup.1 hx).2⟩⟩
  refine ⟨k', i₁, i₂, s', σ, ξ, C, ϑ, r, ok.1, r0, AutomorphicRepresentationsGL.IsArt.pow hc art r hr, ?_⟩
  refine TotallyRealAndCMFunctoriality.CharacterBounds.not_summable_inv_norm_frobenius_class ClassFieldsTheory.chebotarev_holds₂ k (N ⊔ k') fN' hG' (g := g * t) (mul_mem gk (Gal_anti hGN.1 ht))
    {v | SplitIn h v ∧ ¬ SplitIn C.le v ∧ ∀ w ∈ ov h v, ∀ w' ∈ ov h v, w ≠ w' →
      (lch ϑ w (SymplecticTransfer.unif w) : ℂ) ^ 2 ≠ (lch ϑ w' (SymplecticTransfer.unif w') : ℂ) ^ 2} fun v hI φ hφ a ha e => ?_
  have hP := (ptV k v).max
  have ho := (ptV k v).ov
  have e₀ := (mem_Gal_sup.1 e).1
  have e₁ : φ⁻¹ * (a * g * a⁻¹) ∈ Gal N := by
    have := mul_mem e₀ (hGN.2 a ha _ (inv_mem ht))
    simpa [mul_assoc] using this
  obtain ⟨φM, sep⟩ := vals gal hGN le hs hc art h0 inj gM hζ hP (hI.trans (Gal_anti le_sup_left)) hφ ha e₁ v ho
  refine ⟨(CMBaseChange.splitIn_iff_decomposition_inf_le gal h _ hP v ho).2 (TotallyRealAndCMFunctoriality.CharacterBounds.split_of weil hP
    ((hI.trans (Gal_anti le_sup_left)).trans (Gal_anti le)) hφ φM), fun sp => ?_, sep⟩
  have m : φ ∈ Dec (ptV k v).P ⊓ Gal k := (weil.le (PolarisedDeformation.pt k _ hP)).2 (mem_weilGroup_of_isFrob hφ)
  have φk := (CMBaseChange.splitIn_iff_decomposition_inf_le gk' C.le _ hP v ho).1 sp m
  have c : a * (g * t) * a⁻¹ ∈ Gal k' := by
    have := mul_mem φk (mem_Gal_sup.1 e).2
    simpa [mul_assoc] using this
  exact ngt (CMBaseChange.mem_gal_of_conj_mem_gal gk' (inv_mem ha) (by simpa [mul_assoc] using c))
end UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents
end
end
