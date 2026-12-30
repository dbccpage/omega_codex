import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.CharacteristicPFibre
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Letters
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FiniteEnds
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace Dv
open CategoryTheory Sh IsLocalRing
open ArtinSoluble (Iwasawa PComplete MatRep)
open ArtinSoluble.Iwasawa (mapCoeff aug integral)
open CyclicPatchedModules (integ IsLetter)
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  {C : Ctx F W} {𝔯 : Rings p W} (P : Step C 𝔯 n M) (w : 𝔯.IwasawaLimitData (ClassGroupModTorsion C.S)) {O : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [PComplete p O] (f : 𝔯.Λ →+* O) [IsLocalHom f]

theorem letter_chr {T : F.Lev} {χ : F.G →* Oˣ} (h : (∀ g, ¬ IsUnit ((χ g : O) - 1)) ∧ ∀ g, toG T g = 1 → χ g = 1) : IsLetter fun g : ClassGroupModTorsion T => (χ g.out : O) := by
  obtain ⟨φ, e⟩ := exists_hom χ h.2
  simp only [e]
  exact CyclicPatchedModules.LetterLinearForms.of_adicCont (.of_sub_one_mem (Ideal.pow_le_self one_ne_zero (CyclicPatchedModules.LetterLinearForms.mem_of_dvd (p := p) (by simp))) fun g => e g ▸ h.1 g.out)

theorem letter_derivativeLetter {T : F.Lev} {χ : F.G →* Oˣ} (h : (∀ g, ¬ IsUnit ((χ g : O) - 1)) ∧ ∀ g, toG T g = 1 → χ g = 1) {α} (c : Lc T α) : IsLetter (derivativeLetter T χ α) :=
  c.letter.mul (letter_chr (χ := χ⁻¹) ⟨fun g => by simpa using h.1 g⁻¹, by simpa using h.2⟩)

theorem clear_map {k : Type} [Field k] [IsDomain A] {f : 𝔯.Λ →+* A} (h : P.Clear f) {j : A →+* k} (inj : Function.Injective j) : P.Clear (j.comp f) where
  char := by simpa using congrArg j h.char
  disc z := h.disc (inj (by simp only [Datum.disc, Sh.disc, map_prod, map_sub, map_zero]; exact z))
  glob a m := (congrArg (Units.map j.toMonoidHom) (h.glob a m)).trans (map_one _)
  strata I a b := (h.strata I a b).imp fun _ h => ⟨h.1, h.2.1, by
    simpa [Datum.map] using h.2.2.map (IsFractionRing.lift (K := FractionRing A) (g := (algebraMap k (FractionRing k)).comp j) ((IsFractionRing.injective k _).comp inj))⟩

def chr : F.G →* 𝔯.Λˣ := lastChr (P.y.map 𝔯.x)
def chr' : F.G →* w.rings.Λˣ := lastChr ((w.datum P.y).map w.rings.x)

theorem chr_sub_one_nonunit_and_eq_one_of_toG {T} (le : C.S ≤ T) : (∀ g, ¬ IsUnit ((chr' P w g).1 - 1)) ∧ ∀ g, toG T g = 1 → chr' P w g = 1 :=
  lastChr_sub_one_not_isUnit_and_eq_one (w.datum_condition_and_last_delta P.ok).1 (fun a h => Units.ext (by rw [(w.datum_condition_and_last_delta P.ok).2 a (.inl h), P.tors a h]; exact map_one _)) le

theorem chr'_mul (g) : (chr' P w g).1 * Iwasawa.of 𝔯.Λ (toG C.S g) = algebraMap 𝔯.Λ _ (chr P g) := by
  have k (a) : ((w.datum P.y).δ (.last n) a).1 * 𝔯.of _ (ClassGroupModTorsion.mk _ (C.S.art a)) = w.hom.sq (P.y.δ (.last n) a) := by
    simp only [Rings.IwasawaLimitData.datum, Fin.snoc_last]
    exact congrArg Units.val (div_mul_cancel ((P.y.map w.hom.sq).δ (.last n) a) ((𝔯.of _).toHomUnits (ClassGroupModTorsion.mk _ (C.S.art a))))
  have := congrArg w.x (k (C.S.sec (C.S.toCl g)))
  rw [map_mul, w.of, (BaseChange₃.hypU_of_full C.large.1).artin_section] at this
  exact this.trans (w.const _).symm

def org (ν : DeepModulusLetter C.S w.rings.Λ) : DeepModulusLetter C.S 𝔯.Λ := ⟨ν.T, ν.mdl, fun g => aug 𝔯.Λ (ClassGroupModTorsion C.S) (ν.l g), ν.letter.map (aug 𝔯.Λ (ClassGroupModTorsion C.S) : Iwasawa 𝔯.Λ (ClassGroupModTorsion C.S) →+* 𝔯.Λ)⟩

theorem exists_org_eq_integral (ν) : ∃ h, org w ν = ⟨ν.T, ν.mdl, fun g => integral (B := 𝔯.Λ) (G := ClassGroupModTorsion C.S) (ν.l g) 1, h⟩ := by
  have e (μ : Iwasawa 𝔯.Λ (ClassGroupModTorsion C.S)) : integral μ 1 = aug _ _ μ := by rw [← (letter_int _).2, ← integ_one (p := p)]; exact congrArg _ (funext fun _ => Int.cast_one)
  simp only [e]; exact ⟨(org w ν).letter, rfl⟩

theorem exists_polar (ν : DeepModulusLetter C.S 𝔯.Λ) : ∃ ν', org w ν' = ν ∧ (ν.Polar (chr P) → ν'.Polar (chr' P w)) := by
  obtain ⟨π, e⟩ := exists_lower ν.mdl.le
  refine ⟨⟨ν.T, ν.mdl, _, (ν.letter.map (algebraMap 𝔯.Λ (Iwasawa 𝔯.Λ (ClassGroupModTorsion C.S)))).mul (CyclicPatchedModules.isLetter_of.comp π)⟩, by simp [org], fun h => ⟨h.1, fun g a => ?_⟩⟩
  have := (map_dvd (algebraMap 𝔯.Λ (Iwasawa 𝔯.Λ (ClassGroupModTorsion C.S))) (h.2 g a)).mul_right (Iwasawa.of _ (toG _ g))
  rw [map_natCast, map_sum, Finset.sum_mul] at this
  refine this.trans (dvd_of_eq (Finset.sum_congr rfl fun J _ => ?_))
  simp only [map_mul, map_prod, map_neg, ← chr'_mul P w, ← neg_mul, Finset.prod_mul_distrib, Pi.mul_apply, Function.comp_apply, e]
  ring

def theta (m : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T)) (ν : DeepModulusLetter C.S 𝔯.Λ) : O := integ (m ν.T) (f ∘ C.bd 𝔯 (chr P) ν.l)
def ap (ν : DeepModulusLetter C.S w.rings.Λ) (m : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T)) : Iwasawa O (ClassGroupModTorsion C.S) :=
  integ (mapCoeff _ (algebraMap O _) (m ν.T)) (mapCoeff (ClassGroupModTorsion C.S) f ∘ C.bd w.rings (chr' P w) ν.l)

theorem letter_bd (ν : DeepModulusLetter C.S w.rings.Λ) : IsLetter (C.bd _ (chr' P w) ν.l) := C.isLetter_bd (chr_sub_one_nonunit_and_eq_one_of_toG P w le_rfl).1 (chr_sub_one_nonunit_and_eq_one_of_toG P w ν.mdl.le).2 ν.letter

theorem aug_integ {T : F.Lev} (μ : Iwasawa O (ClassGroupModTorsion T)) {l : ClassGroupModTorsion T → Iwasawa O (ClassGroupModTorsion C.S)} (h : IsLetter l) :
    aug O _ (integ (mapCoeff _ (algebraMap O _) μ) l) = integ μ fun g => aug O _ (l g) := by
  simpa [Iwasawa.mapCoeff_mapCoeff, Function.comp_def] using (h.integ_map (mapCoeff _ (algebraMap O _) μ) (aug O (ClassGroupModTorsion C.S) : Iwasawa O (ClassGroupModTorsion C.S) →+* O)).symm

theorem aug_ap (ν m) : aug O _ (ap P w f ν m) = theta P f m (org w ν) := by
  refine (aug_integ _ ((letter_bd P w ν).map (mapCoeff (ClassGroupModTorsion C.S) f))).trans (congrArg (integ _) (funext fun g => (Iwasawa.aug_mapCoeff ..).trans (congrArg f ?_)))
  rw [Ctx.bd, ← C.zeta_map w.hom]
  refine (aug_integ _ ((CyclicPatchedModules.LetterLinearForms.left ν.letter g).mul (letter_chr (chr_sub_one_nonunit_and_eq_one_of_toG P w ν.mdl.le)))).trans (congrArg (integ _) (funext fun h => (map_mul ..).trans (congrArg _ ?_)))
  have := congrArg (aug 𝔯.Λ _) (chr'_mul P w h.out)
  rwa [map_mul, Iwasawa.aug_of, mul_one, AlgHom.commutes] at this

theorem ap_map (ν) (m : ∀ T : F.Lev, Iwasawa 𝔯.Λ (ClassGroupModTorsion T)) : ap P w f ν (fun T => mapCoeff _ f (m T)) = mapCoeff (ClassGroupModTorsion C.S) f (integ (mapCoeff _ w.hom.f (m ν.T)) (C.bd _ (chr' P w) ν.l)) := by
  rw [← (letter_bd P w ν).integ_map, ap, Iwasawa.mapCoeff_mapCoeff, Iwasawa.mapCoeff_mapCoeff,
    show (mapCoeff (ClassGroupModTorsion C.S) f).comp w.hom.f = (algebraMap O _).comp f from RingHom.ext (Iwasawa.mapCoeff_algebraMap f)]

theorem exists_lift {T} (m : IsDeepModulus C.S T) {l : ClassGroupModTorsion T → w.rings.Λ} (h : IsLetter l) : ∃ ν, C.Lifts (chr' P w) ν l ∧ ν.T = T ∧
    ∀ m, ap P w f ν m = integ (mapCoeff _ (algebraMap O _) (m T)) (mapCoeff (ClassGroupModTorsion C.S) f ∘ l) :=
  (C.exists_lift (chr_sub_one_nonunit_and_eq_one_of_toG P w le_rfl).1 (chr_sub_one_nonunit_and_eq_one_of_toG P w m.le).2 m h).imp fun _ h => ⟨h, by obtain ⟨_, _, _, rfl, rfl⟩ := h; exact ⟨rfl, fun _ => rfl⟩⟩

structure IsForms (Φ : Forms C.S (lastChr (P.at_ f)) (DeepModulusLetter C.S w.rings.Λ)) : Prop where
  ap : Φ.ap = ap P w f
  own : Φ.own = {ν | ν.T = C.S}
  lift : ∀ ν : Name C.S, C.Lifts (chr' P w) (Φ.lift ν) fun g => ν.l g
  D : ∀ α c, C.Lifts (chr' P w) (Φ.D α c) (derivativeLetter C.S (chr' P w) α)

theorem exists_forms : ∃ Φ, IsForms P w f Φ := by
  choose lift l₁ l₂ l₃ using fun ν : Name C.S => exists_lift P w f ν.mdl (letter_int ν.l).1
  choose D d₁ d₂ d₃ using fun α (c : Lc C.S α) => exists_lift P w f isDeepModulus_self (letter_derivativeLetter (chr_sub_one_nonunit_and_eq_one_of_toG P w le_rfl) c)
  refine ⟨⟨ap P w f, lift, {ν | ν.T = C.S}, fun α c => ⟨D α c, d₂ α c⟩, fun ν m => ?_, fun ν => (l₂ ν).trans, ?_, fun α c m => ?_⟩, rfl, rfl, l₁, d₁⟩
  · simp only [l₃, Function.comp_def, map_intCast, (letter_int _).2, integral_coeff]
  · rintro ⟨T, m, l, h⟩ (rfl : T = _)
    exact ⟨_, (letter_bd P w ⟨_, m, l, h⟩).map (mapCoeff (ClassGroupModTorsion C.S) f), fun _ => rfl⟩
  refine (d₃ ..).trans (congrArg (integ _) (funext fun g => ?_))
  have : (chr' P w g.out⁻¹).1 = algebraMap 𝔯.Λ _ (chr P g.out⁻¹) * Iwasawa.of 𝔯.Λ g := by rw [← chr'_mul P w, mul_assoc, ← map_mul]; simp
  simp only [derivativeLetter, cs, Function.comp_apply, Pi.mul_apply, MonoidHom.inv_apply, ← MonoidHom.map_inv, this, map_mul, map_natCast, Iwasawa.mapCoeff_algebraMap, Iwasawa.mapCoeff_of, mul_assoc]
  rfl

end Dv

end ArtinAllFields.EF.BlockStep₂
