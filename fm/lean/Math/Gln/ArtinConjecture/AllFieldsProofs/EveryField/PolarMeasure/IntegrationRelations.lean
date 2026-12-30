import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.SimpleZeroStability
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Letters
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.TraitChoice
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FiniteEnds
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.ConstantLetters
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PolarMeasure.Polar
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolarMeasureRelations
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinSoluble Iwasawa ArtinAllFields.EF.Sh ArtinAllFields.CyclicPatchedModules
variable {p n M : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W O L : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] {C : Ctx F W} {𝔯 : Rings p W}
  [CommRing O] [IsDomain O] [CA.IsCNL O] [PComplete p O] [Field L] [CharZero L]

theorem exists_ell (P : Step C 𝔯 n M) (f : 𝔯.Λ →+* O) [IsLocalHom f] (x : 𝔯.Λ →+* L)
    {ρ : MatRep F.G (Fin n) O} {χ} (hχ : χ = lastChr (P.at_ f)) (pair : IsPair C.S ρ χ)
    (simple : Simple C.S ρ χ {a | (P.at_ x).δ (.last n) a = 1}) (μ' : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T))
    (hμ' : ∀ T, IsDeepModulus C.S T → Associated (μ' T) (xi T ρ)) :
    ∃ ν : DeepModulusLetter C.S 𝔯.Λ, ν.Polar (lastChr (P.y.map 𝔯.x)) ∧ CyclicPatchedModules.integ (μ' ν.T) (f ∘ C.bd 𝔯 (lastChr (P.y.map 𝔯.x)) ν.l) ≠ 0 := by
  classical
  set χΛ := lastChr (P.y.map 𝔯.x) with hχΛ
  obtain ⟨small, level⟩ := lastChr_sub_one_not_isUnit_and_eq_one (C := C) (T := C.S) P.ok P.tors le_rfl
  have hfχ : ∀ g, f (χΛ g : 𝔯.Λ) = (χ g : O) := fun g => by subst hχ; rfl
  have hfχi : ∀ g, f (((χΛ g)⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) = ((χ⁻¹ g : Oˣ) : O) := fun g => by
    subst hχ; rfl
  have fp : f (p : 𝔯.Λ) = 0 := by rw [map_natCast]; exact pair.char
  obtain ⟨α0, hU, -, hcase⟩ := Dv.exists_case pair C.large simple
  have hcls := Dv.cls_kum_of_large C.large hU
  obtain ⟨hcase', -⟩ := Dv.Case.assoc pair hcase hcls (hμ' C.S ⟨.refl _, fun _ a b => (b a).elim⟩).symm
  have val : ∀ (c : ℤ_[p]) {η : F.G → ZMod p} (hη : Dv.Cls C.S η) (ν : DeepModulusLetter C.S 𝔯.Λ) (a b : 𝔯.Λ) (hT : ν.T = C.S),
      (∀ g : F.G, (p : 𝔯.Λ) ∣ C.bd 𝔯 χΛ ν.l (toG ν.T g) - (((χΛ g)⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) * (a * (padicIntHom p 𝔯.Λ c + ((η g).val : 𝔯.Λ)) + b)) →
      CyclicPatchedModules.integ (μ' ν.T) (f ∘ C.bd 𝔯 χΛ ν.l) = (f a * padicIntHom p O c + f b) * der χ (μ' C.S) 1 + f a * der χ (μ' C.S) η := by
    intro c η hη ν a b hT hbd
    obtain ⟨T, m, l, hl⟩ := ν
    dsimp only at hT hbd ⊢
    subst hT
    have e : f ∘ C.bd 𝔯 χΛ l = (f a * padicIntHom p O c + f b) • (Dv.cs C.S O 1 * fun g : ClassGroupModTorsion C.S => (χ⁻¹ g.out : O)) +
        f a • (Dv.cs C.S O η * fun g : ClassGroupModTorsion C.S => (χ⁻¹ g.out : O)) := by
      funext g
      obtain ⟨r, hr⟩ := hbd g.out
      have := congrArg f hr
      rw [Dv.toG_out, map_mul, fp, zero_mul, map_sub, sub_eq_zero] at this
      simp only [Function.comp_apply, this, map_mul, map_add, hfχi, map_natCast, map_padicIntHom₂, Pi.add_apply, Pi.mul_apply, Pi.smul_apply,
        smul_eq_mul, Dv.cs, Pi.one_apply, ZMod.val_one, Nat.cast_one]
      ring
    rw [e, ((Dv.letter_der pair Dv.lc_one).smul _).integ_add _ ((Dv.letter_der pair hη.lc).smul _),
      (Dv.letter_der pair Dv.lc_one).integ_smul, (Dv.letter_der pair hη.lc).integ_smul, ← Dv.der_eq, ← Dv.der_eq]
  by_cases h1 : der χ (μ' C.S) 1 = 0
  · obtain ⟨hne, -⟩ := hcase' h1
    obtain ⟨ν, a, b, ha, polarization_condition, -, hbd⟩ := exists_polar_lift C 𝔯 small level 0 hcls.mul hcls.level
    refine ⟨ν, polarization_condition, ?_⟩
    rw [val 0 hcls ν a b polarization_condition.1 hbd, h1, mul_zero, zero_add]
    exact mul_ne_zero (ha.map f).ne_zero hne
  · have c0 : Dv.Cls C.S (0 : F.G → ZMod p) := ⟨fun _ _ => by simp, fun _ _ => rfl⟩
    obtain ⟨ν, a, b, ha, polarization_condition, hb, hbd⟩ := exists_polar_lift C 𝔯 small level 1 c0.mul c0.level
    refine ⟨ν, polarization_condition, ?_⟩
    have d0 : der χ (μ' C.S) 0 = 0 := by
      have := (Dv.letter_der pair Dv.lc_one).integ_smul (μ' C.S) 0
      rw [zero_mul] at this
      rw [Dv.der_eq]
      convert this using 2
      funext g
      simp [Dv.cs]
    rw [val 1 c0 ν a b polarization_condition.1 hbd, hb (fun _ => rfl), d0, map_zero, add_zero, mul_zero, add_zero, map_one, mul_one]
    exact mul_ne_zero (ha.map f).ne_zero h1

theorem letter_chr (𝔯 : Rings p W) {T : F.Lev} {χΛ : F.G →* 𝔯.Λˣ} (small : ∀ g, ¬ IsUnit ((χΛ g : 𝔯.Λ) - 1))
    (level : ∀ g, toG T g = 1 → χΛ g = 1) : IsLetter fun g : ClassGroupModTorsion T => (χΛ g.out : 𝔯.Λ) := by
  obtain ⟨φ, e⟩ := Dv.exists_hom (S := T) χΛ level
  simp only [e]
  refine CyclicPatchedModules.LetterLinearForms.of_adicCont (.of_sub_one_mem ?_ fun g => ?_)
  · have : IsAdicComplete (Ideal.span {(p : 𝔯.Λ)}) 𝔯.Λ := PComplete.out
    have h := IsAdicComplete.le_jacobson_bot (Ideal.span {(p : 𝔯.Λ)}) (Ideal.mem_span_singleton_self (p : 𝔯.Λ))
    rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h
  · rw [← e]; exact (IsLocalRing.mem_maximalIdeal _).2 (small _)

theorem exists_div (P : Step C 𝔯 n M) (f : 𝔯.Λ →+* O) [IsLocalHom f] {ρ : MatRep F.G (Fin n) O} {χ} (hχ : χ = lastChr (P.at_ f))
    (pair : IsPair C.S ρ χ) (μ : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T))
    (hμ : ∀ T, IsDeepModulus C.S T → Associated (μ T) (xi T ρ * xi T (MatRep.ofChar χ))) :
    ∃ μ' : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T), (∀ T, IsDeepModulus C.S T → Associated (μ' T) (xi T ρ)) ∧
      ∀ ν : DeepModulusLetter C.S 𝔯.Λ, CyclicPatchedModules.integ (μ' ν.T) (f ∘ C.bd 𝔯 (lastChr (P.y.map 𝔯.x)) ν.l) = CyclicPatchedModules.integ (μ ν.T) (f ∘ ν.l) := by
  classical
  set χΛ := lastChr (P.y.map 𝔯.x) with hχΛ
  have hfχ : ∀ g, f (χΛ g : 𝔯.Λ) = (χ g : O) := fun g => by subst hχ; rfl
  have key : ∀ T, IsDeepModulus C.S T → ∃ m : Iwasawa O (ClassGroupModTorsion T), Associated m (xi T ρ) ∧
      ∀ l : ClassGroupModTorsion T → 𝔯.Λ, IsLetter l → CyclicPatchedModules.integ m (f ∘ C.bd 𝔯 χΛ l) = CyclicPatchedModules.integ (μ T) (f ∘ l) := by
    intro T hT
    have le : C.S ≤ T := hT.toDeepLE.le
    obtain ⟨small, level⟩ := lastChr_sub_one_not_isUnit_and_eq_one (C := C) (T := T) P.ok P.tors le
    have lχ := letter_chr 𝔯 small level
    obtain ⟨e, he, hez⟩ := pair.exists_shift le
    have hz := (Ctx.zeta_assoc C 𝔯 hT).map (mapCoeff (ClassGroupModTorsion T) f)
    have hzp : f.comp (padicIntHom p 𝔯.Λ) = padicIntHom p O := RingHom.ext fun a => map_padicIntHom₂ (p := p) f a
    rw [mapCoeff_mapCoeff, hzp] at hz
    set Z := e.symm (mapCoeff (ClassGroupModTorsion T) f (C.zeta 𝔯 T)) with hZ
    have hZx : Associated Z (xi T (MatRep.ofChar χ)) := by
      have h1 : Associated (mapCoeff (ClassGroupModTorsion T) f (C.zeta 𝔯 T)) (e (xi T (MatRep.ofChar χ))) := by
        exact hz.trans hez.symm
      simpa [hZ] using h1.map e.symm.toAlgHom.toRingHom
    obtain ⟨u, hu⟩ := (hμ T hT).trans (hZx.symm.mul_left (xi T ρ))
    refine ⟨xi T ρ * ↑u⁻¹, ⟨u, by simp⟩, fun l hl => ?_⟩
    have hμT : μ T = Z * (xi T ρ * ↑u⁻¹) := by
      calc μ T = μ T * ↑u * ↑u⁻¹ := by simp
        _ = Z * (xi T ρ * ↑u⁻¹) := by rw [hu]; ring
    have conv_eq : f ∘ C.bd 𝔯 χΛ l = CyclicPatchedModules.conv Z (f ∘ l) := by
      funext g
      have kl : IsLetter fun h : ClassGroupModTorsion T => l (g * h) * (χΛ h.out : 𝔯.Λ) := (CyclicPatchedModules.LetterLinearForms.left hl g).mul lχ
      simp only [Function.comp_apply, Ctx.bd, CyclicPatchedModules.conv]
      rw [← kl.integ_map (C.zeta 𝔯 T) f, show mapCoeff (ClassGroupModTorsion T) f (C.zeta 𝔯 T) = e Z by simp [hZ],
        he Z _ (kl.map f)]
      congr 1
      funext h
      simp only [Function.comp_apply, map_mul, hfχ, MonoidHom.inv_apply, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    rw [conv_eq, (hl.map f).integ_conv, ← hμT]
  refine ⟨fun T => if h : IsDeepModulus C.S T then (key T h).choose else 0, fun T hT => by simpa [hT] using (key T hT).choose_spec.1, fun ν => ?_⟩
  simpa [ν.mdl] using (key ν.T ν.mdl).choose_spec.2 ν.l ν.letter

theorem drops_core (P : Step C 𝔯 n M) (f : 𝔯.Λ →+* O) [IsLocalHom f] (x : 𝔯.Λ →+* L)
    {ρ : MatRep F.G (Fin n) O} {χ} (hχ : χ = lastChr (P.at_ f)) (pair : IsPair C.S ρ χ)
    (simple : Simple C.S ρ χ {a | (P.at_ x).δ (.last n) a = 1}) (μ : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T))
    (hμ : ∀ T, IsDeepModulus C.S T → Associated (μ T) (xi T ρ * xi T (MatRep.ofChar χ)))
    (hdiv : ∀ μ' : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T), (∀ T, IsDeepModulus C.S T → Associated (mapCoeff _ (RingHom.id O) (μ' T)) (xi T ρ)) →
      let θ (ν : DeepModulusLetter C.S 𝔯.Λ) : O := CyclicPatchedModules.integ (mapCoeff _ (RingHom.id O) (μ' ν.T)) (f ∘ C.bd 𝔯 (lastChr (P.y.map 𝔯.x)) ν.l)
      ∃ (a b : List (DeepModulusLetter C.S 𝔯.Λ) →₀ O) (c : O), c ≠ 0 ∧ evalWords (RingHom.id O) θ a = (RingHom.id O) c ∧ evalWords (RingHom.id O) θ b = (RingHom.id O) c ∧
        ∀ ℓ : DeepModulusLetter C.S 𝔯.Λ →₀ O, (∀ ν ∈ ℓ.support, ν.Polar (lastChr (P.y.map 𝔯.x))) → evalLetters id θ ℓ ≠ 0 →
        ∀ (𝔅 : Type) [Ring 𝔅] [Algebra O 𝔅] [Module.IsTorsionFree O 𝔅] (v : DeepModulusLetter C.S 𝔯.Λ → 𝔅),
          (∀ Q, P.Drops x (evalWords x (fun ν : DeepModulusLetter C.S 𝔯.Λ => P.op x ⊥ (C.katz 𝔯 _ ν.l)) Q) → evalWords f v Q = 0) →
          IsNilpotent (evalWords (RingHom.id O) v a * evalLetters id v ℓ ^ (p - 1) * evalWords (RingHom.id O) v b))
    (inner : ∀ Q : List (DeepModulusLetter C.S 𝔯.Λ) →₀ 𝔯.Λ, P.Drops x (evalWords x (fun ν : DeepModulusLetter C.S 𝔯.Λ => P.op x ⊥ (C.katz 𝔯 _ ν.l)) Q) →
      evalWords f (fun ν : DeepModulusLetter C.S 𝔯.Λ => CyclicPatchedModules.integ (μ ν.T) (f ∘ ν.l)) Q = 0) : False := by
  classical
  obtain ⟨μ', hμ', hθ⟩ := exists_div P f hχ pair μ hμ
  obtain ⟨ν, polarization_condition, hν⟩ := exists_ell P f x hχ pair simple μ' hμ'
  obtain ⟨a, b, c, hc, ha, hb, hD⟩ := hdiv μ' (fun T hT => by simpa using hμ' T hT)
  have hθ' : (fun ν : DeepModulusLetter C.S 𝔯.Λ => CyclicPatchedModules.integ (mapCoeff _ (RingHom.id O) (μ' ν.T)) (f ∘ C.bd 𝔯 (lastChr (P.y.map 𝔯.x)) ν.l)) =
      fun ν => CyclicPatchedModules.integ (μ ν.T) (f ∘ ν.l) := funext fun ν => by simpa using hθ ν
  have hℓ : evalLetters id (fun ν : DeepModulusLetter C.S 𝔯.Λ => CyclicPatchedModules.integ (mapCoeff _ (RingHom.id O) (μ' ν.T)) (f ∘ C.bd 𝔯 (lastChr (P.y.map 𝔯.x)) ν.l))
      (Finsupp.single ν (1 : O)) ≠ 0 := by
    simpa [evalLetters, Finsupp.sum_single_index] using hν
  have nil := hD (Finsupp.single ν 1) (fun ν' h => by
      rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h; exact h ▸ polarization_condition) hℓ O
    (fun ν : DeepModulusLetter C.S 𝔯.Λ => CyclicPatchedModules.integ (mapCoeff _ (RingHom.id O) (μ' ν.T)) (f ∘ C.bd 𝔯 (lastChr (P.y.map 𝔯.x)) ν.l)) (by rw [hθ']; exact inner)
  rw [ha, hb] at nil
  have z := nil.eq_zero
  simp only [RingHom.id_apply] at z
  exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hℓ)) hc z

theorem trunc_id (P : Step C 𝔯 n M) : ∃ (y' : ArtinAllFields.EF.Sh.Datum n (StageRingProduct 𝔯.R) C.S) (_ : y'.Ok) (_ : y'.Numbered) (φ : 𝔯.Hom 𝔯), φ.f = RingHom.id _ ∧
    (y'.map φ.sq).δ = Fin.init P.y.δ := by
  obtain ⟨y', ok', nb', hy'⟩ := exists_trunc (𝔯 := 𝔯) (C := C) P.ok P.nb
  refine ⟨y', ok', nb', ⟨fun i => AlgHom.id W _, RingHom.id _, fun a => rfl⟩, rfl, ?_⟩
  rw [← hy']
  funext i
  ext a
  rfl

theorem disc_at (P : Step C 𝔯 n M) (f : 𝔯.Λ →+* O) (clear : P.Clear f) (x : 𝔯.Λ →+* L) (under : RingHom.ker x ≤ RingHom.ker f) :
    (P.at_ x).disc ≠ 0 := by
  have e : ∀ {A : Type} [CommRing A] (g : 𝔯.Λ →+* A), (P.at_ g).disc = g (P.y.map 𝔯.x).disc := fun g => by
    simp [Datum.disc, Sh.disc, Datum.map, map_prod, map_sub]
  intro h
  rw [e] at h
  exact clear.disc (by rw [e]; exact under h)

theorem integ_relation_of_const_relation (P : Step C 𝔯 n M) (f : 𝔯.Λ →+* O) [IsLocalHom f] (clear : P.Clear f) (x : 𝔯.Λ →+* L)
    (under : RingHom.ker x ≤ RingHom.ker f) (μ : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T))
    (H : ∀ z ∈ P.dropping x, evalWords f (fun ν => integral (μ ν.T) ν.l) z = 0) :
    ∀ Q : List (DeepModulusLetter C.S 𝔯.Λ) →₀ 𝔯.Λ, P.Drops x (evalWords x (fun ν : DeepModulusLetter C.S 𝔯.Λ => P.op x ⊥ (C.katz 𝔯 _ ν.l)) Q) →
      evalWords f (fun ν : DeepModulusLetter C.S 𝔯.Λ => CyclicPatchedModules.integ (μ ν.T) (f ∘ ν.l)) Q = 0 := by
  obtain ⟨-, w, hw, hg⟩ := Step.exists_constant_letters P x (disc_at P f clear x under) f (v := fun ν : Name C.S => integral (μ ν.T) ν.l) H
  have e : w = fun ν : DeepModulusLetter C.S 𝔯.Λ => CyclicPatchedModules.integ (μ ν.T) (f ∘ ν.l) := funext fun ν => by
    obtain ⟨g, e1, e2⟩ := hg ν (μ ν.T)
    rw [e1, e2]
  exact e ▸ hw

end ArtinAllFieldsProofs.PolarMeasureRelations
