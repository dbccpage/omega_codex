import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryRepresentations
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.o
variable {l : ℕ} [Fact l.Prime]

def dH {A : Type} [CommRing A] (u : GL (Fin 2) A) : GL (Fin 2) A :=
  ⟨(u⁻¹.val)ᵀ, u.valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩

theorem matrixInvariant_mul {A : Type} [CommRing A] (u v : GL (Fin 2) A) : dH (u * v) = dH u * dH v :=
  Units.ext (by simp [dH, _root_.mul_inv_rev, Matrix.transpose_mul])

theorem matrixInvariant_one {A : Type} [CommRing A] : dH (1 : GL (Fin 2) A) = 1 := Units.ext (by simp [dH])

theorem matrixInvariant_inv {A : Type} [CommRing A] (u : GL (Fin 2) A) : dH u⁻¹ = (dH u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← matrixInvariant_mul, inv_mul_cancel, matrixInvariant_one])

theorem det_mul_det_dH_eq_one {A : Type} [CommRing A] (u : GL (Fin 2) A) : u.val.det * (dH u).val.det = 1 := by
  have : (dH u).val.det = u⁻¹.val.det := Matrix.det_transpose _
  rw [this, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp

def swp (A : Type) [CommRing A] : GL (Fin 2) A := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
  by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
  by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem swp_conj_entries {A : Type} [CommRing A] (N : GL (Fin 2) A) :
    (swp A * N * (swp A)⁻¹).val 1 0 = N.val 0 1 ∧ (swp A * N * (swp A)⁻¹).val 0 0 = N.val 1 1 := by
  have : (swp A)⁻¹.val = !![0, 1; 1, 0] := rfl
  simp [swp, this, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem inv_tri {K : Type} [Field K] {s : GL (Fin 2) K} (h : s.val 1 0 = 0) :
    (dH s).val 0 1 = 0 ∧ (dH s).val 1 1 * s.val 1 1 = 1 := by
  have e1 : (s * s⁻¹).val 1 0 = 0 := by rw [mul_inv_cancel]; simp
  have e2 : (s * s⁻¹).val 1 1 = 1 := by rw [mul_inv_cancel]; simp
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h, zero_mul, zero_add] at e1 e2
  have h0 : s.val 1 1 ≠ 0 := fun h' => by simp [h'] at e2
  refine ⟨?_, ?_⟩
  · change s⁻¹.val 1 0 = 0
    exact (mul_eq_zero.1 e1).resolve_left h0
  · change s⁻¹.val 1 1 * _ = 1
    rw [mul_comm]; exact e2

theorem modCyclotomic_res_eq_toZMod_cyclotomic {j : Qb →+* Ql l} (γ : Γ l) : TotallyRealModularity.eb l (res j γ) = PadicInt.toZMod (chi γ) := by
  have e := (trans l).eps j γ
  rw [cyclotomicCharacter_val_eq_algebraMap, IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] (Ql l)] at e
  have e2 : ((EllipticTateModule.ez l (res j γ) : ℤ_[l]ˣ) : ℤ_[l]) = chi γ := by
    have := (algebraMap ℚ_[l] (Ql l)).injective e
    exact Subtype.ext this
  change PadicInt.toZMod ((EllipticTateModule.ez l (res j γ) : ℤ_[l]ˣ) : ℤ_[l]) = _
  rw [e2]

theorem red_ent {E : PadicCoeffField l} {j : Qb →+* Ql l} {ρ : Γ l → GL (Fin 2) (OE E)} {σ : Rep 2 (Ol l)}
    (e : ∀ g, toL ρ g = localPullbackRep j σ g) (γ : Γ l) (a b : Fin 2) :
    LarsenPink.integersToResidueClosure E ((ρ γ).val a b) = (red σ (res j γ)).val a b :=
  congrArg (residue (Ol l)) (Subtype.ext (FontaineLaffailleLifts.entry_eq_of_eq_pullback e γ a b))

theorem iota_i {E : PadicCoeffField l} (θ : ZMod l →+* ResidueField (OE E)) (i : ZMod l →+* kl l) (x : ZMod l) : Fr.iota E (θ x) = i x :=
  DFunLike.congr_fun (Subsingleton.elim ((Fr.iota E).comp θ) i) x

theorem ex_θ (E : PadicCoeffField l) [FiniteDimensional ℚ_[l] E] : Nonempty (ZMod l →+* ResidueField (OE E)) := by
  have : CharP (ResidueField (OE E)) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 AinfFrobeniusEquations.res_p
  exact ⟨ZMod.castHom (dvd_refl l) _⟩

theorem exists_crystalline_lift_of_ordinaryDistinguished (hyp : ∀ (p : ℕ) [Fact p.Prime], H1 p ∧ NonsplitCrystallineExtension p) (hl : 10 < l) {F : Fld} {P : Ideal Zb} (i : ZMod l →+* kl l)
    {r : Rep 2 (ZMod l)} (fdF : FiniteDimensional ℚ F) (hPm : P.IsMaximal) (hlP : (l : Zb) ∈ P) (hd : Dec P ≤ Gal F)
    (hz : EllipticTateModule.IsOpenKernelHom (loc F P) r) (hdet : ∀ g ∈ loc F P, (r g).val.det = TotallyRealModularity.eb l g) (ho : TotallyRealModularity.IsOrdinaryDistinguished F P r) :
    ∃ σ ∈ LocalLiftingRing.Lifts (loc F P) (KhareWintenbergerLifts.dl i r), D.cris 2 l F P σ ∧ D.dR 2 l F P σ (PolarisedDeformation.eta l 2) := by
  have a : LocalLiftingRing.At l F P := ⟨fdF, hPm, hlP⟩
  obtain ⟨j, hj⟩ := FontaineLaffailleLifts.ex_j a
  have top := Fr.localSubgroup_eq_top hd hj
  have mem := FontaineLaffailleLifts.mem_loc hd hj
  obtain ⟨X₀, t10, t11, g₀, hg₀, hne⟩ := ho
  obtain ⟨hh, N, fdN, hN⟩ := hz
  let E : PadicCoeffField l := ⊥
  have fd : FiniteDimensional ℚ_[l] E := inferInstance
  obtain ⟨θ⟩ := ex_θ E
  let Dd : Γ l → GL (Fin 2) (ZMod l) := fun γ => dH (r (res j γ))
  let B : GL (Fin 2) (ZMod l) := swp _ * dH X₀
  have hB : ∀ γ, B * Dd γ * B⁻¹ = swp _ * dH (X₀ * r (res j γ) * X₀⁻¹) * (swp _)⁻¹ := fun γ => by
    simp only [B, Dd, matrixInvariant_mul, matrixInvariant_inv]; group
  have hU : IsOpen (localGaloisComap j N P : Set (Γ l)) := ((trans l).op P j N hj fdN).1
  have tri := fun γ => inv_tri (t10 _ (mem γ))
  obtain ⟨ρ, C, hρ⟩ := loc_gamma (hyp l).1 (hyp l).2 (by omega) θ Dd B
    (fun x y => by simp only [Dd, map_mul, hh _ (mem x) _ (mem y), matrixInvariant_mul]) (localGaloisComap j N P) hU
    (fun γ hγ => by
      simp only [Dd]
      rw [hN _ ⟨mem γ, hγ.2⟩, matrixInvariant_one])
    (fun γ => by rw [hB, (swp_conj_entries _).1]; exact (tri γ).1)
    (fun γ hγ => by
      rw [hB, (swp_conj_entries _).2]
      have e := (tri γ).2
      rw [t11 _ ⟨((trans l).ine P j γ hj).2 hγ, (mem γ).2⟩, mul_one] at e
      exact e)
    (fun γ => by
      have e := det_mul_det_dH_eq_one (r (res j γ))
      rw [hdet _ (mem γ), modCyclotomic_res_eq_toZMod_cyclotomic] at e
      exact e)
    (by
      obtain ⟨γ, rfl⟩ : g₀ ∈ (res j).range := by rw [(trans l).range P j hj]; exact hg₀.1
      refine ⟨γ, fun h => hne ?_⟩
      rw [hB, (swp_conj_entries _).2] at h
      have e := (tri γ).2
      have e2 := congrArg (· ^ 2) e
      simp only [mul_pow, h, one_mul, one_pow] at e2
      exact e2)
  have hint : IsIntegralRepOn ⊤ (toL ρ) := fun g _ a b => ((ρ g).val a b).2.2
  obtain ⟨σ, hσ⟩ := (trans l).push 2 P j ⊤ (toL ρ) hj C.1.1 hint
  have e : ∀ g, toL ρ g = localPullbackRep j σ g := fun g => (hσ g trivial).symm
  have he : localPullbackRep j σ = toL ρ := funext fun g => hσ g trivial
  have hrep : IsRep (loc F P) σ := ((trans l).rep 2 P j F σ hj fdF).2 (by rw [top, he]; exact C.1.1)
  obtain ⟨bx, dr⟩ := box_of a hd hj (he.symm ▸ C)
  refine ⟨σ, ⟨hrep, fun g hg => ?_⟩, bx.1, dr⟩
  obtain ⟨γ, rfl⟩ : g ∈ (res j).range := by rw [(trans l).range P j hj]; exact hg.1
  refine Units.ext (Matrix.ext fun x y => ?_)
  rw [← red_ent e γ x y, ← Fr.iota_res]
  have h2 : AinfFrobeniusEquations.res l (OE E) ((ρ γ).val x y) = θ ((Dd γ).val x y) := congrArg (fun M : GL (Fin 2) _ => M.val x y) (hρ γ)
  rw [h2, iota_i θ i]
  rfl

theorem wt1 {E : PadicCoeffField l} [fd : FiniteDimensional ℚ_[l] E] (hl : 10 < l) {X : GL (Fin 2) (OE E)} {μ : Fin 2 → ℕ}
    {ρ : Γ l → GL (Fin 2) (OE E)} {Y} (Fl : IsFontaineLaffaille (p := l) 1 X μ ρ Y)
    (key : ∀ γ, AinfFrobeniusEquations.res l (OE E) (ρ γ).val.det * algebraMap ℤ_[l] (ResidueField (OE E)) (chi γ) = 1) : ∑ i, μ i = 1 := by
  have := FontaineLaffailleLifts.finRes (p := l) E
  have := Fr.fin_res (l := l) E
  obtain ⟨g₀, hg₀, hu₀⟩ := exists_inertia_isUnit_cyclotomic_sub_one (p := l) (by omega)
  have D0 := Fr.det_of_isFontaineLaffaille (AinfFrobeniusEquations.IsFontaineLaffaille.map (AinfFrobeniusEquations.res l (OE E)) Fl) hg₀
  have D1 : (BreuilKisin.psh (AinfFrobeniusEquations.res l (OE E)).toRingHom ρ g₀).val.det = AinfFrobeniusEquations.res l (OE E) (ρ g₀).val.det := by
    change (((ρ g₀).val).map (AinfFrobeniusEquations.res l (OE E))).det = _
    exact (RingHom.map_det (AinfFrobeniusEquations.res l (OE E)).toRingHom (ρ g₀).val).symm
  rw [D1] at D0
  have k0 := key g₀
  have c1 : algebraMap ℤ_[l] (ResidueField (OE E)) (chi g₀) ≠ 1 := fun h => by
    have := hu₀.map (algebraMap ℤ_[l] (ResidueField (OE E)))
    rw [map_sub, h, map_one, sub_self] at this
    exact not_isUnit_zero this
  have S2 : ∑ i, μ i ≤ 2 := by
    have := Fl.le 0
    have := Fl.le 1
    rw [Fin.sum_univ_two]; omega
  interval_cases h : ∑ i, μ i
  · exfalso
    rw [pow_zero, mul_one] at D0
    rw [D0, one_mul] at k0
    exact c1 k0
  · rfl
  · exfalso
    refine c1 ?_
    linear_combination (-(algebraMap ℤ_[l] (ResidueField (OE E)) (chi g₀))) * k0 + D0

theorem det_unr {E : PadicCoeffField l} [fd : FiniteDimensional ℚ_[l] E] (hl : 10 < l) {X : GL (Fin 2) (OE E)} {μ : Fin 2 → ℕ}
    {ρ : Γ l → GL (Fin 2) (OE E)} {Y} (Fl : IsFontaineLaffaille (p := l) 1 X μ ρ Y) (S1 : ∑ i, μ i = 1) {γ : Γ l} (hdeg : Deg γ 0 0) :
    (((ρ γ).val.det : OE E) : Qp l) * (epsL γ : Qp l) = 1 := by
  have F₂ := isFontaineLaffaille_det Fl
  rw [S1] at F₂
  obtain ⟨cr, -, w⟩ := fontaineLaffailleCrystalline_holds l 1 (2 * 1) E _ _ _ _ fd (by omega) F₂
  let δ : Γ l → (OE E)ˣ := fun g => Matrix.GeneralLinearGroup.det (ρ g)
  let δ' : Γ l → (OE E)ˣ := fun g => δ g * cyclotomicCharacterUnits (OE E) g
  obtain ⟨c1', -, -, sh⟩ := (local_admissibility_laws l).twist 1 ⊤ (toL (r1 δ)) (toL (r1 δ')) 1 fun g _ => Matrix.ext fun i j => by
    fin_cases i; fin_cases j
    simp [rankOneRep_val_apply, δ', coe_cyclotomicCharacterUnits_eq_epsL, mul_comm]
  have HT0 : ∀ γ', HasHT ⊤ (toL (r1 δ')) γ' {0} := fun γ' i => by
    rw [sh γ' i, ← Fr.ht_all w γ' (i + 1)]
    simp [Multiset.count_singleton]
  have u := unr_of (c1' cr) HT0 hdeg
  rw [rankOneRep_val_apply] at u
  exact u

theorem loc2 (hl : 10 < l) {F : Fld} {P : Ideal Zb} (i : ZMod l →+* kl l)
    {r : Rep 2 (ZMod l)} (fdF : FiniteDimensional ℚ F) (hPm : P.IsMaximal) (hlP : (l : Zb) ∈ P) (hd : Dec P ≤ Gal F)
    (hdet : ∀ g ∈ loc F P, (r g).val.det = TotallyRealModularity.eb l g) {σ : Rep 2 (Ol l)} (hσ : σ ∈ LocalLiftingRing.Lifts (loc F P) (KhareWintenbergerLifts.dl i r))
    (hb : TameTaylorWilesSystems.Box 2 1 F P σ) {g : G} (hg : g ∈ Ine P) : eps l g * (gen σ g).val.det = 1 := by
  have a : LocalLiftingRing.At l F P := ⟨fdF, hPm, hlP⟩
  obtain ⟨j, hj⟩ := FontaineLaffailleLifts.ex_j a
  have mem := FontaineLaffailleLifts.mem_loc hd hj
  obtain ⟨E, ρ, X, μ, Y, fd, e, Fl, -⟩ := Fr.exists_isFontaineLaffaille (fLess' l) (fontaineLaffailleCrystalline_holds l) (by omega) a hd hj hb
  have := FontaineLaffailleLifts.finRes (p := l) E
  have := Fr.fin_res (l := l) E
  obtain ⟨γ, rfl⟩ : g ∈ (res j).range := by rw [(trans l).range P j hj]; exact Ine_le_Dec P hg
  have hdeg : Deg γ 0 0 := ((trans l).ine P j γ hj).1 hg
  have key : ∀ γ, AinfFrobeniusEquations.res l (OE E) (ρ γ).val.det * algebraMap ℤ_[l] (ResidueField (OE E)) (chi γ) = 1 := fun γ => by
    apply (Fr.iota E).injective
    rw [map_mul, map_one, Fr.residueEmbedding_algebraMap_padicInt, Fr.iota_res]
    have e1 : LarsenPink.integersToResidueClosure E (ρ γ).val.det = ((red σ (res j γ)).val).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      congr 1
      exact Matrix.ext fun x y => red_ent e γ x y
    have e2 : (red σ (res j γ)).val.det = i (dH (r (res j γ))).val.det := by
      rw [hσ.2 _ (mem γ), RingHom.map_det, RingHom.mapMatrix_apply]
      rfl
    have e3 : residue (Ol l) (Fr.zO (chi γ)) = i (PadicInt.toZMod (chi γ)) :=
      DFunLike.congr_fun (LarsenPink.TameInertiaTriangularForm.padicInt_ringHom_ext_of_charP ((residue (Ol l)).comp Fr.zO) (i.comp (PadicInt.toZMod (p := l)))) _
    have e4 := det_mul_det_dH_eq_one (r (res j γ))
    rw [hdet _ (mem γ), modCyclotomic_res_eq_toZMod_cyclotomic] at e4
    rw [e1, e2, e3, ← map_mul, mul_comm, e4, map_one]
  have u := det_unr hl Fl (wt1 hl Fl key) hdeg
  have d3 : (((ρ γ).val.det : OE E) : Qp l) = (gen σ (res j γ)).val.det := by
    have := congrArg (fun M : GL (Fin 2) (Qp l) => M.val.det) (e γ)
    exact (RingHom.map_det (OE E).val.toRingHom (ρ γ).val).trans this
  rw [(trans l).eps j γ, ← d3, mul_comm]
  exact u
end TotallyRealModularity.FontaineLaffaille.o
end
end
section
namespace TotallyRealModularity.FontaineLaffaille
theorem rk2 (p : ℕ) [Fact p.Prime] : NonsplitCrystallineExtension p := o.nonsplitCrystallineExtension_holds p

theorem ordOf : OrdOf := fun hyp => ⟨o.ordBox hyp, 10, fun _ _ _ _ i _ hl fdF hPm hlP hd hz hdet ho =>
  ⟨o.exists_crystalline_lift_of_ordinaryDistinguished hyp hl i fdF hPm hlP hd hz hdet ho, fun _ hσ hb _ hg => o.loc2 hl i fdF hPm hlP hd hdet hσ hb hg⟩⟩
end TotallyRealModularity.FontaineLaffaille
end
