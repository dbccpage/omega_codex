import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.MassesMeasures
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.ZetaOrders
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces.RigidFaceTheta
open ArtinSoluble Iwasawa BlockStep₂ IsLocalRing
open Iwasawa.Integral (ind inv_ind exists_inv lev_apply)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {T : D.K.Lev} {B O : Type} [CommRing B] [CommRing O] {m : ℕ}

theorem int_map (f : B →+* O) (μ : Iwasawa B (ClassGroupModTorsion T)) (l) : integral (mapCoeff _ f μ) l = f (integral μ l) := by
  obtain ⟨U, h⟩ := exists_inv l
  simp only [integral_eq h, lev_apply, coeff_proj_mapCoeff, map_sum, map_mul, map_intCast]

theorem int_lin (l) : IsLinearMap B fun μ : Iwasawa B (ClassGroupModTorsion T) => integral μ l := by
  obtain ⟨U, h⟩ := exists_inv l
  exact ⟨fun _ _ => by simp only [integral_eq h, map_add], fun c μ => by
    simp only [integral_eq h, lev_apply, Algebra.smul_def c μ, coeff_proj_algebraMap_mul, smul_eq_mul, Finset.mul_sum, mul_left_comm]⟩

theorem int_sum (φ : B →+* O) (x : Fin m → O) (Z : _ → Iwasawa B (ClassGroupModTorsion T)) (l) : integral (∑ i, x i • mapCoeff _ φ (Z i)) l = ∑ i, x i * φ (integral (Z i) l) :=
  (map_sum (int_lin (B := O) l).mk' _ _).trans (by simp only [map_smul, IsLinearMap.mk'_apply, int_map, smul_eq_mul])

theorem mass_map {μ : Iwasawa B (ClassGroupModTorsion T)} {a} (h : HasMass μ a) (f : B →+* O) : HasMass (mapCoeff _ f μ) (f ∘ a) := fun U g l e => by rw [int_map, ← h U g l e]; rfl

theorem mass_of_map {μ : Iwasawa B (ClassGroupModTorsion T)} {a} {f : B →+* O} (inj : Function.Injective f) (h : HasMass (mapCoeff _ f μ) (f ∘ a)) : HasMass μ a :=
  fun U g l e => inj ((h U g l e).trans (int_map ..))

theorem exists_part [Algebra B O] (L : O →ₗ[B] B) (μ : Iwasawa O T.LevelClassGroup) : ∃ ν : Iwasawa B T.LevelClassGroup, ∀ ζ U g,
    L ((proj U (mapCoeff _ (algebraMap B O) ζ * μ)).coeff g) = (proj U (ζ * ν)).coeff g := by
  obtain ⟨ν, e⟩ := integral_bijective.2 (L.toAddMonoidHom.comp (integral μ))
  refine ⟨ν, fun ζ U g => ?_⟩
  rw [← integral_ind, ← integral_ind]
  simp only [integral_mul (inv_ind U g), lev_apply, map_sum, coeff_proj_mapCoeff, e, ← Algebra.commutes, ← Algebra.smul_def]
  simp [mul_comm]

def Conv (φ : B →+* O) (ζ : Iwasawa B (ClassGroupModTorsion T)) (a c : OpenSubgroup T.LevelClassGroup × T.LevelClassGroup → O) : Prop := ∃ (m : ℕ) (x : Fin m → O) (Z : Fin m → Iwasawa B (ClassGroupModTorsion T)),
  HasMass (∑ i, x i • mapCoeff _ φ (Z i)) a ∧ HasMass (∑ i, x i • mapCoeff _ φ (Z i * ζ)) c

theorem Conv.mass {φ : B →+* O} {ζ : Iwasawa B (ClassGroupModTorsion T)} {a c μ} (h : Conv φ ζ a c) (k : HasMass μ a) : HasMass (μ * mapCoeff _ φ ζ) c := by
  obtain ⟨m, x, Z, h, h'⟩ := h
  obtain rfl : μ = ∑ i, x i • mapCoeff _ φ (Z i) := ext_integral.2 (ext_mass fun U g l e => (k U g l e).symm.trans (h U g l e))
  simpa only [Finset.sum_mul, smul_mul_assoc, map_mul] using h'

theorem rig_sum (φ : B →+* O) (x : Fin m → O) (Z : Fin m → Iwasawa B (ClassGroupModTorsion T)) (Y) {t : O} (u : IsUnit t) : IsRig (∑ i, x i • mapCoeff _ φ (Z i)) (t • mapCoeff _ φ Y) ↔
    ∀ ω, Cyc ω → ∀ l, ∑ i, x i * φ (integral (wt ω (Z i) * Y - Z i * wt ω Y) l) = 0 := forall₂_congr fun ω _ => by
  have L : IsLinearMap O (wt (O := O) ω) := ⟨fun _ _ => ext_integral.2 fun l => by simp only [integral_wt, (int_lin _).map_add], fun _ _ => ext_integral.2 fun l => by simp only [integral_wt, (int_lin _).map_smul]⟩
  have s (f : Fin m → Iwasawa O (ClassGroupModTorsion T)) : wt ω (∑ i, f i) = ∑ i, wt ω (f i) := map_sum L.mk' _ _
  rw [L.map_smul, mul_smul_comm, mul_smul_comm, u.smul_left_cancel, ← sub_eq_zero, ext_integral]
  simp only [← int_sum, s, L.map_smul, wt_map, Finset.sum_mul, smul_mul_assoc, map_sub, map_mul, smul_sub, Finset.sum_sub_distrib, integral_zero, AddMonoidHom.zero_apply]

theorem rigid_forms {k V : Type} [Field k] [AddCommGroup V] [Module k V] {z : _ → V} {y : _ → k} : IsRigid T z y ↔ ∀ f : V →ₗ[k] k, IsRigid T (f ∘ z) y := by
  have s (f : V →ₗ[k] k) (U : OpenSubgroup T.LevelClassGroup) (v : T.LevelClassGroup ⧸ U.toSubgroup → V) : f (∑ᶠ h, v h) = ∑ᶠ h, f (v h) := map_finsum f (Set.toFinite _)
  simp only [IsRigid, ← Module.forall_dual_apply_eq_zero_iff k (V := V), s, map_zsmul, map_smul]
  exact ⟨fun h f U a ω b g => h U a ω b g f, fun h U a ω b g f => h f U a ω b g⟩

theorem eq_one [IsDomain O] [IsLocalRing O] (ch : (p : O) = 0) {x : O} (sm : x - 1 ∈ maximalIdeal O) (h : IsOfFinOrder x) : x = 1 := by
  have pr : p.Prime := Fact.out
  have : CharP O p := (CharP.charP_iff_prime_eq_zero pr).2 ch
  obtain ⟨n, pos, e⟩ := h.exists_pow_eq_one
  obtain ⟨k, m, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' p pr.ne_one
  rw [ExpChar.pow_prime_pow_mul_eq_one_iff, ← sub_eq_zero, ← geom_sum_mul] at e
  refine sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left fun z => (((CharP.isUnit_natCast_iff (R := O) pr).2 nd).map (residue O)).ne_zero ?_)
  simpa [show residue O x = 1 from Ideal.Quotient.eq.2 sm] using congrArg (residue O) z

variable [CA.IsCNL B]

theorem coeff_eq (μ : Iwasawa B T.LevelClassGroup) (U : OpenSubgroup T.LevelClassGroup) (a : T.LevelClassGroup) :
    CyclicPatchedModules.IsLetter (fun x => if x / a ∈ U then (1 : B) else 0) ∧ CyclicPatchedModules.integ μ (fun x => if x / a ∈ U then 1 else 0) = (proj U μ).coeff a := by
  rw [show (fun x => if x / a ∈ U then (1 : B) else 0) = fun x => (ind U a x : B) from funext fun x => by simp [ind_apply, QuotientGroup.eq_iff_div_mem], ← integral_ind]
  exact (Dv.letter_int (p := p) (O := B) (ind U a)).imp_right (· μ)

theorem mass_push (μ : Iwasawa B T.LevelClassGroup) : HasMass (push _ (ClassGroupModTorsion.mk T) μ) fun c => (proj c.1 μ).coeff c.2 := fun U g l e => by
  have h := Dv.letter_int (p := p) (O := B) l
  rw [← h.2, h.1.integ_push (p := p)]
  exact (coeff_eq μ U g).2.symm.trans (congrArg _ (funext fun x => by simp [e]))

variable [PComplete p B]

theorem Conv.cancel [IsDomain B] {K k : Type} [Field K] [Field k] [Algebra B K] [IsFractionRing B K] {ψ : K →+* k} {ζ : Iwasawa B (ClassGroupModTorsion T)} {a c a' c'}
    (h : Conv (ψ.comp (algebraMap B K)) ζ a c) (h' : Conv (algebraMap B K) ζ a' c') (ne : ζ ≠ 0) (H : IsRigid T c (ψ ∘ c')) : IsRigid T a (ψ ∘ a') := by
  obtain ⟨⟨m, x, Z, ha, hc⟩, m', y, Y, ha', hc'⟩ := And.intro h h'
  have inj : Function.Injective (ψ.comp (algebraMap B K)) := ψ.injective.comp (IsFractionRing.injective B K)
  obtain ⟨t, y', ut, hy⟩ : ∃ (t : k) (y' : Fin m' → B), IsUnit t ∧ ∀ i, ψ (y i) = t * ψ.comp (algebraMap B K) (y' i) := by
    obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors B) y
    choose y' e using e
    have u := (IsLocalization.map_units K d).map ψ
    exact ⟨_, y', u.inv, fun i => by rw [RingHom.comp_apply, e, Algebra.smul_def, map_mul, u.inv_mul_cancel_left]⟩
  clear h
  generalize eφ : ψ.comp (algebraMap B K) = φ at *
  obtain ⟨J, q, hq⟩ : ∃ (J : Type) (q : J → Fin m → B), ∀ b : Fin m → B, ∑ i, x i * φ (b i) = 0 ↔ ∀ j, ∑ i, q j i * b i = 0 := by
    let := φ.toAlgebra
    have : FaithfulSMul B k := (faithfulSMul_iff_algebraMap_injective ..).2 inj
    have := Module.Finite.span_of_finite B (Set.finite_range x)
    obtain ⟨J, -, q, e⟩ := exists_forms B (Submodule.span B (Set.range x))
    obtain ⟨v, hv⟩ : ∃ v : Fin m → Submodule.span B (Set.range x), ∀ i, (v i).1 = x i := ⟨fun i => ⟨_, Submodule.subset_span ⟨i, rfl⟩⟩, fun _ => rfl⟩
    refine ⟨J, fun j i => q j (v i), fun b => ?_⟩
    have : ∑ i, b i • v i = 0 ↔ _ := ⟨fun h j => congrArg (q j) h, e _ _⟩
    simpa [Subtype.ext_iff, hv, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm] using this
  have key {Z : _ → Iwasawa B (ClassGroupModTorsion T)} {Y : _ → Iwasawa B (ClassGroupModTorsion T)} {a a'} (h : HasMass (∑ i, x i • mapCoeff _ φ (Z i)) a) (h' : HasMass (∑ i, y i • mapCoeff _ (algebraMap B K) (Y i)) a') :
      IsRigid T a (ψ ∘ a') ↔ ∀ j, IsRig (∑ i, q j i • Z i) (∑ i, y' i • Y i) := by
    have e : mapCoeff _ ψ (∑ i, y i • mapCoeff _ (algebraMap B K) (Y i)) = t • mapCoeff _ φ (∑ i, y' i • Y i) := by
      simp only [Algebra.smul_def, map_sum, map_mul, mapCoeff_algebraMap, mapCoeff_mapCoeff, eφ, hy, Finset.mul_sum, mul_assoc]
    have i (μ : Iwasawa B (ClassGroupModTorsion T)) : mapCoeff _ (.id B) μ = μ := ext_integral.2 (int_map _ _)
    have r (j Y) := rig_sum (.id B) (q j) Z Y isUnit_one
    simp only [i, one_smul, RingHom.id_apply] at r
    rw [isRigid_iff h (mass_map h' ψ), e, rig_sum _ _ _ _ ut]
    simp only [r, hq]
    exact ⟨fun h j ω c l => h ω c l j, fun h ω c l j => h j ω c l⟩
  exact (key ha ha').2 fun j => .cancel (by simpa only [Finset.sum_mul, smul_mul_assoc] using (key hc hc').1 H j) ne

variable {χ : T.LevelClassGroup →* Bˣ} (sm : ∀ a, (χ a).1 - 1 ∈ maximalIdeal B) (μ : Iwasawa B T.LevelClassGroup) [CA.IsCNL O] [PComplete p O] (π : B →+* O) [IsLocalHom π]
include sm

theorem letter_chr : CyclicPatchedModules.IsLetter fun a => (χ a).1 := CyclicPatchedModules.LetterLinearForms.of_adicCont (.of_sub_one_mem (PComplete.mem_maximalIdeal p B) sm)

theorem isShift [IsDomain O] (ch : (p : O) = 0) {χ' : D.K.G →* Oˣ} (e : ∀ g, (χ' g).1 = π (χ (T.toCl g))) :
    IsShift χ' (mapCoeff _ π (push _ (ClassGroupModTorsion.mk T) (Dv.wt (fun a => (χ a).1) μ))) (mapCoeff _ π (push _ (ClassGroupModTorsion.mk T) μ)) := by
  have s (g) : (χ' g).1 - 1 ∈ maximalIdeal O := by rw [e, ← π.map_one, ← π.map_sub]; exact map_nonunit π _ (sm _)
  have lev (g) (h : toG T g = 1) : χ' g = 1 := Units.ext (eq_one ch (s g) (by
    rw [e]; exact (π.toMonoidHom.comp ((Units.coeHom B).comp χ)).isOfFinOrder (toG_eq_one_iff.1 h)))
  obtain ⟨l₁, l₂⟩ := letter_out (S := T) (χ := χ') ⟨s, lev⟩
  have o (a) : (χ' (ClassGroupModTorsion.mk T a).out).1 = π (χ a) := by
    rw [← T.toCl_out a, ← e, Units.val_inj, ← div_eq_one, ← map_div]
    exact lev _ (by rw [map_div, div_eq_one]; exact Function.surjInv_eq (toG_surjective T) _)
  have : mapCoeff _ π (push _ (ClassGroupModTorsion.mk T) (Dv.wt (fun a => (χ a).1) μ)) = Dv.wt (fun g : ClassGroupModTorsion T => (χ' g.out).1) (mapCoeff _ π (push _ (ClassGroupModTorsion.mk T) μ)) := ext_integral.2 fun l => by
    have h := Dv.letter_int (p := p) (O := B) l
    have h' := Dv.letter_int (p := p) (O := O) l
    rw [int_map, ← h.2, ← h'.2, h.1.integ_push (p := p), Dv.integ_wt (p := p) _ (letter_chr sm) (h.1.comp _), Dv.integ_wt (p := p) _ l₁ h'.1, ← push_mapCoeff,
      (l₁.mul h'.1).integ_push (p := p), ← ((letter_chr sm).mul (h.1.comp (ClassGroupModTorsion.mk T))).integ_map (p := p)]
    exact congrArg _ (funext fun a => by simp [o])
  intro l h
  rw [this]
  exact ((Dv.integ_wt (p := p) _ l₁ (h.mul l₂)).trans (congrArg _ (funext fun a => by simp [mul_comm (l a)]))).symm

theorem wt_ne (ne : mapCoeff _ (residue B) (push _ (ClassGroupModTorsion.mk T) μ) ≠ 0) : push _ (ClassGroupModTorsion.mk T) (Dv.wt (fun a => (χ a).1) μ) ≠ 0 := fun z => ne <| ext_integral.2 fun l => by
  have ch : (p : ResidueField B) = 0 := (residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p B)
  have : CA.IsCNL (ResidueField B) := {}
  have : PComplete p (ResidueField B) := .of_isNilpotent (ch ▸ .zero)
  have h := Dv.letter_int (p := p) (O := ResidueField B) l
  simpa [z, h.2] using isShift sm μ (residue B) ch (χ' := 1) (fun g => (Ideal.Quotient.eq.2 (sm _)).symm) _ h.1

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces.RigidFaceTheta
