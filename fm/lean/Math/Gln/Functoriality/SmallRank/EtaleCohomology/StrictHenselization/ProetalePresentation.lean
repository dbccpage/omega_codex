import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.Cohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory

theorem appTop_spm_apply {B O : Type} [CommRing B] [CommRing O] (ψ : B →+* O) (b : B) :
    (Scheme.ΓSpecIso (CommRingCat.of O)).hom ((specMapOfRingHom₂ ψ).appTop ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b)) = ψ b := by
  change ((specMapOfRingHom₂ ψ).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of O)).hom) _ = _
  rw [Scheme.ΓSpecIso_naturality]
  simp

theorem sh_proEt {B O : Type} [CommRing B] [CommRing O] (ψ : B →+* O) (hp : IsProEt (specMapOfRingHom₂ ψ)) :
    ∃ (ι : Type) (R : ι → CommRingCat.{0}) (g : ∀ i, B →+* R i) (h : ∀ i, R i →+* O),
      Nonempty ι ∧ (∀ i, (g i).Etale) ∧ (∀ i, (h i).comp (g i) = ψ) ∧ (∀ y, ∃ i z, h i z = y) ∧
      (∀ b, ψ b = 0 → ∃ i, g i b = 0) := by
  obtain ⟨I, _, _, F, π, ⟨hl⟩, hF⟩ := hp
  let D := F ⋙ Over.forget (Sp B)
  let c := (Over.forget (Sp B)).mapCone (Cone.mk _ π)
  have hc : IsLimit c := isLimitOfPreserves (Over.forget (Sp B)) hl
  have hA : ∀ i, IsAffine (D.obj i) := fun i => by
    exact @isAffine_of_isAffineHom _ _ (F.obj i).hom (hF i).2 _
  let g : ∀ i, B →+* Γ(D.obj i, ⊤) := fun i =>
    (F.obj i).hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
  let h : ∀ i, Γ(D.obj i, ⊤) →+* O := fun i =>
    (Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom.comp (π.app i).left.appTop.hom
  have hcomp : ∀ i, (h i).comp (g i) = ψ := fun i => by
    ext b
    have hw : (π.app i).left ≫ (F.obj i).hom = specMapOfRingHom₂ ψ := Over.w (π.app i)
    rw [← appTop_spm_apply ψ b, ← hw, Scheme.Hom.comp_appTop]
    rfl
  refine ⟨I, fun i => Γ(D.obj i, ⊤), g, h, IsCofiltered.nonempty, fun i => ?_, hcomp, fun y => ?_, fun b hb => ?_⟩
  · have : IsAffine (F.obj i).left := hA i
    refine RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective ?_)
      (HasRingHomProperty.appTop (P := @Etale) _ (hF i).1)
    exact (Scheme.ΓSpecIso (CommRingCat.of B)).symm.commRingCatIsoToRingEquiv.bijective
  · obtain ⟨i, t, ht⟩ := exists_appTop_π_eq_of_isAffine_of_isLimit D c hc
      ((Scheme.ΓSpecIso (CommRingCat.of O)).inv y)
    refine ⟨i, t, ?_⟩
    change (Scheme.ΓSpecIso (CommRingCat.of O)).hom ((c.π.app i).appTop t) = y
    rw [ht]
    simp
  · let i := (IsCofiltered.nonempty (C := I)).some
    have hs : (c.π.app i).appTop (g i b) = 0 := by
      have e : h i (g i b) = 0 := by rw [← RingHom.comp_apply, hcomp, hb]
      apply (Scheme.ΓSpecIso (CommRingCat.of O)).commRingCatIsoToRingEquiv.injective
      refine e.trans ?_
      exact (map_zero _).symm
    obtain ⟨j, f, hj⟩ := exists_appTop_map_eq_zero_of_isAffine_of_isLimit D c hc i (g i b) hs
    refine ⟨j, ?_⟩
    have hw : (F.map f).left ≫ (F.obj i).hom = (F.obj j).hom := Over.w (F.map f)
    have hw' : (F.obj j).hom.appTop = (F.obj i).hom.appTop ≫ (F.map f).left.appTop := by
      rw [← hw, Scheme.Hom.comp_appTop]
    rw [← hj]
    exact congrArg (fun φ : Γ(Sp B, ⊤) ⟶ Γ((F.obj j).left, ⊤) => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b)) hw'

end EtaleCohomologyTheory
end
end
section
open CategoryTheory AlgebraicGeometry Polynomial
noncomputable section
namespace EtaleCohomologyTheory

theorem comp_eq_of_spm_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S)
    (c : R →+* T) (h : specMapOfRingHom₂ a ≫ specMapOfRingHom₂ b = specMapOfRingHom₂ c) : a.comp b = c := by
  rw [← Spec.map_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

variable {Ω : Type} [Field Ω]

theorem sh_eval_ne {f : Polynomial Ω} {a : Ω} (e : Localization.Away f →+* Ω)
    (he : ∀ p : Polynomial Ω, e (algebraMap _ _ p) = p.eval a) : f.eval a ≠ 0 := by
  rw [← he]
  exact ((IsLocalization.Away.algebraMap_isUnit f).map e).ne_zero

theorem sh_f_ne {f : Polynomial Ω} {a : Ω} (e : Localization.Away f →+* Ω)
    (he : ∀ p : Polynomial Ω, e (algebraMap _ _ p) = p.eval a) : f ≠ 0 := by
  rintro rfl
  exact sh_eval_ne e he (eval_zero)

theorem sh_ker {f : Polynomial Ω} {a : Ω} (e : Localization.Away f →+* Ω)
    (he : ∀ p : Polynomial Ω, e (algebraMap _ _ p) = p.eval a) (b : Localization.Away f) (hb : e b = 0) :
    b ∈ Ideal.span {algebraMap (Polynomial Ω) (Localization.Away f) (X - C a)} := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) b
  have hp : p.eval a = 0 := by
    rw [← he, ← IsLocalization.mk'_spec (Localization.Away f) p s, map_mul, hb, zero_mul]
  have hd : (X - C a) * (p /ₘ (X - C a)) = p := mul_divByMonic_eq_iff_isRoot.2 hp
  rw [Ideal.mem_span_singleton']
  refine ⟨IsLocalization.mk' (Localization.Away f) (p /ₘ (X - C a)) s, ?_⟩
  rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, hd]

end EtaleCohomologyTheory
end
end
section
open IsLocalRing Polynomial
noncomputable section
namespace EtaleCohomologyTheory

theorem sh_roots {O : Type*} [CommRing O] [HenselianLocalRing O] [IsSepClosed (ResidueField O)] (n : ℕ)
    (hn : (n : ResidueField O) ≠ 0) (u : O) (hu : IsUnit u) : ∃ v, v ^ n = u := by
  have n0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hu0 : residue O u ≠ 0 := (residue_ne_zero_iff_isUnit u).2 hu
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root (X ^ n - C (residue O u))
    (by rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero n0)]; exact_mod_cast n0)
    (separable_X_pow_sub_C _ hn hu0)
  obtain ⟨a0, rfl⟩ := residue_surjective (R := O) x
  have hx' : residue O a0 ^ n = residue O u := by
    simpa [IsRoot, sub_eq_zero] using hx
  have hx0 : residue O a0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow n0] at hx'
    exact hu0 hx'.symm
  obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian (X ^ n - C u) (monic_X_pow_sub_C u n0) a0
    (by
      rw [← residue_eq_zero_iff]
      simp [hx'])
    (by
      have e : eval a0 (derivative (X ^ n - C u)) = (n : O) * a0 ^ (n - 1) := by simp [derivative_X_pow]
      rw [e]
      apply (residue_ne_zero_iff_isUnit _).1
      rw [map_mul, map_pow, map_natCast]
      exact mul_ne_zero hn (pow_ne_zero _ hx0))
  refine ⟨a, ?_⟩
  simpa [IsRoot, sub_eq_zero] using ha

theorem sh_away {O L : Type*} [CommRing O] [IsDomain O] [Field L] [Algebra O L] [IsFractionRing O L]
    (t x : O) (ht : t ≠ 0) (hform : ∀ y : O, y ≠ 0 → ∃ (u : O) (m : ℕ), IsUnit u ∧ y = u * t ^ m)
    (w : O) (k : ℕ) (hw : IsUnit w) (hx : x = w * t ^ (k + 1)) : IsLocalization.Away x L := by
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact mul_ne_zero hw.ne_zero (pow_ne_zero _ ht)
  show IsLocalization (Submonoid.powers x) L
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, j, rfl⟩
    exact IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective O L)).2 (pow_ne_zero _ hx0))
  · intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨u, m, hu, rfl⟩ := hform b hb0
    refine ⟨⟨a * (↑hu.unit⁻¹ * w ^ m * t ^ (k * m)), ⟨x ^ m, m, rfl⟩⟩, ?_⟩
    have hxm : x ^ m = u * t ^ m * (↑hu.unit⁻¹ * w ^ m * t ^ (k * m)) := by
      have e : u * ↑hu.unit⁻¹ = 1 := hu.mul_val_inv
      rw [hx]
      linear_combination (-(w ^ m * t ^ (m + k * m))) * e
    have hb' : algebraMap O L (u * t ^ m) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective O L)).2 hb0
    simp only
    rw [hxm, map_mul, map_mul (algebraMap O L) a, div_mul_eq_mul_div, mul_div_assoc, ← map_mul]
    · field_simp
      rw [map_mul]
      ring
  · intro y y' hyy
    exact ⟨1, by rw [IsFractionRing.injective O L hyy]⟩

end EtaleCohomologyTheory
end
end
section
open IsLocalRing TensorProduct
noncomputable section
namespace EtaleCohomologyTheory

theorem sh_pow_form {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (t : A)
    (ht : maximalIdeal A = Ideal.span {t}) (z : A) : z = 0 ∨ ∃ (u : A) (m : ℕ), IsUnit u ∧ z = u * t ^ m := by
  classical
  by_cases hz : z = 0
  · exact Or.inl hz
  right
  have hI := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A) (maximalIdeal.isMaximal A).ne_top
  have ex : ∃ n, z ∉ maximalIdeal A ^ n := by
    by_contra H
    push Not at H
    apply hz
    have : z ∈ ⨅ n, maximalIdeal A ^ n := Submodule.mem_iInf _ |>.2 H
    rw [hI] at this
    simpa using this
  have hn : z ∉ maximalIdeal A ^ Nat.find ex := Nat.find_spec ex
  have n0 : Nat.find ex ≠ 0 := by
    intro h0
    apply hn
    rw [h0, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  obtain ⟨k, hk⟩ : ∃ k, Nat.find ex = k + 1 := Nat.exists_eq_succ_of_ne_zero n0
  have hk' : z ∈ maximalIdeal A ^ k := not_not.1 (Nat.find_min ex (show k < Nat.find ex by omega))
  rw [ht, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hk'
  obtain ⟨w, hw⟩ := hk'
  refine ⟨w, k, ?_, hw.symm⟩
  by_contra hu
  have hw' : w ∈ maximalIdeal A := hu
  rw [ht, Ideal.mem_span_singleton'] at hw'
  obtain ⟨v, hv⟩ := hw'
  apply hn
  rw [hk, ht, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  exact ⟨v, by rw [← hw, ← hv]; ring⟩


theorem sh_core {B R O : Type} [CommRing B] [CommRing R] [CommRing O] [Algebra B R] [Algebra.Etale B R]
    [IsNoetherianRing B] [IsLocalRing O] (h : R →+* O) (t : B) (ht0 : h (algebraMap B R t) ∈ maximalIdeal O)
    (ht : ∀ b, h (algebraMap B R b) ∈ maximalIdeal O → b ∈ Ideal.span {t}) (z : R) :
    h z = 0 ∨ ∃ (u : O) (m : ℕ), IsUnit u ∧ h z = u * h (algebraMap B R t) ^ m := by
  let q : Ideal R := (maximalIdeal O).comap h
  have : q.IsPrime := Ideal.comap_isPrime h _
  let p : Ideal B := q.under B
  have : q.LiesOver p := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing B R
  have hmap := ((Algebra.isUnramifiedAt_iff_map_eq B p q).1 inferInstance).2
  have hmax : maximalIdeal (Localization.AtPrime q) =
      Ideal.span {algebraMap B (Localization.AtPrime q) t} := by
    rw [← hmap]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro b hb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 (ht b hb)
      rw [Ideal.mem_comap, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ (show t ∈ p from ht0)
  have hu : ∀ y : q.primeCompl, IsUnit (h y) := fun y => by
    by_contra hne
    exact y.2 ((mem_maximalIdeal _).2 hne)
  let ℓ : Localization.AtPrime q →+* O := IsLocalization.lift (M := q.primeCompl) hu
  have hℓ : ∀ x, ℓ (algebraMap R _ x) = h x := IsLocalization.lift_eq hu
  rcases sh_pow_form _ hmax (algebraMap R (Localization.AtPrime q) z) with h0 | ⟨u, m, hu', he⟩
  · left
    rw [← hℓ, h0, map_zero]
  · right
    refine ⟨ℓ u, m, hu'.map ℓ, ?_⟩
    rw [← hℓ, he, map_mul, map_pow, IsScalarTower.algebraMap_apply B R (Localization.AtPrime q), hℓ]


theorem sh_alg {B R L : Type} [CommRing B] [IsDomain B] [CommRing R] [Field L] [Algebra B R]
    [Algebra.Etale B R] [Algebra B L] (h : R →+* L) (hc : h.comp (algebraMap B R) = algebraMap B L)
    (hinj : Function.Injective (algebraMap B L)) (z : R) : IsAlgebraic B (h z) := by
  let K := FractionRing B
  let : Algebra K L := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower B K L := IsScalarTower.of_algebraMap_eq
    (fun x => (IsFractionRing.lift_algebraMap hinj x).symm)
  rw [IsFractionRing.isAlgebraic_iff B K L]
  have : Algebra.QuasiFinite B R := inferInstance
  have : Module.Finite K (K ⊗[B] R) := Module.Finite.of_quasiFinite
  have hi : IsIntegral K ((1 : K) ⊗ₜ[B] z) := Algebra.IsIntegral.isIntegral _
  let g : R →ₐ[B] L := { h with commutes' := fun b => congrArg (· b) hc }
  let Φ : K ⊗[B] R →ₐ[K] L := Algebra.TensorProduct.lift (Algebra.ofId K L) g (fun _ _ => Commute.all _ _)
  have := hi.map Φ
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at this
  exact this.isAlgebraic

end EtaleCohomologyTheory
end
end
section
open CategoryTheory AlgebraicGeometry Polynomial IsLocalRing
noncomputable section
namespace EtaleCohomologyTheory
section sh5
variable {Ω : Type} [Field Ω] {f : Polynomial Ω} {a : Ω} {e : Localization.Away f →+* Ω}
  {O : Type} [CommRing O] [SH O] {ψ : Localization.Away f →+* O} {r : ResidueField O →+* Ω}

theorem sh_mem_max (hre : (r.comp (residue O)).comp ψ = e) (b : Localization.Away f) :
    ψ b ∈ maximalIdeal O ↔ e b = 0 := by
  rw [← residue_eq_zero_iff, ← hre, RingHom.comp_apply, RingHom.comp_apply, map_eq_zero_iff r r.injective]

theorem sh_B_dom (he : ∀ p : Polynomial Ω, e (algebraMap _ _ p) = p.eval a) : IsDomain (Localization.Away f) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (sh_f_ne e he))

theorem sh_B_inj (he : ∀ p : Polynomial Ω, e (algebraMap _ _ p) = p.eval a) :
    Function.Injective (algebraMap (Polynomial Ω) (Localization.Away f)) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (sh_f_ne e he))

theorem sh_inj (he : ∀ p : Polynomial Ω, e (algebraMap _ _ p) = p.eval a) (hpe : IsProEt (specMapOfRingHom₂ ψ)) :
    Function.Injective ψ := by
  have := sh_B_dom he
  rw [injective_iff_map_eq_zero]
  intro b hb
  by_contra hb0
  obtain ⟨ι, R, g, h, -, het, hc, -, hP2⟩ := sh_proEt ψ hpe
  obtain ⟨i, hi⟩ := hP2 b hb
  let := (g i).toAlgebra
  have : Algebra.Etale (Localization.Away f) (R i) := het i
  have reg := (IsSMulRegular.of_ne_zero (M := Localization.Away f) hb0).of_flat (S := R i)
  have h1 : (1 : R i) = 0 := by
    apply reg
    change g i b • (1 : R i) = g i b • 0
    rw [hi, zero_smul, zero_smul]
  have := congrArg (h i) h1
  rw [map_one, map_zero] at this
  exact one_ne_zero this

theorem sh_form (he : ∀ p : Polynomial Ω, e (algebraMap _ _ p) = p.eval a)
    (hre : (r.comp (residue O)).comp ψ = e) (hpe : IsProEt (specMapOfRingHom₂ ψ)) (y : O) (hy : y ≠ 0) :
    ∃ (u : O) (m : ℕ), IsUnit u ∧ y = u * ψ (algebraMap _ _ (X - C a)) ^ m := by
  obtain ⟨ι, R, g, h, -, het, hc, hP1, -⟩ := sh_proEt ψ hpe
  obtain ⟨i, z, rfl⟩ := hP1 y
  let := (g i).toAlgebra
  have : Algebra.Etale (Localization.Away f) (R i) := het i
  have hψ : ∀ b, h i (algebraMap (Localization.Away f) (R i) b) = ψ b := fun b => by
    rw [← hc i]
    rfl
  rcases sh_core (h i) (algebraMap (Polynomial Ω) (Localization.Away f) (X - C a))
    (by rw [hψ, sh_mem_max hre, he]; simp)
    (fun b hb => sh_ker e he b ((sh_mem_max hre b).1 (by rwa [hψ] at hb))) z with h0 | ⟨u, m, hu, hz⟩
  · exact absurd h0 hy
  · exact ⟨u, m, hu, by rw [hz, hψ]⟩

theorem sh_t_ne (he : ∀ p : Polynomial Ω, e (algebraMap _ _ p) = p.eval a) (hpe : IsProEt (specMapOfRingHom₂ ψ)) (m : ℕ) :
    ψ (algebraMap (Polynomial Ω) (Localization.Away f) (X - C a)) ^ m ≠ 0 := by
  rw [← map_pow, ← map_pow]
  intro h0
  have h1 := sh_B_inj he (sh_inj he hpe (h0.trans (map_zero ψ).symm) |>.trans (map_zero _).symm)
  exact pow_ne_zero m (X_sub_C_ne_zero a) h1

theorem sh_dom (he : ∀ p : Polynomial Ω, e (algebraMap _ _ p) = p.eval a)
    (hre : (r.comp (residue O)).comp ψ = e) (hpe : IsProEt (specMapOfRingHom₂ ψ)) : IsDomain O := by
  have : NoZeroDivisors O := by
    refine ⟨fun {y y'} hyy => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨u, m, hu, rfl⟩ := sh_form he hre hpe y hne.1
    obtain ⟨u', m', hu', rfl⟩ := sh_form he hre hpe y' hne.2
    apply sh_t_ne he hpe (m + m')
    have e1 : u * u' * ψ (algebraMap (Polynomial Ω) (Localization.Away f) (X - C a)) ^ (m + m') = 0 := by
      rw [← hyy]
      ring
    simpa [(hu.mul hu').mul_right_eq_zero] using e1
  exact NoZeroDivisors.to_isDomain O

end sh5
end EtaleCohomologyTheory
end
end
section
open CategoryTheory AlgebraicGeometry Polynomial IsLocalRing
noncomputable section
namespace EtaleCohomologyTheory
section sh7
variable {Ω : Type} [Field Ω] {f : Polynomial Ω} {a : Ω} {e : Localization.Away f →+* Ω}
  {O : Type} [CommRing O] [SH O] {ψ : Localization.Away f →+* O}

theorem sh_trdeg [IsDomain O] (he : ∀ p : Polynomial Ω, e (algebraMap _ _ p) = p.eval a)
    (hpe : IsProEt (specMapOfRingHom₂ ψ)) :
    @Algebra.trdeg Ω (FractionRing O) _ _ (((algebraMap O (FractionRing O)).comp
        (ψ.comp ((algebraMap (Polynomial Ω) (Localization.Away f)).comp C))).toAlgebra) ≤ 1 := by
  let L := FractionRing O
  let B := Localization.Away f
  have := sh_B_dom he
  let φ : Polynomial Ω →+* L := (algebraMap O L).comp (ψ.comp (algebraMap (Polynomial Ω) B))
  let i1 : Algebra Ω L := ((algebraMap O L).comp (ψ.comp ((algebraMap (Polynomial Ω) B).comp C))).toAlgebra
  let i2 : Algebra (Polynomial Ω) L := φ.toAlgebra
  let iB : Algebra B L := ((algebraMap O L).comp ψ).toAlgebra
  have : IsScalarTower Ω (Polynomial Ω) L := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have : IsScalarTower (Polynomial Ω) B L := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have hinjB : Function.Injective (algebraMap B L) := (IsFractionRing.injective O L).comp (sh_inj he hpe)
  have hφ : Function.Injective φ := hinjB.comp (sh_B_inj he)
  have : FaithfulSMul (Polynomial Ω) L := (faithfulSMul_iff_algebraMap_injective _ _).2 hφ
  have : Algebra.IsAlgebraic (Polynomial Ω) B := IsLocalization.isAlgebraic B (Submonoid.powers f)
  have hO : ∀ w : O, IsAlgebraic (Polynomial Ω) (algebraMap O L w) := by
    intro w
    obtain ⟨ι, R, g, h, -, het, hc, hP1, -⟩ := sh_proEt ψ hpe
    obtain ⟨i, x, rfl⟩ := hP1 w
    let := (g i).toAlgebra
    have : Algebra.Etale B (R i) := het i
    have hc' : ((algebraMap O L).comp (h i)).comp (algebraMap B (R i)) = algebraMap B L := by
      rw [RingHom.comp_assoc]
      change (algebraMap O L).comp ((h i).comp (g i)) = _
      rw [hc]
      rfl
    exact IsAlgebraic.restrictScalars (R := Polynomial Ω) (S := B) (sh_alg ((algebraMap O L).comp (h i)) hc' hinjB x)
  have : Algebra.IsAlgebraic (Polynomial Ω) L := by
    refine ⟨fun z => ?_⟩
    obtain ⟨y, s, -, rfl⟩ := IsFractionRing.div_surjective (A := O) z
    rw [div_eq_mul_inv]
    exact (hO y).mul (IsAlgebraic.inv_iff.2 (hO s))
  have e1 := trdeg_add_eq Ω (Polynomial Ω) (A := L)
  rw [Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero] at e1
  exact e1.symm.le

end sh7
end EtaleCohomologyTheory
end
end
section
open CategoryTheory AlgebraicGeometry Polynomial IsLocalRing
noncomputable section
namespace EtaleCohomologyTheory
section sh6
variable {Ω : Type} [Field Ω] {f : Polynomial Ω} {a : Ω} {e : Localization.Away f →+* Ω}
  {O : Type} [CommRing O] [SH O] {ψ : Localization.Away f →+* O} {r : ResidueField O →+* Ω}

theorem sh_unit (hre : (r.comp (residue O)).comp ψ = e) (b : Localization.Away f) (hb : e b ≠ 0) :
    IsUnit (ψ b) := by
  by_contra hu
  exact hb ((sh_mem_max hre b).1 hu)

theorem isLocalization_away_fractionRing_of_isProEt [IsDomain O] (he : ∀ p : Polynomial Ω, e (algebraMap _ _ p) = p.eval a)
    (hre : (r.comp (residue O)).comp ψ = e) (hpe : IsProEt (specMapOfRingHom₂ ψ)) (h : Polynomial Ω) (h0 : h ≠ 0)
    (ha : h.eval a = 0) : IsLocalization.Away (ψ (algebraMap _ _ h)) (FractionRing O) := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd h h0 a
  have hm : 0 < h.rootMultiplicity a := (rootMultiplicity_pos h0).2 ha
  obtain ⟨k, hk⟩ : ∃ k, h.rootMultiplicity a = k + 1 := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hqa : q.eval a ≠ 0 := fun h' => hnd (dvd_iff_isRoot.2 h')
  refine sh_away (ψ (algebraMap _ _ (X - C a))) _ (by simpa using sh_t_ne he hpe 1)
    (sh_form he hre hpe) (ψ (algebraMap _ _ q)) k (sh_unit hre _ (by rwa [he])) ?_
  conv_lhs => rw [hq, hk]
  rw [map_mul, map_mul, map_pow, map_pow, mul_comm]

theorem sh_rootsO (r : ResidueField O →+* Ω) (n : ℕ) (hn : (n : Ω) ≠ 0) (u : O)
    (hu : IsUnit u) : ∃ v, v ^ n = u := by
  have := SH.sep (A := O)
  refine sh_roots n (fun h0 => hn ?_) u hu
  rw [← map_natCast r, h0, map_zero]

end sh6
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
noncomputable section
namespace EtaleCohomologyTheory
section sh
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
theorem exists_strLoc_line (f : Polynomial Ω) (a : Ω) (e : Localization.Away f →+* Ω)
    (he : ∀ p : Polynomial Ω, e (algebraMap _ _ p) = p.eval a) :
    ∃ (O : Type) (_ : CommRing O) (_ : SH O) (_ : IsDomain O) (ψ : Localization.Away f →+* O)
      (r : IsLocalRing.ResidueField O →+* Ω),
      IsProEt (specMapOfRingHom₂ ψ) ∧ (r.comp (IsLocalRing.residue O)).comp ψ = e ∧
      ¬ IsUnit (ψ (algebraMap _ _ (X - C a))) ∧
      (∀ y : O, y ≠ 0 → ∃ (u : O) (m : ℕ), IsUnit u ∧ y = u * ψ (algebraMap _ _ (X - C a)) ^ m) ∧
      (∀ n : ℕ, (n : Ω) ≠ 0 → ∀ u : O, IsUnit u → ∃ v, v ^ n = u) ∧
      (∀ h : Polynomial Ω, h ≠ 0 → h.eval a = 0 → IsLocalization.Away (ψ (algebraMap _ _ h)) (FractionRing O)) ∧
      @Algebra.trdeg Ω (FractionRing O) _ _ (((algebraMap O (FractionRing O)).comp
        (ψ.comp ((algebraMap (Polynomial Ω) (Localization.Away f)).comp C))).toAlgebra) ≤ 1 := by
  obtain ⟨O, _, _, s, r, hpe, hx, -⟩ := exists_strLoc (X := Sp (Localization.Away f)) ⟨Ω, specMapOfRingHom₂ e⟩
  let ψ : Localization.Away f →+* O := (Spec.preimage s).hom
  have hs : specMapOfRingHom₂ ψ = s := by
    change Spec.map (CommRingCat.ofHom (Spec.preimage s).hom) = s
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hre : (r.comp (IsLocalRing.residue O)).comp ψ = e := comp_eq_of_spm_comp _ _ _ (by rw [hs]; exact hx)
  have hpe' : IsProEt (specMapOfRingHom₂ ψ) := hs ▸ hpe
  have := sh_dom he hre hpe'
  refine ⟨O, inferInstance, inferInstance, this, ψ, r, hpe', hre, ?_, sh_form he hre hpe',
    fun n hn u hu => sh_rootsO r n hn u hu, isLocalization_away_fractionRing_of_isProEt he hre hpe', sh_trdeg he hpe'⟩
  have hm := (sh_mem_max hre (algebraMap (Polynomial Ω) (Localization.Away f) (X - C a))).2 (by rw [he]; simp)
  exact (IsLocalRing.mem_maximalIdeal _).1 hm
end sh
end EtaleCohomologyTheory
end
end
