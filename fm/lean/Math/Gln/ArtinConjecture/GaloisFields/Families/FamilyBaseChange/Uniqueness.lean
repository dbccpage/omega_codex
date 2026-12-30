import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.HeckePolynomialPowers
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F9o_uniq
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

section
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)

theorem alg_inj : Function.Injective (algebraMap 𝓕.A 𝓕.TT) := fun _ _ h =>
  IsFractionRing.injective 𝓕.A (FractionRing 𝓕.A) (congrArg Subtype.val h)

theorem dense (up : Up) (af : FamilyThroughAnchorTheorems) {h : 𝓕.TT} (hh : h ≠ 0) : ∃ χ x Fs, 𝓕.Appr χ x Fs ∧ x h ≠ 0 := by
  obtain ⟨H, C, rfl, h0, -⟩ := up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, -, -, -, -, -, hd, -⟩ := (af B D c H C 𝓕.can h0).2 φ0 𝓕
  exact hd h hh

theorem sep (up : Up) (af : FamilyThroughAnchorTheorems) {χ : Arith D} {x x' : 𝓕.TT →+* Ql B.p} (hx : 𝓕.Cl χ x) (hx' : 𝓕.Cl χ x')
    (h : ∀ w, Off D w → (𝓕.FamilyHeckePolynomial w).map x = (𝓕.FamilyHeckePolynomial w).map x') : x = x' := by
  obtain ⟨H, C, rfl, h0, -⟩ := up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hs⟩ := (af B D c H C 𝓕.can h0).2 φ0 𝓕
  exact hs χ x x' hx hx' h

theorem vanish (up : Up) (af : FamilyThroughAnchorTheorems) (t : bT D c)
    (ht : ∀ᶠ n in NatHyperfilter₂, ∀ f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p, f (t.at n) = 0) : 𝓕.πT t = 0 := by
  by_contra h
  obtain ⟨χ, x, Fs, ⟨-, ⟨f, -, hf⟩, -⟩, hx⟩ := dense 𝓕 up af h
  exact hx (tendsto_nhds_unique (hf t) (tendsto_const_nhds.congr' (ht.mono fun n hn => (hn (f n)).symm)))

end
end ArtinGaloisProofs.F9o_uniq

open ArtinGalois.Fam ArtinGaloisProofs.F9o_uniq in
theorem ArtinGalois.Fam.F9_one.pUniq_holds : ArtinGalois.Fam.F9_one.BaseChangeMapUnique := by
  unfold ArtinGalois.Fam.F9_one.BaseChangeMapUnique
  intro _ up _ins _weightRingProperties₂ af _tw B D c 𝔊 φ0 𝓕 D' L 𝔊' φ0' 𝓕' f₁ f₂ hS b₁ b₂
  obtain ⟨⟨hs₁, hp₁⟩, -, -, h₁, hh₁, hc₁⟩ := b₁
  obtain ⟨⟨hs₂, hp₂⟩, -, -, h₂, hh₂, hc₂⟩ := b₂
  have hK : D.K ≤ D'.K := ArtinGaloisProofs.F8T_form.reach_le L.reach
  have hH : ∀ w', Off D' w' → (𝓕'.FamilyHeckePolynomial w').map f₁ = (𝓕'.FamilyHeckePolynomial w').map f₂ := by
    intro w' hw'
    obtain ⟨e, he⟩ := deg_const hK w'
    have hw : Off D fun n => AutomorphicTensorProduct.und hK (w' n) := by
      filter_upwards [hw', L.hR] with n hn hR
      refine ArtinGaloisProofs.F8T_form.out_of hS hK n (fun _ i v' hv => ?_) (w' n) hn
      obtain ⟨i', -, h⟩ := hR.2.1 i v' hv
      exact ⟨i', h⟩
    exact unique (hp₁ w' _ e hw' hw he) (hp₂ w' _ e hw' hw he)
  have hne : ∀ h : 𝓕.A, 𝓕.x0 h ≠ 0 → algebraMap 𝓕.A 𝓕.TT h ≠ 0 := fun h hh h0 =>
    hh (by rw [(map_eq_zero_iff _ (alg_inj 𝓕)).1 h0, map_zero])
  refine RingHom.ext fun t => ?_
  by_contra ht
  obtain ⟨χ, x, Fs, hA, hx⟩ := dense 𝓕 up af
    (mul_ne_zero (sub_ne_zero.2 ht) (mul_ne_zero (hne h₁ hh₁) (hne h₂ hh₂)))
  rw [map_mul, map_mul, map_sub] at hx
  obtain ⟨hx0, hxh⟩ := mul_ne_zero_iff.1 hx
  obtain ⟨χ₁, Fs₁, hA₁, -⟩ := hc₁ χ x Fs hA (mul_ne_zero_iff.1 hxh).1
  obtain ⟨χ₂, Fs₂, hA₂, -⟩ := hc₂ χ x Fs hA (mul_ne_zero_iff.1 hxh).2
  have hcl : 𝓕'.Cl χ₁ (x.comp f₂) := by
    refine ⟨hA₂.1.1, hA₁.1.2.1, ?_⟩
    have e : (x.comp f₂).comp (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT) = (x.comp f₁).comp (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT) :=
      RingHom.ext fun a => congrArg x ((hs₂ a).trans (hs₁ a).symm)
    rw [e]
    exact hA₁.1.2.2
  have heq := sep 𝓕' up af hA₁.1 hcl fun w' hw' => by rw [← Polynomial.map_map, hH w' hw', Polynomial.map_map]
  exact hx0 (sub_eq_zero.2 (RingHom.congr_fun heq t))

open ArtinGalois.Fam ArtinGaloisProofs.F9o_uniq in
theorem ArtinGalois.Fam.F9_one.pPow_holds : ArtinGalois.Fam.F9_one.HeckePolynomialRootPowers := by
  unfold ArtinGalois.Fam.F9_one.HeckePolynomialRootPowers
  intro _ up _weightRingProperties₂ af B D c 𝔊 φ0 𝓕 D' τ τT hτ hpow w' w e hw' hw he
  refine of_coeff (fun L _ _ y => ArtinGaloisProofs.FamilyInductionBase.limitHeckePolynomial_exists_eq_prod 𝓕.πT y w) fun k => ?_
  rw [FamilyThroughAnchor.FamilyHeckePolynomial, ← map_rootPowerCoeff, coeff_map, RingHom.comp_apply, ← sub_eq_zero, ← map_sub]
  refine vanish 𝓕 up af _ ?_
  filter_upwards [hpow, hw', hw, he] with n hn hn' hnw hne f
  have h' := coeff_at (hn ⟨w' n, hn'⟩ ⟨w n, hnw⟩ e hne) f k
  rw [coeff_map, ← map_heckePolynomial_levelProj w' n hn', ← map_heckePolynomial_levelProj w n hnw, ← map_rootPowerCoeff, coeff_map] at h'
  show f (prT D c n (τT ((LimitHeckePolynomial₂ D' c w').coeff k) - rootPowerCoeff D.N e (LimitHeckePolynomial₂ D c w) k)) = 0
  rw [map_sub, map_sub, show prT D c n (τT ((LimitHeckePolynomial₂ D' c w').coeff k)) = τ n (prT D' c n ((LimitHeckePolynomial₂ D' c w').coeff k))
    from hτ _ n, h', sub_self]
