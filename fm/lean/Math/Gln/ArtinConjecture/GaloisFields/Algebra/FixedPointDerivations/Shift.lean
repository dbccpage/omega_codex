import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.SpecialPrimeStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Algebra.FixedPointDerivations.DerivationLocalisation
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open scoped BigOperators
namespace ArtinGaloisProofs.F8A_tw
open ArtinGalois.FA MvPowerSeries

section
variable {O : Type} [CommRing O] {m f : ℕ} [NeZero f]

def gp (k : ZMod f) : B0 O m f ≃ₐ[O] B0 O m f :=
  renameEquiv O (Equiv.prodCongr (Equiv.refl (Fin m)) (Equiv.addRight k))

lemma cyclicShift_shiftBy (k : ZMod f) (x : B0 O m f) : cyclicVariableShift O m f (gp k x) = gp (k + 1) x := by
  show rename _ (rename _ x) = rename _ x
  rw [rename_rename]
  congr 2
  funext ⟨z₁, z₂⟩
  simp [add_assoc]

lemma shiftBy_zero (x : B0 O m f) : gp 0 x = x := by
  show rename _ x = x
  simp

lemma diag_shiftBy (k : ZMod f) (x : B0 O m f) : diag O m f (gp k x) = diag O m f x := by
  show rename _ (rename _ x) = rename _ x
  rw [rename_rename]
  congr 2

lemma pderiv_shiftBy (k : ZMod f) (i : Fin m) (x : B0 O m f) :
    CompatibilityTheory.MvPowerSeries.pderiv O (i, 0) (gp k x) = gp k (CompatibilityTheory.MvPowerSeries.pderiv O (i, -k) x) := by
  have h := pderiv_renameEquiv (O := O) (Equiv.prodCongr (Equiv.refl (Fin m)) (Equiv.addRight k)) x (i, -k)
  simpa [gp] using h

lemma sum_range_eq {M : Type} [AddCommMonoid M] (F : ZMod f → M) :
    ∑ g ∈ Finset.range f, F (-(g : ZMod f)) = ∑ k, F k := by
  refine Finset.sum_nbij' (fun g => -(g : ZMod f)) (fun k => (-k).val) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro k _; simp [ZMod.val_lt]
  · intro g hg; simp [ZMod.val_cast_of_lt (Finset.mem_range.mp hg)]
  · intro k _; simp
  · intro g _; rfl

variable {q : Ideal (B0 O m f)} [q.IsPrime]

lemma gam_iterate (γB : BB O m f q ≃+* BB O m f q)
    (h : ∀ x, γB (toB O m f q x) = toB O m f q (cyclicVariableShift O m f x)) :
    ∀ (g : ℕ) x, (γB ^ g) (toB O m f q x) = toB O m f q (gp (g : ZMod f) x) := by
  intro g
  induction g with
  | zero => intro x; simp [shiftBy_zero]
  | succ g ih =>
    intro x
    rw [pow_succ']
    show γB ((γB ^ g) (toB O m f q x)) = _
    rw [ih, h, cyclicShift_shiftBy]
    simp

lemma mk_toB_congr {x y : B0 O m f} (h : diag O m f x = diag O m f y) :
    Ideal.Quotient.mk (LocalizedDiagonalIdeal₂ O m f q) (toB O m f q x) = Ideal.Quotient.mk _ (toB O m f q y) := by
  rw [Ideal.Quotient.eq, ← map_sub]
  exact Ideal.mem_map_of_mem _ (by simp [RingHom.mem_ker, h])

variable [IsNoetherianRing O]

lemma approx [IsLocalRing (BB O m f q)] (x : BB O m f q) (n : ℕ) :
    ∃ a s, IsUnit (toB O m f q s) ∧
      x * toB O m f q s - toB O m f q a ∈ IsLocalRing.maximalIdeal (BB O m f q) ^ n := by
  set L := Localization.AtPrime q
  obtain ⟨l, h0⟩ := approx_completion (R := L) x n
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj q.primeCompl l
  refine ⟨a, s, (IsLocalization.map_units L s).map (algebraMap L (BB O m f q)), ?_⟩
  have h1 : x * toB O m f q s - toB O m f q a = (x - algebraMap L _ l) * toB O m f q s := by
    have h2 := congrArg (algebraMap L (BB O m f q)) has
    rw [map_mul] at h2
    rw [sub_mul]
    exact congrArg (fun t => x * toB O m f q s - t) h2.symm
  rw [h1]
  exact Ideal.mul_mem_right _ _ h0

variable [IsLocalRing (BB O m f q)] [IsNoetherianRing (LocalizedBaseQuotient O m f q)] [IsLocalRing (LocalizedBaseQuotient O m f q)]

lemma eq_of_forall_mem {u v : LocalizedBaseQuotient O m f q}
    (h : ∀ n, u - v ∈ IsLocalRing.maximalIdeal (LocalizedBaseQuotient O m f q) ^ n) : u = v := by
  have h1 : u - v ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal (LocalizedBaseQuotient O m f q) ^ n := Ideal.mem_iInf.mpr h
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top] at h1
  exact sub_eq_zero.mp h1

lemma mk_max (x : BB O m f q) (hx : x ∈ IsLocalRing.maximalIdeal (BB O m f q)) :
    Ideal.Quotient.mk (LocalizedDiagonalIdeal₂ O m f q) x ∈ IsLocalRing.maximalIdeal (LocalizedBaseQuotient O m f q) := by
  haveI : IsLocalHom (Ideal.Quotient.mk (LocalizedDiagonalIdeal₂ O m f q)) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
  exact fun h => hx (IsUnit.of_map _ x h)

lemma hom_eq (u v : BB O m f q →+* LocalizedBaseQuotient O m f q)
    (hu : ∀ x ∈ IsLocalRing.maximalIdeal _, u x ∈ IsLocalRing.maximalIdeal _)
    (hv : ∀ x ∈ IsLocalRing.maximalIdeal _, v x ∈ IsLocalRing.maximalIdeal _)
    (h : ∀ x, u (toB O m f q x) = v (toB O m f q x)) (x : BB O m f q) : u x = v x := by
  refine eq_of_forall_mem fun n => ?_
  obtain ⟨a, s, hs, hmem⟩ := approx x n
  rw [← Ideal.mul_unit_mem_iff_mem _ (hs.map u)]
  have hb : ∀ (w : BB O m f q →+* LocalizedBaseQuotient O m f q),
      (∀ x ∈ IsLocalRing.maximalIdeal _, w x ∈ IsLocalRing.maximalIdeal _) →
      w (x * toB O m f q s - toB O m f q a) ∈ IsLocalRing.maximalIdeal (LocalizedBaseQuotient O m f q) ^ n := by
    intro w hw
    have h1 := Ideal.mem_map_of_mem w hmem
    rw [Ideal.map_pow] at h1
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hw) _ h1
  have e : (u x - v x) * u (toB O m f q s)
      = u (x * toB O m f q s - toB O m f q a) - v (x * toB O m f q s - toB O m f q a) := by
    simp only [map_sub, map_mul, ← h]; ring
  rw [e]
  exact sub_mem (hb u hu) (hb v hv)

lemma der_eq (d₁ d₂ : BB O m f q →+ LocalizedBaseQuotient O m f q)
    (h₁ : IsDer (Ideal.Quotient.mk _) d₁) (h₂ : IsDer (Ideal.Quotient.mk _) d₂)
    (h : ∀ x, d₁ (toB O m f q x) = d₂ (toB O m f q x)) (x : BB O m f q) : d₁ x = d₂ x := by
  refine eq_of_forall_mem fun n => ?_
  obtain ⟨a, s, hs, hmem⟩ := approx x (n + 1)
  rw [← Ideal.mul_unit_mem_iff_mem _ (hs.map (Ideal.Quotient.mk (LocalizedDiagonalIdeal₂ O m f q)))]
  have hd : ∀ u v, (d₁ - d₂) (u * v) = Ideal.Quotient.mk _ u * (d₁ - d₂) v
      + Ideal.Quotient.mk _ v * (d₁ - d₂) u := by
    intro u v
    simp only [AddMonoidHom.sub_apply, h₁ u v, h₂ u v]; ring
  have h1 := leibniz_pow _ (Ideal.Quotient.mk _) (d₁ - d₂) hd _ mk_max n _ hmem
  have e : (d₁ x - d₂ x) * Ideal.Quotient.mk _ (toB O m f q s)
      = (d₁ - d₂) (x * toB O m f q s - toB O m f q a) := by
    rw [map_sub, hd]
    simp [h, mul_comm]
  rw [e]; exact h1

end

lemma exists_d {O : Type} [CommRing O] {m f : ℕ} [NeZero f] (q : Ideal (B0 O m f)) [q.IsPrime]
    (i : Fin m) : ∃ d : BB O m f q →+ LocalizedBaseQuotient O m f q, IsDer (Ideal.Quotient.mk _) d ∧
      ∀ x, d (toB O m f q x) = Ideal.Quotient.mk _ (toB O m f q (CompatibilityTheory.MvPowerSeries.pderiv O (i, 0) x)) := by
  obtain ⟨δ, hδ, hδA⟩ := exists_localisation (L := Localization.AtPrime q) q.primeCompl
    (CompatibilityTheory.MvPowerSeries.pderiv O ((i, 0) : Fin m × ZMod f)).toLinearMap.toAddMonoidHom
    (fun x y => (CompatibilityTheory.MvPowerSeries.pderiv O ((i, 0) : Fin m × ZMod f)).leibniz x y)
  obtain ⟨E, hE, hEA⟩ := exists_extension (IsLocalRing.maximalIdeal (Localization.AtPrime q)) δ hδ
  refine ⟨(Ideal.Quotient.mk (LocalizedDiagonalIdeal₂ O m f q)).toAddMonoidHom.comp E, fun x y => ?_, fun x => ?_⟩
  · simp [hE]
  · simp only [toB, RingHom.comp_apply, AddMonoidHom.comp_apply, hEA, hδA]
    rfl

lemma fixed_point_derivations_at_prime (hcore : AbstractTwistedTraceLemma) (O : Type) [CommRing O] [IsNoetherianRing O]
    (m f : ℕ) [NeZero f] (q : Ideal (B0 O m f)) [q.IsPrime]
    (hR : IsRegularLocalRing (BB O m f q)) (hRb : IsRegularLocalRing (LocalizedBaseQuotient O m f q))
    (hdom : IsDomain (LocalizedBaseQuotient O m f q)) (hchar : CharZero (LocalizedBaseQuotient O m f q))
    (hex : ∃! γB : BB O m f q ≃+* BB O m f q, ∀ x, γB (toB O m f q x) = toB O m f q (cyclicVariableShift O m f x))
    (γB : BB O m f q ≃+* BB O m f q) (hγ : ∀ x, γB (toB O m f q x) = toB O m f q (cyclicVariableShift O m f x))
    (𝕂 : Type) [Field 𝕂] [IsAlgClosed 𝕂] [Algebra (LocalizedBaseQuotient O m f q) 𝕂] [FaithfulSMul (LocalizedBaseQuotient O m f q) 𝕂]
    (D : Fin m → Derivation ℤ 𝕂 𝕂)
    (hD1 : ∀ i (z : LocalizedBaseQuotient O m f q), D i (algebraMap _ 𝕂 z) ∈ (algebraMap (LocalizedBaseQuotient O m f q) 𝕂).range)
    (hD2 : ∀ i (x x' : B0 O m f), diag O m f x' = CompatibilityTheory.MvPowerSeries.pderiv O i (diag O m f x) →
      D i (algebraMap (LocalizedBaseQuotient O m f q) 𝕂 (Ideal.Quotient.mk _ (toB O m f q x))) =
        algebraMap (LocalizedBaseQuotient O m f q) 𝕂 (Ideal.Quotient.mk _ (toB O m f q x')))
    (𝒜 : Type) [CommRing 𝒜] [Algebra (BB O m f q) 𝒜] [Module.Finite (BB O m f q) 𝒜]
    (γ : 𝒜 ≃+* 𝒜) (hγA : ∀ x, γ (algebraMap _ 𝒜 x) = algebraMap _ 𝒜 (γB x))
    (het : ∀ (Q : Ideal 𝒜) [Q.IsPrime], Q.comap (algebraMap (BB O m f q) 𝒜) = LocalizedDiagonalIdeal₂ O m f q →
      Algebra.IsEtaleAt (BB O m f q) Q)
    (j : ℕ) (a : Fin j → 𝒜) (ha : ∀ k, γ (a k) = a k) (c : 𝒜) (i : Fin j → Fin m) :
    let Φ : Set (𝒜 →+* 𝕂) := {y | (∀ x, y (algebraMap _ 𝒜 x) =
        algebraMap (LocalizedBaseQuotient O m f q) 𝕂 (Ideal.Quotient.mk _ x)) ∧ ∀ x, y (γ x) = y x}
    Φ.Finite ∧ ∃ z : LocalizedBaseQuotient O m f q,
      ∑ᶠ y ∈ Φ, y c * Matrix.det (Matrix.of fun k l => D (i l) (y (a k))) =
        (f : 𝕂) ^ j * algebraMap (LocalizedBaseQuotient O m f q) 𝕂 z := by
  obtain ⟨γ0, _, huniq⟩ := hex
  haveI := hR
  haveI := hRb
  haveI := hdom
  haveI := hchar
  haveI : (LocalizedDiagonalIdeal₂ O m f q).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp hdom
  have hinj : Function.Injective (algebraMap (LocalizedBaseQuotient O m f q) 𝕂) := FaithfulSMul.algebraMap_injective _ _
  haveI : CharZero 𝕂 := charZero_of_injective_algebraMap hinj
  have hit := gam_iterate γB hγ
  have hpow : γB ^ f = 1 := by
    have h1 : γB ^ (f + 1) = γB := by
      rw [huniq γB hγ]
      apply huniq
      intro x
      rw [← huniq γB hγ, hit]
      congr 1
      have h := cyclicShift_shiftBy (0 : ZMod f) x
      rw [shiftBy_zero, zero_add] at h
      simp [h]
    rwa [pow_succ, mul_eq_right] at h1
  have htriv : ∀ x, γB x - x ∈ LocalizedDiagonalIdeal₂ O m f q := by
    intro x
    rw [← Ideal.Quotient.eq]
    refine hom_eq ((Ideal.Quotient.mk _).comp γB.toRingHom) (Ideal.Quotient.mk _) ?_ mk_max ?_ x
    · intro y hy
      refine mk_max _ ?_
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
      simpa using hy
    · intro y
      show Ideal.Quotient.mk _ (γB (toB O m f q y)) = _
      rw [hγ]
      refine mk_toB_congr ?_
      have h := cyclicShift_shiftBy (0 : ZMod f) y
      rw [shiftBy_zero] at h
      rw [h, diag_shiftBy]
  have hmkg : ∀ (g : ℕ) x, Ideal.Quotient.mk (LocalizedDiagonalIdeal₂ O m f q) ((γB ^ g) x) = Ideal.Quotient.mk _ x := by
    intro g
    induction g with
    | zero => intro x; simp
    | succ g ih =>
      intro x
      rw [pow_succ']
      show Ideal.Quotient.mk _ (γB ((γB ^ g) x)) = _
      rw [Ideal.Quotient.eq.mpr (htriv _), ih]
  choose d hd hdB using fun l => exists_d q (i l)
  choose D' hD' using fun l z => hD1 (i l) z
  have hsum : ∀ l x, D (i l) (algebraMap (LocalizedBaseQuotient O m f q) 𝕂 (Ideal.Quotient.mk _ x)) =
      algebraMap (LocalizedBaseQuotient O m f q) 𝕂 (∑ g ∈ Finset.range f, d l ((γB ^ g) x)) := by
    intro l x
    let e₁ : BB O m f q →+ LocalizedBaseQuotient O m f q :=
      AddMonoidHom.mk' (fun x => D' l (Ideal.Quotient.mk _ x)) fun u v => hinj (by
        simp [hD', map_add])
    let e₂ : BB O m f q →+ LocalizedBaseQuotient O m f q :=
      AddMonoidHom.mk' (fun x => ∑ g ∈ Finset.range f, d l ((γB ^ g) x)) fun u v => by
        simp [Finset.sum_add_distrib]
    have he₁ : IsDer (Ideal.Quotient.mk _) e₁ := fun u v => hinj (by
      simp [e₁, hD', map_add, map_mul, Derivation.leibniz, smul_eq_mul])
    have he₂ : IsDer (Ideal.Quotient.mk _) e₂ := fun u v => by
      simp only [e₂, AddMonoidHom.mk'_apply, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hd l, hmkg, hmkg]
    have he : ∀ y, e₁ (toB O m f q y) = e₂ (toB O m f q y) := by
      intro y
      refine hinj ?_
      show algebraMap _ 𝕂 (D' l _) = algebraMap _ 𝕂 (∑ g ∈ Finset.range f, d l _)
      rw [hD', hD2 (i l) y (∑ g ∈ Finset.range f, CompatibilityTheory.MvPowerSeries.pderiv O (i l, -(g : ZMod f)) y) ?_]
      · congr 1
        simp only [map_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [hit, hdB, pderiv_shiftBy]
        exact mk_toB_congr (diag_shiftBy _ _).symm
      · rw [sum_range_eq fun k => CompatibilityTheory.MvPowerSeries.pderiv O (i l, k) y]
        exact chain y (i l)
    have h := der_eq e₁ e₂ he₁ he₂ he x
    rw [← hD']
    exact congrArg _ h
  exact hcore (BB O m f q) (LocalizedDiagonalIdeal₂ O m f q) f γB (NeZero.pos f) hpow htriv 𝕂 j d (fun l => D (i l))
    hd hsum 𝒜 γ hγA het a ha c

end ArtinGaloisProofs.F8A_tw

namespace ArtinGalois.FA

theorem fixed_point_derivations_holds : TwistedTraceLemmaOfAbstract := by
  intro hset hcore p _ O _ _ _ _ _ _ m f _ q _ hq γB hγ 𝕂 _ _ _ _ _ D hD1 hD2 𝒜 _ _ _ γ hγA het
  obtain ⟨hR, hRb, hdom, hchar, hex, -⟩ := hset p O m f q hq
  exact ArtinGaloisProofs.F8A_tw.fixed_point_derivations_at_prime hcore O m f q hR hRb hdom hchar hex γB hγ 𝕂 D hD1 hD2 𝒜 γ hγA het

theorem fixed_point_derivations_variant_holds : SpecialPrimeTwistedTraceOfAbstract := by
  intro hset hcore p _ O _ _ _ _ _ _ m f _ q _ hq hsp γB hγ 𝕂 _ _ _ _ _ D hD1 hD2 𝒜 _ _ _ γ hγA het
  obtain ⟨hR, hRb, hdom, hchar, hex, -⟩ := hset p O m f q hq hsp
  exact ArtinGaloisProofs.F8A_tw.fixed_point_derivations_at_prime hcore O m f q hR hRb hdom hchar hex γB hγ 𝕂 D hD1 hD2 𝒜 γ hγA het

end ArtinGalois.FA
