import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.Restriction

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.DeformationLinkStatements

noncomputable section
namespace ArtinGaloisProofs.LiftingTowerInduction
open ArtinGaloisProofs.LiftingIteration (jac_map jac_comap lift_push unr_push std_push completeLocal_of_surjective_target completeLocal_of_surjective)
open ArtinGaloisProofs.LiftOfSeedRepresentation (mem_gal_adjoin_iff_fixes r_mul isComplete_integers_of_finiteDimensional rs0)

variable {p : ℕ} [Fact p.Prime] {E : Cf p} {D : CompleteNoetherianLocalAlgebra E}

structure Inv (δ s : Qb) (F₀ F : Fld) (V : Finset (Ideal Zb)) (ρl : Ideal Zb → Rep p D.R)
    (x₀ x₁ : D.R →ₐ[OE E] OE E) (r₀ : Rep p (OO E)) (K : Ideal D.R) (r : Rep p (D.R ⧸ K)) : Prop where
  lift : ArtinGalois.Lift.IsLift δ s F r
  unr : UnrOff δ F (fun P => (p : Zb) ∈ P) r
  std : ArtinGalois.Lift.Std δ F₀ F V ρl (Ideal.Quotient.mk K) r
  a0 : AtPt (Gal F) K r (x₀ : D.R →+* OE E) (push (p0 E) r₀)
  a1 : AtPt (Gal F) K r (x₁ : D.R →+* OE E) (push (p1 E) r₀)
  img : ∀ X : Matrix (Fin p) (Fin p) (D.R ⧸ K),
    (∀ a b, X a b ∈ (RingHom.ker x₀ ⊓ RingHom.ker x₁).map (Ideal.Quotient.mk K)) →
    ∃ g ∈ Gal (kF δ F), (r g).val = 1 + X

theorem x_surj (x : D.R →ₐ[OE E] OE E) : Function.Surjective (x : D.R →+* OE E) := fun o =>
  ⟨algebraMap _ _ o, by simp⟩

theorem complete_deformationRing (fd : FiniteDimensional ℚ_[p] E) (x : D.R →ₐ[OE E] OE E) : IsCompleteNoetherianLocal₅ p D.R :=
  completeLocal_of_surjective_target D.complete _ (x_surj x) (isComplete_integers_of_finiteDimensional fd)

theorem res_eq (fd : FiniteDimensional ℚ_[p] E) (x₀ x₁ : D.R →ₐ[OE E] OE E) (d : D.R) :
    rs E (x₀ d) = rs E (x₁ d) := by
  have := (isComplete_integers_of_finiteDimensional fd).loc
  obtain ⟨o, ho⟩ := D.res d
  have key : ∀ x : D.R →ₐ[OE E] OE E, rs E (x d) = rs E o := by
    intro x
    have h1 : x (d - algebraMap _ D.R o) ∈ IsLocalRing.maximalIdeal (OE E) := by
      rw [← IsLocalRing.ringJacobson_eq_maximalIdeal] at ho ⊢
      rw [← jac_comap (x : D.R →+* OE E) (x_surj x)] at ho
      simpa using ho
    rw [← rs0, map_sub, map_sub, sub_eq_zero] at h1
    simpa using h1
  rw [key, key]

theorem inv_base (fd : FiniteDimensional ℚ_[p] E) {δ s : Qb} {F₀ : Fld} {V : Finset (Ideal Zb)}
    {ρl : Ideal Zb → Rep p D.R} {x₀ x₁ : D.R →ₐ[OE E] OE E} {r : Rep p (OO E)}
    (hl : ArtinGalois.Lift.IsLift δ s F₀ r) (hu : UnrOff δ F₀ (fun P => (p : Zb) ∈ P) r)
    (hfam : Fam (kF δ F₀) V (push (p0 E) r) (push (p1 E) r) D x₀ x₁ ρl)
    (K : Ideal D.R) (hK : K = RingHom.ker x₀ ⊓ RingHom.ker x₁) :
    ∃ r' : Rep p (D.R ⧸ K), Inv δ s F₀ F₀ V ρl x₀ x₁ r K r' := by
  let Φ : D.R →+* OO E := RingHom.codRestrict ((x₀ : D.R →+* OE E).prod (x₁ : D.R →+* OE E)) (OO E)
    fun d => res_eq fd x₀ x₁ d
  have hΦ : Function.Surjective Φ := by
    rintro ⟨⟨a, b⟩, hab⟩
    obtain ⟨d, h0, h1⟩ := hfam.onto a b hab
    exact ⟨d, Subtype.ext (Prod.ext h0 h1)⟩
  have hker : ∀ d, d ∈ K ↔ Φ d = 0 := by
    intro d
    rw [hK]
    constructor
    · rintro ⟨h0, h1⟩
      exact Subtype.ext (Prod.ext h0 h1)
    · intro h
      exact ⟨congrArg (fun z : OO E => z.1.1) h, congrArg (fun z : OO E => z.1.2) h⟩
  let e : D.R ⧸ K →+* OO E := Ideal.Quotient.lift K Φ fun d hd => (hker d).1 hd
  have he : Function.Bijective e := by
    refine ⟨(injective_iff_map_eq_zero e).2 fun z hz => ?_, Ideal.Quotient.lift_surjective_of_surjective K _ hΦ⟩
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hker d).2 hz)
  let φ : OO E →+* D.R ⧸ K := (RingEquiv.ofBijective e he).symm.toRingHom
  have heφ : ∀ z, e (φ z) = z := fun z => (RingEquiv.ofBijective e he).apply_symm_apply z
  have hφ : Function.Surjective φ := (RingEquiv.ofBijective e he).symm.surjective
  have hat : ∀ (g : G) (i j : Fin p) (a : D.R), Ideal.Quotient.mk K a = (push φ r g).val i j →
      Φ a = (r g).val i j := by
    intro g i j a ha
    have := congrArg e ha
    simpa [push, heφ, e] using this
  refine ⟨push φ r, lift_push hl φ hφ, unr_push hu φ fun _ h => h, ?_, ?_, ?_, ?_⟩
  · intro P hP g hg
    refine ⟨push φ r g, fun x hx => ?_⟩
    have hgc : g⁻¹ * x * g ∈ loc (kF δ F₀) P := by
      refine Subgroup.mem_inf.2 ⟨?_, mul_mem (mul_mem (inv_mem hg) (Subgroup.mem_inf.1 hx).2) hg⟩
      have h1 : x • g • P = g • P := MulAction.mem_stabilizer_iff.1 (Subgroup.mem_inf.1 hx).1
      exact MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, mul_smul, h1, inv_smul_smul])
    have key : push (Ideal.Quotient.mk K) (ρl P) (g⁻¹ * x * g) = push φ r (g⁻¹ * x * g) := by
      ext i j
      apply he.1
      have k0 := congrArg (fun Z : GL (Fin p) (OE E) => Z.val i j) (hfam.at0 P hP _ hgc)
      have k1 := congrArg (fun Z : GL (Fin p) (OE E) => Z.val i j) (hfam.at1 P hP _ hgc)
      simp only [push, Matrix.GeneralLinearGroup.map_apply, heφ]
      exact Subtype.ext (Prod.ext k0 k1)
    have hl' := lift_push hl φ hφ
    have hxg : x ∈ Gal (kF δ F₀) := (Subgroup.mem_inf.1 hx).2
    rw [key, r_mul hl' (mul_mem (inv_mem hg) hxg) hg, r_mul hl' (inv_mem hg) hxg,
      ArtinGaloisProofs.LiftOfSeedRepresentation.r_inv hl' hg]
    group
  · intro g _ i j a ha
    exact congrArg (fun z : OO E => z.1.1) (hat g i j a ha)
  · intro g _ i j a ha
    exact congrArg (fun z : OO E => z.1.2) (hat g i j a ha)
  · intro X hX
    refine ⟨1, one_mem _, ?_⟩
    have hX0 : X = 0 := by
      ext a b
      obtain ⟨d, hd, e'⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (hX a b)
      rw [← e', Matrix.zero_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hK ▸ hd)
    have h1 : push φ r 1 = 1 := by
      have := r_mul (lift_push hl φ hφ) (one_mem (Gal (kF δ F₀))) (one_mem _)
      rw [mul_one] at this
      exact left_eq_mul.1 this
    simp [hX0, h1]

theorem inv_step (ha : ArtinGalois.AutomorphyLiftingGlobalData.OneLayerAnnihilation) (hb : ArtinGalois.AutomorphyLiftingGlobalData.RamificationRemoval) {δ s : Qb} {T T' : Finset ℕ} {Fs F₀ F : Fld}
    {V : Finset (Ideal Zb)} {ρl : Ideal Zb → Rep p D.R} {x₀ x₁ : D.R →ₐ[OE E] OE E} {r₀ : Rep p (OO E)}
    (h7 : 7 ≤ p) (hpT : p ∉ T) (hT : ∀ l ∈ T, l.Prime) (hFs : FiniteDimensional ℚ Fs) (hk : compositumField δ s F₀ ≤ Fs)
    (fd : FiniteDimensional ℚ_[p] E) (hF₀ : FiniteDimensional ℚ F₀) (hok : Ok δ s F) (hF : F₀ ≤ F)
    (hP : Places p δ s F₀ V)
    (hloc : ∀ P ∈ V, IsHom (loc (kF δ F₀) P) (ρl P) ∧ LocalLiftingRing.Cont (loc (kF δ F₀) P) (Ring.jacobson D.R) (ρl P))
    (K K' : Ideal D.R) (hle : K' ≤ K) (hKa : K ≤ RingHom.ker x₀ ⊓ RingHom.ker x₁)
    (hmK : Ring.jacobson D.R * K ≤ K') (r : Rep p (D.R ⧸ K)) (hr : Inv δ s F₀ F V ρl x₀ x₁ r₀ K r) :
    ∃ (m : ℕ) (t : ℕ → Fld) (r' : Rep p (D.R ⧸ K')), ArtinGalois.Data.Tower p T T' Fs F m t ∧ Ok δ s (t m) ∧ F ≤ t m ∧
      Inv δ s F₀ (t m) V ρl x₀ x₁ r₀ K' r' := by
  let mk' := Ideal.Quotient.mk K'
  have hsur : Function.Surjective mk' := Ideal.Quotient.mk_surjective
  let J : Ideal (D.R ⧸ K') := K.map mk'
  have hnt : Nontrivial (D.R ⧸ K') := Ideal.Quotient.nontrivial_iff.2 fun h =>
    (RingHom.ker_ne_top (x₀ : D.R →+* OE E)) (top_le_iff.1 (h ▸ (hle.trans (hKa.trans inf_le_left))))
  have hD := complete_deformationRing fd x₀
  have := hD.loc
  have hA : IsCompleteNoetherianLocal₅ p (D.R ⧸ K') := completeLocal_of_surjective hD mk' hsur
  have := hA.loc
  have hj : Ring.jacobson (D.R ⧸ K') = (Ring.jacobson D.R).map mk' := by
    rw [← jac_comap mk' hsur, Ideal.map_comap_of_surjective _ hsur]
  have hmJ : Ring.jacobson (D.R ⧸ K') * J = ⊥ := by
    rw [hj, ← Ideal.map_mul, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hmK
  have haJ : (RingHom.ker x₀ ⊓ RingHom.ker x₁) ≤ Ring.jacobson D.R := by
    refine inf_le_left.trans ?_
    rw [← jac_comap (x₀ : D.R →+* OE E) (x_surj x₀)]
    exact fun d hd => by
      rw [Ideal.mem_comap]
      exact (show (x₀ : D.R →+* OE E) d = 0 from hd) ▸ zero_mem _
  have hJj : J ≤ Ring.jacobson (D.R ⧸ K') := hj ▸ Ideal.map_mono (hKa.trans haJ)
  have : Finite J := finite_ideal hA J hmJ
  let e : D.R ⧸ K →+* (D.R ⧸ K') ⧸ J :=
    Ideal.Quotient.lift K ((Ideal.Quotient.mk J).comp mk') fun a hka =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem mk' hka)
  have he : Function.Surjective e :=
    Ideal.Quotient.lift_surjective_of_surjective K _ (Ideal.Quotient.mk_surjective.comp hsur)
  have hei : ∀ a : D.R, ∀ z : D.R ⧸ K, Ideal.Quotient.mk J (mk' a) = e z → Ideal.Quotient.mk K a = z := by
    intro a z h
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Ideal.Quotient.eq, ← map_sub] at h
    exact Ideal.Quotient.eq.2 ((Ideal.mem_quotient_iff_mem hle).1 h)
  obtain ⟨r', B, hB, hBT, hl', hov, hstd, hu', himg⟩ := ha p δ s F (D.R ⧸ K') J h7 hok hA inferInstance
    (sq_bot J hmJ hJj) T F₀ V D.R ρl mk' (push e r) hmJ hpT hT hF₀ hF hP
    (fun P hPV => locHom_push (hloc P hPV).1 (hloc P hPV).2 mk' hsur) (lift_push hr.lift e he)
    (unr_push hr.unr e fun _ h => h) (std_push hr.std e)
  have hk' : compositumField δ s F ≤ Fs ⊔ F :=
    sup_le le_sup_right ((le_sup_right.trans hk).trans le_sup_left)
  have hfin : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
      (r' '' (Ine P ⊓ Gal F : Subgroup G)).Finite ∧ ∀ g ∈ Ine P ⊓ Gal F, g δ = δ := by
    intro P hPm hpP
    refine ⟨(finite_red J).subset ?_, fun g hg => (hr.unr P hPm hpP g hg).2⟩
    rintro _ ⟨g, hg, rfl⟩
    have h1 := hov g (Subgroup.mem_inf.1 hg).2
    simpa [push, (hr.unr P hPm hpP g hg).1] using h1
  obtain ⟨m, t, htow, hok', hu'', hsame⟩ := hb p δ s T T' B Fs F (D.R ⧸ K') r' h7 hok hA hT hB hBT hFs hk' hl' hu' hfin
  have hFt : F ≤ t m := by
    have key : ∀ i ≤ m, F ≤ t i := by
      intro i
      induction i with
      | zero => exact fun _ => htow.1.ge
      | succ i ih => exact fun hi => (ih (by omega)).trans (htow.2 i (by omega)).1.1
    exact key m le_rfl
  have hat : ∀ (x : D.R →+* OE E) (ρ : Rep p (OE E)), AtPt (Gal F) K r x ρ → AtPt (Gal (t m)) K' r' x ρ := by
    intro x ρ h g hg i j a hga
    refine h g (gal_le hFt hg) i j a (hei a _ ?_)
    have h1 := congrArg (fun Z : GL (Fin p) ((D.R ⧸ K') ⧸ J) => Z.val i j) (hov g (gal_le hFt hg))
    simpa [push, mk', hga] using h1
  refine ⟨m, t, r', htow, hok', hFt, lift_res hl' hFt, hu'', std_res hstd hFt,
    hat _ _ hr.a0, hat _ _ hr.a1, ?_⟩
  intro X hX
  choose a ha hax using fun i j => (Ideal.mem_map_iff_of_surjective _ hsur).1 (hX i j)
  obtain ⟨g, hg, hgX⟩ := hr.img ((Matrix.of a).map (Ideal.Quotient.mk K)) fun i j => Ideal.mem_map_of_mem _ (ha i j)
  have hY : ∀ i j, ((r' g).val - (1 + X)) i j ∈ J := by
    intro i j
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 := congrArg (fun Z : GL (Fin p) ((D.R ⧸ K') ⧸ J) => Z.val i j) (hov g (mem_gal_adjoin_iff_fixes.1 hg).1)
    simp only [push, Matrix.GeneralLinearGroup.map_apply] at h1
    rw [Matrix.sub_apply, map_sub, h1, hgX, sub_eq_zero]
    simp [Matrix.add_apply, Matrix.one_apply, apply_ite e, Matrix.map_apply, apply_ite (Ideal.Quotient.mk J), e, mk', ← hax]
  let y : Matrix (Fin p) (Fin p) J := Matrix.of fun i j => ⟨-((r' g).val - (1 + X)) i j, neg_mem (hY i j)⟩
  obtain ⟨h, hh, hhy⟩ := himg y
  have hop : op J y = 1 - ((r' g).val - (1 + X)) := by
    ext i j
    simp [op, y, sub_eq_add_neg]
  obtain ⟨g', hg', hgg⟩ := hsame (g * h) (mul_mem hg hh)
  refine ⟨g', hg', ?_⟩
  rw [hgg, r_mul hl' hg hh, Units.val_mul, hhy, hop]
  have hXj : ∀ i j, X i j ∈ Ring.jacobson (D.R ⧸ K') := fun i j => hj ▸ Ideal.map_mono haJ (hX i j)
  have hz : (X + ((r' g).val - (1 + X))) * ((r' g).val - (1 + X)) = 0 :=
    mat_mul_zero _ _ hmJ _ _ (fun i j => add_mem (hXj i j) (hJj (hY i j))) hY
  calc (r' g).val * (1 - ((r' g).val - (1 + X)))
      = 1 + X - (X + ((r' g).val - (1 + X))) * ((r' g).val - (1 + X)) := by noncomm_ring
    _ = 1 + X := by rw [hz, sub_zero]

end ArtinGaloisProofs.LiftingTowerInduction
