import Gln.AnabelianGeometry.RiemannExistence.PrimitiveElementStatements
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.LocalPresentation.Main

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open MvPolynomial

section PrimH

variable {n : ℕ} {h : MvPolynomial (Fin n) ℂ}

theorem hom_algebraMap_away_eq_eval (e : Pts (Localization.Away h) ≃ₜ NonvanishingLocus₃ h)
    (he : ∀ (φ : Pts (Localization.Away h)) (i : Fin n),
      (e φ : Fin n → ℂ) i = φ.hom (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) (X i)))
    (φ : Pts (Localization.Away h)) (a : MvPolynomial (Fin n) ℂ) :
    φ.hom (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) a) = eval (e φ : Fin n → ℂ) a := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [eval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    rfl
  | add p q hp hq => simp only [map_add]; rw [hp, hq]
  | mul_X p i hp => simp only [map_mul]; rw [hp, eval_X, he]

theorem exists_away_hom_eq_of_mem_localizationAwayFunctions (e : Pts (Localization.Away h) ≃ₜ NonvanishingLocus₃ h)
    (he : ∀ (φ : Pts (Localization.Away h)) (i : Fin n),
      (e φ : Fin n → ℂ) i = φ.hom (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) (X i)))
    {c : NonvanishingLocus₃ h → ℂ} (hc : c ∈ LocalizationAwayFunctions h) :
    ∃ α : Localization.Away h, ∀ φ : Pts (Localization.Away h), φ.hom α = c (e φ) := by
  obtain ⟨a, N, ha⟩ := hc
  refine ⟨IsLocalization.mk' (Localization.Away h) a (⟨h ^ N, N, rfl⟩ : Submonoid.powers h), fun φ => ?_⟩
  have hs := IsLocalization.mk'_spec (Localization.Away h) a (⟨h ^ N, N, rfl⟩ : Submonoid.powers h)
  have h1 := congrArg φ.hom hs
  rw [map_mul, hom_algebraMap_away_eq_eval e he, hom_algebraMap_away_eq_eval e he] at h1
  have hne : eval (e φ : Fin n → ℂ) h ^ N ≠ 0 := pow_ne_zero _ (e φ).2
  rw [ha, eq_div_iff hne]
  simpa [map_pow] using h1

theorem away_eq_zero_of_forall_hom_eq_zero (e : Pts (Localization.Away h) ≃ₜ NonvanishingLocus₃ h)
    (he : ∀ (φ : Pts (Localization.Away h)) (i : Fin n),
      (e φ : Fin n → ℂ) i = φ.hom (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) (X i)))
    (hh : h ≠ 0) (α : Localization.Away h)
    (hα : ∀ φ : Pts (Localization.Away h), φ.hom α = 0) : α = 0 := by
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) α
  dsimp only at hx
  subst hx
  have hs := IsLocalization.mk'_spec (Localization.Away h) a s
  have ha : a * h = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [map_mul, map_zero]
    by_cases hw : eval w h = 0
    · rw [hw, mul_zero]
    · have h1 := congrArg (e.symm ⟨w, hw⟩).hom hs
      rw [map_mul, hα, zero_mul, hom_algebraMap_away_eq_eval e he, e.apply_symm_apply] at h1
      have h2 : eval w a = 0 := by simpa using h1.symm
      rw [h2, zero_mul]
  have ha0 : a = 0 := (mul_eq_zero.1 ha).resolve_right hh
  rw [ha0, IsLocalization.mk'_zero]

theorem isUnit_away_of_forall_hom_ne_zero (e : Pts (Localization.Away h) ≃ₜ NonvanishingLocus₃ h)
    (he : ∀ (φ : Pts (Localization.Away h)) (i : Fin n),
      (e φ : Fin n → ℂ) i = φ.hom (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) (X i)))
    (α : Localization.Away h)
    (hα : ∀ φ : Pts (Localization.Away h), φ.hom α ≠ 0) : IsUnit α := by
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) α
  dsimp only at hx
  subst hx
  have hs := IsLocalization.mk'_spec (Localization.Away h) a s
  have hrad : h ∈ (Ideal.span {a} : Ideal (MvPolynomial (Fin n) ℂ)).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), MvPolynomial.mem_vanishingIdeal_iff]
    intro w hw
    rw [MvPolynomial.mem_zeroLocus_iff] at hw
    have hwa : eval w a = 0 := hw a (Ideal.mem_span_singleton_self a)
    show eval w h = 0
    by_contra hne
    apply hα (e.symm ⟨w, hne⟩)
    have h1 := congrArg (e.symm ⟨w, hne⟩).hom hs
    rw [map_mul, hom_algebraMap_away_eq_eval e he, hom_algebraMap_away_eq_eval e he, e.apply_symm_apply] at h1
    have hsne : eval w (s : MvPolynomial (Fin n) ℂ) ≠ 0 := by
      obtain ⟨k, hk⟩ := s.2
      rw [← hk, map_pow]
      exact pow_ne_zero _ hne
    have h2 : (e.symm ⟨w, hne⟩).hom (IsLocalization.mk' (Localization.Away h) a s) * eval w (s : MvPolynomial (Fin n) ℂ) = 0 := by
      simpa [hwa] using h1
    exact (mul_eq_zero.1 h2).resolve_right hsne
  obtain ⟨M, hM⟩ := hrad
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hM
  have hu : IsUnit (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) a) := by
    have h2 : IsUnit (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) (h ^ M)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h) h).pow M
    rw [← hc, map_mul] at h2
    exact isUnit_of_mul_isUnit_right h2
  rw [← hs] at hu
  exact isUnit_of_mul_isUnit_left hu

end PrimH

theorem etale_adjoinRoot {R : Type} [CommRing R] (f : Polynomial R) (hf : f.Monic)
    (hc : ∃ p₁ p₂ : Polynomial R, Polynomial.derivative f * p₁ + f * p₂ = 1) :
    Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨p₁, p₂, h12⟩ := hc
  let P : StandardEtalePair R := ⟨f, hf, 1, ⟨p₁, p₂, 0, by rw [pow_zero]; exact h12⟩⟩
  have hx : P.HasMap (AdjoinRoot.root f) := by
    refine ⟨?_, ?_⟩
    · show Polynomial.aeval (AdjoinRoot.root f) f = 0
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    · show IsUnit (Polynomial.aeval (AdjoinRoot.root f) (1 : Polynomial R))
      rw [map_one]; exact isUnit_one
  have hX : Polynomial.eval₂ (↑(Algebra.ofId R P.Ring) : R →+* P.Ring) P.X f = 0 := by
    have := P.hasMap_X.1
    rw [Polynomial.aeval_def] at this
    exact this
  let f1 : P.Ring →ₐ[R] AdjoinRoot f := P.lift (AdjoinRoot.root f) hx
  let f2 : AdjoinRoot f →ₐ[R] P.Ring := AdjoinRoot.liftAlgHom f (Algebra.ofId R P.Ring) P.X hX
  have h1 : f1.comp f2 = AlgHom.id R (AdjoinRoot f) :=
    AdjoinRoot.algHom_ext (by simp [f1, f2, StandardEtalePair.lift_X])
  have h2 : f2.comp f1 = AlgHom.id R P.Ring :=
    StandardEtalePair.hom_ext (by simp [f1, f2, StandardEtalePair.lift_X])
  exact Algebra.Etale.of_equiv (AlgEquiv.ofAlgHom f1 f2 h1 h2)

theorem primitiveElementReduction_proof : PrimitiveElementReduction := by
  intro h4 hBR hFiniteEtaleDef1 n h hh Y _ p hp hfin b hb hinj
  obtain ⟨e, he⟩ := hBR h hh
  let q : Y → NonvanishingLocus₃ h := fun y => e (p y)
  have hq : IsCoveringMap q := hp.homeomorph_comp e
  have hpre : ∀ x, q ⁻¹' {x} = p ⁻¹' {e.symm x} := fun x => by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, q, Homeomorph.eq_symm_apply]
  have hqfin : ∀ x, (q ⁻¹' {x}).Finite := fun x => by
    rw [hpre]; exact Set.finite_coe_iff.1 (hfin _)
  obtain ⟨d, hd⟩ := fibreCard_const h q hq
  let bf : Y → ℂ := fun y => (b : C(Y, ℂ)) y
  have hbB : bf ∈ IntegralContinuousFunctions h q := (hFiniteEtaleDef1 h hh e he p b).1 hb
  have hinjq : ∀ y y' : Y, q y = q y' → bf y = bf y' → y = y' := fun y y' h1 h2 =>
    hinj y y' (e.injective h1) h2
  obtain ⟨hcoef, -⟩ := h4 h q hq hqfin hh d hd bf bf hbB hbB
  have hα0 := fun k : ℕ => exists_away_hom_eq_of_mem_localizationAwayFunctions e he (hcoef k)
  choose α hα using hα0
  let χ : Polynomial (Localization.Away h) :=
    Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (α i) * Polynomial.X ^ (i : ℕ)
  have hχm : χ.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  have hnat : ∀ w, (fibrePolynomial₂ q hqfin bf w).natDegree = d := fun w =>
    (fibrePolynomial_natDegree q hqfin bf w).trans (hd w)
  have hχmap : ∀ φ : Pts (Localization.Away h),
      χ.map (φ.hom : Localization.Away h →+* ℂ) = fibrePolynomial₂ q hqfin bf (e φ) := by
    intro φ
    conv_rhs => rw [(fibrePolynomial_monic q hqfin bf (e φ)).as_sum, hnat]
    simp only [χ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, AlgHom.coe_toRingHom]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun i => Polynomial.C ((fibrePolynomial₂ q hqfin bf (e φ)).coeff i) * Polynomial.X ^ i) d]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hα]; rfl
  let bI : IntFun p := ⟨b, hb⟩
  have hkey : ∀ (y : Y) (P : Polynomial (Localization.Away h)),
      (ev p y).hom (Polynomial.eval₂ (toIntFun p) bI P) =
        (P.map ((p y).hom : Localization.Away h →+* ℂ)).eval (bf y) := by
    intro y P
    rw [Polynomial.eval_map]
    have h1 := Polynomial.hom_eval₂ P (toIntFun p) ((ev p y).hom : IntFun p →+* ℂ) bI
    have hc : ((ev p y).hom : IntFun p →+* ℂ).comp (toIntFun p) = ((p y).hom : _ →+* ℂ) :=
      RingHom.ext fun a => rfl
    rw [hc] at h1
    exact h1
  have hroot : ∀ y, (fibrePolynomial₂ q hqfin bf (q y)).eval (bf y) = 0 := fun y => by
    have : bf y ∈ (fibrePolynomial₂ q hqfin bf (q y)).roots := by
      rw [fibrePolynomial_roots]; exact Multiset.mem_map.2 ⟨y, (hqfin (q y)).mem_toFinset.2 rfl, rfl⟩
    exact Polynomial.isRoot_of_mem_roots this
  have hχb : Polynomial.eval₂ (toIntFun p) bI χ = 0 := by
    apply Subtype.ext; apply ContinuousMap.ext; intro y
    have := hkey y χ
    rw [hχmap (p y)] at this
    exact this.trans (hroot y)

  have hw0 : ∃ w : Fin n → ℂ, eval w h ≠ 0 := by
    by_contra hc
    apply hh
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    by_contra hx
    exact hc ⟨x, hx⟩
  obtain ⟨w0, hw0⟩ := hw0
  let φ0 : Pts (Localization.Away h) := e.symm ⟨w0, hw0⟩
  haveI : Nontrivial (Localization.Away h) := nontrivial_of_ne 0 1 (fun h01 => by
    have := congrArg φ0.hom h01
    simp at this)
  have hχdeg : χ.natDegree = d := by
    rw [← hχm.natDegree_map (φ0.hom : Localization.Away h →+* ℂ), hχmap φ0, hnat]
  have hnodup : ∀ w, (fibrePolynomial₂ q hqfin bf w).roots.Nodup := fun w => by
    rw [fibrePolynomial_roots]
    refine Multiset.Nodup.map_on (fun y hy y' hy' hbb => hinjq y y' ?_ hbb) (Finset.nodup _)
    have hy1 : y ∈ (hqfin w).toFinset := hy
    have hy2 : y' ∈ (hqfin w).toFinset := hy'
    have h1 : q y = w := (hqfin w).mem_toFinset.1 hy1
    have h2 : q y' = w := (hqfin w).mem_toFinset.1 hy2
    exact h1.trans h2.symm
  let s : ℂ := (-1) ^ (d * (d - 1) / 2)
  have hs0 : s ≠ 0 := pow_ne_zero _ (by norm_num)
  let ρ := χ.resultant (Polynomial.derivative χ) d (d - 1)
  have hdeg : 0 < d → ∀ w, 0 < (fibrePolynomial₂ q hqfin bf w).degree := fun hdpos w =>
    Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [hnat]; exact hdpos)
  have hδ : 0 < d → ∀ w, (fibrePolynomial₂ q hqfin bf w).discr ≠ 0 := fun hdpos w =>
    discr_ne_zero_of_nodup _ (fibrePolynomial_monic q hqfin bf w) (hdeg hdpos w) (hnodup w)
  have hρval : 0 < d → ∀ φ : Pts (Localization.Away h),
      φ.hom ρ = s * (fibrePolynomial₂ q hqfin bf (e φ)).discr := by
    intro hdpos φ
    have h1 := Polynomial.resultant_map_map χ (Polynomial.derivative χ) d (d - 1)
      (φ.hom : Localization.Away h →+* ℂ)
    rw [← Polynomial.derivative_map, hχmap φ] at h1
    have h2 := Polynomial.resultant_deriv (hdeg hdpos (e φ))
    rw [hnat, (fibrePolynomial_monic q hqfin bf (e φ)).leadingCoeff, mul_one] at h2
    rw [h2] at h1
    exact h1.symm
  have hρu : 0 < d → IsUnit ρ := fun hdpos => isUnit_away_of_forall_hom_ne_zero e he ρ (fun φ => by
    rw [hρval hdpos φ]; exact mul_ne_zero hs0 (hδ hdpos _))
  have hcond : ∃ p₁ p₂ : Polynomial (Localization.Away h),
      Polynomial.derivative χ * p₁ + χ * p₂ = 1 := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · subst hd0
      refine ⟨0, 1, ?_⟩
      simp [χ]
    · have hd1 : (Polynomial.derivative χ).natDegree ≤ d - 1 := by
        have := Polynomial.natDegree_derivative_le χ; rwa [hχdeg] at this
      obtain ⟨P1, Q1, -, -, hPQ⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (m := d) (n := d - 1)
        χ (Polynomial.derivative χ) hχdeg.le hd1 (Or.inl hdpos.ne')
      have hPQ' : χ * P1 + Polynomial.derivative χ * Q1 = Polynomial.C ρ := hPQ
      obtain ⟨u, hu⟩ := hρu hdpos
      refine ⟨Q1 * Polynomial.C (↑u⁻¹ : Localization.Away h), P1 * Polynomial.C (↑u⁻¹ : Localization.Away h), ?_⟩
      calc _ = (χ * P1 + Polynomial.derivative χ * Q1) * Polynomial.C (↑u⁻¹ : Localization.Away h) := by ring
        _ = 1 := by rw [hPQ', ← Polynomial.C_mul, ← hu, Units.mul_inv, Polynomial.C_1]
  let sA : Localization.Away h := (-1) ^ (d * (d - 1) / 2)
  have hsurj : ∀ F : IntFun p, ∃ P : Polynomial (Localization.Away h),
      Polynomial.eval₂ (toIntFun p) bI P = F := by
    intro F
    by_cases hY : IsEmpty Y
    · exact ⟨0, Subtype.ext (ContinuousMap.ext fun y => isEmptyElim y)⟩
    rw [not_isEmpty_iff] at hY
    obtain ⟨y0⟩ := hY
    have hdpos : 0 < d := by
      rw [← hd (q y0)]
      have := (hqfin (q y0)).to_subtype
      haveI : Nonempty (q ⁻¹' {q y0}) := ⟨⟨y0, rfl⟩⟩
      exact Nat.card_pos
    obtain ⟨u, hu⟩ := hρu hdpos
    have hFB : ((F : C(Y, ℂ)) : Y → ℂ) ∈ IntegralContinuousFunctions h q := (hFiniteEtaleDef1 h hh e he p F).1 F.2
    obtain ⟨-, a, ha, hrel⟩ := h4 h q hq hqfin hh d hd bf _ hbB hFB
    have hβ0 := fun j => exists_away_hom_eq_of_mem_localizationAwayFunctions e he (ha j)
    choose β hβ using hβ0
    refine ⟨Polynomial.C (↑u⁻¹ * sA) * ∑ j : Fin d, Polynomial.C (β j) * Polynomial.X ^ (j : ℕ), ?_⟩
    apply Subtype.ext; apply ContinuousMap.ext; intro y
    refine (hkey y _).trans ?_
    have hsA : (p y).hom sA = s := by simp [sA, s]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finset_sum,
      Polynomial.eval_pow, Polynomial.eval_X, AlgHom.coe_toRingHom, map_mul, hβ]
    rw [map_units_inv, hu, hρval hdpos (p y), hsA,
      show (∑ j : Fin d, a j (e (p y)) * bf y ^ (j : ℕ)) =
        (fibrePolynomial₂ q hqfin bf (e (p y))).discr * (F : C(Y, ℂ)) y from (hrel y).symm]
    have hδy := hδ hdpos (e (p y))
    calc _ = (s * s⁻¹) * ((fibrePolynomial₂ q hqfin bf (e (p y))).discr * ((fibrePolynomial₂ q hqfin bf (e (p y))).discr)⁻¹) *
          (F : C(Y, ℂ)) y := by ring
      _ = _ := by rw [mul_inv_cancel₀ hs0, mul_inv_cancel₀ hδy]; ring

  letI : Algebra (Localization.Away h) (IntFun p) := (toIntFun p).toAlgebra
  let L : AdjoinRoot χ →ₐ[Localization.Away h] IntFun p :=
    AdjoinRoot.liftAlgHom χ (Algebra.ofId (Localization.Away h) (IntFun p)) bI hχb
  have hL : ∀ P, L (AdjoinRoot.mk χ P) = Polynomial.eval₂ (toIntFun p) bI P := fun P =>
    AdjoinRoot.liftAlgHom_mk _ _ _ _ P
  have hLs : Function.Surjective L := fun F => by
    obtain ⟨P, hP⟩ := hsurj F
    exact ⟨AdjoinRoot.mk χ P, (hL P).trans hP⟩
  have hLi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [hL] at hz
    rw [AdjoinRoot.mk_eq_zero, ← Polynomial.modByMonic_eq_zero_iff_dvd hχm]
    have hR0 : Polynomial.eval₂ (toIntFun p) bI (P %ₘ χ) = 0 := by
      have := Polynomial.modByMonic_add_div P χ
      rw [← this, Polynomial.eval₂_add, Polynomial.eval₂_mul, hχb, zero_mul, add_zero] at hz
      exact hz
    have hcoeff : ∀ φ : Pts (Localization.Away h),
        (P %ₘ χ).map (φ.hom : Localization.Away h →+* ℂ) = 0 := by
      intro φ
      by_cases hR : P %ₘ χ = 0
      · rw [hR, Polynomial.map_zero]
      have hlt : (P %ₘ χ).natDegree < d := by
        have := Polynomial.natDegree_lt_natDegree hR (Polynomial.degree_modByMonic_lt P hχm)
        rwa [hχdeg] at this
      have := (hqfin (e φ)).to_subtype
      letI := Fintype.ofFinite (q ⁻¹' {e φ})
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (f := fun y : q ⁻¹' {e φ} => bf y.1) ?_ ?_ ?_
      · intro y y' hyy
        exact Subtype.ext (hinjq _ _ ((show q y.1 = e φ from y.2).trans (show q y'.1 = e φ from y'.2).symm) hyy)
      · intro y
        have hpy : p y.1 = φ := e.injective (show e (p y.1) = e φ from y.2)
        have := hkey y.1 (P %ₘ χ)
        rw [hR0, map_zero, hpy] at this
        exact this.symm
      · rw [Fintype.card_eq_nat_card, hd]
        exact lt_of_le_of_lt Polynomial.natDegree_map_le hlt
    refine Polynomial.ext fun k => ?_
    rw [Polynomial.coeff_zero]
    refine away_eq_zero_of_forall_hom_eq_zero e he hh _ fun φ => ?_
    have := congrArg (fun Q => Q.coeff k) (hcoeff φ)
    simpa [Polynomial.coeff_map] using this
  let E : AdjoinRoot χ ≃ₐ[Localization.Away h] IntFun p := AlgEquiv.ofBijective L ⟨hLi, hLs⟩
  have hEtA := etale_adjoinRoot χ hχm hcond
  have hFiA : Module.Finite (Localization.Away h) (AdjoinRoot χ) := (AdjoinRoot.powerBasis' hχm).finite
  have hEt : (toIntFun p).Etale := Algebra.Etale.of_equiv E
  have hFi : (toIntFun p).Finite := Module.Finite.equiv E.toLinearEquiv
  refine ⟨hEt, hFi, ?_⟩

  let T : Localization.Away h →ₐ[ℂ] IntFun p :=
    { toRingHom := toIntFun p,
      commutes' := fun c => Subtype.ext (ContinuousMap.ext fun y => (p y).hom.commutes c) }
  have hevs : Function.Surjective (ev p) := by
    intro ψ
    let φ : Pts (Localization.Away h) := (ψ.hom.comp T : Localization.Away h →ₐ[ℂ] ℂ)
    have hcomp : (ψ.hom : IntFun p →+* ℂ).comp (toIntFun p) = (φ.hom : _ →+* ℂ) :=
      RingHom.ext fun a => rfl
    have h0 : (ψ.hom : IntFun p →+* ℂ) (Polynomial.eval₂ (toIntFun p) bI χ) = 0 := by
      rw [hχb, map_zero]
    rw [Polynomial.hom_eval₂, hcomp, ← Polynomial.eval_map, hχmap φ] at h0
    have hmem : (ψ.hom : IntFun p →+* ℂ) bI ∈ (fibrePolynomial₂ q hqfin bf (e φ)).roots :=
      (Polynomial.mem_roots (fibrePolynomial_monic q hqfin bf (e φ)).ne_zero).2 h0
    rw [fibrePolynomial_roots] at hmem
    obtain ⟨y, hy, hyb⟩ := Multiset.mem_map.1 hmem
    have hy1 : y ∈ (hqfin (e φ)).toFinset := hy
    have hpy : p y = φ := e.injective ((hqfin (e φ)).mem_toFinset.1 hy1)
    refine ⟨y, ?_⟩
    refine AlgHom.ext (fun F => ?_)
    obtain ⟨P, rfl⟩ := hsurj F
    have h1 := Polynomial.hom_eval₂ P (toIntFun p) ((ev p y).hom : IntFun p →+* ℂ) bI
    have h2 := Polynomial.hom_eval₂ P (toIntFun p) (ψ.hom : IntFun p →+* ℂ) bI
    have hc1 : ((ev p y).hom : IntFun p →+* ℂ).comp (toIntFun p) = (φ.hom : _ →+* ℂ) := by
      rw [← hpy]; exact RingHom.ext fun a => rfl
    rw [hc1] at h1
    rw [hcomp] at h2
    have hb1 : ((ev p y).hom : IntFun p →+* ℂ) bI = (ψ.hom : IntFun p →+* ℂ) bI := hyb
    rw [hb1] at h1
    exact h1.trans h2.symm
  have hevi : Function.Injective (ev p) := by
    intro y y' hyy
    have hp' : p y = p y' := by
      refine AlgHom.ext (fun a => ?_)
      exact congrArg (fun ψ : Pts (IntFun p) => ψ.hom (toIntFun p a)) hyy
    exact hinj y y' hp' (congrArg (fun ψ : Pts (IntFun p) => ψ.hom bI) hyy)
  have hevc : Continuous (ev p) := by
    refine continuous_induced_rng.2 (continuous_pi fun F => ?_)
    exact (F : C(Y, ℂ)).continuous
  have hopen := open_onto_image q hq hqfin bf b.continuous (fun _ => True)
    (fun y _ y' h1 h2 => hinjq y y' h1 h2)
  let Φ : Pts (IntFun p) → (Fin n → ℂ) × ℂ := fun ψ =>
    (fun i => ψ.hom (toIntFun p (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) (X i))),
      ψ.hom bI)
  have hΦc : Continuous Φ :=
    (continuous_pi fun i => Pts.continuous_eval _).prodMk (Pts.continuous_eval _)
  have hΦev : ∀ y, Φ (ev p y) = ((q y : Fin n → ℂ), bf y) := fun y => by
    refine Prod.ext ?_ rfl
    funext i
    exact (he (p y) i).symm
  have hevo : IsOpenMap (ev p) := by
    intro O hO
    have hO' : IsOpen (Subtype.val ⁻¹' O : Set {y : Y // True}) := hO.preimage continuous_subtype_val
    obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.1 (hopen _ hO')
    have hEq : ev p '' O = Φ ⁻¹' W := by
      ext ψ
      constructor
      · rintro ⟨y, hyO, rfl⟩
        have hmem : Set.rangeFactorization (fun y : {y : Y // True} => ((q y.1 : Fin n → ℂ), bf y.1))
            ⟨y, trivial⟩ ∈ Set.rangeFactorization (fun y : {y : Y // True} => ((q y.1 : Fin n → ℂ), bf y.1)) ''
              (Subtype.val ⁻¹' O) := ⟨⟨y, trivial⟩, hyO, rfl⟩
        rw [← hWeq] at hmem
        show Φ (ev p y) ∈ W
        rw [hΦev]
        exact hmem
      · intro hψ
        obtain ⟨y, rfl⟩ := hevs ψ
        have hW1 : ((q y : Fin n → ℂ), bf y) ∈ W := by rw [← hΦev]; exact hψ
        have hmem : Set.rangeFactorization (fun y : {y : Y // True} => ((q y.1 : Fin n → ℂ), bf y.1))
            ⟨y, trivial⟩ ∈ Subtype.val ⁻¹' W := hW1
        rw [hWeq] at hmem
        obtain ⟨z, hzO, hz⟩ := hmem
        have hz' := congrArg Subtype.val hz
        have hzy : z.1 = y := hinjq z.1 y (Subtype.ext (congrArg Prod.fst hz')) (congrArg Prod.snd hz')
        exact ⟨z.1, hzO, by rw [hzy]⟩
    rw [hEq]
    exact hW.preimage hΦc
  exact ⟨hevc, hevo, hevi, hevs⟩

end NonPolarizableAndCovers

end
