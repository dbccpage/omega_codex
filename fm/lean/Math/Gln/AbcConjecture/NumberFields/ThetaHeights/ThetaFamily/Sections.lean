module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.Parallelism
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Nonvanishing
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃ AbcNumberFields.Projective

open scoped ContDiff

private def totalScale (i : TotalIndex g) (r : ℂ) (x : TotalIndex g → ℂ) : TotalIndex g → ℂ :=
  fun k => (if k = i then r else 1) * x k

private theorem contDiff_totalScale (i : TotalIndex g) (r : ℂ) : ContDiff ℂ ∞ (totalScale i r) := by
  refine contDiff_pi.2 fun k => ?_
  unfold totalScale
  fun_prop

private theorem mapsTo_totalScale {i : TotalIndex g} (hi : ∀ p, i ≠ .inl (some p)) (r : ℂ) :
    Set.MapsTo (totalScale i r) (totalOpen g) (totalOpen g) := by
  intro x hx
  have h : baseMatrix (fun s => totalScale i r x (.inl s)) = baseMatrix fun s => x (.inl s) := by
    simp only [baseMatrix, totalScale]
    congr 1
    funext p
    rw [ite_eq_right_of_eq_false _ _ (eq_false (hi p).symm), one_mul]
  show Siegel (baseMatrix _)
  rw [h]
  exact hx

private def scalePullback (i : TotalIndex g) (hi : ∀ p, i ≠ .inl (some p)) (r : ℂ) :
    TotalRing g →ₐ[ℂ] TotalRing g :=
  smoothRing.pullback (totalScale i r) (contDiff_totalScale i r).contDiffOn (mapsTo_totalScale hi r)

private theorem totalScale_totalScale (i : TotalIndex g) {r : ℂ} (hr : r ≠ 0) (x : TotalIndex g → ℂ) :
    totalScale i r (totalScale i r⁻¹ x) = x := by
  funext k
  simp only [totalScale]
  split_ifs
  · exact mul_inv_cancel_left₀ hr (x k)
  · rw [one_mul, one_mul]

private theorem scalePullback_injective {i : TotalIndex g} (hi : ∀ p, i ≠ .inl (some p)) {r : ℂ} (hr : r ≠ 0) :
    Function.Injective (scalePullback i hi r) := by
  intro f f' h
  refine Subtype.ext (funext fun x => ?_)
  have h1 : f.1 ⟨totalScale i r (totalScale i r⁻¹ x), mapsTo_totalScale hi r (mapsTo_totalScale hi r⁻¹ x.2)⟩ =
      f'.1 ⟨totalScale i r (totalScale i r⁻¹ x), mapsTo_totalScale hi r (mapsTo_totalScale hi r⁻¹ x.2)⟩ :=
    congrArg (fun f : TotalRing g => f.1 ⟨totalScale i r⁻¹ x, mapsTo_totalScale hi r⁻¹ x.2⟩) h
  have hx : (⟨totalScale i r (totalScale i r⁻¹ x), mapsTo_totalScale hi r (mapsTo_totalScale hi r⁻¹ x.2)⟩ :
      totalOpen g) = x := Subtype.ext (totalScale_totalScale i hr x)
  rwa [hx] at h1

private def fieldMap (φ : TotalRing g →+* TotalRing g) (hφ : Function.Injective φ) :
    TotalField g →+* TotalField g :=
  IsFractionRing.lift (g := (algebraMap (TotalRing g) (TotalField g)).comp φ)
    ((IsFractionRing.injective _ _).comp hφ)

private theorem fieldMap_algebraMap (φ : TotalRing g →+* TotalRing g) (hφ : Function.Injective φ)
    (f : TotalRing g) : fieldMap φ hφ (algebraMap _ _ f) = algebraMap _ _ (φ f) :=
  IsFractionRing.lift_algebraMap _ _

private theorem baseElement_apply (F : BaseRing g) :
    baseElement g F = algebraMap (TotalRing g) (TotalField g) (baseToTotal g F) := rfl

private theorem baseFieldMap_algebraMap (F : BaseRing g) :
    baseFieldMap g (algebraMap _ _ F) = baseElement g F :=
  IsFractionRing.lift_algebraMap _ _

private theorem fieldMap_baseFieldMap (φ : TotalRing g →+* TotalRing g) (hφ : Function.Injective φ)
    (h : ∀ F, φ (baseToTotal g F) = baseToTotal g F) (x : FractionRing (BaseRing g)) :
    fieldMap φ hφ (baseFieldMap g x) = baseFieldMap g x := by
  have : (fieldMap φ hφ).comp (baseFieldMap g) = baseFieldMap g :=
    IsFractionRing.ringHom_ext (A := BaseRing g) fun F => by
      rw [RingHom.comp_apply, baseFieldMap_algebraMap, baseElement_apply, fieldMap_algebraMap, h]
  exact congrArg (fun ψ : FractionRing (BaseRing g) →+* TotalField g => ψ x) this

private theorem map_derivation_div {K : Type} [Field K] [Algebra ℂ K] (D : Derivation ℂ K K) (σ : K →+* K)
    {A B : K} (hB : B ≠ 0) (hA : σ (D A) = D (σ A)) (hB' : σ (D B) = D (σ B)) :
    σ (D (A / B)) = D (σ (A / B)) := by
  have key : ∀ {A B : K}, B ≠ 0 → D (A / B) * B = D A - A / B * D B := by
    intro A B hB
    have h1 : D (A / B * B) = A / B * D B + B * D (A / B) := D.leibniz (A / B) B
    rw [div_mul_cancel₀ _ hB] at h1
    rw [h1]
    ring
  have hσB : σ B ≠ 0 := (map_ne_zero σ).2 hB
  apply mul_right_cancel₀ hσB
  rw [map_div₀ σ A B, key hσB, ← map_mul σ, key hB, map_sub, map_mul, map_div₀ σ A B, hA, hB']

private theorem fieldMap_familyDerivation (φ : TotalRing g →+* TotalRing g) (hφ : Function.Injective φ)
    (j : Fin g) (h : ∀ f, φ (fibreDerivation j f) = fibreDerivation j (φ f)) (x : TotalField g) :
    fieldMap φ hφ (familyDerivation j x) = familyDerivation j (fieldMap φ hφ x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := TotalRing g) x
  have hD : ∀ f, familyDerivation j (algebraMap (TotalRing g) (TotalField g) f) =
      algebraMap _ _ (fibreDerivation j f) := familyDerivation_algebraMap j
  have hc : ∀ f, fieldMap φ hφ (familyDerivation j (algebraMap (TotalRing g) (TotalField g) f)) =
      familyDerivation j (fieldMap φ hφ (algebraMap _ _ f)) := by
    intro f
    rw [hD, fieldMap_algebraMap, fieldMap_algebraMap, h, hD]
  exact map_derivation_div _ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb) (hc a) (hc b)

private theorem scalePullback_mu_baseToTotal (hi : ∀ p, (.inr none : TotalIndex g) ≠ .inl (some p)) (r : ℂ)
    (F : BaseRing g) : scalePullback (.inr none) hi r (baseToTotal g F) = baseToTotal g F := by
  refine Subtype.ext (funext fun x => ?_)
  show F.1 ⟨_, _⟩ = F.1 ⟨_, _⟩
  refine congrArg F.1 (Subtype.ext (funext fun s => ?_))
  show totalScale (.inr none) r x.1 (.inl s) = x.1 (.inl s)
  simp [totalScale]

private theorem scalePullback_mu_thetaCoordinate (hi : ∀ p, (.inr none : TotalIndex g) ≠ .inl (some p))
    (r : ℂ) (M : ℕ) (c : Characteristic g M) :
    scalePullback (.inr none) hi r (thetaCoordinate M c) = algebraMap ℂ _ r * thetaCoordinate M c := by
  refine Subtype.ext (funext fun x => ?_)
  show totalScale (.inr none) r x.1 (.inr none) *
      levelMoment 0 M (baseMatrix fun s => totalScale (.inr none) r x.1 (.inl s))
        ((1 : ℂ) • fun j => totalScale (.inr none) r x.1 (.inr (some j))) c =
    r * (x.1 (.inr none) * levelMoment 0 M (baseMatrix fun s => x.1 (.inl s))
        ((1 : ℂ) • fun j => x.1 (.inr (some j))) c)
  simp only [totalScale]
  simp
  ring

private theorem scalePullback_kappa_thetaCoordinate (hi : ∀ p, (.inl none : TotalIndex g) ≠ .inl (some p))
    (r : ℂ) (M : ℕ) (c : Characteristic g M) :
    scalePullback (.inl none) hi r (thetaCoordinate M c) = thetaCoordinate M c := by
  refine Subtype.ext (funext fun x => ?_)
  show totalScale (.inl none) r x.1 (.inr none) *
      levelMoment 0 M (baseMatrix fun s => totalScale (.inl none) r x.1 (.inl s))
        ((1 : ℂ) • fun j => totalScale (.inl none) r x.1 (.inr (some j))) c =
    x.1 (.inr none) * levelMoment 0 M (baseMatrix fun s => x.1 (.inl s))
        ((1 : ℂ) • fun j => x.1 (.inr (some j))) c
  simp [totalScale, baseMatrix]

private theorem scalePullback_kappa_form (hi : ∀ p, (.inl none : TotalIndex g) ≠ .inl (some p)) (r : ℂ)
    {d : ℕ} {F : BaseRing g} (hF : IsFormOfDegree d F) :
    scalePullback (.inl none) hi r (baseToTotal g F) = algebraMap ℂ _ (r ^ d) * baseToTotal g F := by
  obtain ⟨f, hf⟩ := hF
  refine Subtype.ext (funext fun x => ?_)
  show F.1 ⟨fun s => totalScale (.inl none) r x.1 (.inl s), _⟩ = r ^ d * F.1 ⟨fun s => x.1 (.inl s), x.2⟩
  rw [hf, hf]
  simp [totalScale, baseMatrix, mul_pow]
  ring

private theorem scalePullback_kappa_fibreDerivation (hi : ∀ p, (.inl none : TotalIndex g) ≠ .inl (some p))
    (r : ℂ) (j : Fin g) (f : TotalRing g) :
    scalePullback (.inl none) hi r (fibreDerivation j f) = fibreDerivation j (scalePullback (.inl none) hi r f) := by
  refine Subtype.ext (funext fun x => ?_)
  set v : TotalIndex g → ℂ := Pi.single (.inr (some j)) 1 with hv
  have hlin : ∀ u : ℂ, totalScale (.inl none) r (x.1 + u • v) = totalScale (.inl none) r x.1 + u • v := by
    intro u
    funext k
    simp only [totalScale, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv]
    split_ifs with hk
    · subst hk
      simp
    · ring
  have hm := mapsTo_totalScale hi r x.2
  have hd : (smoothRing.derivation (totalOpen g) v (scalePullback (.inl none) hi r f)).1 x =
      (smoothRing.derivation (totalOpen g) v f).1 ⟨totalScale (.inl none) r x.1, hm⟩ := by
    refine smoothRing.derivation_apply_of_hasDerivAt _ _
      (F := fun y => smoothRing.extend f (totalScale (.inl none) r y))
      (fun y => (smoothRing.extend_coe f _).symm) x ?_
    rw [smoothRing.derivation_apply]
    simp only [hlin]
    have hl : HasDerivAt (fun u : ℂ => totalScale (.inl none) r x.1 + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (totalScale (.inl none) r x.1)
    have hF : HasFDerivAt (smoothRing.extend f) (fderiv ℂ (smoothRing.extend f) (totalScale (.inl none) r x.1))
        (totalScale (.inl none) r x.1 + (0 : ℂ) • v) := by
      simpa using (smoothRing.differentiableAt_extend f hm).hasFDerivAt
    exact hF.comp_hasDerivAt (0 : ℂ) hl
  show (2 * Real.pi * I : ℂ)⁻¹ * (smoothRing.derivation (totalOpen g) v f).1 ⟨_, hm⟩ =
    (2 * Real.pi * I : ℂ)⁻¹ * (smoothRing.derivation (totalOpen g) v (scalePullback (.inl none) hi r f)).1 x
  rw [hd]


private theorem aeval_mul_of_isHomogeneous {ι R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {H : MvPolynomial ι R} {m : ℕ} (hH : H.IsHomogeneous m) (c : S) (y : ι → S) :
    MvPolynomial.aeval (fun a => c * y a) H = c ^ m * MvPolynomial.aeval y H := by
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : (∑ i ∈ d.support, d i) = m := by
    have h := hH (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem ThetaBase.isGradedFamily {M c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)] (T : ThetaBase g M c B) :
    IsGradedFamily B (familyCoordinate (g := g) M) := by
  classical
  intro G hG m
  have hi : ∀ p, (.inr none : TotalIndex g) ≠ .inl (some p) := fun p h => by cases h
  set y := familyCoordinate (g := g) M with hy
  set N := G.totalDegree
  have exists_pow_mul_mem₂ : ∀ t : ℂ, t ≠ 0 → ∑ n ∈ Finset.range (N + 1),
      MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G) * algebraMap ℂ (TotalField g) t ^ n = 0 := by
    intro t ht
    set σ := fieldMap (scalePullback (.inr none) hi t).toRingHom (scalePullback_injective hi ht)
    have hσB : ∀ b : B, σ (algebraMap B (TotalField g) b) = algebraMap B (TotalField g) b := by
      intro b
      obtain ⟨x, hx⟩ := T.mem_range b
      rw [← hx]
      exact fieldMap_baseFieldMap _ _ (scalePullback_mu_baseToTotal hi t) x
    let σB : TotalField g →ₐ[B] TotalField g := { σ with commutes' := hσB }
    have hσy : ∀ a, σB (y a) = algebraMap ℂ (TotalField g) t * y a := by
      intro a
      show σ (algebraMap _ _ (thetaCoordinate M a)) = _
      rw [fieldMap_algebraMap]
      show algebraMap _ _ (scalePullback (.inr none) hi t (thetaCoordinate M a)) = _
      rw [scalePullback_mu_thetaCoordinate, map_mul, ← IsScalarTower.algebraMap_apply]
      rfl
    have h1 : σB (MvPolynomial.aeval y G) = MvPolynomial.aeval (fun a => algebraMap ℂ (TotalField g) t * y a) G := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      simp only [hσy]
    rw [hG, map_zero] at h1
    have h2 : MvPolynomial.aeval (fun a => algebraMap ℂ (TotalField g) t * y a) G = ∑ n ∈ Finset.range (N + 1),
        MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G) * algebraMap ℂ (TotalField g) t ^ n := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent G]
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [aeval_mul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous n G), mul_comm]
    exact h2.symm.trans h1.symm
  set P : Polynomial (TotalField g) := ∑ n ∈ Finset.range (N + 1),
    Polynomial.monomial n (MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G)) with hP
  have hroot : (algebraMap ℂ (TotalField g)) '' {t | t ≠ 0} ⊆ {x | P.IsRoot x} := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hP, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    exact exists_pow_mul_mem₂ t ht
  have hinf : ((algebraMap ℂ (TotalField g)) '' {t : ℂ | t ≠ 0}).Infinite :=
    Set.Infinite.image (fun _ _ _ _ h => (algebraMap ℂ (TotalField g)).injective h)
      (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hinf.mono hroot)
  by_cases hm : m ≤ N
  · have h := congrArg (fun p : Polynomial (TotalField g) => p.coeff m) hP0
    simpa [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_of_le hm] using h
  · rw [MvPolynomial.homogeneousComponent_eq_zero (φ := G) (n := m) (by omega), map_zero]

private def torsionPoint (α : Fin g → ℝ) (β : Fin g → ℂ) (x : BaseIndex g → ℂ) : TotalIndex g → ℂ :=
  Sum.elim x fun o => o.elim (x none * thetaTerm (baseMatrix x) β α)
    fun j => (baseMatrix x *ᵥ fun k => (α k : ℂ)) j + β j

private theorem contDiff_torsionPoint (α : Fin g → ℝ) (β : Fin g → ℂ) : ContDiff ℂ ∞ (torsionPoint α β) := by
  refine contDiff_pi.2 fun k => ?_
  rcases k with s | _ | j
  · exact contDiff_apply ℂ ℂ s
  · have h : (fun x : BaseIndex g → ℂ => torsionPoint α β x (.inr none)) = fun x => x none *
        exp (Real.pi * I * ∑ p, x (some p) * (2 * ((α p.1.1 : ℂ) * α p.1.2)) +
          2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ β)) := by
      funext x
      simp only [torsionPoint, Sum.elim_inr, Option.elim, thetaTerm, baseMatrix, dotProduct_siegelMatrix_mulVec]
    rw [h]
    fun_prop
  · have h : (fun x : BaseIndex g → ℂ => torsionPoint α β x (.inr (some j))) = fun x =>
        ∑ k, (∑ p, x (some p) * siegelDirection p j k) * (α k : ℂ) + β j := by
      funext x
      simp [torsionPoint, baseMatrix, siegelMatrix, Matrix.mulVec, dotProduct, Matrix.sum_apply]
    rw [h]
    fun_prop

private theorem mapsTo_torsionPoint (α : Fin g → ℝ) (β : Fin g → ℂ) :
    Set.MapsTo (torsionPoint α β) (baseOpen g) (totalOpen g) := fun _ hx => hx

private def torsionMap (α : Fin g → ℝ) (β : Fin g → ℂ) : TotalRing g →ₐ[ℂ] BaseRing g :=
  smoothRing.pullback (torsionPoint α β) (contDiff_torsionPoint α β).contDiffOn (mapsTo_torsionPoint α β)

private theorem torsionMap_baseToTotal (α : Fin g → ℝ) (β : Fin g → ℂ) (F : BaseRing g) :
    torsionMap α β (baseToTotal g F) = F := rfl

private theorem thetaTerm_mul_thetaMoment {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (A α : Fin g → ℝ)
    (β w : Fin g → ℂ) :
    thetaTerm τ β α * thetaMoment 0 τ A (fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + w j) =
      exp (-(2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ w))) * thetaMoment 0 τ (A + α) (fun j => β j + w j) := by
  have h1 := thetaMoment_zero_add_mulVec hτ A α (fun j => β j + w j)
  have h2 := thetaTerm_add_smul τ β w 1 α
  rw [one_smul, mul_one] at h2
  have harg : (fun j => β j + w j) + τ *ᵥ (fun j => (α j : ℂ)) =
      fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + w j := by
    funext j
    simp only [Pi.add_apply]
    ring
  have hw : (fun j => β j + w j) = β + w := rfl
  rw [h1, harg, hw, h2, mul_comm (thetaTerm τ β α) (cexp _), ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, one_mul]

private theorem exists_levelRoot_pow {M : ℕ} (hM : 0 < M) (q : ℤ) :
    ∃ n : ℕ, exp (2 * Real.pi * I * q / (8 * M ^ 2)) = levelRoot M ^ n := by
  have hm : (0 : ℤ) < 8 * M ^ 2 := by positivity
  refine ⟨(q % (8 * M ^ 2)).toNat, ?_⟩
  have hq : (q : ℂ) = (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) + 8 * M ^ 2 * ((q / (8 * M ^ 2) : ℤ) : ℂ) := by
    have h0 : (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) = ((q % (8 * M ^ 2) : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg q hm.ne')]
    rw [h0]
    have h := Int.emod_add_mul_ediv q (8 * M ^ 2)
    exact_mod_cast h.symm
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [levelRoot, ← Complex.exp_nat_mul, hq]
  have he : 2 * Real.pi * I * ((((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) + 8 * M ^ 2 * ((q / (8 * M ^ 2) : ℤ) : ℂ)) /
      (8 * M ^ 2) = (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) +
        ((q / (8 * M ^ 2) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    field_simp
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem exists_torsionMap_thetaCoordinate {M : ℕ} (hM : 0 < M) (a' b' : Fin g → ℤ)
    (a : Characteristic g M) : ∃ (c : Characteristic g M) (n : ℕ),
      (∀ j, ((c.1 j : ℕ) : ℤ) ≡ ((a.1 j : ℕ) : ℤ) + a' j [ZMOD M] ∧
        ((c.2 j : ℕ) : ℤ) ≡ ((a.2 j : ℕ) : ℤ) + b' j [ZMOD M]) ∧
      torsionMap (fun j => (a' j : ℝ) / M) (fun j => (b' j : ℂ) / M) (thetaCoordinate M a) =
        algebraMap ℂ (BaseRing g) (levelRoot M ^ n) * thetaNull M c := by
  obtain ⟨c, k, hc, hθ⟩ := exists_thetaMoment_eq_levelMoment hM (fun j => ((a.1 j : ℕ) : ℤ) + a' j)
    (fun j => ((a.2 j : ℕ) : ℤ) + b' j)
  set S : ℤ := ∑ j, a' j * ((a.2 j : ℕ) : ℤ) with hS
  obtain ⟨n, hn⟩ := exists_levelRoot_pow hM (8 * M * k - 8 * S)
  refine ⟨c, n, hc, Subtype.ext (funext fun x => ?_)⟩
  set α : Fin g → ℝ := fun j => (a' j : ℝ) / M with hα
  set β : Fin g → ℂ := fun j => (b' j : ℂ) / M with hβ
  set τ := baseMatrix x.1 with hτdef
  have hτ : τ.IsSymm := x.2.1
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  show x.1 none * thetaTerm τ β α *
      levelMoment 0 M τ ((1 : ℂ) • fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j) a =
    levelRoot M ^ n * (x.1 none * levelMoment 0 M τ 0 c)
  rw [one_smul]
  show x.1 none * thetaTerm τ β α * thetaMoment 0 τ (fun j => ((a.1 j : ℕ) : ℝ) / M)
      (fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + ((a.2 j : ℕ) : ℂ) / M) = _
  rw [mul_assoc, thetaTerm_mul_thetaMoment hτ]
  have hA : (fun j => ((a.1 j : ℕ) : ℝ) / M) + α = fun j => ((((a.1 j : ℕ) : ℤ) + a' j : ℤ) : ℝ) / M := by
    funext j
    simp only [Pi.add_apply, hα]
    push_cast
    ring
  have hB : (fun j => β j + ((a.2 j : ℕ) : ℂ) / M) =
      fun j => (0 : Fin g → ℂ) j + ((((a.2 j : ℕ) : ℤ) + b' j : ℤ) : ℂ) / M := by
    funext j
    simp only [hβ, Pi.zero_apply]
    push_cast
    ring
  have hθ' := hθ 0 τ 0
  beta_reduce at hθ'
  rw [hA, hB, hθ', levelMoment]
  have hX : (fun j => (α j : ℂ)) ⬝ᵥ (fun j => ((a.2 j : ℕ) : ℂ) / M) = (S : ℂ) / M ^ 2 := by
    simp only [dotProduct, hα, hS]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hζ : exp (-(2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ (fun j => ((a.2 j : ℕ) : ℂ) / M)))) *
      exp (2 * Real.pi * I / M) ^ k = exp (2 * Real.pi * I * ((8 * M * k - 8 * S : ℤ) : ℂ) / (8 * M ^ 2)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, hX]
    congr 1
    push_cast
    field_simp
    ring
  rw [← hn, ← hζ]
  ring

private theorem exists_common_denominator {ι B : Type} [CommRing B] [Algebra B (TotalField g)]
    (hB : ∀ b : B, algebraMap B (TotalField g) b ∈ (baseFieldMap g).range) (G : MvPolynomial ι B) :
    ∃ q : BaseRing g, q ≠ 0 ∧ ∃ H : MvPolynomial ι (BaseRing g), ∀ w : ι → TotalRing g,
      baseElement g q * MvPolynomial.aeval (fun a => algebraMap (TotalRing g) (TotalField g) (w a)) G =
        algebraMap (TotalRing g) (TotalField g) (MvPolynomial.eval₂ (baseToTotal g).toRingHom w H) := by
  classical
  choose x hx using hB
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (BaseRing g)) G.support
    (fun d => x (G.coeff d))
  have hq' : ∀ d ∈ G.support, ∃ r : BaseRing g,
      algebraMap (BaseRing g) (FractionRing (BaseRing g)) r =
        algebraMap (BaseRing g) (FractionRing (BaseRing g)) q * x (G.coeff d) := by
    intro d hd
    obtain ⟨r, hr⟩ := RingHom.mem_rangeS.1 (hq d hd)
    exact ⟨r, hr.trans (Algebra.smul_def _ _)⟩
  choose p hp using hq'
  refine ⟨q, nonZeroDivisors.ne_zero q.2,
    ∑ d ∈ G.support.attach, MvPolynomial.monomial d.1 (p d.1 d.2), fun w => ?_⟩
  have hcoeff : ∀ d (hd : d ∈ G.support), baseElement g q * algebraMap B (TotalField g) (G.coeff d) =
      algebraMap (TotalRing g) (TotalField g) (baseToTotal g (p d hd)) := by
    intro d hd
    rw [← hx, ← baseElement_apply, ← baseFieldMap_algebraMap, ← baseFieldMap_algebraMap, ← map_mul,
      hp d hd]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.mul_sum, MvPolynomial.eval₂_sum, map_sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval₂_monomial, ← mul_assoc, hcoeff d.1 d.2, map_mul,
    map_finsuppProd]
  simp only [map_pow]
  rfl

private theorem aeval_specialize_eq_zero {ι B : Type} [CommRing B] [Algebra B (TotalField g)]
    (hinj : Function.Injective (algebraMap B (TotalField g)))
    (hB : ∀ b : B, algebraMap B (TotalField g) b ∈ (baseFieldMap g).range)
    (ψ : TotalRing g →+* BaseRing g) (hψ : ∀ F, ψ (baseToTotal g F) = F) (v : ι → TotalRing g) (y : ι → B)
    (hy : ∀ a, algebraMap B (TotalField g) (y a) = baseElement g (ψ (v a))) (G : MvPolynomial ι B)
    (hG : MvPolynomial.aeval (fun a => algebraMap (TotalRing g) (TotalField g) (v a)) G = 0) :
    MvPolynomial.aeval y G = 0 := by
  obtain ⟨q, hq, H, hH⟩ := exists_common_denominator hB G
  have h1 : MvPolynomial.eval₂ (baseToTotal g).toRingHom v H = 0 := by
    apply IsFractionRing.injective (TotalRing g) (TotalField g)
    rw [← hH, hG, mul_zero, map_zero]
  have hc : ψ.comp (baseToTotal g).toRingHom = RingHom.id _ := RingHom.ext hψ
  have h2 : MvPolynomial.eval₂ (RingHom.id _) (fun a => ψ (v a)) H = 0 := by
    have h := MvPolynomial.eval₂_comp_left ψ (baseToTotal g).toRingHom v H
    rw [h1, map_zero, hc] at h
    exact h.symm
  have h3 := hH fun a => baseToTotal g (ψ (v a))
  have h4 : MvPolynomial.eval₂ (baseToTotal g).toRingHom (fun a => baseToTotal g (ψ (v a))) H = 0 := by
    have h := MvPolynomial.eval₂_comp_left (baseToTotal g).toRingHom (RingHom.id _) (fun a => ψ (v a)) H
    rw [h2, map_zero, RingHom.comp_id] at h
    exact h.symm
  rw [h4, map_zero] at h3
  apply hinj
  show Algebra.ofId B (TotalField g) (MvPolynomial.aeval y G) = algebraMap B (TotalField g) 0
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, map_zero]
  have hy' : (fun a => Algebra.ofId B (TotalField g) (y a)) =
      fun a => algebraMap (TotalRing g) (TotalField g) (baseToTotal g (ψ (v a))) := funext hy
  rw [hy']
  exact (mul_eq_zero.1 h3).resolve_left ((map_ne_zero_iff _ (baseElement_injective (g := g))).2 hq)

private theorem characteristic_eq_of_modEq {M : ℕ} {c t : Characteristic g M}
    (h : ∀ j, ((c.1 j : ℕ) : ℤ) ≡ ((t.1 j : ℕ) : ℤ) [ZMOD M] ∧ ((c.2 j : ℕ) : ℤ) ≡ ((t.2 j : ℕ) : ℤ) [ZMOD M]) :
    c = t := by
  have key : ∀ u v : Fin M, ((u : ℕ) : ℤ) ≡ ((v : ℕ) : ℤ) [ZMOD M] → u = v := fun u v huv =>
    Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 huv) u.2 v.2)
  exact Prod.ext (funext fun j => key _ _ (h j).1) (funext fun j => key _ _ (h j).2)

private theorem levelRoot_pow (M : ℕ) (hM : 0 < M) : levelRoot M ^ (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [levelRoot, ← Complex.exp_nat_mul]
  push_cast
  rw [show (8 * (M : ℂ) ^ 2) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I by field_simp]
  exact Complex.exp_two_pi_mul_I

theorem ThetaBase.exists_section {M c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)] (hM : 0 < M) (T : ThetaBase g M c B)
    (a₀ t : Characteristic g M) :
    ∃ (s : Algebra.adjoin B (Set.range (familyCoordinate (g := g) M)) →ₐ[B] B) (u : Bˣ),
      s ⟨familyCoordinate M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ = u * T.null t := by
  classical
  set a' : Fin g → ℤ := fun j => ((t.1 j : ℕ) : ℤ) - ((a₀.1 j : ℕ) : ℤ) with ha'
  set b' : Fin g → ℤ := fun j => ((t.2 j : ℕ) : ℤ) - ((a₀.2 j : ℕ) : ℤ) with hb'
  choose e n he hψ using fun a => exists_torsionMap_thetaCoordinate (g := g) hM a' b' a
  set ψ := torsionMap (g := g) (fun j => (a' j : ℝ) / M) (fun j => (b' j : ℂ) / M) with hψdef
  set y' : Characteristic g M → B := fun a => T.root ^ n a * T.null (e a) with hy'
  have hval : ∀ a, algebraMap B (TotalField g) (y' a) = baseElement g (ψ.toRingHom (thetaCoordinate M a)) := by
    intro a
    simp only [hy', map_mul, map_pow, T.algebraMap_root, T.algebraMap_null]
    show _ = baseElement g (ψ (thetaCoordinate M a))
    rw [hψ a, map_mul, AlgHom.commutes, map_pow]
  set f := MvPolynomial.aeval (R := B) (familyCoordinate (g := g) M) with hf
  have hker : ∀ G ∈ RingHom.ker f, MvPolynomial.aeval y' G = 0 := fun G hG =>
    aeval_specialize_eq_zero T.injective T.mem_range ψ.toRingHom (fun F => rfl) (thetaCoordinate M) y' hval G
      (RingHom.mem_ker.1 hG)
  have hroot : IsUnit T.root := by
    refine IsUnit.of_pow_eq_one (n := 8 * M ^ 2) (T.injective ?_) (by positivity)
    rw [map_pow, T.algebraMap_root, ← map_pow, levelRoot_pow M hM, map_one, map_one]
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker f) (MvPolynomial.aeval y') hker).comp
    ((Ideal.quotientKerEquivRange f).symm.toAlgHom.comp
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval B _)).toAlgHom),
    (hroot.pow (n a₀)).unit, ?_⟩
  have ht : e a₀ = t := by
    refine characteristic_eq_of_modEq fun j => ⟨?_, ?_⟩
    · have h := (he a₀ j).1
      rwa [ha', add_sub_cancel] at h
    · have h := (he a₀ j).2
      rwa [hb', add_sub_cancel] at h
  have hsymm : (Ideal.quotientKerEquivRange f).symm ⟨familyCoordinate M a₀, ⟨MvPolynomial.X a₀, by simp [hf]⟩⟩ =
      Ideal.Quotient.mk _ (MvPolynomial.X a₀) := by
    rw [AlgEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    simp [Ideal.quotientKerEquivRange, hf]
  simp only [AlgHom.comp_apply]
  have hr : (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval B (familyCoordinate (g := g) M))).toAlgHom
      ⟨familyCoordinate M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ =
        ⟨familyCoordinate M a₀, ⟨MvPolynomial.X a₀, by simp⟩⟩ := rfl
  rw [hr]
  erw [hsymm]
  show MvPolynomial.aeval y' (MvPolynomial.X a₀) = _
  rw [MvPolynomial.aeval_X]
  simp [hy', ht]

theorem exists_scale (g : ℕ) : ∃ σ : TotalField g →+* TotalField g,
    (∀ (M : ℕ) (a : Characteristic g M), σ (familyCoordinate M a) = familyCoordinate M a) ∧
    (∀ (j : Fin g) (f : TotalField g), σ (familyDerivation j f) = familyDerivation j (σ f)) ∧
    ∀ (d : ℕ) (F : BaseRing g), IsFormOfDegree d F → σ (baseElement g F) = 2 ^ d * baseElement g F := by
  have hi : ∀ p, (.inl none : TotalIndex g) ≠ .inl (some p) := fun p h => by cases h
  have hinj := scalePullback_injective hi (two_ne_zero (α := ℂ))
  refine ⟨fieldMap (scalePullback (.inl none) hi 2).toRingHom hinj, fun M a => ?_, fun j f => ?_,
    fun d F hF => ?_⟩
  · show fieldMap _ _ (algebraMap (TotalRing g) (TotalField g) (thetaCoordinate M a)) =
      algebraMap (TotalRing g) (TotalField g) (thetaCoordinate M a)
    rw [fieldMap_algebraMap]
    exact congrArg _ (scalePullback_kappa_thetaCoordinate hi 2 M a)
  · exact fieldMap_familyDerivation _ _ j (scalePullback_kappa_fibreDerivation hi 2 j) f
  · rw [baseElement_apply, fieldMap_algebraMap]
    show algebraMap (TotalRing g) (TotalField g) (scalePullback (.inl none) hi 2 (baseToTotal g F)) = _
    rw [scalePullback_kappa_form hi 2 hF, map_mul, ← IsScalarTower.algebraMap_apply, map_pow, map_ofNat]

end AbcNumberFields.ThetaHeights
