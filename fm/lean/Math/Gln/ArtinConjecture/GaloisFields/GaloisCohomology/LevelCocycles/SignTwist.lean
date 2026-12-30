import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.LosTransfer
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.Obstruction.CocycleExistence
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.FiniteModule
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.FieldConditions

set_option autoImplicit false

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.LevelCocycleSignTwist

section eps
variable {n : ℕ} {R : Type} [CommRing R] {R' : Type} [CommRing R']

def eps (u : ℤˣ) (x : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R := if u = 1 then x else -xᵀ

theorem eps_add (u : ℤˣ) (x y : Matrix (Fin n) (Fin n) R) : eps u (x + y) = eps u x + eps u y := by
  unfold eps; split_ifs <;> simp [add_comm]

theorem eps_eps (u v : ℤˣ) (x : Matrix (Fin n) (Fin n) R) : eps u (eps v x) = eps (u * v) x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;> simp [eps]

theorem eps_map (f : R →+* R') (u : ℤˣ) (x : Matrix (Fin n) (Fin n) R) : (eps u x).map f = eps u (x.map f) := by
  unfold eps; split_ifs <;> ext i j <;> simp

theorem eps_smul (c : R) (u : ℤˣ) (x : Matrix (Fin n) (Fin n) R) : eps u (c • x) = c • eps u x := by
  unfold eps; split_ifs <;> simp

theorem eps_conj (u : ℤˣ) (M : GL (Fin n) R) (x : Matrix (Fin n) (Fin n) R) :
    eps u (M.val * x * M⁻¹.val) = (th u M).val * eps u x * (th u M)⁻¹.val := by
  unfold eps th; split_ifs with h
  · rfl
  · simp [inverseTranspose₆, Matrix.transpose_mul, Matrix.mul_assoc]

end eps

theorem pow_le_of_finite {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R)
    (h : Finite (R ⧸ I)) : ∃ j : ℕ, Ring.jacobson R ^ j ≤ I := by
  have hm : IsLocalRing.maximalIdeal R ≤ I.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨hIP, hP⟩
    have : Finite (R ⧸ P) := Finite.of_surjective _ (Ideal.Quotient.factor_surjective hIP)
    have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
    have hPm : P.IsMaximal := Ideal.Quotient.maximal_of_isField P (Finite.isField_of_domain _)
    exact (IsLocalRing.eq_maximalIdeal hPm).ge
  obtain ⟨k, hk⟩ := Ideal.exists_radical_pow_le_of_fg I ((isNoetherianRing_iff_ideal_fg R).1 inferInstance _)
  exact ⟨k, by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact (Ideal.pow_right_mono hm k).trans hk⟩

variable {p : ℕ} [Fact p.Prime]

theorem finiteO (E : Cf p) (fd : FiniteDimensional ℚ_[p] E) (m : ℕ) :
    Finite (OE E ⧸ Ideal.span {(p : OE E) ^ m}) := by
  obtain ⟨hfin, ⟨ϖ, h1, h2⟩, hnoeth, -, -⟩ := LocalLiftingRing.oEx p E fd
  have hker : RingHom.ker (rs E) = IsLocalRing.maximalIdeal (OE E) := by
    ext o; rw [RingHom.mem_ker, LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃, LocalLiftingRing.mem_lam]
  have : Finite (OE E ⧸ IsLocalRing.maximalIdeal (OE E)) := by
    rw [← hker]; exact Finite.of_equiv _ (RingHom.quotientKerEquivRange (rs E)).symm.toEquiv
  have hfg : (IsLocalRing.maximalIdeal (OE E)).FG := (isNoetherianRing_iff.1 hnoeth).noetherian _
  have hp0 : (0 : ℝ) < ‖((p : OE E) : Ql p)‖ ^ m := by
    refine pow_pos (norm_pos_iff.2 ?_) _
    simpa using (LocalLiftingRing.l_ne (l := p))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hp0 h1
  have hle : IsLocalRing.maximalIdeal (OE E) ^ n ≤ Ideal.span {(p : OE E) ^ m} := by
    have h3 : IsLocalRing.maximalIdeal (OE E) ≤ Ideal.span {ϖ} := fun o ho =>
      Ideal.mem_span_singleton.2 (h2 o (LocalLiftingRing.mem_lam.1 ho))
    refine (Ideal.pow_right_mono h3 n).trans ?_
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
    refine LocalLiftingRing.dvd_of_norm ?_ ?_
    · simpa using pow_ne_zero m (LocalLiftingRing.l_ne (l := p))
    · simpa [norm_pow] using hn.le
  have := Ideal.finite_quotient_pow hfg n
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)

variable {E : Cf p}

def oE (E : Cf p) : OE E →+* E := Subring.inclusion (T := E.toSubring) inf_le_left

theorem integersToField_injective₄ : Function.Injective (oE E) := Subring.inclusion_injective _

theorem coe_integersToField₃ (o : OE E) : ((oE E o : E) : Ql p) = (o : Ql p) := rfl

theorem norm_integersToField_le_one₂ (o : OE E) : ‖((oE E o : E) : Ql p)‖ ≤ 1 := by
  have h := o.2.2
  change ‖((o : OE E) : Ql p)‖₊ ≤ 1 at h
  exact_mod_cast h

theorem norm_le_of_mem {K : ℕ} {o : OE E} (h : o ∈ Ideal.span {(p : OE E) ^ K}) :
    ‖((oE E o : E) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K := by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 h
  have ht := norm_integersToField_le_one₂ t
  rw [coe_integersToField₃] at ht ⊢
  push_cast
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) ht

theorem mem_of_norm_le {K : ℕ} {o : OE E} (h : ‖((oE E o : E) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K) :
    o ∈ Ideal.span {(p : OE E) ^ K} := by
  refine Ideal.mem_span_singleton.2 (LocalLiftingRing.dvd_of_norm ?_ ?_)
  · simpa using pow_ne_zero K (LocalLiftingRing.l_ne (l := p))
  · simpa [norm_pow, coe_integersToField₃] using h

section model
variable {A : Type} [CommRing A] [Algebra E A]

theorem gens (C : CompleteNoetherianLocalAlgebra E) (f : C.R →+* A) (hf : ∀ o : OE E, f (algebraMap (OE E) C.R o) = algebraMap E A (oE E o))
    (hfin : Module.Finite (OE E) (C.R ⧸ RingHom.ker f)) :
    ∃ (k : ℕ) (s : Fin k → C.R), ∀ a, ∃ c : Fin k → OE E,
      a - ∑ x, algebraMap (OE E) C.R (c x) * s x ∈ RingHom.ker f ∧ f a = ∑ x, oE E (c x) • f (s x) := by
  obtain ⟨k, t, ht⟩ := Module.Finite.exists_fin (R := OE E) (M := C.R ⧸ RingHom.ker f)
  refine ⟨k, fun x => (t x).out, fun a => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (OE E)).1 (ht ▸ Submodule.mem_top :
    Ideal.Quotient.mk (RingHom.ker f) a ∈ Submodule.span (OE E) (Set.range t))
  have h : a - ∑ x, algebraMap (OE E) C.R (c x) * (t x).out ∈ RingHom.ker f := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero, ← hc]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, Ideal.Quotient.mk_out, Algebra.smul_def]; rfl
  refine ⟨c, h, ?_⟩
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [map_mul, hf, Algebra.smul_def]

theorem small (fd : FiniteDimensional ℚ_[p] E) (C : CompleteNoetherianLocalAlgebra E) (f : C.R →+* A)
    (hf : ∀ o : OE E, f (algebraMap (OE E) C.R o) = algebraMap E A (oE E o))
    (hfin : Module.Finite (OE E) (C.R ⧸ RingHom.ker f)) (k : ℕ) :
    ∃ j : ℕ, ∀ i, j ≤ i → ∀ a ∈ Ring.jacobson C.R ^ i, ∃ b, f a = (p : A) ^ k * f b := by
  obtain ⟨n, s, hs⟩ := gens C f hf hfin
  let I : Ideal C.R := RingHom.ker f ⊔ Ideal.span {(p : C.R) ^ k}
  have := finiteO E fd k
  have hI : Finite (C.R ⧸ I) := by
    refine Finite.of_surjective (fun v : Fin n → OE E ⧸ Ideal.span {(p : OE E) ^ k} =>
      Ideal.Quotient.mk I (∑ x, algebraMap (OE E) C.R (v x).out * s x)) fun y => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc, -⟩ := hs a
    refine ⟨fun x => Ideal.Quotient.mk _ (c x), ?_⟩
    symm
    rw [Ideal.Quotient.eq]
    have e : a - ∑ x, algebraMap (OE E) C.R (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ k}) (c x)).out * s x =
        (a - ∑ x, algebraMap (OE E) C.R (c x) * s x) + ∑ x, algebraMap (OE E) C.R
          (c x - (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ k}) (c x)).out) * s x := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]; abel
    rw [e]
    refine add_mem (Ideal.mem_sup_left hc) (sum_mem fun x _ => Ideal.mul_mem_right _ _ (Ideal.mem_sup_right ?_))
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1
      (Ideal.Quotient.mk_out (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ k}) (c x))).symm)
    rw [← ht, map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have := C.noeth
  have := C.lr
  obtain ⟨j, hj⟩ := pow_le_of_finite I hI
  refine ⟨j, fun i hi a ha => ?_⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (hj (Ideal.pow_le_pow_right hi ha))
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hv
  refine ⟨b, ?_⟩
  rw [RingHom.mem_ker] at hu
  rw [map_add, hu, zero_add, map_mul, map_pow, map_natCast, mul_comm]

theorem bound {C C' : CompleteNoetherianLocalAlgebra E} (f : C.R →+* A) (f' : C'.R →+* A)
    (hf : ∀ o : OE E, f (algebraMap (OE E) C.R o) = algebraMap E A (oE E o))
    (hf' : ∀ o : OE E, f' (algebraMap (OE E) C'.R o) = algebraMap E A (oE E o))
    (hfin : Module.Finite (OE E) (C.R ⧸ RingHom.ker f)) (hfin' : Module.Finite (OE E) (C'.R ⧸ RingHom.ker f'))
    (lam : A →ₗ[E] E) (w : A) :
    ∃ B : ℝ, ∀ a b, ‖((lam (w * (f' a * f b)) : E) : Ql p)‖ ≤ B := by
  obtain ⟨n, s, hs⟩ := gens C f hf hfin
  obtain ⟨n', s', hs'⟩ := gens C' f' hf' hfin'
  refine ⟨∑ y, ∑ x, ‖((lam (w * (f' (s' x) * f (s y))) : E) : Ql p)‖, fun a b => ?_⟩
  obtain ⟨c, -, hc⟩ := hs b
  obtain ⟨c', -, hc'⟩ := hs' a
  rw [hc, hc']
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
  push_cast
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_))
  rw [norm_mul, norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (norm_integersToField_le_one₂ _)).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_integersToField_le_one₂ _))

end model

end ArtinGaloisProofs.LevelCocycleSignTwist
