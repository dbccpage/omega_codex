import Gln.GaussianModel.Arakelov.Digits.VanishingSections
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocalRings
import Gln.GaussianModel.Ramanujan.Variety.Koszul.StableAnnihilator.Main
import Mathlib.RingTheory.RegularLocalRing.Polynomial

noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety TensorProduct
open MvPowerSeries (C monomial)
variable {k I R : Type} [CommRing k] [CommRing R] {d N : ℕ} {X : Variety k} {u : I → ℕ}

theorem resolved_const [IsNoetherianRing R] {V : Type} [Fintype V] (K : Submodule R (V → R)) (h : CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of R (_ ⧸ K)) N) :
    Resolved u N fun _ => K := by
  classical
  have tidy {V W : Type} [Fintype V] [Fintype W] (f : (V → R) →ₗ[R] W → R) : Tidy u fun _ => f := by
    obtain ⟨m, rfl⟩ := LinearMap.toMatrixRight'.symm.surjective f
    exact .vecMul (a := fun _ => m) (.of fun _ v w => .finite (fun p : V × W => m p.1 p.2) fun j => (v j, w j))
  induction N generalizing V with
  | zero =>
    have := (IsProjective.iff_projective (R := R) (_ ⧸ K)).2 ((CategoryTheory.projective_iff_hasProjectiveDimensionLE_zero _).2 h)
    obtain ⟨s, e⟩ := K.mkQ.exists_rightInverse_of_surjective K.range_mkQ
    exact Framed.top.retract (fun _ => .id - s ∘ₗ K.mkQ) (fun _ => .id) (tidy _) .id (fun _ y _ => (Submodule.Quotient.eq K).1 congr($e (K.mkQ y)).symm)
      fun _ y m => by simp [(Submodule.Quotient.mk_eq_zero K).2 m]
  | succ N ih =>
    obtain ⟨r, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian K)
    let f := Fintype.linearCombination R g
    rw [← Fintype.range_linearCombination] at h
    have := (LinearMap.shortExact_shortComplexKer f.range.mkQ_surjective).hasProjectiveDimensionLT_X₁ (N + 1) (CategoryTheory.hasProjectiveDimensionLT_of_ge _ 1 _ (by simp)) h
    exact ⟨fun _ => Fin r, inferInstance, inferInstance, fun _ => f, tidy f, fun _ x => (Fintype.range_linearCombination ..).le ⟨x, rfl⟩,
      fun _ _ y hy m => have ⟨c, h, e⟩ := Digits.span (fun v => hy.seq id fun _ => v) m; ⟨fun j p => c p j, .of fun φ p => .cases (h · |>.comp φ) p, fun j => ⟨trivial, (e j).symm⟩⟩,
      ih _ (CategoryTheory.hasProjectiveDimensionLT_of_iso ((LinearEquiv.ofEq _ _ f.range.ker_mkQ).trans f.quotKerEquivRange.symm).toModuleIso _)⟩

theorem regular_of_etale [IsRegularRing k] {f : k →+* R} (h : f.Etale) : IsRegularRing R := by
  algebraize [f]
  have := Algebra.FiniteType.isNoetherianRing k R
  refine isRegularRing_iff.2 fun P _ => ?_
  let := Localization.AtPrime.algebraOfLiesOver (P.under k) P
  have := Algebra.EssFiniteType.of_comp k (Localization.AtPrime (P.under k)) (Localization.AtPrime P)
  exact (RegularLocal.iff_of_flat (R := Localization.AtPrime (P.under k)) _ Algebra.FormallyUnramified.map_maximalIdeal).1 inferInstance

theorem etale_tensor {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (R : Type) [CommRing R] [Algebra k R] {f : A →ₐ[k] B} (h : f.toRingHom.Etale) :
    (Algebra.TensorProduct.map (.id k R) f).toRingHom.Etale := by
  algebraize [f.toRingHom, (Algebra.TensorProduct.map (.id k R) f).toRingHom]
  let : Algebra A (R ⊗[k] A) := Algebra.TensorProduct.rightAlgebra
  let : Algebra B (R ⊗[k] B) := Algebra.TensorProduct.rightAlgebra
  let : Algebra A (R ⊗[k] B) := ((algebraMap B _).comp f.toRingHom).toAlgebra
  have : IsScalarTower A B (R ⊗[k] B) := .of_algebraMap_eq' rfl
  have : IsScalarTower A (R ⊗[k] A) (R ⊗[k] B) := .of_algebraMap_eq' rfl
  have : IsScalarTower R (R ⊗[k] A) (R ⊗[k] B) := .of_algHom (Algebra.TensorProduct.map (.id R R) f)
  have : Algebra.IsPushout A B (R ⊗[k] A) (R ⊗[k] B) := (Algebra.IsPushout.comp_iff k A R _).1 inferInstance
  exact RingHom.Etale.isStableUnderBaseChange A B (R ⊗[k] A) (R ⊗[k] B) h

theorem high_iff {t} {f g : Series d R} (h : f - g ∈ high t) : f ∈ high t ↔ g ∈ high t := by rw [← cut_eq_zero, cut_eq.2 h, cut_eq_zero]

namespace Shift
variable (T : Shift R d) (J : Ideal R)

def modulo := (MvPowerSeries.map (Ideal.Quotient.mk J)).comp T.θ

def thick (t : ℕ) : Ideal R := (high t).comap (T.modulo J)

theorem pow_le_thick (t) : J ^ t ≤ T.thick J t :=
  (Ideal.pow_right_mono (fun r m => by simpa [modulo, mem_high_one, T.const, Ideal.Quotient.eq_zero_iff_mem]) t).trans ((Ideal.le_comap_pow ..).trans (Ideal.comap_mono high_pow))

theorem resolved_thick (h : Resolved u N fun _ => Submodule.comap (.proj () : (Unit → R) →ₗ[R] R) J) {b c} {ζ : Fin d → R} (inv : b * c - 1 ∈ J) (θb : T.θ b = C b)
    (θζ : ∀ j, ζ j ∈ J ∧ T.θ (ζ j) = C (ζ j) - C b * .X j) {t} (ht : Short u t) {V : I → Type} [∀ i, Fintype (V i)] [CardHasFewDigits u V] [∀ i, Unique (V i)] :
    Resolved u N fun i => Submodule.comap (.proj default : (V i → R) →ₗ[R] R) (T.thick J (t i)) := by
  obtain ⟨_, v, hv, one⟩ := (eventually_radical (s := ![b, b * c - 1]) (z := 1) (Ideal.le_radical (Ideal.mem_span_range_iff_exists_fun.2 ⟨![c, -1], by simp; ring⟩))
    (ht.add (.const 1)) (by simp)).exists
  let r (i) (γ : Mono d (t i)) := v 0 i * b ^ (t i + 1 - γ.1.degree) * ∏ j, ζ j ^ γ.1 j
  let q := MvPowerSeries.map (σ := Fin d) (Ideal.Quotient.mk J)
  have key (i) (w : Mono d (t i) → R) : T.modulo J (w ⬝ᵥ r i) - q (T.σ (poly w)) ∈ high (t i) := by
    have : T.modulo J (w ⬝ᵥ r i) = T.modulo J (v 0 i * b ^ (t i + 1)) * q (T.σ (poly w)) := by
      simp only [dotProduct, poly_apply, map_sum, mul_sum]
      refine sum_congr rfl fun γ _ => ?_
      have this j : q (T.θ (ζ j)) = q (C b) * -.X j := by simp [q, θζ, Ideal.Quotient.eq_zero_iff_mem.2 (θζ j).1]
      rw [← pow_sub_mul_pow b (γ.2.le.trans (Nat.le_succ _)), MvPowerSeries.monomial_eq', Finsupp.prod_pow]
      simp only [r, show T.modulo J = q.comp T.θ from rfl, RingHom.comp_apply, map_mul, map_prod, map_pow, this, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, θb, ← Finsupp.degree_eq_sum]
      simp [q]; ring
    rw [this, ← sub_one_mul, ← map_one (T.modulo J), ← map_sub]
    exact Ideal.mul_mem_right _ _ (T.pow_le_thick J _ (Ideal.mem_of_dvd _ ⟨-v 1 i * (b * c - 1), by have := one i; simp at this; linear_combination -this⟩ (J.pow_mem_pow inv _)))
  have iff {t} (f : Series d R) : q f ∈ high t ↔ ∀ γ : Mono d t, cut t f γ ∈ J := by simp [mem_high, q, cut, Ideal.Quotient.eq_zero_iff_mem]
  have const {t} (x : R) : q (T.σ (poly (cut t (C x)))) - T.modulo J x ∈ high t := by
    simpa using! le_trans (swap_high (θ := T.θ) (cut_eq.1 (cut_poly (cut t (C x))))) (MvPowerSeries.le_order_map (Ideal.Quotient.mk J))
  have := cardHasFewDigits_monomials_of_short (d := d) ht
  refine (h.jets T ht).retract ⟨fun i => .funLeft R R Prod.snd ∘ₗ cut (t i) ∘ₗ monomial 0 ∘ₗ .proj default, fun i => vecMulLinear (.of fun γ _ => r i γ) ∘ₗ .funLeft R R ((), ·), 0,
    fun _ _ _ h => .of fun φ γ => (Admits.C (h.seq φ fun _ => default)).cut (ht.comp _) (γ · |>.2), (Tidy.vecMul (.of fun φ γ _ => ?_)).comp (.index fun _ => ((), ·)), .zero,
    fun i x m => ⟨((iff _).1 ((high_iff (R := R ⧸ J) (const (t := t i) (x default))).2 m) :), rfl⟩, fun i w m => ((high_iff (R := R ⧸ J) (key i (w ⟨(), ·⟩))).2 ((iff (T.σ (poly (w ⟨(), ·⟩)))).2 m) :), fun i x => ?_⟩
  · exact (((hv 0).comp φ).mul (.power b (((ht.add (.const 1)).comp φ).mono fun _ => Nat.sub_le ..))).mul
      (.finset_prod fun j _ => .power _ ((ht.comp φ).mono fun i => (Finsupp.le_degree ..).trans (γ i).2.le))
  · have := neg_mem (add_mem (key i (cut _ (C (x default)))) (const (x default)))
    rw [sub_add_sub_cancel, neg_sub, ← map_sub] at this
    exact (congrArg (· ∈ T.thick J (t i)) (sub_zero _)).mpr this

end Shift

namespace Setup
variable [e : Standard X] [base : Base X d] (S : Setup d X)

@[implicit_reducible] def square : Atlas (X.prod X) (box S.x S.x).deg where
  ι := S.𝒜.ι × S.𝒜.ι
  order := inferInstanceAs (LinearOrder (S.𝒜.ι ×ₗ S.𝒜.ι))
  chart ω := (S.𝒜.chart ω.1).prod (S.𝒜.chart ω.2)
  cover z := have ⟨α, a⟩ := S.𝒜.cover ((X.fst X).pt z); have ⟨β, b⟩ := S.𝒜.cover ((X.snd X).pt z)
    ⟨(α, β), by
      convert z.isPrime.mul_notMem (mt ((X.fst X).mem_pt (S.𝒜.s α).mem).2 a) (mt ((X.snd X).mem_pt (S.𝒜.s β).mem).2 b)
      exact .symm ((Algebra.TensorProduct.tmul_mul_tmul ..).trans (by simp))⟩

variable (ω : S.square.ι)

def inl : S.R ω.1 →+* S.square.R ω := algebraMap _ (S.R ω.1 ⊗[k] S.R ω.2)
def inr : S.R ω.2 →+* S.square.R ω := (Algebra.TensorProduct.includeRight (A := S.R ω.1)).toRingHom

@[simp] theorem π_left (a) : S.square.π ω (left a) = S.inl ω (S.π ω.1 a) := congrArg (S.π ω.1 a ⊗ₜ[k] ·) (map_one (S.π ω.2))
@[simp] theorem π_right (a) : S.square.π ω (right a) = S.inr ω (S.π ω.2 a) := congrArg (· ⊗ₜ[k] S.π ω.2 a) (map_one (S.π ω.1))

theorem square_s : (S.square.s ω).val = left (S.𝒜.s ω.1).val * right (S.𝒜.s ω.2).val := .symm ((Algebra.TensorProduct.tmul_mul_tmul ..).trans (by simp; rfl))

theorem exists_shift : ∃ T : Shift (S.square.R ω) d, (∀ r, T.θ (S.inl ω r) = ((S.T ω.1).θ r).map (S.inl ω)) ∧ ∀ r, T.θ (S.inr ω r) = C (S.inr ω r) :=
  ((S.T ω.1).exists_tensor (R' := S.R ω.2) (S.T ω.1).linear).imp fun _ h => ⟨fun r => (h r 1).trans (mul_one _), fun r => (h 1 r).trans (by simp; rfl)⟩

theorem exists_resolved : ∃ N, ∀ K : Submodule (S.square.R ω) (Unit → S.square.R ω), Resolved u N fun _ => K := by
  have := base.domain; have := base.principal
  have := regular_of_etale (S.𝒜.etale ω.1).choose_spec
  have := IsRegularRing.of_ringEquiv (MvPolynomial.algebraTensorAlgEquiv (σ := Fin d) k (S.R ω.1)).symm.toRingEquiv
  have : IsRegularRing (S.square.R ω) := regular_of_etale (etale_tensor (S.R ω.1) (S.𝒜.etale ω.2).choose_spec)
  obtain ⟨N, f, onto⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (S.square.chart ω).finite
  refine ⟨1 + N, fun K => resolved_const K ((ModuleCat.hasProjectiveDimensionLE_iff_forall_primeSpectrum _ _).2 fun p => RegularLocal.hasProjectiveDimensionLE ?_ _)⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.1]
  refine (Ideal.height_le_ringKrullDim_of_ne_top p.2.ne_top).trans ((ringKrullDim_le_of_surjective f.toRingHom onto).trans ?_)
  simpa using add_le_add_left (Ring.krullDimLE_iff.1 (inferInstance : Ring.KrullDimLE 1 k)) N

theorem square_eq_zero {f a b} (m : f ∈ (X.prod X).deg (a, b)) (h : ∀ ω, S.square.π ω f = 0) : f = 0 := by
  obtain ⟨N, e⟩ := (eventually_all.2 fun ω => (S.square.chart ω).exists_pow).exists
  have key {f a b} (m : f ∈ (X.prod X).deg (a, b)) (h : ∀ α, f * right ((S.𝒜.s α).val ^ N) = 0) : f = 0 := by
    rw [← S.F.gather_coords m, show S.F.coords a f = 0 from funext fun p => S.𝒜.eq_zero (S.F.coords_deg m p) fun α => ((S.𝒜.chart α).unit.pow N).mul_left_eq_zero.1 (by
      rw [← map_pow, ← map_mul, Frame.coords, ← eval_right, h, map_zero, map_zero])]
    simp [Frame.gather_eq]
  refine key m fun β => turn_turn.symm.trans (.trans (congrArg turn (key (turn_deg (mul_deg m (right_deg (X.pow_mem (S.𝒜.s β).mem N)) rfl rfl)) fun α => ?_)) (map_zero _))
  have := congrArg turn (S.square_s (α, β) ▸ e (α, β) _ f m (h _) : (left _ * right _) ^ N * f = 0)
  simp at this ⊢; linear_combination this

end Setup
end Arakelov.Digit
