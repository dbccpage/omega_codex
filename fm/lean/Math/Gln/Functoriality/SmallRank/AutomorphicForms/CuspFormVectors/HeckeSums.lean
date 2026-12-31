import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace HeckeSumCosetOrbit
variable {H G : Type} [Group H] [Group G] {U : Subgroup H} {t : H}

def HeckeDoubleCoset₃ (U : Subgroup H) (t : H) : Set H := {x | ∃ k₁ ∈ U, ∃ k₂ ∈ U, k₁ * x * k₂ = t}

theorem mk_mem {x : H} (hx : x ∈ HeckeDoubleCoset₃ U t) :
    (QuotientGroup.mk x : H ⧸ U) ∈ MulAction.orbit U (QuotientGroup.mk t : H ⧸ U) := by
  obtain ⟨k₁, h₁, k₂, h₂, e⟩ := hx
  refine ⟨⟨k₁⁻¹, U.inv_mem h₁⟩, ?_⟩
  show (QuotientGroup.mk (k₁⁻¹ * t) : H ⧸ U) = _
  rw [QuotientGroup.eq]
  subst e
  have : (k₁⁻¹ * (k₁ * x * k₂))⁻¹ * x = k₂⁻¹ := by group
  rw [this]
  exact U.inv_mem h₂

theorem out_mem {c : H ⧸ U} (hc : c ∈ MulAction.orbit U (QuotientGroup.mk t : H ⧸ U)) :
    c.out ∈ HeckeDoubleCoset₃ U t := by
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul U (k.1 * t)
  have e' : (k • (QuotientGroup.mk t : H ⧸ U)).out = k.1 * t * h.1 := e
  refine ⟨k.1⁻¹, U.inv_mem k.2, h.1⁻¹, U.inv_mem h.2, ?_⟩
  show k.1⁻¹ * (k • (QuotientGroup.mk t : H ⧸ U)).out * h.1⁻¹ = t
  rw [e']
  group

variable {J : H →* G} {P : G →* H}

theorem J_inj (hP : ∀ x, P (J x) = x) : Function.Injective J := fun a b e => by
  rw [← hP a, e, hP]

theorem sum_of_R (hP : ∀ x, P (J x) = x) (F : G → ℂ) (hF : ∀ x, ∀ k ∈ U, F (x * J k) = F x) (R : Finset G)
    (hR : ∀ r ∈ R, r ∈ J '' HeckeDoubleCoset₃ U t)
    (hu : ∀ h ∈ J '' HeckeDoubleCoset₃ U t, ∃! r, r ∈ R ∧ r⁻¹ * h ∈ J '' (U : Set H)) :
    ∑ᶠ c ∈ MulAction.orbit U (QuotientGroup.mk t : H ⧸ U), F (J c.out) = ∑ r ∈ R, F r := by
  have hb : Set.BijOn (fun r : G => (QuotientGroup.mk (P r) : H ⧸ U)) (R : Set G)
      (MulAction.orbit U (QuotientGroup.mk t : H ⧸ U)) := by
    refine ⟨fun r hr => ?_, fun r hr r' hr' e => ?_, fun c hc => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hR r hr
      show (QuotientGroup.mk (P (J x)) : H ⧸ U) ∈ _
      rw [hP]
      exact mk_mem hx
    · obtain ⟨x, hx, rfl⟩ := hR r hr
      obtain ⟨x', hx', rfl⟩ := hR r' hr'
      have e1 : (QuotientGroup.mk x : H ⧸ U) = QuotientGroup.mk x' := by
        have : (QuotientGroup.mk (P (J x)) : H ⧸ U) = QuotientGroup.mk (P (J x')) := e
        rwa [hP, hP] at this
      have e2 : x⁻¹ * x' ∈ U := QuotientGroup.eq.1 e1
      refine (hu _ ⟨x, hx, rfl⟩).unique ⟨hr, 1, U.one_mem, by simp⟩ ⟨hr', (x⁻¹ * x')⁻¹, U.inv_mem e2, ?_⟩
      rw [map_inv, map_mul, map_inv]
      group
    · obtain ⟨r, ⟨hr, k, hk, e⟩, -⟩ := hu (J c.out) ⟨_, out_mem hc, rfl⟩
      refine ⟨r, hr, ?_⟩
      have e1 : r = J (c.out * k⁻¹) := by
        rw [map_mul, map_inv, e]
        group
      show (QuotientGroup.mk (P r) : H ⧸ U) = c
      rw [e1, hP]
      have : (QuotientGroup.mk (c.out * k⁻¹) : H ⧸ U) = QuotientGroup.mk c.out := by
        rw [QuotientGroup.eq]
        have : (c.out * k⁻¹)⁻¹ * c.out = k := by group
        rw [this]
        exact hk
      rw [this]
      exact QuotientGroup.out_eq' c
  rw [← finsum_mem_coe_finset]
  refine (finsum_mem_eq_of_bijOn _ hb fun r hr => ?_).symm
  obtain ⟨x, hx, rfl⟩ := hR r hr
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul U x
  show F (J x) = F (J (QuotientGroup.mk (P (J x)) : H ⧸ U).out)
  rw [hP, e, map_mul, hF _ _ h.2]

theorem ex_R (hP : ∀ x, P (J x) = x) (hO : (MulAction.orbit U (QuotientGroup.mk t : H ⧸ U)).Finite) :
    ∃ R : Finset G, (∀ r ∈ R, r ∈ J '' HeckeDoubleCoset₃ U t) ∧
      (∀ h ∈ J '' HeckeDoubleCoset₃ U t, ∃! r, r ∈ R ∧ r⁻¹ * h ∈ J '' (U : Set H)) ∧
      ∀ F : G → ℂ, ∑ r ∈ R, F r = ∑ᶠ c ∈ MulAction.orbit U (QuotientGroup.mk t : H ⧸ U), F (J c.out) := by
  have hJ := J_inj hP
  have hout : Function.Injective (fun c : H ⧸ U => J c.out) := fun c c' e => by
    have := hJ e
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', this]
  refine ⟨hO.toFinset.image fun c => J c.out, fun r hr => ?_, ?_, fun F => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hr
    exact ⟨_, out_mem (hO.mem_toFinset.1 hc), rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul U x
    refine ⟨J (QuotientGroup.mk x : H ⧸ U).out, ⟨Finset.mem_image.2 ⟨_, hO.mem_toFinset.2 (mk_mem hx), rfl⟩,
      h.1⁻¹, U.inv_mem h.2, ?_⟩, ?_⟩
    · rw [e, map_mul, map_inv]
      group
    · rintro r ⟨hr, k, hk, e2⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hr
      have e3 : k = c.out⁻¹ * x := hJ (by rw [e2, map_mul, map_inv])
      have : c = (QuotientGroup.mk x : H ⧸ U) := by
        rw [← QuotientGroup.out_eq' c, QuotientGroup.eq, ← e3]
        exact hk
      rw [this]
  · rw [Finset.sum_image fun a _ b _ e => hout e, finsum_mem_eq_finite_toFinset_sum _ hO]
end HeckeSumCosetOrbit
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace HeckeSumCosetOrbit
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (v : Pl K)

def AdelicComponentAt (n : ℕ) : G K n →* GL (Fin n) (v.adicCompletion K) := GeneralLinearGroup.map (UnitaryCuspidalRepresentation.adeleProjFinitePlace v)

def sv (y : v.adicCompletion K) : Ad K :=
  (0, RestrictedProduct.single (fun w : Pl K => w.adicCompletionIntegers K) v y)

theorem finiteInclusion_val_apply (x : GL (Fin n) (v.adicCompletion K)) (a b : Fin n) : (finitePlaceEmbedding v x).val a b =
    (1 : Matrix (Fin n) (Fin n) (Ad K)) a b +
      sv v (x.val a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K)) a b) := rfl

theorem adeleProjFinitePlace_single_same (y : v.adicCompletion K) : UnitaryCuspidalRepresentation.adeleProjFinitePlace v (sv v y) = y :=
  RestrictedProduct.single_eq_same (fun w : Pl K => w.adicCompletionIntegers K) v y

theorem adeleProjFinitePlace_single_of_ne {w : Pl K} (h : w ≠ v) (y : v.adicCompletion K) : UnitaryCuspidalRepresentation.adeleProjFinitePlace w (sv v y) = 0 :=
  RestrictedProduct.single_eq_of_ne' (fun w : Pl K => w.adicCompletionIntegers K) _ h.symm

theorem P_j (x : GL (Fin n) (v.adicCompletion K)) : AdelicComponentAt v n (finitePlaceEmbedding v x) = x := Units.ext (by
  refine Matrix.ext fun a b => ?_
  show UnitaryCuspidalRepresentation.adeleProjFinitePlace v ((finitePlaceEmbedding v x).val a b) = x.val a b
  rw [finiteInclusion_val_apply, map_add, UnipotentRadicalParametrization.one_ent, adeleProjFinitePlace_single_same]
  abel)

theorem adeleProjFinitePlace_finitePlaceEmbedding_same (x : GL (Fin n) (v.adicCompletion K)) (a b : Fin n) :
    UnitaryCuspidalRepresentation.adeleProjFinitePlace v ((finitePlaceEmbedding v x).val a b) = x.val a b :=
  congrArg (fun m : GL (Fin n) (v.adicCompletion K) => m.val a b) (P_j v x)

theorem adeleProjInfinitePlace_finitePlaceEmbedding (w : InfinitePlace K) (x : GL (Fin n) (v.adicCompletion K)) (a b : Fin n) :
    UnitaryCuspidalRepresentation.adeleProjInfinitePlace w ((finitePlaceEmbedding v x).val a b) = (1 : Matrix (Fin n) (Fin n) w.Completion) a b := by
  rw [finiteInclusion_val_apply, map_add, UnipotentRadicalParametrization.one_ent]
  exact add_zero _

theorem adeleProjFinitePlace_finitePlaceEmbedding_eq_one {w : Pl K} (h : w ≠ v) (x : GL (Fin n) (v.adicCompletion K)) (a b : Fin n) :
    UnitaryCuspidalRepresentation.adeleProjFinitePlace w ((finitePlaceEmbedding v x).val a b) = (1 : Matrix (Fin n) (Fin n) (w.adicCompletion K)) a b := by
  rw [finiteInclusion_val_apply, map_add, UnipotentRadicalParametrization.one_ent, adeleProjFinitePlace_single_of_ne v h, add_zero]

theorem ad_ext' {a b : Ad K} (h1 : ∀ w, UnitaryCuspidalRepresentation.adeleProjInfinitePlace w a = UnitaryCuspidalRepresentation.adeleProjInfinitePlace w b)
    (h2 : ∀ w, UnitaryCuspidalRepresentation.adeleProjFinitePlace w a = UnitaryCuspidalRepresentation.adeleProjFinitePlace w b) : a = b :=
  Prod.ext (funext h1) (RestrictedProduct.ext _ _ h2)

theorem mem_localGLSubgroup {h : G K n} : h ∈ UnitaryCuspidalRepresentation.LocalGLSubgroup n (.inr v) ↔ ∃ x, finitePlaceEmbedding v x = h := by
  constructor
  · intro hh
    refine ⟨AdelicComponentAt v n h, Units.ext ?_⟩
    refine Matrix.ext fun a b => ?_
    have hI : ∀ w, UnitaryCuspidalRepresentation.adeleProjInfinitePlace w (h.val a b) = (1 : Matrix (Fin n) (Fin n) w.Completion) a b := fun w => by
      have h1 := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hh (.inl w)) (by simp)
      exact congrArg (fun m : GL (Fin n) w.Completion => m.val a b) (MonoidHom.mem_ker.1 h1)
    have hF : ∀ w, w ≠ v → UnitaryCuspidalRepresentation.adeleProjFinitePlace w (h.val a b) = (1 : Matrix (Fin n) (Fin n) (w.adicCompletion K)) a b := fun w hw => by
      have h1 := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hh (.inr w)) (by simpa using hw)
      exact congrArg (fun m : GL (Fin n) (w.adicCompletion K) => m.val a b) (MonoidHom.mem_ker.1 h1)
    refine ad_ext' (fun w => ?_) (fun w => ?_)
    · rw [adeleProjInfinitePlace_finitePlaceEmbedding, hI]
    · by_cases e : w = v
      · subst e
        exact adeleProjFinitePlace_finitePlaceEmbedding_same w (AdelicComponentAt w n h) a b
      · rw [adeleProjFinitePlace_finitePlaceEmbedding_eq_one _ e, hF w e]
  · rintro ⟨x, rfl⟩
    refine Subgroup.mem_iInf.2 fun p => Subgroup.mem_iInf.2 fun hp => ?_
    rcases p with w | w
    · exact MonoidHom.mem_ker.2 (Units.ext (Matrix.ext fun a b => adeleProjInfinitePlace_finitePlaceEmbedding v w x a b))
    · exact MonoidHom.mem_ker.2 (Units.ext (Matrix.ext fun a b =>
        adeleProjFinitePlace_finitePlaceEmbedding_eq_one v (w := w) (fun e => hp (by rw [e])) x a b))

theorem mem_integralGeneralLinearAt_iff {x : GL (Fin n) (v.adicCompletion K)} : x ∈ KO v n ↔
    ∀ a b, x.val a b ∈ v.adicCompletionIntegers K ∧ (x⁻¹).val a b ∈ v.adicCompletionIntegers K := by
  constructor
  · rintro ⟨y, rfl⟩ a b
    refine ⟨(y.val a b).2, ?_⟩
    rw [← map_inv]
    exact ((y⁻¹).val a b).2
  · intro h
    let f := (v.adicCompletionIntegers K).subtype
    let M : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K) := fun a b => ⟨x.val a b, (h a b).1⟩
    let M' : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K) := fun a b => ⟨(x⁻¹).val a b, (h a b).2⟩
    have hM : M.map f = x.val := by ext a b; rfl
    have hM' : M'.map f = (x⁻¹).val := by ext a b; rfl
    have hinj : Function.Injective (fun m : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K) => m.map f) :=
      Matrix.map_injective Subtype.val_injective
    have i1 : M * M' = 1 := hinj (by
      show (M * M').map f = (1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K)).map f
      rw [Matrix.map_mul, hM, hM', Matrix.map_one f (map_zero f) (map_one f)]
      exact x.mul_inv)
    have i2 : M' * M = 1 := hinj (by
      show (M' * M).map f = (1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K)).map f
      rw [Matrix.map_mul, hM, hM', Matrix.map_one f (map_zero f) (map_one f)]
      exact x.inv_mul)
    exact ⟨⟨M, M', i1, i2⟩, Units.ext hM⟩

theorem Kloc_eq_image_jFin_KO : UnitaryCuspidalRepresentation.LocalIntegralGL n v = finitePlaceEmbedding v '' (KO v n : Set (GL (Fin n) (v.adicCompletion K))) := by
  ext k
  constructor
  · rintro ⟨hG, hk⟩
    obtain ⟨x, rfl⟩ := (mem_localGLSubgroup v).1 hG
    refine ⟨x, (mem_integralGeneralLinearAt_iff v).2 fun a b => ?_, rfl⟩
    have := hk a b
    rw [← map_inv, adeleProjFinitePlace_finitePlaceEmbedding_same, adeleProjFinitePlace_finitePlaceEmbedding_same] at this
    exact this
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(mem_localGLSubgroup v).2 ⟨x, rfl⟩, fun a b => ?_⟩
    rw [← map_inv, adeleProjFinitePlace_finitePlaceEmbedding_same, adeleProjFinitePlace_finitePlaceEmbedding_same]
    exact (mem_integralGeneralLinearAt_iff v).1 hx a b

theorem blockScalarDiagonal_mul_local (j : ℕ) (a b : (v.adicCompletion K)ˣ) :
    (blockScalarDiagonal j (a * b) : GL (Fin n) (v.adicCompletion K)) = blockScalarDiagonal j a * blockScalarDiagonal j b := Units.ext (by
  show diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal]
  congr 1
  ext c
  split_ifs <;> simp)

theorem blockScalarDiagonal_mem_integralGeneralLinearAt (j : ℕ) (u : (v.adicCompletion K)ˣ) (hu : Valued.v u.val = 1) :
    (blockScalarDiagonal j u : GL (Fin n) (v.adicCompletion K)) ∈ KO v n := by
  refine (mem_integralGeneralLinearAt_iff v).2 fun a b => ?_
  have h1 : u.val ∈ v.adicCompletionIntegers K :=
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hu.le
  have h2 : (u⁻¹).val ∈ v.adicCompletionIntegers K :=
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one])
  constructor
  · show diagonal (fun c : Fin n => if c.val < j then u.val else 1) a b ∈ _
    by_cases e : a = b
    · subst e
      rw [diagonal_apply_eq]
      split_ifs
      · exact h1
      · exact one_mem _
    · rw [diagonal_apply_ne _ e]
      exact zero_mem _
  · show diagonal (fun c : Fin n => if c.val < j then (u⁻¹).val else 1) a b ∈ _
    by_cases e : a = b
    · subst e
      rw [diagonal_apply_eq]
      split_ifs
      · exact h2
      · exact one_mem _
    · rw [diagonal_apply_ne _ e]
      exact zero_mem _

theorem heckeDoubleCoset_eq {ϖ : (v.adicCompletion K)ˣ} (hϖ : Unif v ϖ) (j : ℕ) :
    UnitaryCuspidalRepresentation.heckeDoubleCoset n v j = finitePlaceEmbedding v '' HeckeDoubleCoset₃ (KO v n) (blockScalarDiagonal j ϖ) := by
  ext h
  constructor
  · rintro ⟨hG, k₁, hk₁, k₂, hk₂, ϖ', hv, e⟩
    obtain ⟨x, rfl⟩ := (mem_localGLSubgroup v).1 hG
    rw [Kloc_eq_image_jFin_KO] at hk₁ hk₂
    obtain ⟨x₁, h₁, rfl⟩ := hk₁
    obtain ⟨x₂, h₂, rfl⟩ := hk₂
    have hne : ϖ' ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hv
      exact absurd hv.symm (by simp)
    let u : (v.adicCompletion K)ˣ := Units.mk0 ϖ' hne
    have e1 : x₁ * x * x₂ = blockScalarDiagonal j u := Units.ext (by
      rw [← map_mul, ← map_mul] at e
      exact (congrArg Units.val (P_j v (x₁ * x * x₂))).symm.trans e)
    have hw : Valued.v (ϖ⁻¹ * u).val = 1 := by
      have hh : Valued.v ϖ.val = WithZero.exp (-1 : ℤ) := hϖ
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hh, Units.val_mk0, hv]
      exact inv_mul_cancel₀ (by simp)
    have e3 : (blockScalarDiagonal j u : GL (Fin n) (v.adicCompletion K)) = blockScalarDiagonal j ϖ * blockScalarDiagonal j (ϖ⁻¹ * u) := by
      rw [← blockScalarDiagonal_mul_local, mul_inv_cancel_left]
    refine ⟨x, ⟨x₁, h₁, x₂ * (blockScalarDiagonal j (ϖ⁻¹ * u))⁻¹, (KO v n).mul_mem h₂ ((KO v n).inv_mem (blockScalarDiagonal_mem_integralGeneralLinearAt v j _ hw)), ?_⟩, rfl⟩
    rw [← mul_assoc, e1, e3, mul_inv_cancel_right]
  · rintro ⟨x, ⟨x₁, h₁, x₂, h₂, e⟩, rfl⟩
    refine ⟨(mem_localGLSubgroup v).2 ⟨x, rfl⟩, finitePlaceEmbedding v x₁, ?_, finitePlaceEmbedding v x₂, ?_, ϖ.val, hϖ, ?_⟩
    · rw [Kloc_eq_image_jFin_KO]
      exact ⟨_, h₁, rfl⟩
    · rw [Kloc_eq_image_jFin_KO]
      exact ⟨_, h₂, rfl⟩
    · rw [← map_mul, ← map_mul]
      exact (congrArg Units.val (P_j v (x₁ * x * x₂))).trans (congrArg Units.val e)

theorem hecke_zero (φ : G K n → ℂ) (hf : ∀ k ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g)
    (ϖ : (v.adicCompletion K)ˣ) (g : G K n) : hecke v (blockScalarDiagonal 0 ϖ) φ g = φ g := by
  have e : (blockScalarDiagonal 0 ϖ : GL (Fin n) (v.adicCompletion K)) = 1 := Units.ext (by
    show diagonal _ = 1
    rw [← diagonal_one]
    congr 1)
  have ho : MulAction.orbit (KO v n) (QuotientGroup.mk 1 : GL (Fin n) (v.adicCompletion K) ⧸ KO v n) =
      {(QuotientGroup.mk 1 : GL (Fin n) (v.adicCompletion K) ⧸ KO v n)} := by
    ext c
    constructor
    · rintro ⟨k, rfl⟩
      show (QuotientGroup.mk (k.1 * 1) : GL (Fin n) (v.adicCompletion K) ⧸ KO v n) = QuotientGroup.mk 1
      rw [mul_one, QuotientGroup.eq, mul_one]
      exact (KO v n).inv_mem k.2
    · rintro rfl
      exact MulAction.mem_orbit_self _
  unfold hecke
  rw [e]
  refine (congrArg (fun s => ∑ᶠ h ∈ s, φ (g * finitePlaceEmbedding v (Quotient.out h))) ho).trans ?_
  rw [finsum_mem_singleton]
  obtain ⟨h, e2⟩ := QuotientGroup.mk_out_eq_mul (KO v n) (1 : GL (Fin n) (v.adicCompletion K))
  rw [e2, one_mul, hf _ h.2]

theorem sat_iff (hk : HkL) (φ : G K n → ℂ) (a : Multiset ℂ) : UnitaryCuspidalRepresentation.HasSatake φ v a ↔ Sat v φ a := by
  have hJ : ∀ x, AdelicComponentAt v n (finitePlaceEmbedding v x) = x := P_j v
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hf : ∀ k ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g := fun k hk g =>
      h1 _ (by rw [Kloc_eq_image_jFin_KO]; exact ⟨k, hk, rfl⟩) g
    refine ⟨h2, hf, fun ϖ hϖ i hi g => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [hecke_zero v φ hf]
      simp [Multiset.esymm]
    obtain ⟨R, hR, hu, hs⟩ := h3 i h0 hi
    rw [Kloc_eq_image_jFin_KO, heckeDoubleCoset_eq v hϖ] at hu
    rw [heckeDoubleCoset_eq v hϖ] at hR
    have := sum_of_R hJ (fun x => φ (g * x)) (fun x k hk => by
      show φ (g * (x * finitePlaceEmbedding v k)) = φ (g * x)
      rw [← mul_assoc]
      exact hf k hk _) R hR hu
    exact this.trans (hs g)
  · rintro ⟨hc, hfix, hh⟩
    obtain ⟨-, -, ⟨ϖ, hϖ⟩, hO⟩ := hk K n v
    refine ⟨fun k hk g => ?_, hc, fun j h1 h2 => ?_⟩
    · rw [Kloc_eq_image_jFin_KO] at hk
      obtain ⟨x, hx, rfl⟩ := hk
      exact hfix x hx g
    · obtain ⟨R, r1, r2, r3⟩ := ex_R hJ (hO ϖ hϖ j h2).1
      refine ⟨R, by rw [heckeDoubleCoset_eq v hϖ]; exact r1, by rw [Kloc_eq_image_jFin_KO, heckeDoubleCoset_eq v hϖ]; exact r2, fun g => ?_⟩
      rw [r3 fun x => φ (g * x)]
      exact hh ϖ hϖ j h2 g
end HeckeSumCosetOrbit
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace HeckeSumCosetOrbit
open UnipotentRadicalParametrization
variable {K : Type} [Field K] [NumberField K] {n i : ℕ}

instance : BorelSpace (UnitaryCuspidalRepresentation.AdelicGL₃ n K) := ⟨rfl⟩

theorem uni_mem (x : Blk n i → Ad K) : uni x ∈ UnitaryCuspidalRepresentation.unip n i K := fun a b h => by
  rw [uni_val, blk_neg _ h, add_zero]

theorem mem_unip {u : G K n} (h : u ∈ UnitaryCuspidalRepresentation.unip n i K) : ∃ x : Blk n i → Ad K, uni x = u :=
  ⟨fun p => u.val p.1.1 p.1.2, Units.ext (Matrix.ext fun a b => by
    by_cases k : a.val < i ∧ i ≤ b.val
    · rw [uni_val, blk_pos _ k, one_apply_ne (ne_of_blk k), zero_add]
    · rw [uni_val, blk_neg _ k, add_zero, h a b k])⟩

theorem uni_emb : Topology.IsClosedEmbedding (uni : (Blk n i → Ad K) → G K n) :=
  Function.LeftInverse.isClosedEmbedding (f := fun u : G K n => fun p : Blk n i => u.val p.1.1 p.1.2)
    (fun x => funext fun p => uni_ent x p)
    (continuous_pi fun p => Units.continuous_val.matrix_elem p.1.1 p.1.2) uni_cont

theorem measurableEmbedding_unipotentOfBlock : MeasurableEmbedding (uni : (Blk n i → Ad K) → UnitaryCuspidalRepresentation.AdelicGL₃ n K) := uni_emb.measurableEmbedding

theorem uni_rat {y : Blk n i → Ad K} (hy : y ∈ PS K n i) : uni y ∈ UnitaryCuspidalRepresentation.rat n K := by
  have h' : ∀ p, ∃ b : K, algebraMap K (Ad K) b = y p := fun p => hy p (Set.mem_univ p)
  choose a ha using h'
  exact ⟨uni a, by rw [map_uni]; congr 1; exact funext ha⟩

theorem uni_comm (x y : Blk n i → Ad K) : uni x * uni y = uni y * uni x := by
  rw [← uni_add, ← uni_add, add_comm]

variable {μ : Measure (Blk n i → Ad K)} [μ.IsAddHaarMeasure] {D : Set (Blk n i → Ad K)}

theorem int_shift (hD : IsAddFundamentalDomain (PS K n i) D μ) (f : (Blk n i → Ad K) → ℂ)
    (hf : ∀ y ∈ PS K n i, ∀ x, f (y + x) = f x) (b : Blk n i → Ad K) :
    ∫ x in D, f (x + b) ∂μ = ∫ x in D, f x ∂μ := by
  have hD' : IsAddFundamentalDomain (PS K n i) ((fun x => x + b) ⁻¹' D) μ :=
    hD.preimage_of_equiv (e := id) (measurePreserving_add_right μ b).quasiMeasurePreserving
      Function.bijective_id fun g x => add_assoc _ _ _
  have h1 := hD.setIntegral_eq hD' (f := fun x => f (x + b)) (by
    rintro ⟨y, hy⟩ x
    show f (y + x + b) = f (x + b)
    rw [add_assoc]
    exact hf y hy _)
  rw [h1]
  exact (measurePreserving_add_right μ b).setIntegral_preimage_emb (measurableEmbedding_addRight b) f D

def NormalisedPushforwardMeasure (μ : Measure (Blk n i → Ad K)) (D : Set (Blk n i → Ad K)) : Measure (UnitaryCuspidalRepresentation.AdelicGL₃ n K) :=
  (μ D)⁻¹ • (μ.restrict D).map uni

theorem int_Nu (f : UnitaryCuspidalRepresentation.AdelicGL₃ n K → ℂ) : ∫ u, f u ∂(NormalisedPushforwardMeasure μ D) = ((μ D)⁻¹).toReal • ∫ x in D, f (uni x) ∂μ := by
  rw [NormalisedPushforwardMeasure, integral_smul_measure, measurableEmbedding_unipotentOfBlock.integral_map]

theorem isQ (hD : IsAddFundamentalDomain (PS K n i) D μ) (h0 : 0 < μ D) (h1 : μ D < ⊤) :
    UnitaryCuspidalRepresentation.IsQuotMeasure (UnitaryCuspidalRepresentation.unip n i K) (UnitaryCuspidalRepresentation.unip n i K ∩ UnitaryCuspidalRepresentation.rat n K) (NormalisedPushforwardMeasure μ D) := by
  refine ⟨⟨?_⟩, ?_, fun Φ _ _ hinv h hh => ?_⟩
  · rw [NormalisedPushforwardMeasure, Measure.smul_apply, measurableEmbedding_unipotentOfBlock.map_apply, Set.preimage_univ, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0.ne' h1.ne
  · have : (uni : (Blk n i → Ad K) → UnitaryCuspidalRepresentation.AdelicGL₃ n K) ⁻¹' (UnitaryCuspidalRepresentation.unip n i K)ᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hx (uni_mem x)
    rw [NormalisedPushforwardMeasure, Measure.smul_apply, measurableEmbedding_unipotentOfBlock.map_apply, this, measure_empty, smul_zero]
  · obtain ⟨b, rfl⟩ := mem_unip hh
    rw [int_Nu, int_Nu]
    congr 1
    simp_rw [← uni_add]
    refine int_shift hD (fun x => Φ (uni x)) (fun y hy x => ?_) b
    show Φ (uni (y + x)) = Φ (uni x)
    rw [uni_add]
    exact hinv _ ⟨uni_mem y, uni_rat hy⟩ _ (uni_mem x)

theorem cusp_fwd (S : FundamentalDomainCuspidalityTest) {φ : G K n → ℂ}
    (hc : ∀ ν, UnitaryCuspidalRepresentation.IsQuotMeasure (UnitaryCuspidalRepresentation.unip n i K) (UnitaryCuspidalRepresentation.unip n i K ∩ UnitaryCuspidalRepresentation.rat n K) ν → ∀ g, ∫ u, φ (u * g) ∂ν = 0)
    (hD : IsAddFundamentalDomain (PS K n i) D μ) (g : G K n) : ∫ x in D, φ (uni x * g) ∂μ = 0 := by
  obtain ⟨h0, h1, -⟩ := (S K n i).2 μ μ D D hD hD
  have h2 := hc _ (isQ hD h0 h1) g
  rw [int_Nu] at h2
  refine (smul_eq_zero.1 h2).resolve_left ?_
  exact ENNReal.toReal_ne_zero.2 ⟨ENNReal.inv_ne_zero.2 h1.ne, ENNReal.inv_ne_top.2 h0.ne'⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem integral_unipotentQuotient_eq_zero (S : FundamentalDomainCuspidalityTest) {φ : G K n → ℂ} (hφ : IsCuspForm φ) (h0 : 0 < i) (h1 : i < n) (ν : Measure (UnitaryCuspidalRepresentation.AdelicGL₃ n K))
    (hν : UnitaryCuspidalRepresentation.IsQuotMeasure (UnitaryCuspidalRepresentation.unip n i K) (UnitaryCuspidalRepresentation.unip n i K ∩ UnitaryCuspidalRepresentation.rat n K) ν) (g : G K n) :
    ∫ u, φ (u * g) ∂ν = 0 := by
  obtain ⟨⟨μ, D, hμ, hD⟩, h2⟩ := S K n i
  have := hμ
  obtain ⟨p0, p1, -⟩ := h2 μ μ D D hD hD
  obtain ⟨hP, hN, hI⟩ := hν
  obtain ⟨C, hC⟩ := hφ.bdd
  have hΦ : Continuous fun u : G K n => φ (u * g) := hφ.cont.comp (continuous_id.mul continuous_const)
  have inv1 : ∀ y : Blk n i → Ad K, ∫ x, φ (x * uni y * g) ∂ν = ∫ x, φ (x * g) ∂ν := fun y =>
    hI (fun u => φ (u * g)) hΦ.continuousOn ⟨C, fun x _ => hC _⟩ (fun γ hγ x _ => by
      obtain ⟨-, γ', rfl⟩ := hγ
      show φ (_ * x * g) = φ (x * g)
      rw [mul_assoc]
      exact hφ.inv γ' _) (uni y) (uni_mem y)
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using p1⟩
  have sf : SFinite ν := by
    have h9 : IsFiniteMeasure ν := ⟨by rw [hP.measure_univ]; exact ENNReal.one_lt_top⟩
    exact @instSFiniteOfSigmaFinite _ _ ν (@IsFiniteMeasure.toSigmaFinite _ _ ν h9)
  have hint : Integrable (Function.uncurry fun (y : Blk n i → Ad K) (x : UnitaryCuspidalRepresentation.AdelicGL₃ n K) => φ (x * uni y * g))
      ((μ.restrict D).prod ν) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) C (Filter.Eventually.of_forall fun x => hC _)
    exact hφ.cont.comp ((continuous_snd.mul (uni_cont.comp continuous_fst)).mul continuous_const)
  have sw := integral_integral_swap hint
  simp_rw [inv1] at sw
  have z : ∫ x, ∫ y in D, φ (x * uni y * g) ∂μ ∂ν = 0 := by
    refine integral_eq_zero_of_ae ((measure_eq_zero_iff_ae_notMem.1 hN).mono fun x hx => ?_)
    obtain ⟨w, rfl⟩ := mem_unip (not_not.1 hx)
    show ∫ y in D, φ (uni w * uni y * g) ∂μ = 0
    simp_rw [uni_comm w, mul_assoc]
    exact hφ.cusp i h0 h1 μ D hD _
  rw [z, integral_const, smul_eq_zero] at sw
  refine sw.resolve_left ?_
  simp only [Measure.real, Measure.restrict_apply_univ]
  exact ENNReal.toReal_ne_zero.2 ⟨p0.ne', p1.ne⟩

theorem norm_le_one {φ : G K n → ℂ} (hne : φ ≠ 0) {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) {z : G K n} {c : ℂ}
    (h : ∀ g, φ (z * g) = c * φ g) : ‖c‖ ≤ 1 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hne
  have hg' : 0 < ‖φ g‖ := norm_pos_iff.2 hg
  by_contra hlt
  have hm : ∀ m : ℕ, φ (z ^ m * g) = c ^ m * φ g := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, h, ih, pow_succ', mul_assoc]
  obtain ⟨m, hm'⟩ := pow_unbounded_of_one_lt (C / ‖φ g‖) (not_le.1 hlt)
  have := hC (z ^ m * g)
  rw [hm, norm_mul, norm_pow] at this
  rw [div_lt_iff₀ hg'] at hm'
  exact absurd this (not_le.2 hm')

theorem scal_eq (a : (Ad K)ˣ) : GeneralLinearGroup.scalar (Fin n) a = blockScalarDiagonal n a := Units.ext (by
  show Matrix.scalar (Fin n) a.val = diagonal _
  rw [Matrix.scalar_apply]
  congr 1
  funext c
  rw [if_pos c.2])

theorem central {φ : G K n → ℂ} (hφ : IsCuspForm φ) (a : (Ad K)ˣ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ g, φ (GeneralLinearGroup.scalar (Fin n) a * g) = c * φ g := by
  obtain ⟨C, hC⟩ := hφ.bdd
  obtain ⟨c, hc⟩ := hφ.cen a
  obtain ⟨c', hc'⟩ := hφ.cen a⁻¹
  rw [← scal_eq] at hc hc'
  refine ⟨c, ?_, hc⟩
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hφ.ne
  have e : c' * c = 1 := by
    have h1 := hc' (GeneralLinearGroup.scalar (Fin n) a * g)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, hc, ← mul_assoc] at h1
    exact (mul_right_cancel₀ hg (by rw [one_mul]; exact h1)).symm
  have l1 := norm_le_one hφ.ne hC hc
  have l2 := norm_le_one hφ.ne hC hc'
  have e2 : ‖c'‖ * ‖c‖ = 1 := by rw [← norm_mul, e, norm_one]
  have : 0 ≤ ‖c‖ := norm_nonneg _
  nlinarith [norm_nonneg c']
end HeckeSumCosetOrbit
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace HeckeSumCosetOrbit
theorem heckeSum_cosetOrbit_of_localHecke (hk : HkL) : VectorFormSatakeComparison := fun K _ _ n φ => by
  have S := sanDom
  refine ⟨fun v a => sat_iff v hk φ a, ?_, ?_⟩
  · rintro ⟨c, rfl⟩
    refine ⟨c.pos, ⟨c.cont, fun γ g => c.left_inv _ ⟨γ, rfl⟩ g, fun z => ?_, c.bdd, ?_, c.ne_zero⟩,
      c.hecke.mono fun v ⟨α, h⟩ => ⟨α, (sat_iff v hk _ α).1 h⟩⟩
    · obtain ⟨k, -, h⟩ := c.central (blockScalarDiagonal n z) ⟨z, scal_eq z⟩
      exact ⟨k, h⟩
    · intro i h0 h1 μ _ D hD g
      exact cusp_fwd S (c.cuspidal i h0 h1) hD g
  · rintro ⟨hn, hc, he⟩
    refine ⟨⟨φ, hn, hc.ne, hc.cont, hc.bdd, ?_, ?_, ?_, he.mono fun v ⟨α, h⟩ => ⟨α, (sat_iff v hk φ α).2 h⟩⟩, rfl⟩
    · rintro _ ⟨γ, rfl⟩ g
      exact hc.inv γ g
    · rintro _ ⟨a, rfl⟩
      exact central hc a
    · intro r h0 h1 ν hν g
      exact integral_unipotentQuotient_eq_zero S hc h0 h1 ν hν g
end HeckeSumCosetOrbit
end RamanujanSelberg
end
end
