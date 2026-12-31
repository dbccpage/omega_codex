import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.IdeleClassRepresentatives
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Profiniteness
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃
open ArtinAllFieldsProofs.Z

variable {K : Type} [Field K] [NumberField K]

lemma mem_integralGLOne_iff_valued_eq_one (w : FinitePlaceType K) (g : GL (Fin 1) (w.adicCompletion K)) :
    g ∈ RamanujanSelberg.KO w 1 ↔ Valued.v (g.val 0 0) = 1 := by
  constructor
  · rintro ⟨h, rfl⟩
    have h1 : (h.val 0 0) * ((h⁻¹).val 0 0) = 1 := by
      have := congrFun (congrFun h.mul_inv 0) 0
      simpa [Matrix.mul_apply] using this
    refine le_antisymm (h.val 0 0).2 ?_
    by_contra hlt
    have h2 := congrArg (fun x : w.adicCompletionIntegers K => Valued.v (x : w.adicCompletion K)) h1
    rw [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at h2
    exact absurd h2 (ne_of_lt (mul_lt_one_of_lt_of_le (not_le.1 hlt) ((h⁻¹).val 0 0).2))
  · intro hv
    have hne : g.val 0 0 ≠ 0 := fun h => by simp [h] at hv
    let a : (w.adicCompletionIntegers K)ˣ := ⟨⟨g.val 0 0, hv.le⟩, ⟨(g.val 0 0)⁻¹,
      le_of_eq (show Valued.v (g.val 0 0)⁻¹ = 1 by rw [map_inv₀, hv, inv_one])⟩,
      Subtype.ext (mul_inv_cancel₀ hne), Subtype.ext (inv_mul_cancel₀ hne)⟩
    refine ⟨Units.map (Matrix.scalar (Fin 1)).toMonoidHom a, ?_⟩
    refine Units.ext (Matrix.ext fun i j => ?_)
    fin_cases i; fin_cases j
    simp [Matrix.GeneralLinearGroup.map, a]

def sc {R : Type} [CommRing R] : Rˣ →* GL (Fin 1) R := Units.map (Matrix.scalar (Fin 1)).toMonoidHom

lemma sc_det {R : Type} [CommRing R] (g : GL (Fin 1) R) : sc (Matrix.GeneralLinearGroup.det g) = g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i; fin_cases j
  simp [sc]

lemma det_sc {R : Type} [CommRing R] (a : Rˣ) : Matrix.GeneralLinearGroup.det (sc a) = a := by
  refine Units.ext ?_
  simp [sc]

lemma continuous_det' : Continuous (Matrix.GeneralLinearGroup.det : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 → (FiniteAdeles₆ K)ˣ) :=
  Continuous.units_map (M := Matrix (Fin 1) (Fin 1) (FiniteAdeles₆ K)) (N := FiniteAdeles₆ K) Matrix.detMonoidHom
    (show Continuous fun A : Matrix (Fin 1) (Fin 1) (FiniteAdeles₆ K) => A.det from continuous_id.matrix_det)

lemma continuous_sc : Continuous (sc : (FiniteAdeles₆ K)ˣ → ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) :=
  Continuous.units_map (M := FiniteAdeles₆ K) (N := Matrix (Fin 1) (Fin 1) (FiniteAdeles₆ K)) (Matrix.scalar (Fin 1)).toMonoidHom
    (by
      show Continuous fun a : FiniteAdeles₆ K => Matrix.diagonal fun _ : Fin 1 => a
      exact (continuous_pi fun _ => continuous_id).matrix_diagonal)

abbrev princ (K : Type) [Field K] [NumberField K] : Kˣ →* (FiniteAdeles₆ K)ˣ := Units.map (algebraMap K (FiniteAdeles₆ K)).toMonoidHom

lemma iK_gl1_eq_sc_princ (k : Kˣ) : ArtinGalois.Z.iK K 1 (ArtinAllFieldsProofs.Z.X.gl1 k) = sc (princ K k) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i; fin_cases j
  simp [ArtinGalois.Z.iK, ArtinAllFieldsProofs.Z.X.gl1, sc, Matrix.GeneralLinearGroup.map]

def cong (w₀ : FinitePlaceType K) (γ : WithZero (Multiplicative ℤ)) (w : FinitePlaceType K) (x : w.adicCompletion K) : Prop :=
  Valued.v x = 1 ∧ (w = w₀ → Valued.v (x - 1) ≤ γ)

variable (w₀ : FinitePlaceType K) {γ : WithZero (Multiplicative ℤ)}

lemma cong_one (w : FinitePlaceType K) : cong w₀ γ w 1 :=
  ⟨map_one _, fun _ => by simp⟩

lemma cong_mul {w : FinitePlaceType K} {x y : w.adicCompletion K} (hx : cong w₀ γ w x) (hy : cong w₀ γ w y) :
    cong w₀ γ w (x * y) :=
  ⟨by rw [map_mul, hx.1, hy.1, one_mul], fun h => by
    rw [show x * y - 1 = x * (y - 1) + (x - 1) by ring]
    refine Valuation.map_add_le _ ?_ (hx.2 h)
    rw [map_mul, hx.1, one_mul]; exact hy.2 h⟩

lemma cong_inv {w : FinitePlaceType K} {x : w.adicCompletion K} (hx : cong w₀ γ w x) : cong w₀ γ w x⁻¹ :=
  ⟨by rw [map_inv₀, hx.1, inv_one], fun h => by
    have hne : x ≠ 0 := fun h => by simpa [h] using hx.1
    rw [show x⁻¹ - 1 = -(x⁻¹ * (x - 1)) by field_simp; ring, Valuation.map_neg, map_mul, map_inv₀, hx.1,
      inv_one, one_mul]
    exact hx.2 h⟩

def uW (γ : WithZero (Multiplicative ℤ)) (w : FinitePlaceType K) : Subgroup (GL (Fin 1) (w.adicCompletion K)) where
  carrier := {g | cong w₀ γ w (Matrix.GeneralLinearGroup.det g).val}
  one_mem' := by simpa using cong_one w₀ w
  mul_mem' {a b} ha hb := by
    show cong w₀ γ w _
    rw [map_mul, Units.val_mul]
    exact cong_mul w₀ ha hb
  inv_mem' {a} ha := by
    show cong w₀ γ w _
    rw [map_inv, Units.val_inv_eq_inv_val]
    exact cong_inv w₀ ha

lemma uW_eq_KO_of_ne (γ : WithZero (Multiplicative ℤ)) {w : FinitePlaceType K} (h : w ≠ w₀) : uW w₀ γ w = RamanujanSelberg.KO w 1 := by
  ext g
  rw [mem_integralGLOne_iff_valued_eq_one]
  show cong w₀ γ w _ ↔ _
  simp [cong, h]

def uA (γ : WithZero (Multiplicative ℤ)) : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) := ⨅ w, (uW w₀ γ w).comap (ArtinGalois.Z.cpt w)

lemma mem_congruenceSubgroup_iff (γ : WithZero (Multiplicative ℤ)) (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) : x ∈ uA w₀ γ ↔ ∀ w, ArtinGalois.Z.cpt w x ∈ uW w₀ γ w := by
  simp [uA]

lemma cpt_det (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (w : FinitePlaceType K) :
    (Matrix.GeneralLinearGroup.det (ArtinGalois.Z.cpt w x)).val = (Matrix.GeneralLinearGroup.det x).val w := by
  simp only [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
  rfl

lemma mem_uA' (γ : WithZero (Multiplicative ℤ)) (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) :
    x ∈ uA w₀ γ ↔ ∀ w, cong w₀ γ w ((Matrix.GeneralLinearGroup.det x).val w) := by
  rw [mem_congruenceSubgroup_iff]
  exact forall_congr' fun w => by rw [← cpt_det x w]; rfl

open ArtinAllFieldsLemmas.KatzUniquenessProfiniteness in
lemma mem_units (a : (FiniteAdeles₆ K)ˣ) : a ∈ units K ↔ ∀ w, Valued.v (a.val w) = 1 := by
  have hm : ∀ w, a.val w * (a⁻¹).val w = 1 := fun w => congrArg (fun x : FiniteAdeles₆ K => x w) a.mul_inv
  constructor
  · intro h w
    refine le_antisymm (h.1 w) ?_
    by_contra hlt
    have := mul_lt_one_of_lt_of_le (not_le.1 hlt) (h.2 w)
    rw [← map_mul, hm, map_one] at this
    exact lt_irrefl _ this
  · intro h
    refine ⟨fun w => (h w).le, fun w => ?_⟩
    have := congrArg (Valued.v) (hm w)
    rw [map_mul, h w, one_mul, map_one] at this
    exact this.le

open ArtinAllFieldsLemmas.KatzUniquenessProfiniteness in
lemma isOpen_congruenceSubgroup₃ {m : K} (hm : m ≠ 0) (hγ : γ = w₀.valuation K m) : IsOpen (uA w₀ γ : Set (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) := by
  have : (uA w₀ γ : Set (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) = Matrix.GeneralLinearGroup.det ⁻¹'
      ((units K : Set (FiniteAdeles₆ K)ˣ) ∩ (fun a : (FiniteAdeles₆ K)ˣ => (fun x : FiniteAdeles₆ K => x w₀) a.val - 1) ⁻¹' {x | Valued.v x ≤ γ}) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_inter_iff, mem_units, mem_uA', cong, Set.mem_ofPred_eq]
    constructor
    · exact fun h => ⟨fun w => (h w).1, (h w₀).2 rfl⟩
    · rintro ⟨h1, h2⟩ w
      exact ⟨h1 w, fun e => by subst e; exact h2⟩
  rw [this]
  refine ((isOpen_units K).inter (IsOpen.preimage ?_ ?_)).preimage continuous_det'
  · have hc : Continuous fun a : (FiniteAdeles₆ K)ˣ => (a : FiniteAdeles₆ K) := Units.continuous_val
    exact ((RestrictedProduct.continuous_eval w₀).comp hc).sub continuous_const
  · rw [hγ]; exact (ArtinSoluble.Z.K.Ad.isClopen_v w₀ hm).2

lemma isOpenIn_congruenceSubgroup {m : K} (hm : m ≠ 0) (hγ : γ = w₀.valuation K m) : ArtinAllFieldsProofs.Z.X.IsOpenIn (uA w₀ γ) := by
  refine ⟨isOpen_congruenceSubgroup₃ w₀ hm hγ, fun u hu w => ?_⟩
  rw [mem_integralGLOne_iff_valued_eq_one]
  have h := ((mem_congruenceSubgroup_iff w₀ γ u).1 hu w).1
  simpa [Matrix.det_fin_one] using h


end ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃
