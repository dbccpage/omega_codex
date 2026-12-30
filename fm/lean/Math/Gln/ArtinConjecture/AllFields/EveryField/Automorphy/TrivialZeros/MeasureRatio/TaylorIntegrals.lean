import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Taylor.MeasureSeries
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula.EulerNormRelation
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GenericTwists.Vanishing
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio
open ArtinSoluble ArtinSoluble.CA RankInduction₂ Filter IsLocalRing
open Iwasawa (of push)
open An.MeasureTaylorSeries (tay inl var)
open MC (𝕆)
open scoped Classical TensorProduct MC An
set_option maxHeartbeats 1000000
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {O G H B : Type} [CommRing O] [IsScal p O] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommRing B] [IsCNL B] [PComplete p B] {β : B} (hβ : algebraMap B (𝕆 B) β - 1 ∈ maximalIdeal _)
local notation "𝐙" => Multiplicative ℤ_[p]

theorem good_ratio {X R W : Type} [CommRing R] [CommRing W] [Algebra R W] (𝒢 : Subalgebra R (X → W)) {l : Filter X} {a b : ℕ → X → W}
    (ha : ∀ k, ∃ F : 𝒢, ∀ᶠ x in l, F.1 x * b 0 x = a k x) (hb : ∀ k, ∃ F : 𝒢, ∀ᶠ x in l, F.1 x * b 0 x = b k x) (un : ∀ᶠ x in l, IsUnit (b 0 x))
    (r s : ℕ → R) (u : IsUnit (s 0)) (nil : ∀ k, IsNilpotent (s (k + 1))) (n : ℕ) :
    ∃ F ∈ 𝒢, F =ᶠ[l] fun x => (∑ k ∈ .range (n + 1), r k • a k x) * Ring.inverse (∑ k ∈ .range (n + 1), s k • b k x) := by
  choose A ha using ha
  choose B hb using hb
  obtain ⟨V, h⟩ := ((isNilpotent_sum (s := .range n) fun k _ => (Commute.all _ (B (k + 1))).isNilpotent_mul_right ((nil k).map (algebraMap R 𝒢))).isUnit_add_right_of_commute
    (u.map (algebraMap R 𝒢)) (.all ..)).exists_left_inv
  refine ⟨_, mul_mem (sum_mem (t := .range (n + 1)) fun k _ => 𝒢.smul_mem (A k).2 (r k)) V.2, ?_⟩
  filter_upwards [un, (Finset.range (n + 1)).eventually_all.2 fun k _ => ha k, (Finset.range n).eventually_all.2 fun k _ => hb (k + 1)] with x un ha hb
  have : V.1 x * ∑ k ∈ .range (n + 1), s k • b k x = b 0 x := by
    rw [Finset.sum_range_succ', ← Finset.sum_congr rfl fun k m => congrArg (s (k + 1) • ·) (hb k m)]
    simpa [Algebra.smul_def, mul_assoc, add_mul, Finset.sum_mul] using congrArg (·.1 x * b 0 x) h
  rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _ (isUnit_of_dvd_unit (Dvd.intro_left _ this) un), Pi.mul_apply, mul_assoc, this, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k m => by rw [Pi.smul_apply, smul_mul_assoc, ha k m]

theorem unit_sum {R W : Type} [CommRing R] [CommRing W] [Algebra R W] (b : ℕ → W) (un : IsUnit (b 0)) (s : ℕ → R) (u : IsUnit (s 0)) (nil : ∀ k, IsNilpotent (s (k + 1))) (n : ℕ) :
    IsUnit (∑ k ∈ .range (n + 1), s k • b k) := by
  simp only [Finset.sum_range_succ', Algebra.smul_def]
  exact (isNilpotent_sum fun k _ => (Commute.all ..).isNilpotent_mul_right ((nil k).map _)).isUnit_add_right_of_commute ((u.map _).mul un) (.all ..)

theorem der_sum {A R W : Type} [CommRing A] [CommRing R] [CommRing W] [Algebra R W] (φ : A →+* W) (d : A →+ W) (mul : ∀ a b, d (a * b) = d a * φ b + φ a * d b)
    {v : A} {x t : R} (hv : φ v = algebraMap R W x) (dv : d v = algebraMap R W t) {n : ℕ} (nil : x ^ n = 0) (a : ℕ → A) (z : ∀ k, d (a k) = 0) (c) :
    d (∑ k ∈ .range (n + 1), v ^ k * a k + v ^ (n + 1) * c) = ∑ k ∈ .range n, (t * (k + 1) * x ^ k) • φ (a (k + 1)) := by
  have (k : ℕ) : d (v ^ (k + 1)) = algebraMap R W (t * (k + 1) * x ^ k) := by
    induction k with
    | zero => simp [dv]
    | succ k ih => rw [pow_succ, mul, ih]; simp [hv, dv]; ring
  simp [Finset.sum_range_succ', mul, this, z, Algebra.smul_def, nil, hv, show algebraMap R W x ^ (n + 1) = 0 by rw [pow_succ, ← map_pow, nil, map_zero, zero_mul]]

variable {η : G →* Bˣ} (hη : ∀ g, (η g).1 - 1 ∈ maximalIdeal B)

theorem max_𝕆 {a : B} (h : a ∈ maximalIdeal B) : algebraMap B (𝕆 B) a ∈ maximalIdeal _ := (MC.𝕆.maximalIdeal_eq (R := B)).ge (Ideal.mem_map_of_mem _ h)

theorem meas_add (a b : MC.𝔸 B G) : meas (a + b) = meas a + meas b := funext fun _ => by simp [meas, MC.co, (MC.𝕆.isLinear_coeff _).map_add]

theorem tw_alg (a : 𝕆 B) : MC.tw η (algebraMap _ _ a) = algebraMap _ _ a := by rw [MC.tw, ArtinAllFields.Pt.ofChr_algebraMap]

include hη in
theorem tw_of (g) : MC.tw η (of _ g) = algebraMap (𝕆 B) _ (algebraMap B _ (η g)) * of _ g := by
  have e (g) : (((Units.map (algebraMap B (MC.𝔸 B G)).toMonoidHom).comp η * Iwasawa.univChar (𝕆 B) G) g).1 = algebraMap (𝕆 B) _ (algebraMap B _ (η g)) * of _ g := by
    simp [← IsScalarTower.algebraMap_apply]
  rw [MC.tw, ArtinAllFields.Pt.ofChr_of _ ⟨maximalIdeal _, inferInstance, PComplete.mem_maximalIdeal p _, fun g => ?_⟩, e]
  rw [e]; exact fun u => max_𝕆 (hη g) (by simpa using u.map (Iwasawa.aug (𝕆 B) G))

include hη in
theorem tay_tw (a k) : (tay p G hβ (MC.tw (η.comp (.fst G 𝐙)) a)).coeff k = MC.tw η ((tay p G hβ a).coeff k) := by
  have o := tw_of (η := η.comp (.fst G 𝐙)) (hη ·.1)
  have t := L.Edge.iwasawa_hom_ext _ (PComplete.mem_maximalIdeal p _) (F := (inl p _ _).comp (MC.tw η)) (F' := (MC.tw (η.comp (.fst G 𝐙))).comp (inl p _ G))
    (fun g => by simpa [o] using max_𝕆 (hη g)) (by simp [tw_alg]) (by simp [tw_of hη, o])
  simp only [RingHom.comp_apply] at t
  rw [← PowerSeries.coeff_map, ← An.MeasureTaylorSeries.tay_unique hβ ((tay p G hβ).comp (MC.tw (η.comp (.fst G 𝐙)))) (MC.tw η) (fun a => by rw [RingHom.comp_apply, ← t, An.MeasureTaylorSeries.tay_inl])
    ((congrArg (tay p G hβ) (by simp [var, tw_alg, o])).trans (An.MeasureTaylorSeries.tay_var hβ)), RingHom.comp_apply]

variable [Algebra O B] {E : Scal O} {R : ArtinLocalAlgebra E.κ} (y : Tay E B R) [IsLocalHom y.pt] {F : G → R} {ψ : G →* R} (c : IsCont E.Λ ψ)

def dv (ξ : G →ₜ* 𝐙) (F : G → R) (g : G) : R := padicIntHom p O (ξ g).toAdd • F g

theorem isCont_derivative (ξ : G →ₜ* 𝐙) (c : IsCont E.Λ F) : IsCont E.Λ (dv ξ F) :=
  ((IsCont.padic (IsScal.p_mem (p := p)) (padicIntHom p O) (continuous_toAdd.comp (map_continuous ξ))).localHom (algebraMap O E.Λ)).smul c

include c in
theorem cont_cop {ψ' : H →* R} (c' : IsCont E.Λ ψ') : IsCont E.Λ (ψ.coprod ψ') := (c.comp continuous_fst).mul (c'.comp continuous_snd)

include p

theorem int_push (c : IsCont E.Λ F) (π : H →ₜ* G) (F' : H → R) (e : ∀ h, F (π h) = F' h) (θ : MC.𝔸 B H) : integ (y.f ∘ meas (push _ π θ)) F = integ (y.f ∘ meas θ) F' := by
  simpa only [map_one, one_mul, e] using y.integ_push (p := p) c π θ 1

theorem int_smul {θ : Meas R G} (m : IsMeas θ) (c : IsCont E.Λ F) (a : R) : integ θ (a • F) = a • integ θ F ∧ integ (a • θ) F = a • integ θ F := by
  simpa only [sub_smul, one_smul, sub_add_cancel] using And.intro (m.integ_add (p := p) c c (a - 1)) (m.add_integ (p := p) m c (a - 1))

theorem int_unit (e : B →+* E.Λ) [IsLocalHom e] (i : E.Λ →+* B) [IsLocalHom i] (hi : ∀ a, y.f (i a) = algebraMap _ _ a) (nil : ∀ a, IsNilpotent (a - i (e a)))
    {χ : G →* Oˣ} (s : Line.IsSmall χ) {θ : MC.𝔸 B G} (ne : MC.evAt ((Units.map (algebraMap O E.Λ).toMonoidHom).comp χ) (MC.measureRingMap e θ) ≠ 0) :
    IsUnit (integ (y.f ∘ meas θ) fun g => algebraMap O R (χ g)) := by
  obtain ⟨φ, h, -⟩ := y.exists_ev (p := p) (ψ := (algebraMap O R).toMonoidHom.comp ((Units.coeHom O).comp χ)) (GenericTwists.isCont_twist s)
  replace h (θ) : (integ (y.f ∘ meas θ) fun g => algebraMap O R (χ g)) = φ θ := h θ
  have u : IsUnit (φ (MC.measureRingMap i (MC.measureRingMap e θ))) := by
    rw [← h, GenericTwists.integ_evAt (r := fun _ : Unit => 1) (μ := fun _ => MC.measureRingMap e θ) s fun a => by simp [TrivialZeroProductFormula.meas_amap_eq_comp i, hi, Algebra.smul_def], Fintype.sum_unique, one_smul]
    rw [GenericTwists.inW, RingHom.comp_apply, RingHom.comp_apply]
    exact ((IsLocalization.map_units (FractionRing (𝕆 E.Λ)) ⟨_, mem_nonZeroDivisors_of_ne_zero ne⟩).map _).map _
  have m : θ - MC.measureRingMap i (MC.measureRingMap e θ) ∈ (nilradical B).map (algebraMap B _) := MC.mem_map_iff.2 fun U g k => by
    have : meas (θ - MC.measureRingMap i (MC.measureRingMap e θ)) = meas θ - meas (MC.measureRingMap i (MC.measureRingMap e θ)) := by rw [eq_sub_iff_add_eq, ← meas_add, sub_add_cancel]
    change meas _ (U, g, k) ∈ _; rw [this, TrivialZeroProductFormula.meas_amap_eq_comp, TrivialZeroProductFormula.meas_amap_eq_comp]; exact nil _
  have := ((mem_nilradical.1 ((Ideal.map_le_iff_le_comap (K := nilradical _)).2 (fun _ m => IsNilpotent.map m (algebraMap B (MC.𝔸 B G))) m)).map φ).isUnit_add_right_of_commute u (.all ..)
  rwa [← map_add, sub_add_cancel, ← h] at this

include c

include hη in
theorem int_tw {η' : G →* R} (c' : IsCont E.Λ η') (e : ∀ g, y.f (η g) = η' g) (θ) : integ (y.f ∘ meas θ) ⇑(ψ * η') = integ (y.f ∘ meas (MC.tw η θ)) ψ := by
  obtain ⟨φ, h, a, b, -⟩ := y.exists_ev (p := p) (cont_cop c c')
  rw [← int_push y (cont_cop c c') (.diag G) ⇑(ψ * η') fun _ => rfl, ← int_push y (cont_cop c c') (.inl G G) ψ (by simp), h, h]
  have := An.Diag.hom_ext (p := p) φ (f := φ.comp (push _ (.diag G)).toRingHom) (f' := φ.comp ((push _ (.inl G G)).toRingHom.comp (MC.tw η)))
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  refine this (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) (fun _ => by rw [tw_alg, AlgHom.commutes, AlgHom.commutes])
    (fun g => ⟨_, An.Diag.of_mem _ _, congrArg φ (Iwasawa.push_of ..), ?_⟩) θ
  rw [tw_of hη, map_mul, AlgHom.commutes, Iwasawa.push_of, map_mul, ← IsScalarTower.algebraMap_apply, a, b, b, e]; simp [mul_comm]

theorem int_tay {ν : 𝐙 →* R} (c' : IsCont E.Λ ν) {n : ℕ} (nil : (ν (.ofAdd 1) - y.f β) ^ n = 0) (θ) :
    integ (y.f ∘ meas θ) (ψ.coprod ν) = ∑ k ∈ .range n, (ν (.ofAdd 1) - y.f β) ^ k • integ (y.f ∘ meas ((tay p G hβ θ).coeff k)) ψ ∧
    integ (y.f ∘ meas θ) (dv (.snd G 𝐙) (ψ.coprod ν)) =
      ∑ k ∈ .range n, (ν (.ofAdd 1) * (k + 1) * (ν (.ofAdd 1) - y.f β) ^ k) • integ (y.f ∘ meas ((tay p G hβ θ).coeff (k + 1))) ψ := by
  have c₁ := cont_cop c c'
  have c₂ := isCont_derivative (.snd G 𝐙) c₁
  obtain ⟨φ, h, a, b, der⟩ := y.exists_ev (p := p) c₁
  have i (θ) : integ (y.f ∘ meas θ) ψ = φ (inl p _ G θ) := (int_push y c₁ (.inl G 𝐙) ψ (by simp) θ).symm.trans (h _)
  have v : φ (var p G (algebraMap B (𝕆 B) β)) = algebraMap R _ (ν (.ofAdd 1) - y.f β) := by rw [var, map_sub, ← IsScalarTower.algebraMap_apply, a, b, map_sub]; simp
  simp only [i]
  constructor
  · obtain ⟨r, e⟩ := An.MeasureTaylorSeries.taylor hβ n θ
    rw [h, congrArg φ e]; simp only [map_add, map_sum, map_mul, φ.map_pow, v, ← map_pow (algebraMap R (R ⊗[E.κ] E.W)), nil, map_zero, zero_mul, add_zero, Algebra.smul_def]
  obtain ⟨d, k⟩ : ∃ d : MC.𝔸 B (G × 𝐙) →+ R ⊗[E.κ] E.W, ∀ θ, integ (y.f ∘ meas θ) (dv (.snd G 𝐙) (ψ.coprod ν)) = d θ := by
    refine ⟨.mk' (fun θ => integ (y.f ∘ meas θ) (dv (.snd G 𝐙) (ψ.coprod ν))) fun a b => ?_, fun _ => rfl⟩
    have := (y.isMeas a).add_integ (p := p) (y.isMeas b) c₂ 1
    rw [one_smul, one_smul] at this
    rw [← map_comp_add y.f, ← meas_add] at this; exact this
  have o (g) (a : 𝕆 B) : d (of _ g * algebraMap _ _ a) = dv (.snd G 𝐙) (ψ.coprod ν) g • φ (algebraMap _ _ a) := by
    rw [← k, ← h, ← (push _ (1 : G →ₜ* G × 𝐙)).commutes, y.integ_push (p := p) c₂, int_push y c₁ 1 (fun _ => 1) fun _ => map_one _, ← (int_smul (y.isMeas _) (.const 1) _).1]
    exact congrArg (integ _) (funext fun _ => by simp)
  have z (θ) : d (inl p _ G θ) = 0 := (k _).symm.trans <| (int_push y c₂ (.inl G 𝐙) ((0 : R) • ⇑ψ) (by simp [dv]) θ).trans <| by rw [(int_smul (y.isMeas _) c _).1, zero_smul]
  obtain ⟨r, e⟩ := An.MeasureTaylorSeries.taylor hβ (n + 1) θ
  rw [k, congrArg d e]
  refine der_sum φ d (by simp only [← k]; exact (der _).1) v ?_ nil _ (fun _ => z _) r
  rw [var, map_sub, ← An.MeasureTaylorSeries.inl_alg, z, sub_zero, Algebra.algebraMap_eq_smul_one]
  simpa [dv] using o (1, .ofAdd 1) 1

theorem int_der (h : algebraMap B (𝕆 B) 1 - 1 ∈ maximalIdeal _) (π : H →ₜ* G) (ξ : H →ₜ* 𝐙) (θ : MC.𝔸 B H) :
    integ (y.f ∘ meas θ) (dv ξ (ψ ∘ π)) = integ (y.f ∘ meas ((tay p G h (push _ (π.prod ξ) θ)).coeff 1)) ψ := by
  have one : IsCont E.Λ (1 : 𝐙 →* R) := .const 1
  rw [← int_push y (isCont_derivative (.snd G 𝐙) (cont_cop c one)) (π.prod ξ) (dv ξ (ψ ∘ π)) (by simp [dv]) θ, (int_tay h y c one (n := 1) (by simp) _).2, Finset.sum_range_one]
  simp only [MonoidHom.one_apply, Nat.cast_zero, zero_add, pow_zero, mul_one, one_smul]

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio
