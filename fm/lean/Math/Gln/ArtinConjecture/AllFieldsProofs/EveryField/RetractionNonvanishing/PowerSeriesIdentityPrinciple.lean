import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RetractionZeroLocus.DenseH
open ArtinSoluble ArtinSoluble.Iwasawa MvPowerSeries

variable {B : Type} [CommRing B]

theorem dvd_of_ev (J : Ideal B) [IsAdicComplete J B] {w : B} (hw : w ∈ J) (F : MvPowerSeries (Fin 1) B →ₐ[B] B)
    (hF : F (X 0) = w) {Ψ : MvPowerSeries (Fin 1) B} (h : F Ψ = 0) : ∃ Q, Ψ = (X 0 - C w) * Q := by
  let I : Ideal (MvPowerSeries (Fin 1) B) := J.comap (constantCoeff (σ := Fin 1) (R := B))
  obtain ⟨T, hT⟩ := Adic.exists_eval (A := B) I (fun _ : Fin 1 => X 0 + C w) (fun _ => by simp [I, hw])
  obtain ⟨T', hT'⟩ := Adic.exists_eval (A := B) I (fun _ : Fin 1 => X 0 - C w) (fun _ => by simp [I, hw])
  have hC : ∀ (Φ : MvPowerSeries (Fin 1) B →ₐ[B] MvPowerSeries (Fin 1) B) (a : B), Φ (C a) = C a := fun Φ a => by
    have := Φ.commutes a
    rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply] at this
  have e1 : T'.toRingHom.comp T.toRingHom = RingHom.id _ := by
    refine Adic.series_ext I (fun i => ?_) (fun a => ?_) (fun i => ?_)
    · fin_cases i; simp [I, hT, hT', hC]
    · simp
    · fin_cases i; simp [hT, hT', hC]
  have e2 : (constantCoeff (σ := Fin 1) (R := B)).comp T.toRingHom = F.toRingHom := by
    refine Adic.series_ext J (fun i => ?_) (fun a => ?_) (fun i => ?_)
    · fin_cases i; simp [hT, hw]
    · have hFa : F (C a) = a := by
        have := F.commutes a
        rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply] at this
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.algebraMap_apply,
        Algebra.algebraMap_self_apply, hC, hFa, constantCoeff_C]
    · fin_cases i; simp [hT, hF]
  obtain ⟨g, hg, -⟩ := Adic.exists_decomp (T Ψ)
  have h0 : constantCoeff (σ := Fin 1) (R := B) (T Ψ) = 0 := by
    have := congrArg (fun φ : MvPowerSeries (Fin 1) B →+* B => φ Ψ) e2
    simpa [h] using this
  refine ⟨T' (g 0), ?_⟩
  have := congrArg (fun φ : MvPowerSeries (Fin 1) B →+* MvPowerSeries (Fin 1) B => φ Ψ) e1
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply] at this
  rw [← this, hg, h0]
  simp [hT', mul_comm]

theorem algHom_C (F : MvPowerSeries (Fin 1) B →ₐ[B] B) (a : B) : F (C a) = a := by
  have := F.commutes a
  rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply] at this

theorem eq_zero_of_ev [IsDomain B] (J : Ideal B) [IsAdicComplete J B] (w : ℕ → B) (hw : ∀ n, w n ∈ J)
    (hinj : Function.Injective w) (F : ℕ → (MvPowerSeries (Fin 1) B →ₐ[B] B)) (hF : ∀ n, F n (X 0) = w n)
    {Ψ : MvPowerSeries (Fin 1) B} (h : ∀ n, F n Ψ = 0) : Ψ = 0 := by
  let I : Ideal (MvPowerSeries (Fin 1) B) := J.comap (constantCoeff (σ := Fin 1) (R := B))
  have key : ∀ k : ℕ, ∃ Q, Ψ = (∏ i ∈ Finset.range k, (X 0 - C (w i))) * Q := by
    intro k
    induction k with
    | zero => exact ⟨Ψ, by simp⟩
    | succ k ih =>
      obtain ⟨Q, hQ⟩ := ih
      have hk : F k Q = 0 := by
        have e := h k
        rw [hQ, map_mul, map_prod] at e
        refine (mul_eq_zero.1 e).resolve_left ?_
        refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
        rw [map_sub, hF, algHom_C, sub_ne_zero]
        exact fun e => by
          have := hinj e
          simp at hi; omega
      obtain ⟨Q', hQ'⟩ := dvd_of_ev J (hw k) (F k) (hF k) hk
      exact ⟨Q', by rw [hQ, hQ', Finset.prod_range_succ, mul_assoc]⟩
  have hmem : ∀ k : ℕ, (∏ i ∈ Finset.range k, (X 0 - C (w i)) : MvPowerSeries (Fin 1) B) ∈ I ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact Ideal.mul_mem_mul ih (by simp [I, hw k])
  refine Adic.eq_zero I fun k => ?_
  obtain ⟨Q, hQ⟩ := key k
  rw [hQ]
  exact Ideal.mul_mem_right _ _ (hmem k)

section IPW
variable {p : ℕ} [Fact p.Prime]

def splitMul (n : ℕ) : Multiplicative (Fin (n + 1) → ℤ_[p]) ≃* Multiplicative (Fin n → ℤ_[p]) × Multiplicative (Fin 1 → ℤ_[p]) where
  toFun x := (Multiplicative.ofAdd (Fin.init x.toAdd), Multiplicative.ofAdd fun _ => x.toAdd (Fin.last n))
  invFun y := Multiplicative.ofAdd (Fin.snoc y.1.toAdd (y.2.toAdd 0))
  left_inv x := by
    change Multiplicative.ofAdd (Fin.snoc (Fin.init x.toAdd) (x.toAdd (Fin.last n))) = x
    rw [Fin.snoc_init_self]; rfl
  right_inv y := by
    refine Prod.ext ?_ ?_
    · change Multiplicative.ofAdd (Fin.init (Fin.snoc y.1.toAdd (y.2.toAdd 0) : Fin (n + 1) → ℤ_[p])) = y.1
      rw [Fin.init_snoc]; rfl
    · change Multiplicative.ofAdd (fun _ : Fin 1 => (Fin.snoc y.1.toAdd (y.2.toAdd 0) : Fin (n + 1) → ℤ_[p]) (Fin.last n)) = y.2
      rw [Fin.snoc_last]
      change Multiplicative.ofAdd (fun _ : Fin 1 => y.2.toAdd 0) = Multiplicative.ofAdd y.2.toAdd
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
  map_mul' x y := rfl

def split (n : ℕ) : Multiplicative (Fin (n + 1) → ℤ_[p]) ≃ₜ* Multiplicative (Fin n → ℤ_[p]) × Multiplicative (Fin 1 → ℤ_[p]) where
  toMulEquiv := splitMul n
  continuous_toFun := IsFiniteZpModule.continuous (p := p) (splitMul n).toMonoidHom
  continuous_invFun := IsFiniteZpModule.continuous (p := p) (splitMul n).symm.toMonoidHom

variable {B : Type} [CommRing B] [IsDomain B] (J : Ideal B) [IsAdicComplete J B] (hp : (p : B) ∈ J)
  (χ : Multiplicative ℤ_[p] →* Bˣ) (hχ : ∀ x, (χ x : B) - 1 ∈ J) (hinf : ∀ n : ℕ, 0 < n → (χ (.ofAdd 1) : B) ^ n ≠ 1)
include hp hχ

omit [IsDomain B] [IsAdicComplete J B] in
theorem adicCont_comp {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (ψ : G →ₜ* Multiplicative ℤ_[p]) :
    AdicCont J (χ.comp ψ.toMonoidHom) := AdicCont.of_sub_one_mem hp fun _ => hχ _

def pm (m : ℕ) : Multiplicative (Fin 1 → ℤ_[p]) →ₜ* Multiplicative ℤ_[p] :=
  ⟨(powMonoidHom m).comp (IsFiniteZpModule.coord (p := p) (0 : Fin 1)).toMonoidHom, IsFiniteZpModule.continuous (p := p) _⟩

include hinf in
theorem measure_identity_principle_one_variable {C : Type} [CommRing C] [PComplete p C] (ε : C →+* B) (ν : Iwasawa C (Multiplicative (Fin 1 → ℤ_[p])))
    (h : ∀ m : ℕ, eval ε J (χ.comp (pm m).toMonoidHom) (adicCont_comp J hp χ hχ _) ν = 0) :
    mapCoeff _ ε ν = 0 := by
  have := PComplete.of_mem J hp
  set z : B := (χ (.ofAdd 1) : B) with hz
  have hz1 : z - 1 ∈ J := hχ _
  have hzm : ∀ m : ℕ, z ^ m - 1 ∈ J := fun m => by
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow z 1 m
    rw [one_pow] at hc
    rw [hc]; exact J.mul_mem_right c hz1
  have hinj : Function.Injective fun m : ℕ => z ^ m - 1 := by
    have hu : IsUnit z := (χ (.ofAdd 1)).isUnit
    intro a b hab
    simp only [sub_left_inj] at hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have : z ^ a * (z ^ (b - a) - 1) = 0 := by
        rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, hab, sub_self]
      exact hinf (b - a) (by omega) (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (hu.pow a).ne_zero))
    · have : z ^ b * (z ^ (a - b) - 1) = 0 := by
        rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, hab, sub_self]
      exact hinf (a - b) (by omega) (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (hu.pow b).ne_zero))
  choose F hF using fun m : ℕ => Adic.exists_eval (A := B) J (fun _ : Fin 1 => z ^ m - 1) (fun _ => hzm m)
  let e₁ := ContinuousMulEquiv.refl (Multiplicative (Fin 1 → ℤ_[p]))
  have key : ∀ m : ℕ, eval ε J (χ.comp (pm m).toMonoidHom) (adicCont_comp J hp χ hχ _) =
      (F m).toRingHom.comp ((MvPowerSeries.map ε).comp (coords C e₁).toAlgHom.toRingHom) := by
    intro m
    refine ringHom_ext_basis e₁ J (fun i => ?_) (fun a => ?_) (fun i => ?_)
    · rw [eval_of]; exact hχ _
    · rw [eval_algebraMap]
      simp only [RingHom.comp_apply, AlgEquiv.toAlgHom_toRingHom, RingHom.coe_coe, AlgEquiv.commutes,
        MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, MvPowerSeries.map_C, AlgHom.toRingHom_eq_coe]
      exact (algHom_C (F m) (ε a)).symm
    · fin_cases i
      rw [eval_of]
      simp only [RingHom.comp_apply, AlgEquiv.toAlgHom_toRingHom, RingHom.coe_coe, AlgHom.toRingHom_eq_coe]
      rw [coords_of_basis]
      simp only [map_add, map_one, MvPowerSeries.map_X, hF]
      have hc : (IsFiniteZpModule.coord (p := p) (0 : Fin 1)) (Multiplicative.ofAdd (Pi.single 0 1)) = Multiplicative.ofAdd 1 := by
        show Multiplicative.ofAdd ((Pi.single (M := fun _ : Fin 1 => ℤ_[p]) (0 : Fin 1) (1 : ℤ_[p])) 0) = _
        simp
      change ((χ ((IsFiniteZpModule.coord (p := p) (0 : Fin 1) (Multiplicative.ofAdd (Pi.single 0 1))) ^ m) : Bˣ) : B) = _
      rw [hc, map_pow, Units.val_pow_eq_pow_val, ← hz]; ring
  have hΨ : MvPowerSeries.map ε (coords C e₁ ν) = 0 :=
    eq_zero_of_ev J (fun m => z ^ m - 1) hzm hinj F (fun m => hF m 0) fun m =>
      by rw [← h m]; simpa using (congrArg (fun φ : Iwasawa C _ →+* B => φ ν) (key m)).symm
  rw [← coords_mapCoeff (p := p) e₁ ε ν] at hΨ
  exact (coords B e₁).injective (hΨ.trans (map_zero _).symm)

omit [IsDomain B] in
theorem eval_prod {A G H : Type} [CommRing A] [PComplete p A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
    [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] (ε : A →+* B) (ψ₁ : G →ₜ* Multiplicative ℤ_[p])
    (ψ₂ : H →ₜ* Multiplicative ℤ_[p]) (x : Iwasawa A (G × H)) :
    eval (eval ε J (χ.comp ψ₁.toMonoidHom) (adicCont_comp J hp χ hχ ψ₁)) J (χ.comp ψ₂.toMonoidHom)
        (adicCont_comp J hp χ hχ ψ₂) (prodEquiv A G H x) =
      eval ε J (χ.comp (ψ₁.comp (ContinuousMonoidHom.fst G H) * ψ₂.comp (ContinuousMonoidHom.snd G H)).toMonoidHom)
        (adicCont_comp J hp χ hχ _) x := by
  have := PComplete.of_mem J hp
  have e : (eval (eval ε J (χ.comp ψ₁.toMonoidHom) (adicCont_comp J hp χ hχ ψ₁)) J (χ.comp ψ₂.toMonoidHom)
        (adicCont_comp J hp χ hχ ψ₂)).comp (prodEquiv A G H : Iwasawa A (G × H) →+* Iwasawa (Iwasawa A G) H) =
      eval ε J (χ.comp (ψ₁.comp (ContinuousMonoidHom.fst G H) * ψ₂.comp (ContinuousMonoidHom.snd G H)).toMonoidHom)
        (adicCont_comp J hp χ hχ _) := by
    refine ringHom_ext' J hp (fun g => ?_) (fun a => ?_) (fun g => ?_)
    · simp only [RingHom.comp_apply, RingHom.coe_coe, prodEquiv_of, map_mul, eval_algebraMap, eval_of]
      have h1 := hχ (ψ₁ g.1 * ψ₂ g.2)
      simpa [map_mul] using h1
    · simp only [RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.commutes, eval_algebraMap]
      rw [IsScalarTower.algebraMap_apply A (Iwasawa A G) (Iwasawa (Iwasawa A G) H), eval_algebraMap, eval_algebraMap]
    · simp only [RingHom.comp_apply, RingHom.coe_coe, prodEquiv_of, map_mul, eval_algebraMap, eval_of]
      simp [map_mul]
  exact congrArg (fun φ : Iwasawa A (G × H) →+* B => φ x) e

omit [IsDomain B] hp hχ in
theorem eval_congr {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] (ε : A →+* B) {χ₁ χ₂ : G →* Bˣ}
    (e : χ₁ = χ₂) (h₁ : AdicCont J χ₁) (h₂ : AdicCont J χ₂) (x : Iwasawa A G) : eval ε J χ₁ h₁ x = eval ε J χ₂ h₂ x := by
  subst e; rfl

include hinf in
theorem mapCoeff_eq_zero_of_eval_characters_pi (n : ℕ) : ∀ {A : Type} [CommRing A] [PComplete p A] (ε : A →+* B)
    (μ : Iwasawa A (Multiplicative (Fin n → ℤ_[p]))),
    (∀ ψ : Multiplicative (Fin n → ℤ_[p]) →ₜ* Multiplicative ℤ_[p],
      eval ε J (χ.comp ψ.toMonoidHom) (adicCont_comp J hp χ hχ ψ) μ = 0) → mapCoeff _ ε μ = 0 := by
  have := PComplete.of_mem J hp
  induction n with
  | zero =>
    intro A _ _ ε μ h
    have e : eval ε J (χ.comp (1 : Multiplicative (Fin 0 → ℤ_[p]) →ₜ* Multiplicative ℤ_[p]).toMonoidHom)
        (adicCont_comp J hp χ hχ 1) = ε.comp (aug A _).toRingHom := by
      refine ringHom_ext' J hp (fun g => ?_) (fun a => ?_) (fun g => ?_)
      · rw [eval_of]; exact hχ _
      · simp
      · rw [Subsingleton.elim g 1]; simp
    have h0 : ε (aug A _ μ) = 0 := by
      have := h 1
      rw [e] at this; simpa using this
    let e₀ := ContinuousMulEquiv.refl (Multiplicative (Fin 0 → ℤ_[p]))
    apply (coords B e₀).injective
    rw [map_zero]
    ext d
    rw [Subsingleton.elim d 0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_coords, aug_mapCoeff, h0]
    simp
  | succ n ih =>
    intro A _ _ ε μ h
    let e := split (p := p) n
    let e₁ := ContinuousMulEquiv.refl (Multiplicative (Fin 1 → ℤ_[p]))
    let eh : Multiplicative (Fin (n + 1) → ℤ_[p]) →ₜ* Multiplicative (Fin n → ℤ_[p]) × Multiplicative (Fin 1 → ℤ_[p]) := e
    let eh' : Multiplicative (Fin n → ℤ_[p]) × Multiplicative (Fin 1 → ℤ_[p]) →ₜ* Multiplicative (Fin (n + 1) → ℤ_[p]) := e.symm
    set μ' := push A eh μ with hμ'
    set ν := prodEquiv A _ _ μ' with hν
    have step : ∀ ψ' : Multiplicative (Fin n → ℤ_[p]) →ₜ* Multiplicative ℤ_[p],
        mapCoeff _ (eval ε J (χ.comp ψ'.toMonoidHom) (adicCont_comp J hp χ hχ ψ')) ν = 0 := by
      intro ψ'
      refine measure_identity_principle_one_variable J hp χ hχ hinf _ ν fun m => ?_
      rw [hν, eval_prod J hp χ hχ ε ψ' (pm m) μ', hμ', eval_push]
      have hh := h ((ψ'.comp (ContinuousMonoidHom.fst _ _) * (pm m).comp (ContinuousMonoidHom.snd _ _)).comp eh)
      refine Eq.trans ?_ hh
      exact eval_congr J ε (MonoidHom.ext fun _ => rfl) _ _ _
    have hcoef : ∀ d, mapCoeff _ ε (MvPowerSeries.coeff d (coords (Iwasawa A _) e₁ ν)) = 0 := by
      intro d
      refine ih ε _ fun ψ' => ?_
      have := congrArg (MvPowerSeries.coeff d) (congrArg (coords B e₁) (step ψ'))
      rw [coords_mapCoeff, map_zero, MvPowerSeries.coeff_map] at this
      simpa using this
    have h1 : mapCoeff _ (mapCoeff _ ε) ν = 0 := by
      apply (coords (Iwasawa B _) e₁).injective
      rw [coords_mapCoeff, map_zero]
      ext d
      rw [MvPowerSeries.coeff_map, hcoef]; simp
    have h2 : mapCoeff _ ε μ' = 0 := by
      apply (prodEquiv B _ _).injective
      rw [prodEquiv_mapCoeff, ← hν, h1, map_zero]
    have h3 : push B eh (mapCoeff _ ε μ) = 0 := by rw [push_mapCoeff, ← hμ', h2]
    have := congrArg (push B eh') h3
    rwa [push_symm_push, map_zero] at this

end IPW
end ArtinAllFieldsProofs.RetractionZeroLocus.DenseH
