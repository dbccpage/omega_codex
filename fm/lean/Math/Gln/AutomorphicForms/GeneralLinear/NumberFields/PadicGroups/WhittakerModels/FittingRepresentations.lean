import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.RegularSpace

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Place v} {n m : ℕ} {ι : Type}

namespace Lim
variable {π π' : Irr v n} {A B : Space L n} {w : GLv v n → ℂ}

def functionalCoefficientMap (π : Adm v n) (Λ : Module.Dual ℂ π.V) : π.V →ₗ[ℂ] (GLv v n → ℂ) := LinearMap.pi fun g => Λ ∘ₗ π.ρ g
theorem coe_functionalCoefficientMap (π : Adm v n) (Λ : Module.Dual ℂ π.V) : ⇑(functionalCoefficientMap π Λ) = π.coef Λ := rfl
theorem coef_move (π : Adm v n) (Λ : Module.Dual ℂ π.V) (x y g) : π.coef Λ (π.ρ y x) g = π.coef Λ x (g * y) := by simp [Adm.coef]
theorem coef_comb (π : Adm v n) (Λ : Module.Dual ℂ π.V) (x ν) : π.coef Λ (comb π.ρ ν x) = act ν (π.coef Λ x) := funext fun g => by
  simp [Adm.coef, comb, act, Finsupp.sum]
theorem space_ext (h : A.W = B.W) : A = B := by cases A; cases B; congr
theorem model_ext {M M' : Model t L n} (h : M.W = M'.W) (h' : M.φ = M'.φ) : M = M' := by
  cases M; cases M'; congr; exact space_ext h
theorem right_mem (h : w ∈ A.W) (y : GLv v n) : (fun g => w (g * y)) ∈ A.W := by
  simpa [funext (Pairs.act_single y 1 w)] using A.move w h (Finsupp.single y 1)
theorem exists_level (h : w ∈ A.W) : ∃ e : Level v, IsCongruenceRightInvariant v e.1 w := by
  obtain ⟨s, s0, hs⟩ := (A.whittaker w h).1.2
  obtain ⟨e, a, b, c, -⟩ := Pairs.exists_small s0 s0
  exact ⟨⟨e, a, b⟩, Pairs.smoothOfLevel_mono hs c⟩
theorem regular {S : ∀ n, Set (Model t L n)} (h : Coherent S) {M : Model t L n} (hM : M ∈ S n) : M.toSpace.Regular :=
  have ⟨β, w, a, _, e⟩ := h n n le_rfl M hM M hM; ⟨β, w, a, e⟩

theorem tempered (hA : A.Regular) (h : π.Fits A) : π.Tempered := have ⟨Λ, b⟩ := h; ((s_regular L n A hA).2 π Λ b).1
theorem whittaker {Λ} (b : Set.BijOn (π.coef Λ) Set.univ A.W) : Λ ≠ 0 ∧ π.Whittaker L Λ := by
  refine ⟨fun e => A.ne ((Submodule.eq_bot_iff _).2 fun w hw => ?_), fun u x hu => ?_⟩
  · obtain ⟨x, -, rfl⟩ := b.surjOn hw
    rw [e]; rfl
  · simpa [Adm.coef] using (A.whittaker _ (b.mapsTo (Set.mem_univ x))).1.1 u 1 hu

theorem eq_of_le (hA : A.Regular) {N : Submodule ℂ (GLv v n → ℂ)} (le : N ≤ A.W) (ne : N ≠ ⊥) (mv : ∀ w ∈ N, ∀ y, (fun g => w (g * y)) ∈ N) : N = A.W := by
  obtain ⟨π, Λ, b⟩ := (s_regular L n A hA).1
  have := π.irr
  let P : Subrepresentation π.ρ := ⟨N.comap (functionalCoefficientMap π.toAdm Λ), fun y x hx => by
    have := mv _ hx y
    rwa [coe_functionalCoefficientMap, ← funext (coef_move π.toAdm Λ x y)] at this⟩
  rcases eq_bot_or_eq_top P with e | e
  · refine (ne ((Submodule.eq_bot_iff _).2 fun w hw => ?_)).elim
    obtain ⟨x, -, rfl⟩ := b.surjOn (le hw)
    have : x ∈ P := hw
    rw [e] at this
    rw [show x = 0 from this]; exact map_zero (functionalCoefficientMap π.toAdm Λ)
  · refine le.antisymm fun w hw => ?_
    obtain ⟨x, -, rfl⟩ := b.surjOn hw
    show x ∈ P
    rw [e]; trivial
theorem space_eq_of_le (hA : A.Regular) (le : B.W ≤ A.W) : B = A := space_ext (eq_of_le hA le B.ne fun _ => right_mem)

theorem fits_of_map (hA : A.Regular) (f : π.V →ₗ[ℂ] (GLv v n → ℂ)) (ne : f ≠ 0) (mem : ∀ x, f x ∈ A.W) (mv : ∀ x y g, f (π.ρ y x) g = f x (g * y)) : π.Fits A := by
  have := π.irr
  have e : π.coef (LinearMap.proj 1 ∘ₗ f) = f := by ext x g; simp [Adm.coef, mv]
  refine ⟨LinearMap.proj 1 ∘ₗ f, e ▸ ⟨fun x _ => mem x, (LinearMap.ker_eq_bot.1 ?_).injOn, fun w hw => ?_⟩⟩
  · let P : Subrepresentation π.ρ := ⟨LinearMap.ker f, fun y x hx => funext fun g => by rw [mv, LinearMap.mem_ker.1 hx]; rfl⟩
    exact (eq_bot_or_eq_top P).elim (congrArg Subrepresentation.toSubmodule) fun h => (ne (LinearMap.ker_eq_top.1 (congrArg Subrepresentation.toSubmodule h))).elim
  · rw [← eq_of_le hA (N := LinearMap.range f) (by rintro _ ⟨x, rfl⟩; exact mem x) (mt LinearMap.range_eq_bot.1 ne)
      (by rintro _ ⟨x, rfl⟩ y; exact ⟨_, funext (mv x y)⟩)] at hw
    exact hw.imp fun x hx => ⟨trivial, hx⟩

theorem model_eq (hA : A.Regular) (h : π.Fits A) : Pairs.whittakerModel π.ρ L.ψ = A.W := by
  obtain ⟨Λ, b⟩ := h
  refine Set.Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨Λ', x, h', rfl⟩
    obtain ⟨a, rfl⟩ := (((s_regular L n A hA).2 π Λ b).2.1 Λ').1 h'
    exact A.W.smul_mem a (b.mapsTo (Set.mem_univ x))
  · obtain ⟨x, -, rfl⟩ := b.surjOn hw
    exact ⟨Λ, x, (whittaker b).2, rfl⟩
theorem fits_unique (hA : A.Regular) (h : π.Fits A) (h' : π.Fits B) : B = A := space_eq_of_le hA fun w hw => by
  obtain ⟨Λ, b⟩ := h'
  obtain ⟨x, -, rfl⟩ := b.surjOn hw
  exact (model_eq hA h).subset ⟨Λ, x, (whittaker b).2, rfl⟩
theorem bijOn (hA : A.Regular) (h : π.Fits A) {Λ} (hΛ : π.Whittaker L Λ) (ne : Λ ≠ 0) : Set.BijOn (π.coef Λ) Set.univ A.W := by
  obtain ⟨Λ₀, b⟩ := h
  obtain ⟨a, rfl⟩ := (((s_regular L n A hA).2 π Λ₀ b).2.1 Λ).1 hΛ
  have e : π.coef (a • Λ₀) = π.coef Λ₀ ∘ (a • ·) := by ext x g; simp [Adm.coef]
  exact e ▸ b.comp (Set.bijOn_univ.2 (MulAction.bijective (Units.mk0 a (left_ne_zero_of_smul ne))))

theorem fits_twist {χ : (kv v)ˣ → ℂ} (h : π.Fits A) (tw : π.Twist π' χ) (hB : ↑B.W = Pairs.twist χ '' (A.W : Set (GLv v n → ℂ))) : π'.Fits B := by
  obtain ⟨Λ, b⟩ := h
  obtain ⟨e, he⟩ := tw
  have k x : π'.coef (Λ ∘ₗ e.symm) (e x) = Pairs.twist χ (π.coef Λ x) := by ext g; simp [Adm.coef, Pairs.twist, he, mul_comm]
  refine ⟨Λ ∘ₗ e.symm, fun x _ => ?_, ((injective_iff_map_eq_zero (functionalCoefficientMap π'.toAdm (Λ ∘ₗ e.symm))).2 fun x hx => ?_).injOn, fun w hw => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    exact hB ▸ k x ▸ Set.mem_image_of_mem _ (b.mapsTo trivial)
  · obtain ⟨x, rfl⟩ := e.surjective x
    by_contra ne
    refine ne (e.map_eq_zero_iff.2 (b.injOn trivial trivial (funext fun g => ?_)))
    have z := congrFun ((k x).symm.trans hx) g
    refine ((mul_eq_zero.1 z).resolve_right fun z => ne ?_).trans (by simp [Adm.coef])
    simpa [z] using congrArg (π'.ρ g⁻¹) (he g x)
  · obtain ⟨_, hw', rfl⟩ := hB.subset hw
    obtain ⟨x, -, rfl⟩ := b.surjOn hw'
    exact ⟨e x, trivial, k x⟩
theorem twist_of_fits (χ : (kv v)ˣ →* ℂ) (h : π.Fits A) (h' : π'.Fits B) (hB : ↑B.W = Pairs.twist χ '' (A.W : Set (GLv v n → ℂ))) : π.Twist π' χ := by
  obtain ⟨Λ, b⟩ := h
  obtain ⟨Λ', b'⟩ := h'
  let f : π.V →ₗ[ℂ] (GLv v n → ℂ) := LinearMap.mulRight ℂ (fun g => χ (GeneralLinearGroup.det g)) ∘ₗ functionalCoefficientMap π.toAdm Λ
  have i : Function.Injective f := fun x y e => b.injOn trivial trivial (funext fun g => mul_right_cancel₀ ((Group.isUnit _).map χ).ne_zero (congrFun e g))
  have i' : Function.Injective (functionalCoefficientMap π'.toAdm Λ') := Set.injOn_univ.1 b'.injOn
  have r : LinearMap.range f = LinearMap.range (functionalCoefficientMap π'.toAdm Λ') := SetLike.coe_injective <| by
    rw [LinearMap.coe_range, LinearMap.coe_range, ← Set.image_univ, ← Set.image_univ, coe_functionalCoefficientMap, b'.image_eq, hB, ← b.image_eq, Set.image_image]; rfl
  let e := (LinearEquiv.ofInjective f i).trans ((LinearEquiv.ofEq _ _ r).trans (LinearEquiv.ofInjective _ i').symm)
  have k x : functionalCoefficientMap π'.toAdm Λ' (e x) = f x := LinearEquiv.ofInjective_symm_apply (h := i') _ _
  refine ⟨e, fun y x => i' (funext fun g => ?_)⟩
  rw [map_smul, k, coe_functionalCoefficientMap, coef_move, ← coe_functionalCoefficientMap, k]
  simp [f, coe_functionalCoefficientMap, coef_move]; ring
theorem iso_iff_twist : π.Iso π' ↔ π.Twist π' 1 :=
  ⟨fun ⟨e⟩ => ⟨e.toLinearEquiv, fun g x => by simpa using (e.toIntertwiningMap.isIntertwining _ _ g x).symm⟩,
    fun ⟨e, h⟩ => ⟨.mk e fun g => LinearMap.ext fun x => by simpa using (h g x).symm⟩⟩
theorem twist_one : (A.W : Set (GLv v n → ℂ)) = Pairs.twist 1 '' A.W := by
  have : Pairs.twist (1 : (kv v)ˣ → ℂ) = (id : (GLv v n → ℂ) → _) := by ext; simp [Pairs.twist]
  rw [this, Set.image_id]
theorem fits_iso (h : π.Fits A) (i : π.Iso π') : π'.Fits A := fits_twist h (iso_iff_twist.1 i) twist_one
theorem iso_of_fits (h : π.Fits A) (h' : π'.Fits A) : π.Iso π' := iso_iff_twist.2 (twist_of_fits 1 h h' twist_one)

variable (v n) in
def signs : GLv v n := dg fun i => (-1) ^ i.val
def bar (w : GLv v n → ℂ) (g : GLv v n) : ℂ := conj (w (signs v n * g))
theorem signs_sq : signs v n * signs v n = 1 := by
  refine Units.ext ?_; simp [signs, dg, ← mul_pow]
theorem bar_bar (w : GLv v n → ℂ) : bar (bar w) = w := by ext g; simp [bar, ← mul_assoc, signs_sq]
theorem sup_signs (u : GLv v n) : sup 0 (signs v n * u * (signs v n)⁻¹) = -sup 0 u := by
  rw [inv_eq_of_mul_eq_one_right signs_sq]
  simp only [sup, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · simp only [Units.val_mul, signs, dg, mul_diagonal, diagonal_mul, ← h.2, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rcases neg_one_pow_eq_or (kv v) a.val with e | e <;> simp [pow_succ, e]
  · simp
theorem model_signs {ψ : AddChar (kv v) ℂ} (h : w ∈ Pairs.whittakerModel π.ρ ψ) : (fun g => w (signs v n * g)) ∈ Pairs.whittakerModel π.ρ ψ⁻¹ := by
  obtain ⟨Λ, x, h, rfl⟩ := h
  refine ⟨Λ ∘ₗ π.ρ (signs v n), x, fun u y hu => ?_, funext fun g => show π.coef _ _ _ = π.coef _ _ _ by simp [Adm.coef]⟩
  simpa [sup_signs, AddChar.inv_apply] using h (signs v n * u * (signs v n)⁻¹) (π.ρ (signs v n) y) (Pairs.unipotent_diag_conj hu _)
theorem model_inv (hA : A.Regular) (h : π.Fits A) (hB : ↑B.W = bar '' (A.W : Set (GLv v n → ℂ))) : Pairs.whittakerModel π.ρ L.ψ⁻¹ = {w | star w ∈ B.W} := by
  ext w
  rw [Set.mem_ofPred, ← SetLike.mem_coe, hB, ← model_eq hA h]
  refine ⟨fun hw => ⟨_, inv_inv L.ψ ▸ model_signs hw, funext fun g => by simp [bar, ← mul_assoc, signs_sq]⟩, fun ⟨w', hw, e⟩ => ?_⟩
  convert model_signs hw
  exact star_injective (congrFun e _).symm

end Lim

end GeneralLinearForms.LocalBijection
