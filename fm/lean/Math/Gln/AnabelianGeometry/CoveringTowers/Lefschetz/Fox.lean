import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Basic
import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Reidemeister
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Basic
import Gln.AnabelianGeometry.CoveringTowers.Surface.Quadratic
import Gln.AnabelianGeometry.CoveringTowers.Surface.Relator

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Lefschetz

open Function MonoidAlgebra

variable {p g : ℕ} [Fact p.Prime] {Δ D : Type} [Group Δ] [Group D] [TopologicalSpace D] {ψ : D →* Δ}

theorem cocycle_one (c : cocycles p ψ) : c.1 1 = 0 := by
  simpa [← one_def] using c.2.2 1 1

theorem cocycle_ext {ι : Type} {x : ι → D} (hx : TopologicallyGenerates (Set.range x))
    {c c' : cocycles p ψ} (h : ∀ i, c.1 (x i) = c'.1 (x i)) : c = c' := by
  have key (y) (hy : y ∈ Subgroup.closure (Set.range x)) : c.1 y = c'.1 y := by
    induction hy using Subgroup.closure_induction with
    | mem _ hy => obtain ⟨i, rfl⟩ := hy; exact h i
    | one => rw [cocycle_one, cocycle_one]
    | mul y z _ _ hy hz => rw [c.2.2, c'.2.2, hy, hz]
    | inv y _ hy =>
      have : c.1 (y⁻¹ * y) = c'.1 (y⁻¹ * y) := by simp [cocycle_one]
      rwa [c.2.2, c'.2.2, hy, add_left_inj] at this
  ext y δ
  exact congrFun ((c.2.1 δ).ext_on hx (c'.2.1 δ) fun y hy => by simp only [key y hy]) y

variable (hψ : IsOpen (ψ.ker : Set D))

include hψ in
theorem isOpen_ker_of_comp (R : Type) [Ring R] [Nontrivial R] :
    IsOpen (((of R Δ).comp ψ).ker : Set D) := by
  convert hψ using 2
  exact Subgroup.ext fun _ => map_eq_one_iff (of R Δ) of_injective

variable (p) in
def toGroupRing : Iwasawa p D →ₐ[ℤ_[p]] (PadicAlgCl p)[Δ] :=
  Iwasawa.eval p _ (isOpen_ker_of_comp hψ _)

@[simp]
theorem toGroupRing_of (x : D) : toGroupRing p hψ (Iwasawa.of p x) = single (ψ x) 1 :=
  Iwasawa.eval_of ..

theorem augmentation_toGroupRing (a : Iwasawa p D) :
    augmentation (toGroupRing p hψ a) = algebraMap _ _ (Iwasawa.augmentation p D a) :=
  (Iwasawa.algHom_eval ((augmentation (R := PadicAlgCl p) (Δ := Δ)).restrictScalars ℤ_[p])
    (isOpen_ker_of_comp hψ _) (χ' := 1) (by simp) (by simp) a).trans
    (Iwasawa.eval_trivial _ a)

theorem exists_coeff_toGroupRing (a : Iwasawa p D) :
    ∃ b : Δ → ℤ_[p], ∀ δ, (toGroupRing p hψ a).coeff δ = algebraMap _ _ (b δ) := by
  rw [toGroupRing, ← Iwasawa.algHom_eval (mapAlgHom Δ (Algebra.ofId ℤ_[p] (PadicAlgCl p)))
    (isOpen_ker_of_comp hψ _) _ (by simp)]
  exact ⟨_, fun δ => coeff_mapAlgHom ..⟩

variable [IsTopologicalGroup D] [CompactSpace D]

theorem continuous_coeff_toGroupRing_mul (m : (PadicAlgCl p)[Δ]) (δ : Δ) :
    Continuous fun a => (toGroupRing p hψ a * m).coeff δ := by
  have : Finite (D ⧸ ψ.ker) := Subgroup.quotient_finite_of_isOpen _ hψ
  let N : OpenNormalSubgroup D := ⟨⟨ψ.ker, hψ⟩, ψ.normal_ker⟩
  have := Fintype.ofFinite (D ⧸ N.toSubgroup)
  simp only [toGroupRing, Iwasawa.eval_eq_sum _ (isOpen_ker_of_comp hψ (PadicAlgCl p)) N
    fun x (hx : ψ x = 1) => by simp [hx, one_def], Finset.sum_mul, smul_mul_assoc, coeff_sum,
    Finsupp.finsetSum_apply, coeff_smul_apply]
  refine continuous_finsetSum _ fun x _ => ?_
  simp only [← algebraMap_smul (R := ℤ_[p]) ℚ_[p]]
  exact (continuous_subtype_val.comp (Iwasawa.continuous_coeff N x)).smul continuous_const

def foxCocycle {ι : Type} [Fintype ι] [DecidableEq ι] (π : FreeProP p ι →ₜ* D)
    (v : ι → (PadicAlgCl p)[Δ]) : cocycles p (ψ.comp π.toMonoidHom) :=
  ⟨fun u => ∑ i, toGroupRing p hψ (fox π u i) * v i, fun δ => by
    simp only [coeff_sum, Finsupp.finsetSum_apply]
    exact continuous_finsetSum _ fun i _ => (continuous_coeff_toGroupRing_mul hψ _ δ).comp
      ((continuous_apply i).comp (continuous_fox π)),
    fun u u' => by simp [fox_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]⟩

theorem foxCocycle_gen {ι : Type} [Fintype ι] [DecidableEq ι] (π : FreeProP p ι →ₜ* D)
    (v : ι → (PadicAlgCl p)[Δ]) (i : ι) : (foxCocycle hψ π v).1 (FreeProP.gen p i) = v i := by
  simp [foxCocycle, Pi.single_apply, apply_ite]

variable {E : Type} [Group E] [TopologicalSpace E] {P N : Subgroup E} {φ : P →* Δ}
  {θ : FreeProP p (Fin g ⊕ Fin g) →ₜ* P} {π : FreeProP p (Fin g ⊕ Fin g) →ₜ* D}

theorem cocycle_eq_sum_fox (hφ : ∀ u, φ (θ u) = ψ (π u)) (c : cocycles p φ)
    (u : FreeProP p (Fin g ⊕ Fin g)) :
    c.1 (θ u) = ∑ i, toGroupRing p hψ (fox π u i) * c.1 (θ (FreeProP.gen p i)) :=
  have : (⟨fun u => c.1 (θ u), fun δ => (c.2.1 δ).comp θ.continuous, by simp [c.2.2, hφ]⟩ :
      cocycles p (ψ.comp π.toMonoidHom)) = foxCocycle hψ π fun i => c.1 (θ (FreeProP.gen p i)) :=
    cocycle_ext (FreeProP.topologicallyGenerates p _) fun i => by rw [foxCocycle_gen]
  congr(($this).1 u)

variable (θ π) in
structure IsFoxPresentation : Prop where
  surjective : Surjective θ
  surjective_base : Surjective π
  map_relator : θ (relator p g) = 1
  exists_fox_eq : ∀ u, θ u = 1 → ∃ a : Iwasawa p D, fox π u = a • fox π (relator p g)

namespace IsFoxPresentation

variable [TotallyDisconnectedSpace D] [T2Space E] (h : IsFoxPresentation θ π) (hN : IsDeckGroup N φ)
  (hφ : ∀ u, φ (θ u) = ψ (π u))
include h hψ hN hφ

theorem isFoxRow :
    IsFoxRow φ (fun i => θ (FreeProP.gen p i)) fun i => toGroupRing p hψ (fox π (relator p g) i) where
  injective _ _ hc :=
    cocycle_ext ((FreeProP.topologicallyGenerates p _).range_comp θ h.surjective) (congrFun hc)
  sum_eq_zero_iff v := by
    refine ⟨fun hv => ?_, ?_⟩
    · let c := foxCocycle hψ π v
      choose s hs using h.surjective
      have key (u) : c.1 (s (θ u)) = c.1 u := by
        obtain ⟨a, ha⟩ := h.exists_fox_eq (u⁻¹ * s (θ u)) (by simp [hs])
        have : c.1 (u⁻¹ * s (θ u)) = 0 := by
          simp [-Fintype.sum_sum_type, c, foxCocycle, ha, mul_assoc, ← Finset.mul_sum, hv]
        simpa [this] using c.2.2 u (u⁻¹ * s (θ u))
      refine ⟨⟨fun x => c.1 (s x), fun δ => ?_, h.surjective.forall₂.2 fun u u' => ?_⟩,
        funext fun i => (key _).trans (foxCocycle_gen ..)⟩
      · rw [(Profinite.isQuotientMap_of_surjective θ h.surjective).continuous_iff]
        simpa only [comp_def, key] using c.2.1 δ
      · simp only [← map_mul, key, hφ]
        exact c.2.2 u u'
    · rintro ⟨c, rfl⟩
      rw [← cocycle_eq_sum_fox hψ hφ, h.map_relator, cocycle_one]
  augmentation_eq_zero_iff m := by
    refine ⟨fun hm => ?_, ?_⟩
    · suffices ∃ v : _ → (PadicAlgCl p)[Δ],
          ∑ i, toGroupRing p hψ (fox π (relator p g) i) * v i = m - augmentation m • 1 by
        simpa only [hm, zero_smul, sub_zero] using this
      clear hm
      induction m using induction_on with
      | of δ =>
        obtain ⟨u, rfl⟩ := hN.surjective.comp h.surjective δ
        obtain ⟨b, hb⟩ := exists_sum_fox_relator_mul h.surjective_base (Iwasawa.of_sub_one_mem (π u))
        exact ⟨fun i => toGroupRing p hψ (b i), by simpa [hφ] using congr(toGroupRing p hψ $hb)⟩
      | add m m' hm hm' =>
        obtain ⟨⟨v, hv⟩, v', hv'⟩ := And.intro hm hm'
        exact ⟨v + v', by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv, hv', map_add,
          add_smul, add_sub_add_comm]⟩
      | smul a m hm =>
        obtain ⟨v, hv⟩ := hm
        exact ⟨a • v, by simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, hv, map_smul,
          smul_sub, smul_assoc]⟩
    · rintro ⟨v, rfl⟩
      simp [augmentation_toGroupRing, augmentation_fox, exponents_relator]

variable [IsTopologicalGroup E] [Finite Δ] [P.Normal] [N.Normal]

open Classical in
theorem homologyTrace_deck (z : P) :
    homologyTrace p N z = 2 + if z.1 ∈ N then (2 * g - 2 : PadicAlgCl p) * Nat.card Δ else 0 := by
  have := Fintype.ofFinite Δ
  have key := lefschetz_formula hN (h.isFoxRow hψ hN hφ) 1 (.refl _) (by simp) 1
    (fun c i => by simp [-Fintype.sum_sum_type, Matrix.one_apply]) 1
    (fun j => by simp [-Fintype.sum_sum_type, Matrix.one_apply]) z
  rw [mul_one, map_one, Matrix.trace_one, one_def, natCast_def] at key
  simp only [coeff_add, coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, coeff_single,
    Finsupp.single_apply, MulEquiv.refl_apply, eq_comm (a := (1 : Δ)), conj_eq_one_iff, inv_eq_one, hN.eq_one_iff,
    Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at key
  rw [Nat.card_eq_fintype_card]
  split_ifs at key ⊢ <;> push_cast at key <;> linear_combination -key

theorem exists_homologyTrace_eq (e : E) (σ : Δ ≃* Δ) (hσ : ∀ y, φ (MulAut.conjNormal e y) = σ (φ y))
    {α : FreeProP p (Fin g ⊕ Fin g) →ₜ* FreeProP p (Fin g ⊕ Fin g)}
    (hα : ∀ u, θ (α u) = MulAut.conjNormal e (θ u)) {a : Iwasawa p D}
    (ha : fox π (α (relator p g)) = a • fox π (relator p g)) (C : Subgroup Δ) (hC : ∀ c ∈ C, σ c = c) :
    ∃ b, homologyTrace p N e = algebraMap ℤ_[p] _ (1 + Iwasawa.augmentation p D a + Nat.card C * b) := by
  have := Fintype.ofFinite Δ
  have hfox (u i) : domCongr (PadicAlgCl p) _ σ (toGroupRing p hψ (fox π u i)) =
      toGroupRing p hψ (fox (π.comp α) u i) := by
    simp only [fox, toGroupRing, Iwasawa.eval_map]
    refine Iwasawa.algHom_eval (domCongr ℤ_[p] (PadicAlgCl p) σ).toAlgHom _ _ (fun u => ?_) _
    simp [← hφ, hα, hσ]
  have key := lefschetz_formula hN (h.isFoxRow hψ hN hφ) e σ hσ
    ((Fox.jacobian π α).map (toGroupRing p hψ))
    (fun c i => by rw [← hα]; exact cocycle_eq_sum_fox hψ hφ c _) (toGroupRing p hψ a)
    (fun j => by
      simpa [hfox, fox_apply π α, Matrix.vecMul, dotProduct] using congr(toGroupRing p hψ ($ha j))) 1
  obtain ⟨t, ht⟩ := exists_coeff_toGroupRing hψ (1 - (Fox.jacobian π α).trace + a)
  obtain ⟨b, hb⟩ := card_dvd_sum_twistedConj σ C hC t
  rw [map_add, map_sub, map_one, AddMonoidHom.map_trace] at ht
  simp only [ht, map_one, inv_one, mul_one, ← map_sum, hb, augmentation_toGroupRing,
    OneMemClass.coe_one, one_mul] at key
  refine ⟨-b, ?_⟩
  rw [mul_neg, map_add, map_add, map_neg, map_one]
  linear_combination -key

end IsFoxPresentation

end MainClauses.AnabelianReciprocity.Tower.Lefschetz
