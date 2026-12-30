import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.RiemannInequality

namespace PadicSections
namespace V

open B

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

omit [IsAlgClosed k] in
theorem surjective_of_finrank_ker_add_card_le {U ι : Type} [AddCommGroup U] [Module k U] [FiniteDimensional k U] [Fintype ι]
    (Φ : U →ₗ[k] (ι → k)) (a : ℕ) (hk : Module.finrank k (LinearMap.ker Φ) ≤ a)
    (hU : a + Fintype.card ι ≤ Module.finrank k U) : Function.Surjective Φ := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hle := Submodule.finrank_le (LinearMap.range Φ)
  rw [Module.finrank_fintype_fun_eq_card] at hle ⊢
  omega

theorem deg_sum_single_const_eq_mul_card (hB : CurveBasicProperties.{0}) (hF : IsFunField k F) (Z : Finset (HPlace k F)) (N : ℤ) :
    HDiv.deg (∑ V ∈ Z, Finsupp.single V N) = N * Z.card := by
  have h := map_sum (degHom k F) (fun V => Finsupp.single V N) Z
  change HDiv.deg _ = ∑ V ∈ Z, HDiv.deg (Finsupp.single V N) at h
  rw [h]
  simp only [CPMove_deg_single, (hB k F hF).2.2.2.2.2.1, Nat.cast_one, mul_one, Finset.sum_const,
    nsmul_eq_mul]
  ring

omit [IsAlgClosed k] in
open Classical in
theorem sum_single_apply_place (Z : Finset (HPlace k F)) (c : HPlace k F → ℤ) (V : HPlace k F) :
    (∑ W ∈ Z, Finsupp.single W (c W)) V = if V ∈ Z then c V else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

omit [IsAlgClosed k] in
theorem valuation_pow_mul_eq_zpow_mul {V : HPlace k F} {x t : F} {e : ℤ} (hx : V.1.valuation x = V.1.valuation t ^ e)
    (s : ℕ) (f : F) : V.1.valuation (x ^ s * f) = V.1.valuation t ^ ((s : ℤ) * e) * V.1.valuation f := by
  rw [map_mul, map_pow, hx, ← zpow_natCast, ← zpow_mul, mul_comm e]

open Classical in
theorem exists_regular_with_prescribed_coeff (hB : CurveBasicProperties.{0}) (hE : LaurentExpansionExists) (hF : IsFunField k F) (x : F)
    (Dx : HDiv k F) (hDx : IsDivOf k F x Dx) (Z : Finset (HPlace k F)) (hZ : ∀ V ∈ Z, 0 < Dx V)
    (t : HPlace k F → F) (φ : HPlace k F → (F →ₐ[k] LaurentSeries k))
    (hφ : ∀ V ∈ Z, IsLaurentExpansionAt V (t V) (φ V)) (N : ℕ) (w : HPlace k F → ℕ → k) :
    ∃ θ : F, ∀ V ∈ Z, V.1.valuation θ ≤ 1 ∧ ∀ j < N, (φ V θ).coeff (j : ℤ) = w V j := by
  obtain ⟨g, D0, hg, hriem⟩ := riemann_finrank_eq_deg_add_one_sub_genus hB hE hF
  set S : ℕ := ∑ V ∈ Z, (D0 V).toNat with hS
  set s : ℕ := N + S with hs
  have hsV : ∀ V ∈ Z, (N : ℤ) + D0 V ≤ s * Dx V := by
    intro V hV
    have h1 : (D0 V).toNat ≤ S :=
      Finset.single_le_sum (f := fun W => (D0 W).toNat) (fun _ _ => Nat.zero_le _) hV
    have h2 : (s : ℤ) ≤ s * Dx V := by
      have := hZ V hV
      have h0 : (0 : ℤ) ≤ s := by positivity
      nlinarith
    have h3 : D0 V ≤ ((D0 V).toNat : ℤ) := Int.self_le_toNat _
    have h4 : (s : ℤ) = N + S := by rw [hs]; push_cast; ring
    have h1' : ((D0 V).toNat : ℤ) ≤ S := by exact_mod_cast h1
    omega
  set c : HPlace k F → ℤ := fun V => s * Dx V - D0 V with hc
  set D : HDiv k F := D0 + ∑ V ∈ Z, Finsupp.single V (c V) with hD
  set D' : HDiv k F := D - ∑ V ∈ Z, Finsupp.single V (N : ℤ) with hD'
  have hDV : ∀ V, D V = if V ∈ Z then s * Dx V else D0 V := by
    intro V
    rw [hD, Finsupp.add_apply, sum_single_apply_place]
    split_ifs <;> simp [hc]
  have hD'V : ∀ V, D' V = if V ∈ Z then s * Dx V - N else D0 V := by
    intro V
    have h := sum_single_apply_place Z (fun _ => (N : ℤ)) V
    rw [hD', Finsupp.sub_apply, h, hDV]
    split_ifs <;> simp
  have hD0D : D0 ≤ D := fun V => by
    rw [hDV]; split_ifs with h
    · have := hsV V h; omega
    · exact le_rfl
  have hD0D' : D0 ≤ D' := fun V => by
    rw [hD'V]; split_ifs with h
    · have := hsV V h; omega
    · exact le_rfl
  have hlD := hriem D hD0D
  have hlD' := hriem D' hD0D'
  have hdeg : HDiv.deg D - HDiv.deg D' = N * Z.card := by
    rw [hD', CPMove_deg_sub, deg_sum_single_const_eq_mul_card hB hF]; ring
  have : FiniteDimensional k (LSp D) := (hg.1 D).1
  have : FiniteDimensional k (LSp D') := (hg.1 D').1
  have hvx : ∀ V ∈ Z, V.1.valuation x = V.1.valuation (t V) ^ (Dx V) :=
    fun V hV => hDx V (t V) (hφ V hV).1
  have hreg : ∀ f : LSp D, ∀ V ∈ Z, V.1.valuation (x ^ s * f.1) ≤ 1 := by
    intro f V hV
    have h1 := (CPMove_mem D f.1).1 f.2 V (t V) (hφ V hV).1
    rw [hDV, if_pos hV] at h1
    rw [valuation_pow_mul_eq_zpow_mul (hvx V hV)]
    calc V.1.valuation (t V) ^ ((s : ℤ) * Dx V) * V.1.valuation f.1
        ≤ V.1.valuation (t V) ^ ((s : ℤ) * Dx V) * V.1.valuation (t V) ^ (-((s : ℤ) * Dx V)) := by
          gcongr
      _ = 1 := by rw [← zpow_add₀ (Voc_unif_ne_zero V (hφ V hV).1), add_neg_cancel, zpow_zero]
  let Φ : LSp D →ₗ[k] ({V // V ∈ Z} × Fin N → k) :=
    { toFun := fun f p => (φ p.1.1 (x ^ s * f.1)).coeff (p.2 : ℤ)
      map_add' := by
        intro a b; funext p
        simp only [Submodule.coe_add, mul_add, map_add, HahnSeries.coeff_add, Pi.add_apply]
      map_smul' := by
        intro a f; funext p
        simp only [Submodule.coe_smul, Algebra.smul_def, mul_left_comm (x ^ s), map_mul,
          AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, Pi.smul_apply]
        exact laurentSeries_coeff_algebraMap_mul a _ _ }
  have hΦ : ∀ f p, Φ f p = (φ p.1.1 (x ^ s * f.1)).coeff (p.2 : ℤ) := fun f p => rfl
  have hker : ∀ f : LSp D, Φ f = 0 → InL D' f.1 := by
    intro f hf V' t' ht'
    by_cases hV' : V' ∈ Z
    · rw [hD'V, if_pos hV', ← valuation_uniformizer_unique (hφ V' hV').1 ht']
      have hc : V'.1.valuation (x ^ s * f.1) ≤ V'.1.valuation (t V') ^ (N : ℤ) := by
        refine (valuation_le_zpow_iff_coeff_eq_zero (hφ V' hV') _ N).2 fun n hn => ?_
        by_cases hn0 : n < 0
        · exact ((hφ V' hV').2.2 _).1 (hreg f V' hV') n hn0
        · have := congrFun hf (⟨V', hV'⟩, ⟨n.toNat, by omega⟩)
          rw [hΦ] at this
          simp only [Pi.zero_apply] at this
          have hn' : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
          rw [hn'] at this
          exact this
      rw [valuation_pow_mul_eq_zpow_mul (hvx V' hV')] at hc
      have hne := Voc_unif_ne_zero V' (hφ V' hV').1
      calc V'.1.valuation f.1 = V'.1.valuation (t V') ^ (-((s : ℤ) * Dx V')) *
            (V'.1.valuation (t V') ^ ((s : ℤ) * Dx V') * V'.1.valuation f.1) := by
            rw [← mul_assoc, ← zpow_add₀ hne, neg_add_cancel, zpow_zero, one_mul]
        _ ≤ V'.1.valuation (t V') ^ (-((s : ℤ) * Dx V')) * V'.1.valuation (t V') ^ (N : ℤ) := by
            gcongr
        _ = V'.1.valuation (t V') ^ (-((s : ℤ) * Dx V' - N)) := by
            rw [← zpow_add₀ hne]; congr 1; ring
    · rw [hD'V, if_neg hV']
      have := (CPMove_mem D f.1).1 f.2 V' t' ht'
      rwa [hDV, if_neg hV'] at this
  have hle : (LinearMap.ker Φ).map (LSp D).subtype ≤ LSp D' := by
    rintro _ ⟨f, hf, rfl⟩
    exact (CPMove_mem D' _).2 (hker f hf)
  have hk : Module.finrank k (LinearMap.ker Φ) ≤ Module.finrank k (LSp D') := by
    rw [← Submodule.finrank_map_subtype_eq]
    exact Submodule.finrank_mono hle
  have hcard : Fintype.card ({V // V ∈ Z} × Fin N) = Z.card * N := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  have hU : Module.finrank k (LSp D') + Fintype.card ({V // V ∈ Z} × Fin N) ≤
      Module.finrank k (LSp D) := by
    rw [hcard]
    have : ((Module.finrank k (LSp D') + Z.card * N : ℕ) : ℤ) ≤ Module.finrank k (LSp D) := by
      push_cast; linarith
    exact_mod_cast this
  obtain ⟨f, hf⟩ := surjective_of_finrank_ker_add_card_le Φ _ hk hU (fun p => w p.1.1 p.2)
  refine ⟨x ^ s * f.1, fun V hV => ⟨hreg f V hV, fun j hj => ?_⟩⟩
  have := congrFun hf (⟨V, hV⟩, ⟨j, hj⟩)
  rw [hΦ] at this
  exact this

end V
end PadicSections
