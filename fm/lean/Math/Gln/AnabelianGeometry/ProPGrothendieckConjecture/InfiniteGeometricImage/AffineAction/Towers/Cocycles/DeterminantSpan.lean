import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Cocycles.VanishingDescent

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function Filter
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] {V : ℕ → Subgroup O} {s : MulAut O} {k : ℕ} (Γ : FloorPairingModule p O V s k) {n : ℕ} {σ : Fin n → Γ.M}
  {G : Matrix (Fin n) (Fin n) ℤ_[p]} (hG : ∀ a b i x, Γ.I i (Γ.ρ x ((Γ.D ^ k) (σ a))) (σ b) = if x ∈ V i then G a b else 0)
include hG
theorem det_pow_smul_mem_closure_translateSpan (nm : ∀ i, (V i).Normal) (fin : ∀ i, Finite (O ⧸ V i)) (xs : ∀ i m, (∀ w ∈ translateSpan₂ Γ σ, Γ.I i m w = 0) → Γ.I i m = 0) (m' : Γ.M) :
    G.det ^ (k + 1) • m' ∈ closure (translateSpan₂ Γ σ : Set Γ.M) := by
  have st : ∀ i, ∃ w ∈ translateSpan₂ Γ σ, Γ.I i (G.det ^ (k + 1) • m' - w) = 0 := fun i => by
    have := nm i
    let _ := Fintype.ofFinite (O ⧸ V i)
    obtain ⟨f, hf, h⟩ := det_pow_smul_eq_rankOneMap_on_translateSpan Γ hG (fun v hv => quotientAction_eq_one_of_mem (p := p) hv) (cosetPairingMap Γ i m') (cosetPairingMap_rho Γ i m')
    obtain ⟨w', hw', e⟩ := exists_apply_one_eq_pairing_of_mem_rankOneMapSpan Γ (fun y w => rho_mem_translateSpan Γ σ y) hf
    refine ⟨w', hw', xs i _ fun w hw => ?_⟩
    have a := congrFun (h w hw) ((1 : O) : O ⧸ V i)
    obtain ⟨v, c⟩ := QuotientGroup.mk_out_eq_mul (V i) 1
    have b : Γ.I i (Γ.ρ (((1 : O) : O ⧸ V i).out) m') w = Γ.I i m' w := by
      rw [c]
      exact ((Γ.iv.2.1 m' w i 1).1 v v.2).trans (by simp)
    rw [e, Pi.smul_apply, smul_eq_mul] at a
    change _ * Γ.I i (Γ.ρ (((1 : O) : O ⧸ V i).out) m') w = _ at a
    rw [b] at a
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, a, sub_self]
  choose u hu hz using st
  obtain ⟨x, hx⟩ : ∃ x, ClusterPt x (map u atTop) := exists_clusterPt_of_compactSpace _
  have cl : ∀ C : Set Γ.M, IsClosed C → (∀ᶠ n in atTop, u n ∈ C) → x ∈ C := fun C hC h =>
    isClosed_iff_clusterPt.1 hC x (hx.mono (le_principal_iff.2 (mem_map.2 h)))
  have e : G.det ^ (k + 1) • m' = x := by
    rw [← sub_eq_zero]
    refine Γ.iv.2.2 _ fun j => LinearMap.ext fun m'' => ?_
    refine cl {w | Γ.I j (G.det ^ (k + 1) • m' - w) m'' = 0} (isClosed_eq ?_ continuous_const) ((eventually_ge_atTop j).mono fun n hn => ?_)
    · have : (fun w => Γ.I j (G.det ^ (k + 1) • m' - w) m'') = fun w => -Γ.I j m'' (G.det ^ (k + 1) • m' - w) := funext fun w => (Γ.iv.1 j 1 _ _).2.1
      rw [this]
      exact ((Γ.co.2.2.1 j m'').comp (continuous_const.sub continuous_id)).neg
    · change Γ.I j (G.det ^ (k + 1) • m' - u n) m'' = 0
      rw [pairing_eq_zero_of_le Γ hn (hz n), LinearMap.zero_apply]
  rw [e]
  exact cl _ isClosed_closure (Eventually.of_forall fun n => subset_closure (hu n))
omit hG
theorem determinantSpan_saturatedLogarithmImplications : FloorPairingModuleConclusion := by
  intro p _ O _ _ _ V s ch k r Γ h t _ fr xs
  obtain ⟨n, σ, G, g0, hG, N₀, n0, hon⟩ := fr
  have fin : ∀ i, Finite (O ⧸ V i) := fun i => Subgroup.quotient_finite_of_isOpen _ (ch.2.2.2.1 i).2
  have xs' := xs (translateSpan₂ Γ σ) (fun w hw => D_mem_translateSpan Γ σ hw) ⟨N₀, n0, fun y a b => by
    obtain ⟨w, hw, e⟩ := hon y a b
    exact ⟨w, Submodule.span_mono (show {w | ∃ y a, w = Γ.ρ y (σ a)} ⊆ {w | ∃ y j a, w = Γ.ρ y ((Γ.D ^ j) (σ a))} from fun w ⟨y, a, e⟩ => ⟨y, 0, a, by simpa using e⟩) hw, e⟩⟩
  have cl := det_pow_smul_mem_closure_translateSpan Γ hG (fun i => (ch.2.2.2.1 i).1) fin xs'
  generalize hN : G.det ^ (k + 1) = N at cl
  have N0 : N * N ≠ 0 := by rw [← hN]; exact mul_ne_zero (pow_ne_zero _ g0) (pow_ne_zero _ g0)
  refine ⟨(N * N).valuation, fun A _ _ _ _ _ α β i hc cβ hα hβ => ?_⟩
  let _ := Fintype.ofFinite (O ⧸ V i)
  obtain ⟨f, hf, e⟩ := det_pow_smul_eq_rankOneMap_on_translateSpan Γ hG hα β hβ
  rw [hN] at e
  have ec : ∀ w ∈ closure (translateSpan₂ Γ σ : Set Γ.M), β (N • w) = f w := fun w hw =>
    closure_minimal (t := {w | β (N • w) = f w}) (fun w hw => (map_smul β N w).trans (e w hw)) (isClosed_eq (cβ.comp (continuous_const_smul N)) (continuous_of_mem_rankOneMapSpan Γ hc hf)) hw
  obtain ⟨L, hL⟩ := exists_list_of_mem_rankOneMapSpan Γ (Submodule.smul_mem _ (((PadicInt.unitCoeff N0)⁻¹ : ℤ_[p]ˣ) * N : ℤ_[p]) hf)
  refine ⟨L, fun m => ?_⟩
  have a := ec _ (cl m)
  rw [map_smul, map_smul, map_smul, smul_smul] at a
  have b : ((p ^ (N * N).valuation : ℕ) : ℤ_[p]) = ((PadicInt.unitCoeff N0)⁻¹ : ℤ_[p]ˣ) * (N * N) := by
    have sp := PadicInt.unitCoeff_spec N0
    have c : ((PadicInt.unitCoeff N0)⁻¹ : ℤ_[p]ˣ) * ((PadicInt.unitCoeff N0 : ℤ_[p]) * (p : ℤ_[p]) ^ (N * N).valuation) = (p : ℤ_[p]) ^ (N * N).valuation := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [Nat.cast_pow, ← c, ← sp]
  rw [← hL, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℤ_[p], b, mul_smul, a, smul_smul]
end ProPGrothendieck.SO.A.B
