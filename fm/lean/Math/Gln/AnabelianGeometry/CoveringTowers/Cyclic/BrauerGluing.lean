import Gln.AnabelianGeometry.CoveringTowers.Cyclic.BrauerLifting
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.BrauerSections

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Brauer

open Matrix

variable {S V O : Type} [CommRing S] [CommRing V] [IsDomain V] [Algebra S V] [Ring O] [Algebra S O]
  {n : ℕ} {tr : O →ₗ[S] S} {ρ : O →ₐ[S] Matrix (Fin n) (Fin n) V}

theorem IsSplitting.isSplitAt (hρ : IsSplitting tr ρ) {f : S} (hf : algebraMap S V f ≠ 0)
    (hg : f ∈ goldmanIdeal tr) {x y : Fin n → V} (h₀ : vecMulVec x y ≠ 0)
    (h : ∀ z, ∃ s, y ⬝ᵥ ρ z *ᵥ x = algebraMap S V s) : IsSplitAt tr (RingHom.ker (algebraMap S V)) := by
  obtain ⟨e, y', he, hy⟩ : ∃ e y', ρ e = vecMulVec x y' ∧ (ρ e).trace ≠ 0 := by
    obtain ⟨κ, _, z, z', hz⟩ := hρ.exists_goldman hg
    choose s hs using h
    have hz := (hz (vecMulVec x y)).2
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hz ▸ smul_ne_zero hf h₀)
    have he : ρ (∑ i, s (z' i) • z i) = algebraMap S V f • vecMulVec x y := by
      rw [← hz]
      simp [trace_vecMulVec_mul, hs]
    refine ⟨(∑ i, s (z' i) • z i) * z' i, (algebraMap S V f • y) ᵥ* ρ (z' i), ?_, ?_⟩
    · rw [map_mul, he, ← vecMulVec_smul, vecMulVec_mul]
    · rw [map_mul, he, smul_mul_assoc, trace_smul]
      exact mul_ne_zero hf (left_ne_zero_of_smul hi)
  refine ⟨f • e, by simp [hf, ← hρ.trace, hy], fun w => ?_⟩
  have hzero : ρ (e * w * e - tr (e * w) • e) = 0 := by
    rw [map_sub, map_smul, ← algebraMap_smul V, ← hρ.trace, map_mul, map_mul, he, trace_vecMulVec_mul,
      vecMulVec_mul x, vecMulVec_mul_vecMulVec, vecMulVec_smul, dotProduct_mulVec, sub_self]
  have : f • e * w * f • e - tr (f • e * w) • f • e = f • f • (e * w * e - tr (e * w) • e) := by
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
    module
  obtain ⟨κ, _, z, z', hz⟩ := hg
  rw [this]
  refine Submodule.smul_mem _ _ ?_
  rw [← (hz _).2]
  refine sum_mem fun i _ => Submodule.smul_mem_smul ?_ trivial
  rw [RingHom.mem_ker, ← hρ.trace, map_mul, hzero, mul_zero, trace_zero]

theorem isSplitAt_ker {ι : Type} [IsNoetherianRing S] [IsLocalRing V] {t : S}
    [IsPrecomplete (Ideal.span {t}) S] {f : ι → S} {w l : ι → Fin n → V}
    (hV : IsCompletion V t) (hf : IsCover V f) (hρ : IsSplitting tr ρ)
    (hg : ∀ α, f α ∈ goldmanIdeal tr) (hw : IsResidualFrame ρ f w l) :
    IsSplitAt tr (RingHom.ker (algebraMap S V)) := by
  obtain ⟨w, l, hw, hd, hm⟩ := hw.exists_lift hV hρ hf hg
  choose κ _ z z' hz using fun α => hρ.exists_goldman (hg α)
  have pair (x y : Fin n → V) (a b : O) : y ᵥ* ρ a ⬝ᵥ ρ b *ᵥ x = y ⬝ᵥ ρ (a * b) *ᵥ x := by
    rw [← dotProduct_mulVec, mulVec_mulVec, map_mul]
  have hB : IsBundle t f (fun α i => ρ (z α i) *ᵥ w α) fun α i => l α ᵥ* ρ (z' α i) := by
    refine ⟨fun α β _ _ => by rw [pair]; exact hm α β _,
      fun α β _ _ => by rw [pair]; exact hw.coefficient α β _, fun α x y => ?_⟩
    simp only [← dotProduct_mulVec, ← dotProduct_mul_vecMulVec_mul]
    rw [← dotProduct_sum, ← sum_mulVec, (hz α _).1, trace_vecMulVec, dotProduct_comm (w α), hd, smul_mulVec,
      one_mulVec, dotProduct_smul, sq, smul_eq_mul]
  obtain ⟨x, hx, hlx⟩ := hB.exists_section hV hf
  obtain ⟨y, hy, hwy⟩ := hB.symm.exists_section hV hf
  obtain ⟨o⟩ := hf.nonempty
  obtain ⟨k, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hd o).trans_ne (hf.isUnit o).ne_zero)
  refine hρ.isSplitAt (hf.isUnit o).ne_zero (hg o) (x := x) (y := y)
    (fun h => ((hx k).mul (hy k)).ne_zero (congrFun₂ h k k)) fun a => hV.exists_eq_algebraMap hf fun α =>
      hB.dotProduct_mem dvd_rfl (fun i => by rw [dotProduct_comm]; exact hwy α i) fun i => ?_
  rw [pair, dotProduct_mulVec]
  exact hB.dotProduct_mem dvd_rfl (fun j => by rw [pair]; exact chart_mul_self_le (hm α α _)) (hlx α)

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Brauer
