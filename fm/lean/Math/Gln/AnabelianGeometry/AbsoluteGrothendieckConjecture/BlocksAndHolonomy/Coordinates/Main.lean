import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Coordinates.Independence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Coordinates.WeightFormula

namespace AbsoluteGrothendieck.HolonomyTower.EigenbasisCoordinates
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f n : ℕ} {L : LeafModule₂ p CC 1 h R f}
  {wt : Fin n → ℤ}

theorem tw_surj (j : L.Iso) (g : PS 1 CC) : ∃ g' : PS 1 CC, j.γK (ik g') = ik g := by
  let g' : PS 1 CC := fun I => j.γ.symm ((∏ i, j.u i ^ I i)⁻¹ * coeff I g)
  refine ⟨g', ?_⟩
  rw [j.γK_eq]
  congr 1
  ext I
  rw [coeff_seriesTwist]
  have : (∏ i, j.u i ^ I i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by
    rw [← norm_ne_zero_iff, j.u_norm]; exact one_ne_zero)
  change _ * j.γ (j.γ.symm _) = _
  rw [j.γ.apply_symm_apply, mul_inv_cancel_left₀ this]

def crA (j : L.Iso) : (Fin R → LeafSeriesFractionField 1 CC) ≃+ (Fin R → LeafSeriesFractionField 1 CC) where
  toFun ψ := Matrix.vecMul (fun l => j.γK (ψ l)) (j.J'.map ik)
  invFun ψ := fun i => j.γK.symm (Matrix.vecMul ψ (j.J.map ik) i)
  left_inv ψ := by
    funext i
    beta_reduce
    rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, mul_eq_one_comm.mp j.inv]
    simp
  right_inv ψ := by
    simp only [RingEquiv.apply_symm_apply]
    change Matrix.vecMul (Matrix.vecMul ψ (j.J.map ik)) _ = _
    rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, j.inv]
    simp
  map_add' ψ φ := by
    rw [← Matrix.add_vecMul]
    congr 1
    funext l; simp

theorem crA_eq (j : L.Iso) (ψ : Fin R → LeafSeriesFractionField 1 CC) : crA j ψ = fun i => ∑ l, j.γK (ψ l) * ik (j.J' l i) := rfl

theorem crA_smul (j : L.Iso) (a : LeafSeriesFractionField 1 CC) (ψ : Fin R → LeafSeriesFractionField 1 CC) : crA j (a • ψ) = j.γK a • crA j ψ := by
  funext i; simp [crA_eq, Finset.mul_sum, mul_assoc]

theorem crA_d (j : L.Iso) : crA j L.dK = L.dK := funext j.map_d

theorem isoAction_mem_W0_iff (j : L.Iso) (ψ : Fin R → LeafSeriesFractionField 1 CC) : crA j ψ ∈ L.W0 ↔ ψ ∈ L.W0 := by
  rw [mem_leafCoboundaries_iff, mem_leafCoboundaries_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨j.γK.symm c, (crA j).injective ?_⟩
    rw [crA_smul, crA_d, j.γK.apply_symm_apply, hc]
  · rintro ⟨c, rfl⟩
    exact ⟨_, by rw [crA_smul, crA_d]⟩

theorem crA_dot (j : L.Iso) (ψ : Fin R → LeafSeriesFractionField 1 CC) (z z' : Fin R → PS 1 CC)
    (hz : ∀ l, j.γK (ik (z' l)) = ik (∑ i, j.J' l i * z i)) :
    ∑ i, crA j ψ i * ik (z i) = j.γK (∑ l, ψ l * ik (z' l)) := by
  simp only [crA_eq, map_sum, map_mul, hz, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem isoAction_mem_HH_iff (j : L.Iso) (ψ : Fin R → LeafSeriesFractionField 1 CC) : crA j ψ ∈ L.KernelPreservingRows Set.univ ↔ ψ ∈ L.KernelPreservingRows Set.univ := by
  have hd : ∀ z z' : Fin R → PS 1 CC, (∀ l, j.γK (ik (z' l)) = ik (∑ i, j.J' l i * z i)) →
      (∑ r, z r * L.d r = 0 ↔ ∑ r, z' r * L.d r = 0) := by
    intro z z' hz
    have h1 := crA_dot j L.dK z z' hz
    rw [crA_d] at h1
    have h2 : ∀ x : Fin R → PS 1 CC, ∑ i, L.dK i * ik (x i) = ik (∑ r, x r * L.d r) := fun x => by
      simp [LeafModule₂.dK, mul_comm]
    rw [h2, h2] at h1
    rw [← map_eq_zero_iff ik toFraction_injective₂, h1, map_eq_zero_iff _ j.γK.injective, map_eq_zero_iff ik toFraction_injective₂]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(j.map_W1 ψ).mp h1, fun z' _ hz' => ?_⟩
    have hz : ∀ l, j.γK (ik (z' l)) =
        ik (∑ i, j.J' l i * j.J.mulVec (fun r => tw (j.γ : CC →+* CC) j.u (z' r)) i) := fun l => by
      rw [j.γK_eq]
      congr 1
      change _ = j.J'.mulVec (j.J.mulVec _) l
      rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp j.inv, Matrix.one_mulVec]
    obtain ⟨g, -, hg⟩ := h2 _ (fun _ => trivial) ((hd _ _ hz).mpr hz')
    obtain ⟨g', hg'⟩ := tw_surj j g
    exact ⟨g', trivial, j.γK.injective (by rw [hg', ← hg, crA_dot j ψ _ _ hz])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(j.map_W1 ψ).mpr h1, fun z _ hz0 => ?_⟩
    choose z' hz using fun l => tw_surj j (∑ i, j.J' l i * z i)
    obtain ⟨g, -, hg⟩ := h2 z' (fun _ => trivial) ((hd _ _ hz).mp hz0)
    exact ⟨_, trivial, by rw [crA_dot j ψ _ _ hz, hg, j.γK_eq]⟩

theorem exists_Ov_of_iso (c : EigenbasisCoordinates L wt) (hth : ∀ ψ ∈ L.W1, L.LeafThetaConnection ψ ∈ L.W1) (h01 : L.W0 ≤ L.W1) (j : L.Iso) : ∃ G, c.IsCoordinateMapOf j G := by
  have hW1 : ∀ ψ, crA j ψ ∈ L.W1 ↔ ψ ∈ L.W1 := j.map_W1
  have hs : ∀ g, ∃ ψ ∈ L.W1, c.co ψ = g := fun g => by
    have : g ∈ L.W1.map c.co := by rw [c.sur]; trivial
    exact this
  choose σ hσ hσ' using hs
  have heq : ∀ ψ ∈ L.W1, ∀ φ ∈ L.W1, c.co (crA j ψ) = c.co (crA j φ) ↔ c.co ψ = c.co φ := by
    intro ψ hψ φ hφ
    rw [← sub_eq_zero, ← map_sub, ← map_sub, c.ker _ ((hW1 _).mpr (L.W1.sub_mem hψ hφ)), isoAction_mem_W0_iff,
      ← c.ker _ (L.W1.sub_mem hψ hφ), map_sub, sub_eq_zero]
  have h1 : ∀ ψ ∈ L.W1, c.co (crA j (σ (c.co ψ))) = c.co (crA j ψ) := fun ψ hψ =>
    (heq _ (hσ _) _ hψ).mpr (hσ' _)
  let G0 : (Fin n → LeafSeriesFractionField 1 CC) →+ (Fin n → LeafSeriesFractionField 1 CC) := AddMonoidHom.mk' (fun g => c.co (crA j (σ g))) fun g g' => by
    rw [← map_add, ← map_add, heq _ (hσ _) _ (L.W1.add_mem (hσ _) (hσ _)), map_add, hσ', hσ', hσ']
  have hb : Function.Bijective G0 := by
    refine ⟨fun g g' hg => ?_, fun g => ⟨c.co ((crA j).symm (σ g)), ?_⟩⟩
    · rw [← hσ' g, ← hσ' g']; exact (heq _ (hσ _) _ (hσ _)).mp hg
    · exact (h1 _ ((hW1 _).mp (by simpa using hσ g))).trans (by simpa using hσ' g)
  have hG : ∀ ψ ∈ L.W1, AddEquiv.ofBijective G0 hb (c.co ψ) = c.co (crA j ψ) := h1
  refine ⟨AddEquiv.ofBijective G0 hb, hG, fun a g => ?_, fun g => ?_, fun g => ?_⟩
  · rw [← hσ' g, ← map_smul, hG _ (L.W1.smul_mem a (hσ g)), hG _ (hσ g), crA_smul, map_smul]
  · rw [← hσ' g, hG _ (hσ g), ← c.int _ (hσ g), ← c.int _ ((hW1 _).mpr (hσ g)), isoAction_mem_HH_iff]
  · rw [← hσ' g, hG _ (hσ g), ← c.th _ (hσ g), ← c.th _ ((hW1 _).mpr (hσ g)), hG _ (hth _ (hσ g)), ← map_smul,
      ← map_add, ← sub_eq_zero, ← map_sub, ← sub_sub]
    exact (c.ker _ (h01 (j.map_Th _ (hσ g)))).mpr (j.map_Th _ (hσ g))

theorem blockCoordinatesExist_holds : BlockCoordinatesExist p := by
  intro CC _ _ h R f n L wt hd hd1 hL
  obtain ⟨c, hth⟩ := exists_coordinates_and_Th_mem_W1 hd hd1 hL
  have h01 : L.W0 ≤ L.W1 := (Submodule.span_singleton_le_iff_mem _ _).2 hd1
  have hne : L.dK ≠ 0 := by
    obtain ⟨v, -, hi, -⟩ := hL
    exact hi.ne_zero 0
  exact ⟨c, exists_Ov_of_iso c hth h01, fun X _ W mu hW hs ht => iSupIndep_map_co_and_finrank_eq c hne X W mu hW hs ht h01⟩

end
end AbsoluteGrothendieck.HolonomyTower.EigenbasisCoordinates
