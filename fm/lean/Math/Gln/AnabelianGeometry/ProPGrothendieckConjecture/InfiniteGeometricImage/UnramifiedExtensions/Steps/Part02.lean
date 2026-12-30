import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.Normalizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Semisimplicity.InvariantMaps

noncomputable section
namespace ProPGrothendieck.SO.W
open Filter Topology IntermediateField ProPGrothendieck.FinitelyGeneratedFields ProPGrothendieck.SO.S
theorem k0_x : K0 NormalizesUnramifiedExtension := by
  rintro p _ Q E _ _ _ _ _ _ _ _ _ _ _ j κ Γ - ⟨K, Ω, _, _, _, _, _, A, _, π, -, ov, cj, ij, k, hκ, -⟩
  exact ⟨cj, ij, hκ, ov.2.2.2.1, ov.2.2.1, _, _, _, inferInstance, inferInstance, inferInstance, π, ov.1, k⟩
theorem ax_of {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] {j : Q →* E} {κ Γ} : IsUnramifiedGaloisExtension j κ Γ → NormalizesUnramifiedExtension Q E j κ Γ := by
  rintro ⟨K, Ω, _, _, _, _, _, A, _, π, pt, ⟨cj, ij, cπ, o, k, hκ⟩, ce, rfl⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  have := π.range.quotient_finite_of_isOpen o
  have : π.range.FiniteIndex := ⟨π.range.index_ne_zero_of_finite⟩
  refine ⟨K, Ω, _, _, _, _, ‹_›, A, ‹_›, π, pt, ⟨cπ, o, (isClosed_Ge _).preimage cπ, (Ge_normal₃ _).comap π, Subgroup.map_comap_le .., by
    rw [Subgroup.map_comap_eq, Subgroup.inf_relIndex_right]; exact Subgroup.FiniteIndex.index_ne_zero⟩, cj, ij, (inf_eq_left.2 (Subgroup.ker_le_comap ..)).trans k, hκ, fun d _ i => ?_⟩
  obtain ⟨e, a, b⟩ := ce _ i ⟨d, rfl⟩
  obtain ⟨q, t⟩ := k.le (show π (d * e⁻¹) = 1 by simp [a])
  exact ⟨q, MulEquiv.ext fun y => ij (by rw [show κ d = κ (d * e⁻¹) by simp [b], hκ, ← t]; simp)⟩
theorem frameInvariantFormsVanish_of (re : IR.SingleIrreducibleLayer.WeightedBaseAllDimensions) : FrameInvariantFormsVanish NormalizesUnramifiedExtension := by
  rintro p _ Q E _ _ _ _ _ _ _ _ _ _ _ j κ Γ - ⟨K, Ω, _, _, _, _, _, A, _, π, pt, ⟨cπ, o, cD, nG, le, ix⟩, -, -, -, -, ie⟩ P f _ rfl cf hf
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  have := π.range.quotient_finite_of_isOpen o
  have := P.toSubgroup.finiteIndex_of_finite_quotient
  have cG : IsClosed (↑(Γ ⊓ P.toSubgroup) : Set E) := cD.inter P.isClosed
  obtain ⟨O, o1, o2⟩ := exists_nhds_one_subset_map_of_relIndex π cπ (Ge _) cG (Y := Γ) (by rw [Subgroup.inf_relIndex_left]; exact Subgroup.FiniteIndex.index_ne_zero) ix
  obtain ⟨S₀, h0⟩ := hs_fin o1
  obtain ⟨W, w1, w2⟩ := exists_nhds_one_subset_map_of_relIndex π cπ ⊤ (X := P.toSubgroup) (Y := ⊤) P.isClosed Subgroup.FiniteIndex.index_ne_zero (by rw [← MonoidHom.range_eq_map, Subgroup.relIndex_top_right]; exact π.range.index_ne_zero_of_finite)
  obtain ⟨S₁, h1⟩ := hs_fin w1
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  exact StableComplement.invariant_map_eq_zero (k := algebraicClosure K Ω) re (fun x o => ⟨⟨x, mem_algebraicClosure_iff.2 o⟩, rfl⟩) pt π cπ _ cG f cf (fun d m => (hf d m).1) (fun d m h => (hf d m).2.2 (ie d m.1 h)) (fun d m => le ⟨d, m.1, rfl⟩) S₀ S₁
    (fun s a b => o2 s (h0 s b) a) fun s a => (w2 s (h1 s a) trivial).imp fun e ⟨m, b⟩ => ⟨b, fun d o => ⟨⟨nG.conj_mem d o.1 e, P.toSubgroup.mul_mem (P.toSubgroup.mul_mem m o.2) (inv_mem m)⟩, (hf d o).2.1 e m⟩⟩
theorem levelMultipliersFinite_of (lg : ∀ (p : ℕ) [Fact p.Prime], ∃ f : ℤ_[p]ˣ →* Multiplicative ℤ_[p], Continuous f ∧ ∀ u, f u = 1 ↔ IsOfFinOrder u) {𝒜} (k0 : K0 𝒜) (kv : FrameInvariantFormsVanish 𝒜) : LevelMultipliersFinite 𝒜 := by
  intro p _ Q E _ _ _ _ _ _ _ _ _ _ _ j κ Γ o h v cv k e m
  obtain ⟨f, c, t⟩ := lg p
  obtain ⟨-, ij, hκ, -⟩ := k0 p Q E j κ Γ o h
  refine (t _).1 (kv p Q E j κ Γ o h ⊤ (fun e => (f (v e)).toAdd) _ rfl (c.comp cv).continuousOn (fun d _ => ⟨by simp, by simp, fun ⟨q, a⟩ => ?_⟩) e ⟨m, trivial⟩)
  rw [show v d = 1 from k (mul_inv_cancel_left (j q) d ▸ Subgroup.mul_mem_sup ⟨q, rfl⟩ (MulEquiv.ext fun y => ij (by rw [map_mul, ← a, MulAut.mul_apply, hκ]; simp [mul_assoc]))), map_one]; rfl
end ProPGrothendieck.SO.W
