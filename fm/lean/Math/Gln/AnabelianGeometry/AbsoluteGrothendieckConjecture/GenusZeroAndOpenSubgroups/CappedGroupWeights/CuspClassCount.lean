import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem mem_cyc_conj_iff_conj_mem (t c d : F) : d ∈ Cyc (t * c * t⁻¹) ↔ t⁻¹ * d * t ∈ Cyc c := by
  constructor
  · intro h
    have := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conj_mem_cyc_conj_of_mem₂ t⁻¹ h
    have e : t⁻¹ * (t * c * t⁻¹) * t⁻¹⁻¹ = c := by group
    rw [e, inv_inv] at this
    exact this
  · intro h
    have := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conj_mem_cyc_conj_of_mem₂ t h
    have e : t * (t⁻¹ * d * t) * t⁻¹ = d := by group
    rw [e] at this
    exact this

theorem card_cusp_classes_eq_relIndex_mul {V N : Subgroup F} {nV nN : ℕ} (yV : Fin nV → F) (yN : Fin nN → F)
    (hA : ∀ e, ∃ e', ∃ v ∈ V, Cyc (yN e) = Cyc (v * yV e' * v⁻¹))
    (hB : ∀ e', ∀ v ∈ V, ∃ e, ∃ u ∈ N, Cyc (v * yV e' * v⁻¹) = Cyc (u * yN e * u⁻¹))
    (hN1 : ∀ e, yN e ≠ 1) (hV1 : ∀ e, yV e ≠ 1) (hNN : ∀ e, Cyc (yN e) ≤ N) (hNV : N ≤ V)
    (malV : ∀ e e' (s z : F), s ∈ V → z ≠ 1 → z ∈ Cyc (yV e) → s * z * s⁻¹ ∈ Cyc (yV e') →
      e = e' ∧ s ∈ Cyc (yV e))
    (malN : ∀ e e' (s z : F), s ∈ N → z ≠ 1 → z ∈ Cyc (yN e) → s * z * s⁻¹ ∈ Cyc (yN e') →
      e = e') : nN = N.relIndex V * nV := by
  classical
  choose e' v hv hcyc using hA
  let f : Fin nN → Fin nV × (V ⧸ N.subgroupOf V) := fun e =>
    (e' e, QuotientGroup.mk ((⟨v e, hv e⟩ : V)⁻¹))
  have hinj : Function.Injective f := by
    intro e1 e2 h
    have h1 : e' e1 = e' e2 := congrArg Prod.fst h
    have h2 : v e1 * (v e2)⁻¹ ∈ N := by
      have := QuotientGroup.eq.1 (congrArg Prod.snd h)
      rw [Subgroup.mem_subgroupOf] at this
      simpa using this
    refine (malN e2 e1 _ (yN e2) h2 (hN1 e2) (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.self_mem_cyc₃ _) ?_).symm
    rw [hcyc e1, h1, mem_cyc_conj_iff_conj_mem]
    have h3 : yN e2 ∈ Cyc (v e2 * yV (e' e2) * (v e2)⁻¹) := hcyc e2 ▸ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.self_mem_cyc₃ _
    rw [mem_cyc_conj_iff_conj_mem] at h3
    convert h3 using 1
    group
  have hsurj : Function.Surjective f := by
    rintro ⟨e0, q⟩
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨e, u, hu, he⟩ := hB e0 (w : F)⁻¹ (V.inv_mem w.2)
    refine ⟨e, ?_⟩
    have h1 : u⁻¹ * (w : F)⁻¹ * yV e0 * (u⁻¹ * (w : F)⁻¹)⁻¹ ∈ Cyc (yN e) := by
      have : (w : F)⁻¹ * yV e0 * (w : F)⁻¹⁻¹ ∈ Cyc (u * yN e * u⁻¹) :=
        he ▸ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.self_mem_cyc₃ _
      rw [mem_cyc_conj_iff_conj_mem] at this
      convert this using 1
      group
    have h2 := h1
    rw [hcyc e, mem_cyc_conj_iff_conj_mem] at h2
    have hsV : (v e)⁻¹ * (u⁻¹ * (w : F)⁻¹) ∈ V :=
      V.mul_mem (V.inv_mem (hv e)) (V.mul_mem (V.inv_mem (hNV hu)) (V.inv_mem w.2))
    obtain ⟨h3, h4⟩ := malV e0 (e' e) _ (yV e0) hsV (hV1 e0) (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.self_mem_cyc₃ _) (by
      convert h2 using 1
      group)
    have h5 : Cyc (yN e) = Cyc (u⁻¹ * (w : F)⁻¹ * yV e0 * (u⁻¹ * (w : F)⁻¹)⁻¹) := by
      ext d
      rw [mem_cyc_conj_iff_conj_mem]
      have h6 : ∀ d, d ∈ Cyc ((w : F)⁻¹ * yV e0 * (w : F)⁻¹⁻¹) ↔ d ∈ Cyc (u * yN e * u⁻¹) :=
        fun d => by rw [he]
      have h7 := h6 (u * d * u⁻¹)
      rw [mem_cyc_conj_iff_conj_mem, mem_cyc_conj_iff_conj_mem] at h7
      have e1 : u⁻¹ * (u * d * u⁻¹) * u = d := by group
      rw [e1] at h7
      rw [← h7]
      have e2 : (u⁻¹ * (w : F)⁻¹)⁻¹ * d * (u⁻¹ * (w : F)⁻¹) =
          (w : F)⁻¹⁻¹ * (u * d * u⁻¹) * (w : F)⁻¹ := by group
      rw [e2]
    refine Prod.ext h3.symm ?_
    show (QuotientGroup.mk ((⟨v e, hv e⟩ : V)⁻¹) : V ⧸ N.subgroupOf V) = QuotientGroup.mk w
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have h8 : u⁻¹ * (w : F)⁻¹ * ((v e)⁻¹ * (u⁻¹ * (w : F)⁻¹))⁻¹ * (u⁻¹ * (w : F)⁻¹)⁻¹ ∈ N := by
      apply hNN e
      rw [h5, mem_cyc_conj_iff_conj_mem]
      convert (Cyc (yV e0)).inv_mem h4 using 1
      group
    have h9 := N.mul_mem h8 (N.inv_mem hu)
    convert h9 using 1
    simp only [inv_inv, Subgroup.coe_mul]
    group
  have hc := Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Fintype.card_fin] at hc
  rw [hc, mul_comm]
  rfl
end

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights
