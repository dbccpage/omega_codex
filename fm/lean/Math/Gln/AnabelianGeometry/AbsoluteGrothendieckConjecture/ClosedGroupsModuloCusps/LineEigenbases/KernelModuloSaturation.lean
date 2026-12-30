import Mathlib

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases
open Matrix Module
noncomputable section

theorem exists_kernel_generators_modulo_saturation {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] {R f n : ℕ} (hR : R = n + f + 1)
    (d : Fin R → O) (r0 : Fin R) (hd : d r0 ≠ 0) (ρ : Fin f → Fin R → O) (hρ : LinearIndependent O ρ)
    (hdρ : ∀ k, d ⬝ᵥ ρ k = 0) :
    ∃ z φ : Fin n → Fin R → O, (∀ j, d ⬝ᵥ z j = 0) ∧ (∀ i k, φ i ⬝ᵥ ρ k = 0) ∧
      (∀ i j, φ i ⬝ᵥ z j = if i = j then d r0 else 0) ∧
      ∀ x, d ⬝ᵥ x = 0 → ∃ (t : Fin n → O) (c : O), c ≠ 0 ∧
        c • (x - ∑ j, t j • z j) ∈ Submodule.span O (Set.range ρ) := by
  classical
  let D : (Fin R → O) →ₗ[O] O := (dotProductBilin O O d : (Fin R → O) →ₗ[O] O)
  have hD : ∀ x, D x = d ⬝ᵥ x := fun x => rfl
  let Z := LinearMap.ker D
  let N := Submodule.span O (Set.range ρ)
  have hN : N ≤ Z := Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hdρ k)
  let N' : Submodule O Z := N.comap Z.subtype
  let Q := (Z ⧸ N') ⧸ Submodule.torsion O (Z ⧸ N')
  have h1 : finrank O Z + 1 = R := by
    have a1 := Submodule.finrank_quotient_add_finrank Z
    rw [D.quotKerEquivRange.finrank_eq, finrank_fin_fun] at a1
    have a2 : finrank O (LinearMap.range D) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
    have a3 : 0 < finrank O (LinearMap.range D) := by
      have : Nontrivial (LinearMap.range D) :=
        ⟨⟨⟨d r0, Pi.single r0 1, by simp [hD]⟩, 0, fun e => hd (congrArg Subtype.val e)⟩⟩
      exact finrank_pos
    omega
  have h2 : finrank O Q = n := by
    have a1 := Submodule.finrank_quotient_add_finrank N'
    rw [(Submodule.comapSubtypeEquivOfLe hN).finrank_eq, finrank_span_eq_card hρ, Fintype.card_fin] at a1
    rw [finrank_quotient_eq_of_le_torsion le_rfl]
    omega
  let b : Basis (Fin n) O Q := finBasisOfFinrankEq O Q h2
  let π : Z →ₗ[O] Q := (Submodule.torsion O (Z ⧸ N')).mkQ.comp N'.mkQ
  have hπ : Function.Surjective π := (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
  choose z hz using fun j => hπ (b j)
  let P : (Fin R → O) →ₗ[O] Z := LinearMap.codRestrict Z
    (d r0 • LinearMap.id - D.smulRight (Pi.single r0 1)) fun x => by
      simp [Z, hD, mul_comm]
  have hP : ∀ x : Z, P x = d r0 • x := fun x => Subtype.ext (by
    have : D x = 0 := x.2
    simp [P, this])
  have hφ : ∀ i x, (fun r => b.repr (π (P (Pi.single r 1))) i) ⬝ᵥ x = b.repr (π (P x)) i := fun i x => by
    conv_rhs => rw [show x = ∑ r, x r • (Pi.single r 1 : Fin R → O) from funext fun i => by
      simp [Finset.sum_apply, Pi.single_apply]]
    simp [dotProduct, mul_comm]
  refine ⟨fun j => z j, fun i r => b.repr (π (P (Pi.single r 1))) i, fun j => (z j).2, fun i k => ?_,
    fun i j => ?_, fun x hx => ?_⟩
  · have hk : ρ k ∈ N := Submodule.subset_span ⟨k, rfl⟩
    have : N'.mkQ ⟨ρ k, hN hk⟩ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hk
    rw [hφ, hP ⟨ρ k, hN hk⟩, map_smul, LinearMap.comp_apply, this]
    simp
  · rw [hφ, hP, map_smul, hz, map_smul, b.repr_self]
    simp [Finsupp.single_apply, eq_comm]
  · have a1 : π (⟨x, hx⟩ - ∑ j, b.repr (π ⟨x, hx⟩) j • z j) = 0 := by
      simp only [map_sub, map_sum, map_smul, hz, b.sum_repr, sub_self]
    obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero _).mp a1
    refine ⟨fun j => b.repr (π ⟨x, hx⟩) j, c, nonZeroDivisors.ne_zero c.2, ?_⟩
    have a2 : N'.mkQ ((c : O) • (⟨x, hx⟩ - ∑ j, b.repr (π ⟨x, hx⟩) j • z j)) = 0 := by rw [map_smul]; exact hc
    simpa [N'] using (Submodule.Quotient.mk_eq_zero _).mp a2

theorem isPrincipalIdealRing_mvPowerSeries_fin_one (K : Type) [Field K] : IsPrincipalIdealRing (MvPowerSeries (Fin 1) K) :=
  IsPrincipalIdealRing.of_surjective (R := PowerSeries K)
    (MvPowerSeries.renameEquiv K (Equiv.ofUnique Unit (Fin 1))).toRingEquiv.toRingHom
    (MvPowerSeries.renameEquiv K (Equiv.ofUnique Unit (Fin 1))).surjective

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases
