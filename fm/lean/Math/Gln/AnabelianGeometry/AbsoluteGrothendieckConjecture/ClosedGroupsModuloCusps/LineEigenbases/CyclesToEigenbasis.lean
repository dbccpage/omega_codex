import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.FibreLinearAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.FibreEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafCocycles

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine AbsoluteGrothendieck.OpenSubgroupModule.Kos2 MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f n : ℕ}

structure cycleRowDuality (L : LeafModule₂ p CC m h R f) (z : Fin n → Fin R → PS m CC) (ψ : Fin n → Fin R → LeafSeriesFractionField m CC) : Prop where
  zd : ∀ j, integralRowFunctional L.d (z j) = 0
  w1 : ∀ i, ψ i ∈ L.W1
  dual : ∀ i j, rowFunctional (ψ i) (z j) = if i = j then 1 else 0
  val : ∀ x, integralRowFunctional L.d x = 0 → ∃ t : Fin n → PS m CC, ∀ φ ∈ L.W1, rowFunctional φ x = ∑ j, ik (t j) * rowFunctional φ (z j)

theorem localEigenbasis_of_cycleRowDuality {L : LeafModule₂ p CC m h R f} (H : leafCompatibility L) {z : Fin n → Fin R → PS m CC} {ψ : Fin n → Fin R → LeafSeriesFractionField m CC}
    (B : cycleRowDuality L z ψ) (wa : Fin n → ℤ)
    (he : ∀ i j, rowFunctional (ψ i) (k2_Th L (z j)) = if i = j then (wa j : LeafSeriesFractionField m CC) else 0) : L.Loc fun k => -wa k := by
  have w0 : ∀ φ ∈ L.W1, (∀ j, rowFunctional φ (z j) = 0) → φ ∈ L.W0 := fun φ hφ h0 => mem_span_d_of_rowFunctional_eq_zero H.d_ne φ fun x hx => by
    obtain ⟨t, ht⟩ := B.val x hx
    simp [ht φ hφ, h0]
  have dz : ∀ x, integralRowFunctional L.d x = 0 → rowFunctional L.dK x = 0 := fun x hx => by
    rw [show L.dK = fun r => ik (L.d r) from rfl, rowFunctional_integral, hx, map_zero]
  have d1 := dK_mem_W1 H
  refine ⟨ψ, fun k => ⟨B.w1 k, w0 _ (Submodule.sub_mem _ (theta_mem_leafCocycles H _ (B.w1 k)) (Submodule.smul_mem _ _ (B.w1 k)))
    fun j => ?_⟩, ?_, fun φ => ⟨fun hφ => ?_, ?_⟩⟩
  · rw [rowFunctional_sub, rowFunctional_smul, rowFunctional_sen, he, B.dual]
    split_ifs with e
    · simp [fractionEuler_one, e]
    · simp [fractionEuler_zero]
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_succ] at hg
    simp only [Fin.cons_zero, Fin.cons_succ] at hg
    have h1 : ∀ k : Fin n, g k.succ = 0 := fun k => by
      have h2 := congrArg (fun x => rowFunctional x (z k)) hg
      simp only [rowFunctional_add, rowFunctional_smul, rowFunctional_sum, dz _ (B.zd k), B.dual] at h2
      simpa [rowFunctional_apply] using h2
    obtain ⟨r, hr⟩ := H.d_ne
    have h2 := congrFun hg r
    simp [h1, LeafModule₂.dK, toFraction_ne_zero hr] at h2
    exact Fin.cases h2 h1
  · have h1 : ∀ j, ∃ g, rowFunctional φ (z j) = ik g := fun j => by
      obtain ⟨g, -, hg⟩ := hφ.2 (z j) (fun _ => trivial) (by rw [← B.zd j, integralRowFunctional_apply]; simp only [mul_comm])
      exact ⟨g, hg⟩
    choose g hg using h1
    refine ⟨g, w0 _ (Submodule.sub_mem _ hφ.1
      (Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (B.w1 _))) fun j => ?_⟩
    rw [rowFunctional_sub, rowFunctional_sum, hg]
    simp [B.dual]
  · rintro ⟨g, hg⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hg
    have h1 : φ = a • L.dK + ∑ k, (ik (g k) : LeafSeriesFractionField m CC) • ψ k := by rw [ha, sub_add_cancel]
    have h2 : φ ∈ L.W1 := h1 ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ d1)
      (Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (B.w1 _))
    refine ⟨h2, fun x _ hx => ?_⟩
    obtain ⟨t, ht⟩ := B.val x (by rw [← hx, integralRowFunctional_apply]; simp only [mul_comm])
    refine ⟨∑ j, t j * g j, trivial, ?_⟩
    rw [← rowFunctional_apply, ht φ h2, h1]
    simp only [rowFunctional_add, rowFunctional_smul, rowFunctional_sum, dz _ (B.zd _), B.dual]
    simp

theorem exists_eigenbasis_with_dual_rows [CharZero CC] (L : LeafModule₂ p CC m h n 0) (hρ : k1_St L)
    (he : ∀ j r, Pi.single r 1 ∈ k1_Kl (k1_A L) (k1_S L j) (k1_A_S L hρ j)) :
    ∃ (G ε : Fin n → Fin n → PS m CC) (wa : Fin n → ℤ), (∀ a, k1_A L (G a) = (wa a : CC) • G a) ∧
      (∀ a b, integralRowFunctional (ε a) (G b) = if a = b then 1 else 0) ∧ ∀ x, x = ∑ a, integralRowFunctional (ε a) x • G a := by
  classical
  have hS : ∀ j x, x ∈ k1_S L j ↔ ∀ r, x r ∈ k1_J m CC j := fun j x =>
    ⟨fun ⟨q, hq⟩ r => by simpa using hq r, k1_S_J L⟩
  let T0 : (Fin n → CC) →ₗ[CC] (Fin n → CC) := Matrix.toLin' (L.T.map constantCoeff)
  have hT0 : ∀ x r, T0 x r = ∑ l, constantCoeff (L.T r l) * x l := fun x r => rfl
  choose s hs using he 1
  obtain ⟨x, wa, hx, hsp⟩ := exists_eigenvectors_spanning_mod_submodule T0 ⊥ (fun x hx => by simp [(Submodule.mem_bot _).mp hx])
    (Finset.univ.biUnion s).toList (Finset.nodup_toList _) (fun x => by
      have e : (fun r => C (x r) : Fin n → PS m CC) = ∑ r, x r • (Pi.single r 1 : Fin n → PS m CC) := by
        funext i
        simp [Finset.sum_apply, Pi.single_apply, smul_eq_C_mul]
      have h1 : (Finset.univ.biUnion s).toList.foldr (fun (u : ℤ) x => k1_A L x - (u : CC) • x) (fun r => C (x r)) ∈
          k1_S L 1 := by
        rw [← aeval_integerRootPolynomial_toFinset _ _ (Finset.nodup_toList _), Finset.toList_toFinset, e, map_sum]
        exact sum_mem fun r _ => by
          rw [map_smul]
          exact Submodule.smul_mem _ _ (aeval_integerRootPolynomial_mem_mono _ _ (k1_A_S L hρ 1)
            (Finset.subset_biUnion_of_mem s (Finset.mem_univ r)) (hs r))
      refine (Submodule.mem_bot _).mpr (funext fun r => ?_)
      have h2 := k1_J_one.mp ((hS _ _).mp h1 r)
      rw [k1_c0_fold] at h2
      simp only [constantCoeff_C] at h2
      exact h2) n (by simp)
  have hv : ∀ a, ∃ v : Fin n → PS m CC, (∀ r, constantCoeff (v r) = x a r) ∧ k1_A L v = (wa a : CC) • v := fun a => by
    obtain ⟨v, h1, h2⟩ := k1_lift_S L hρ he (wa a) (fun r => C (x a r)) ((hS _ _).mpr fun r => by
      rw [k1_J_one]
      have := congrFun ((Submodule.mem_bot _).mp (hx a)) r
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, k1_A_apply, map_sub,
        map_add, map_sum, map_mul, constantCoeff_C, constantCoeff_euler_eq_zero₂, zero_add, hT0, Pi.zero_apply] at this ⊢
      exact this)
    refine ⟨v, fun r => ?_, sub_eq_zero.mp (funext fun r => k1_J_all fun j => (hS _ _).mp (h2 j) r)⟩
    have := k1_J_one.mp (h1 r)
    rwa [map_sub, constantCoeff_C, sub_eq_zero] at this
  choose v hv0 hv using hv
  obtain ⟨ε, h1, h2⟩ := k2_inv v (by simp) fun s => by
    obtain ⟨t, ht⟩ := hsp (Pi.single s 1)
    refine ⟨t, fun r => ?_⟩
    have := congrFun ((Submodule.mem_bot _).mp ht) r
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply] at this
    simp only [hv0]
    linear_combination -this
  exact ⟨v, ε, wa, hv, h1, h2⟩

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases
