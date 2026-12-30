import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Pigeonhole
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.TwistedDifferences

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem relIndex_ne_zero_of_pigeonhole {Γ : Type} [Group Γ] (S S0 : Subgroup Γ) (d : ℕ)
    (h : ∀ γ : Fin (d + 1) → Γ, (∀ i, γ i ∈ S0) → ∃ i j, i ≠ j ∧ (γ j)⁻¹ * γ i ∈ S) : S.relIndex S0 ≠ 0 := by
  intro h0
  have hinf : Infinite (S0 ⧸ S.subgroupOf S0) := by
    by_contra hn
    rw [not_infinite_iff_finite] at hn
    exact (Nat.card_pos (α := S0 ⧸ S.subgroupOf S0)).ne' h0
  let f := Infinite.natEmbedding (S0 ⧸ S.subgroupOf S0)
  obtain ⟨i, j, hij, hm⟩ := h (fun i => ((f i).out : S0)) fun i => ((f i).out : S0).2
  have h1 : (QuotientGroup.mk (f j).out : S0 ⧸ S.subgroupOf S0) = QuotientGroup.mk (f i).out :=
    QuotientGroup.eq.mpr hm
  rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h1
  exact hij (Fin.ext (f.injective h1).symm)

theorem exists_ne_inv_mul_mem_of_relIndex {Γ : Type} [Group Γ] (S S0 : Subgroup Γ) (h : S.relIndex S0 ≠ 0)
    (γ : Fin (S.relIndex S0 + 1) → Γ) (hγ : ∀ i, γ i ∈ S0) : ∃ i j, i ≠ j ∧ (γ j)⁻¹ * γ i ∈ S := by
  have hfin : Finite (S0 ⧸ S.subgroupOf S0) := Nat.finite_of_card_ne_zero h
  letI := Fintype.ofFinite (S0 ⧸ S.subgroupOf S0)
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (QuotientGroup.mk ⟨γ i, hγ i⟩ : S0 ⧸ S.subgroupOf S0)) (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact Nat.lt_succ_self _)
  have he' := QuotientGroup.eq.mp he
  exact ⟨j, i, hij.symm, he'⟩

section
variable {n : ℕ} (G : GaussField₂ p n)

theorem ov_one_one : G.IsIsometricAutomorphismOver 1 1 := ⟨fun _ => rfl, fun a => congrArg G.io (one_smul _ a).symm, fun _ => rfl⟩

def automorphismPairs (U : Subgroup (padicInertiaSubgroup p)) : Subgroup (RingAut G.CC × padicInertiaSubgroup p) where
  carrier := {γ | γ.2 ∈ U ∧ G.IsIsometricAutomorphismOver γ.1 (γ.2 : padicAbsGaloisGroup p)}
  one_mem' := ⟨U.one_mem, ov_one_one G⟩
  inv_mem' := fun {γ} h => ⟨U.inv_mem h.1, by simpa using ov_inv_mul G (ov_one_one G) h.2⟩
  mul_mem' := fun {γ δ} h h' => ⟨U.mul_mem h.1 h'.1, by
    simpa using ov_inv_mul G h'.2 (ov_inv_mul G (ov_one_one G) h.2)⟩

def eventualStabilizer (𝒰 : Filter ℕ) {K : Type} (y : ℕ → K → G.CC) (B : Finset K) : Subgroup (RingAut G.CC × padicInertiaSubgroup p) where
  carrier := {γ | ∀ᶠ N in 𝒰, ∀ b ∈ B, γ.1 (y N b) = y N b}
  one_mem' := Eventually.of_forall fun _ _ _ => rfl
  inv_mem' := fun {γ} h => Eventually.mono h fun N h b hb => by
    change γ.1.symm _ = _
    rw [RingEquiv.symm_apply_eq]; exact (h b hb).symm
  mul_mem' := fun {γ δ} h h' => (Eventually.and h h').mono fun N h b hb => by
    change γ.1 (δ.1 _) = _
    rw [h.2 b hb, h.1 b hb]

theorem exists_ringAut_over_galois (he : L0.EmbeddingStatement p) (u : padicAbsGaloisGroup p) : ∃ σ : RingAut G.CC, G.IsIsometricAutomorphismOver σ u := by
  classical
  have h1 : ∀ l k : Fin n, ‖(1 : Matrix (Fin n) (Fin n) ℂ_[p]) l k‖ ≤ 1 := fun l k => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  obtain ⟨φ, a1, a2, a3, a4⟩ := (he n n G G u 1 1 h1 h1 (mul_one _)).1
  refine ⟨RingEquiv.ofBijective φ ⟨φ.injective, a4 (mul_one _)⟩, a1, a2, fun k => ?_⟩
  change φ _ = _
  rw [a3, Finset.sum_eq_single k (fun l _ hl => by simp [Matrix.one_apply_ne hl]) (by simp)]
  simp

theorem eq_zero_of_twisted_fixed_finite_index (htw : TowerFormsPoints.TwistedConjugationAction p) (hp : 3 ≤ p) {U : Subgroup (padicInertiaSubgroup p)} (hU : IsOpen (U : Set (padicInertiaSubgroup p)))
    (S : Subgroup (RingAut G.CC × padicInertiaSubgroup p)) (hS : S.relIndex (automorphismPairs G U) ≠ 0) (y : G.CC)
    (hy : ∀ γ ∈ S, γ ∈ automorphismPairs G U → G.io (chi p (γ.2 : padicAbsGaloisGroup p)) * γ.1 y = y) : y = 0 := by
  refine htw hp n G U y (S.relIndex (automorphismPairs G U)) hU fun σ u hσ => ?_
  obtain ⟨i, j, hij, hm⟩ := exists_ne_inv_mul_mem_of_relIndex S (automorphismPairs G U) hS (fun i => (σ i, u i)) hσ
  refine ⟨i, j, hij, ?_⟩
  have hi : (σ i, u i) ∈ automorphismPairs G U := hσ i
  have hj : (σ j, u j) ∈ automorphismPairs G U := hσ j
  have b := congrArg (σ j) (hy _ hm ((automorphismPairs G U).mul_mem ((automorphismPairs G U).inv_mem hj) hi))
  have h1 : σ j (((σ j)⁻¹ * σ i) y) = σ i y := by rw [← RingAut.mul_apply, mul_inv_cancel_left]
  change σ j (G.io (chi p (((u j)⁻¹ * u i : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * ((σ j)⁻¹ * σ i) y) = σ j y at b
  rw [map_mul, h1, (hσ j).2.2.1, smul_chi] at b
  have h2 : u i = u j * ((u j)⁻¹ * u i) := by group
  rw [← b, ← mul_assoc, ← map_mul, ← chi_mul₂, ← Subgroup.coe_mul, ← h2]

theorem finiteIndex_map_snd (he : L0.EmbeddingStatement p) {U : Subgroup (padicInertiaSubgroup p)} (hU : IsOpen (U : Set (padicInertiaSubgroup p)))
    (S : Subgroup (RingAut G.CC × padicInertiaSubgroup p)) (hS : S.relIndex (automorphismPairs G U) ≠ 0) :
    ((S ⊓ automorphismPairs G U).map (MonoidHom.snd _ _)).FiniteIndex := by
  have hle : (S ⊓ automorphismPairs G U).map (MonoidHom.snd _ _) ≤ U := by
    rintro _ ⟨γ, h, rfl⟩; exact h.2.1
  have h1 : ((S ⊓ automorphismPairs G U).map (MonoidHom.snd _ _)).relIndex U ≠ 0 := relIndex_ne_zero_of_pigeonhole _ _ (S.relIndex (automorphismPairs G U)) fun u hu => by
    choose σ hσ using fun i => exists_ringAut_over_galois G he (u i : padicAbsGaloisGroup p)
    have hm : ∀ i, (σ i, u i) ∈ automorphismPairs G U := fun i => ⟨hu i, hσ i⟩
    obtain ⟨i, j, hij, h⟩ := exists_ne_inv_mul_mem_of_relIndex S (automorphismPairs G U) hS (fun i => (σ i, u i)) hm
    exact ⟨i, j, hij, _, ⟨h, (automorphismPairs G U).mul_mem ((automorphismPairs G U).inv_mem (hm j)) (hm i)⟩, rfl⟩
  have : Finite (padicInertiaSubgroup p ⧸ U) := U.quotient_finite_of_isOpen hU
  refine ⟨?_⟩
  rw [← Subgroup.relIndex_mul_index hle]
  exact mul_ne_zero h1 (Subgroup.finiteIndex_of_finite_quotient (H := U)).index_ne_zero

theorem relIndex_comap_snd_ne_zero {U H : Subgroup (padicInertiaSubgroup p)} (hH : H.FiniteIndex) :
    (H.comap (MonoidHom.snd (RingAut G.CC) (padicInertiaSubgroup p))).relIndex (automorphismPairs G U) ≠ 0 := by
  have : (H.comap (MonoidHom.snd (RingAut G.CC) (padicInertiaSubgroup p))).FiniteIndex := ⟨by
    rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  exact Subgroup.FiniteIndex.index_ne_zero

theorem eq_zero_of_sum_theta_mul_eq_zero₂ {a : Fin n → ℂ_[p]} (h : ∑ j, G.θ j * G.io (a j) = 0) (j : Fin n) : a j = 0 := by
  have h1 := (algebraicIndependent_theta_over_constants G (k := ℂ_[p]) fun c => (G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩).linearIndependent
  refine Fintype.linearIndependent_iff.mp h1 a ?_ j
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_comm]; rfl
end

end
end AbsoluteGrothendieck.W82.Ls
