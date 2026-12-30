import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.LinearExtension

noncomputable section

open Classical

namespace PadicSections.G.Mv

theorem derivation_induction_step_linear_extension {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω)
    (M₀ L : Subfield Ω) (hF : ∀ x ∈ F, x ∈ M₀ ∧ x ∈ L)
    (hLD : ∀ (ι : Type) (v : ι → Ω), (∀ i, v i ∈ L) →
        LinearIndependent F.toSubfield v → LinearIndependent M₀ v)
    (l : Ω →ₗ[F] F) {N n : ℕ} (r : Fin N → Ω) (η : Fin n → Ω) (σ : Fin N → Ω)
    (H : Matrix (Fin n) (Fin n) Ω) (σ' : Fin n → Fin N → Ω) (β : Fin n → Ω)
    (hr : ∀ i, r i ∈ L) (hη : ∀ k, η k ∈ L) (hσ : ∀ i, σ i ∈ M₀) (hH : ∀ k j, H k j ∈ M₀)
    (hdet : H.det ≠ 0) (hσ' : ∀ j i, σ' j i ∈ M₀) (hβ : ∀ j, β j ∈ M₀)
    (hA : ∀ c : Fin N → F, ∑ i, σ i * (c i : Ω) = 0 → ∀ j, ∑ i, σ' j i * (c i : Ω) = 0)
    (hB : ∀ j, ∑ i, σ' j i * r i = (∑ k, η k * H k j + β j) * ∑ i, σ i * r i)
    (s : Ω) (hs : s ∈ L) (hE : ∑ i, σ i * (l (s * r i) : Ω) = 0) :
    ∀ k, ∑ i, σ i * (l (η k * s * r i) : Ω) = 0 := by
  let F' : Subfield Ω := F.toSubfield
  have hFM : F' ≤ M₀ := fun x hx => (hF x hx).1
  let V : Submodule F' Ω :=
    { carrier := (L : Set Ω)
      add_mem' := fun hx hy => L.add_mem hx hy
      zero_mem' := L.zero_mem
      smul_mem' := fun f x hx => by
        rw [Subfield.smul_def]; exact L.mul_mem (hF f f.2).2 hx }
  let lV : V →ₗ[F'] Ω :=
    { toFun := fun x => ((l (x : Ω) : F) : Ω)
      map_add' := fun x y => by simp
      map_smul' := fun f x => by
        let f' : F := ⟨f, f.2⟩
        have e : ((f • x : V) : Ω) = f' • (x : Ω) := by
          simp [Subfield.smul_def, f', IntermediateField.smul_def]
        simp only [e, map_smul, RingHom.id_apply]
        simp [f', Subfield.smul_def] }
  obtain ⟨A, Λ, hext⟩ := exists_linear_extension_of_linearIndependent F' M₀ hFM V lV (fun ι v hv hi => hLD ι v hv hi)
  have hsum : ∀ (c : Fin N → Ω) (μ : Fin N → Ω), (∀ i, c i ∈ L) → (∀ i, μ i ∈ M₀) →
      ∃ h : ∑ i, μ i * c i ∈ A, Λ ⟨_, h⟩ = ∑ i, μ i * (l (c i) : Ω) := by
    intro c μ hc hμ
    choose hA' hΛ using fun i => hext ⟨c i, hc i⟩
    let t : A := ∑ i, (⟨μ i, hμ i⟩ : M₀) • (⟨c i, hA' i⟩ : A)
    have ht : (t : Ω) = ∑ i, μ i * c i := by simp [t, Subfield.smul_def]
    refine ⟨ht ▸ t.2, ?_⟩
    have : (⟨∑ i, μ i * c i, ht ▸ t.2⟩ : A) = t := Subtype.ext ht.symm
    rw [this]
    simp only [t, map_sum, map_smul, hΛ]
    simp [Subfield.smul_def, lV]
  have hsr : ∀ i, s * r i ∈ L := fun i => L.mul_mem hs (hr i)
  have hesr : ∀ k i, η k * s * r i ∈ L := fun k i => L.mul_mem (L.mul_mem (hη k) hs) (hr i)
  obtain ⟨hb, eb⟩ := hsum (fun i => s * r i) σ hsr hσ
  have hak := fun k => hsum (fun i => η k * s * r i) σ (hesr k) hσ
  choose ha ea using hak
  have key : ∀ j, ∑ k, (∑ i, σ i * (l (η k * s * r i) : Ω)) * H k j = 0 := by
    intro j
    obtain ⟨hx, ex⟩ := hsum (fun i => s * r i) (σ' j) hsr (hσ' j)
    have h0 : ∑ i, σ' j i * (l (s * r i) : Ω) = 0 :=
      hA (fun i => l (s * r i)) hE j
    let u : A := ∑ k, (⟨H k j, hH k j⟩ : M₀) • (⟨_, ha k⟩ : A) + (⟨β j, hβ j⟩ : M₀) • (⟨_, hb⟩ : A)
    have hu : (u : Ω) = ∑ i, σ' j i * (s * r i) := by
      have e1 : ∑ i, σ' j i * (s * r i) = s * ∑ i, σ' j i * r i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1, hB j]
      simp only [u, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, Subfield.smul_def]
      simp only [smul_eq_mul, Finset.mul_sum, Finset.sum_mul, add_mul, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have : (⟨_, hx⟩ : A) = u := Subtype.ext hu.symm
    rw [this] at ex
    simp only [u, map_add, map_sum, map_smul, ea, eb, hE, Subfield.smul_def, smul_zero, add_zero] at ex
    rw [← h0, ← ex]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hv := Matrix.eq_zero_of_vecMul_eq_zero hdet (v := fun k => ∑ i, σ i * (l (η k * s * r i) : Ω))
    (by funext j; simpa [Matrix.vecMul, dotProduct] using key j)
  intro k
  exact congrFun hv k

end PadicSections.G.Mv
