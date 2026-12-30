import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.QuotientAndDoubleCosets
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.Main
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Constants

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

def OpenNormalSubgroupLayer : Prop :=
  ∀ (p l g n : ℕ) (Si : Set ℕ), p.Prime → l.Prime → p ≠ l → (∀ q ∈ Si, q.Prime) → l ∈ Si → p ∉ Si →
    1 ≤ n →
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A], IsAlgClosed k → CharP k p →
  ∀ (S : Fin n → HPlace k L), IsHyperbolicCurveData k L A g S →
  ∀ (N : Subgroup (sigmaGaloisGroup k L A Si (Set.range S))), N.Normal →
    IsOpen (N : Set (sigmaGaloisGroup k L A Si (Set.range S))) →
  ∃ (Y : Type) (_ : Field Y) (_ : Algebra k Y) (_ : Algebra Y A) (SY : Set (HPlace k Y)),
    IsAlgClosed A ∧ Algebra.IsAlgebraic Y A ∧ B.IsFunField k Y ∧ twHypS (k := k) (L := Y) SY ∧
    ∃ ρ : sigmaGaloisGroup k L A Si (Set.range S) →* RingAut (twT k Y A l SY),
      (∀ σ (c : k), ρ σ (algebraMap Y _ (algebraMap k Y c)) = algebraMap Y _ (algebraMap k Y c)) ∧
      (∀ σ (x : Y), ∃ y : Y, ρ σ (algebraMap Y _ x) = algebraMap Y _ y) ∧
      (∀ δ : towerGaloisGroup₂ k Y A l SY, ∃ τ ∈ N, ∀ a, δ a = ρ τ a) ∧
      (∀ σ, (∀ a, ρ σ a = a) ↔ σ ∈ ProPrimeResidualSubgroup l N)

def ProLResidualTransport : Prop :=
  ∀ (l : ℕ) (G E : Type) [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    (P : Subgroup E) (f : G ≃ₜ* P) (M : Subgroup E), M ≤ P →
  ∀ g : G, g ∈ ProPrimeResidualSubgroup l ((M.subgroupOf P).comap f.toMulEquiv.toMonoidHom) ↔ ((f g : P) : E) ∈ ProPrimeResidualSubgroup l M

theorem mem_residual_of_commutator_mem (hD : OpenNormalSubgroupLayer) (p l g n : ℕ) (Si : Set ℕ) (hp : p.Prime) (hl : l.Prime)
    (hpl : p ≠ l) (hSi : ∀ q ∈ Si, q.Prime) (hlSi : l ∈ Si) (hpSi : p ∉ Si) (hn : 1 ≤ n)
    (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (hk : IsAlgClosed k)
    (hc : CharP k p) (S : Fin n → HPlace k L) (hC : IsHyperbolicCurveData k L A g S)
    (N : Subgroup (sigmaGaloisGroup k L A Si (Set.range S))) (hN : N.Normal)
    (hNo : IsOpen (N : Set (sigmaGaloisGroup k L A Si (Set.range S)))) (σ : sigmaGaloisGroup k L A Si (Set.range S))
    (hσ : ∀ τ ∈ N, σ * τ * σ⁻¹ * τ⁻¹ ∈ ProPrimeResidualSubgroup l N) : σ ∈ ProPrimeResidualSubgroup l N := by
  obtain ⟨Y, _, _, _, SY, hA, halg, hF, hS, ρ, h1, h2, h3, h4⟩ :=
    hD p l g n Si hp hl hpl hSi hlSi hpSi hn k L A hk hc S hC N hN hNo
  rw [← h4]
  refine genRig k Y A hk hA halg hF p l hp hc hl (Ne.symm hpl) (PicardTorsionClosedField.picAll PicardCountableClosedField.picAny) SY hS
    (ρ σ) (h1 σ) (h2 σ) ?_ ?_
  · intro x
    obtain ⟨y, hy⟩ := h2 σ⁻¹ x
    refine ⟨y, ?_⟩
    have : (ρ σ).symm = ρ σ⁻¹ := by rw [map_inv]; rfl
    rw [this, hy]
  · intro δ a
    obtain ⟨τ, hτ, hδ⟩ := h3 δ
    have hc1 : ∀ b, ρ (σ * τ * σ⁻¹ * τ⁻¹) b = b := (h4 _).2 (hσ τ hτ)
    have he : σ * τ = (σ * τ * σ⁻¹ * τ⁻¹) * (τ * σ) := by group
    rw [hδ, hδ]
    change (ρ σ * ρ τ) a = (ρ τ * ρ σ) a
    rw [← map_mul, ← map_mul, he, map_mul ρ (σ * τ * σ⁻¹ * τ⁻¹) (τ * σ)]
    exact hc1 _

theorem level_rigidity_of_layer_transport (hD : OpenNormalSubgroupLayer) (hT : ProLResidualTransport) : LevelCentralizerTrivial := by
  intro p l n g Si hp hl hpl hSi hlSi hpSi hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs hfg c S₀ hS₀ hInn PL
    hPL hDen hDat N _ hN E' _ _ _ _ _ _ q π' hqc hqs hqk hqπ hπc hπ's x hx hcom
  obtain ⟨u, hu, -⟩ := hDen.2.2 ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ) inferInstance 1 ∅
    Set.finite_empty
  obtain ⟨d, -, L, A, _, _, _, _, S, hC, al, -, -, -, -, -, -⟩ := hDat u hu
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hk : IsAlgClosed (kF (K := K) p) := CcHypTwoB.isAlgClosed_closureConstants (K := K) p
  have hck : CharP (kF (K := K) p) p :=
    (kF (K := K) p).subtype.charP Subtype.coe_injective p
  obtain ⟨e, rfl⟩ := hqs x
  have he : e ∈ π.ker := by
    rw [MonoidHom.mem_ker, ← hqπ, MonoidHom.comp_apply]; exact hx
  set M0 : Subgroup E := N ⊓ π.ker with hM0
  set N' : Subgroup (sigmaGaloisGroup (kF (K := K) p) L A Si (Set.range S)) :=
    (M0.subgroupOf π.ker).comap al.toMulEquiv.toMonoidHom with hN'
  have hM0n : M0.Normal := Subgroup.normal_inf_normal N π.ker
  have hN'n : N'.Normal := (hM0n.subgroupOf π.ker).comap _
  have hN'o : IsOpen (N' : Set (sigmaGaloisGroup (kF (K := K) p) L A Si (Set.range S))) := by
    have : (N' : Set (sigmaGaloisGroup (kF (K := K) p) L A Si (Set.range S))) =
        (fun σ => ((al σ : π.ker) : E)) ⁻¹' (N : Set E) := by
      ext σ
      simp only [hN', hM0, Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_subgroupOf,
        Subgroup.mem_inf]
      exact ⟨fun h => h.1, fun h => ⟨h, (al σ).2⟩⟩
    rw [this]; exact hN.preimage (continuous_subtype_val.comp al.continuous)
  have hMP : M0 ≤ π.ker := inf_le_right
  have key := mem_residual_of_commutator_mem hD p l g n Si hp hl hpl hSi hlSi hpSi hn (kF (K := K) p) L A hk hck S hC N' hN'n
    hN'o (al.symm ⟨e, he⟩) (by
      intro τ hτ
      rw [hT l _ E π.ker al M0 hMP, ← hqk, MonoidHom.mem_ker]
      have ht : ((al τ : π.ker) : E) ∈ M0 := hτ
      have hy := hcom (q (al τ : π.ker)) ⟨_, ht, rfl⟩
      have : ((al (al.symm ⟨e, he⟩ * τ * (al.symm ⟨e, he⟩)⁻¹ * τ⁻¹) : π.ker) : E) =
          e * (al τ : E) * e⁻¹ * (al τ : E)⁻¹ := by
        simp only [map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply, Subgroup.coe_mul, Subgroup.coe_inv]
      rw [this, map_mul, map_mul, map_mul, map_inv, map_inv, hy]
      group)
  rw [hT l _ E π.ker al M0 hMP, ContinuousMulEquiv.apply_symm_apply, ← hqk, MonoidHom.mem_ker] at key
  exact key

end ProSigmaTower
end G
end PadicSections
