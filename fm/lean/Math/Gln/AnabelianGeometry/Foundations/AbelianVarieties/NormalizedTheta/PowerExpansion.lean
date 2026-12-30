import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.SymmetricSections

noncomputable section
open Classical

namespace PadicSections.G.ZarhinThetaJacobians
open PadicSections.G.ThetaVarieties

namespace LiftExpansion

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem lift_exists {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hC0 : C0) (hDv : Dv) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {m : ℕ} (hm : ¬ p ∣ m) :
    ∃ b : T.TorsionQuotient m → T.M,
      (∀ x, ∃ hb : b x ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨b x, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x) ∧
        ∀ x, T.IsFixedOverSubfield (k0 K k Ω) (b x) := by
  obtain ⟨hcl, -⟩ := hC0 p K k Ω hp hU
  have hfl := (hDv p K k Ω hp hU h T hT m hm).2.2
  have key : ∀ x : T.TorsionQuotient m, ∃ B : T.M,
      (∃ hb : B ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨B, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x) ∧
        T.IsFixedOverSubfield (k0 K k Ω) B := by
    intro x
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨y, hy, hfx⟩ := hT.o6b _ hcl r.1 (hfl r.1 r.2)
    have hyT : y ∈ T.TorsionPreimageSubgroup m := by
      show m • y ∈ T.Λ
      exact T.Λ.nsmul_mem hy m
    refine ⟨r.1 + y, ⟨(T.TorsionPreimageSubgroup m).add_mem r.2 hyT, ?_⟩, hfx⟩
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    show -((r : T.M) + y) + (r : T.M) ∈ T.Λ
    have e : -((r : T.M) + y) + (r : T.M) = -y := by abel
    rw [e]; exact T.Λ.neg_mem hy
  choose b hb using key
  exact ⟨b, fun x => (hb x).1, fun x => (hb x).2⟩

theorem expand {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hC0 : C0) (hS0a : S0a) (hS3 : S3)
    (hDv : Dv) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {m : ℕ} (hm2 : 2 ≤ m) (hm : ¬ p ∣ m)
    [Fintype (T.TorsionQuotient m)] :
    ∃ (b : T.TorsionQuotient m → T.M) (a : T.TorsionQuotient m → Ω), (∀ x, b x ∈ T.TorsionPreimageSubgroup m ∧ T.IsFixedOverSubfield (k0 K k Ω) (b x)) ∧
      (∀ x, a x ∈ k0 K k Ω) ∧
      ∀ X, T.ϑ X ^ (m ^ 2) = ∑ x, a x * (T.ϑ (m • X + b x) / T.χx (m • b x) X) := by
  obtain ⟨hcl, -⟩ := hC0 p K k Ω hp hU
  obtain ⟨b, hb, hbf⟩ := lift_exists hp hU hC0 hDv hT hm
  obtain ⟨-, hspan⟩ := hS3 p K k Ω hp hU h T hT _ hcl m 0 hm2 hm (fun σ _ => smul_zero σ) b hb hbf
  have hm2' : 2 ≤ m ^ 2 := le_trans hm2 (Nat.le_self_pow (by norm_num) m)
  have hD := (hS0a p K k Ω hp hU h T hT _ hcl).1 (m ^ 2) (fun _ => 0) hm2' (fun _ σ _ => smul_zero σ)
  simp only [Finset.sum_const_zero] at hD
  have hmem : T.ThetaTranslateProduct (fun _ : Fin (m ^ 2) => (0 : T.M)) ∈ Submodule.span (k0 K k Ω)
      (Set.range fun x X => T.ϑ (m • X + 0 + b x) / T.χx (m • b x) X) := by
    rw [hspan, smul_zero]; exact Submodule.subset_span hD
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
  refine ⟨b, fun x => (c x : Ω), fun x => ⟨(hb x).1, hbf x⟩, fun x => (c x).2, fun X => ?_⟩
  have h1 := congrFun hc X
  simp only [Finset.sum_apply, Pi.smul_apply, add_zero] at h1
  have e : T.ThetaTranslateProduct (fun _ : Fin (m ^ 2) => (0 : T.M)) X = T.ϑ X ^ (m ^ 2) := by simp [ThetaVarietyData.ThetaTranslateProduct]
  rw [← e, ← h1]
  exact Finset.sum_congr rfl fun x _ => rfl

end LiftExpansion

end PadicSections.G.ZarhinThetaJacobians
