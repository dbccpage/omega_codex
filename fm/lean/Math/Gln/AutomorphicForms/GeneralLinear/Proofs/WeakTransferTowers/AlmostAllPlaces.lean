import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.EqualIsobaricSums
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ProjectionFormula

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeakTransferResidueCardinality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.GodementJacquet GeneralLinearForms.WeakTransferTowers

theorem tensor_comm₇ (a b : Multiset ℂ) : ten a b = ten b a := by
  unfold ten
  rw [Multiset.bind_map_comm]
  simp only [mul_comm]

theorem tensor_map_mul_left_factor (a b : Multiset ℂ) (x : ℂ) : (ten a b).map (· * x) = ten (a.map (· * x)) b := by
  unfold ten
  rw [Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun z _ => ?_
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun y _ => ?_
  simp only [Function.comp]; ring

theorem sum_bind {ι : Type} (s : Finset ι) (X : ι → Multiset ℂ) (g : ℂ → Multiset ℂ) :
    (∑ i ∈ s, X i).bind g = ∑ i ∈ s, (X i).bind g := by
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.add_bind, ih]

theorem sum_map {ι : Type} (s : Finset ι) (X : ι → Multiset ℂ) (g : ℂ → ℂ) :
    (∑ i ∈ s, X i).map g = ∑ i ∈ s, (X i).map g := by
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

theorem rhs {r : ℕ} (y : Fin r → Multiset ℂ) (c : Fin r → ℂ) (s : Fin r → ℕ) (γ : ∀ m, Fin (s m) → Multiset ℂ)
    (d : ∀ m, Fin (s m) → ℂ) (a : Multiset ℂ) (h : ∀ m, ten (y m) a = ∑ i, (γ m i).map (· * d m i)) :
    ∑ m, ∑ i, (γ m i).map (· * (d m i * c m)) = ten a (∑ m, (y m).map (· * c m)) := by
  rw [tensor_comm₇]
  have : ten (∑ m, (y m).map (· * c m)) a = ∑ m, ten ((y m).map (· * c m)) a := by
    unfold ten; exact sum_bind _ _ _
  rw [this]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← tensor_map_mul_left_factor, h m, sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp]; ring

theorem up (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (P : Pl E → Prop)
    (h : ∀ᶠ w in cofinite, P w) : ∀ᶠ u : Pl F in cofinite, ∀ w : Pl E, w.under (𝓞 F) = u → P w := by
  rw [eventually_cofinite] at *
  refine (h.image (fun w : Pl E => w.under (𝓞 F))).subset ?_
  intro u hu
  simp only [Set.mem_ofPred_eq, not_forall] at hu
  obtain ⟨w, hw, hp⟩ := hu
  exact ⟨w, hp, hw⟩

end GeneralLinearForms.Proofs₂.WeakTransferResidueCardinality
