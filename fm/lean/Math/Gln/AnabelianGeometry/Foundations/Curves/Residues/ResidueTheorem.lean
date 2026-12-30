import Gln.AnabelianGeometry.Foundations.Curves.Residues.BoundedPoleProjection
import Gln.AnabelianGeometry.Foundations.Curves.Residues.CommutatorTracePairing
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.TraceStatements

noncomputable section
open scoped Classical
namespace PadicSections.G.FunctionFieldResidues₂
open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂ FiniteRankTrace₂ BoundedPoleProjection CommutatorTracePairing
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

structure IsResidueFamily (τ : B.HPlace ka K → K →ₗ[ka] K →ₗ[ka] ka) : Prop where
  L : ∀ v f g h, τ v f (g * h) = τ v (f * h) g + τ v (f * g) h
  ex : ∀ v g, τ v 1 g = 0
  reg : ∀ v f g, Og v f 0 → Og v g 0 → τ v f g = 0
  sim : ∀ v t f, B.IsUnif v t → f ∈ v.1 → τ v (f * t⁻¹) t = residueTraceAtPlace v f
  sum : ∀ (S : Finset (B.HPlace ka K)) f g, (∀ v ∉ S, Og v f 0 ∧ Og v g 0) → ∑ v ∈ S, τ v f g = 0

theorem fin [Finite ka] (hB : FunctionFieldBasicProperties ka K) (v : B.HPlace ka K) : Finite (IsLocalRing.ResidueField v.1) :=
  Nat.finite_of_card_ne_zero (by
    rw [(hB.2.2.2.2.2.2.1 v).2]
    exact pow_ne_zero _ (Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩))

theorem simple [Finite ka] (hB : FunctionFieldBasicProperties ka K) (v : B.HPlace ka K) (N : ℤ) (p : K →ₗ[ka] K)
    (h : ∀ g, HasFiniteRank₂ (cm p g)) (h1 : ∀ x, Og v (p x) (-N)) (h2 : ∀ x, Og v x (-N) → p x = x)
    (t f : K) (ht : B.IsUnif v t) (hf : f ∈ v.1) : tau p h (f * t⁻¹) t = residueTraceAtPlace v f := by
  letI := PlaceResidueAlgebra v
  have := fin hB v
  have : Module.Finite ka (IsLocalRing.ResidueField v.1) := Module.Finite.of_finite
  have t0 := ne0 ht
  have hm : ∀ x : FunctionsOfOrderAtLeast v (-N), t ^ N * x.1 ∈ v.1 := fun x =>
    mem ⟨t, ht⟩ (by simpa using mul (pw ht N) x.2)
  let r : FunctionsOfOrderAtLeast v (-N) →ₗ[ka] IsLocalRing.ResidueField v.1 := PlaceResidueLinearMap v ∘ₗ
    LinearMap.codRestrict v.ring (LinearMap.mulLeft ka (t ^ N) ∘ₗ (FunctionsOfOrderAtLeast v (-N)).subtype) hm
  have hr : ∀ x, r x = IsLocalRing.residue v.1 ⟨t ^ N * x.1, hm x⟩ := fun _ => rfl
  have hr0 : ∀ x, r x = 0 ↔ v.1.valuation (t ^ N * x.1) < 1 := fun x => by
    rw [hr, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  let p' := LinearMap.mulLeft ka t ∘ₗ p ∘ₗ LinearMap.mulLeft ka t⁻¹
  have e0 : p - p' = cm p t ∘ₗ LinearMap.mulLeft ka t⁻¹ := by
    ext x; simp [p', cm_ap, t0]
  have e : cm p t ∘ₗ LinearMap.mulLeft ka (f * t⁻¹) = (p - p') ∘ₗ LinearMap.mulLeft ka f := by
    rw [e0]; ext x
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    congr 1; ring
  have ht1 : Og v t 1 := of_lt ht.1
  have hp' : ∀ x, p' x ∈ FunctionsOfOrderAtLeast v (-N) := fun x => mono (mul ht1 (h1 _)) (by omega)
  rw [tau_ap, e, ft_sub_comp_eq_trace (FunctionsOfOrderAtLeast v (-N)) _ p p' r ?_
    (LinearMap.mulLeft ka (IsLocalRing.residue v.1 ⟨f, hf⟩))
    (fun x hx => mono (mul (of_mem hf) hx) (by omega)) ?_ h1 h2 hp' ?_ ?_ (e0 ▸ (h t).right _)]
  · unfold residueTraceAtPlace; rw [dif_pos hf]; rfl
  · intro z
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    refine ⟨⟨t ^ (-N) * a, mono (mul (pw ht _) (of_mem a.2)) (by omega)⟩, ?_⟩
    rw [hr]; congr 1; ext
    simp [zpow_ne_zero N t0]
  · intro x
    refine Eq.trans ?_ (map_mul (IsLocalRing.residue v.1) ⟨f, hf⟩ ⟨t ^ N * x.1, hm x⟩); rw [hr]; congr 1; ext
    exact mul_left_comm _ _ _
  · intro x
    exact (hr0 _).2 (lt ⟨t, ht⟩ (mono (mul (pw ht N) (mul ht1 (h1 _))) (by omega)))
  · intro x hx
    have a := mul (pw ht (-N - 1)) (of_lt ((hr0 x).1 hx))
    rw [← mul_assoc, ← zpow_add₀ t0, show -N - 1 + N = -1 by ring, zpow_neg_one] at a
    show t * p (t⁻¹ * x) = x
    rw [h2 _ (mono a (by omega)), mul_inv_cancel_left₀ t0]

theorem exists_res [Finite ka] (hK : B.IsFunField ka K) : ∃ τ : B.HPlace ka K → _, IsResidueFamily τ := by
  have hB := base_holds ka K hK
  choose N p hN h1 h2 h3 using proj hK
  have hL := hB.2.1
  have h : ∀ v g, HasFiniteRank₂ (cm (p v) g) := fun v g => by
    obtain ⟨E, hE0, hE⟩ := pole hB g
    refine HasFiniteRank₂.of_le (B.LSp (E + Finsupp.single v (N v))) fun x => Submodule.subset_span fun w => ?_
    show Og w _ _
    have := hE0 w
    by_cases hw : w = v
    · subst hw
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      exact sub (mono (h1 _ _) (by omega)) (mono (mul (hE w) (h1 _ _)) (by omega))
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hw,
        show cm (p v) g x = g * (x - p v x) - (g * x - p v (g * x)) by rw [cm_ap]; ring]
      exact sub (mono (mul (hE w) (h3 v _ w hw)) (by omega)) (mono (h3 v _ w hw) (by omega))
  refine ⟨fun v => tau (p v) (h v), fun v => leib _ _, fun v => exact0 _ _ fun x => h2 v _ (h1 v x),
    fun v f g hf hg => ?_, fun v t f => simple hB v (N v) _ _ (h1 v) (h2 v) t f, fun S f g hS => ?_⟩
  · exact ft_commutator_comp_eq_zero (FunctionsOfOrderAtLeast v (-N v)) _ _ (p v) (fun x => mul_left_comm f g x)
      (fun x hx => mono (mul hf hx) (by omega)) (fun x hx => mono (mul hg hx) (by omega)) (h1 v)
      (HasFiniteRank₂.of_le ⊥ fun x => by simp [h2 v x x.2]) (h v g)
  · let R : Submodule ka K := ⨅ (w : B.HPlace ka K) (_ : w ∉ S), FunctionsOfOrderAtLeast w 0
    have hR : ∀ x, x ∈ R ↔ ∀ w, w ∉ S → Og w x 0 := fun x => by
      simp only [R, Submodule.mem_iInf]; rfl
    have h4 : ∀ i ∈ S, ∀ x, x - p i x ∈ R := fun i hi x =>
      (hR _).2 fun w hw => h3 i x w fun e => hw (e ▸ hi)
    refine glob S p h R (B.LSp (Finsupp.onFinset S (fun w => if w ∈ S then N w else 0)
      fun w hw => by by_contra e; simp [e] at hw)) f g
      (fun x hx => (hR _).2 fun w hw => mul (hS w hw).1 ((hR _).1 hx w hw))
      (fun x hx => (hR _).2 fun w hw => mul (hS w hw).2 ((hR _).1 hx w hw)) h4
      fun x hx => Submodule.subset_span fun w => ?_
    show Og w _ _
    rw [Finsupp.onFinset_apply]
    by_cases hw : w ∈ S
    · rw [if_pos hw, ← Finset.add_sum_erase S _ hw, show ∀ a b c : K, a - b + c - a = c - b by intros; ring]
      refine sub ((FunctionsOfOrderAtLeast w (-N w)).sum_mem fun i hi => ?_) (h1 w x)
      have := hN w
      exact mono (h3 i x w (Finset.ne_of_mem_erase hi).symm) (by omega)
    · rw [if_neg hw]
      exact (hR _).1 (R.sub_mem (R.sum_mem fun i hi => h4 i hi x) hx) w hw
end PadicSections.G.FunctionFieldResidues₂
