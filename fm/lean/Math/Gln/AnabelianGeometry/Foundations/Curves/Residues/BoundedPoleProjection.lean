import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.IdeleCharacter
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Main

noncomputable section
open scoped Classical
namespace PadicSections.G.BoundedPoleProjection
open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {v : B.HPlace ka K} {x y : K} {m n : ℤ}

theorem mul (h : Og v x m) (h' : Og v y n) : Og v (x * y) (m + n) := fun t ht => by
  rw [map_mul, zpow_add₀ (B.Voc_unif_ne_zero v ht)]
  exact mul_le_mul' (h t ht) (h' t ht)
theorem mono (h : Og v x m) (hn : n ≤ m) : Og v x n := fun t ht =>
  (h t ht).trans ((zpow_right_strictAnti₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero v ht)) ht.1).antitone hn)
theorem add (h : Og v x m) (h' : Og v y m) : Og v (x + y) m := fun t ht =>
  (Valuation.map_add _ _ _).trans (max_le (h t ht) (h' t ht))
theorem neg (h : Og v x m) : Og v (-x) m := fun t ht => by rw [Valuation.map_neg]; exact h t ht
theorem sub (h : Og v x m) (h' : Og v y m) : Og v (x - y) m := by
  rw [sub_eq_add_neg]; exact add h (neg h')
theorem zero : Og v 0 m := fun t _ => by simp
theorem of_mem (h : x ∈ v.1) : Og v x 0 := fun t _ => by
  rw [zpow_zero]; exact (v.1.valuation_le_one_iff x).2 h
theorem mem (hu : ∃ t, B.IsUnif v t) (h : Og v x 0) : x ∈ v.1 := by
  obtain ⟨t, ht⟩ := hu
  have := h t ht
  rw [zpow_zero] at this
  exact (v.1.valuation_le_one_iff x).1 this
theorem pw {t : K} (ht : B.IsUnif v t) (n : ℤ) : Og v (t ^ n) n :=
  (og_iff_valuation_le_unif_zpow v ht _ _).2 (by rw [map_zpow₀])
theorem ne0 {t : K} (ht : B.IsUnif v t) : t ≠ 0 := fun h => B.Voc_unif_ne_zero v ht (by simp [h])
theorem of_lt (h : v.1.valuation x < 1) : Og v x 1 := fun t ht => by rw [zpow_one]; exact ht.2 x h
theorem lt (hu : ∃ t, B.IsUnif v t) (h : Og v x 1) : v.1.valuation x < 1 := by
  obtain ⟨t, ht⟩ := hu
  exact (h t ht).trans_lt (by rw [zpow_one]; exact ht.1)

def FunctionsOfOrderAtLeast (v : B.HPlace ka K) (n : ℤ) : Submodule ka K where
  carrier := {x | Og v x n}
  zero_mem' := zero
  add_mem' := add
  smul_mem' := fun c x h => by
    have := mul (of_mem (v.2.1 c)) h
    rwa [zero_add, ← Algebra.smul_def] at this

theorem pole (hB : FunctionFieldBasicProperties ka K) (g : K) : ∃ E : B.HDiv ka K, (∀ v, 0 ≤ E v) ∧ ∀ v, Og v g (-E v) := by
  by_cases h : g = 0
  · exact ⟨0, fun _ => le_rfl, fun v => h ▸ zero⟩
  obtain ⟨D, hD⟩ := hB.2.2.2.2.1 g h
  refine ⟨(-D) ⊔ 0, fun v => by simp [Finsupp.sup_apply], fun v => mono (fun t ht => (hD v t ht).le) ?_⟩
  simp only [Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.coe_zero, Pi.zero_apply]
  omega

theorem single (hB : FunctionFieldBasicProperties ka K) (v : B.HPlace ka K) (x : K) :
    (Pi.single v x : B.HPlace ka K → K) ∈ PadicSections.K.RepartitionSpace ka K := by
  obtain ⟨E, -, hE⟩ := pole hB x
  refine mem_repartitions_of_mem_adeleSpace₂ (D := E) fun w => ?_
  by_cases h : w = v
  · subst h; rw [Pi.single_eq_same]; exact hE w
  · rw [Pi.single_eq_of_ne h]; exact zero

theorem proj [Finite ka] (hK : B.IsFunField ka K) (v : B.HPlace ka K) :
    ∃ (N : ℤ) (p : K →ₗ[ka] K), 0 ≤ N ∧ (∀ x, Og v (p x) (-N)) ∧ (∀ x, Og v x (-N) → p x = x) ∧
      ∀ x w, w ≠ v → Og w (x - p x) 0 := by
  have hB := base_holds ka K hK
  obtain ⟨g, K0, om, hW⟩ := weilDifferentialExists_holds base_holds ka K hK
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℤ, 0 ≤ N ∧ K0.deg < N := ⟨|K0.deg| + 1, by positivity, by
    have := le_abs_self K0.deg; omega⟩
  have hL : B.LSp (K0 - Finsupp.single v N) = ⊥ := by
    apply hB.2.2.1
    have e : B.HDiv.deg (K0 - Finsupp.single v N) = K0.deg - B.HDiv.deg (Finsupp.single v N) :=
      map_sub (B.degHom ka K) _ _
    have h1 : (1 : ℤ) ≤ v.deg := by exact_mod_cast (hB.2.2.2.2.2.2.1 v).1
    rw [e, deg_single_eq_mul_deg₃]
    nlinarith
  let R : Submodule ka K := ⨅ (w : B.HPlace ka K) (_ : w ≠ v), FunctionsOfOrderAtLeast w 0
  have hR : ∀ x, x ∈ R ↔ ∀ w, w ≠ v → Og w x 0 := fun x => by
    simp only [R, Submodule.mem_iInf]; rfl
  have hs : LinearMap.range ((FunctionsOfOrderAtLeast v (-N)).mkQ ∘ₗ R.subtype) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro z
    obtain ⟨x, rfl⟩ := (FunctionsOfOrderAtLeast v (-N)).mkQ_surjective z
    obtain ⟨f, hf⟩ := (hW.2.2.2.2.2.2.1 (Finsupp.single v N) _ (single hB v x)).2 (by
      rw [hL]; intro a ha; rw [(Submodule.mem_bot ka).1 ha, zero_smul, map_zero])
    refine ⟨⟨f, (hR f).2 fun w hw => ?_⟩, ((Submodule.Quotient.eq _).2 ?_).symm⟩
    · have : Og w _ _ := hf w
      simp only [Pi.sub_apply, Pi.single_eq_of_ne hw, PadicSections.K.PrincipalRepartition, Finsupp.single_eq_of_ne hw,
        zero_sub, neg_zero] at this
      simpa using neg this
    · have : Og v _ _ := hf v
      show Og v (x - f) (-N)
      simpa [PadicSections.K.PrincipalRepartition] using this
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective _ hs
  refine ⟨N, LinearMap.id - R.subtype ∘ₗ s ∘ₗ (FunctionsOfOrderAtLeast v (-N)).mkQ, hN0, fun x => ?_, fun x hx => ?_,
    fun x w hw => ?_⟩
  · exact (Submodule.Quotient.eq (FunctionsOfOrderAtLeast v (-N))).1 (LinearMap.congr_fun hs ((FunctionsOfOrderAtLeast v (-N)).mkQ x)).symm
  · have : (FunctionsOfOrderAtLeast v (-N)).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).2 hx
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, this, map_zero, sub_zero, LinearMap.id_apply]
  · simp only [LinearMap.sub_apply, LinearMap.id_apply, sub_sub_cancel]
    exact (hR _).1 (s _).2 w hw
end PadicSections.G.BoundedPoleProjection
