import Gln.Functoriality.Statements.Statements.LanglandsQuotients.RealQuotients
import Gln.Functoriality.Statements.RepresentationTheory.SimpleModules.JacobsonDensity
import Gln.Functoriality.Statements.RepresentationTheory.SimpleModules.UniqueMaximalSubmodule
section
open scoped Classical
open Function
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.StableSubspacesSchur
open AutomorphicRepresentation (prods)
open InducedModule.JacobsonDensityTensor
variable {r : ℕ} {H : Fin r → Type} {V : ∀ i, Submodule ℂ (H i → ℂ)} {𝒪 : ∀ i, Set ((H i → ℂ) →ₗ[ℂ] (H i → ℂ))}

theorem pr_eq_mul_prod_erase (i₀ : Fin r) (φ : ∀ i, H i → ℂ) (l : ∀ i, H i) :
    pr φ l = φ i₀ (l i₀) * ∏ i ∈ Finset.univ.erase i₀, φ i (l i) :=
  (Finset.mul_prod_erase Finset.univ (fun i => φ i (l i)) (Finset.mem_univ i₀)).symm

theorem pr_update₂ (i₀ : Fin r) (w : ∀ i, H i → ℂ) (x : H i₀ → ℂ) (l : ∀ i, H i) :
    pr (update w i₀ x) l = x (l i₀) * ∏ i ∈ Finset.univ.erase i₀, w i (l i) := by
  rw [pr_eq_mul_prod_erase i₀, update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]

def L (i₀ : Fin r) (w : ∀ i, H i → ℂ) : (H i₀ → ℂ) →ₗ[ℂ] ((∀ i, H i) → ℂ) where
  toFun x := pr (update w i₀ x)
  map_add' x y := funext fun l => by simp only [Pi.add_apply, pr_update₂, add_mul]
  map_smul' c x := funext fun l => by simp only [pr_update₂, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]

theorem L_apply (i₀ : Fin r) (w : ∀ i, H i → ℂ) (x) : L i₀ w x = pr (update w i₀ x) := rfl

theorem exists_operator_basis_slice (i₀ : Fin r) (hs : ∀ i, i ≠ i₀ → IsSimpleUnderOperators (V i) (𝒪 i))
    (e : ∀ i, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V i)) ℂ (V i))
    (F : Finset (∀ i, Module.Basis.ofVectorSpaceIndex ℂ (V i))) (j : Module.Basis.ofVectorSpaceIndex ℂ (V i₀))
    (K : ∀ i, Module.Basis.ofVectorSpaceIndex ℂ (V i)) (hK : K i₀ = j)
    (w : ∀ i, H i → ℂ) (hw : ∀ i, i ≠ i₀ → w i ∈ V i) :
    ∃ P ∈ GeneratedOperatorAlgebra₃ 𝒪, ∀ J ∈ F, P (bE e J) = if update J i₀ j = K then L i₀ w (e i₀ (J i₀) : H i₀ → ℂ) else 0 := by
  have ex : ∀ i, ∃ a ∈ Algebra.adjoin ℂ (𝒪 i : Set (Module.End ℂ (H i → ℂ))), ∀ J ∈ F,
      (i = i₀ → a (e i (J i)) = e i (J i)) ∧ (i ≠ i₀ → J i = K i → a (e i (J i)) = w i) ∧
      (i ≠ i₀ → J i ≠ K i → a (e i (J i)) = 0) := fun i => by
    by_cases hi : i = i₀
    · exact ⟨1, Subalgebra.one_mem _, fun J _ => ⟨fun _ => rfl, fun h => (h hi).elim, fun h => (h hi).elim⟩⟩
    · obtain ⟨a, ha, h1, h2⟩ := exists_adjoin_map_basis (hs i hi) (e i) (F.image fun J => J i) (K i) (w i) (hw i hi)
      refine ⟨a, ha, fun J hJ => ⟨fun h => (hi h).elim, fun _ h => h ▸ h1, fun _ h => ?_⟩⟩
      exact h2 _ (Finset.mem_image_of_mem _ hJ) h
  choose a ha hh using ex
  obtain ⟨P, hP, hp⟩ := pureOp (𝒪 := 𝒪) a ha
  refine ⟨P, hP, fun J hJ => ?_⟩
  rw [bE, hp]
  split_ifs with c
  · rw [L_apply]
    congr 1
    funext i
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [update_self]; exact (hh i J hJ).1 rfl
    · rw [update_of_ne hi]
      refine (hh i J hJ).2.1 hi ?_
      have := congrFun c i
      rwa [update_of_ne hi] at this
  · have : ∃ i, i ≠ i₀ ∧ J i ≠ K i := by
      by_contra q
      push Not at q
      refine c (funext fun i => ?_)
      rcases eq_or_ne i i₀ with rfl | hi
      · rw [update_self, hK]
      · rw [update_of_ne hi, q i hi]
    obtain ⟨i, hi, hne⟩ := this
    funext l
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    change a i ((e i (J i) : V i) : H i → ℂ) (l i) = 0
    rw [(hh i J hJ).2.2 hi hne]; rfl

def xs (i₀ : Fin r) (e : ∀ i, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V i)) ℂ (V i))
    (c : (∀ i, Module.Basis.ofVectorSpaceIndex ℂ (V i)) →₀ ℂ) (j : Module.Basis.ofVectorSpaceIndex ℂ (V i₀))
    (K : ∀ i, Module.Basis.ofVectorSpaceIndex ℂ (V i)) : H i₀ → ℂ :=
  ∑ J ∈ c.support with update J i₀ j = K, c J • (e i₀ (J i₀) : H i₀ → ℂ)

theorem xs_mem_component (i₀ : Fin r) (e : ∀ i, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V i)) ℂ (V i)) (c j K) :
    xs i₀ e c j K ∈ V i₀ :=
  Submodule.sum_mem _ fun J _ => Submodule.smul_mem _ _ (e i₀ (J i₀)).2

theorem slice (i₀ : Fin r) (hs : ∀ i, i ≠ i₀ → IsSimpleUnderOperators (V i) (𝒪 i)) {U : Submodule ℂ ((∀ i, H i) → ℂ)}
    (hU : ∀ b ∈ gens 𝒪, ∀ x ∈ U, b x ∈ U) (e : ∀ i, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V i)) ℂ (V i))
    (c : (∀ i, Module.Basis.ofVectorSpaceIndex ℂ (V i)) →₀ ℂ) (hu : (c.sum fun J d => d • bE e J) ∈ U)
    (j) (K : ∀ i, Module.Basis.ofVectorSpaceIndex ℂ (V i)) (hK : K i₀ = j)
    (w : ∀ i, H i → ℂ) (hw : ∀ i, i ≠ i₀ → w i ∈ V i) : L i₀ w (xs i₀ e c j K) ∈ U := by
  obtain ⟨P, hP, h⟩ := exists_operator_basis_slice (𝒪 := 𝒪) i₀ hs e c.support j K hK w hw
  have t := stable_of_mem_operatorAlgebra hU P hP _ hu
  convert t using 1
  rw [Finsupp.sum, map_sum, xs, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [show P (c J • bE e J) = c J • P (bE e J) from map_smul P _ _, h J hJ]
  split_ifs
  · rw [map_smul]
  · rw [smul_zero]

theorem decomp (i₀ : Fin r) (e : ∀ i, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V i)) ℂ (V i))
    (c : (∀ i, Module.Basis.ofVectorSpaceIndex ℂ (V i)) →₀ ℂ) (j) :
    (c.sum fun J d => d • bE e J) = ∑ K ∈ c.support.image (fun J => update J i₀ j),
      L i₀ (fun i => (e i (K i) : H i → ℂ)) (xs i₀ e c j K) := by
  rw [Finsupp.sum, ← Finset.sum_fiberwise_of_maps_to (g := fun J => update J i₀ j)
    (t := c.support.image (fun J => update J i₀ j)) (fun J hJ => Finset.mem_image_of_mem _ hJ)]
  refine Finset.sum_congr rfl fun K hK => ?_
  rw [xs, map_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [map_smul, L_apply, bE]
  congr 2
  funext i
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [update_self]
  · rw [update_of_ne hi, ← (Finset.mem_filter.1 hJ).2, update_of_ne hi]
end InducedModule.StableSubspacesSchur
end
end
section
open scoped Classical
open Function
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.StableSubspacesSchur
open AutomorphicRepresentation (prods)
open InducedModule.JacobsonDensityTensor
variable {r : ℕ} {H : Fin r → Type} {V : ∀ i, Submodule ℂ (H i → ℂ)} {𝒪 : ∀ i, Set ((H i → ℂ) →ₗ[ℂ] (H i → ℂ))}

theorem stab_prods (h : ∀ i, ∀ a ∈ 𝒪 i, ∀ x ∈ V i, a x ∈ V i) :
    ∀ b ∈ gens 𝒪, ∀ x ∈ prods (fun i => (V i : Set (H i → ℂ))), b x ∈ prods (fun i => (V i : Set (H i → ℂ))) := by
  rintro _ ⟨i, a, ha, rfl⟩ x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    have : inVar i a (fun y => ∏ i, φ i (y i)) = pr (update φ i (a (φ i))) := inVar_product i a φ
    rw [this]
    refine Submodule.subset_span ⟨_, fun j => ?_, rfl⟩
    by_cases hj : j = i
    · subst hj; simpa using h j a ha _ (hφ j)
    · simpa [hj] using hφ j
  | zero => simp
  | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
  | smul c x _ hx => simpa using Submodule.smul_mem _ c hx

theorem prods_mono {V' : ∀ i, Submodule ℂ (H i → ℂ)} (h : ∀ i, V i ≤ V' i) :
    prods (fun i => (V i : Set (H i → ℂ))) ≤ prods (fun i => (V' i : Set (H i → ℂ))) :=
  Submodule.span_mono fun _ ⟨φ, hφ, e⟩ => ⟨φ, fun i => h i (hφ i), e⟩

def sl (i₀ : Fin r) (V : ∀ i, Submodule ℂ (H i → ℂ)) (U : Submodule ℂ ((∀ i, H i) → ℂ)) : Submodule ℂ (H i₀ → ℂ) :=
  V i₀ ⊓ ⨅ w : {w : ∀ i, H i → ℂ // ∀ i, i ≠ i₀ → w i ∈ V i}, U.comap (L i₀ w.1)

theorem mem_sl {i₀ : Fin r} {U : Submodule ℂ ((∀ i, H i) → ℂ)} {x} :
    x ∈ sl i₀ V U ↔ x ∈ V i₀ ∧ ∀ w : ∀ i, H i → ℂ, (∀ i, i ≠ i₀ → w i ∈ V i) → L i₀ w x ∈ U := by
  simp [sl, Submodule.mem_iInf]

theorem sl_stab {i₀ : Fin r} {U : Submodule ℂ ((∀ i, H i) → ℂ)} (st : ∀ a ∈ 𝒪 i₀, ∀ x ∈ V i₀, a x ∈ V i₀)
    (hU : ∀ b ∈ gens 𝒪, ∀ x ∈ U, b x ∈ U) : ∀ a ∈ 𝒪 i₀, ∀ x ∈ sl i₀ V U, a x ∈ sl i₀ V U := fun a ha x hx => by
  obtain ⟨h1, h2⟩ := mem_sl.1 hx
  refine mem_sl.2 ⟨st a ha x h1, fun w hw => ?_⟩
  have t := hU _ ⟨i₀, a, ha, rfl⟩ _ (h2 w hw)
  rw [L_apply, inVar_product, update_idem, update_self] at t
  exact t

theorem sl_ne {i₀ : Fin r} {U : Submodule ℂ ((∀ i, H i) → ℂ)} (lt : U < prods fun i => (V i : Set (H i → ℂ))) :
    sl i₀ V U ≠ V i₀ := fun e => lt.not_ge (Submodule.span_le.2 (by
  rintro _ ⟨φ, hφ, rfl⟩
  have := (mem_sl.1 (e ▸ hφ i₀ : φ i₀ ∈ sl i₀ V U)).2 φ fun i _ => hφ i
  rw [L_apply, update_eq_self] at this
  exact this))

theorem le_up {i₀ : Fin r} (hs : ∀ i, i ≠ i₀ → IsSimpleUnderOperators (V i) (𝒪 i)) {U : Submodule ℂ ((∀ i, H i) → ℂ)}
    (lt : U ≤ prods fun i => (V i : Set (H i → ℂ))) (hU : ∀ b ∈ gens 𝒪, ∀ x ∈ U, b x ∈ U) (ne : V i₀ ≠ ⊥) :
    U ≤ prods fun i => ((update V i₀ (sl i₀ V U) i : Submodule ℂ (H i → ℂ)) : Set (H i → ℂ)) := fun u hu => by
  let e : ∀ i, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V i)) ℂ (V i) := fun i => Module.Basis.ofVectorSpace ℂ (V i)
  have uW := lt hu
  rw [prods_eq e] at uW
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 uW
  have : Nontrivial (V i₀) := Submodule.nontrivial_iff_ne_bot.2 ne
  obtain ⟨j⟩ := (e i₀).index_nonempty
  rw [decomp i₀ e c j]
  refine Submodule.sum_mem _ fun K hK => Submodule.subset_span ⟨_, fun i => ?_, rfl⟩
  obtain ⟨J, -, rfl⟩ := Finset.mem_image.1 hK
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [update_self]
    change _ ∈ (update V i (sl i V U) i : Submodule ℂ (H i → ℂ))
    rw [update_self]
    exact mem_sl.2 ⟨xs_mem_component _ e _ _ _, fun w hw => slice i hs hU e c hu j _ (update_self ..) w hw⟩
  · rw [update_of_ne hi]
    change _ ∈ (update V i₀ (sl i₀ V U) i : Submodule ℂ (H i → ℂ))
    rw [update_of_ne hi]
    exact (e i _).2

theorem up_ne {i₀ : Fin r} {R₀ : Submodule ℂ (H i₀ → ℂ)} (lt : R₀ < V i₀) (hs : ∀ i, i ≠ i₀ → V i ≠ ⊥) :
    (prods fun i => ((update V i₀ R₀ i : Submodule ℂ (H i → ℂ)) : Set (H i → ℂ))) ≠ prods fun i => (V i : Set (H i → ℂ)) := by
  intro eq
  obtain ⟨v, vV, vR⟩ := SetLike.exists_of_lt lt
  obtain ⟨f, fv, fR⟩ := Submodule.exists_le_ker_of_notMem vR
  have ne : ∀ i, V i ≠ ⊥ := fun i => by
    rcases eq_or_ne i i₀ with rfl | hi
    · exact fun e => vR (by have := e ▸ vV; simp [(Submodule.mem_bot ℂ).1 this])
    · exact hs i hi
  have ex : ∀ i, ∃ w ∈ V i, ∃ y, w y ≠ 0 := fun i => by
    obtain ⟨w, hw, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne i)
    exact ⟨w, hw, Function.ne_iff.1 h0⟩
  choose w hw h hh using ex
  let Λ : ((∀ i, H i) → ℂ) →ₗ[ℂ] ℂ := f ∘ₗ LinearMap.funLeft ℂ ℂ (update h i₀)
  have ev (φ : ∀ i, H i → ℂ) : Λ (pr φ) = (∏ i ∈ Finset.univ.erase i₀, φ i (h i)) * f (φ i₀) := by
    have : (LinearMap.funLeft ℂ ℂ (update h i₀)) (pr φ) = (∏ i ∈ Finset.univ.erase i₀, φ i (h i)) • φ i₀ := funext fun y => by
      rw [LinearMap.funLeft_apply, pr_eq_mul_prod_erase i₀, update_self, Pi.smul_apply, smul_eq_mul, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]
    simp only [Λ, LinearMap.comp_apply, this, map_smul, smul_eq_mul]
  have z : ∀ u ∈ prods fun i => ((update V i₀ R₀ i : Submodule ℂ (H i → ℂ)) : Set (H i → ℂ)), Λ u = 0 := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨φ, hφ, rfl⟩ := hx
      have t : φ i₀ ∈ R₀ := by simpa using hφ i₀
      have := ev φ
      rw [fR t, mul_zero] at this
      exact this
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  have m : pr (update w i₀ v) ∈ prods fun i => (V i : Set (H i → ℂ)) := Submodule.subset_span ⟨_, fun i => by
    rcases eq_or_ne i i₀ with rfl | hi
    · simpa using vV
    · simpa [update_of_ne hi] using hw i, rfl⟩
  rw [← eq] at m
  have := ev (update w i₀ v)
  rw [z _ m, update_self] at this
  refine (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i hi => ?_) fv) this.symm
  rw [update_of_ne (Finset.ne_of_mem_erase hi)]
  exact hh i
end InducedModule.StableSubspacesSchur
namespace InducedModule
open AutomorphicRepresentation (prods)
theorem tensorUniqueMaximalStable_holds : TensorUniqueMaximalStable := by
  intro r H V 𝒪 i₀ ⟨st, R₀, lt, mx⟩ hs
  have ne : V i₀ ≠ ⊥ := (lt_of_le_of_lt bot_le lt).ne'
  have mono : (prods fun i => ((Function.update V i₀ R₀ i : Submodule ℂ (H i → ℂ)) : Set (H i → ℂ))) ≤
      prods fun i => (V i : Set (H i → ℂ)) := StableSubspacesSchur.prods_mono fun i => by
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [Function.update_self]; exact lt.le
    · rw [Function.update_of_ne hi]
  refine ⟨StableSubspacesSchur.stab_prods fun i => ?_, _, lt_of_le_of_ne mono (StableSubspacesSchur.up_ne lt fun i hi => (hs i hi).1), fun U hU sU => ?_⟩
  · intro a ha x hx
    rcases eq_or_ne i i₀ with rfl | hi
    · exact st a ha x hx
    · exact (hs i hi).2.1 a ha x hx
  · have l : StableSubspacesSchur.sl i₀ V U ≤ R₀ := mx _ (lt_of_le_of_ne (fun x hx => (StableSubspacesSchur.mem_sl.1 hx).1) (StableSubspacesSchur.sl_ne hU))
      (StableSubspacesSchur.sl_stab st sU)
    exact (StableSubspacesSchur.le_up hs hU.le sU ne).trans (StableSubspacesSchur.prods_mono fun i => by
      rcases eq_or_ne i i₀ with rfl | hi
      · rw [Function.update_self, Function.update_self]; exact l
      · rw [Function.update_of_ne hi, Function.update_of_ne hi])
end InducedModule
end
end
section
end
