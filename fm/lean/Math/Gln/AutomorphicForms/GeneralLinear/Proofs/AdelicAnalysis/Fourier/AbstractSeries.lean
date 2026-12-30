import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open Complex Filter
open scoped ComplexConjugate Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicFourierSeries

variable {V Λ : Type} [TopologicalSpace V] [AddCommGroup Λ] (χ : Λ → V → ℂ)

structure Chr : Prop where
  c : ∀ ξ, Continuous (χ ξ)
  zero : ∀ x, χ 0 x = 1
  add : ∀ ξ η x, χ (ξ + η) x = χ ξ x * χ η x
  nrm : ∀ ξ x, ‖χ ξ x‖ = 1

structure Mean (m : (V → ℂ) → ℂ) : Prop where
  add : ∀ F G, Continuous F → Continuous G → m (fun x => F x + G x) = m F + m G
  smul : ∀ (c : ℂ) F, m (fun x => c * F x) = c * m F
  le : ∀ F C, (∀ x, ‖F x‖ ≤ C) → ‖m F‖ ≤ C
  cj : ∀ F, m (fun x => conj (F x)) = conj (m F)

variable {χ} in
theorem Chr.cj (h : Chr χ) (ξ : Λ) (x : V) : conj (χ ξ x) = χ (-ξ) x := by
  have h1 : χ ξ x * χ (-ξ) x = 1 := by rw [← h.add, add_neg_cancel, h.zero]
  have h2 : χ ξ x * conj (χ ξ x) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.nrm]; simp
  have h0 : χ ξ x ≠ 0 := fun e => by rw [e, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ h0 (h2.trans h1.symm)

def CharacterEvaluationMap (x : V) : Λ → ℂ := fun ξ => χ ξ x
abbrev XX : Type := Set.range (CharacterEvaluationMap χ)
def pr (x : V) : XX χ := ⟨CharacterEvaluationMap χ x, x, rfl⟩

theorem continuous_characterProjection (hc : ∀ ξ, Continuous (χ ξ)) : Continuous (pr χ) :=
  Continuous.subtype_mk (continuous_pi fun ξ => hc ξ) _

theorem characterProjection_eq_iff {x y : V} : pr χ x = pr χ y ↔ ∀ ξ, χ ξ x = χ ξ y := by
  rw [Subtype.ext_iff]; exact funext_iff

theorem characterProjection_surjective : Function.Surjective (pr χ) := by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩

theorem compact (hc : ∀ ξ, Continuous (χ ξ)) (K : Set V) (hK : IsCompact K)
    (hKs : ∀ x, ∃ y ∈ K, ∀ ξ, χ ξ x = χ ξ y) : CompactSpace (XX χ) := by
  rw [← isCompact_iff_compactSpace]
  have : Set.range (CharacterEvaluationMap χ) = CharacterEvaluationMap χ '' K := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy, h⟩ := hKs x
      exact ⟨y, hy, funext fun ξ => (h ξ).symm⟩
    · exact Set.image_subset_range _ _
  rw [this]; exact hK.image (continuous_pi hc)

theorem lift (hc : ∀ ξ, Continuous (χ ξ)) (K : Set V) (hK : IsCompact K)
    (hKs : ∀ x, ∃ y ∈ K, ∀ ξ, χ ξ x = χ ξ y) (G : V → ℂ) (hG : Continuous G)
    (hi : ∀ x y, (∀ ξ, χ ξ x = χ ξ y) → G x = G y) : ∃ f : C(XX χ, ℂ), ∀ x, f (pr χ x) = G x := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let p : K → XX χ := fun y => pr χ y.1
  have hp : Continuous p := (continuous_characterProjection χ hc).comp continuous_subtype_val
  have hs : Function.Surjective p := by
    intro z
    obtain ⟨x, rfl⟩ := characterProjection_surjective χ z
    obtain ⟨y, hy, h⟩ := hKs x
    exact ⟨⟨y, hy⟩, ((characterProjection_eq_iff χ).2 h).symm⟩
  have hq : Topology.IsQuotientMap p := hp.isClosedMap.isQuotientMap hp hs
  let f : XX χ → ℂ := fun z => G (Function.surjInv (characterProjection_surjective χ) z)
  have hf : ∀ x, f (pr χ x) = G x := fun x =>
    hi _ _ ((characterProjection_eq_iff χ).1 (Function.surjInv_eq (characterProjection_surjective χ) (pr χ x)))
  refine ⟨⟨f, hq.continuous_iff.2 ?_⟩, hf⟩
  have : f ∘ p = G ∘ Subtype.val := funext fun y => hf y.1
  rw [this]; exact hG.comp continuous_subtype_val

def e (ξ : Λ) : C(XX χ, ℂ) := ⟨fun p => p.1 ξ, (continuous_apply ξ).comp continuous_subtype_val⟩
theorem character_characterProjection (ξ : Λ) (x : V) : e χ ξ (pr χ x) = χ ξ x := rfl

theorem continuousMap_ext_characterProjection {a b : C(XX χ, ℂ)} (h : ∀ x, a (pr χ x) = b (pr χ x)) : a = b := by
  ext z; obtain ⟨x, rfl⟩ := characterProjection_surjective χ z; exact h x

variable {χ} in
def AA (h : Chr χ) : StarSubalgebra ℂ C(XX χ, ℂ) where
  carrier := Submodule.span ℂ (Set.range (e χ))
  mul_mem' := by
    intro a b ha hb
    have := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨ξ, rfl⟩, _, ⟨η, rfl⟩, rfl⟩
    exact ⟨ξ + η, continuousMap_ext_characterProjection χ fun x => h.add ξ η x⟩
  one_mem' := Submodule.subset_span ⟨0, continuousMap_ext_characterProjection χ fun x => h.zero x⟩
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, continuousMap_ext_characterProjection χ fun x => h.zero x⟩)
  star_mem' := by
    intro a ha
    refine Submodule.span_induction (p := fun a _ => star a ∈ Submodule.span ℂ (Set.range (e χ))) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨ξ, rfl⟩
      exact Submodule.subset_span ⟨-ξ, continuousMap_ext_characterProjection χ fun x => (h.cj ξ x).symm⟩
    · simp
    · intro x y _ _ hx hy; rw [star_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [star_smul]; exact Submodule.smul_mem _ _ hx

theorem exL {m : (V → ℂ) → ℂ} (hm : Mean m) (hc : ∀ ξ, Continuous (χ ξ)) [CompactSpace (XX χ)] (h : V → ℂ)
    (hh : Continuous h) (C : ℝ) (hC : ∀ x, ‖h x‖ ≤ C) :
    ∃ L : C(XX χ, ℂ) →L[ℂ] ℂ, ∀ a, L a = m fun x => a (pr χ x) * h x := by
  refine ⟨LinearMap.mkContinuous { toFun := fun a => m fun x => a (pr χ x) * h x, map_add' := ?_, map_smul' := ?_ } C ?_,
    fun a => rfl⟩
  · intro a b
    have := hm.add (fun x => a (pr χ x) * h x) (fun x => b (pr χ x) * h x)
      ((a.continuous.comp (continuous_characterProjection χ hc)).mul hh) ((b.continuous.comp (continuous_characterProjection χ hc)).mul hh)
    rw [← this]
    congr 1; funext x; simp [add_mul]
  · intro c a
    rw [RingHom.id_apply, smul_eq_mul, ← hm.smul]
    congr 1; funext x; simp [mul_assoc]
  · intro a
    apply hm.le; intro x
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hC x) (a.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

theorem four_abs {m : (V → ℂ) → ℂ} (hχ : Chr χ) (hm : Mean m) (K : Set V) (hK : IsCompact K)
    (hKs : ∀ x, ∃ y ∈ K, ∀ ξ, χ ξ x = χ ξ y) (mχ : ∀ ξ, ξ ≠ 0 → m (χ ξ) = 0) (m1 : m (χ 0) = 1)
    (mpos : ∀ G : V → ℂ, Continuous G → (∀ x y, (∀ ξ, χ ξ x = χ ξ y) → G x = G y) →
      m (fun x => G x * conj (G x)) = 0 → ∀ x, G x = 0)
    (F : V → ℂ) (hF : Continuous F) (hFi : ∀ x y, (∀ ξ, χ ξ x = χ ξ y) → F x = F y)
    (hs : Summable fun ξ => ‖m fun x => F x * conj (χ ξ x)‖) (x : V) :
    HasSum (fun ξ => m (fun x => F x * conj (χ ξ x)) * χ ξ x) (F x) := by
  classical
  have := compact χ hχ.c K hK hKs
  obtain ⟨fF, hfF⟩ := lift χ hχ.c K hK hKs F hF hFi
  set c : Λ → ℂ := fun ξ => m fun x => F x * conj (χ ξ x) with hcdef
  have he : ∀ ξ, ‖e χ ξ‖ ≤ 1 := fun ξ => (ContinuousMap.norm_le _ zero_le_one).2
    (by rintro ⟨_, x, rfl⟩; exact (hχ.nrm ξ x).le)
  have hsum : Summable fun ξ => c ξ • e χ ξ := Summable.of_norm_bounded hs
    (fun ξ => by rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (he ξ))
  obtain ⟨s, hs'⟩ := hsum
  have hL : ∀ η, ∃ L : C(XX χ, ℂ) →L[ℂ] ℂ, ∀ a, L a = m fun x => a (pr χ x) * conj (χ η x) := fun η =>
    exL χ hm hχ.c _ (continuous_conj.comp (hχ.c η)) 1 (fun x => by rw [RCLike.norm_conj, hχ.nrm])
  choose L hL using hL
  have hLe : ∀ η ξ, L η (e χ ξ) = if ξ = η then 1 else 0 := by
    intro η ξ
    rw [hL]
    have : (fun x => e χ ξ (pr χ x) * conj (χ η x)) = χ (ξ - η) := by
      funext x; rw [character_characterProjection, hχ.cj, sub_eq_add_neg, hχ.add]
    rw [this]
    split_ifs with h
    · rw [h, sub_self, m1]
    · exact mχ _ (sub_ne_zero.2 h)
  have hLs : ∀ η, L η s = c η := by
    intro η
    have h1 := (L η).hasSum hs'
    have h2 : HasSum (fun ξ => L η (c ξ • e χ ξ)) (c η) := by
      convert hasSum_ite_eq η (c η) using 2 with ξ
      rw [map_smul, hLe, smul_eq_mul]
      split_ifs with h <;> simp [h]
    exact h1.unique h2
  have hLF : ∀ η, L η fF = c η := fun η => by rw [hL]; simp only [hfF, hcdef]
  set g := fF - s with hgdef
  have hg : ∀ η, L η g = 0 := by intro η; rw [map_sub, hLF, hLs, sub_self]
  have hgc : Continuous fun x => g (pr χ x) := g.continuous.comp (continuous_characterProjection χ hχ.c)
  obtain ⟨M, hM⟩ := exL χ hm hχ.c (fun x => conj (g (pr χ x))) (continuous_conj.comp hgc) ‖g‖
    (fun x => by rw [RCLike.norm_conj]; exact g.norm_coe_le_norm _)
  have hMe : ∀ ξ, M (e χ ξ) = 0 := by
    intro ξ
    rw [hM]
    have : (fun x => e χ ξ (pr χ x) * conj (g (pr χ x))) = fun x => conj (g (pr χ x) * conj (χ ξ x)) := by
      funext x; simp [character_characterProjection, mul_comm]
    rw [this, hm.cj, ← hL, hg, map_zero]
  have hMA : ∀ a, M a = 0 := by
    intro a
    have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (AA hχ) (by
      intro p q hpq
      have : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
      obtain ⟨ξ, hξ⟩ := Function.ne_iff.1 this
      exact ⟨_, ⟨e χ ξ, Submodule.subset_span ⟨ξ, rfl⟩, rfl⟩, hξ⟩)
    have ha : a ∈ closure ((AA hχ : StarSubalgebra ℂ C(XX χ, ℂ)) : Set C(XX χ, ℂ)) := by
      rw [← StarSubalgebra.topologicalClosure_coe, htop]; trivial
    refine closure_minimal ?_ (isClosed_eq M.continuous continuous_const) ha
    intro b hb
    have hle : Submodule.span ℂ (Set.range (e χ)) ≤ LinearMap.ker M.toLinearMap :=
      Submodule.span_le.2 (by rintro _ ⟨ξ, rfl⟩; exact hMe ξ)
    exact hle hb
  have hz := mpos (fun x => g (pr χ x)) hgc (fun x y h => by rw [(characterProjection_eq_iff χ).2 h])
    (by rw [← hM]; exact hMA g) x
  have h3 := ContinuousMap.hasSum_apply hs' (pr χ x)
  have h4 : s (pr χ x) = F x := by
    rw [← hfF x]
    have : fF (pr χ x) - s (pr χ x) = 0 := hz
    exact (sub_eq_zero.1 this).symm
  rw [h4] at h3
  exact h3

end GeneralLinearForms.Proofs₂.AdelicFourierSeries
