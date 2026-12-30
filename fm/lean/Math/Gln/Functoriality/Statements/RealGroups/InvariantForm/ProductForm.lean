import Gln.Functoriality.Statements.Statements.LanglandsQuotients.UnitaryConstituents
section
open Matrix
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TensorHermitianForm
open AutomorphicRepresentation (prods)
section sesq
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
theorem sesquilinear_eq_zero_on_span (f : M → N → ℂ) (a1 : ∀ a a' b, f (a + a') b = f a b + f a' b) (s1 : ∀ (c : ℂ) a b, f (c • a) b = conj c * f a b)
    (a2 : ∀ a b b', f a (b + b') = f a b + f a b') (s2 : ∀ (c : ℂ) a b, f a (c • b) = c * f a b)
    {s : Set M} {t : Set N} (h : ∀ a ∈ s, ∀ b ∈ t, f a b = 0) :
    ∀ a ∈ Submodule.span ℂ s, ∀ b ∈ Submodule.span ℂ t, f a b = 0 := by
  have z1 : ∀ b, f 0 b = 0 := fun b => by simpa using s1 0 0 b
  have z2 : ∀ a, f a 0 = 0 := fun a => by simpa using s2 0 a 0
  intro a ha b hb
  induction ha using Submodule.span_induction with
  | mem a ha =>
    induction hb using Submodule.span_induction with
    | mem b hb => exact h a ha b hb
    | zero => exact z2 a
    | add x y _ _ hx hy => rw [a2, hx, hy, add_zero]
    | smul c x _ hx => rw [s2, hx, mul_zero]
  | zero => exact z1 b
  | add x y _ _ hx hy => rw [a1, hx, hy, add_zero]
  | smul c x _ hx => rw [s1, hx, mul_zero]
end sesq
section gs
variable {X : Type} [AddCommGroup X] [Module ℂ X] {S : Submodule ℂ X} {b : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ}
theorem gs (hb : PosOn S b) (A : Finset X) (hA : ∀ a ∈ A, a ∈ S) :
    ∃ E : Finset X, (∀ e ∈ E, e ∈ S) ∧ (∀ e ∈ E, b e e = 1) ∧ (∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → b e e' = 0) ∧
      ∀ a ∈ A, a ∈ Submodule.span ℂ (E : Set X) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert v A hv ih =>
    obtain ⟨E, e1, e2, e3, e4⟩ := ih fun a ha => hA a (Finset.mem_insert_of_mem ha)
    have vS : v ∈ S := hA v (Finset.mem_insert_self _ _)
    set w : X := v - ∑ e ∈ E, b e v • e with hw
    have wS : w ∈ S := S.sub_mem vS (S.sum_mem fun e he => S.smul_mem _ (e1 e he))
    have o1 : ∀ e ∈ E, b e w = 0 := fun e he => by
      rw [hw, map_sub, map_sum, Finset.sum_eq_single e]
      · simp [e2 e he]
      · intro e' h' ne
        simp [e3 e he e' h' ne.symm]
      · exact fun h => absurd he h
    have vw : v = w + ∑ e ∈ E, b e v • e := by rw [hw]; abel
    have sp : ∑ e ∈ E, b e v • e ∈ Submodule.span ℂ (E : Set X) :=
      Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (Submodule.subset_span he)
    by_cases w0 : w = 0
    · refine ⟨E, e1, e2, e3, fun a ha => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rw [vw, w0, zero_add]; exact sp
      · exact e4 a ha
    have rp := hb.2 w wS w0
    have rr : b w w = ((b w w).re : ℂ) := by
      exact (Complex.conj_eq_iff_re.1 (hb.1 w wS w wS).symm).symm
    set ρ : ℝ := (b w w).re with hρ
    have sq : (0 : ℝ) < √ρ := Real.sqrt_pos.2 rp
    set c : ℂ := (((√ρ)⁻¹ : ℝ) : ℂ) with hc
    have cc : conj c * c * ρ = 1 := by
      rw [hc, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have : (√ρ)⁻¹ * (√ρ)⁻¹ * ρ = 1 := by
        nth_rw 3 [← Real.mul_self_sqrt rp.le]
        field_simp
      rw [this]; simp
    have c0 : c ≠ 0 := fun h => by simp [h] at cc
    refine ⟨insert (c • w) E, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact S.smul_mem _ wS
      · exact e1 e he
    · intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [rr, ← cc]; ring_nf
      · exact e2 e he
    · have o2 : ∀ e ∈ E, b e (c • w) = 0 := fun e he => by simp [o1 e he]
      have o3 : ∀ e ∈ E, b (c • w) e = 0 := fun e he => by
        rw [hb.1 _ (S.smul_mem _ wS) e (e1 e he), o2 e he, map_zero]
      intro e he e' he' ne
      rcases Finset.mem_insert.1 he with rfl | he
      · rcases Finset.mem_insert.1 he' with rfl | he'
        · exact absurd rfl ne
        · exact o3 e' he'
      · rcases Finset.mem_insert.1 he' with rfl | he'
        · exact o2 e he
        · exact e3 e he e' he' ne
    · have mono : Submodule.span ℂ (E : Set X) ≤ Submodule.span ℂ (↑(insert (c • w) E) : Set X) :=
        Submodule.span_mono (by simp)
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · have wm : w ∈ Submodule.span ℂ (↑(insert (c • w) E) : Set X) := by
          have : c • w ∈ Submodule.span ℂ (↑(insert (c • w) E) : Set X) :=
            Submodule.subset_span (by simp)
          simpa [smul_smul, c0] using Submodule.smul_mem _ c⁻¹ this
        rw [vw]; exact Submodule.add_mem _ wm (mono sp)
      · exact mono (e4 a ha)
end gs
end InducedModule.TensorHermitianForm
end
end
section
open Matrix
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TensorHermitianForm
open AutomorphicRepresentation (prods)
section prd
variable {r : ℕ} {H : Fin r → Type}
def productFunction (φ : ∀ i, H i → ℂ) : (∀ i, H i) → ℂ := fun y => ∏ i, φ i (y i)
def productMultilinear : MultilinearMap ℂ (fun i => H i → ℂ) ((∀ i, H i) → ℂ) :=
  MultilinearMap.pi fun l => (MultilinearMap.mkPiAlgebra ℂ (Fin r) ℂ).compLinearMap fun i => LinearMap.proj (l i)
theorem productMultilinear_ap (φ : ∀ i, H i → ℂ) : productMultilinear φ = productFunction φ := by
  funext l; simp [productMultilinear, productFunction]
theorem prd_mem_prods {V : ∀ i, Set (H i → ℂ)} {φ : ∀ i, H i → ℂ} (h : ∀ i, φ i ∈ V i) : productFunction φ ∈ prods V :=
  Submodule.subset_span ⟨φ, h, rfl⟩
theorem prd_mem_prods_of_mem_span (E : ∀ i, Set (H i → ℂ)) (φ : ∀ i, H i → ℂ) (h : ∀ i, φ i ∈ Submodule.span ℂ (E i)) :
    productFunction φ ∈ prods E := by
  have k (T : Finset (Fin r)) : ∀ φ : ∀ i, H i → ℂ, (∀ i ∈ T, φ i ∈ Submodule.span ℂ (E i)) → (∀ i ∉ T, φ i ∈ E i) →
      productFunction φ ∈ prods E := by
    induction T using Finset.induction_on with
    | empty => exact fun φ _ h => prd_mem_prods fun i => h i (by simp)
    | insert i T hi ih =>
      intro φ h1 h2
      have key : ∀ u ∈ Submodule.span ℂ (E i), productMultilinear (Function.update φ i u) ∈ prods E := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem u hu =>
          rw [productMultilinear_ap]
          refine ih _ (fun j hj => ?_) (fun j hj => ?_)
          · have : j ≠ i := fun e => hi (e ▸ hj)
            rw [Function.update_of_ne this]; exact h1 j (Finset.mem_insert_of_mem hj)
          · by_cases e : j = i
            · subst e; simpa using hu
            · rw [Function.update_of_ne e]; exact h2 j (by simp [e, hj])
        | zero => rw [MultilinearMap.map_update_zero]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => rw [MultilinearMap.map_update_add]; exact Submodule.add_mem _ hx hy
        | smul c x _ hx => rw [MultilinearMap.map_update_smul]; exact Submodule.smul_mem _ _ hx
      have := key (φ i) (h1 i (Finset.mem_insert_self _ _))
      rwa [Function.update_eq_self, productMultilinear_ap] at this
  exact k Finset.univ φ (fun i _ => h i) (fun i hi => absurd (Finset.mem_univ i) hi)
theorem fin_sets {V : ∀ i, Set (H i → ℂ)} {a} (h : a ∈ prods V) :
    ∃ A : ∀ i, Finset (H i → ℂ), (∀ i, ∀ x ∈ A i, x ∈ V i) ∧ a ∈ prods fun i => (A i : Set (H i → ℂ)) := by
  have mono {A A' : ∀ i, Finset (H i → ℂ)} (l : ∀ i, A i ⊆ A' i) :
      prods (fun i => (A i : Set (H i → ℂ))) ≤ prods fun i => (A' i : Set (H i → ℂ)) :=
    Submodule.span_mono fun _ ⟨φ, h1, h2⟩ => ⟨φ, fun i => l i (h1 i), h2⟩
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨φ, h1, rfl⟩ := ha
    exact ⟨fun i => {φ i}, fun i x hx => by rw [Finset.mem_singleton.1 hx]; exact h1 i,
      prd_mem_prods (φ := φ) fun i => by simp⟩
  | zero => exact ⟨fun _ => ∅, by simp, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨A, a1, a2⟩ := hx
    obtain ⟨A', b1, b2⟩ := hy
    refine ⟨fun i => A i ∪ A' i, fun i x hx => ?_, Submodule.add_mem _
      (mono (fun i => Finset.subset_union_left) a2) (mono (fun i => Finset.subset_union_right) b2)⟩
    rcases Finset.mem_union.1 hx with h | h
    exacts [a1 i x h, b1 i x h]
  | smul c x _ hx =>
    obtain ⟨A, a1, a2⟩ := hx
    exact ⟨A, a1, Submodule.smul_mem _ _ a2⟩
end prd
section form
variable {r : ℕ} {H : Fin r → Type} [∀ i, Nonempty (H i)]
theorem ex_fun (c : ∀ i, (H i → ℂ) →ₗ[ℂ] ℂ) : ∃ l : ((∀ i, H i) → ℂ) →ₗ[ℂ] ℂ, ∀ φ, l (productFunction φ) = ∏ i, c i (φ i) := by
  obtain ⟨TT, e⟩ := LocalHarmonicAnalysis.Lr.P.exists_tensor_operator_pi (X := H) fun i => (LinearMap.pi fun _ => c i)
  let y : ∀ i, H i := fun i => Classical.arbitrary _
  refine ⟨LinearMap.proj y ∘ₗ TT, fun φ => ?_⟩
  have := congrFun (e φ) y
  change TT (fun l => ∏ i, φ i (l i)) y = _
  simpa using this
variable (S : ∀ i, Submodule ℂ (H i → ℂ)) (b : ∀ i, (H i → ℂ) →ₗ⋆[ℂ] (H i → ℂ) →ₗ[ℂ] ℂ)
abbrev ProductIndex := ∀ i, S i
def ell (φ : ∀ i, H i → ℂ) : ((∀ i, H i) → ℂ) →ₗ[ℂ] ℂ := (ex_fun fun i => b i (φ i)).choose
theorem ell_prd_eq_prod (φ ψ : ∀ i, H i → ℂ) : ell b φ (productFunction ψ) = ∏ i, b i (φ i) (ψ i) :=
  (ex_fun fun i => b i (φ i)).choose_spec ψ
def productLinearCombination : (ProductIndex S →₀ ℂ) →ₗ[ℂ] ((∀ i, H i) → ℂ) := Finsupp.linearCombination ℂ fun ψ : ProductIndex S => productFunction fun i => (ψ i).1
abbrev PS := prods fun i => (S i : Set (H i → ℂ))
theorem exists_productLinearCombination_eq : ∀ a ∈ PS S, ∃ c, productLinearCombination S c = a := by
  intro a ha
  have : PS S ≤ LinearMap.range (productLinearCombination S) := Submodule.span_le.2 (by
    rintro _ ⟨φ, h, rfl⟩
    exact ⟨Finsupp.single (fun i => ⟨φ i, h i⟩) 1, by simp [productLinearCombination]; rfl⟩)
  exact this ha
theorem ex_sec : ∃ q : ((∀ i, H i) → ℂ) →ₗ[ℂ] (ProductIndex S →₀ ℂ), ∀ a ∈ PS S, productLinearCombination S (q a) = a := by
  let R := LinearMap.range (productLinearCombination S)
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective R.subtype (by simp)
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective ((productLinearCombination S).rangeRestrict) (LinearMap.range_rangeRestrict _)
  refine ⟨s ∘ₗ p, fun a ha => ?_⟩
  obtain ⟨c, rfl⟩ := exists_productLinearCombination_eq S a ha
  have e1 : p (productLinearCombination S c) = ⟨productLinearCombination S c, c, rfl⟩ := LinearMap.congr_fun hp ⟨productLinearCombination S c, c, rfl⟩
  have e2 := LinearMap.congr_fun hs ⟨productLinearCombination S c, c, rfl⟩
  rw [LinearMap.comp_apply, e1]
  exact congrArg Subtype.val e2
def cF : (ProductIndex S →₀ ℂ) →ₗ⋆[ℂ] ((∀ i, H i) → ℂ) →ₗ[ℂ] ℂ where
  toFun c := c.sum fun ψ z => conj z • ell b fun i => (ψ i).1
  map_add' c d := Finsupp.sum_add_index' (by simp) (by intro _ _ _; simp [add_smul])
  map_smul' z c := by
    rw [Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
    simp [mul_smul]
theorem cF_apply₂ (c : ProductIndex S →₀ ℂ) (a) : cF S b c a = c.sum fun ψ z => conj z * ell b (fun i => (ψ i).1) a := by
  simp [cF, Finsupp.sum, LinearMap.sum_apply]
variable {S b}
theorem ex_form (hb : ∀ i, PosOn (S i) (b i)) : ∃ B : ((∀ i, H i) → ℂ) →ₗ⋆[ℂ] ((∀ i, H i) → ℂ) →ₗ[ℂ] ℂ,
    ∀ φ ψ : ∀ i, H i → ℂ, (∀ i, φ i ∈ S i) → (∀ i, ψ i ∈ S i) → B (productFunction φ) (productFunction ψ) = ∏ i, b i (φ i) (ψ i) := by
  obtain ⟨q, hq⟩ := ex_sec S
  refine ⟨(cF S b).comp q, fun φ ψ h1 h2 => ?_⟩
  have e := congrArg (ell b ψ) (hq _ (prd_mem_prods (V := fun i => (S i : Set (H i → ℂ))) h1))
  rw [ell_prd_eq_prod] at e
  have e' : ∏ i, b i (φ i) (ψ i) = conj (∏ i, b i (ψ i) (φ i)) := by
    rw [map_prod]; exact Finset.prod_congr rfl fun i _ => (hb i).1 _ (h1 i) _ (h2 i)
  rw [e', ← e, LinearMap.comp_apply, cF_apply₂, productLinearCombination, Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum, Finsupp.sum,
    map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, smul_eq_mul, map_mul, ell_prd_eq_prod, ell_prd_eq_prod, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (hb i).1 _ (x i).2 _ (h2 i)
end form
section pos
variable {r : ℕ} {H : Fin r → Type} {S : ∀ i, Submodule ℂ (H i → ℂ)} {b : ∀ i, (H i → ℂ) →ₗ⋆[ℂ] (H i → ℂ) →ₗ[ℂ] ℂ}
  {B : ((∀ i, H i) → ℂ) →ₗ⋆[ℂ] ((∀ i, H i) → ℂ) →ₗ[ℂ] ℂ}
theorem herm (hb : ∀ i, PosOn (S i) (b i))
    (hB : ∀ φ ψ : ∀ i, H i → ℂ, (∀ i, φ i ∈ S i) → (∀ i, ψ i ∈ S i) → B (productFunction φ) (productFunction ψ) = ∏ i, b i (φ i) (ψ i)) :
    ∀ a ∈ PS S, ∀ c ∈ PS S, B a c = conj (B c a) := fun a ha c hc =>
  sub_eq_zero.1 (sesquilinear_eq_zero_on_span (fun a c => B a c - conj (B c a)) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by
      rintro _ ⟨φ, h1, rfl⟩ _ ⟨ψ, h2, rfl⟩
      change B (productFunction φ) (productFunction ψ) - conj (B (productFunction ψ) (productFunction φ)) = 0
      rw [hB φ ψ h1 h2, hB ψ φ h2 h1, map_prod, sub_eq_zero]
      exact Finset.prod_congr rfl fun i _ => (hb i).1 _ (h1 i) _ (h2 i)) a ha c hc)
theorem pos (hb : ∀ i, PosOn (S i) (b i))
    (hB : ∀ φ ψ : ∀ i, H i → ℂ, (∀ i, φ i ∈ S i) → (∀ i, ψ i ∈ S i) → B (productFunction φ) (productFunction ψ) = ∏ i, b i (φ i) (ψ i))
    (a) (ha : a ∈ PS S) (h0 : a ≠ 0) : 0 < (B a a).re := by
  obtain ⟨A, a1, a2⟩ := fin_sets ha
  choose E e1 e2 e3 e4 using fun i => gs (hb i) (A i) (a1 i)
  have m1 : a ∈ prods fun i => (E i : Set (H i → ℂ)) := by
    refine (Submodule.span_le.2 ?_ : prods (fun i => (A i : Set (H i → ℂ))) ≤ _) a2
    rintro _ ⟨φ, h1, rfl⟩
    exact prd_mem_prods_of_mem_span _ φ fun i => e4 i _ (h1 i)
  let P := Fintype.piFinset E
  have m2 : a ∈ Submodule.span ℂ (productFunction '' (P : Set (∀ i, H i → ℂ))) := by
    have e : productFunction '' (P : Set (∀ i, H i → ℂ)) = {Φ | ∃ φ : ∀ i, H i → ℂ, (∀ i, φ i ∈ (E i : Set (H i → ℂ))) ∧ Φ = fun y => ∏ i, φ i (y i)} := by
      ext f
      constructor
      · rintro ⟨φ, h, rfl⟩
        exact ⟨φ, fun i => Fintype.mem_piFinset.1 h i, rfl⟩
      · rintro ⟨φ, h, rfl⟩
        exact ⟨φ, Fintype.mem_piFinset.2 h, rfl⟩
    rw [e]; exact m1
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℂ).1 m2
  have mS : ∀ φ ∈ P, ∀ i, φ i ∈ S i := fun φ h i => e1 i _ (Fintype.mem_piFinset.1 h i)
  have dl : ∀ φ : P, ∀ ψ : P, B (productFunction φ.1) (productFunction ψ.1) = if φ = ψ then 1 else 0 := fun φ ψ => by
    rw [hB φ.1 ψ.1 (mS φ.1 φ.2) (mS ψ.1 ψ.2)]
    split_ifs with e
    · subst e
      exact Finset.prod_eq_one fun i _ => e2 i _ (Fintype.mem_piFinset.1 φ.2 i)
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun h => e (Subtype.ext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (e3 i _ (Fintype.mem_piFinset.1 φ.2 i) _ (Fintype.mem_piFinset.1 ψ.2 i) hi)
  have val : B (∑ φ : P, d φ • productFunction φ.1) (∑ φ : P, d φ • productFunction φ.1) = ((∑ φ : P, Complex.normSq (d φ) : ℝ) : ℂ) := by
    simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, dl]
    push_cast
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
    simp [mul_comm]
  rw [val, Complex.ofReal_re]
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra hc
    have hc' : ∀ i, d i = 0 := fun i => by_contra fun h => hc ⟨i, h⟩
    exact h0 (by simp [hc'])
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.2 hi⟩
end pos
end InducedModule.TensorHermitianForm
end
end
