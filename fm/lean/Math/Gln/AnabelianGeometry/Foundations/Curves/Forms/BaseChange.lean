import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.LinearDisjointness

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace FormBaseChange

variable {k Ω F : Type} [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [Algebra k F]
  [IsScalarTower k Ω F]

theorem rep (A E : Subfield k) (hE : ∀ e ∈ E, IsAlgebraic A e) (F₁ : Subfield F)
    (hA : ∀ a ∈ A, algebraMap k F a ∈ F₁) {x : F}
    (hx : x ∈ Subfield.closure ((F₁ : Set F) ∪ algebraMap k F '' (E : Set k))) :
    ∃ (m : ℕ) (s : Fin m → k) (f : Fin m → F), (∀ β, s β ∈ E) ∧ (∀ β, f β ∈ F₁) ∧
      x = ∑ β, s β • f β := by
  set S : Subfield F := E.map (algebraMap k F)
  have halg : ∀ y ∈ (S : Set F), IsAlgebraic F₁ y := by
    rintro _ ⟨e, he, rfl⟩
    let ψ : A →+* F₁ := ((algebraMap k F).comp A.subtype).codRestrict F₁ (fun a => hA a a.2)
    refine PadicSections.G.LinearDisjointnessTransfer.alg_transfer (algebraMap k F) ψ ψ.injective ?_ (hE e he)
    intro r
    rfl
  have hcl : Subfield.closure ((F₁ : Set F) ∪ algebraMap k F '' (E : Set k)) =
      (IntermediateField.adjoin F₁ (S : Set F)).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]
    congr 1
    ext y
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨⟨y, h⟩, rfl⟩
      · exact Or.inr h
    · rintro (⟨⟨a, ha⟩, rfl⟩ | h)
      · exact Or.inl ha
      · exact Or.inr h
  rw [hcl] at hx
  have hx2 : x ∈ (IntermediateField.adjoin F₁ (S : Set F)).toSubalgebra := hx
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at hx2
  have hx3 : x ∈ Submodule.span F₁ (Submonoid.closure (S : Set F) : Set F) := by
    rw [← Algebra.adjoin_eq_span]; exact hx2
  obtain ⟨m, ℓ, g, hg⟩ := Submodule.mem_span_set'.1 hx3
  have hgS : ∀ β, (g β : F) ∈ S := fun β =>
    (Submonoid.closure_le (S := S.toSubmonoid)).2 (fun z hz => hz) (g β).2
  choose s hs hse using fun β => hgS β
  refine ⟨m, s, fun β => (ℓ β : F), hs, fun β => (ℓ β).2, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun β _ => ?_
  show (ℓ β : F) * (g β : F) = _
  rw [← hse β, Algebra.smul_def, mul_comm]


theorem linearIndependent_baseChange_of_algebraic (A E : Subfield k) (hAE : A ≤ E) (hE : ∀ e ∈ E, IsAlgebraic A e) (F₁ : Subfield F)
    (hA : ∀ a ∈ A, algebraMap k F a ∈ F₁)
    (hfree : ∀ (n : ℕ) (x : Fin n → F), (∀ i, x i ∈ F₁) →
      (∀ c : Fin n → k, (∀ i, c i ∈ A) → ∑ i, c i • x i = 0 → ∀ i, c i = 0) → LinearIndependent Ω x)
    {n : ℕ} (x : Fin n → F)
    (hx : ∀ i, x i ∈ Subfield.closure ((F₁ : Set F) ∪ algebraMap k F '' (E : Set k)))
    (hc : ∀ c : Fin n → k, (∀ i, c i ∈ E) → ∑ i, c i • x i = 0 → ∀ i, c i = 0) :
    LinearIndependent Ω x := by
  choose m s f hs hf hxe using fun i => rep A E hE F₁ hA (hx i)
  set T : Set F := ⋃ i, Set.range (f i)
  have hT : T.Finite := Set.finite_iUnion fun i => Set.finite_range _
  set W : Submodule A F := Submodule.span A T
  have : FiniteDimensional A W := FiniteDimensional.span_of_finite A hT
  set b := Module.finBasis A W
  set r := Module.finrank A W
  set w : Fin r → F := fun ρ => (b ρ : F)
  have hW0 : ∀ y ∈ W, y ∈ F₁ := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
      obtain ⟨β, rfl⟩ := hi
      exact hf i β
    | zero => exact F₁.zero_mem
    | add a c _ _ ha hc => exact F₁.add_mem ha hc
    | smul a c _ hc =>
      show (a : k) • c ∈ F₁
      rw [Algebra.smul_def]
      exact F₁.mul_mem (hA a a.2) hc
  have hw0 : ∀ ρ, w ρ ∈ F₁ := fun ρ => hW0 _ (b ρ).2
  have hwA : LinearIndependent A w := b.linearIndependent.map' W.subtype (by
    rw [LinearMap.ker_eq_bot]; exact Subtype.val_injective)
  have hwΩ : LinearIndependent Ω w := by
    refine hfree r w hw0 fun c hcA hsum => ?_
    have := Fintype.linearIndependent_iff.1 hwA (fun ρ => ⟨c ρ, hcA ρ⟩) hsum
    intro ρ
    exact congrArg Subtype.val (this ρ)
  have hfW : ∀ i β, f i β ∈ W := fun i β =>
    Submodule.subset_span (Set.mem_iUnion.2 ⟨i, β, rfl⟩)
  set κ : ∀ i, Fin (m i) → Fin r → A := fun i β ρ => b.repr ⟨f i β, hfW i β⟩ ρ
  have hfexp : ∀ i β, f i β = ∑ ρ, ((κ i β ρ : A) : k) • w ρ := by
    intro i β
    have h2 := congrArg Subtype.val (b.sum_repr ⟨f i β, hfW i β⟩)
    rw [Submodule.coe_sum] at h2
    rw [show f i β = ((⟨f i β, hfW i β⟩ : W) : F) from rfl, ← h2]
    simp only [Submodule.coe_smul]
    rfl
  set ε : Fin n → Fin r → k := fun i ρ => ∑ β, s i β * (κ i β ρ : k)
  have hεE : ∀ i ρ, ε i ρ ∈ E := fun i ρ =>
    E.sum_mem fun β _ => E.mul_mem (hs i β) (hAE (κ i β ρ).2)
  have hxexp : ∀ i, x i = ∑ ρ, ε i ρ • w ρ := by
    intro i
    rw [hxe i]
    simp_rw [hfexp, ε, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
  have hcomb : ∀ a : Fin n → Ω, ∑ i, a i • x i = ∑ ρ, (∑ i, a i * algebraMap k Ω (ε i ρ)) • w ρ := by
    intro a
    simp_rw [hxexp, Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun i _ => ?_
    rw [algebra_compatible_smul Ω (ε i ρ), smul_smul]
  have hcombk : ∀ a : Fin n → k, ∑ i, a i • x i = ∑ ρ, (∑ i, a i * ε i ρ) • w ρ := by
    intro a
    simp_rw [hxexp, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  rw [Fintype.linearIndependent_iff]
  intro ω hω
  have hcoef : ∀ ρ, ∑ i, ω i * algebraMap k Ω (ε i ρ) = 0 := by
    rw [hcomb] at hω
    exact Fintype.linearIndependent_iff.1 hwΩ _ hω
  let v : Fin n → Fin r → E := fun i ρ => ⟨ε i ρ, hεE i ρ⟩
  have hv : LinearIndependent E v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgρ : ∀ ρ, ∑ i, (g i : k) * ε i ρ = 0 := by
      intro ρ
      have := congrFun hg ρ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at this
      have := congrArg Subtype.val this
      simpa using this
    have h0 := hc (fun i => (g i : k)) (fun i => (g i).2) (by
      rw [hcombk]
      simp_rw [hgρ, zero_smul, Finset.sum_const_zero])
    intro i
    exact Subtype.ext (h0 i)
  have := PadicSections.G.LinearDisjointnessTransfer.eq_zero_of_linearIndependent_algebraMap v hv ω (fun ρ => by rw [← hcoef ρ]; rfl)
  exact congrFun this

theorem fm_closure_union_of_le {p : ℕ} (hp : p.Prime) {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharP k p]
    (C : Cv k Ω) (L' M : Subfield k) (hLM : L' ≤ M) (hrad : ∀ c : k, ∃ e : ℕ, c ^ p ^ e ∈ L')
    (F₁ : Subfield C.F) (hF : IsFormOver₂ C L' F₁) :
    IsFormOver₂ C M (Subfield.closure ((F₁ : Set C.F) ∪ (iF C M : Set C.F))) := by
  have hE : ∀ e ∈ M, IsAlgebraic L' e := by
    intro e _
    obtain ⟨n, hn⟩ := hrad e
    refine ⟨Polynomial.X ^ p ^ n - Polynomial.C ⟨_, hn⟩, ?_, ?_⟩
    · exact Polynomial.X_pow_sub_C_ne_zero (pow_pos hp.pos _) _
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      exact sub_self _
  have hA : ∀ a ∈ L', algebraMap k C.F a ∈ F₁ := fun a ha => hF.1 ⟨a, ha, rfl⟩
  have hiF : ((iF C M : Subfield C.F) : Set C.F) = algebraMap k C.F '' (M : Set k) := by
    simp [iF]
  have hk0 : ∀ c ∈ M, algebraMap k C.F c ∈ algebraMap Ω C.F '' (k0 k k Ω : Set Ω) := fun c _ =>
    ⟨algebraMap k Ω c, ⟨c, rfl⟩, (IsScalarTower.algebraMap_apply k Ω C.F c).symm⟩
  refine ⟨fun y hy => Subfield.subset_closure (Or.inr hy), ?_, ?_, ?_⟩
  · rw [← hF.2.1]
    apply le_antisymm
    · rw [Subfield.closure_le]
      rintro y (hy | hy)
      · exact Subfield.subset_closure (Or.inl hy)
      · refine (Subfield.closure_le.2 ?_) hy
        rintro z (hz | hz)
        · exact Subfield.subset_closure (Or.inr hz)
        · rw [hiF] at hz
          obtain ⟨c, hc, rfl⟩ := hz
          exact Subfield.subset_closure (Or.inl (hk0 c hc))
    · apply Subfield.closure_mono
      rintro y (hy | hy)
      · exact Or.inl hy
      · exact Or.inr (Subfield.subset_closure (Or.inl hy))
  · intro n x hx hc
    refine linearIndependent_baseChange_of_algebraic L' M hLM hE F₁ hA hF.2.2.1 x (fun i => ?_) hc
    rw [← hiF]; exact hx i
  · intro V hV h hh hhV
    obtain ⟨n, c, f, hf, rfl⟩ := hF.2.2.2 V hV h hh hhV
    exact ⟨n, c, f, fun i => ⟨Subfield.subset_closure (Or.inl (hf i).1), (hf i).2⟩, rfl⟩

end FormBaseChange

end PadicSections.G.Mv
