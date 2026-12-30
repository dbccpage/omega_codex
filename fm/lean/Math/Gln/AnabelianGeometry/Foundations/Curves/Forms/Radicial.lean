import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Forms.PropertiesStatement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.LocalQuotientStep
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace RadicialOverSeparableClosure

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem um_self_of_prime (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) : IsUniversalDomain p k k Ω := by
  have : CharP K p := hU.1
  have hk : CharP k p := charP_of_injective_algebraMap (algebraMap K k).injective p
  have : IsAlgClosure K k := hU.2.1
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  exact ⟨hk, ⟨inferInstance, inferInstance⟩, hU.2.2.1, hU.2.2.2⟩

theorem rad (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (γ : k) :
    ∃ e : ℕ, γ ^ p ^ e ∈ (separableClosure K k).toSubfield := by
  have : CharP K p := hU.1
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar K p := ExpChar.prime hp
  have : CharP k p := charP_of_injective_algebraMap (algebraMap K k).injective p
  have : ExpChar k p := ExpChar.prime hp
  have : IsAlgClosure K k := hU.2.1
  have : Algebra.IsAlgebraic K k := IsAlgClosure.isAlgebraic
  obtain ⟨n, ⟨y, hy⟩⟩ := IsPurelyInseparable.pow_mem (separableClosure K k) p (x := γ)
  refine ⟨n, ?_⟩
  rw [← hy]
  exact y.2

end RadicialOverSeparableClosure

open RadicialOverSeparableClosure FormFreeSpanning in
theorem spanningAtRationalPoints_of_hypothesis (hUpJ : UpJ) : SpanningAtRationalPoints := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC V hV h hh hhV
  have hC' : (Cv.curveAlgebraicBaseChange k C).IsCurveModel := (hUpJ p K k Ω hp hU C).1 hC
  have hUk : IsUniversalDomain p k k Ω := um_self_of_prime hp hU
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have hk : CharP k p := charP_of_injective_algebraMap (algebraMap K k).injective p
  have hCF : CharP (Cv.curveAlgebraicBaseChange k C).F p :=
    charP_of_injective_algebraMap (algebraMap k (Cv.curveAlgebraicBaseChange k C).F).injective p
  set F1 : Subfield (Cv.curveAlgebraicBaseChange k C).F := C.FunctionSubfieldOver ((separableClosure K k).map (IsScalarTower.toAlgHom K k Ω))
  set L := (separableClosure K k).toSubfield
  obtain ⟨b₂, c₂, hb, hc, hvl, hhc₂⟩ := (gn_holds₃ p K k Ω hp hU C hC).2.2.2 V h hhV
  have hyp249 : C.F₀ ≤ F1 := fun x hx => Subfield.subset_closure (Or.inl hx)
  have hPK : C.F₀ ≤ (Cv.curveAlgebraicBaseChange k C).FunctionSubfieldOver (k0 k k Ω) := fun x hx =>
    Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inl hx)))
  obtain ⟨b, c, hbS, hcS, hcv, hhc⟩ := PadicSections.G.ValueSumLinearDisjoint.exists_mul_unit_eq_mem_adjoin_inter p hp hUk (Cv.curveAlgebraicBaseChange k C) hC' F1 C.F₀
    hyp249 hPK V hV h hh b₂ c₂ hb hc hvl hhc₂
  set T : Set (Cv.curveAlgebraicBaseChange k C).F := (F1 : Set (Cv.curveAlgebraicBaseChange k C).F) ∩ (V.1 : Set (Cv.curveAlgebraicBaseChange k C).F)
  set S := Algebra.adjoin k T with hS
  have hTmon : ∀ z ∈ Submonoid.closure T, z ∈ T := by
    intro z hz
    refine (Submonoid.closure_le (S := (F1.toSubmonoid ⊓ V.1.toSubring.toSubmonoid))).2 ?_ hz
    intro w hw
    exact ⟨hw.1, hw.2⟩
  have hrep : ∀ w ∈ S, ∃ (m : ℕ) (δ : Fin m → k) (g : Fin m → (Cv.curveAlgebraicBaseChange k C).F), (∀ l, g l ∈ T) ∧
      w = ∑ l, δ l • g l := by
    intro w hw
    have hw' : w ∈ Submodule.span k (Submonoid.closure T : Set (Cv.curveAlgebraicBaseChange k C).F) := by
      rw [← Algebra.adjoin_eq_span]
      exact hw
    obtain ⟨m, δ, g, hg⟩ := Submodule.mem_span_set'.1 hw'
    exact ⟨m, δ, fun l => (g l : (Cv.curveAlgebraicBaseChange k C).F), fun l => hTmon _ (g l).2, hg.symm⟩
  obtain ⟨mc, γ, cj, hcj, hceq⟩ := hrep c hcS
  have he : ∀ j, ∃ e : ℕ, γ j ^ p ^ e ∈ L := fun j => rad hp hU (γ j)
  choose e he using he
  set E := ∑ j, e j with hE
  have hmono : ∀ (a : k) (e₁ e₂ : ℕ), e₁ ≤ e₂ → a ^ p ^ e₁ ∈ L → a ^ p ^ e₂ ∈ L := by
    intro a e₁ e₂ h12 ha
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h12
    rw [pow_add, pow_mul]
    exact L.pow_mem ha _
  have hγq : ∀ j, γ j ^ p ^ E ∈ L := fun j =>
    hmono _ _ _ (Finset.single_le_sum (fun i _ => Nat.zero_le (e i)) (Finset.mem_univ j)) (he j)
  set q := p ^ E with hq
  have hq0 : 0 < q := pow_pos hp.pos _
  have hcq : c ^ q = ∑ j, (γ j ^ q) • cj j ^ q := by
    rw [hceq, hq, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_pow]
  have hcqF : c ^ q ∈ F1 := by
    rw [hcq]
    refine F1.sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    refine F1.mul_mem ?_ (F1.pow_mem (hcj j).1 _)
    exact Subfield.subset_closure (Or.inr ⟨algebraMap k Ω (γ j ^ q), ⟨_, hγq j, rfl⟩, rfl⟩)
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hcv
    exact zero_ne_one hcv
  have hcqv : V.1.valuation (c ^ q) = 1 := by rw [map_pow, hcv, one_pow]
  have hcq0 : c ^ q ≠ 0 := pow_ne_zero _ hc0
  have hbq : b * c ^ (q - 1) ∈ S := S.mul_mem hbS (S.pow_mem hcS _)
  obtain ⟨m, δ, g, hg, hbeq⟩ := hrep _ hbq
  have hhq : h = b * c ^ (q - 1) / c ^ q := by
    rw [← hhc, mul_assoc, ← pow_succ', Nat.sub_add_cancel hq0, mul_div_cancel_right₀ _ hcq0]
  refine ⟨m, δ, fun l => g l / c ^ q, fun l => ⟨F1.div_mem (hg l).1 hcqF, ?_⟩, ?_⟩
  · have hinv : (c ^ q)⁻¹ ∈ V.1 := by
      exact (ValuationSubring.valuation_le_one_iff V.1 _).1 (by rw [map_inv₀, hcqv, inv_one])
    show g l / c ^ q ∈ V.1
    rw [div_eq_mul_inv]
    exact V.1.mul_mem _ _ (hg l).2 hinv
  · rw [hhq, hbeq, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_div_assoc]

end PadicSections.G.Mv
