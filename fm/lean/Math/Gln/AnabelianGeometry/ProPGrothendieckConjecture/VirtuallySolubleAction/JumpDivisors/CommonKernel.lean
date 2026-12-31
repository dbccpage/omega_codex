import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.JumpDivisors
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.SplittingSwapLemmas

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Matrix
open scoped Classical
section
variable {A C J : Type} [CommRing A] [Field C] [Fintype J]
def commonKernelOfRows (e : A →+* C) (T : Set (J → A)) : Submodule C (J → C) := ⟨⟨⟨{u | ∀ t ∈ T, (e ∘ t) ⬝ᵥ u = 0}, fun a b t m => by rw [dotProduct_add, a t m, b t m, add_zero]⟩, fun _ _ => dotProduct_zero _⟩,
  fun c u a t m => by rw [dotProduct_smul, a t m, smul_zero]⟩
theorem finrank_jZ_le_and_le_span (e e₀ : A →+* C) (h : ∀ a, e a = 0 → e₀ a = 0) (T : Set (J → A)) : finrank C (commonKernelOfRows e T) ≤ finrank C (commonKernelOfRows e₀ T) ∧
    (finrank C (commonKernelOfRows e T) = finrank C (commonKernelOfRows e₀ T) → commonKernelOfRows e₀ T ≤ Submodule.span C ((e₀ ∘ ·) '' {w | e ∘ w ∈ commonKernelOfRows e T})) := by
  obtain ⟨s, s1, -, s2, s3⟩ := exists_linearIndepOn_extension (K := C) (v := fun t : J → A => e₀ ∘ t) (linearIndepOn_empty _ _) (Set.empty_subset T)
  obtain ⟨b, -, b1, b2, b3⟩ := exists_linearIndepOn_extension s3 (Set.subset_univ s)
  let B := Basis.mk b3 (by
    rw [← (Pi.basisFun C J).span_eq, ← Set.image_eq_range, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact b2 ⟨Pi.single i 1, trivial, by ext k; simp [Pi.single_apply]⟩)
  let σ := (Pi.basisFun C J).indexEquiv B
  let M : Matrix J J A := fun i => σ i
  let F : Submodule C (J → C) := ⨅ i ∈ {i | M i ∈ s}, LinearMap.ker (LinearMap.proj i)
  have mF (f : A →+* C) (u) : u ∈ commonKernelOfRows f s ↔ u ∈ F.comap (toLin' (M.map f)) := by
    simp only [F, Submodule.mem_comap, Submodule.mem_iInf]
    refine ⟨fun o i m => o _ m, fun o t m => ?_⟩
    have := o (σ.symm ⟨t, b1 m⟩) (by simpa [M] using m)
    change (f ∘ (σ (σ.symm _)).1) ⬝ᵥ u = 0 at this
    rwa [σ.apply_symm_apply] at this
  have rk (f : A →+* C) (o : f M.det ≠ 0) : finrank C (commonKernelOfRows f s) = finrank C F := by
    have := (M.map f).invertibleOfIsUnitDet (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact o.isUnit)
    rw [Submodule.ext (mF f)]
    exact (((M.map f).toLinearEquiv' this).ofSubmodule' F).finrank_eq
  have d0 : e₀ M.det ≠ 0 := by
    rw [RingHom.map_det]
    exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (b3.comp σ σ.injective))).ne_zero
  have l1 (f : A →+* C) : commonKernelOfRows f T ≤ commonKernelOfRows f s := fun u o t m => o t (s1 m)
  have l0 : commonKernelOfRows e₀ s ≤ commonKernelOfRows e₀ T := fun u o t m => (Submodule.span_le (p := LinearMap.ker ((dotProductBilin C C).flip u))).2 (by rintro _ ⟨t, m, rfl⟩; exact o t m) (s2 ⟨t, m, rfl⟩)
  have r1 := (rk e (mt (h _) d0)).trans (rk e₀ d0).symm
  rw [l0.antisymm (l1 _)] at r1
  refine ⟨(Submodule.finrank_mono (l1 e)).trans_eq r1, fun o u m => ?_⟩
  rw [Submodule.eq_of_le_of_finrank_eq (l1 e) (o.trans r1.symm), ← Submodule.smul_mem_iff _ d0]
  have : e₀ M.det • u = ∑ i, (M.map e₀ *ᵥ u) i • e₀ ∘ M.adjugateᵀ i := by
    have := congrArg (fun N => e₀.mapMatrix N *ᵥ u) (adjugate_mul M)
    simp only [map_mul, ← mulVec_mulVec] at this
    rw [show e₀.mapMatrix (M.det • (1 : Matrix J J A)) = e₀ M.det • (1 : Matrix J J C) by ext i k; simp [one_apply, apply_ite e₀], smul_mulVec, one_mulVec] at this
    rw [← this]
    ext k
    simp [mulVec, dotProduct, mul_comm]
  rw [this]
  refine sum_mem fun i _ => ?_
  by_cases n : M i ∈ s
  · rw [show (M.map e₀ *ᵥ u) i = 0 from l1 _ m _ n, zero_smul]; exact zero_mem _
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (mF e _).2 ?_, rfl⟩)
  simp only [F, Submodule.mem_comap, Submodule.mem_iInf]
  intro k m
  have := congrArg e (congrFun₂ (mul_adjugate M) k i)
  rw [Matrix.smul_apply, one_apply_ne (by rintro rfl; exact n m), smul_zero, map_zero, Matrix.mul_apply, map_sum] at this
  simpa [mulVec, dotProduct] using this
end
variable {p : ℕ} [Fact p.Prime] {V U J : Type} [Group V] [TopologicalSpace V] [Group U] [TopologicalSpace U] [Fintype J] {S : Set (Pt p V)} {ψ χ : Pt p V} {φ : Pt p V → ℂ_[p]}
theorem mem_cocycles_iff {c : V → ℂ_[p]} : c ∈ ContinuousTwistedCocycles ψ ↔ Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v := by
  refine ⟨fun m => ?_, fun m => Submodule.subset_span m⟩
  induction m using Submodule.span_induction with
  | mem _ a => exact a
  | zero => exact ⟨continuous_const, by simp⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun u v => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
  | smul t _ _ a => exact ⟨a.1.const_smul t, fun u v => by simp only [Pi.smul_apply, a.2, smul_eq_mul]; ring⟩
theorem coboundaries_le_cocycles_of_continuous (c : Continuous ψ) : TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ := (Submodule.span_singleton_le_iff_mem _ _).2 (mem_cocycles_iff.2 ⟨c.sub continuous_const, fun u v => by rw [map_mul]; ring⟩)
theorem ne_zero_of_gp (g : IsGenericPointOf S ψ) (m : φ ∈ BoundedCharacterFunctions p V) (s : χ ∈ S) (c : Continuous χ) (n : φ χ ≠ 0) : φ ψ ≠ 0 := g.2.2 (φ · ≠ 0) ⟨φ, m, ⟨χ, s, c, n⟩, fun _ _ _ => id⟩
theorem eval_sub_one_mem_bf (y : V) : (fun ψ : Pt p V => ψ y - 1) ∈ BoundedCharacterFunctions p V := mem_boundedFunctions_congr (sub_mem (character_apply_mem_boundedFunctions y) (character_apply_mem_boundedFunctions (p := p) (1 : V))) fun _ _ => by simp
theorem ne_one_of_gp (g : IsGenericPointOf S ψ) (s : χ ∈ S) (c : Continuous χ) (n : χ ≠ 1) : ψ ≠ 1 := by
  obtain ⟨y, o⟩ := DFunLike.ne_iff.1 n
  exact fun e => ne_zero_of_gp g (eval_sub_one_mem_bf y) s c (sub_ne_zero.2 o) (by simp [e])
def jM (τ : Pt p V → Pt p U) : Prop := (∀ φ ∈ BoundedCharacterFunctions p U, φ ∘ τ ∈ BoundedCharacterFunctions p V) ∧ ∀ ψ : Pt p V, Continuous ψ → Continuous (τ ψ)
theorem jM_of_twisted_pullback [IsTopologicalGroup V] [CompactSpace U] (f : HasFreeFiniteRankHomology p V) {τ : Pt p V → Pt p U} (j : U → V) {ζ} (z : ζ ∈ FiniteOrderCharacters₂ p U) (c : Continuous j) (e : ∀ Ψ y, τ Ψ y = Ψ (j y) * ζ y) : jM τ :=
  ⟨(boundedRingNoetherianFactorial_holds p V f).2.2.2.2.2 U j τ ζ z c e, fun ψ o => ((o.comp c).mul (IsLocallyConstant.continuous z)).congr fun y => (e ψ y).symm⟩
theorem one_mem_ch : (1 : Pt p V) ∈ FiniteOrderCharacters₂ p V := IsLocallyConstant.const 1
theorem jM_comp_of_continuous [IsTopologicalGroup V] [CompactSpace U] (f : HasFreeFiniteRankHomology p V) (j : U →* V) (c : Continuous j) : jM fun ψ : Pt p V => ψ.comp j := jM_of_twisted_pullback f j one_mem_ch c fun _ _ => (mul_one _).symm
theorem gp_map_of_jM {τ : Pt p V → Pt p U} (t : jM τ) (g : IsGenericPointOf S ψ) {S' : Set (Pt p U)} (m : τ ψ ∈ S') (o : ∀ χ ∈ S', Continuous χ → ∃ ω ∈ S, Continuous ω ∧ τ ω = χ) : IsGenericPointOf S' (τ ψ) :=
  ⟨m, t.2 _ g.2.1, fun _ ⟨φ, a, ⟨χ, b, c, d⟩, k⟩ => let ⟨_, u, v, w⟩ := o χ b c; k _ m (t.2 _ g.2.1) (ne_zero_of_gp (φ := φ ∘ τ) g (t.1 φ a) u v (show φ (τ _) ≠ 0 from w ▸ d))⟩
theorem pd_image_and_gp_image {τ τ' : Pt p V → Pt p V} (t : jM τ) (t' : jM τ') (l : ∀ ψ, τ' (τ ψ) = ψ) (r : ∀ ψ, τ (τ' ψ) = ψ) (d : IsPrimeDivisorOfDisc S) : IsPrimeDivisorOfDisc (τ '' S) ∧ ∀ ψ, IsGenericPointOf S ψ → IsGenericPointOf (τ '' S) (τ ψ) := by
  obtain ⟨⟨φ, a, rfl⟩, b, ⟨f, c, ⟨χ, -, u, v⟩, w⟩, k⟩ := d
  refine ⟨⟨⟨_, t'.1 φ a, ?_⟩, b.image _, ⟨_, t'.1 f c, ⟨τ χ, trivial, t.2 _ u, by simpa [l] using v⟩, ?_⟩, fun x m y n o => ?_⟩, fun ψ g => gp_map_of_jM t g ⟨ψ, g.1, rfl⟩ ?_⟩
  · exact Set.ext fun ω => ⟨by rintro ⟨ω, i, rfl⟩; exact ⟨t.2 _ i.1, by simpa [l] using i.2⟩, fun i => ⟨_, ⟨t'.2 _ i.1, i.2⟩, r ω⟩⟩
  · rintro _ - - n ⟨ω, i, rfl⟩
    exact w ω trivial i.1 (by simpa [l] using n) i
  · simp only [Set.forall_mem_image] at o ⊢
    exact k _ (t.1 x m) _ (t.1 y n) o
  · rintro _ ⟨ω, i, rfl⟩ -
    exact ⟨ω, i, i.1, rfl⟩
theorem vl_bq_eq_apply (h : φ ∈ BoundedCharacterFunctions p V) (Ψ : ContinuousCharacterPoint p V) : vl Ψ (bq h) = φ Ψ.1 := rfl
theorem continuous_coprod_character {χ : Pt p U} (a : Continuous ψ) (b : Continuous χ) : Continuous (ψ.coprod χ) := (a.comp continuous_fst).mul (b.comp continuous_snd)
variable (x : J → V)
def jX : Prop := (∀ y, ∃ α : J → Br p V, ∀ Ψ : ContinuousCharacterPoint p V, ∀ c ∈ ContinuousTwistedCocycles Ψ.1, c y = (vl Ψ ∘ α) ⬝ᵥ (c ∘ x)) ∧ ∃ m : J → Br p V, ∀ (Ψ : ContinuousCharacterPoint p V) w, (vl Ψ ∘ m) ⬝ᵥ w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles Ψ.1, c ∘ x = w
def jK (T : Set (J → Br p V)) (Ψ : ContinuousCharacterPoint p V) : Submodule ℂ_[p] (V → ℂ_[p]) := ContinuousTwistedCocycles Ψ.1 ⊓ (commonKernelOfRows (vl Ψ) T).comap (LinearMap.funLeft _ _ x)
variable {x}
theorem commonKernel_semicontinuity (h : jX (p := p) x) {Ψ Ψ₀ : ContinuousCharacterPoint p V} (s : ∀ φ ∈ BoundedCharacterFunctions p V, φ Ψ₀.1 ≠ 0 → φ Ψ.1 ≠ 0) (T) : Module.Finite ℂ_[p] (jK x T Ψ) ∧ finrank ℂ_[p] (jK x T Ψ) ≤ finrank ℂ_[p] (jK x T Ψ₀) ∧
    (finrank ℂ_[p] (jK x T Ψ) = finrank ℂ_[p] (jK x T Ψ₀) → ∀ c ∈ jK x T Ψ₀, c ∘ x ∈ Submodule.span ℂ_[p] ((vl Ψ₀ ∘ ·) '' {w | ∃ d ∈ jK x T Ψ, d ∘ x = vl Ψ ∘ w})) := by
  obtain ⟨a, m, b⟩ := h
  have e (Ψ) : LinearMap.range ((LinearMap.funLeft ℂ_[p] _ x).domRestrict (jK x T Ψ)) = commonKernelOfRows (vl Ψ) (insert m T) := Submodule.ext fun w =>
    ⟨by rintro ⟨c, rfl⟩; exact Set.forall_mem_insert.2 ⟨(b Ψ _).2 ⟨c, c.2.1, rfl⟩, c.2.2⟩, fun o => by
      obtain ⟨c, u, rfl⟩ := (b Ψ w).1 (o m (.inl rfl))
      exact ⟨⟨c, u, fun t n => o t (.inr n)⟩, rfl⟩⟩
  have i (Ψ) : Function.Injective ((LinearMap.funLeft ℂ_[p] _ x).domRestrict (jK x T Ψ)) := fun c d o => Subtype.ext (funext fun y => (a y).elim fun α k => by
    rw [k Ψ _ c.2.1, k Ψ _ d.2.1]; exact congrArg _ o)
  have := finrank_jZ_le_and_le_span (vl Ψ) (vl Ψ₀) (fun f => (exists_boundedFunction_eq_value f).elim fun φ k => by rw [← k.2, ← k.2]; exact not_imp_not.1 (s φ k.1)) (insert m T)
  rw [← e, ← e, LinearMap.finrank_range_of_inj (i _), LinearMap.finrank_range_of_inj (i _)] at this
  exact ⟨.of_injective _ (i Ψ), this.1, fun o c n => Submodule.span_mono (Set.image_mono (by rintro w ⟨d, k⟩; exact ⟨d, d.2, k⟩)) (this.2 o ⟨⟨c, n⟩, rfl⟩)⟩
variable (N : Set (V → V)) (Y : Fa p V)
def jrS (ψ : Pt p V) (A : Submodule ℂ_[p] (V → ℂ_[p])) : Prop := IsStableCocycleSubmodule N ψ A ∧ HoldsOffThinSubset {Ψ : Pt p (V × V) | Ψ.comp (.inl _ _) = ψ} fun Ψ => ∀ χ, χ = Ψ.comp (.inr _ _) → HasInvariantPrimitives N ψ χ A (Y χ) (Y χ) ⊤
variable (x) in
def splittingsReadOnRegularForms (φ : Pt p (V × V) → ℂ_[p]) (I : Set (J → Pt p (V × V) → ℂ_[p])) : Prop := φ ∈ BoundedCharacterFunctions p _ ∧ (∀ Φ ∈ I, ∀ a, Φ a ∈ BoundedCharacterFunctions p _) ∧ ∀ ψ χ : Pt p V, Continuous ψ → Continuous χ → φ (ψ.coprod χ) ≠ 0 → ψ * χ ≠ 1 ∧
  ∀ A, IsStableCocycleSubmodule N ψ A → (HasInvariantPrimitives N ψ χ A (Y χ) (Y χ) ⊤ ↔ ∀ Φ ∈ I, ∀ v ∈ A, (Φ · (ψ.coprod χ)) ⬝ᵥ (v ∘ x) = 0)
variable (p V) in
def fibreFunctionsProperty : Prop := ∀ (ψ : Pt p V) L, Continuous ψ → L = Submodule.span ℂ_[p] {a : Pt p V → ℂ_[p] | ∃ φ ∈ BoundedCharacterFunctions p (V × V), a = fun χ => φ (ψ.coprod χ)} → ∀ a ∈ L, ((∀ χ ∈ FiniteOrderCharacters₂ p V, a χ = 0) → ∀ χ : Pt p V, Continuous χ → a χ = 0) ∧
  ∀ b ∈ L, (∀ χ : Pt p V, Continuous χ → a χ * b χ = 0) → (∀ χ : Pt p V, Continuous χ → a χ = 0) ∨ ∀ χ : Pt p V, Continuous χ → b χ = 0
variable {N Y}
theorem sq_top_iff_sq_coboundaries {A C : Submodule ℂ_[p] (V → ℂ_[p])} : HasInvariantPrimitives N ψ χ A C C ⊤ ↔ HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) C (TwistedCoboundaries (ψ * χ)) := exists_congr fun _ => forall₂_congr fun _ _ => forall₂_congr fun c m => by
  rw [if_pos m, top_inf_eq, inf_of_le_left (by split_ifs <;> simp)]
theorem mem_commonKernel_iff_dotProduct_eq_zero {T} {Ψ : ContinuousCharacterPoint p V} {v} : v ∈ jK x T Ψ ↔ v ∈ ContinuousTwistedCocycles Ψ.1 ∧ ∀ t ∈ T, (vl Ψ ∘ t) ⬝ᵥ (v ∘ x) = 0 := Iff.rfl
theorem jM_coprod [IsTopologicalGroup V] (f : HasFreeFiniteRankHomology p V) (d : χ ∈ FiniteOrderCharacters₂ p V) : jM fun ω : Pt p V => ω.coprod χ :=
  have := f.1
  jM_of_twisted_pullback f Prod.fst (ζ := χ.comp (.snd _ _)) (IsLocallyConstant.comp_continuous (g := χ) d continuous_snd) continuous_fst fun _ _ => rfl
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem commonKernel_row [IsTopologicalGroup V] (f : HasFreeFiniteRankHomology p V) (h : jX (p := p) x) {Φ : J → Pt p (V × V) → ℂ_[p]} (b : ∀ a, Φ a ∈ BoundedCharacterFunctions p _) (k : V → V) (d : χ ∈ FiniteOrderCharacters₂ p V) :
    ∃ t : J → Br p V, ∀ Ψ : ContinuousCharacterPoint p V, ∀ v ∈ ContinuousTwistedCocycles Ψ.1, (vl Ψ ∘ t) ⬝ᵥ (v ∘ x) = (Φ · (Ψ.1.coprod χ)) ⬝ᵥ ((v ∘ k) ∘ x) := by
  choose α hα using h.1
  refine ⟨∑ i, bq ((jM_coprod f d).1 _ (b i)) • α (k (x i)), fun Ψ v z => ?_⟩
  simp only [dotProduct, Function.comp, Finset.sum_apply, map_sum, Finset.sum_mul, fun i => hα (k (x i)) Ψ v z, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, vl_bq_eq_apply]
  exact Finset.sum_comm
theorem dotProduct_comp_eq_zero_of_sections {P : Fa p V} (s1 : sat P = P) (u : J → ℂ_[p]) (w : ∀ s : Pt p V → V → ℂ_[p], (∀ y, (s · y) ∈ BoundedCharacterFunctions p V) → (∀ χ, s χ ∈ P χ) → u ⬝ᵥ (s ψ ∘ x) = 0) {v} (m : v ∈ P ψ) : u ⬝ᵥ (v ∘ x) = 0 := by
  rw [← s1] at m w
  refine (show sat P ψ ≤ LinearMap.ker (dotProductBilin ℂ_[p] ℂ_[p] u ∘ₗ LinearMap.funLeft ℂ_[p] _ x) from sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)) m
  · rintro _ rfl
    exact w (fun ψ y => ψ y - 1) eval_sub_one_mem_bf fun χ => Submodule.mem_sup_left (sub_one_mem_coboundaries₂ χ)
  · rintro _ ⟨s, a, b, c, rfl⟩
    exact w s a fun χ => Submodule.mem_sup_right (Submodule.subset_span ⟨s, a, b, c, rfl⟩)
theorem commonKernel_ker [IsTopologicalGroup V] (f : HasFreeFiniteRankHomology p V) (f2 : HasFreeFiniteRankHomology p (V × V)) (fb : fibreFunctionsProperty p V) (h : jX (p := p) x) {φ I} (c : splittingsReadOnRegularForms x N Y φ I) (n1 : id ∈ N) (n2 : ∀ k ∈ N, ∀ l ∈ N, k ∘ l ∈ N) (n3 : ∀ ψ : Pt p V, Continuous ψ → IsStableCocycleSubmodule N ψ (ContinuousTwistedCocycles ψ))
    {P : Fa p V} (s1 : sat P = P) (s2 : ∀ ψ : Pt p V, Continuous ψ → IsStableCocycleSubmodule N ψ (P ψ)) (g : IsGenericPointOf Set.univ (ψ.coprod χ)) (g0 : φ (ψ.coprod χ) ≠ 0)
    (s3 : HasInvariantPrimitives N ψ χ (P ψ) (Y χ) (Y χ) ⊤) : ∃ T, ∀ Ψ, P Ψ.1 ≤ jK x T Ψ ∧ ((∃ χ : Pt p V, Continuous χ ∧ φ (Ψ.1.coprod χ) ≠ 0) → IsGreatest {A | jrS N Y Ψ.1 A} (jK x T Ψ) ∧
      ∀ χ : Pt p V, Continuous χ → φ (Ψ.1.coprod χ) ≠ 0 → HasInvariantPrimitives N Ψ.1 χ (jK x T Ψ) (Y χ) (Y χ) ⊤) := by
  have := f.1
  have m1 := jM_comp_of_continuous f2 (.inl V V) (by fun_prop : Continuous fun y : V => (y, (1 : V)))
  have m2 := jM_comp_of_continuous f2 (.inr V V) (by fun_prop : Continuous fun y : V => ((1 : V), y))
  have cψ : Continuous ψ := by simpa using m1.2 _ g.2.1
  have cχ : Continuous χ := by simpa using m2.2 _ g.2.1
  have mL (ω : Pt p V) (Φ) (m : Φ ∈ I) (u : J → ℂ_[p]) : (fun χ => (Φ · (ω.coprod χ)) ⬝ᵥ u) ∈ Submodule.span ℂ_[p] {a : Pt p V → ℂ_[p] | ∃ φ ∈ BoundedCharacterFunctions p (V × V), a = fun χ => φ (ω.coprod χ)} := by
    rw [show (fun χ => (Φ · (ω.coprod χ)) ⬝ᵥ u) = ∑ a, u a • fun χ => Φ a (ω.coprod χ) by ext; simp [dotProduct, mul_comm]]
    exact sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, c.2.1 Φ m a, rfl⟩)
  refine ⟨{t | ∃ k ∈ N, ∃ Φ ∈ I, ∃ χ ∈ FiniteOrderCharacters₂ p V, ∀ Ψ : ContinuousCharacterPoint p V, ∀ v ∈ ContinuousTwistedCocycles Ψ.1, (vl Ψ ∘ t) ⬝ᵥ (v ∘ x) = (Φ · (Ψ.1.coprod χ)) ⬝ᵥ ((v ∘ k) ∘ x)}, fun Ψ => ?_⟩
  generalize hK : jK x _ Ψ = K
  have mK (v) : v ∈ K ↔ v ∈ ContinuousTwistedCocycles Ψ.1 ∧ ∀ k ∈ N, ∀ Φ ∈ I, ∀ χ : Pt p V, Continuous χ → (Φ · (Ψ.1.coprod χ)) ⬝ᵥ ((v ∘ k) ∘ x) = 0 := by
    rw [← hK, mem_commonKernel_iff_dotProduct_eq_zero]
    refine and_congr_right fun z => ⟨fun o k a Φ b => ?_, ?_⟩
    · refine (fb Ψ.1 _ Ψ.2 rfl _ (mL Ψ.1 Φ b ((v ∘ k) ∘ x))).1 fun χ d => ?_
      obtain ⟨t, e⟩ := commonKernel_row f h (c.2.1 Φ b) k d
      exact (e Ψ v z).symm.trans (o t ⟨k, a, Φ, b, χ, d, e⟩)
    · rintro o t ⟨k, a, Φ, b, χ, d, e⟩
      exact (e Ψ v z).trans (o k a Φ b χ d.continuous)
  have pk : P Ψ.1 ≤ K := fun v m => by
    refine (mK v).2 ⟨(s2 _ Ψ.2).2.1 m, fun k a Φ b ω d => dotProduct_comp_eq_zero_of_sections s1 _ (fun s u t => by_contra fun o => ?_) ((s2 _ Ψ.2).2.2 k a v m)⟩
    have i : (fun Ξ : Pt p (V × V) => (Φ · Ξ) ⬝ᵥ (s (Ξ.comp (.inl _ _)) ∘ x)) ∈ BoundedCharacterFunctions p (V × V) :=
      mem_boundedFunctions_congr (sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem_boundedFunctions (c.2.1 Φ b i) (m1.1 _ (u (x i)))) fun _ _ => by rw [Finset.sum_apply]; rfl
    refine ne_zero_of_gp g i (Set.mem_univ _) (continuous_coprod_character Ψ.2 d) ?_ ?_ <;> simp only [MonoidHom.coprod_comp_inl]
    exacts [o, ((c.2.2 ψ χ cψ cχ g0).2 _ (s2 ψ cψ)).1 s3 Φ b _ (t ψ)]
  refine ⟨pk, ?_⟩
  rintro ⟨ω, a, b⟩
  have st : IsStableCocycleSubmodule N Ψ.1 K := ⟨(s2 _ Ψ.2).1.trans pk, fun v m => ((mK v).1 m).1, fun k o v m => (mK (v ∘ k)).2 ⟨(n3 _ Ψ.2).2.2 k o v ((mK v).1 m).1, fun l u => ((mK v).1 m).2 (k ∘ l) (n2 k o l u)⟩⟩
  have sq (χ : Pt p V) (d : Continuous χ) (o : φ (Ψ.1.coprod χ) ≠ 0) : HasInvariantPrimitives N Ψ.1 χ K (Y χ) (Y χ) ⊤ := ((c.2.2 _ χ Ψ.2 d o).2 K st).2 fun Φ u v m => ((mK v).1 m).2 id n1 Φ u χ d
  refine ⟨⟨⟨st, φ, c.1, ⟨_, MonoidHom.coprod_comp_inl _ _, continuous_coprod_character Ψ.2 a, b⟩, ?_⟩, ?_⟩, sq⟩
  · rintro Ξ (u : _ = _) d o _ rfl
    exact sq _ (m2.2 _ d) (by rwa [← u, MonoidHom.coprod_unique])
  rintro A ⟨r, φ', r1, ⟨Ξ, r2 : _ = _, r3, r4⟩, r5⟩ v m
  refine (mK v).2 ⟨r.2.1 m, fun k u Φ w => ?_⟩
  have F := fun a i => (fb Ψ.1 _ Ψ.2 rfl a i).2
  refine (F (fun χ => φ (Ψ.1.coprod χ) * φ' (Ψ.1.coprod χ)) (Submodule.subset_span ⟨φ * φ', mul_mem_boundedFunctions c.1 r1, rfl⟩) _ (mL _ Φ w ((v ∘ k) ∘ x)) fun χ d => ?_).resolve_left fun o => ?_
  · refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun o => ?_)
    obtain ⟨o1, o2⟩ := mul_ne_zero_iff.1 o
    exact ((c.2.2 _ χ Ψ.2 d o1).2 A r).1 (r5 _ (MonoidHom.coprod_comp_inl _ _) (continuous_coprod_character Ψ.2 d) o2 χ (MonoidHom.coprod_comp_inr _ _).symm) Φ w _ (r.2.2 k u v m)
  refine (F (fun χ => φ (Ψ.1.coprod χ)) (Submodule.subset_span ⟨_, c.1, rfl⟩) (fun χ => φ' (Ψ.1.coprod χ)) (Submodule.subset_span ⟨_, r1, rfl⟩) o).elim (fun i => b (i ω a)) fun i => r4 ?_
  simpa only [← r2, MonoidHom.coprod_unique] using i _ (m2.2 _ r3)
end ProPGrothendieck.VirtuallySolubleAction
