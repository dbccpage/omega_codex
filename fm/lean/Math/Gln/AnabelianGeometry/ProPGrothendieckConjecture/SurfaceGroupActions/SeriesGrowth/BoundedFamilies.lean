import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonzeroRowStatements

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open PowerSeries Filter
section
variable {I C D : Type} [NormedField C] [NormedField D] {𝒰 : Ultrafilter I} {l : (I → C) → D}
theorem fn_const (𝒰 : Ultrafilter I) (x : C) : Fn 𝒰 (fun _ : I => x) := ⟨‖x‖, Eventually.of_forall fun _ => le_rfl⟩
def fnR (C : Type) [NormedField C] (𝒰 : Ultrafilter I) : Subring (I → C) where
  carrier := {a | Fn 𝒰 a}
  zero_mem' := fn_const 𝒰 0
  one_mem' := fn_const 𝒰 1
  add_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, (hM.and hN).mono fun i hi => (norm_add_le _ _).trans (add_le_add hi.1 hi.2)⟩
  mul_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M * N, (hM.and hN).mono fun i hi => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul hi.1 hi.2 (norm_nonneg _) ((norm_nonneg _).trans hi.1)
  neg_mem' := by
    rintro a ⟨M, hM⟩
    exact ⟨M, hM.mono fun i hi => by simpa using hi⟩
theorem IsStandardPartMap.nrm_const (H : IsStandardPartMap 𝒰 l) (x : C) : ‖l fun _ => x‖ = ‖x‖ :=
  tendsto_nhds_unique (H.nrm _ (fn_const 𝒰 x)) tendsto_const_nhds
theorem IsStandardPartMap.zero (H : IsStandardPartMap 𝒰 l) : l 0 = 0 := by
  have := H.nrm_const 0
  rw [norm_zero, norm_eq_zero] at this
  exact this
theorem IsStandardPartMap.one (H : IsStandardPartMap 𝒰 l) : l 1 = 1 := by
  have h1 : ‖l 1‖ = 1 := (H.nrm_const 1).trans norm_one
  have h2 := H.mul 1 1 (fn_const 𝒰 1) (fn_const 𝒰 1)
  rw [mul_one] at h2
  have h3 : l 1 ≠ 0 := by rintro h; simp [h] at h1
  exact (mul_left_cancel₀ h3 (by rw [mul_one]; exact h2)).symm
def IsStandardPartMap.hom (H : IsStandardPartMap 𝒰 l) : fnR C 𝒰 →+* D where
  toFun a := l a
  map_zero' := H.zero
  map_one' := H.one
  map_add' a b := H.add _ _ a.2 b.2
  map_mul' a b := H.mul _ _ a.2 b.2
theorem IsStandardPartMap.hom_apply (H : IsStandardPartMap 𝒰 l) (a : fnR C 𝒰) : H.hom a = l a := rfl
def fnEv (𝒰 : Ultrafilter I) (i : I) : fnR C 𝒰 →+* C := (Pi.evalRingHom (fun _ => C) i).comp (fnR C 𝒰).subtype
theorem fnEv_apply (i : I) (a : fnR C 𝒰) : fnEv 𝒰 i a = a.1 i := rfl
theorem IsStandardPartMap.le (H : IsStandardPartMap 𝒰 l) {a : I → C} {M : ℝ} (ha : ∀ᶠ i in 𝒰, ‖a i‖ ≤ M) : ‖l a‖ ≤ M :=
  le_of_tendsto (H.nrm a ⟨M, ha⟩) ha
theorem IsStandardPartMap.congr (H : IsStandardPartMap 𝒰 l) {a b : I → C} (ha : Fn 𝒰 a) (hab : ∀ᶠ i in 𝒰, a i = b i) : l a = l b := by
  have hb : Fn 𝒰 b := by
    obtain ⟨M, hM⟩ := ha
    exact ⟨M, (hM.and hab).mono fun i hi => hi.2 ▸ hi.1⟩
  have h0 : ‖l (a - b)‖ ≤ 0 := H.le (hab.mono fun i hi => by simp [hi])
  have h1 := map_sub H.hom ⟨a, ha⟩ ⟨b, hb⟩
  have h2 : l (a - b) = l a - l b := h1
  rw [h2, norm_le_zero_iff, sub_eq_zero] at h0
  exact h0
def seriesFamilyLimit (l : (I → C) → D) (f : I → C⟦X⟧) : D⟦X⟧ := PowerSeries.mk fun k => l fun i => coeff k (f i)
end
def LimitOfSubspaces : Prop := ∀ (p h : ℕ) (I C D : Type) [NormedField C] [IsUltrametricDist C] [Algebra Ab C] [NormedField D] [Algebra Ab D] (𝒰 : Ultrafilter I) (l : (I → C) → D)
  (Φ : I → (Ix h → Ab) → Submodule C (Ix h → C)), IsStandardPartMap 𝒰 l → (∀ x, l (fun _ => algebraMap Ab C x) = algebraMap Ab D x) → (∀ i, Dim p (Φ i)) → Dim p fun ζ => ls 𝒰 l (Φ · ζ)
def LimitSecondOrderBound : Prop := ∀ (h n : ℕ) (I C D : Type) [NormedField C] [CharZero C] [Algebra Ab C] [NormedField D] [CharZero D] [Algebra Ab D] (𝒰 : Ultrafilter I) (l : (I → C) → D)
  (α : I → Ix h → C) (F : I → Fin n → Ix h → Ix h → (Ix h → Ab) → C⟦X⟧) (B : ℝ), IsStandardPartMap 𝒰 l → (∀ i, ‖α i‖ ≤ 1) → (∀ m j j' k, Fn 𝒰 fun i => coeff k (F i m j j' 1)) →
  (∀ᶠ i in 𝒰, SmallRowsForceNearMultiple (α i) B (F i)) → ∃ B', SmallRowsForceNearMultiple (fun j => l (α · j)) B' fun m j j' ζ => seriesFamilyLimit l fun i => F i m j j' ζ
def HasPointAtPrescribedDistances (D : Type) [NormedField D] : Prop := ∀ (k : Type) [Countable k] (g : k → D) (r : k → ℝ), (∀ a, 0 ≤ r a) →
  (∀ a b, ‖g a - g b‖ ≤ max (r a) (r b) ∧ r a ≤ max ‖g a - g b‖ (r b)) → ∃ y, ∀ a, ‖y - g a‖ = r a
def UnitDistancePoint : Prop := ∀ (I C D : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [IsAlgClosed C] [NormedField D] [IsUltrametricDist D] [IsAlgClosed D]
  (𝒰 : Ultrafilter I) (l : (I → C) → D) (ν : I → ℕ), IsStandardPartMap 𝒰 l → Tendsto ν 𝒰 atTop → CompleteSpace D ∧ HasPointAtPrescribedDistances D
def NormExtendsToAlgClosure : Prop := ∀ (K : Type) [NormedField K] [IsUltrametricDist K], Countable K →
  ∃ (L : Type) (_ : NormedField L) (j : K →+* L), IsUltrametricDist L ∧ IsAlgClosed L ∧ Countable L ∧ ∀ x, ‖j x‖ = ‖x‖
def IsometryExtendsAlgebraic : Prop := ∀ (k K D : Type) [Field k] [NormedField K] [IsUltrametricDist K] [Algebra k K] [Algebra.IsAlgebraic k K] [NormedField D] [IsUltrametricDist D] [IsAlgClosed D] [CompleteSpace D]
  (f : k →+* D), (∀ x, ‖f x‖ = ‖algebraMap k K x‖) → ∃ g : K →+* D, (∀ x, ‖g x‖ = ‖x‖) ∧ ∀ x, g (algebraMap k K x) = f x
def TDX : Prop := ∀ (k C : Type) [Field k] [CharZero k] [Field C] [Algebra k C] (m s : ℕ) (z : Fin (m + 1) → C) (u : Fin s → C), Transcendental k (z 0) →
  AlgebraicIndependent (IntermediateField.adjoin k (Set.range z)) u → ∀ (a : C) (w : Fin s → C), ∃ δ : Derivation k C C, δ (z 0) = a ∧ ∀ l, δ (u l) = w l
open Classical in
abbrev AffineCurveWithVectorField.mp {k k' : Type} [Field k] [Field k'] {h : ℕ} (c : AffineCurveWithVectorField k h) (ψ : k →+* k') : AffineCurveWithVectorField k' h :=
  ⟨c.m, c.P.image (MvPolynomial.map ψ), fun j => MvPolynomial.map ψ (c.V j), fun i => MvPolynomial.map ψ (c.y i)⟩
def ParametrisedCurveBaseChange : Prop := ∀ (k k' C C' : Type) [Field k] [Field k'] [Field C] [Field C'] [Algebra k C] [Algebra k' C'] (h : ℕ) (c : AffineCurveWithVectorField k h) (ψ : k →+* k') (φ : C →+* C') (z : Fin (c.m + 1) → C),
  (∀ x, φ (algebraMap k C x) = algebraMap k' C' (ψ x)) → (∀ e, (c.mp ψ).jt (φ ∘ z) e = φ ∘ c.jt z e) ∧ ((c.mp ψ).LiesOnAffineCurve (φ ∘ z) ↔ c.LiesOnAffineCurve z) ∧ ((c.mp ψ).IsSmoothCurvePoint (φ ∘ z) ↔ c.IsSmoothCurvePoint z) ∧ ((c.mp ψ).JetsLinearIndependent (φ ∘ z) ↔ c.JetsLinearIndependent z)
def DescentToCountableSubfield : Prop := ∀ (C : Type) [Field C] (h : ℕ) (c : AffineCurveWithVectorField C h), ∃ S : Set C, S.Countable ∧ ∀ (k : Type) [Field k] (ψ : k →+* C), S ⊆ Set.range ψ → ∃ c₀ : AffineCurveWithVectorField k h, c₀.mp ψ = c
def VanishesOfInfinitelyManyPoints : Prop := ∀ (C E : Type) [Field C] [Field E] (e : C →+* E) (h : ℕ) (c : AffineCurveWithVectorField C h) (f : MvPolynomial (Ix h) E), c.IsSmoothIrreducibleNotLine →
  Set.Infinite {z : Fin (c.m + 1) → C | c.LiesOnAffineCurve z ∧ MvPolynomial.eval (e ∘ c.jt z 0) f = 0} → ∀ z : _ → C, c.LiesOnAffineCurve z → MvPolynomial.eval (e ∘ c.jt z 0) f = 0
def TwoFormsKernelSpanned : Prop := ∀ (K : Type) [Field K] (h : ℕ) (y y' : Ix h → K), ∃ (s : ℕ) (β : Fin s → Ix h → K), ∀ (D : Type) [Field D] (φ : K →+* D) (w : Ix h → D),
  (sy (φ ∘ y) w = 0 ∧ sy (φ ∘ y') w = 0) ↔ ∃ a : Fin s → D, ∀ i, w i = ∑ l, a l * φ (β l i)
def RowsTransportAlongIsometry : Prop := ∀ (p h : ℕ) (K D : Type) [NormedField K] [CharZero K] [Algebra Ab K] [NormedField D] [CharZero D] [Algebra Ab D] (φ : K →+* D) (α y : Ix h → K) (θ b : ℝ)
  (F : Ix h → Ix h → (Ix h → Ab) → K⟦X⟧), p.Prime → (∀ x, ‖φ x‖ = ‖x‖) → (∀ x, φ (algebraMap Ab K x) = algebraMap Ab D x) →
  (Row p (φ ∘ α) (φ ∘ y) (fun _ => ⊥) θ b (fun i j ζ => PowerSeries.map φ (F i j ζ)) ↔ Row p α y (fun _ => ⊥) θ b F)
def GenericElementsExist : Prop := ∀ (C E L : Type) [NormedField C] [Field E] [Field L] [CharZero L] [Algebra L E] (e : C →+* E) (p s : ℕ) (ε : ℝ), Uncountable C → Countable L → p ≠ 0 → ‖(p : C)‖ < 1 → 0 < ε →
  Set.Infinite {x : C | Transcendental L (e x)} ∧ ∃ u : Fin s → C, ‖u‖ ≤ ε ∧ AlgebraicIndependent L (e ∘ u)
def GenericTangentHyperplaneAbstract : Prop := ∀ (k L C : Type) [Field k] [CharZero k] [Field L] [Field C] [Algebra k L] [Algebra L C] [Algebra k C] [IsScalarTower k L C] (h s : ℕ) (c : AffineCurveWithVectorField k h) (z : Fin (c.m + 1) → L) (u : Fin s → C)
  (β : Fin s → Ix h → L) (α : Ix h → C), IntermediateField.adjoin k (Set.range z) = ⊤ → c.LiesOnAffineCurve z → c.IsSmoothCurvePoint z → c.JetsLinearIndependent z → Transcendental k (z 0) → AlgebraicIndependent L u →
  (∀ w : Ix h → C, (sy (algebraMap L C ∘ c.jt z 0) w = 0 ∧ sy (algebraMap L C ∘ c.jt z 1) w = 0) ↔ ∃ a : Fin s → C, ∀ i, w i = ∑ l, a l * algebraMap L C (β l i)) →
  (∀ i, α i = ∑ l, u l * algebraMap L C (β l i)) →
  ¬ AreParallel α (algebraMap L C ∘ c.jt z 0) ∧ (∀ n : Ix h → k, n ≠ 0 → sy (fun i => algebraMap k C (n i)) α ≠ 0) ∧
    ∀ (c' : AffineCurveWithVectorField k h) (z' : _ → C), c'.IsSmoothCurvePoint z' → c'.IsTangentHyperplane z' α → AreParallel (algebraMap L C ∘ c.jt z 0) (c'.jt z' 0)
end ProPGrothendieck.SeriesGrowthTranscendence
