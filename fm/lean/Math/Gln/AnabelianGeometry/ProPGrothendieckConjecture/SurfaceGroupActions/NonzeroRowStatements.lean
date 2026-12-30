import Mathlib

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open PowerSeries Filter
abbrev Ab : Type := AlgebraicClosure ℚ
abbrev Ix (h : ℕ) : Type := Fin h ⊕ Fin h
def sy {R : Type} [CommRing R] {h : ℕ} (u v : Ix h → R) : R := ∑ i, (u (.inl i) * v (.inr i) - u (.inr i) * v (.inl i))
def AreParallel {R : Type} [CommRing R] {h : ℕ} (u v : Ix h → R) : Prop := ∀ i j, u i * v j = u j * v i
section
variable (p : ℕ) {h : ℕ} {C : Type} [NormedField C] [CharZero C] [Algebra Ab C] (α y : Ix h → C) (Φ : (Ix h → Ab) → Submodule C (Ix h → C))
def PrimePowerTorsionTuples (m : ℕ) : Set (Ix h → Ab) := {ζ | ∀ i, ζ i ^ p ^ m = 1}
def ex (u : C) : C⟦X⟧ := rescale u (PowerSeries.exp C)
def dd (ζ : Ix h → Ab) (i : Ix h) : C⟦X⟧ := algebraMap Ab C (ζ i) • ex (α i) - 1
def tr (n : ℕ) (a : Ix h → ℕ) (F : (Ix h → Ab) → C⟦X⟧) : C⟦X⟧ := ∑ᶠ ζ ∈ PrimePowerTorsionTuples p (n + 2), (∏ i, (dd α ζ i + 1) ^ a i) * F ζ
def Bd (r M : ℝ) (f : C⟦X⟧) : Prop := ∀ k, ‖coeff k f‖ * r ^ k ≤ M
def GermsBoundedOnDisc (L : ℝ) (n : ℕ) (M : ℝ) (F : (Ix h → Ab) → C⟦X⟧) : Prop := ∀ a k, Bd (p ^ n) (L * M ^ k) (tr p α n a (F ^ k))
structure Row (θ c : ℝ) (F : Ix h → Ix h → (Ix h → Ab) → C⟦X⟧) : Prop where
  gr : ∀ i j n, GermsBoundedOnDisc p α 1 n (c * p ^ (n * θ)) (F i j)
  alt : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, ∀ i j, F i j ζ = -F j i ζ
  ker : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, ∀ i, sy (F i · ζ) (dd α ζ) = 0
  tor : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, ∀ i, ∀ v ∈ Φ ζ, sy (fun j => coeff 0 (F i j ζ)) v = 0
  kos : ∀ i j k, dd α 1 i * F j k 1 + dd α 1 j * F k i 1 + dd α 1 k * F i j 1 = 0
  one : ∀ i j, coeff 0 (F i j 1) = 0 ∧ coeff 1 (F i j 1) = α i * y j - α j * y i
def Dim : Prop := ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, ζ ≠ 1 → (∀ v ∈ Φ ζ, sy (fun i => algebraMap Ab C (ζ i) - 1) v = 0) ∧ 2 * h ≤ Module.finrank C (Φ ζ) + Module.finrank C (Φ ζ⁻¹)
def SmallRowsForceNearMultiple (B : ℝ) {n : ℕ} (F : Fin n → Ix h → Ix h → (Ix h → Ab) → C⟦X⟧) : Prop := ∀ (v : Ix h → C⟦X⟧) (δ : ℝ), 0 ≤ δ → sy (dd α 1) v = 0 →
  (∀ l i k, k ≤ 2 → ‖coeff k (sy (F l i · 1) v)‖ ≤ δ) → ∀ i j, ‖α i * coeff 0 (v j) - α j * coeff 0 (v i)‖ ≤ B * δ
def HasDoubleZeroRow (c : ℝ) : Prop := ∃ F, Row p α y Φ (1 / 3) c F
def Gd (n : ℕ) (c B : ℝ) : Prop := ∃ (y : Fin n → Ix h → C) (F : Fin n → _), (∀ l, Row p α (y l) Φ (1 / 2) c (F l)) ∧ (∀ l i, ‖y l i‖ ≤ c) ∧ SmallRowsForceNearMultiple α B F
end
structure AffineCurveWithVectorField (k : Type) [Field k] (h : ℕ) where
  m : ℕ
  P : Finset (MvPolynomial (Fin (m + 1)) k)
  V : Fin (m + 1) → MvPolynomial (Fin (m + 1)) k
  y : Ix h → MvPolynomial (Fin (m + 1)) k
namespace AffineCurveWithVectorField
variable {k C : Type} [Field k] [Field C] [Algebra k C] {h : ℕ} (c : AffineCurveWithVectorField k h) (z : Fin (c.m + 1) → C)
def LiesOnAffineCurve : Prop := ∀ f ∈ c.P, MvPolynomial.aeval z f = 0
def jt (e : ℕ) (i : Ix h) : C := MvPolynomial.aeval z ((MvPolynomial.mkDerivation k c.V)^[e] (c.y i))
def IsSmoothCurvePoint : Prop := c.V 0 = 1 ∧ c.jt z 0 ≠ 0 ∧ ∀ w : Fin (c.m + 1) → C, (∀ f ∈ c.P, ∑ j, MvPolynomial.aeval z (MvPolynomial.pderiv j f) * w j = 0) → ∀ j, w j = w 0 * MvPolynomial.aeval z (c.V j)
def JetsLinearIndependent : Prop := LinearIndependent C fun e : Fin 3 => c.jt z e
def IsTangentHyperplane (α : Ix h → C) : Prop := c.LiesOnAffineCurve z ∧ sy (c.jt z 0) α = 0 ∧ sy (c.jt z 1) α = 0
def IsSmoothIrreducibleNotLine : Prop := (∀ z : _ → k, c.LiesOnAffineCurve z → c.IsSmoothCurvePoint z) ∧ (∀ᶠ x in cofinite, ∃ z : _ → k, c.LiesOnAffineCurve z ∧ z 0 = x) ∧ (∀ᶠ z : _ → k in cofinite, c.LiesOnAffineCurve z → c.JetsLinearIndependent z) ∧
  ∀ f : MvPolynomial (Fin (c.m + 1)) k, (∀ z : _ → k, c.LiesOnAffineCurve z → MvPolynomial.eval z f = 0) ∨ ∀ᶠ z : _ → k in cofinite, c.LiesOnAffineCurve z → MvPolynomial.eval z f ≠ 0
end AffineCurveWithVectorField
structure CurvesCarryingRows (p : ℕ) {h : ℕ} {C : Type} [NormedField C] [CharZero C] [Algebra Ab C] (Φ : (Ix h → Ab) → Submodule C (Ix h → C)) {s : ℕ} (c : Fin s → AffineCurveWithVectorField C h) (N : Finset (Ix h → C)) : Prop where
  dim : Dim p Φ
  ok : ∀ v, (c v).IsSmoothIrreducibleNotLine
  ne : 0 ∉ N
  db : ∀ v z α, ‖α‖ ≤ 1 → α ≠ 0 → (c v).IsTangentHyperplane z α → ∃ b, HasDoubleZeroRow p α ((c v).jt z 0) Φ b
  gd : ∀ α, ‖α‖ ≤ 1 → α ≠ 0 → (∀ n ∈ N, sy n α ≠ 0) → (∀ v z, ¬ (c v).IsTangentHyperplane z α) → ∃ n b B, Gd p α Φ n b B
def Sat (C : Type) [NormedField C] : Prop := ∀ (k : Subfield C) (K : Type) [NormedField K] [IsUltrametricDist K] (f : k →+* K), Countable K → (∀ x : k, ‖f x‖ = ‖(x : C)‖) →
  ∃ g : K →+* C, (∀ x, ‖g x‖ = ‖x‖) ∧ ∀ x : k, g (f x) = x
section
variable {I C D : Type} [NormedField C] [NormedField D] (𝒰 : Ultrafilter I)
def Fn (a : I → C) : Prop := ∃ M, ∀ᶠ i in 𝒰, ‖a i‖ ≤ M
structure IsStandardPartMap (l : (I → C) → D) : Prop where
  add : ∀ a b, Fn 𝒰 a → Fn 𝒰 b → l (a + b) = l a + l b
  mul : ∀ a b, Fn 𝒰 a → Fn 𝒰 b → l (a * b) = l a * l b
  nrm : ∀ a, Fn 𝒰 a → Tendsto (fun i => ‖a i‖) 𝒰 (nhds ‖l a‖)
  sur : ∀ x, ∃ a, Fn 𝒰 a ∧ l a = x
def ls {J : Type} (l : (I → C) → D) (Φ : I → Submodule C (J → C)) : Submodule D (J → D) :=
  Submodule.span D {w | ∃ v : I → J → C, (∀ i, v i ∈ Φ i) ∧ ∀ j, Fn 𝒰 (v · j) ∧ l (v · j) = w j}
end
def AV (T : ∀ (_ _ : ℕ) (C : Type) [NormedField C] [CharZero C] [Algebra Ab C], Prop) : Prop :=
  ∀ (p h : ℕ) (C : Type) [NormedField C] [IsUltrametricDist C] [CharZero C] [Algebra Ab C], p.Prime → ‖(p : C)‖ = (p : ℝ)⁻¹ → T p h C
def GrowthClosure : Prop := AV fun p h C _ _ _ => ∀ (α : Ix h → C) n, ‖α‖ ≤ 1 → (∀ i, GermsBoundedOnDisc p α 1 n 1 (dd α · i)) ∧ ∀ L M F, 0 ≤ M → GermsBoundedOnDisc p α L n M F →
  (∀ ζ ∈ PrimePowerTorsionTuples p (n + 2), Bd (p ^ 2 : ℝ)⁻¹ M (F ζ)) ∧ GermsBoundedOnDisc p α L n M (fun ζ => rescale (-1) (F ζ⁻¹)) ∧
  (∀ e G, (∀ ζ ∈ PrimePowerTorsionTuples p (n + 2), F ζ = X ^ e * G ζ) → GermsBoundedOnDisc p α L n (M / p ^ (n * e)) G) ∧
  ∀ L' M' F', 0 ≤ M' → GermsBoundedOnDisc p α L' n M' F' → ∃ L₀, GermsBoundedOnDisc p α L₀ n (M * M') (F * F') ∧ GermsBoundedOnDisc p α L₀ n (max M M') (F - F')
def RowsFullRank : Prop := AV fun p h C _ _ _ => ∀ (α : Ix h → C) Φ θ c B n (y : Fin n → _) (F : Fin n → _) i, α i ≠ 0 → (∀ l, Row p α (y l) Φ θ c (F l)) → SmallRowsForceNearMultiple α B F →
  ∃ s : Fin (2 * h - 2) → Fin n, LinearIndependent C⟦X⟧ (Fin.cons (dd α 1) fun l => (F (s l) i · 1) : Fin (2 * h - 2 + 1) → Ix h → C⟦X⟧)
def DoubleZeroExcludesGoodForm : Prop := AV fun p h C _ _ _ => ∀ (α y : Ix h → C) Φ b n c B, ‖α‖ ≤ 1 → α ≠ 0 → Dim p Φ → HasDoubleZeroRow p α y Φ b → Gd p α Φ n c B → AreParallel α y
def LimitsOfRows : Prop := AV fun p h C _ _ _ => ∀ (I D : Type) [NormedField D] [CharZero D] [Algebra Ab D] (𝒰 : Ultrafilter I) (l : (I → C) → D) (Φ : I → _) (α y : I → Ix h → C),
  IsStandardPartMap 𝒰 l → (∀ x, l (fun _ => algebraMap Ab C x) = algebraMap Ab D x) → ((∀ i, Dim p (Φ i)) → Dim p fun ζ => ls 𝒰 l (Φ · ζ)) ∧ ((∀ i, ‖α i‖ ≤ 1) →
  (∀ b, (∀ j, Fn 𝒰 (y · j)) → (∀ᶠ i in 𝒰, HasDoubleZeroRow p (α i) (y i) (Φ i) b) → HasDoubleZeroRow p (fun j => l (α · j)) (fun j => l (y · j)) (fun ζ => ls 𝒰 l (Φ · ζ)) b) ∧
  ∀ n c B, (∀ᶠ i in 𝒰, Gd p (α i) (Φ i) n c B) → ∃ B', Gd p (fun j => l (α · j)) (fun ζ => ls 𝒰 l (Φ · ζ)) n c B')
def StandardPartFieldExists : Prop := ∀ (I C : Type) [NormedField C] [IsUltrametricDist C] [IsAlgClosed C] (𝒰 : Ultrafilter I),
  (∃ (D : Type) (_ : NormedField D) (l : (I → C) → D), IsStandardPartMap 𝒰 l) ∧ ∀ (D : Type) [NormedField D] (l : (I → C) → D), IsStandardPartMap 𝒰 l → IsUltrametricDist D ∧ IsAlgClosed D
def UltrafilterLimitEmbedding : Prop := ∀ (I C D : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [IsAlgClosed C] [NormedField D] (𝒰 : Ultrafilter I) (l : (I → C) → D) (ν : I → ℕ),
  IsStandardPartMap 𝒰 l → Tendsto ν 𝒰 atTop → Sat D
def GenericTangentDeterminesPoint : Prop := ∀ (k C : Type) [Field k] [CharZero k] [Field C] [Algebra k C] (h s : ℕ) (c : AffineCurveWithVectorField k h) (z : _ → C) (u : Fin s → C)
  (β : Fin s → Ix h → IntermediateField.adjoin k (Set.range z)) (α : Ix h → C), c.LiesOnAffineCurve z → c.IsSmoothCurvePoint z → c.JetsLinearIndependent z → Transcendental k (z 0) →
  AlgebraicIndependent (IntermediateField.adjoin k (Set.range z)) u → (∀ w, c.IsTangentHyperplane z w ↔ ∃ a : Fin s → C, ∀ i, w i = ∑ l, a l * β l i) → (∀ i, α i = ∑ l, u l * β l i) →
  ¬ AreParallel α (c.jt z 0) ∧ (∀ n : Ix h → k, n ≠ 0 → sy (fun i => algebraMap k C (n i)) α ≠ 0) ∧ ∀ (c' : AffineCurveWithVectorField k h) (z' : _ → C), c'.IsSmoothCurvePoint z' → c'.IsTangentHyperplane z' α → AreParallel (c.jt z 0) (c'.jt z' 0)
def CurvesDeterminedBySubspaces : Prop := AV fun p h E _ _ _ => ∀ (C D : Type) [NormedField C] [CharZero C] [Algebra Ab C] [NormedField D] [CharZero D] [Algebra Ab D] (e : C →ₐ[Ab] E) (e' : D →ₐ[Ab] E)
  Φ Ψ s s' (c : Fin s → AffineCurveWithVectorField C h) (c' : Fin s' → AffineCurveWithVectorField D h) N N', (∀ x, ‖e x‖ = ‖x‖) → (∀ x, ‖e' x‖ = ‖x‖) → Uncountable C → Sat D → CurvesCarryingRows p Φ c N → CurvesCarryingRows p Ψ c' N' →
  (∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, ∀ w ∈ Ψ ζ, e' ∘ w ∈ Submodule.span E ((e ∘ ·) '' Φ ζ)) →
  ∀ (f : MvPolynomial (Ix h) D) d, f.IsHomogeneous d → (∀ v (z : _ → D), (c' v).LiesOnAffineCurve z → MvPolynomial.eval ((c' v).jt z 0) f = 0) →
    ∀ v (z : _ → C), (c v).LiesOnAffineCurve z → MvPolynomial.eval₂ (e' : D →+* E) (e ∘ (c v).jt z 0) f = 0
def NonzeroRowExamples : Prop := ∀ p : ℕ, ∀ [Fact p.Prime], ∃ (_ : Algebra Ab ℂ_[p]) (α y : Ix 2 → ℂ_[p]) (c : AffineCurveWithVectorField ℂ_[p] 2), ¬ AreParallel α y ∧ HasDoubleZeroRow p α y (fun _ => ⊥) 1 ∧ c.IsSmoothIrreducibleNotLine
def OfT : Prop := (GrowthClosure → RowsFullRank → DoubleZeroExcludesGoodForm) ∧ (GrowthClosure → LimitsOfRows) ∧ (StandardPartFieldExists → UltrafilterLimitEmbedding) ∧ (DoubleZeroExcludesGoodForm → GenericTangentDeterminesPoint → CurvesDeterminedBySubspaces)
end ProPGrothendieck.SeriesGrowthTranscendence
