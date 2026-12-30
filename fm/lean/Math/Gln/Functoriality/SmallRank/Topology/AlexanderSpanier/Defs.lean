import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top
abbrev AlexanderSpanierCochain₂ (S D Λ : Type) (q : ℕ) : Type := S → (Fin (q + 1) → D) → Λ
abbrev Fam (S D Λ : Type) [CommRing Λ] : Type := ∀ q, Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)
section alg
variable {S S' D D' Λ : Type} [CommRing Λ]
def dif (q : ℕ) : AlexanderSpanierCochain₂ S D Λ q →ₗ[Λ] AlexanderSpanierCochain₂ S D Λ (q + 1) where
  toFun f σ x := ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) * f σ fun j => x (i.succAbove j)
  map_add' f g := by funext σ x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by funext σ x; simp [Finset.mul_sum, mul_left_comm]
def cyc (P : Fam S D Λ) : Fam S D Λ := fun q => P q ⊓ LinearMap.ker (dif q)
def coboundaryFamily₂ (P : Fam S D Λ) : Fam S D Λ
  | 0 => ⊥
  | q + 1 => (P q).map (dif q)
def IsExactFamily₂ (P : Fam S D Λ) : Prop := ∀ q, cyc P q ≤ coboundaryFamily₂ P q
def cochainCup {p q r : ℕ} (h : p + q = r) (f : AlexanderSpanierCochain₂ S D Λ p) (c : AlexanderSpanierCochain₂ S D Λ q) : AlexanderSpanierCochain₂ S D Λ r :=
  fun σ x => f σ (fun i => x ⟨i, by omega⟩) * c σ fun i => x ⟨p + i, by omega⟩
def pull (π : S' → S) (q : ℕ) : AlexanderSpanierCochain₂ S D Λ q →ₗ[Λ] AlexanderSpanierCochain₂ S' D Λ q := LinearMap.funLeft Λ _ π
def pmap (u : S → D' → D) (q : ℕ) : AlexanderSpanierCochain₂ S D Λ q →ₗ[Λ] AlexanderSpanierCochain₂ S D' Λ q where
  toFun f σ x := f σ fun i => u σ (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def prism (u v : S → D' → D) (q : ℕ) : AlexanderSpanierCochain₂ S D Λ (q + 1) →ₗ[Λ] AlexanderSpanierCochain₂ S D' Λ q where
  toFun f σ x := ∑ i : Fin (q + 1), (-1 : Λ) ^ (i : ℕ) * f σ fun j : Fin (q + 2) =>
    if (j : ℕ) ≤ i then u σ (x (i.predAbove j)) else v σ (x (i.predAbove j))
  map_add' f g := by funext σ x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by funext σ x; simp [Finset.mul_sum, mul_left_comm]
def kernelOperator₂ {q : ℕ} (φ : S → S' → Λ) (f : AlexanderSpanierCochain₂ S' D Λ q) : AlexanderSpanierCochain₂ S D Λ q := fun σ x => ∑ᶠ τ, φ σ τ * f τ x
def diagonalProductKernel (A : Type) (φ : S → S → Λ) : A × S → A × S → Λ := fun p p' => if p.1 = p'.1 then φ p.2 p'.2 else 0
end alg
section top
variable {S D : Type} (Λ : Type) [CommRing Λ] [TopologicalSpace D]
def van (U : Set (S × D)) : Fam S D Λ := fun q =>
  { carrier := {f | ∀ p ∈ U, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), f p.1 x = 0}
    add_mem' := fun ha hb p hp => by
      filter_upwards [ha p hp, hb p hp] with x h h'; simp [h, h']
    zero_mem' := fun p _ => by simp
    smul_mem' := fun c f hf p hp => by
      filter_upwards [hf p hp] with x h; simp [h] }
def IsFibrewiseOpen (U : Set (S × D)) : Prop := ∀ σ, IsOpen {x | (σ, x) ∈ U}
def Cpc (C : Set (S × D)) : Prop := (Prod.fst '' C).Finite ∧ ∀ σ, IsCompact {x | (σ, x) ∈ C}
variable (Γ : Type) [Group Γ] [MulAction Γ S] [MulAction Γ D]
def invt : Fam S D Λ := fun q =>
  { carrier := {f | ∀ (γ : Γ) σ x, f (γ • σ) (fun i => γ • x i) = f σ x}
    add_mem' := fun ha hb γ σ x => by simp [ha γ σ x, hb γ σ x]
    zero_mem' := fun _ _ _ => rfl
    smul_mem' := fun c f hf γ σ x => by simp [hf γ σ x] }
def sat (C : Set (S × D)) : Set (S × D) := {p | ∃ γ : Γ, γ • p ∈ C}
def IsInvariantOpen (U : Set (S × D)) : Prop := IsFibrewiseOpen U ∧ ∀ (γ : Γ) p, p ∈ U → γ • p ∈ U
def neg (U : Set (S × D)) : Fam S D Λ := fun q => invt Λ Γ q ⊓ van Λ U q
def cpt (O : Set (S × D)) : Fam S D Λ := fun q => ⨆ C ∈ {C | Cpc C ∧ C ⊆ O}, neg Λ Γ (sat Γ C)ᶜ q
def relativeCocycles (O : Set (S × D)) : Fam S D Λ := fun q => invt Λ Γ q ⊓ (van Λ O (q + 1)).comap (dif q)
def relativeCoboundaries (O : Set (S × D)) : Fam S D Λ := fun q => coboundaryFamily₂ (invt Λ Γ) q ⊔ neg Λ Γ O q
variable (S D) in
structure Nice (n : ℕ) : Prop where
  cts : ContinuousConstSMul Γ D
  cell : Nonempty (D ≃ₜ (Fin n → ℝ))
  ori : ∀ m : ℕ, 0 < m → ∀ γ : Γ, ∃ h ∈ Subgroup.closure (Set.range fun h : D ≃ₜ D => h ^ m), ∀ x, h x = γ • x
  cnt : Countable S
  prop : ∀ C : Set D, IsCompact C → ∀ σ σ' : S, {γ : Γ | (∃ x ∈ C, γ • x ∈ C) ∧ γ • σ = σ'}.Finite
  free : ∀ (γ : Γ) (σ : S) (x : D), γ • σ = σ → γ • x = x → γ = 1
def IsSec (s : S × D → Γ) : Prop := (∀ (γ : Γ) p, s (γ • p) = γ * s p) ∧
  ∀ σ x, ∃ A : Set Γ, A.Finite ∧ ∀ᶠ y in 𝓝 x, s (σ, y) ∈ A
def Small (σ : S) (V : Set D) : Prop := IsOpen V ∧ ∀ γ : Γ, γ • σ = σ → (∃ x ∈ V, γ • x ∈ V) → γ = 1
end top
section cell
variable {D : Type} (Λ : Type) [CommRing Λ] [TopologicalSpace D]
def locallyZeroCochains (V : Set D) : Fam Unit D Λ := van Λ {p | p.2 ∈ V}
def compactSupportCochains (V : Set D) : Fam Unit D Λ := fun q => ⨆ C ∈ {C | IsCompact C ∧ C ⊆ V}, locallyZeroCochains Λ Cᶜ q
def IsBox {n : ℕ} (e : D ≃ₜ (Fin n → ℝ)) (V : Set D) : Prop := V = Set.univ ∨
  ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ V = {x | ∀ i, e x i ∈ Set.Ioo (a i) (b i)}
variable {Λ}
structure IsOrientation {n : ℕ} (e : D ≃ₜ (Fin n → ℝ)) (I₀ : cyc (compactSupportCochains Λ (Set.univ : Set D)) n →ₗ[Λ] Λ) : Prop where
  vanish : ∀ c (hc : c ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n), c ∈ locallyZeroCochains Λ (Set.univ : Set D) n → I₀ ⟨c, hc⟩ = 0
  coboundaryEqZero₂ : ∀ c (hc : c ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n), c ∈ coboundaryFamily₂ (compactSupportCochains Λ (Set.univ : Set D)) n → I₀ ⟨c, hc⟩ = 0
  other : ∀ V, IsBox e V → ∀ q, q ≠ n → cyc (compactSupportCochains Λ V) q ≤ coboundaryFamily₂ (compactSupportCochains Λ V) q
  inj : ∀ V, IsBox e V → ∀ c (hc : c ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n), c ∈ compactSupportCochains Λ V n → I₀ ⟨c, hc⟩ = 0 →
    c ∈ coboundaryFamily₂ (compactSupportCochains Λ V) n
  sur : ∀ V, IsBox e V → ∃ c, ∃ hc : c ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n, c ∈ compactSupportCochains Λ V n ∧ I₀ ⟨c, hc⟩ = 1
end cell
section pd
variable {S D Λ : Type} [CommRing Λ] [TopologicalSpace D] (Γ : Type) [Group Γ] [MulAction Γ S] [MulAction Γ D]
structure IsKer {S' : Type} [MulAction Γ S'] (φ : S → S' → Λ) : Prop where
  inv : ∀ (γ : Γ) σ τ, φ (γ • σ) (γ • τ) = φ σ τ
  row : ∀ σ, {τ | φ σ τ ≠ 0}.Finite
  col : ∀ τ, {σ | φ σ τ ≠ 0}.Finite
end pd
section geom
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ}
def Cos (_ι : Γ →* 𝒢) (K : Subgroup 𝒢) : Type := 𝒢 ⧸ K
instance : MulAction Γ (Cos ι K) := MulAction.compHom (𝒢 ⧸ K) ι
variable (X : Geom ι K n) (ε : ℝ)
def Short (ℓ : X.Lin) (σ : Cos ι K) (x : X.D) : Prop := X.ht ℓ (Quotient.out (s := QuotientGroup.leftRel K) σ) x < ε
def thinPart : Set (Cos ι K × X.D) := {p | ∃ ℓ, Short X ε ℓ p.1 p.2}
def thinPartLines : Set ((X.Lin × Cos ι K) × X.D) := {p | Short X ε p.1.1 p.1.2 p.2}
def thinPartPlanes : Set ((X.Pln × Cos ι K) × X.D) :=
  {p | ∃ ℓ ℓ', ℓ ≠ ℓ' ∧ X.inc ℓ p.1.1 ∧ X.inc ℓ' p.1.1 ∧ Short X ε ℓ p.1.2 p.2 ∧ Short X ε ℓ' p.1.2 p.2}
def thinPartFlags : Set ((X.Flag × Cos ι K) × X.D) :=
  {p | ((p.1.1.1.1, p.1.2), p.2) ∈ thinPartLines X ε ∧ ((p.1.1.1.2, p.1.2), p.2) ∈ thinPartPlanes X ε}
def prL (p : X.Flag × Cos ι K) : X.Lin × Cos ι K := (p.1.1.1, p.2)
def prP (p : X.Flag × Cos ι K) : X.Pln × Cos ι K := (p.1.1.2, p.2)
end geom
def upTo {Γ : Type} [Group Γ] {j : ℕ} (γ : Fin j → Γ) (i : Fin (j + 1)) : Γ := ((List.ofFn γ).take i).prod
def toCoc {S D Λ Γ V : Type} [Group Γ] [MulAction Γ D] (x₀ : D) (e : (S → Λ) → V) {j : ℕ} (f : AlexanderSpanierCochain₂ S D Λ j) :
    (Fin j → Γ) → V := fun γ => e fun σ => f σ fun i => upTo γ i • x₀
end ArithmeticGroupCohomology.Top
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top
def Alg : Prop := ∀ (S S' D D' Λ : Type) [CommRing Λ],
  (∀ q (f : AlexanderSpanierCochain₂ S D Λ q), dif (q + 1) (dif q f) = 0) ∧
  (∀ p q (f : AlexanderSpanierCochain₂ S D Λ p) (c : AlexanderSpanierCochain₂ S D Λ q), dif (p + q) (cochainCup rfl f c) =
    cochainCup (by omega : (p + 1) + q = p + q + 1) (dif p f) c + (-1) ^ p * cochainCup (by omega : p + (q + 1) = p + q + 1) f (dif q c)) ∧
  (∀ (π : S' → S) q (f : AlexanderSpanierCochain₂ S D Λ q), dif q (pull π q f) = pull π (q + 1) (dif q f)) ∧
  (∀ (u : S → D' → D) q (f : AlexanderSpanierCochain₂ S D Λ q), dif q (pmap u q f) = pmap u (q + 1) (dif q f)) ∧
  (∀ (u v : S → D' → D) q (f : AlexanderSpanierCochain₂ S D Λ (q + 1)),
    pmap v (q + 1) f - pmap u (q + 1) f = dif q (prism u v q f) + prism u v (q + 1) (dif (q + 1) f)) ∧
  (∀ (u v : S → D' → D) (f : AlexanderSpanierCochain₂ S D Λ 0), dif 0 f = 0 → pmap u 0 f = pmap v 0 f) ∧
  ∀ (φ : S → S' → Λ) q (f : AlexanderSpanierCochain₂ S' D Λ q), (∀ σ, {τ | φ σ τ ≠ 0}.Finite) → dif q (kernelOperator₂ φ f) = kernelOperator₂ φ (dif q f)
def StarHull {D : Type} [TopologicalSpace D] (U C : Set D) : Prop := ∃ C', IsCompact C' ∧ C ⊆ C' ∧ C' ⊆ U ∧
  ∃ (r : ℕ) (φ : D → Fin r → ℝ), Topology.IsEmbedding φ ∧ ∃ x ∈ C', ∀ y ∈ C', segment ℝ (φ x) (φ y) ⊆ φ '' C'
def Acyc : Prop := ∀ (S D Λ : Type) [CommRing Λ] [TopologicalSpace D] [T2Space D] [LocallyCompactSpace D]
  [SecondCountableTopology D] (U : Set (S × D)), IsFibrewiseOpen U → (∀ σ, ∃ x, (σ, x) ∈ U) →
  (∀ σ (C : Set D), IsCompact C → C ⊆ {x | (σ, x) ∈ U} → StarHull {x | (σ, x) ∈ U} C) → IsExactFamily₂ (van Λ U)
def Eqv : Prop := ∀ (S D Λ Γ : Type) [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
  [ContinuousConstSMul Γ D] (s : S × D → Γ) (U : Set (S × D)), IsSec Γ s → IsInvariantOpen Γ U → IsExactFamily₂ (van Λ U) → IsExactFamily₂ (neg Λ Γ U)
def SecEx : Prop := ∀ (S D Γ : Type) [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D] (n : ℕ),
  Nice S D Γ n → ∃ s : S × D → Γ, IsSec Γ s
def Split : Prop := ∀ (S D Λ Γ : Type) [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
  (n : ℕ), Nice S D Γ n →
  (∀ U₁ U₂ : Set (S × D), IsInvariantOpen Γ U₁ → IsInvariantOpen Γ U₂ → ∀ q,
    neg Λ Γ (U₁ ∩ U₂) q ≤ neg Λ Γ U₁ q ⊔ neg Λ Γ U₂ q ∧ cpt Λ Γ (U₁ ∪ U₂) q ≤ cpt Λ Γ U₁ q ⊔ cpt Λ Γ U₂ q ∧
    cpt Λ Γ U₁ q ⊓ cpt Λ Γ U₂ q ≤ cpt Λ Γ (U₁ ∩ U₂) q) ∧
  ∀ U : ℕ → Set (S × D), Monotone U → (∀ j, IsInvariantOpen Γ (U j)) → ∀ q,
    cpt Λ Γ (⋃ j, U j) q = ⨆ j, cpt Λ Γ (U j) q ∧
    ∀ f : ℕ → AlexanderSpanierCochain₂ S D Λ q, (∀ j, f j ∈ invt Λ Γ q) → (∀ j, f (j + 1) - f j ∈ van Λ (U j) q) →
      ∃ g ∈ invt Λ Γ q, ∀ j, g - f j ∈ van Λ (U j) q
def Box : Prop := ∀ (D Λ : Type) [CommRing Λ] [TopologicalSpace D] (n : ℕ) (e : D ≃ₜ (Fin n → ℝ)),
  ∃ I₀, IsOrientation e I₀ ∧ ∀ h : D ≃ₜ D, ∃ u : Λ, ∀ c c' (hc : c ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n)
    (hc' : c' ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n), c' = pmap (fun _ x => h x) n c → I₀ ⟨c', hc'⟩ = u * I₀ ⟨c, hc⟩
end ArithmeticGroupCohomology.Top
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.CoboundaryZigzag
open ArithmeticGroupCohomology.Top
section cobound
variable {X A : Type} (R : Type) [CommRing R] [AddCommGroup A] [Module R A]
def cobd (a : ℕ) (c : (Fin (a + 1) → X) → A) : (Fin (a + 2) → X) → A :=
  fun g => ∑ i : Fin (a + 2), (-1 : R) ^ (i : ℕ) • c fun j => g (i.succAbove j)

theorem cobd_sub (a : ℕ) (c e : (Fin (a + 1) → X) → A) :
    cobd R a (fun y => c y - e y) = fun g => cobd R a c g - cobd R a e g := by
  funext g; simp [cobd, smul_sub, Finset.sum_sub_distrib]

theorem cons_above {a : ℕ} (t : X) (g : Fin (a + 2) → X) (i : Fin (a + 2)) :
    (fun j : Fin (a + 2) => (Fin.cons t g : Fin (a + 3) → X) (i.succ.succAbove j)) =
      Fin.cons t fun j => g (i.succAbove j) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp

theorem cobd_cons (a : ℕ) (c : (Fin (a + 2) → X) → A) (t : X) (g : Fin (a + 2) → X) :
    cobd R (a + 1) c (Fin.cons t g) = c g - cobd R a (fun y => c (Fin.cons t y)) g := by
  simp only [cobd]
  rw [Fin.sum_univ_succ]
  simp only [cons_above, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib,
    Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.cons_succ, sub_eq_add_neg]

theorem cobd_low (c : (Fin 1 → X) → A) (g : Fin 2 → X) :
    cobd R 0 c g = c (fun _ => g 1) - c (fun _ => g 0) := by
  have e0 : (fun j : Fin 1 => g ((0 : Fin 2).succAbove j)) = fun _ => g 1 := by
    funext j; rw [Subsingleton.elim j 0]; rfl
  have e1 : (fun j : Fin 1 => g ((1 : Fin 2).succAbove j)) = fun _ => g 0 := by
    funext j; rw [Subsingleton.elim j 0]; rfl
  change ∑ i : Fin 2, (-1 : R) ^ (i : ℕ) • c (fun j => g (i.succAbove j)) = _
  rw [Fin.sum_univ_two]
  simp only [e0, e1]
  simp [sub_eq_add_neg]

theorem cobd_base (c : (Fin 1 → X) → A) (g : Fin 3 → X) : cobd R 1 (cobd R 0 c) g = 0 := by
  change ∑ i : Fin 3, (-1 : R) ^ (i : ℕ) • cobd R 0 c (fun j => g (i.succAbove j)) = 0
  rw [Fin.sum_univ_three]
  simp only [cobd_low]
  have a1 : (0 : Fin 3).succAbove 1 = 2 := rfl
  have a2 : (0 : Fin 3).succAbove 0 = 1 := rfl
  have a3 : (1 : Fin 3).succAbove 1 = 2 := rfl
  have a4 : (1 : Fin 3).succAbove 0 = 0 := rfl
  have a5 : (2 : Fin 3).succAbove 1 = 1 := rfl
  have a6 : (2 : Fin 3).succAbove 0 = 0 := rfl
  simp only [a1, a2, a3, a4, a5, a6]
  simp

theorem cobd_cobd (a : ℕ) (c : (Fin (a + 1) → X) → A) : cobd R (a + 1) (cobd R a c) = fun _ => 0 := by
  induction a with
  | zero => funext g; exact cobd_base R c g
  | succ a ih =>
    funext g
    rw [← Fin.cons_self_tail g, cobd_cons]
    have e : (fun y => cobd R (a + 1) c (Fin.cons (g 0) y)) =
        fun y => c y - cobd R a (fun y' => c (Fin.cons (g 0) y')) y := by
      funext y; exact cobd_cons R a c (g 0) y
    rw [e, cobd_sub, ih]
    simp
end cobound

section chains
variable {S D Λ Γ : Type} [CommRing Λ]

theorem dif_dif (q : ℕ) (f : AlexanderSpanierCochain₂ S D Λ q) : dif (q + 1) (dif q f) = 0 := by
  funext σ
  exact cobd_cobd Λ q (f σ)

theorem dif_cobd {a b : ℕ} (F : (Fin (a + 1) → Γ) → AlexanderSpanierCochain₂ S D Λ b) (g : Fin (a + 2) → Γ) :
    dif b (cobd Λ a F g) = cobd Λ a (fun g' => dif b (F g')) g := by
  simp [cobd, map_sum, map_smul]

variable [TopologicalSpace D]

theorem mem_van {U : Set (S × D)} {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} :
    f ∈ van Λ U q ↔ ∀ p ∈ U, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), f p.1 x = 0 := Iff.rfl

theorem dif_van {U : Set (S × D)} {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ van Λ U q) :
    dif q f ∈ van Λ U (q + 1) := by
  intro p hp
  have h1 : ∀ i : Fin (q + 2), ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => p.2),
      f p.1 (fun j => x (i.succAbove j)) = 0 := fun i => by
    have c : Continuous (fun x : Fin (q + 2) → D => fun j => x (i.succAbove j)) :=
      continuous_pi fun j => continuous_apply _
    exact (c.tendsto (fun _ => p.2)).eventually (hf p hp)
  filter_upwards [eventually_all.2 h1] with x hx
  change ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) * f p.1 (fun j => x (i.succAbove j)) = 0
  simp [hx]

variable [Group Γ] [MulAction Γ S] [MulAction Γ D]

theorem van_move [ContinuousConstSMul Γ D] {U : Set (S × D)} (hU : IsInvariantOpen Γ U) (γ : Γ) {b : ℕ}
    {f : AlexanderSpanierCochain₂ S D Λ b} (hf : f ∈ van Λ U b) :
    (fun σ x => f (γ • σ) (fun i => γ • x i) : AlexanderSpanierCochain₂ S D Λ b) ∈ van Λ U b := by
  intro p hp
  have c : Continuous (fun x : Fin (b + 1) → D => fun i => γ • x i) :=
    continuous_pi fun i => (continuous_apply i).const_smul γ
  exact (c.tendsto _).eventually (hf (γ • p) (hU.2 γ p hp))

variable (Λ Γ) in
def Cell (U : Set (S × D)) (a b : ℕ) (F : (Fin (a + 1) → Γ) → AlexanderSpanierCochain₂ S D Λ b) : Prop :=
  (∀ g, F g ∈ van Λ U b) ∧
    ∀ (γ : Γ) g σ x, F (fun i => γ * g i) (γ • σ) (fun i => γ • x i) = F g σ x

variable {U : Set (S × D)} {a b : ℕ}

theorem cell_dif {F : (Fin (a + 1) → Γ) → AlexanderSpanierCochain₂ S D Λ b} (h : Cell Λ Γ U a b F) :
    Cell Λ Γ U a (b + 1) fun g => dif b (F g) := by
  refine ⟨fun g => dif_van (h.1 g), fun γ g σ x => ?_⟩
  change ∑ i : Fin (b + 2), (-1 : Λ) ^ (i : ℕ) * F _ (γ • σ) (fun j => γ • x (i.succAbove j)) =
    ∑ i : Fin (b + 2), (-1 : Λ) ^ (i : ℕ) * F g σ (fun j => x (i.succAbove j))
  exact Finset.sum_congr rfl fun i _ => congrArg _ (h.2 γ g σ _)

theorem cell_cobd {F : (Fin (a + 1) → Γ) → AlexanderSpanierCochain₂ S D Λ b} (h : Cell Λ Γ U a b F) :
    Cell Λ Γ U (a + 1) b (cobd Λ a F) := by
  refine ⟨fun g => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h.1 _), fun γ g σ x => ?_⟩
  simp only [cobd, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (h.2 γ (fun j => g (i.succAbove j)) σ x)

theorem cell_sub {F F' : (Fin (a + 1) → Γ) → AlexanderSpanierCochain₂ S D Λ b} (h : Cell Λ Γ U a b F)
    (h' : Cell Λ Γ U a b F') : Cell Λ Γ U a b fun g => F g - F' g := by
  refine ⟨fun g => Submodule.sub_mem _ (h.1 g) (h'.1 g), fun γ g σ x => ?_⟩
  simp only [Pi.sub_apply, h.2, h'.2]

def sectionContraction₂ (s : S × D → Γ) (v : (Fin (a + 2) → Γ) → AlexanderSpanierCochain₂ S D Λ b) : (Fin (a + 1) → Γ) → AlexanderSpanierCochain₂ S D Λ b :=
  fun g σ x => v (Fin.cons (s (σ, x 0)) g) σ x

theorem cell_sectionContraction₂ {s : S × D → Γ} (hs : IsSec Γ s) {v : (Fin (a + 2) → Γ) → AlexanderSpanierCochain₂ S D Λ b}
    (h : Cell Λ Γ U (a + 1) b v) : Cell Λ Γ U a b (sectionContraction₂ s v) := by
  refine ⟨fun g p hp => ?_, fun γ g σ x => ?_⟩
  · obtain ⟨A, hA, hy⟩ := hs.2 p.1 p.2
    have c : Continuous (fun x : Fin (b + 1) → D => x 0) := continuous_apply 0
    have h1 := (c.tendsto (fun _ => p.2)).eventually hy
    have h2 : ∀ᶠ x in 𝓝 (fun _ : Fin (b + 1) => p.2), ∀ t ∈ A, v (Fin.cons t g) p.1 x = 0 :=
      (eventually_all_finite hA).2 fun t _ => h.1 _ p hp
    filter_upwards [h1, h2] with x e1 e2
    exact e2 _ e1
  · have e : s (γ • σ, γ • x 0) = γ * s (σ, x 0) := hs.1 γ (σ, x 0)
    have e' : (Fin.cons (γ * s (σ, x 0)) (fun i => γ * g i) : Fin (a + 2) → Γ) =
        fun i => γ * (Fin.cons (s (σ, x 0)) g : Fin (a + 2) → Γ) i := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    simp only [sectionContraction₂, e, e']
    exact h.2 γ _ σ x

theorem cobd_sectionContraction (s : S × D → Γ) {v : (Fin (a + 2) → Γ) → AlexanderSpanierCochain₂ S D Λ b}
    (hv : cobd Λ (a + 1) v = fun _ => 0) : cobd Λ a (sectionContraction₂ s v) = v := by
  funext g σ x
  have h := cobd_cons Λ a v (s (σ, x 0)) g
  rw [hv] at h
  have h' := congrFun (congrFun h σ) x
  simp only [Pi.zero_apply, Pi.sub_apply] at h'
  have e : cobd Λ a (sectionContraction₂ s v) g σ x = cobd Λ a (fun y => v (Fin.cons (s (σ, x 0)) y)) g σ x := by
    simp only [cobd, Finset.sum_apply, Pi.smul_apply, sectionContraction₂]
  rw [e]
  exact (sub_eq_zero.1 h'.symm).symm

variable [ContinuousConstSMul Γ D]

theorem low_zero (hE : IsExactFamily₂ (van Λ U)) {f : AlexanderSpanierCochain₂ S D Λ 0} (hf : f ∈ van Λ U 0) (hd : dif 0 f = 0) :
    f = 0 := by
  have : f ∈ coboundaryFamily₂ (van Λ U) 0 := hE 0 ⟨hf, hd⟩
  exact this

theorem col_exact (hU : IsInvariantOpen Γ U) (hE : IsExactFamily₂ (van Λ U)) {z : (Fin (a + 1) → Γ) → AlexanderSpanierCochain₂ S D Λ (b + 1)}
    (hz : Cell Λ Γ U a (b + 1) z) (hd : ∀ g, dif (b + 1) (z g) = 0) :
    ∃ w, Cell Λ Γ U a b w ∧ ∀ g, dif b (w g) = z g := by
  have h0 : ∀ g, ∃ w₀ ∈ van Λ U b, dif b w₀ = z g := fun g => hE (b + 1) ⟨hz.1 g, hd g⟩
  choose w₀ hw₀ hdw using h0
  refine ⟨fun g σ x => w₀ (fun i => (g 0)⁻¹ * g i) ((g 0)⁻¹ • σ) (fun i => (g 0)⁻¹ • x i),
    ⟨fun g => van_move hU _ (hw₀ _), fun γ g σ x => ?_⟩, fun g => ?_⟩
  · have e : (γ * g 0)⁻¹ * γ = (g 0)⁻¹ := by group
    simp only [smul_smul, ← mul_assoc, e]
  · funext σ x
    have h := congrFun (congrFun (hdw fun i => (g 0)⁻¹ * g i) ((g 0)⁻¹ • σ)) fun i => (g 0)⁻¹ • x i
    rw [hz.2] at h
    exact h

theorem zigzag {s : S × D → Γ} (hs : IsSec Γ s) (hU : IsInvariantOpen Γ U) (hE : IsExactFamily₂ (van Λ U)) (b : ℕ) :
    ∀ (a : ℕ) (z : (Fin (a + 1) → Γ) → AlexanderSpanierCochain₂ S D Λ (b + 1)), Cell Λ Γ U a (b + 1) z →
      (∀ g, dif (b + 1) (z g) = 0) → cobd Λ a z = (fun _ => 0) →
      ∃ w, Cell Λ Γ U a b w ∧ cobd Λ a w = (fun _ => 0) ∧ ∀ g, dif b (w g) = z g := by
  induction b with
  | zero =>
    intro a z hz hd hc
    obtain ⟨w, hw, hdw⟩ := col_exact hU hE hz hd
    refine ⟨w, hw, ?_, hdw⟩
    funext g
    refine low_zero hE ((cell_cobd hw).1 g) ?_
    rw [dif_cobd, funext hdw, hc]
  | succ b ih =>
    intro a z hz hd hc
    obtain ⟨w, hw, hdw⟩ := col_exact hU hE hz hd
    have hdc : ∀ g, dif (b + 1) (cobd Λ a w g) = 0 := fun g => by
      rw [dif_cobd, funext hdw, hc]
    obtain ⟨v, hv, hcv, hdv⟩ := ih (a + 1) (cobd Λ a w) (cell_cobd hw) hdc (cobd_cobd Λ a w)
    have hu := cell_sectionContraction₂ hs hv
    have hk := cobd_sectionContraction s hcv
    refine ⟨fun g => w g - dif b (sectionContraction₂ s v g), cell_sub hw (cell_dif hu), ?_, fun g => ?_⟩
    · rw [cobd_sub]
      funext g
      rw [← dif_cobd, hk, hdv, sub_self]
    · rw [map_sub, hdw, dif_dif, sub_zero]

theorem exa_neg_of_exa_van {s : S × D → Γ} (hs : IsSec Γ s) (hU : IsInvariantOpen Γ U) (hE : IsExactFamily₂ (van Λ U)) :
    IsExactFamily₂ (neg Λ Γ U) := by
  intro q f hf
  obtain ⟨⟨hi, hv⟩, hd⟩ := hf
  cases q with
  | zero => exact low_zero hE hv hd
  | succ q =>
    have hz : Cell Λ Γ U 0 (q + 1) fun _ => f := ⟨fun _ => hv, fun γ _ σ x => hi γ σ x⟩
    obtain ⟨w, hw, hc, hdw⟩ := zigzag hs hU hE q 0 (fun _ => f) hz (fun _ => hd)
      (by funext g; rw [cobd_low, sub_self])
    refine ⟨w fun _ => 1, ⟨fun γ σ x => ?_, hw.1 _⟩, hdw _⟩
    have h := hw.2 γ (fun _ => 1) σ x
    have h2 : w (fun _ => γ) = w (fun _ => 1) := by
      have := congrFun hc ![1, γ]
      rw [cobd_low] at this
      exact sub_eq_zero.1 this
    simp only [mul_one] at h
    rw [h2] at h
    exact h
end chains
end ArithmeticGroupCohomology.CoboundaryZigzag
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.AlexanderSpanierHomotopy
variable {D D' Λ : Type} [CommRing Λ]
def dd (n : ℕ) (g : (Fin n → D) → Λ) : (Fin (n + 1) → D) → Λ :=
  fun x => ∑ i : Fin (n + 1), (-1 : Λ) ^ (i : ℕ) * g fun j => x (i.succAbove j)
def con {n : ℕ} (a : D) (g : (Fin (n + 1) → D) → Λ) : (Fin n → D) → Λ := fun y => g (Fin.cons a y)

theorem tupleDifferential_cons (n : ℕ) (g : (Fin (n + 1) → D) → Λ) (a : D) (y : Fin (n + 1) → D) :
    dd (n + 1) g (Fin.cons a y) = g y - dd n (con a g) y := by
  unfold dd con
  rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : (fun j => (Fin.cons a y : Fin (n + 2) → D) (i.succ.succAbove j)) =
        Fin.cons a fun j => y (i.succAbove j) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp [Fin.succ_succAbove_succ]
    rw [h]; simp [pow_succ]

theorem con_dd_eq_sub (n : ℕ) (g : (Fin (n + 1) → D) → Λ) (a : D) :
    con a (dd (n + 1) g) = g - dd n (con a g) := by
  funext y; exact tupleDifferential_cons n g a y

theorem tupleDifferential_sub (n : ℕ) (g k : (Fin n → D) → Λ) : dd n (g - k) = dd n g - dd n k := by
  funext x; simp [dd, mul_sub, Finset.sum_sub_distrib]

theorem tupleDifferential_zero (n : ℕ) : dd n (0 : (Fin n → D) → Λ) = 0 := by
  funext x; simp [dd]

theorem tupleDifferential_smul (n : ℕ) (t : Λ) (g : (Fin n → D) → Λ) : dd n (fun x => t * g x) = fun x => t * dd n g x := by
  funext x; simp [dd, Finset.mul_sum, mul_left_comm]

theorem tupleDifferential_nil (k : (Fin 0 → D) → Λ) (w : Fin 1 → D) (z : Fin 0 → D) : dd 0 k w = k z := by
  have h : ∀ y : Fin 0 → D, k y = k z := fun y => by rw [Subsingleton.elim y z]
  simp only [dd, Finset.univ_unique, Finset.sum_singleton]
  simp
  exact h _

theorem dd_dd_eq_zero (n : ℕ) (g : (Fin n → D) → Λ) : dd (n + 1) (dd n g) = 0 := by
  induction n with
  | zero =>
    funext x
    rw [← Fin.cons_self_tail x, tupleDifferential_cons]
    have : ∀ z : Fin 0 → D, z = Fin.elim0 := fun z => Subsingleton.elim _ _
    simp [dd, con, this]
  | succ m ih =>
    funext x
    rw [← Fin.cons_self_tail x, tupleDifferential_cons, con_dd_eq_sub, tupleDifferential_sub, ih]
    simp
end ArithmeticGroupCohomology.AlexanderSpanierHomotopy
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.AlexanderSpanierHomotopy
variable {D D' Λ : Type} [CommRing Λ]
def cup {p q r : ℕ} (h : p + q = r) (f : (Fin (p + 1) → D) → Λ) (c : (Fin (q + 1) → D) → Λ) :
    (Fin (r + 1) → D) → Λ :=
  fun x => f (fun i => x ⟨i, by omega⟩) * c fun i => x ⟨p + i, by omega⟩

theorem con_cup {p q r : ℕ} (h : p + 1 + q = r + 1) (h' : p + q = r) (f : (Fin (p + 2) → D) → Λ)
    (c : (Fin (q + 1) → D) → Λ) (a : D) : con a (cup h f c) = cup h' (con a f) c := by
  funext y
  unfold con cup
  congr 2
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · have e : (⟨(i.succ : Fin (p + 2)), by omega⟩ : Fin (r + 2)) = Fin.succ ⟨i, by omega⟩ := by
        ext; simp
      rw [Fin.cons_succ, e, Fin.cons_succ]
  · funext i
    have e : (⟨p + 1 + i, by omega⟩ : Fin (r + 2)) = Fin.succ ⟨p + i, by omega⟩ := by
      ext; simp; omega
    rw [e, Fin.cons_succ]

theorem cup_sub {p q r : ℕ} (h : p + q = r) (f f' : (Fin (p + 1) → D) → Λ)
    (c : (Fin (q + 1) → D) → Λ) : cup h (f - f') c = cup h f c - cup h f' c := by
  funext x; simp [cup, sub_mul]

theorem cup_zero_cons {q : ℕ} (h : 0 + q = q) (f : (Fin 1 → D) → Λ) (c : (Fin (q + 1) → D) → Λ)
    (a : D) (y : Fin q → D) :
    cup h f c (Fin.cons a y) = f (fun _ => a) * c (Fin.cons a y) := by
  unfold cup
  congr 2
  · funext i
    have e : (⟨(i : ℕ), by omega⟩ : Fin (q + 2)) = 0 := by ext; simp
    simp [e]
  · funext i
    congr 1
    ext; simp

theorem cup_zero_left {q r : ℕ} (h : 0 + 1 + q = r + 1) (f : (Fin 2 → D) → Λ) (c : (Fin (q + 1) → D) → Λ)
    (a : D) (y : Fin (r + 1) → D) (hq : r = q) :
    cup h f c (Fin.cons a y) = f (Fin.cons a fun _ => y ⟨0, by omega⟩) * c fun i => y ⟨i, by omega⟩ := by
  unfold cup
  congr 2
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · have e : (⟨(i.succ : Fin 2), by omega⟩ : Fin (r + 2)) = Fin.succ ⟨0, by omega⟩ := by
        ext; simp
      rw [Fin.cons_succ, e, Fin.cons_succ]
  · funext i
    have e : (⟨0 + 1 + i, by omega⟩ : Fin (r + 2)) = Fin.succ ⟨i, by omega⟩ := by
      ext; simp; omega
    rw [e, Fin.cons_succ]

theorem leib (p : ℕ) : ∀ (q r : ℕ) (h : p + q = r) (h₁ : p + 1 + q = r + 1) (h₂ : p + (q + 1) = r + 1)
    (f : (Fin (p + 1) → D) → Λ) (c : (Fin (q + 1) → D) → Λ),
    dd (r + 1) (cup h f c) = fun x => cup h₁ (dd (p + 1) f) c x + (-1) ^ p * cup h₂ f (dd (q + 1) c) x := by
  induction p with
  | zero =>
    intro q r h h₁ h₂ f c
    obtain rfl : r = q := by omega
    funext x
    rw [← Fin.cons_self_tail x]
    generalize x 0 = a
    generalize Fin.tail x = y
    have hc : con a (cup h f c) = fun z => f (fun _ => a) * con a c z := by
      funext z; exact cup_zero_cons h f c a z
    have hd : ∀ w, dd 0 (con a f) w = f fun _ => a := by
      intro w
      rw [tupleDifferential_nil _ w Fin.elim0]
      unfold con
      congr 1
      funext i
      have : i = 0 := Fin.ext (by have := i.isLt; simp)
      simp [this]
    rw [tupleDifferential_cons r (cup h f c) a y, hc, tupleDifferential_smul, cup_zero_left h₁ _ c a y rfl, cup_zero_cons h₂,
      tupleDifferential_cons r c a y, tupleDifferential_cons 0 f a _, hd]
    have hy : cup h f c y = f (fun _ => y ⟨0, by omega⟩) * c y := by
      unfold cup
      congr 2
      · funext i
        congr 1
        ext; simp
      · funext i
        congr 1
        ext; simp
    rw [hy]
    have hy' : (fun i : Fin (r + 1) => y ⟨i, by omega⟩) = y := rfl
    rw [hy']
    simp only [pow_zero, one_mul]
    ring
  | succ p ih =>
    intro q r h h₁ h₂ f c
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨p + q, by omega⟩
    funext x
    rw [← Fin.cons_self_tail x]
    generalize x 0 = a
    generalize Fin.tail x = y
    have hs : p + q = s := by omega
    have e₁ : cup h₁ (dd (p + 1 + 1) f) c (Fin.cons a y) = con a (cup h₁ (dd (p + 1 + 1) f) c) y := rfl
    have e₂ : cup h₂ f (dd (q + 1) c) (Fin.cons a y) = con a (cup h₂ f (dd (q + 1) c)) y := rfl
    rw [tupleDifferential_cons, con_cup h hs, ih q s hs h (by omega), e₁, e₂, con_cup h₁ h, con_cup h₂ (by omega), con_dd_eq_sub,
      cup_sub]
    simp only [Pi.sub_apply, pow_succ]
    ring
end ArithmeticGroupCohomology.AlexanderSpanierHomotopy
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.AlexanderSpanierHomotopy
variable {D D' Λ : Type} [CommRing Λ]
def entrywisePullback {n : ℕ} (u : D' → D) (g : (Fin n → D) → Λ) : (Fin n → D') → Λ := fun x => g fun i => u (x i)
def pr (u v : D' → D) (n : ℕ) (g : (Fin (n + 1) → D) → Λ) : (Fin n → D') → Λ :=
  fun x => ∑ i : Fin n, (-1 : Λ) ^ (i : ℕ) * g fun j =>
    if (j : ℕ) ≤ i then u (x (i.predAbove j)) else v (x (i.predAbove j))

theorem dd_pmp_comm (n : ℕ) (u : D' → D) (g : (Fin n → D) → Λ) : dd n (entrywisePullback u g) = entrywisePullback u (dd n g) := rfl

theorem entrywisePullback_cons {n : ℕ} (u : D' → D) (g : (Fin (n + 1) → D) → Λ) (a : D') (y : Fin n → D') :
    entrywisePullback u g (Fin.cons a y) = g (Fin.cons (u a) fun i => u (y i)) := by
  unfold entrywisePullback
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem prismOperator_cons₂ (u v : D' → D) (n : ℕ) (g : (Fin (n + 2) → D) → Λ) (a : D') (y : Fin n → D') :
    pr u v (n + 1) g (Fin.cons a y) =
      g (Fin.cons (u a) (Fin.cons (v a) fun i => v (y i))) - pr u v n (con (u a) g) y := by
  unfold pr con
  rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_mul]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : (fun j : Fin (n + 2) => if (j : ℕ) ≤ (i.succ : Fin (n + 1)) then
          u ((Fin.cons a y : Fin (n + 1) → D') (i.succ.predAbove j))
        else v ((Fin.cons a y : Fin (n + 1) → D') (i.succ.predAbove j))) =
        Fin.cons (u a) fun j : Fin (n + 1) => if (j : ℕ) ≤ i then u (y (i.predAbove j))
          else v (y (i.predAbove j)) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · have e : i.succ.predAbove 0 = 0 := by
          rw [Fin.predAbove_of_le_castSucc _ _ (Fin.zero_le _)]; rfl
        simp [e]
      · simp [Fin.succ_predAbove_succ]
    rw [h]; simp [pow_succ]

theorem prismOperator_zero (u v : D' → D) (g : (Fin 1 → D) → Λ) : pr u v 0 g = 0 := by
  funext x; simp [pr]

theorem prismOperator_sub₂ (u v : D' → D) (n : ℕ) (g k : (Fin (n + 1) → D) → Λ) :
    pr u v n (g - k) = pr u v n g - pr u v n k := by
  funext x; simp [pr, mul_sub, Finset.sum_sub_distrib]

theorem hom (u v : D' → D) (n : ℕ) (g : (Fin (n + 1) → D) → Λ) :
    entrywisePullback v g - entrywisePullback u g = dd n (pr u v n g) + pr u v (n + 1) (dd (n + 1) g) := by
  induction n with
  | zero =>
    funext x
    rw [← Fin.cons_self_tail x]
    generalize x 0 = a
    generalize Fin.tail x = y
    rw [Pi.sub_apply, Pi.add_apply, prismOperator_zero, tupleDifferential_zero, entrywisePullback_cons, entrywisePullback_cons, prismOperator_cons₂, prismOperator_zero,
      tupleDifferential_cons 0 g (u a), tupleDifferential_nil _ _ fun i => u (y i)]
    simp only [Pi.zero_apply, con]
    ring
  | succ m ih =>
    funext x
    rw [← Fin.cons_self_tail x]
    generalize x 0 = a
    generalize Fin.tail x = y
    have hA : con a (pr u v (m + 1) g) = entrywisePullback v (con (v a) (con (u a) g)) - pr u v m (con (u a) g) := by
      funext z
      simp only [con, Pi.sub_apply]
      rw [prismOperator_cons₂]
      rfl
    have hI := congrFun (ih (con (u a) g)) y
    simp only [Pi.sub_apply, Pi.add_apply] at hI
    generalize hk : con (u a) g = k at hI hA
    have h1 : entrywisePullback v k y = k fun i => v (y i) := rfl
    have h2 : entrywisePullback u k y = g (Fin.cons (u a) fun i => u (y i)) := by rw [← hk]; rfl
    have h3 : entrywisePullback v (dd m (con (v a) k)) y = dd m (con (v a) k) fun i => v (y i) := rfl
    rw [h1, h2] at hI
    rw [Pi.sub_apply, Pi.add_apply, entrywisePullback_cons, entrywisePullback_cons, tupleDifferential_cons m _ a y, hA, tupleDifferential_sub, dd_pmp_comm, Pi.sub_apply, h3,
      prismOperator_cons₂ u v (m + 1) (dd (m + 2) g) a y, con_dd_eq_sub, hk, prismOperator_sub₂, Pi.sub_apply, tupleDifferential_cons (m + 1) g (u a), hk,
      tupleDifferential_cons m k (v a)]
    linear_combination hI
end ArithmeticGroupCohomology.AlexanderSpanierHomotopy
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top
open ArithmeticGroupCohomology.AlexanderSpanierHomotopy

theorem alg : Alg := by
  intro S S' D D' Λ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q f
    funext σ
    exact dd_dd_eq_zero (q + 1) (f σ)
  · intro p q f c
    funext σ x
    have h := congrFun (leib p q (p + q) rfl (by omega) (by omega) (f σ) (c σ)) x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
    exact h
  · intro π q f
    rfl
  · intro u q f
    rfl
  · intro u v q f
    funext σ
    exact hom (u σ) (v σ) (q + 1) (f σ)
  · intro u v f h
    funext σ x
    have h₁ : dd (0 + 1) (f σ) = 0 := congrFun h σ
    have h₀ : pr (u σ) (v σ) (0 + 1) (0 : (Fin (0 + 1 + 1) → D) → Λ) = 0 := by
      funext y; simp [pr]
    have h₂ := hom (u σ) (v σ) 0 (f σ)
    rw [h₁, h₀, prismOperator_zero, tupleDifferential_zero, add_zero, sub_eq_zero] at h₂
    exact (congrFun h₂ x).symm
  · intro φ q f hφ
    funext σ x
    have key : ∀ F : S' → Λ, ∑ᶠ τ, φ σ τ * F τ = ∑ τ ∈ (hφ σ).toFinset, φ σ τ * F τ := fun F =>
      finsum_eq_sum_of_support_subset _ fun τ hτ => by
        simp only [Function.mem_support] at hτ
        simpa using left_ne_zero_of_mul hτ
    show ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) * (∑ᶠ τ, φ σ τ * f τ fun j => x (i.succAbove j)) =
      ∑ᶠ τ, φ σ τ * ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) * f τ fun j => x (i.succAbove j)
    simp only [key]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end ArithmeticGroupCohomology.Top
end
end
section
set_option linter.unusedSectionVars false
namespace ArithmeticGroupCohomology.Top

theorem eqv : Eqv := by
  intro S D Λ Γ _ _ _ _ _ _ s U hs hU hE
  exact ArithmeticGroupCohomology.CoboundaryZigzag.exa_neg_of_exa_van hs hU hE

end ArithmeticGroupCohomology.Top
end
section
open Topology Filter Metric
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.SmallZeroCochains
open ArithmeticGroupCohomology.Top

section basic
variable {X : Type} [PseudoMetricSpace X]

def Near {q : ℕ} (δ : ℝ) (p : Fin (q + 1) → X) : Prop := ∀ i j, dist (p i) (p j) < δ

theorem Near.mono {q : ℕ} {δ δ' : ℝ} {p : Fin (q + 1) → X} (h : Near δ p) (hd : δ ≤ δ') : Near δ' p :=
  fun i j => (h i j).trans_le hd

theorem Near.comp {q r : ℕ} {δ : ℝ} {p : Fin (q + 1) → X} (h : Near δ p) (g : Fin (r + 1) → Fin (q + 1)) :
    Near δ (p ∘ g) := fun i j => h (g i) (g j)
end basic

variable {X Λ : Type} [CommRing Λ] [PseudoMetricSpace X]

def VanishesOnSmallTuples {q : ℕ} (δ : ℝ) (f : AlexanderSpanierCochain₂ Unit X Λ q) : Prop := ∀ p, Near δ p → f () p = 0

def SuppIn {q : ℕ} (A : Set X) (δ : ℝ) (f : AlexanderSpanierCochain₂ Unit X Λ q) : Prop :=
  ∀ p, Near δ p → (∃ i, p i ∉ A) → f () p = 0

theorem VanishesOnSmallTuples.mono {q : ℕ} {δ δ' : ℝ} {f : AlexanderSpanierCochain₂ Unit X Λ q} (h : VanishesOnSmallTuples δ f) (hd : δ' ≤ δ) : VanishesOnSmallTuples δ' f :=
  fun p hp => h p (hp.mono hd)

theorem SuppIn.mono {q : ℕ} {A A' : Set X} {δ δ' : ℝ} {f : AlexanderSpanierCochain₂ Unit X Λ q} (h : SuppIn A δ f)
    (hA : A ⊆ A') (hd : δ' ≤ δ) : SuppIn A' δ' f :=
  fun p hp ⟨i, hi⟩ => h p (hp.mono hd) ⟨i, fun h' => hi (hA h')⟩

variable (X Λ) in
def smallVanishingCochains (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ Unit X Λ q) where
  carrier := {f | ∃ δ > 0, VanishesOnSmallTuples δ f}
  add_mem' := by
    rintro f g ⟨δ, hδ, hf⟩ ⟨δ', hδ', hg⟩
    refine ⟨min δ δ', lt_min hδ hδ', fun p hp => ?_⟩
    simp [hf.mono (min_le_left _ _) p hp, hg.mono (min_le_right _ _) p hp]
  zero_mem' := ⟨1, one_pos, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨δ, hδ, hf⟩
    exact ⟨δ, hδ, fun p hp => by simp [hf p hp]⟩

variable (Λ) in
def csIn (V : Set X) : Fam Unit X Λ := fun q =>
  { carrier := {f | ∃ A δ, IsCompact A ∧ A ⊆ V ∧ 0 < δ ∧ SuppIn A δ f}
    add_mem' := by
      rintro f g ⟨A, δ, hA, hAV, hδ, hf⟩ ⟨A', δ', hA', hAV', hδ', hg⟩
      refine ⟨A ∪ A', min δ δ', hA.union hA', Set.union_subset hAV hAV', lt_min hδ hδ', fun p hp hi => ?_⟩
      simp [hf.mono Set.subset_union_left (min_le_left _ _) p hp hi,
        hg.mono Set.subset_union_right (min_le_right _ _) p hp hi]
    zero_mem' := ⟨∅, 1, isCompact_empty, Set.empty_subset _, one_pos, fun _ _ _ => rfl⟩
    smul_mem' := by
      rintro c f ⟨A, δ, hA, hAV, hδ, hf⟩
      exact ⟨A, δ, hA, hAV, hδ, fun p hp hi => by simp [hf p hp hi]⟩ }

variable (Λ) in
def ZuV (V : Set X) (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ Unit X Λ q) :=
  csIn Λ V q ⊓ (smallVanishingCochains X Λ (q + 1)).comap (dif q)

variable (Λ) in
def BuV (V : Set X) (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ Unit X Λ q) := coboundaryFamily₂ (csIn Λ V) q ⊔ smallVanishingCochains X Λ q

theorem mem_smallVanishingCochains {q : ℕ} {f : AlexanderSpanierCochain₂ Unit X Λ q} : f ∈ smallVanishingCochains X Λ q ↔ ∃ δ > 0, VanishesOnSmallTuples δ f := Iff.rfl

theorem mem_csIn {V : Set X} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit X Λ q} :
    f ∈ csIn Λ V q ↔ ∃ A δ, IsCompact A ∧ A ⊆ V ∧ 0 < δ ∧ SuppIn A δ f := Iff.rfl

theorem csIn_mono {V W : Set X} (h : V ⊆ W) (q : ℕ) : csIn Λ V q ≤ csIn Λ W q := by
  rintro f ⟨A, δ, hA, hAV, hδ, hf⟩; exact ⟨A, δ, hA, hAV.trans h, hδ, hf⟩

theorem bnd_le_bnd_of_le {S D : Type} {P Q : Fam S D Λ} (h : ∀ q, P q ≤ Q q) (q : ℕ) : coboundaryFamily₂ P q ≤ coboundaryFamily₂ Q q := by
  cases q with
  | zero => exact le_rfl
  | succ q => exact Submodule.map_mono (h q)

theorem BuV_mono {V W : Set X} (h : V ⊆ W) (q : ℕ) : BuV Λ V q ≤ BuV Λ W q :=
  sup_le_sup_right (bnd_le_bnd_of_le (csIn_mono h) q) _

theorem smallVanishingCochains_le_csIn (V : Set X) (q : ℕ) : smallVanishingCochains X Λ q ≤ csIn Λ V q := by
  rintro f ⟨δ, hδ, hf⟩; exact ⟨∅, δ, isCompact_empty, Set.empty_subset _, hδ, fun p hp _ => hf p hp⟩

theorem dif_apply {S D : Type} (q : ℕ) (f : AlexanderSpanierCochain₂ S D Λ q) (σ : S) (x : Fin (q + 2) → D) :
    dif q f σ x = ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) * f σ (fun j => x (i.succAbove j)) := rfl

theorem dif_mem_smallVanishingCochains {q : ℕ} {f : AlexanderSpanierCochain₂ Unit X Λ q} (h : f ∈ smallVanishingCochains X Λ q) : dif q f ∈ smallVanishingCochains X Λ (q + 1) := by
  obtain ⟨δ, hδ, hf⟩ := h
  refine ⟨δ, hδ, fun p hp => ?_⟩
  rw [dif_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [hf (fun j => p (i.succAbove j)) (hp.comp i.succAbove), mul_zero]

theorem dif_mem_BuV {V : Set X} {q : ℕ} {b : AlexanderSpanierCochain₂ Unit X Λ q} (hb : b ∈ csIn Λ V q) :
    dif q b ∈ BuV Λ V (q + 1) :=
  Submodule.mem_sup_left ⟨b, hb, rfl⟩

theorem smallVanishingCochains_le_BuV (V : Set X) (q : ℕ) : smallVanishingCochains X Λ q ≤ BuV Λ V q := le_sup_right

end ArithmeticGroupCohomology.Top.SmallZeroCochains
end
end
section
open Topology Filter Metric
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.SmallZeroCochains
open ArithmeticGroupCohomology.Top

variable {X Y Λ : Type} [CommRing Λ] [PseudoMetricSpace X] [PseudoMetricSpace Y]

def IsLipschitzNonexpanding (u : Y → X) : Prop := ∀ a b, dist (u a) (u b) ≤ dist a b

theorem pmap_apply {S D D' : Type} (u : S → D' → D) (q : ℕ) (f : AlexanderSpanierCochain₂ S D Λ q) (σ : S) (x : Fin (q + 1) → D') :
    pmap u q f σ x = f σ (fun i => u σ (x i)) := rfl

theorem prism_apply {S D D' : Type} (u v : S → D' → D) (q : ℕ) (f : AlexanderSpanierCochain₂ S D Λ (q + 1)) (σ : S)
    (x : Fin (q + 1) → D') : prism u v q f σ x = ∑ i : Fin (q + 1), (-1 : Λ) ^ (i : ℕ) * f σ (fun j : Fin (q + 2) =>
      if (j : ℕ) ≤ i then u σ (x (i.predAbove j)) else v σ (x (i.predAbove j))) := rfl

theorem Near.map {q : ℕ} {δ : ℝ} {u : Y → X} (hu : IsLipschitzNonexpanding u) {p : Fin (q + 1) → Y} (h : Near δ p) :
    Near δ (fun i => u (p i)) := fun i j => (hu _ _).trans_lt (h i j)

theorem vanishesOnSmallTuples_pmap {q : ℕ} {δ : ℝ} {u : Y → X} (hu : IsLipschitzNonexpanding u) {f : AlexanderSpanierCochain₂ Unit X Λ q} (hf : VanishesOnSmallTuples δ f) :
    VanishesOnSmallTuples δ (pmap (fun _ => u) q f) := fun p hp => hf _ (hp.map hu)

theorem pmap_mem_smallVanishingCochains {q : ℕ} {u : Y → X} (hu : IsLipschitzNonexpanding u) {f : AlexanderSpanierCochain₂ Unit X Λ q} (hf : f ∈ smallVanishingCochains X Λ q) :
    pmap (fun _ => u) q f ∈ smallVanishingCochains Y Λ q := by
  obtain ⟨δ, hδ, h⟩ := hf; exact ⟨δ, hδ, vanishesOnSmallTuples_pmap hu h⟩

theorem pmap_SuppIn {q : ℕ} {δ : ℝ} {u : Y → X} (hu : IsLipschitzNonexpanding u) {A : Set X} {f : AlexanderSpanierCochain₂ Unit X Λ q}
    (hf : SuppIn A δ f) : SuppIn (u ⁻¹' A) δ (pmap (fun _ => u) q f) :=
  fun p hp ⟨i, hi⟩ => hf _ (hp.map hu) ⟨i, hi⟩

theorem near_prism {q : ℕ} {δ η : ℝ} {u v : Y → X} (hu : IsLipschitzNonexpanding u) (hv : IsLipschitzNonexpanding v) (huv : ∀ a, dist (u a) (v a) ≤ η)
    {x : Fin (q + 1) → Y} (hx : Near δ x) (i : Fin (q + 1)) :
    Near (δ + η) (fun j : Fin (q + 2) => if (j : ℕ) ≤ i then u (x (i.predAbove j)) else v (x (i.predAbove j))) := by
  have hη : 0 ≤ η := le_trans dist_nonneg (huv (x 0))
  have key : ∀ (w₁ w₂ : Y → X), IsLipschitzNonexpanding w₁ → (∀ a, dist (w₁ a) (w₂ a) ≤ η) → ∀ a b : Fin (q + 1),
      dist (w₁ (x a)) (w₂ (x b)) < δ + η := fun w₁ w₂ h₁ h₂ a b =>
    calc dist (w₁ (x a)) (w₂ (x b)) ≤ dist (w₁ (x a)) (w₁ (x b)) + dist (w₁ (x b)) (w₂ (x b)) := dist_triangle _ _ _
      _ < δ + η := add_lt_add_of_lt_of_le ((h₁ _ _).trans_lt (hx a b)) (h₂ _)
  intro a b
  dsimp only
  split_ifs
  · exact key u u hu (fun _ => by simp [hη]) _ _
  · exact key u v hu huv _ _
  · exact key v u hv (fun a => by rw [dist_comm]; exact huv a) _ _
  · exact key v v hv (fun _ => by simp [hη]) _ _

theorem vanishesOnSmallTuples_prism {q : ℕ} {δ η : ℝ} {u v : Y → X} (hu : IsLipschitzNonexpanding u) (hv : IsLipschitzNonexpanding v) (huv : ∀ a, dist (u a) (v a) ≤ η)
    {f : AlexanderSpanierCochain₂ Unit X Λ (q + 1)} (hf : VanishesOnSmallTuples (δ + η) f) : VanishesOnSmallTuples δ (prism (fun _ => u) (fun _ => v) q f) := by
  intro x hx
  rw [prism_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [hf _ (near_prism hu hv huv hx i), mul_zero]

theorem prism_SuppIn {q : ℕ} {δ η : ℝ} {u v : Y → X} (hu : IsLipschitzNonexpanding u) (hv : IsLipschitzNonexpanding v) (huv : ∀ a, dist (u a) (v a) ≤ η)
    {A : Set X} {f : AlexanderSpanierCochain₂ Unit X Λ (q + 1)} (hf : SuppIn A (δ + η) f) (x : Fin (q + 1) → Y) (hx : Near δ x)
    (k : Fin (q + 1)) (hk : u (x k) ∉ A ∧ v (x k) ∉ A) : prism (fun _ => u) (fun _ => v) q f () x = 0 := by
  rw [prism_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hf _ (near_prism hu hv huv hx i), mul_zero]
  by_cases hki : k ≤ i
  · refine ⟨k.castSucc, ?_⟩
    have h1 : ((k.castSucc : Fin (q + 2)) : ℕ) ≤ i := by simpa using hki
    simp only [h1, if_true, Fin.predAbove_castSucc_of_le _ _ hki]
    exact hk.1
  · push Not at hki
    refine ⟨k.succ, ?_⟩
    have h1 : ¬ ((k.succ : Fin (q + 2)) : ℕ) ≤ i := by simp; omega
    simp only [h1, if_false, Fin.predAbove_succ_of_le _ _ hki.le]
    exact hk.2

theorem prism_telescope (hA : Alg) (w : ℕ → Y → X) (N q : ℕ) (f : AlexanderSpanierCochain₂ Unit X Λ (q + 1)) :
    pmap (fun _ => w N) (q + 1) f - pmap (fun _ => w 0) (q + 1) f =
      dif q (∑ k ∈ Finset.range N, prism (fun _ => w k) (fun _ => w (k + 1)) q f) +
        ∑ k ∈ Finset.range N, prism (fun _ => w k) (fun _ => w (k + 1)) (q + 1) (dif (q + 1) f) := by
  rw [← Finset.sum_range_sub (fun k => pmap (fun _ => w k) (q + 1) f), map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => (hA Unit Unit X Y Λ).2.2.2.2.1 (fun _ => w k) (fun _ => w (k + 1)) q f

theorem pmap_zero_eq_of_vanishesOnSmallTuples_dif {δ : ℝ} {u v : Y → X} (huv : ∀ a, dist (u a) (v a) < δ) {f : AlexanderSpanierCochain₂ Unit X Λ 0}
    (hf : VanishesOnSmallTuples δ (dif 0 f)) : pmap (fun _ => u) 0 f = pmap (fun _ => v) 0 f := by
  funext σ x
  have hn : Near δ (![u (x 0), v (x 0)] : Fin 2 → X) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dist_comm (v (x 0)), huv, (dist_nonneg.trans_lt (huv (x 0)))]
  have h := hf _ hn
  rw [dif_apply, Fin.sum_univ_two] at h
  have e0 : (fun j : Fin 1 => (![u (x 0), v (x 0)] : Fin 2 → X) ((0 : Fin 2).succAbove j)) = fun _ => v (x 0) := by
    funext j; fin_cases j; rfl
  have e1 : (fun j : Fin 1 => (![u (x 0), v (x 0)] : Fin 2 → X) ((1 : Fin 2).succAbove j)) = fun _ => u (x 0) := by
    funext j; fin_cases j; rfl
  have ex : x = fun _ => x 0 := by funext j; fin_cases j; rfl
  rw [e0, e1] at h
  cases σ
  rw [pmap_apply, pmap_apply, ex]
  simp at h
  linear_combination -h

theorem pmap_telescope_zero {δ : ℝ} (w : ℕ → Y → X) (hw : ∀ k a, dist (w k a) (w (k + 1) a) < δ) {f : AlexanderSpanierCochain₂ Unit X Λ 0}
    (hf : VanishesOnSmallTuples δ (dif 0 f)) (N : ℕ) : pmap (fun _ => w 0) 0 f = pmap (fun _ => w N) 0 f := by
  induction N with
  | zero => rfl
  | succ N ih => rw [ih]; exact pmap_zero_eq_of_vanishesOnSmallTuples_dif (hw N) hf

end ArithmeticGroupCohomology.Top.SmallZeroCochains
end
end
section
open Topology Filter Metric
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.SmallZeroCochains
open ArithmeticGroupCohomology.Top

variable {X Λ : Type} [CommRing Λ] [MetricSpace X]

theorem lip_fst : IsLipschitzNonexpanding (Prod.fst : X × ℝ → X) := fun a b => by rw [Prod.dist_eq]; exact le_max_left _ _

theorem dist_snd_le (a b : X × ℝ) : |a.2 - b.2| ≤ dist a b := by
  rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _

variable (Λ) in
def gInd (a : ℝ) : AlexanderSpanierCochain₂ Unit (X × ℝ) Λ 0 := fun _ p => if a ≤ (p 0).2 then 1 else 0

def HalfLineCupCochain (a : ℝ) (q : ℕ) (c : AlexanderSpanierCochain₂ Unit X Λ q) : AlexanderSpanierCochain₂ Unit (X × ℝ) Λ q :=
  cochainCup (rfl : q + 0 = q + 0) (pmap (fun _ => Prod.fst) q c) (gInd Λ a)

def SuspensionCochain (a : ℝ) (q : ℕ) (c : AlexanderSpanierCochain₂ Unit X Λ q) : AlexanderSpanierCochain₂ Unit (X × ℝ) Λ (q + 1) :=
  cochainCup (by omega : q + (0 + 1) = q + 0 + 1) (pmap (fun _ => Prod.fst) q c) (dif 0 (gInd Λ a))

theorem Gc_apply (a : ℝ) (q : ℕ) (c : AlexanderSpanierCochain₂ Unit X Λ q) (p : Fin (q + 1) → X × ℝ) :
    HalfLineCupCochain a q c () p = c () (fun i => (p i).1) * (if a ≤ (p (Fin.last q)).2 then 1 else 0) := rfl

theorem Sc_apply (a : ℝ) (q : ℕ) (c : AlexanderSpanierCochain₂ Unit X Λ q) (p : Fin (q + 2) → X × ℝ) :
    SuspensionCochain a q c () p = c () (fun i => (p (Fin.castSucc i)).1) *
      ((if a ≤ (p (Fin.last (q + 1))).2 then 1 else 0) - (if a ≤ (p (Fin.castSucc (Fin.last q))).2 then 1 else 0)) := by
  simp only [SuspensionCochain, cochainCup, pmap_apply, dif_apply, gInd]
  rw [Fin.sum_univ_two]
  congr 1
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul, sub_eq_add_neg]
  have e1 : Fin.succAbove (0 : Fin 2) 0 = 1 := rfl
  have e2 : Fin.succAbove (1 : Fin 2) 0 = 0 := rfl
  simp only [e1, e2, Fin.val_one, Fin.val_zero, add_zero]
  rfl

variable (Λ) in
def SuspensionCochainLinear (a : ℝ) (q : ℕ) : AlexanderSpanierCochain₂ Unit X Λ q →ₗ[Λ] AlexanderSpanierCochain₂ Unit (X × ℝ) Λ (q + 1) where
  toFun := SuspensionCochain a q
  map_add' f g := by funext σ p; cases σ; simp only [Sc_apply, Pi.add_apply, add_mul]
  map_smul' r f := by funext σ p; cases σ; simp only [Sc_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]

theorem Sl_apply (a : ℝ) (q : ℕ) (c : AlexanderSpanierCochain₂ Unit X Λ q) : SuspensionCochainLinear Λ a q c = SuspensionCochain a q c := rfl

theorem dif_Gc (hA : Alg) (a : ℝ) (q : ℕ) (c : AlexanderSpanierCochain₂ Unit X Λ q) :
    dif q (HalfLineCupCochain a q c) = HalfLineCupCochain a (q + 1) (dif q c) + (-1 : Λ) ^ q • SuspensionCochain a q c := by
  have h := (hA Unit Unit (X × ℝ) (X × ℝ) Λ).2.1 q 0 (pmap (fun _ => Prod.fst) q c) (gInd Λ a)
  rw [(hA Unit Unit X (X × ℝ) Λ).2.2.2.1] at h
  rw [show (-1 : Λ) ^ q • SuspensionCochain a q c = (-1) ^ q * SuspensionCochain a q c by funext σ p; simp [Pi.mul_apply]]
  exact h

theorem dif_Sc (hA : Alg) (a : ℝ) (q : ℕ) (c : AlexanderSpanierCochain₂ Unit X Λ q) :
    dif (q + 1) (SuspensionCochain a q c) = SuspensionCochain a (q + 1) (dif q c) := by
  have h := (hA Unit Unit (X × ℝ) (X × ℝ) Λ).2.1 q 1 (pmap (fun _ => Prod.fst) q c) (dif 0 (gInd Λ a))
  rw [(hA Unit Unit X (X × ℝ) Λ).2.2.2.1, (hA Unit Unit (X × ℝ) (X × ℝ) Λ).1] at h
  have h0 : cochainCup (by omega : q + (1 + 1) = q + 1 + 1) (pmap (fun _ => Prod.fst) q c)
      (0 : AlexanderSpanierCochain₂ Unit (X × ℝ) Λ (1 + 0 + 1)) = 0 := by funext σ p; simp [cochainCup]
  rw [h0, mul_zero, add_zero] at h
  exact h

theorem suspensionCochain_mem_smallVanishingCochains {a : ℝ} {q : ℕ} {c : AlexanderSpanierCochain₂ Unit X Λ q} (hc : c ∈ smallVanishingCochains X Λ q) : SuspensionCochain a q c ∈ smallVanishingCochains (X × ℝ) Λ (q + 1) := by
  obtain ⟨δ, hδ, h⟩ := hc
  refine ⟨δ, hδ, fun p hp => ?_⟩
  rw [Sc_apply, h (fun i => (p (Fin.castSucc i)).1) ((hp.comp Fin.castSucc).map lip_fst), zero_mul]

theorem Gc_SuppIn {a : ℝ} {q : ℕ} {A : Set X} {δ : ℝ} {c : AlexanderSpanierCochain₂ Unit X Λ q} (hc : SuppIn A δ c) :
    SuppIn (A ×ˢ Set.univ) δ (HalfLineCupCochain a q c) := by
  rintro p hp ⟨i, hi⟩
  rw [Gc_apply, hc _ (hp.map lip_fst) ⟨i, fun h => hi ⟨h, trivial⟩⟩, zero_mul]

theorem Sc_csIn [ProperSpace X] {a : ℝ} {V : Set X} {J : Set ℝ} (hV : IsOpen V) (hJ : IsOpen J) (ha : a ∈ J)
    {q : ℕ} {c : AlexanderSpanierCochain₂ Unit X Λ q} (hc : c ∈ csIn Λ V q) : SuspensionCochain a q c ∈ csIn Λ (V ×ˢ J) (q + 1) := by
  obtain ⟨A, δ, hA, hAV, hδ, h⟩ := hc
  obtain ⟨δ₁, hδ₁, h₁⟩ := hA.exists_cthickening_subset_open hV hAV
  obtain ⟨ε, hε, h₂⟩ := Metric.isOpen_iff.1 hJ a ha
  set d := min δ (min δ₁ (ε / 2)) with hd
  have hd0 : 0 < d := lt_min hδ (lt_min hδ₁ (half_pos hε))
  have hdδ : d ≤ δ := min_le_left _ _
  have hdδ₁ : d ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cthickening d A ×ˢ Set.Icc (a - d) (a + d), d, (hA.cthickening).prod isCompact_Icc,
    Set.prod_mono ((cthickening_mono hdδ₁ A).trans h₁) (fun t ht => h₂ ?_), hd0, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  rintro p hp ⟨i, hi⟩
  rw [Set.mem_prod, not_and_or] at hi
  have hpt : ∀ j, |(p j).2 - (p i).2| < d := fun j => (dist_snd_le _ _).trans_lt (hp j i)
  rw [Sc_apply]
  rcases hi with hi | hi
  · rw [h (fun i => (p (Fin.castSucc i)).1) (((hp.comp Fin.castSucc).map lip_fst).mono hdδ) ⟨0, fun h0 => hi ?_⟩, zero_mul]
    exact mem_cthickening_of_dist_le _ _ _ _ h0 (by
      rw [dist_comm]; exact ((lip_fst _ _).trans_lt (hp _ _)).le)
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hi
    have e : ∀ j k, ((if a ≤ (p j).2 then (1 : Λ) else 0) - if a ≤ (p k).2 then 1 else 0) = 0 := by
      intro j k
      rcases hi with hi | hi
      · have h1 := hpt j; have h2 := hpt k; rw [abs_lt] at h1 h2
        rw [if_neg (by linarith), if_neg (by linarith), sub_zero]
      · have h1 := hpt j; have h2 := hpt k; rw [abs_lt] at h1 h2
        rw [if_pos (by linarith), if_pos (by linarith), sub_self]
    rw [e, mul_zero]

theorem suspensionCochain_mem_ZuV [ProperSpace X] (hA : Alg) {a : ℝ} {V : Set X} {J : Set ℝ} (hV : IsOpen V) (hJ : IsOpen J)
    (ha : a ∈ J) {q : ℕ} {c : AlexanderSpanierCochain₂ Unit X Λ q} (hc : c ∈ ZuV Λ V q) : SuspensionCochain a q c ∈ ZuV Λ (V ×ˢ J) (q + 1) := by
  refine ⟨Sc_csIn hV hJ ha hc.1, ?_⟩
  show dif (q + 1) (SuspensionCochain a q c) ∈ smallVanishingCochains (X × ℝ) Λ (q + 1 + 1)
  rw [dif_Sc hA]; exact suspensionCochain_mem_smallVanishingCochains hc.2

theorem suspensionCochain_mem_BuV [ProperSpace X] (hA : Alg) {a : ℝ} {V : Set X} {J : Set ℝ} (hV : IsOpen V) (hJ : IsOpen J)
    (ha : a ∈ J) {q : ℕ} {c : AlexanderSpanierCochain₂ Unit X Λ q} (hc : c ∈ BuV Λ V q) : SuspensionCochain a q c ∈ BuV Λ (V ×ˢ J) (q + 1) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hc
  rw [← Sl_apply (Λ := Λ), map_add, Sl_apply, Sl_apply]
  refine add_mem ?_ (smallVanishingCochains_le_BuV _ _ (suspensionCochain_mem_smallVanishingCochains hz))
  cases q with
  | zero =>
    rw [(Submodule.mem_bot Λ).1 hy, ← Sl_apply (Λ := Λ), map_zero]; exact zero_mem _
  | succ q =>
    obtain ⟨b, hb, rfl⟩ := hy
    rw [← dif_Sc hA]
    exact dif_mem_BuV (Sc_csIn hV hJ ha hb)

end ArithmeticGroupCohomology.Top.SmallZeroCochains
end
end
section
open Topology Filter Metric
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.SmallZeroCochains
open ArithmeticGroupCohomology.Top

variable {X Λ : Type} [CommRing Λ] [MetricSpace X]

def slc (s : ℝ) : X → X × ℝ := fun x => (x, s)

theorem lip1_slc (s : ℝ) : IsLipschitzNonexpanding (slc s : X → X × ℝ) := fun a b => by simp [slc, Prod.dist_eq]

theorem dist_slc_slc_eq_abs_sub (s s' : ℝ) (x : X) : dist (slc s x) (slc s' x) = |s - s'| := by
  simp [slc, Prod.dist_eq, Real.dist_eq]

theorem neg_one_pow_mul_self (q : ℕ) : ((-1 : Λ) ^ q) * (-1) ^ q = 1 := by
  rw [← mul_pow]; norm_num

theorem Gc_mem_smallVanishingCochains {a : ℝ} {q : ℕ} {c : AlexanderSpanierCochain₂ Unit X Λ q} (hc : c ∈ smallVanishingCochains X Λ q) : HalfLineCupCochain a q c ∈ smallVanishingCochains (X × ℝ) Λ q := by
  obtain ⟨δ, hδ, h⟩ := hc
  exact ⟨δ, hδ, fun p hp => by rw [Gc_apply, h _ (hp.map lip_fst), zero_mul]⟩

theorem slices (lo hi δ : ℝ) (hlh : lo < hi) (hδ : 0 < δ) : ∃ (N : ℕ) (η : ℝ), 0 < η ∧ η < δ ∧
    lo + (0 : ℕ) * η = lo ∧ lo + (N : ℕ) * η = hi := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((hi - lo) / δ)
  have hN0 : (0 : ℝ) < N := lt_trans (div_pos (sub_pos.2 hlh) hδ) hN
  refine ⟨N, (hi - lo) / N, div_pos (sub_pos.2 hlh) hN0, ?_, by simp, ?_⟩
  · rw [div_lt_iff₀ hN0]; rw [div_lt_iff₀ hδ] at hN; linarith
  · field_simp; ring

theorem smZ_pmap_slc_of_suppIn {q : ℕ} {B : Set (X × ℝ)} {R s δ : ℝ} (hR : ∀ p ∈ B, |p.2| ≤ R) (hs : R < |s|)
    {b : AlexanderSpanierCochain₂ Unit (X × ℝ) Λ q} (hb : SuppIn B δ b) : VanishesOnSmallTuples δ (pmap (fun _ => slc s) q b) := by
  intro x hx
  refine hb _ (hx.map (lip1_slc s)) ⟨0, fun h => ?_⟩
  have := hR _ h; simp [slc] at this; linarith

theorem shift_inj [ProperSpace X] (hA : Alg) {a : ℝ} {V : Set X} {q : ℕ} {c : AlexanderSpanierCochain₂ Unit X Λ q}
    (hc : c ∈ ZuV Λ V q) (hS : SuspensionCochain a q c ∈ BuV Λ (V ×ˢ Set.univ) (q + 1)) : c ∈ BuV Λ V q := by
  obtain ⟨y, hy, e, he, hye⟩ := Submodule.mem_sup.1 hS
  obtain ⟨b, hb, rfl⟩ := hy
  obtain ⟨B, δb, hB, hBV, hδb, hbS⟩ := hb
  obtain ⟨⟨A, δc, hAc, hAV, hδc, hcS⟩, hdc⟩ := hc
  have h11 := neg_one_pow_mul_self (Λ := Λ) q
  set F : AlexanderSpanierCochain₂ Unit (X × ℝ) Λ q := (-1 : Λ) ^ q • HalfLineCupCochain a q c - b with hF
  have hdF : dif q F = (-1 : Λ) ^ q • HalfLineCupCochain a (q + 1) (dif q c) + e := by
    rw [hF, map_sub, map_smul, dif_Gc hA, smul_add, smul_smul, h11, one_smul, ← hye]; abel
  obtain ⟨δF, hδF, hdFS⟩ : dif q F ∈ smallVanishingCochains (X × ℝ) Λ (q + 1) := by
    rw [hdF]; exact add_mem (Submodule.smul_mem _ _ (Gc_mem_smallVanishingCochains hdc)) he
  obtain ⟨R, hR⟩ := hB.exists_bound_of_continuousOn (f := fun p : X × ℝ => p.2) continuous_snd.continuousOn
  simp only [Real.norm_eq_abs] at hR
  set hi := |a| + |R| + 1 with hhi
  set lo := -(|a| + |R| + 1) with hlo
  have hRhi : R < |hi| := by rw [abs_of_pos (by positivity)]; linarith [le_abs_self R, abs_nonneg a]
  have hRlo : R < |lo| := by rw [hlo, abs_neg, abs_of_pos (by positivity)]; linarith [le_abs_self R, abs_nonneg a]
  have hahi : a ≤ hi := by linarith [le_abs_self a, abs_nonneg R]
  have halo : ¬ a ≤ lo := by linarith [neg_abs_le a, abs_nonneg R]
  set δ := min δb (min δc δF) with hδ
  have hδ0 : 0 < δ := lt_min hδb (lt_min hδc hδF)
  have hFS : SuppIn (A ×ˢ Set.univ ∪ B) δ F := by
    intro p hp hi'
    have h1 := (Gc_SuppIn (a := a) hcS).mono Set.subset_union_left ((min_le_right _ _).trans (min_le_left _ _)) p hp hi'
    have h2 := hbS.mono Set.subset_union_right (min_le_left _ _) p hp hi'
    simp [hF, h1, h2]
  have hEnd : pmap (fun _ => slc hi) q F - (-1 : Λ) ^ q • c ∈ smallVanishingCochains X Λ q ∧ pmap (fun _ => slc lo) q F ∈ smallVanishingCochains X Λ q := by
    have zb := smZ_pmap_slc_of_suppIn hR hRhi hbS
    have zb' := smZ_pmap_slc_of_suppIn hR hRlo hbS
    refine ⟨⟨δb, hδb, fun x hx => ?_⟩, ⟨δb, hδb, fun x hx => ?_⟩⟩
    · have := zb x hx; simp only [pmap_apply, slc] at this
      simp [hF, pmap_apply, Gc_apply, slc, hahi, this]
    · have := zb' x hx; simp only [pmap_apply, slc] at this
      simp [hF, pmap_apply, Gc_apply, slc, halo, this]
  obtain ⟨N, η, hη, hηδ, h0, hN⟩ := slices lo hi (δ / 2) (by linarith) (half_pos hδ0)
  set w : ℕ → X → X × ℝ := fun k => slc (lo + k * η) with hw
  have hw0 : w 0 = slc lo := by simp only [hw]; rw [h0]
  have hwN : w N = slc hi := by simp only [hw]; rw [hN]
  have hwd : ∀ k x, dist (w k x) (w (k + 1) x) ≤ η := fun k x => by
    simp only [hw, dist_slc_slc_eq_abs_sub]; push_cast
    rw [show lo + (k : ℝ) * η - (lo + ((k : ℝ) + 1) * η) = -η by ring, abs_neg, abs_of_pos hη]
  have key : (-1 : Λ) ^ q • c ∈ BuV Λ V q := by
    cases q with
    | zero =>
      have hηF : η < δF := by linarith [min_le_right δc δF, min_le_right δb (min δc δF)]
      have ht := pmap_telescope_zero (δ := δF) w (fun k x => (hwd k x).trans_lt hηF) hdFS N
      rw [hw0, hwN] at ht
      have : (-1 : Λ) ^ 0 • c = pmap (fun _ => slc lo) 0 F - (pmap (fun _ => slc hi) 0 F - (-1 : Λ) ^ 0 • c) := by
        rw [ht]; abel
      rw [this]; exact smallVanishingCochains_le_BuV _ _ (sub_mem hEnd.2 hEnd.1)
    | succ q =>
      have ht := prism_telescope hA w N q F
      rw [hw0, hwN] at ht
      have : (-1 : Λ) ^ (q + 1) • c = pmap (fun _ => slc lo) (q + 1) F +
          (dif q (∑ k ∈ Finset.range N, prism (fun _ => w k) (fun _ => w (k + 1)) q F) +
            ∑ k ∈ Finset.range N, prism (fun _ => w k) (fun _ => w (k + 1)) (q + 1) (dif (q + 1) F)) -
          (pmap (fun _ => slc hi) (q + 1) F - (-1 : Λ) ^ (q + 1) • c) := by
        rw [← ht]; abel
      rw [this]
      refine sub_mem (add_mem (smallVanishingCochains_le_BuV _ _ hEnd.2) (add_mem (dif_mem_BuV ?_) (smallVanishingCochains_le_BuV _ _ ?_)))
        (smallVanishingCochains_le_BuV _ _ hEnd.1)
      · refine Submodule.sum_mem _ fun k _ => ⟨A ∪ Prod.fst '' B, δ / 2, hAc.union (hB.image continuous_fst),
          Set.union_subset hAV (by rintro _ ⟨p, hp, rfl⟩; exact (hBV hp).1), half_pos hδ0, ?_⟩
        rintro x hx ⟨k0, hk0⟩
        refine prism_SuppIn (lip1_slc _) (lip1_slc _) (hwd k) (hFS.mono le_rfl (by linarith)) x hx k0 ⟨?_, ?_⟩ <;>
        · rintro (⟨h1, -⟩ | h1)
          · exact hk0 (Or.inl h1)
          · exact hk0 (Or.inr ⟨_, h1, rfl⟩)
      · refine Submodule.sum_mem _ fun k _ => ⟨δ / 2, half_pos hδ0, vanishesOnSmallTuples_prism (lip1_slc _) (lip1_slc _) (hwd k)
          (hdFS.mono (by linarith [min_le_right δc δF, min_le_right δb (min δc δF)]))⟩
  have : c = (-1 : Λ) ^ q • ((-1 : Λ) ^ q • c) := by rw [smul_smul, h11, one_smul]
  rw [this]; exact Submodule.smul_mem _ _ key

end ArithmeticGroupCohomology.Top.SmallZeroCochains
end
end
section
open Topology Filter Metric
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.SmallZeroCochains
open ArithmeticGroupCohomology.Top

variable {X Λ : Type} [CommRing Λ] [MetricSpace X]

def psh (s : ℝ) : X × ℝ → X × ℝ := fun p => (p.1, max p.2 s)

theorem lip_psh (s : ℝ) : IsLipschitzNonexpanding (psh s : X × ℝ → X × ℝ) := fun a b => by
  simp only [psh, Prod.dist_eq, Real.dist_eq]
  exact max_le_max le_rfl (abs_max_sub_max_le_abs _ _ _)

theorem dist_psh (s s' : ℝ) (p : X × ℝ) : dist (psh s p) (psh s' p) ≤ |s - s'| := by
  simp only [psh, Prod.dist_eq, Real.dist_eq, dist_self]
  rw [max_comm p.2 s, max_comm p.2 s']
  exact max_le (abs_nonneg _) (abs_max_sub_max_le_abs _ _ _)

theorem exists_interval_of_isCompact {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected) {C : Set ℝ} (hC : IsCompact C) (hCJ : C ⊆ J)
    (hne : C.Nonempty) : ∃ lo hi ε : ℝ, 0 < ε ∧ (∀ t ∈ C, lo < t ∧ t < hi) ∧ Set.Icc (lo - ε) (hi + ε) ⊆ J := by
  obtain ⟨m, hm, hmin⟩ := hC.exists_isLeast hne
  obtain ⟨M, hM, hmax⟩ := hC.exists_isGreatest hne
  obtain ⟨e1, he1, hb1⟩ := Metric.isOpen_iff.1 hJ m (hCJ hm)
  obtain ⟨e2, he2, hb2⟩ := Metric.isOpen_iff.1 hJ M (hCJ hM)
  set ε := min e1 e2 / 3 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : 3 * ε ≤ e1 := by rw [hε]; linarith [min_le_left e1 e2]
  have hε2 : 3 * ε ≤ e2 := by rw [hε]; linarith [min_le_right e1 e2]
  refine ⟨m - ε, M + ε, ε, hε0, fun t ht => ⟨by linarith [hmin ht], by linarith [hmax ht]⟩, hJc.out ?_ ?_⟩
  · apply hb1; rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  · apply hb2; rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith

theorem push_lo {q : ℕ} {z : AlexanderSpanierCochain₂ Unit (X × ℝ) Λ q} {Az : Set (X × ℝ)} {δ lo : ℝ} (hδ : 0 < δ)
    (hz : SuppIn Az δ z) (hlo : ∀ p ∈ Az, lo < p.2) : pmap (fun _ => psh lo) q z - z ∈ smallVanishingCochains (X × ℝ) Λ q := by
  refine ⟨δ, hδ, fun p hp => ?_⟩
  simp only [Pi.sub_apply, pmap_apply]
  by_cases h : ∀ i, lo ≤ (p i).2
  · have : (fun i => psh lo (p i)) = p := by
      funext i; simp [psh, max_eq_left (h i)]
    rw [this, sub_self]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [hz p hp ⟨i, fun h' => by linarith [hlo _ h']⟩, hz _ (hp.map (lip_psh lo)) ⟨i, fun h' => ?_⟩, sub_zero]
    have := hlo _ h'; simp [psh, max_eq_right hi.le] at this

theorem push_hi {q : ℕ} {z : AlexanderSpanierCochain₂ Unit (X × ℝ) Λ q} {Az : Set (X × ℝ)} {δ hi : ℝ} (hδ : 0 < δ)
    (hz : SuppIn Az δ z) (hhi : ∀ p ∈ Az, p.2 < hi) : pmap (fun _ => psh hi) q z ∈ smallVanishingCochains (X × ℝ) Λ q :=
  ⟨δ, hδ, fun p hp => hz _ (hp.map (lip_psh hi)) ⟨0, fun h' => by
    have := hhi _ h'; simp only [psh] at this; linarith [le_max_right (p 0).2 hi]⟩⟩

theorem two_compact (a₁ a₂ : ℝ) : IsCompact ({a₁, a₂} : Set ℝ) := (Set.toFinite _).isCompact

theorem suspensionCochain_sub_mem_BuV [ProperSpace X] (hA : Alg) {V : Set X} {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    {a₁ a₂ : ℝ} (h₁ : a₁ ∈ J) (h₂ : a₂ ∈ J) {q : ℕ} {c : AlexanderSpanierCochain₂ Unit X Λ q} (hc : c ∈ ZuV Λ V q) :
    SuspensionCochain a₁ q c - SuspensionCochain a₂ q c ∈ BuV Λ (V ×ˢ J) (q + 1) := by
  obtain ⟨lo, hi, ε, hε, hC, hIJ⟩ := exists_interval_of_isCompact hJ hJc (two_compact a₁ a₂)
    (Set.insert_subset_iff.2 ⟨h₁, Set.singleton_subset_iff.2 h₂⟩) (Set.insert_nonempty _ _)
  obtain ⟨⟨K, δ, hK, hKV, hδ, hcS⟩, hdc⟩ := hc
  have ha₁ := hC a₁ (by simp); have ha₂ := hC a₂ (by simp)
  have h11 := neg_one_pow_mul_self (Λ := Λ) q
  set D := HalfLineCupCochain a₁ q c - HalfLineCupCochain a₂ q c with hD
  have hDc : D ∈ csIn Λ (V ×ˢ J) q := by
    refine ⟨K ×ˢ Set.Icc (lo - ε) (hi + ε), min δ ε, hK.prod isCompact_Icc, Set.prod_mono hKV hIJ,
      lt_min hδ hε, ?_⟩
    rintro p hp ⟨k, hk⟩
    rw [Set.mem_prod, not_and_or] at hk
    simp only [hD, Pi.sub_apply, Gc_apply]
    rcases hk with hk | hk
    · rw [hcS _ ((hp.map lip_fst).mono (min_le_left _ _)) ⟨k, hk⟩]; ring
    · have ht : |(p (Fin.last q)).2 - (p k).2| < ε := (dist_snd_le _ _).trans_lt ((hp _ _).trans_le (min_le_right _ _))
      rw [abs_lt] at ht
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hk
      rcases hk with hk | hk
      · rw [if_neg (by linarith), if_neg (by linarith)]; ring
      · rw [if_pos (by linarith), if_pos (by linarith)]; ring
  have hdD : dif q D = HalfLineCupCochain a₁ (q + 1) (dif q c) - HalfLineCupCochain a₂ (q + 1) (dif q c) +
      (-1 : Λ) ^ q • (SuspensionCochain a₁ q c - SuspensionCochain a₂ q c) := by
    rw [hD, map_sub, dif_Gc hA, dif_Gc hA, smul_sub]; abel
  have : SuspensionCochain a₁ q c - SuspensionCochain a₂ q c = (-1 : Λ) ^ q • (dif q D - (HalfLineCupCochain a₁ (q + 1) (dif q c) - HalfLineCupCochain a₂ (q + 1) (dif q c))) := by
    rw [hdD, add_sub_cancel_left, smul_smul, h11, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (sub_mem (dif_mem_BuV hDc)
    (smallVanishingCochains_le_BuV _ _ (sub_mem (Gc_mem_smallVanishingCochains hdc) (Gc_mem_smallVanishingCochains hdc))))

theorem shift_zero {V : Set (X × ℝ)} {z : AlexanderSpanierCochain₂ Unit (X × ℝ) Λ 0} (hz : z ∈ ZuV Λ V 0) : z ∈ smallVanishingCochains (X × ℝ) Λ 0 := by
  obtain ⟨⟨Az, δ, hAz, -, hδ, hzS⟩, ⟨δd, hδd, hdz⟩⟩ := hz
  obtain ⟨R, hR⟩ := hAz.exists_bound_of_continuousOn (f := fun p : X × ℝ => p.2) continuous_snd.continuousOn
  simp only [Real.norm_eq_abs] at hR
  have hlo : ∀ p ∈ Az, -(|R| + 1) < p.2 := fun p hp => by
    linarith [neg_abs_le p.2, hR p hp, le_abs_self R]
  have hhi : ∀ p ∈ Az, p.2 < |R| + 1 := fun p hp => by linarith [le_abs_self p.2, hR p hp, le_abs_self R]
  obtain ⟨N, η, hη, hηδ, h0, hN⟩ := slices (-(|R| + 1)) (|R| + 1) δd (by linarith [abs_nonneg R]) hδd
  have ht := pmap_telescope_zero (δ := δd) (fun k => psh (-(|R| + 1) + k * η)) (fun k p => (dist_psh _ _ p).trans_lt (by
    push_cast; rw [show -(|R| + 1) + (k : ℝ) * η - (-(|R| + 1) + ((k : ℝ) + 1) * η) = -η by ring, abs_neg,
      abs_of_pos hη]; exact hηδ)) hdz N
  simp only [h0, hN] at ht
  have e : z = pmap (fun _ => psh (|R| + 1)) 0 z - (pmap (fun _ => psh (-(|R| + 1))) 0 z - z) := by
    rw [ht]; abel
  rw [e]
  exact sub_mem (push_hi hδ hzS hhi) (push_lo hδ hzS hlo)

end ArithmeticGroupCohomology.Top.SmallZeroCochains
end
end
section
open Topology Filter Metric
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.SmallZeroCochains
open ArithmeticGroupCohomology.Top

variable {X Λ : Type} [CommRing Λ] [MetricSpace X]

def pushP (lo η : ℝ) (N q : ℕ) (z : AlexanderSpanierCochain₂ Unit (X × ℝ) Λ (q + 1)) : AlexanderSpanierCochain₂ Unit (X × ℝ) Λ q :=
  ∑ k ∈ Finset.range N, prism (fun _ => psh (lo + (k : ℕ) * η)) (fun _ => psh (lo + ((k + 1 : ℕ) : ℝ) * η)) q z

theorem pushP_apply (lo η : ℝ) (N q : ℕ) (z : AlexanderSpanierCochain₂ Unit (X × ℝ) Λ (q + 1)) (p : Fin (q + 1) → X × ℝ) :
    pushP lo η N q z () p = ∑ k ∈ Finset.range N,
      prism (fun _ => psh (lo + (k : ℕ) * η)) (fun _ => psh (lo + ((k + 1 : ℕ) : ℝ) * η)) q z () p := by
  simp [pushP, Finset.sum_apply]

theorem dist_step (lo η : ℝ) (hη : 0 < η) (k : ℕ) (p : X × ℝ) :
    dist (psh (lo + (k : ℕ) * η) p) (psh (lo + ((k + 1 : ℕ) : ℝ) * η) p) ≤ η := by
  refine (dist_psh _ _ p).trans ?_
  push_cast
  rw [show lo + (k : ℝ) * η - (lo + ((k : ℝ) + 1) * η) = -η by ring, abs_neg, abs_of_pos hη]

theorem pushP_zero {q : ℕ} {z : AlexanderSpanierCochain₂ Unit (X × ℝ) Λ (q + 1)} {Az : Set (X × ℝ)} {δ lo hi η : ℝ} {N : ℕ}
    (hη : 0 < η) (hN : lo + (N : ℕ) * η = hi) (hzS : SuppIn Az (δ + η) z) (hhi : ∀ p ∈ Az, p.2 < hi)
    (p : Fin (q + 1) → X × ℝ) (hp : Near δ p) (h : ∃ k, (p k).1 ∉ Prod.fst '' Az ∨ hi < (p k).2) :
    pushP lo η N q z () p = 0 := by
  obtain ⟨k₀, hk₀⟩ := h
  rw [pushP_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkN : k < N := Finset.mem_range.1 hk
  have hs : ∀ j : ℕ, j ≤ N → lo + (j : ℝ) * η ≤ hi := fun j hj => by
    rw [← hN]; have : (j : ℝ) ≤ N := by exact_mod_cast hj
    nlinarith
  have out : ∀ j : ℕ, j ≤ N → psh (lo + (j : ℝ) * η) (p k₀) ∉ Az := fun j hj h' => by
    rcases hk₀ with h1 | h1
    · exact h1 ⟨_, h', rfl⟩
    · have h2 := hhi _ h'
      simp only [psh] at h2
      linarith [le_max_left (p k₀).2 (lo + (j : ℝ) * η)]
  exact prism_SuppIn (lip_psh _) (lip_psh _) (dist_step lo η hη k) hzS p hp k₀ ⟨out k hkN.le, out (k + 1) hkN⟩

theorem pushP_low {q : ℕ} (z : AlexanderSpanierCochain₂ Unit (X × ℝ) Λ (q + 1)) {lo η : ℝ} (N : ℕ) (hη : 0 < η)
    (p : Fin (q + 1) → X × ℝ) (hp : ∀ i, (p i).2 ≤ lo) :
    pushP lo η N q z () p = pushP lo η N q z () (fun i => slc lo (p i).1) := by
  rw [pushP_apply, pushP_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hw : ∀ (j : ℕ) (i : Fin (q + 1)), psh (lo + (j : ℝ) * η) (p i) = psh (lo + (j : ℝ) * η) (slc lo (p i).1) := by
    intro j i
    have h0 : lo ≤ lo + (j : ℝ) * η := by have : 0 ≤ (j : ℝ) * η := by positivity
                                          linarith
    simp only [psh, slc, max_eq_right ((hp i).trans h0), max_eq_right h0]
  simp only [prism_apply, hw]

theorem exists_uniform_cocycle_sub_Sc_mem_coboundary [ProperSpace X] (hA : Alg) {V : Set X} {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    {a : ℝ} (ha : a ∈ J) {q : ℕ} {z : AlexanderSpanierCochain₂ Unit (X × ℝ) Λ (q + 1)} (hz : z ∈ ZuV Λ (V ×ˢ J) (q + 1)) :
    ∃ c ∈ ZuV Λ V q, z - SuspensionCochain a q c ∈ BuV Λ (V ×ˢ J) (q + 1) := by
  obtain ⟨⟨Az, δz, hAz, hAzV, hδz, hzS⟩, ⟨δd, hδd, hdz⟩⟩ := hz
  obtain ⟨lo, hi, ε, hε, hC, hIJ⟩ := exists_interval_of_isCompact hJ hJc (C := Prod.snd '' Az ∪ {a})
    ((hAz.image continuous_snd).union isCompact_singleton)
    (Set.union_subset (by rintro _ ⟨p, hp, rfl⟩; exact (hAzV hp).2) (Set.singleton_subset_iff.2 ha))
    ⟨a, Or.inr rfl⟩
  have hlo : ∀ p ∈ Az, lo < p.2 := fun p hp => (hC _ (Or.inl ⟨p, hp, rfl⟩)).1
  have hhi : ∀ p ∈ Az, p.2 < hi := fun p hp => (hC _ (Or.inl ⟨p, hp, rfl⟩)).2
  have halo := (hC a (Or.inr rfl)).1
  have hahi := (hC a (Or.inr rfl)).2
  have hloJ : lo ∈ J := hIJ ⟨by linarith, by linarith⟩
  set δ := min δz δd with hδ
  have hδ0 : 0 < δ := lt_min hδz hδd
  obtain ⟨N, η, hη, hηδ, h0, hN⟩ := slices lo hi (δ / 2) (by linarith) (half_pos hδ0)
  set P := pushP lo η N q z with hP
  set E : AlexanderSpanierCochain₂ Unit (X × ℝ) Λ (q + 1) := ∑ k ∈ Finset.range N,
    prism (fun _ => psh (lo + (k : ℕ) * η)) (fun _ => psh (lo + ((k + 1 : ℕ) : ℝ) * η)) (q + 1) (dif (q + 1) z) with hE
  have ht : pmap (fun _ => psh hi) (q + 1) z - pmap (fun _ => psh lo) (q + 1) z = dif q P + E := by
    have := prism_telescope hA (fun k : ℕ => (psh (lo + (k : ℕ) * η) : X × ℝ → X × ℝ)) N q z
    simp only [h0, hN] at this
    exact this
  have hEs : E ∈ smallVanishingCochains (X × ℝ) Λ (q + 1) := Submodule.sum_mem _ fun k _ => ⟨δ / 2, half_pos hδ0,
    vanishesOnSmallTuples_prism (lip_psh _) (lip_psh _) (dist_step lo η hη k)
      (VanishesOnSmallTuples.mono hdz (by linarith [min_le_right δz δd]))⟩
  have hE1 := push_lo hδz hzS hlo
  have hE2 := push_hi hδz hzS hhi
  have hstar : z + dif q P ∈ smallVanishingCochains (X × ℝ) Λ (q + 1) := by
    have : z + dif q P = pmap (fun _ => psh hi) (q + 1) z - E - (pmap (fun _ => psh lo) (q + 1) z - z) := by
      have h2 : dif q P = pmap (fun _ => psh hi) (q + 1) z - pmap (fun _ => psh lo) (q + 1) z - E := by
        rw [ht]; abel
      rw [h2]; abel
    rw [this]; exact sub_mem (sub_mem hE2 hEs) hE1
  have hPS : ∀ p, Near (δ / 2) p → (∃ k, (p k).1 ∉ Prod.fst '' Az ∨ hi < (p k).2) → P () p = 0 :=
    fun p hp h => pushP_zero (q := q) (z := z) (δ := δ / 2) (N := N) hη hN
      (hzS.mono le_rfl (by linarith [min_le_left δz δd])) hhi p hp h
  set K := Prod.fst '' Az with hK
  have hKc : IsCompact K := hAz.image continuous_fst
  have hKV : K ⊆ V := by rintro _ ⟨p, hp, rfl⟩; exact (hAzV hp).1
  set c := pmap (fun _ => slc lo) q P with hc
  have hcS : SuppIn K (δ / 2) c := by
    rintro x hx ⟨k, hk⟩
    exact hPS _ (hx.map (lip1_slc lo)) ⟨k, Or.inl hk⟩
  have hdc : dif q c ∈ smallVanishingCochains X Λ (q + 1) := by
    have h1 : dif q c = pmap (fun _ => slc lo) (q + 1) (pmap (fun _ => psh hi) (q + 1) z) -
        pmap (fun _ => slc lo) (q + 1) (pmap (fun _ => psh lo) (q + 1) z) - pmap (fun _ => slc lo) (q + 1) E := by
      rw [hc, (hA Unit Unit (X × ℝ) X Λ).2.2.2.1, ← map_sub, ← map_sub, ht, add_sub_cancel_right]
    rw [h1]
    refine sub_mem (sub_mem (pmap_mem_smallVanishingCochains (lip1_slc lo) hE2) ⟨δz, hδz, fun x hx => ?_⟩) (pmap_mem_smallVanishingCochains (lip1_slc lo) hEs)
    refine hzS _ ((hx.map (lip1_slc lo)).map (lip_psh lo)) ⟨0, fun h => ?_⟩
    have := hlo _ h
    simp [psh, slc] at this
  have hcZ : c ∈ ZuV Λ V q := ⟨⟨K, δ / 2, hKc, hKV, half_pos hδ0, hcS⟩, hdc⟩
  set P2 : AlexanderSpanierCochain₂ Unit (X × ℝ) Λ q := P - pmap (fun _ => Prod.fst) q c + HalfLineCupCochain lo q c with hP2
  have hP2c : P2 ∈ csIn Λ (V ×ˢ J) q := by
    refine ⟨K ×ˢ Set.Icc (lo - ε) (hi + ε), min (δ / 2) ε, hKc.prod isCompact_Icc, Set.prod_mono hKV hIJ,
      lt_min (half_pos hδ0) hε, ?_⟩
    rintro p hp ⟨k, hk⟩
    have hpδ : Near (δ / 2) p := hp.mono (min_le_left _ _)
    have hpt : ∀ i, |(p i).2 - (p k).2| < ε := fun i =>
      (dist_snd_le _ _).trans_lt ((hp i k).trans_le (min_le_right _ _))
    rw [Set.mem_prod, not_and_or] at hk
    simp only [hP2, Pi.add_apply, Pi.sub_apply, pmap_apply, Gc_apply]
    rcases hk with hk | hk
    · rw [hPS p hpδ ⟨k, Or.inl hk⟩, hcS _ (hpδ.map lip_fst) ⟨k, hk⟩]; ring
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hk
      rcases hk with hk | hk
      · have hall : ∀ i, (p i).2 ≤ lo := fun i => by
          have := hpt i; rw [abs_lt] at this; linarith
        have e : P () p = c () (fun i => (p i).1) := pushP_low z N hη p hall
        have hl := hpt (Fin.last q); rw [abs_lt] at hl
        rw [e, if_neg (by linarith)]; ring
      · have hl := hpt (Fin.last q); rw [abs_lt] at hl
        rw [hPS p hpδ ⟨k, Or.inr (by linarith)⟩, if_pos (by linarith)]; ring
  have h11 := neg_one_pow_mul_self (Λ := Λ) q
  have hS : SuspensionCochain lo q ((-1 : Λ) ^ q • c) = (-1 : Λ) ^ q • SuspensionCochain lo q c := by
    rw [← Sl_apply (Λ := Λ), map_smul, Sl_apply]
  have hdP2 : dif q P2 = dif q P - pmap (fun _ => Prod.fst) (q + 1) (dif q c) +
      (HalfLineCupCochain lo (q + 1) (dif q c) + SuspensionCochain lo q ((-1 : Λ) ^ q • c)) := by
    rw [hP2, map_add, map_sub, dif_Gc hA, hS, (hA Unit Unit X (X × ℝ) Λ).2.2.2.1]
  refine ⟨(-1 : Λ) ^ q • c, Submodule.smul_mem _ _ hcZ, ?_⟩
  have hfin : z - SuspensionCochain a q ((-1 : Λ) ^ q • c) = (z + dif q P) - dif q P2 -
      pmap (fun _ => Prod.fst) (q + 1) (dif q c) + HalfLineCupCochain lo (q + 1) (dif q c) +
      (SuspensionCochain lo q ((-1 : Λ) ^ q • c) - SuspensionCochain a q ((-1 : Λ) ^ q • c)) := by
    rw [hdP2]; abel
  rw [hfin]
  exact add_mem (add_mem (sub_mem (sub_mem (smallVanishingCochains_le_BuV _ _ hstar) (dif_mem_BuV hP2c))
    (smallVanishingCochains_le_BuV _ _ (pmap_mem_smallVanishingCochains lip_fst hdc))) (smallVanishingCochains_le_BuV _ _ (Gc_mem_smallVanishingCochains hdc)))
    (suspensionCochain_sub_mem_BuV hA hJ hJc hloJ ha (Submodule.smul_mem _ _ hcZ))

end ArithmeticGroupCohomology.Top.SmallZeroCochains
end
end
