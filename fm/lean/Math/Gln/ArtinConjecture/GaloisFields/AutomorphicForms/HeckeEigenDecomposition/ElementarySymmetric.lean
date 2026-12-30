import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HeckeEigenDecomposition.Statement
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeFiniteDecomposition
open DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)}
variable {A B : (RamanujanSelberg.G k N → ℂ) → RamanujanSelberg.G k N → ℂ} {a b : (RamanujanSelberg.Pl k → Multiset ℂ) → ℂ}

theorem heckeOperator_id : InHeckeTranslationAlgebra (N := N) Sg id (fun _ => 1) := fun _ h0 _ _ _ _ _ => h0

theorem heckeOperator_of_uniformizer {w : RamanujanSelberg.Pl k} (hw : w ∉ Sg) {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {i : ℕ} (hi : i ≤ N) :
    InHeckeTranslationAlgebra (N := N) Sg (RamanujanSelberg.hecke w (RamanujanSelberg.blockScalarDiagonal i ϖ)) (fun s => √(RamanujanSelberg.q w) ^ (i * (N - i)) * (s w).esymm i) :=
  fun _ _ h1 _ _ _ _ => h1 w hw ϖ hϖ i hi

theorem heckeOperator_rightTranslation_of_mem_KO {w : RamanujanSelberg.Pl k} (hw : w ∉ Sg) {x} (hx : x ∈ RamanujanSelberg.KO w N) :
    InHeckeTranslationAlgebra Sg (fun φ g => φ (g * RamanujanSelberg.finitePlaceEmbedding w x)) (fun _ => 1) :=
  fun _ _ _ h2 _ _ _ => h2 w hw x hx

theorem heckeOperator_add (hA : InHeckeTranslationAlgebra Sg A a) (hB : InHeckeTranslationAlgebra Sg B b) : InHeckeTranslationAlgebra Sg (A + B) (a + b) :=
  fun S h0 h1 h2 h3 h4 h5 => h3 _ _ _ _ (hA S h0 h1 h2 h3 h4 h5) (hB S h0 h1 h2 h3 h4 h5)

theorem heckeOperator_smul₂ (c : ℂ) (hA : InHeckeTranslationAlgebra Sg A a) : InHeckeTranslationAlgebra Sg (c • A) (c • a) :=
  fun S h0 h1 h2 h3 h4 h5 => h4 c _ _ (hA S h0 h1 h2 h3 h4 h5)

theorem heckeOperator_comp (hA : InHeckeTranslationAlgebra Sg A a) (hB : InHeckeTranslationAlgebra Sg B b) : InHeckeTranslationAlgebra Sg (A ∘ B) (a * b) :=
  fun S h0 h1 h2 h3 h4 h5 => h5 _ _ _ _ (hA S h0 h1 h2 h3 h4 h5) (hB S h0 h1 h2 h3 h4 h5)

theorem heckeOperator_sub (hA : InHeckeTranslationAlgebra Sg A a) (hB : InHeckeTranslationAlgebra Sg B b) : InHeckeTranslationAlgebra Sg (A - B) (a - b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ B, ← neg_one_smul ℂ b]
  exact heckeOperator_add hA (heckeOperator_smul₂ _ hB)

theorem heckeOperator_zero : InHeckeTranslationAlgebra (N := N) Sg 0 0 := by
  have h := heckeOperator_smul₂ (Sg := Sg) (N := N) (0 : ℂ) heckeOperator_id
  rwa [zero_smul, zero_smul] at h

theorem heckeOperator_sum {ι : Type} (t : Finset ι) (A : ι → (RamanujanSelberg.G k N → ℂ) → RamanujanSelberg.G k N → ℂ)
    (a : ι → (RamanujanSelberg.Pl k → Multiset ℂ) → ℂ) (h : ∀ j ∈ t, InHeckeTranslationAlgebra Sg (A j) (a j)) :
    InHeckeTranslationAlgebra Sg (∑ j ∈ t, A j) (∑ j ∈ t, a j) := by
  induction t using Finset.induction_on with
  | empty => simpa using (heckeOperator_zero (Sg := Sg) (N := N))
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact heckeOperator_add (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem heckeOperator_foldr_comp {ι : Type} (l : List ι) (A : ι → (RamanujanSelberg.G k N → ℂ) → RamanujanSelberg.G k N → ℂ)
    (a : ι → (RamanujanSelberg.Pl k → Multiset ℂ) → ℂ) (h : ∀ j ∈ l, InHeckeTranslationAlgebra Sg (A j) (a j)) :
    InHeckeTranslationAlgebra Sg (l.foldr (fun j C => A j ∘ C) id) (fun s => (l.map fun j => a j s).prod) := by
  induction l with
  | nil => exact heckeOperator_id
  | cons j l ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    exact heckeOperator_comp (h j (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem inSpan_self (F : RamanujanSelberg.G k N → ℂ) : ArtinGalois.FieldTowers.InSpan F F := ⟨{1}, fun _ => 1, by funext g; simp⟩

theorem inSpan_mul_right {F G : RamanujanSelberg.G k N → ℂ} (x : RamanujanSelberg.G k N) (h : ArtinGalois.FieldTowers.InSpan F G) :
    ArtinGalois.FieldTowers.InSpan F (fun g => G (g * x)) := by
  obtain ⟨s, c, rfl⟩ := h
  refine ⟨s.map (mulLeftEmbedding x), fun y => c (x⁻¹ * y), ?_⟩
  funext g
  simp [Finset.sum_map, mul_assoc]

theorem inSpan_add {F G H : RamanujanSelberg.G k N → ℂ} (hG : ArtinGalois.FieldTowers.InSpan F G) (hH : ArtinGalois.FieldTowers.InSpan F H) :
    ArtinGalois.FieldTowers.InSpan F (G + H) := by
  have h := inSpan_sum F (Finset.univ : Finset (Fin 2)) ![G, H] (by intro j _; fin_cases j <;> simpa)
  convert h using 1
  funext g; simp [Fin.sum_univ_two]

theorem inSpan_smul {F G : RamanujanSelberg.G k N → ℂ} (c : ℂ) (hG : ArtinGalois.FieldTowers.InSpan F G) : ArtinGalois.FieldTowers.InSpan F (c • G) := by
  obtain ⟨s, d, rfl⟩ := hG
  exact ⟨s, fun h => c * d h, by funext g; simp [Finset.mul_sum, mul_assoc]⟩

theorem hecke_eq (w : RamanujanSelberg.Pl k) {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {i : ℕ} (hi : i ≤ N) :
    ∃ o : Finset ((GL (Fin N) (w.adicCompletion k)) ⧸ RamanujanSelberg.KO w N), ∀ (G : RamanujanSelberg.G k N → ℂ) g,
      RamanujanSelberg.hecke w (RamanujanSelberg.blockScalarDiagonal i ϖ) G g = ∑ x ∈ o, G (g * RamanujanSelberg.finitePlaceEmbedding w x.out) := by
  have hfin := ((RamanujanSelberg.HeckeCosetSatake.localHeckeOperators_holds k N w).2.2.2 ϖ hϖ i hi).1
  exact ⟨hfin.toFinset, fun G g => by unfold RamanujanSelberg.hecke; exact finsum_mem_eq_finite_toFinset_sum _ hfin⟩

theorem inSpan_hecke {F G : RamanujanSelberg.G k N → ℂ} (w : RamanujanSelberg.Pl k) {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {i : ℕ}
    (hi : i ≤ N) (hG : ArtinGalois.FieldTowers.InSpan F G) : ArtinGalois.FieldTowers.InSpan F (RamanujanSelberg.hecke w (RamanujanSelberg.blockScalarDiagonal i ϖ) G) := by
  obtain ⟨o, ho⟩ := hecke_eq w hϖ hi
  have e : RamanujanSelberg.hecke w (RamanujanSelberg.blockScalarDiagonal i ϖ) G = fun g => ∑ x ∈ o, G (g * RamanujanSelberg.finitePlaceEmbedding w x.out) := funext (ho G)
  rw [e]
  exact inSpan_sum F o _ fun x _ => inSpan_mul_right _ hG

theorem heckeOperator_map_inSpan {F : RamanujanSelberg.G k N → ℂ} (hA : InHeckeTranslationAlgebra Sg A a) : ∀ G, ArtinGalois.FieldTowers.InSpan F G → ArtinGalois.FieldTowers.InSpan F (A G) :=
  hA (fun A _ => ∀ G, ArtinGalois.FieldTowers.InSpan F G → ArtinGalois.FieldTowers.InSpan F (A G)) (fun G h => h)
    (fun w _ ϖ hϖ i hi G h => inSpan_hecke w hϖ hi h) (fun w _ x _ G h => inSpan_mul_right _ h)
    (fun A _ B _ hA hB G h => inSpan_add (hA G h) (hB G h)) (fun c A _ hA G h => inSpan_smul c (hA G h))
    (fun A _ B _ hA hB G h => hA _ (hB G h))

theorem esymm_sep {p r : Multiset ℂ} (hp : p.card = N) (hr : r.card = N) (hne : p ≠ r) :
    ∃ i ≤ N, p.esymm i ≠ r.esymm i := by
  by_contra hc
  push Not at hc
  apply hne
  have e : (p.map fun t => Polynomial.X - Polynomial.C t).prod = (r.map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hp, hr]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hc j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have := congrArg Polynomial.roots e
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this

theorem q_pos (w : RamanujanSelberg.Pl k) : 0 < RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q
  have : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.pos_of_ne_zero this

theorem sq_ne (w : RamanujanSelberg.Pl k) (i : ℕ) : ((√(RamanujanSelberg.q w) : ℝ) : ℂ) ^ i ≠ 0 :=
  pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (q_pos w)).ne')

end ArtinGaloisProofs.HeckeFiniteDecomposition
