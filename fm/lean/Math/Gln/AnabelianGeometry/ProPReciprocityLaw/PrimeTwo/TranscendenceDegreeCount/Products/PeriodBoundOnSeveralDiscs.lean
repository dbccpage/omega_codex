import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Data.Groups
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ChartStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Products.Finite

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count
open Filter Topology Matrix Module ProP.Family ProP.Family.Varieties ProP.Count
open ProP.Count.Periods (tensor sandwich sandwich_tensor tensor_mem)
open ProP.Index (Specialisations moduli)
open ProP.Index.Package (algebraicOver_subset moduli_subset subset_algebraicOver exists_superset)

namespace Products
variable {ι : ℂ ≃+* ℂ_[2]} {g n l : ℕ} [Fact l.Prime] {I : Type} {S S' : Set ℂ}

theorem matrix_ext_of_toZModPow {α β : Type} {M M' : Matrix α β ℤ_[l]}
    (h : ∀ a, M.map (PadicInt.toZModPow a) = M'.map (PadicInt.toZModPow a)) : M = M' :=
  Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun a => congrFun₂ (h a) i j

section tate
variable {ε : ℝ} {A A' : Mat g ℂ} {B B' : Mat n ℂ} {x : Transport ι ε A A'} {z : Transport ι ε B B'}
open ProP.Motives.Subvarieties (intCast_mul)
open ProP.Reduction.Rosati (map_riemannForm)

theorem weilPairing_hasMultiplier_tate_one (hl : l ≠ 2) (hx : x.IsRegular) : HasMultiplier (x.tate l) 1 := by
  refine matrix_ext_of_toZModPow fun a => ?_
  have cast : (riemannForm ℤ g).map Int.cast = riemannForm (ZMod (l ^ a)) g :=
    map_riemannForm (Int.castRingHom (ZMod (l ^ a)))
  simpa only [one_smul, Matrix.map_mul, intCast_mul, transpose_map, hx.map_tate_of_ne_two l hl, map_riemannForm, cast]
    using hx.label_symplectic (l ^ a) ((Fact.out : l.Prime).odd_of_ne_two hl).pow

theorem isBlock_tate (hl : l ≠ 2) (hz : z.IsRegular) (hx : x.IsRegular) {e : Factor (g + g) (n + n)}
    (h : ∀ N, e.IsBlock (z.label N) (x.label N)) : e.IsBlock (z.tate l) (x.tate l) := by
  constructor <;> refine matrix_ext_of_toZModPow fun a => ?_ <;>
    simp only [Matrix.map_mul, hz.map_tate_of_ne_two l hl, hx.map_tate_of_ne_two l hl, Matrix.map_map, Function.comp_def, _root_.map_intCast]
  · simpa [intCast_mul, Function.comp_def] using congr($((h (l ^ a)).incl).map (Int.cast : ℤ → ZMod (l ^ a)))
  · simpa [intCast_mul, Function.comp_def] using congr($((h (l ^ a)).proj).map (Int.cast : ℤ → ZMod (l ^ a)))

end tate

def congrSpecialisations (Ψ : Specialisations ι S) (h : algebraicOver S = algebraicOver S') :
    Specialisations ι S' :=
  { Ψ with
    isSpecialisation := h ▸ Ψ.isSpecialisation
    free_mem := h ▸ Ψ.free_mem
    isSmall := h ▸ Ψ.isSmall
    commute := h ▸ Ψ.commute }

theorem isVarietyOver_iUnion {X : I → Mat g ℂ} {i : I} (h : IsPeriodMatrix (X i)) :
    IsVarietyOver (⋃ i, moduli (X i)) (X i) :=
  ⟨h, fun β β' => subset_algebraicOver (Set.mem_iUnion.2 ⟨i, β, β', rfl⟩)⟩

theorem hasHomBound_of_factors {Ψ : Specialisations ι S} {G : Set ℂ} {Z : Mat n ℂ} {Y : I → Mat g ℂ} {d : ℕ}
    {ρ : (ℂ ≃+* ℂ) → Mat (n + n) ℤ_[l]} {π : I → (ℂ ≃+* ℂ) → Mat (g + g) ℤ_[l]} {F : Mat (n + n) ℂ}
    {f : I → Mat (g + g) ℂ} (bound : HasHomBound Ψ G (fun _ : Unit => Z) (fun _ => ρ) (fun _ => F) d)
    (e : I → Factor (g + g) (n + n)) (incl : ∀ i, IsHom (Y i) Z (e i).incl) (proj : ∀ i, IsHom Z (Y i) (e i).proj)
    (tate : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ G, σ c = c) → IsUnit (ρ σ) ∧ ∀ i, (e i).IsBlock (ρ σ) (π i σ))
    (deRham : IsUnit F ∧ ∀ i, (e i).IsBlock F (f i)) : HasHomBound Ψ G Y π f d := by
  refine fun Θ => (bound Θ).imp fun C hC δ t source target φ hφ => ?_
  let ψ (b a) := (e (target a)).incl * φ b a * (e (source a)).proj
  have coords {R : Type} [CommRing R] {M : Mat (n + n) R} {m : I → Mat (g + g) R}
      (h : IsUnit M ∧ ∀ i, (e i).IsBlock M (m i)) : tensorCoord (fun _ => ()) (fun _ => ()) ψ (fun _ => M) =
        tensor fun b a => (e (target a)).incl.map (Int.cast : ℤ → R) *
          (m (target a) * (φ b a).map (Int.cast : ℤ → R) * (m (source a))⁻¹) *
            (e (source a)).proj.map (Int.cast : ℤ → R) :=
    congrArg tensor (funext₂ fun b a => (h.2 (target a)).conj (h.2 (source a)) h.1 (φ b a))
  obtain ⟨K, finite, hK⟩ := hC δ t (fun _ => ()) (fun _ => ()) ψ fun b a =>
    Varieties.isHom_mul (Varieties.isHom_mul (incl _) (hφ b a)) (proj _)
  refine ⟨K, finite, fun r q orbit => (hK r (q ∘ₗ sandwich (fun a => (e (target a)).proj.map Int.cast)
    fun a => (e (source a)).incl.map Int.cast) (orbit.mono fun j h => h.mono ?_)).trans (Nat.mul_le_mul_left _ ?_)⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨σ, hσ, ?_⟩
    simp only [coords (tate σ hσ.1.choose_spec.1), LinearMap.comp_apply, sandwich_tensor]
    refine congrArg (fun X => q (tensor X)) (funext₂ fun b a => (?_ :
      _ = π (target a) σ * (φ b a).map (Int.cast : ℤ → ℤ_[l]) * (π (source a) σ)⁻¹))
    simp [Matrix.mul_assoc, Factor.proj_mul_incl_mul, ← ProP.Motives.Subvarieties.intCast_mul, Factor.proj_mul_incl]
  have := FiniteDimensional.span_of_finite ℚ (Set.finite_range (tensorCoord source target φ f))
  refine Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 ?_))
  rw [coords deRham]
  exact tensor_mem _ _ (fun _ _ _ => intCast_mem _ _) (fun _ _ _ => intCast_mem _ _)
    (Submodule.span ℚ (_ : Set ℂ)).toAddSubgroup fun u => Submodule.subset_span ⟨u, rfl⟩

end Products

open Products in
theorem smallDiscBound_of {ι : ℂ ≃+* ℂ_[2]} (regular : TransportsAreRegular ι) (one : SmallDisc.OneDiscBound ι) :
    SmallDiscBound ι := by
  intro l g _ I _ Ω hl hg hΩ
  obtain _ | _ := isEmpty_or_nonempty I
  · exact ⟨1, one_pos, fun _ _ _ _ _ ⟨i, _⟩ => isEmptyElim i⟩
  obtain ⟨hΩ, good⟩ := forall_and.1 hΩ
  obtain ⟨P⟩ := FiniteProduct.nonempty ι g (Set.finite_univ (α := I)) Set.univ_nonempty
  choose e incl proj block using fun i => P.factor i trivial
  have pos := hg.trans_le P.le_dim
  obtain ⟨ε₀, hε₀, bound⟩ := one l _ _ hl pos (P.isPeriodMatrix hΩ) (P.good hΩ good)
  have small {n} {A : Mat n ℂ} (hn : 0 < n) (hA : IsPeriodMatrix A) :
      ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ A' (t : Transport ι ε A A'), t.IsRegular :=
    let ⟨_, pos, h⟩ := regular n A hn hA
    (eventually_le_nhds pos).mono h
  obtain ⟨ε, hε, le, regularProduct, regularFactor⟩ := ((eventually_le_nhds hε₀).and
    ((small pos (P.isPeriodMatrix hΩ)).and (eventually_all.2 fun i => small hg (hΩ i)))).exists_gt
  have transport {X : I → Mat g ℂ} (x : ∀ i, Transport ι ε (Ω i) (X i)) :
      ∃ z : Transport ι ε₀ (P.variety Ω) (P.variety X), (IsUnit (z.tate l) ∧
        ∀ i, (e i).IsBlock (z.tate l) ((x i).tate l)) ∧ IsUnit z.deRham ∧ ∀ i, (e i).IsBlock z.deRham (x i).deRham := by
    obtain ⟨z, deRham, label⟩ := P.transport hε.le hΩ x
    have hz := regularProduct _ z
    refine ⟨z.mono le, ⟨(weilPairing_hasMultiplier_tate_one hl hz).isUnit isUnit_one, fun i =>
      isBlock_tate hl hz (regularFactor i _ _) fun N => ?_⟩, (hasMultiplier_deRham z).isUnit isUnit_one,
      fun i => (?_ : (e i).IsBlock z.deRham _)⟩
    exacts [label N ▸ block i fun i => (x i).label N, deRham ▸ block i fun i => (x i).deRham]
  refine ⟨ε, hε, fun X x T hT algebraic ⟨i₀, transcendental⟩ => ?_⟩
  have hX (i) := (x i).isPeriodMatrix
  have iff := P.isVarietyOver_iff hX
  simp only [Set.mem_univ, true_implies] at iff
  obtain ⟨x', tateX, deRhamX⟩ := transport x
  obtain ⟨Ψ, G₀, hG₀, bound⟩ := bound (fun _ => P.variety X) (fun _ => x') T hT (fun _ => (iff _).2 algebraic)
    ⟨(), fun h => transcendental ((iff _).1 h i₀)⟩
  have factors (i) := isVarietyOver_iUnion (hX i)
  have same : algebraicOver (⋃ _ : Unit, moduli (P.variety X)) = algebraicOver (⋃ i, moduli (X i)) := by
    apply subset_antisymm <;> refine algebraicOver_subset (Set.iUnion_subset fun i => moduli_subset ?_)
    exacts [(iff _).2 factors, (iff _).1 (isVarietyOver_iUnion (X := fun _ => _) (i := ()) x'.isPeriodMatrix) i]
  obtain ⟨G₁, subset, hG₁, fixes⟩ := exists_superset ((eventually_isConjugate ((iff _).2 factors)).and
    (eventually_all.2 fun i => eventually_isConjugate (factors i))) (hG₀.trans same.subset)
  refine ⟨congrSpecialisations Ψ same, G₁, hG₁, fun G hG Y y F hF => ?_⟩
  obtain ⟨y', tateY, deRhamY⟩ := transport y
  have blocks {R : Type} [CommRing R] {A B C} {a b c : I → Mat (g + g) R}
      (hA : IsUnit A ∧ ∀ i, (e i).IsBlock A (a i)) (hB : IsUnit B ∧ ∀ i, (e i).IsBlock B (b i))
      (hC : IsUnit C ∧ ∀ i, (e i).IsBlock C (c i)) :
      IsUnit (A * B * C⁻¹) ∧ ∀ i, (e i).IsBlock (A * B * C⁻¹) (a i * b i * (c i)⁻¹) :=
    ⟨(hA.1.mul hB.1).mul (isUnit_nonsing_inv_iff.2 hC.1), fun i => ((hA.2 i).mul (hB.2 i)).mul ((hC.2 i).inv hC.1)⟩
  refine hasHomBound_of_factors (Ψ := Ψ)
    (bound G (subset.trans hG) (fun _ => P.variety Y) (fun _ => y') (fun _ => P.matrix F) fun _ => P.frame hX hF)
    e (incl · Y) (proj · Y) (fun σ hσ => blocks ?_ tateX tateY)
    (blocks ⟨isUnit_frame (P.frame hX hF), (block · F)⟩ deRhamX deRhamY)
  obtain ⟨k, k'⟩ := fixes σ fun c hc => hσ c (hG hc)
  have h := x'.isPeriodMatrix
  exact ⟨isUnit_of_isTateMatrix hl h h (isTateMatrix_tate l h k), fun i =>
    ⟨tate_mul_hom hl (hX i) h (k' i) k (incl i X), (tate_mul_hom hl h (hX i) k (k' i) (proj i X)).symm⟩⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Count
