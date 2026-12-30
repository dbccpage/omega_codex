import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.DiagonalTangent.TangentVectors
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.DiagonalCondition.Consequences
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.SymmetricConditions
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Tangent.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.EquationCountInvariants.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.EquationCountObstructions.Main
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ} {𝔠 : Cond F} {𝔭 : Ideal (𝕃 O F n)}
open scoped Classical

variable (O n 𝔠) in
def Cond.loc : Ideal (𝕃 O F n) := locs O F n ⊔ 𝔠.ideal O (uL O F n)
variable (O 𝔠) in
def Cond.coef : Ideal O := .span {r | 𝔠.modp ∧ ¬ IsUnit r}
variable (O n) in
def erase (Z : WildPrime F → Set ℕ) : 𝕃 O F n →ₐ[O] 𝕃 O F n := Loc.hom O { uL O F n with
  c := fun v g => ⟨.of fun i k => if Across (Z v) i k then 0 else ((uL O F n).c v g).y i k, ((uL O F n).c v g).e⟩ }

structure Cond.Allows {B : Type} [CommRing B] (𝔠 : Cond F) (dt : Fin n → B) (ψ : ∀ v : WildPrime F, Dec v.1 → Fin (n + 1) → B) : Prop where
  zero : ∀ j : Fin n, j.1 ∈ 𝔠.zero → dt j = 0
  add : ∀ v g h, ψ v (g * h) = ψ v g + ψ v h
  cont : ∀ v i, IsCont B fun g => ψ v g i
  tors : ∀ (v : WildPrime F) (g : Dec v.1), ↑g ∈ Tors v.1 → ψ v g = 0
  wt : ∀ (v : WildPrime F) (g : Dec v.1) (i : Fin (n + 1)), 𝔠.wt v i ≠ none → g.1.1 ∈ v.1.place.I → ψ v g i = 0
  tie : ∀ v ∈ 𝔠.tie, ∀ (g) (i : Fin (n + 1)), ψ v g (sh (n / 2 + 1) i) = ψ v g i

namespace Cond.Valid
variable (h : 𝔠.Valid n) (f1 : F.F1)
include h f1
theorem smooth_diag : SmoothAt (Algebra.ofId O _) (𝔠.coef O) (𝔠.diag.loc O n) (maximalIdeal _) := by
  obtain ⟨a, π, hb, hC, -⟩ := ArtinAllFieldsProofs.DecompositionCharFormalGroup.exists_iso (O := O) h f1
  have pr : (ArtinAllFieldsProofs.DecompositionCharFormalGroup.DiagonalPartIdeal O n 𝔠).IsPrime := ArtinAllFieldsProofs.DecompositionCharFormalGroup.isPrime_Ld h f1
  have pc : (𝔠.coef O).IsPrime := ArtinAllFieldsProofs.DecompositionCharFormalGroup.coef_prime
  have : Nontrivial (O ⧸ 𝔠.coef O) := Ideal.Quotient.nontrivial_iff.2 pc.ne_top
  have mx : 𝔠.diag.loc O n ≤ maximalIdeal _ := le_maximalIdeal pr.ne_top
  have le : 𝔠.coef O ≤ (𝔠.diag.loc O n).comap (Algebra.ofId O (𝕃 O F n)) := Ideal.span_le.2 fun r hr =>
    Ideal.mem_sup_right (Ideal.subset_span (Cond.Eqn.modp r hr.1 hr.2))
  refine ⟨isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective, (maximalIdeal.isMaximal _).isPrime, mx, le,
    a, 0, π, Fin.elim0, Fin.elim0, hb.2, Ideal.Quotient.ringHom_ext (RingHom.ext hC), fun i => i.elim0, ?_, ?_⟩
  · exact ((RingHom.injective_iff_ker_eq_bot π).1 hb.1).le.trans bot_le
  · intro h1
    rw [Matrix.det_isEmpty] at h1
    have h2 : Ideal.Quotient.mk (𝔠.diag.loc O n) 1 ∈ (maximalIdeal (𝕃 O F n)).map (Ideal.Quotient.mk (𝔠.diag.loc O n)) := by
      convert h1
      exact (map_one π).symm
    exact (maximalIdeal.isMaximal (𝕃 O F n)).ne_top ((Ideal.eq_top_iff_one _).2 ((Ideal.mem_quotient_iff_mem mx).1 h2))
theorem prime_diag : (𝔠.diag.loc O n).IsPrime := ArtinAllFieldsProofs.DecompositionCharFormalGroup.isPrime_Ld h f1
theorem avoids : (uL O F n).Avoids O 1 (𝔠.diag.loc O n) := ArtinAllFieldsProofs.DecompositionCharFormalGroup.pairwise_exists_delta_sub_notMem_Ld h f1
theorem t_mem (j : Fin n) : (uL O F n).t j ∈ 𝔠.diag.loc O n ↔ j.1 ∈ 𝔠.zero := ArtinAllFieldsProofs.DecompositionCharFormalGroup.t_mem_Ld_iff h f1 j

variable (q : 𝔭.IsPrime) (l : 𝔠.loc O n ≤ 𝔭) (av : (uL O F n).Avoids O 1 𝔭)
include q l av
theorem smooth_erase (Z : WildPrime F → Set ℕ) (hZ : ∀ v ∈ 𝔠.tie, Z v ⊆ {n / 2} ∨ Z v = .univ) :
    SmoothAt (erase O n Z) (Cond.loc O n { 𝔠 with cut := 𝔠.cut ⊔ Z }) (𝔠.loc O n) 𝔭 :=
  ArtinAllFieldsProofs.ErasingExistenceDerivation.smooth_erase_glue (ArtinAllFieldsProofs.LocalCocycleObstruction.symGoal O)
    (ArtinAllFieldsProofs.ErasingExistenceDerivation.existHalfGoalSym_of O (ArtinAllFieldsProofs.CandidateLiftErased.countGoal O) (ArtinAllFieldsProofs.ErasingExistenceDerivation.tanGoal O)) 𝔠 h f1 Z hZ q l av
theorem smooth : SmoothAt (Algebra.ofId O _) (𝔠.coef O) (𝔠.loc O n) 𝔭 := by
  have H := smooth_erase h f1 q l av (fun _ => Set.univ) fun _ _ => .inr rfl
  have hc : ({ 𝔠 with cut := 𝔠.cut ⊔ fun _ => Set.univ } : Cond F) = 𝔠.diag := by
    simp only [Cond.diag, Cond.mk.injEq]; simp; exact fun _ => Set.subset_univ _
  rw [hc] at H
  have q' := Ideal.IsPrime.comap (erase O n fun _ : WildPrime F => Set.univ) (K := 𝔭) (hK := q)
  have hD := (smooth_diag h f1).mono q' (H.le.trans (Ideal.comap_mono H.mem)) (IsLocalRing.le_maximalIdeal q'.ne_top)
  rw [← Subsingleton.elim ((erase O n fun _ : WildPrime F => Set.univ).comp (Algebra.ofId O _)) (Algebra.ofId O _)]
  exact H.comp hD
theorem exists_tan : ∃ u ∉ 𝔭, ∀ {B : Type} [CommRing B] [Algebra O B] [IsCNL B] (f : 𝕃 O F n →ₐ[O] B) [IsLocalHom f],
    𝔠.loc O n ≤ RingHom.ker f → ∀ dt ψ, 𝔠.Allows dt ψ → ∃ d ∈ Tan f (𝔠.loc O n), (∀ j, d ((uL O F n).t j) = f u * dt j) ∧
      ∀ v g i, d ((uL O F n).δ v g i) = f u * ψ v g i * f ((uL O F n).δ v g i) := by
  have H := smooth_erase h f1 q l av (fun _ => Set.univ) fun _ _ => .inr rfl
  have hc : ({ 𝔠 with cut := 𝔠.cut ⊔ fun _ => Set.univ } : Cond F) = 𝔠.diag := by
    simp only [Cond.diag, Cond.mk.injEq]; simp; exact fun _ => Set.subset_univ _
  rw [hc] at H
  obtain ⟨u, hu, H'⟩ := H.exists_tan
  refine ⟨u, hu, fun {B} _ _ _ f _ le dt ψ A => ?_⟩
  set Er := erase O n fun _ : WildPrime F => Set.univ with hEr
  have : IsLocalHom (f.comp Er) := Rep.local_comp f Er
  obtain ⟨d, hd, d_t, d_δ⟩ := ArtinAllFieldsProofs.DiagonalTangentVectors.exists_tan_diag (𝔠 := 𝔠) (f.comp Er)
    (fun x hx => le (H.le hx)) dt ψ A.zero A.add A.cont A.tors A.wt A.tie
  obtain ⟨d', hd', e⟩ := H' f le d hd
  have X (a : LCo F n) : (uL O F n).co a = Ser.X O a := by rw [uL, Rep.loc_co_of]
  have co (a : LCo F n) : ({ uL O F n with
      c := fun v g => ⟨.of fun i k => if Across Set.univ i k then 0 else ((uL O F n).c v g).y i k, ((uL O F n).c v g).e⟩ } :
      Loc F n (𝕃 O F n)).co a ∈ IsLocalRing.maximalIdeal _ := by
    rcases a with a | j | ⟨v, g, ⟨i, k⟩ | j⟩
    · exact X (.par a) ▸ Ser.X_mem _
    · exact X (.t j) ▸ Ser.X_mem _
    · by_cases hik : Across Set.univ i k
      · have : i ≠ k := by rintro rfl; obtain ⟨j, -, h⟩ := hik; omega
        simp [Loc.co, ElementCoordinate.val, hik, this]
      · have := X (.c v g (.y i k)) ▸ Ser.X_mem (LCo.c v g (.y i k))
        simpa [Loc.co, ElementCoordinate.val, hik] using this
    · exact X (.c v g (.e j)) ▸ Ser.X_mem _
  have fix_ := Loc.map_hom (O := O) co
  have et (j : Fin n) : Er ((uL O F n).t j) = (uL O F n).t j := congrArg (fun Z => Z.t j) fix_
  have eδ (v g i) : Er ((uL O F n).δ v g i) = (uL O F n).δ v g i := congrArg (fun Z => Z.δ v g i) fix_
  refine ⟨d', hd', fun j => ?_, fun v g i => ?_⟩
  · rw [← et j, e, d_t]
  · rw [← eδ v g i, e, d_δ, AlgHom.comp_apply, mul_assoc]
end Cond.Valid
end ArtinAllFields.EF.RankInduction₂
