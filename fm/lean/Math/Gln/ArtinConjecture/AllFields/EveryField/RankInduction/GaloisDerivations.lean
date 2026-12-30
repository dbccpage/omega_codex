import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Pseudocharacters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TangentVectors
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.MarkedElements.Existence
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TraceRelations.FrobeniusSum
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TraceRelations.Conjugacy
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TraceRelations.Trace
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TraceRelations.WildPrime
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.HeckeRelations.Values
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.FlagPreservingDerivation.Flag
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaloisDerivation.Main
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {b : ℕ} {𝔶 𝔭 : Ideal (𝒰 O D.K n)} {μ : Mark D.K} {g : D.K.G}

theorem exists_mark (S : D.K.Lev) (g : D.K.G) (X : Finset D.K.Prime) : ∃ v : TamePrime D.K, v.1 ∉ X ∧ (Mark.tame v 0 0).IsConjugateAtLevel S g :=
  ArtinAllFieldsProofs.TameLevelExistence.exists_tame S g X
theorem T_sub_tr (ok : μ.Ok D) (h : μ.IsConjugateAtLevel S g) : (uT O _ n).T S g - μ.tr (uT O _ n) ∈ rel₁ O D n S := by
  have hex : ∃ v, (Mark.tame v 0 0).IsConjugateAtLevel S g := (exists_mark S g ∅).imp fun _ h => h.2
  rw [Dat.T, dif_pos hex]
  obtain ⟨x, hx⟩ := hex.choose_spec
  obtain ⟨y, hy⟩ := h
  exact Ideal.subset_span ⟨Mark.tame hex.choose 0 0, μ, trivial, ok, ⟨y⁻¹ * x, ArtinAllFieldsProofs.FrobeniusSumTorsion.conj_trans hx hy⟩, rfl⟩
theorem T_one : (uT O _ n).T S 1 - (n + 1) ∈ rel₁ O D n S := by
  obtain ⟨v, -, x, hx⟩ := exists_mark S 1 ∅
  have hs : ∀ a, (Mark.tame v a 0).IsConjugateAtLevel S 1 := fun a => ⟨x, by
    simp only [Mark.el, inv_one, one_mul, zero_add, pow_one, pow_zero, mul_one] at hx ⊢
    rw [← conj_pow]
    exact pow_mem hx (a + 1)⟩
  have ht := fun a => T_sub_tr (O := O) (n := n) (μ := Mark.tame v a 0) trivial (hs a)
  have dlt : (poly ((uT O D.K n).a v)).degree < ((n + 1 : ℕ) : WithBot ℕ) := Polynomial.degree_sum_fin_lt _
  have hu : IsUnit (((uT O D.K n).Q v).eval (-1)) := by
    by_contra hn
    have m : ((uT O D.K n).Q v).eval (-1) ∈ maximalIdeal (𝕋 O D.K n) := hn
    rw [Dat.Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, poly, Polynomial.eval_finsetSum] at m
    refine (maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _
      ((Ideal.add_mem_iff_left _ (Submodule.sum_mem _ fun i _ => ?_)).1 m) ((IsUnit.neg isUnit_one).pow (n + 1)))
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact Ideal.mul_mem_right _ _ (Ser.X_mem (O := O) (TCo.a v i))
  have key := ArtinAllFieldsProofs.FrobeniusSumTorsion.trace_one (Polynomial.monic_X_pow_add dlt)
    (Polynomial.natDegree_eq_of_degree_eq_some
      ((Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow])).trans (Polynomial.degree_X_pow _)))
    hu (rel₁ O D n S) (fun a => by simpa [Mark.tr, Dat.Q] using sub_mem (ht 0) (ht a))
  simpa [Mark.tr, Dat.Q] using add_mem (ht 0) key
theorem f_mem {v} (h : v ∉ DistinguishedWildPrimes D) (g) : ∃ c : ℕ, c ≠ 0 ∧ c * (uT O _ n).f S v g ∈ rels O D n S := by
  have le₁ : rel₁ O D n S ≤ rels O D n S := le_sup_right.trans le_sup_left
  have out : ∀ y : Dec v.1, ↑y ∉ Tors v.1 → (uT O _ n).f S v y ∈ rels O D n S := fun y hy =>
    le₁ (T_sub_tr (μ := Mark.wild v y) ⟨h, hy⟩ ⟨1, by simp [Mark.el]⟩)
  by_cases ht : ↑g ∈ Tors v.1
  swap
  · exact ⟨1, one_ne_zero, by rw [Nat.cast_one, one_mul]; exact out g ht⟩
  obtain ⟨h₀, M, hmul, hh, hM, hg⟩ := ArtinAllFieldsProofs.FrobeniusSumTorsion.exists_nontorsion_subsemigroup D v
  let q := Ideal.Quotient.mk (rels O D n S)
  have cut : ∀ r, (∀ (B : Type) [CommRing B] [Algebra O B] (f : 𝕋 O D.K n →ₐ[O] B),
      (∀ w i, IsChar fun g => f ((uT O D.K n).δ w g i)) → f r = 0) → q r = 0 := fun r H => by
    refine eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_sup_left ?_))
    simp only [rel₀, Ser.cut, Ideal.mem_iInf, RingHom.mem_ker]
    intro B _ _ _ f _ hP
    exact H B f fun w i => by simpa [uT, Dat.of, Par.of] using hP.1 w i
  have hmk : ∀ i x y, q ((uT O _ n).δ v (x * y) i) = q ((uT O _ n).δ v x i) * q ((uT O _ n).δ v y i) := fun i x y => by
    rw [← map_mul, ← sub_eq_zero, ← map_sub]
    exact cut _ fun B _ _ f hP => by rw [map_sub, map_mul, sub_eq_zero]; exact (hP v i).mul x y
  have h1 : ∀ i, q ((uT O _ n).δ v g i) = 1 := fun i => by
    rw [← sub_eq_zero, ← map_one q, ← map_sub]
    exact cut _ fun B _ _ f hP => by rw [map_sub, map_one, sub_eq_zero]; exact (hP v i).tors g ht
  have hu : ∀ i, IsUnit (q ((uT O _ n).δ v h₀ i)) := fun i => by
    refine IsUnit.map q (by_contra fun hn => ?_)
    have m : Ser.X O (TCo.par (PCo.δ v h₀ i)) ∈ maximalIdeal (𝕋 O D.K n) := Ser.X_mem _
    exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 ((Ideal.add_mem_iff_left _ m).1 hn))
  refine ⟨(n + 1).factorial, Nat.factorial_ne_zero _, eq_zero_iff_mem.1 ?_⟩
  have key := ArtinAllFieldsProofs.FrobeniusSumTorsion.torsion_step (fun y => q ((uT O _ n).T S y)) (fun y : Dec v.1 => (y : D.K.G))
    (fun _ _ => rfl) (fun i y => q ((uT O _ n).δ v y i)) hmk M hmul
    (fun y hy => by
      rw [← map_sum, ← sub_eq_zero, ← map_sub]
      exact eq_zero_iff_mem.2 (out y (hM y hy)))
    g h₀ hh (hg g ht) h1 hu fun a => by
      rw [← ArtinAllFieldsProofs.FrobeniusSumTorsion.frobSum_ringHom]
      exact eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩))
  rw [Dat.f, map_mul, map_natCast, map_sub, map_sum, Finset.sum_congr rfl fun i _ => h1 i]
  simpa using key
theorem data_T (S : D.K.Lev) (g) : data O _ n ((uT O _ n).T S g) - ((uS O _ n).mat g).trace ∈ sols O n S :=
  ArtinAllFieldsProofs.PowerSumCharpoly.T_sub ((exists_mark S g ∅).imp fun _ h => h.2)
theorem data_f (h : b + 2 * D.b ≤ n) (v : DistinguishedWildPrimes D) (g) : data O _ n ((uT O _ n).f S v g) - blockMap O D n b ((uB O D).f v g) ∈ blockTriangularIdeal O D n b S :=
  ArtinAllFieldsProofs.PowerSumCharpoly.f_sub h v g ((exists_mark S _ ∅).imp fun _ h => h.2)
theorem blockTriangularIdeal_le_all (𝔠 : Cond D.K) : blockTriangularIdeal O D n b S ≤ 𝔠.all O n S :=
  ArtinAllFieldsProofs.PowerSumCharpoly.btri_le_cond_all 𝔠
theorem rels_le : rels O D n S ≤ hecke (blockTriangularIdeal O D n b S) :=
  ArtinAllFieldsProofs.PowerSumCharpoly.rels_sub fun g => (exists_mark S g ∅).imp fun _ h => h.2

variable (h : IsBase A 𝔶) (hS : D.IsLevel A.set S) (N : Nice (Cond.all O n {} S) 𝔭 𝔶) (h0 : (p : 𝒰 O D.K n) ∉ 𝔭) (ht : ∀ j, (uS O D.K n).t j ∉ 𝔭)
  {d : 𝕋 O D.K n →ₗ[O] 𝒰 O D.K n ⧸ 𝔭} (hd : d ∈ Tan ((mkₐ O 𝔭).comp (data O _ n)) (rels O D n S))
include h hS N h0 ht hd
theorem IsBase.exists_galois : ∃ u ≠ 0, ∃ d' ∈ Tan (mkₐ O 𝔭) (sols O n S), (∀ j, d' ((uS O _ n).t j) = 0) ∧ ∀ r, d' (data O _ n r) = u * d r :=
  ArtinAllFieldsProofs.GaloisDeformationChart.exists_galois_of h hS N h0 ht hd (fun g => data_T S g) (fun _ _ ok hμ => T_sub_tr ok hμ)
    ((rels_le (b := 0)).trans (Ideal.comap_mono (blockTriangularIdeal_le_all (b := 0) ({} : Cond D.K))))
theorem IsBase.exists_tangent_eq_mul_derivation (s : ∀ v, SpansAt (fun g => ((uS O D.K n).c v g).y) (Gal.tri n _ (up v.1)) 𝔭) (hw : d (uT O _ n).w = 0)
    (hf : ∀ v ∈ DistinguishedWildPrimes D, ∀ g, d ((uT O _ n).f S v g) = 0) :
    ∃ u ≠ 0, ∃ d' ∈ Tan (mkₐ O 𝔭) (Cond.all O n {} S), ∀ r, d' (data O _ n r) = u * d r := by
  obtain ⟨u₀, hu₀, d₀, hd₀, ht₀, hdata⟩ := h.exists_galois hS N h0 ht hd
  refine ArtinAllFieldsProofs.FlaggedDualDerivations.exists_flagged_derivation_of_galois N.prime N.ge h0 ht s hw (fun v g => ?_)
    (fun g => data_T (O := O) (n := n) S g) hu₀ hd₀ ht₀ hdata
  by_cases hv : v ∈ DistinguishedWildPrimes D
  · exact ⟨1, one_ne_zero, by rw [Nat.cast_one, one_mul]; exact hf v hv g⟩
  · obtain ⟨c, hc, hm⟩ := f_mem (O := O) (n := n) (S := S) hv g
    refine ⟨c, hc, ?_⟩
    have := hd.2 _ hm
    rwa [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at this

end ArtinAllFields.EF.RankInduction₂
