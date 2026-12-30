import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusDecomposition.AdjoinPrimePower
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusDecomposition.NilpotentNakayama

noncomputable section

namespace PadicSections
namespace G
namespace IteratedBasis

open Polynomial

theorem basis_iter (A0 : Type) [CommRing A0] (p f : ℕ) (hp : p.Prime)
    (hnil : IsNilpotent (p : A0)) (s : A0 →+* A0) (F : A0[X]) (hF : F.Monic)
    (hu : IsUnit (aeval (AdjoinRoot.root F) (derivative F)))
    (σ : AdjoinRoot F →+* AdjoinRoot F) (hσof : ∀ a, σ (AdjoinRoot.of F a) = AdjoinRoot.of F (s a))
    (hσθ : ∃ b, σ (AdjoinRoot.root F) - AdjoinRoot.root F ^ (p ^ f) = p * b) (n : ℕ) :
    LinearIndependent A0 (fun l : Fin F.natDegree => σ^[n] (AdjoinRoot.root F ^ (l : ℕ))) ∧
      Submodule.span A0 (Set.range fun l : Fin F.natDegree =>
        σ^[n] (AdjoinRoot.root F ^ (l : ℕ))) = ⊤ := by
  set θ := AdjoinRoot.root F with hθ
  set I : Ideal (AdjoinRoot F) := Ideal.span {((p : ℕ) : AdjoinRoot F)} with hI
  let π := Ideal.Quotient.mkₐ A0 I
  have hπ : ∀ x, π x = Ideal.Quotient.mk I x := fun x => rfl
  let ψ := σ ^ n
  have hψ : ⇑ψ = σ^[n] := RingHom.coe_pow σ n
  let φ := s ^ n
  have hφ : ⇑φ = s^[n] := RingHom.coe_pow s n
  have hit : ∀ m a, σ^[m] (AdjoinRoot.of F a) = AdjoinRoot.of F (s^[m] a) := by
    intro m
    induction m with
    | zero => intro a; rfl
    | succ m ih => intro a; rw [Function.iterate_succ_apply', ih, hσof, Function.iterate_succ_apply']
  set t := ψ θ with ht
  have hfun : (fun l : Fin F.natDegree => σ^[n] (θ ^ (l : ℕ))) = fun l : Fin F.natDegree => t ^ (l : ℕ) := by
    funext l; rw [ht, ← map_pow, hψ]
  have hcompφ : (AdjoinRoot.of F).comp φ = ψ.comp (AdjoinRoot.of F) := by
    ext a; simp only [RingHom.comp_apply, hψ, hφ, hit]
  have htG : aeval t (F.map φ) = 0 := by
    rw [aeval_def, eval₂_map, AdjoinRoot.algebraMap_eq, hcompφ, ht, ← hom_eval₂,
      AdjoinRoot.eval₂_root, map_zero]
  have hp0 : ((p : ℕ) : AdjoinRoot F ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hσI : ∀ x y, Ideal.Quotient.mk I x = Ideal.Quotient.mk I y →
      Ideal.Quotient.mk I (σ x) = Ideal.Quotient.mk I (σ y) := by
    intro x y hxy
    rw [Ideal.Quotient.eq] at hxy ⊢
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hxy
    rw [← map_sub, ← hc, map_mul, map_natCast]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hσθq : Ideal.Quotient.mk I (σ θ) = Ideal.Quotient.mk I θ ^ (p ^ f) := by
    obtain ⟨b, hb⟩ := hσθ
    rw [sub_eq_iff_eq_add] at hb
    rw [hb, map_add, map_mul, map_natCast, hp0, zero_mul, zero_add, map_pow]
  have hπt : ∀ m, Ideal.Quotient.mk I (σ^[m] θ) = Ideal.Quotient.mk I θ ^ ((p ^ f) ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : Ideal.Quotient.mk I (σ^[m] θ) = Ideal.Quotient.mk I (θ ^ ((p ^ f) ^ m)) := by
        rw [ih, map_pow]
      rw [Function.iterate_succ_apply', hσI _ _ h1, map_pow, map_pow, hσθq, ← pow_mul, pow_succ']
  have hgen : Algebra.adjoin A0 {π θ} = ⊤ := by
    rw [← Set.image_singleton, Algebra.adjoin_image, hθ, AdjoinRoot.adjoinRoot_eq_top,
      Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective A0 I
  have hFθ : aeval (π θ) F = 0 := by
    rw [aeval_algHom_apply, hθ, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have huθ : IsUnit (aeval (π θ) (derivative F)) := by
    rw [aeval_algHom_apply]; exact hu.map π
  have hmem := PadicSections.G.AdjoinPowerMembership.mem_adjoin_pow p hp hp0 (π θ) hgen F hFθ huθ (f * n)
  have hpt : π θ ^ (p ^ (f * n)) = π t := by
    rw [hπ, hπ, ht, hψ, hπt, pow_mul]
  rw [hpt] at hmem
  have htop : Algebra.adjoin A0 {π t} = ⊤ := by
    rw [eq_top_iff, ← hgen]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hmem)
  have hGt : aeval (π t) (F.map φ) = 0 := by rw [aeval_algHom_apply, htG, map_zero]
  have hspanbar : ∀ x : AdjoinRoot F ⧸ I,
      x ∈ Submodule.span A0 (Set.range fun l : Fin F.natDegree => (π t) ^ (l : ℕ)) := by
    intro x
    refine PadicSections.G.AdjoinSpanNakayama.adjoin_le_span (π t) (F.map φ) (hF.map φ) F.natDegree
      (natDegree_map_le) hGt x ?_
    rw [htop]; trivial
  set N := Submodule.span A0 (Set.range fun l : Fin F.natDegree => t ^ (l : ℕ)) with hN
  have hstep : ∀ a : AdjoinRoot F, ∃ m ∈ N, ∃ c, a = m + (p : A0) • c := by
    intro a
    have h1 := hspanbar (π a)
    have h2 : (Set.range fun l : Fin F.natDegree => (π t) ^ (l : ℕ)) =
        π.toLinearMap '' (Set.range fun l : Fin F.natDegree => t ^ (l : ℕ)) := by
      rw [← Set.range_comp]; congr 1
    rw [h2, ← Submodule.map_span] at h1
    obtain ⟨m, hm, hma⟩ := (Submodule.mem_map).mp h1
    refine ⟨m, hm, ?_⟩
    have h3 : a - m ∈ I := by
      rw [← Ideal.Quotient.eq]; exact (hma.symm : π a = π m)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h3
    refine ⟨c, ?_⟩
    rw [Algebra.smul_def, map_natCast, mul_comm, hc, add_sub_cancel]
  obtain ⟨k0, hk0⟩ := hnil
  have hspan : N = ⊤ := by
    rw [eq_top_iff]
    intro a _
    exact PadicSections.G.AdjoinSpanNakayama.nilpotent_nakayama N (p : A0) k0 hk0 hstep a
  rw [hfun]
  refine ⟨?_, hspan⟩
  rcases subsingleton_or_nontrivial A0 with h | h
  · exact linearIndependent_of_subsingleton
  refine linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge ?_
  rw [Fintype.card_fin, (AdjoinRoot.powerBasis' hF).finrank]
  rfl

end IteratedBasis
end G
end PadicSections
