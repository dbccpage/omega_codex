import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.LowRank
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.Taylor
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Shift
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.RankStep
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFields.CyclicPatchedModules.S1
open ArtinAllFields ArtinAllFields.CyclicPatchedModules ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev ArtinAllFields.CyclicPatchedModules.MovedPoints
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {k : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] {Pa : Patched E O}

theorem int_ind' [IsCNL R] [h : PComplete p R] (μ : Iwasawa R S.LevelClassGroup) (U : OpenSubgroup S.LevelClassGroup) (c) :
    S.int μ (ind (S := S) U c) = (Iwasawa.proj U μ).coeff c := by
  classical
  exact (sub_eq_zero.1 (PointAux.eq_zero (p := p) fun n =>
    pow_dvd_moment_sub_sum μ (MovedPoints.isFn_ind U c).continuous n U (fun x => if x = c then 1 else 0) fun g => by simp [MovedPoints.ind])).trans (by simp +contextual)

theorem coeff_mul {G A : Type} [CommGroup G] [Fintype G] [CommRing A] (a b : MonoidAlgebra A G) (g : G) :
    (a * b).coeff g = ∑ c, a.coeff (g / c) * b.coeff c := by
  classical
  conv_lhs => rw [show b = ∑ c, MonoidAlgebra.single c (b.coeff c) by ext x; simp [Finsupp.single_apply]]
  rw [Finset.mul_sum, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  exact Finset.sum_congr rfl fun c _ =>
    MonoidAlgebra.coeff_mul_single_eq_coeff_mul _ fun m _ => ⟨fun h => by rw [← h, mul_div_cancel_right], fun h => by rw [h, div_mul_cancel]⟩

theorem conv_divBy_ind {χ χ' : S.LevelClassGroup →ₜ* Γ} (μ : Iwasawa O S.LevelClassGroup) (U : OpenSubgroup S.LevelClassGroup) [Fintype (S.LevelClassGroup ⧸ U.toSubgroup)] (g) :
    conv (shift χ μ) (divBy O χ' (ind (S := S) U g)) =
      ∑ c, (Iwasawa.proj U (shift (χ / χ') μ)).coeff (g / c) • divBy O χ' (ind (S := S) U c) := by
  classical
  obtain ⟨τ, t1, t2⟩ := PolarWords.exists_twist O χ'
  funext x
  have e (h : S.LevelClassGroup) : divBy O χ' (ind (S := S) U g) (x * h) =
      (of O (χ' x)⁻¹ • divBy O χ' (ind (S := S) U (g / QuotientGroup.mk x))) h := by
    simp only [divBy, Pi.smul_apply, ind, toCl_out, QuotientGroup.mk_mul, eq_div_iff_mul_eq', mul_comm (QuotientGroup.mk h : S.LevelClassGroup ⧸ U.toSubgroup),
      map_mul, mul_inv_rev, smul_eq_mul, Algebra.smul_def]
    ring
  rw [conv, funext e, (isLetter_divBy _ (isFn_ind U _)).integ_smul, t2 _ _ (isFn_ind U _), t1, int_ind', Finset.sum_apply,
    Fintype.sum_eq_single (QuotientGroup.mk x) fun c hc => by simp [divBy, ind, toCl_out, hc.symm]]
  simp [divBy, ind, toCl_out, mul_comm]

theorem fubini [IsCNL R] [PComplete p R] {z : List (S.LevelClassGroup → S.𝔸 O (k + 1))} {e : ℕ → Bool} {δ : S.Tor (k + 1) →ₜ* Γ}
    {y : (ℕ → Iwasawa O Γ) →+* R} (u : IsUltraMove Pa z δ y) (t : Iwasawa (Iwasawa O Γ) S.LevelClassGroup) {χ χ' : S.LevelClassGroup →ₜ* Γ} {μ M : Iwasawa R S.LevelClassGroup}
    (hM : ∀ f, S.IsFn f → Pa.LowVal z e δ y (conv t (divBy O χ' f)) (S.int M f))
    (hμ : ∀ f, S.IsFn f → Pa.LowVal z e δ y (conv (t * shift χ (Pa.katz S)) (divBy O χ' f)) (S.int μ f)) :
    μ - ((base y).pull (χ / χ')).taylor (Pa.katz S) * M ∈ (lowestRankIdeal Pa z δ e y).map (algebraMap R _) := by
  classical
  rw [← Ideal.mk_ker (I := lowestRankIdeal Pa z δ e y), ← ker_mapCoeff _ (IsNoetherian.noetherian _), RingHom.sub_mem_ker_iff]
  refine Iwasawa.ext fun U => ?_
  ext g
  have := Fintype.ofFinite (S.LevelClassGroup ⧸ U.toSubgroup)
  rw [coeff_proj_mapCoeff, coeff_proj_mapCoeff, Ideal.Quotient.eq, map_mul, coeff_mul]
  obtain ⟨s1, s2⟩ := u.sum (e := e) .univ (fun c => (Iwasawa.proj U (shift (χ / χ') (Pa.katz S))).coeff (g / c))
    (fun c => isLetter_divBy χ' (isFn_ind U c)) fun c => hM _ (isFn_ind U c)
  have v := hμ _ (isFn_ind U g)
  rw [(isLetter_divBy χ' (isFn_ind U g)).conv_mul, conv_divBy_ind, int_ind'] at v
  have h := (low_sub v).1 s2
  simp only [int_ind'] at h
  rw [show ((base y).pull (χ / χ')).taylor (Pa.katz S) = mapCoeff _ (base y) (shift (χ / χ') (Pa.katz S)) from
    RingHom.congr_fun (Pt.taylor_map ((Pt.univ O Γ).pull (χ / χ')) (base y)) _]
  simpa only [coeff_proj_mapCoeff] using h

end ArtinAllFields.CyclicPatchedModules.S1
