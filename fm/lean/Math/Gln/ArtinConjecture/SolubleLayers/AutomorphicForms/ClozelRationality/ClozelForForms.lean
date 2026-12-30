import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ClozelRationality.Clozel
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ClozelRationality.GoodVector
namespace ArtinSoluble.X.ClozelJ
open NumberField ArtinGalois.GLnCohomologyOccurrence ArtinGalois.ZCoh

theorem totallyComplexOfForm_holds : ArtinGalois.GLnCohomologyOccurrence.TotallyComplexOfForm := fun π tc => ⟨fun w => InfinitePlace.isComplex_iff.2 fun r => by
  obtain ⟨g, e⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) Qb.toC (ComplexEmbedding.lift Qb w.embedding) (Subsingleton.elim _ _)
  refine tc g fun x => g.eq_symm_apply.1 (Qb.toC.injective ?_)
  have e : Qb.toC (g.symm x) = w.embedding x := (DFunLike.congr_fun e _).trans (ComplexEmbedding.lift_algebraMap_apply Qb w.embedding x)
  exact (Qb.toComplex_conj (g.symm x)).trans (by rw [e]; exact DFunLike.congr_fun (ComplexEmbedding.isReal_iff.1 r) x)⟩

theorem coeff_ofRoots (a : Multiset ℂ) (j : ℕ) : (Z.ofRoots a).coeff j = (-1) ^ j * a.esymm j := by
  induction a using Multiset.induction generalizing j with
  | empty => cases j <;> simp [Z.ofRoots, Multiset.esymm, Polynomial.coeff_one, Multiset.powersetCard_zero_right]
  | cons x a ih =>
    unfold Z.ofRoots at ih ⊢
    cases j <;> simp [sub_mul, mul_assoc, ih, Multiset.esymm, Multiset.sum_map_mul_left]
    ring

theorem Clozel_holds : ArtinGalois.ZZ.Clozel := fun π τ tc => by
  have : IsTotallyComplex (kn π).K := totallyComplexOfForm_holds π tc
  obtain ⟨g, n, same, sph, reg, inf, unr⟩ := GoodVectorOfForm.FormVec_holds π tc
  obtain ⟨f, n', sph', -, inf', sat⟩ := Clozel.twistedRegAlgConjugateExists_holds (kn π) g π.x n sph reg τ
  let π' : Z.Form := ⟨π.K, f, π.x, (congrArg Odd n').mpr π.odd, sph', fun s => π.weights (τ.symm.toRingHom.comp s), fun s =>
    ⟨f.φ, f.cusp, .of_forall fun _ _ => id, (congrArg (RamanujanSelberg.HasInfinitesimalCharacter · f.φ _) (RingHom.ext fun x => τ.apply_symm_apply (s x))).mp
      (inf' _ _ (inf (τ.symm.toRingHom.comp s)))⟩⟩
  refine ⟨π', rfl, fun v u => ?_, fun a b e => congrArg π.weights (RingHom.ext fun x => τ.symm_apply_eq.2 (e x))⟩
  obtain ⟨a, ha⟩ := unr v u
  obtain ⟨b, hb, e⟩ := sat _ a ha
  refine (GoodVectorOfForm.UnrSat_holds π' f v b tc rfl (.of_forall fun _ _ => id) hb).imp_right fun h => Polynomial.ext fun j => ?_
  rw [h, (GoodVectorOfForm.UnrSat_holds π g v a tc n same ha).2, Polynomial.coeff_map, coeff_ofRoots, coeff_ofRoots, map_mul, map_pow, map_neg, map_one]
  have key (q k : ℕ) (x y : ℂ) (q0 : q ≠ 0) (ev : Even k) (e : τ ((√(q : ℝ) : ℂ) ^ k * x) = (√(q : ℝ) : ℂ) ^ k * y) : y = τ x := by
    obtain ⟨k, rfl⟩ := ev.two_dvd
    rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt q.cast_nonneg] at e
    simpa [q0] using e.symm
  exact congrArg _ (key (Ideal.absNorm (π.pl v).asIdeal) (j * (π.f.n - j)) _ _ (mt Ideal.absNorm_eq_zero_iff.1 (π.pl v).ne_bot)
    (by have := π.odd; rw [Nat.even_mul]; grind) (e j))

theorem ClozelJ_holds : ArtinGalois.GLnCohomologyOccurrence.ClozelJ := fun _ _ _ _ _ => Clozel_holds

end ArtinSoluble.X.ClozelJ
