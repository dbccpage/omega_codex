import Gln.AnabelianGeometry.ReciprocityLaw.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.MatrixCoefficients

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
open Matrix Polynomial ProPGrothendieck.FW

theorem exists_coefficient_of_surjective {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {m n : ℕ} {q : Matrix (Fin m) (Fin n) R} (hq : Function.Surjective q.mulVec)
    (B : Matrix (Fin m) (Fin m) S) :
    ∃ B' : Matrix (Fin n) (Fin n) S, ∀ (M : Matrix (Fin m) (Fin m) R)
      (M' : Matrix (Fin n) (Fin n) R), q * M' = M * q →
      (B * M.map f).trace = (B' * M'.map f).trace := by
  obtain ⟨s, hs⟩ := mulVec_surjective_iff_exists_right_inverse.1 hq
  refine ⟨s.map f * (B * q.map f), fun M M' h => ?_⟩
  obtain rfl : q * M' * s = M := by rw [h, Matrix.mul_assoc, hs, mul_one]
  rw [Matrix.mul_assoc (s.map f), trace_mul_comm (s.map f)]
  simp only [Matrix.map_mul, Matrix.mul_assoc]

theorem exists_family_blockDiagonal {k : Type} [Field k] {ℓ r : ℕ} [Fact ℓ.Prime]
    (C : Fin r → Fam k) (hC : ∀ i, (C i).r = 1) {w : Fin r → ℕ}
    (b : ∀ i, (Fin (w i) → ℚ_[ℓ]) →+ (C i).T) (hb : ∀ i, Fam.Bs (b i)) {n : ℕ}
    (e : (Σ i, Fin (w i)) ≃ Fin n) :
    ∃ (D : Fam k) (c : (Fin n → ℚ_[ℓ]) →+ D.T), Fam.Bs c ∧
      ∀ (g : RingAut k) (M : ∀ i, Matrix (Fin (w i)) (Fin (w i)) ℚ_[ℓ]),
        (∀ i, ∃ u, (C i).Ga g u ∧ Fam.On (b i) (b i) u (M i).toLin') →
        ∃ u, D.Ga g u ∧ Fam.On c c u ((blockDiagonal' M).submatrix e.symm e.symm).toLin' := by
  classical
  have _ i : Unique (Fin (C i).r) := (finCongr (hC i)).unique
  let D : Fam k :=
    { r := r
      F i := (C i).F default
      J i := (C i).J default
      A := Finset.univ.biUnion fun i => (C i).A
      gen i := (C i).gen default }
  let p i : (C i).T ≃+ To k (D.F i) := AddEquiv.piUnique _
  let c : (Fin n → ℚ_[ℓ]) →+ D.T := .mk' (fun v i => p i (b i fun a => v (e ⟨i, a⟩)))
    fun v v' => funext fun i => ((p i).toAddMonoidHom.comp (b i)).map_add _ _
  have hc v i : c v i = p i (b i fun a => v (e ⟨i, a⟩)) := rfl
  refine ⟨D, c, ⟨fun v => ?_, fun x m hx => ?_⟩, fun g M h => ?_⟩
  · rw [funext_iff, e.surjective.forall, Sigma.forall]
    exact forall_congr' fun i => (p i).map_eq_zero_iff.trans ((hb i).1 _)
  · choose v hv using fun i => (hb i).2 ((p i).symm (x i)) m (by
      rw [← map_nsmul, AddEquiv.map_eq_zero_iff]
      exact congrFun hx i)
    refine ⟨Sigma.uncurry v ∘ e.symm, funext fun i => ?_⟩
    rw [hc, ← AddEquiv.eq_symm_apply, ← hv]
    exact congrArg _ (funext fun a => congrArg (Sigma.uncurry v) (e.symm_apply_apply ⟨i, a⟩))
  · choose u hu hM using h
    refine ⟨.mk' (fun x i => p i (u i ((p i).symm (x i)))) fun x y => funext fun i =>
      ((p i).toAddMonoidHom.comp ((u i).comp (p i).symm.toAddMonoidHom)).map_add (x i) (y i),
      ⟨fun a ha => ?_, fun i => ?_⟩, fun v => funext fun i => ?_⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 ha
      exact (hu i).1 a hi
    · obtain ⟨s, hk, hJ, hs⟩ := (hu i).2 default
      refine ⟨s, hk, hJ, fun x => ?_⟩
      have hx : (p i).symm (x i) default = x i := (p i).apply_symm_apply (x i)
      have h := hs ((p i).symm (x i))
      rwa [hx] at h
    · refine congrArg (p i) ?_
      rw [hc, AddEquiv.symm_apply_apply, ← hM i]
      refine congrArg _ (funext fun a => ?_)
      rw [toLin'_apply, toLin'_apply, submatrix_mulVec_equiv, Function.comp_apply,
        e.symm_apply_apply, mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_eq_single i]
      · simp [mulVec, dotProduct]
      · exact fun j hj => by simp [blockDiagonal'_apply_ne _ _ _ hj.symm]

theorem abelianFromCurves (hJ : QuotientOfJacobian) : Step.AbelianFromCurves := by
  rintro K _ _ ℓ N _ ρ ⟨r, P, n, d, s, hs, hρ⟩
  choose T B hB using fun i => Galois.exists_trace_eq_of_constituent (hs i)
  choose J U q C b hq hqρ hC hb hG _ using fun i => hJ K _ (.refl _) _ (P i).simple ℓ (T i)
  choose B' hB' using fun i => exists_coefficient_of_surjective (algebraMap _ _) (hq i) (B i)
  let e := Fintype.equivFin (Σ i, Fin (U i).N)
  obtain ⟨D, c, hc, hD⟩ := exists_family_blockDiagonal C hC b hb e
  refine ⟨D, _, c, (blockDiagonal' B').submatrix e.symm e.symm, hc, .of_forall fun σ => ?_⟩
  obtain ⟨u, hu, hM⟩ := hD σ.toRingEquiv _ fun i => hG i σ
  refine ⟨u, _, hu, hM, ?_⟩
  have he (M : Matrix _ _ (PadicAlgCl ℓ)) : (M.submatrix e.symm e.symm).trace = M.trace :=
    e.symm.sum_comp M.diag
  rw [LinearMap.toMatrix'_toLin', ← submatrix_map, submatrix_mul_equiv, he,
    blockDiagonal'_map _ _ (map_zero _), ← blockDiagonal'_mul, trace_blockDiagonal',
    trace_eq_neg_charpoly_nextCoeff, hρ, Monic.nextCoeff_prod _ _ fun i _ => charpoly_monic _,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← trace_eq_neg_charpoly_nextCoeff, hB, hB' i _ _ (hqρ i σ)]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
