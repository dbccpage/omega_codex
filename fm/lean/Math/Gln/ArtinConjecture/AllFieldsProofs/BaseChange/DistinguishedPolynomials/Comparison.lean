import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.DistinguishedPolynomials.Root
import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.DistinguishedPolynomialComparison
open ArtinSoluble Iwasawa IsLocalRing Polynomial ArtinAllFields

theorem eq_zero_of_artinian {A : Type} [CommRing A] [IsNoetherianRing A] {a : A}
    (h : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (g : A →+* R), Function.Surjective g → g a = 0) : a = 0 := by
  by_contra ne
  obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal ((Ideal.span {a}).annihilator)
    (fun e => ne (by simpa using Submodule.mem_annihilator.1 ((Ideal.eq_top_iff_one _).1 e) a (Ideal.mem_span_singleton_self a)))
  have mem (k : ℕ) : a ∈ M ^ (k + 1) := by
    have : IsLocalRing (A ⧸ M ^ (k + 1)) := by
      refine .of_unique_max_ideal ⟨M.map (Ideal.Quotient.mk _), ?_, fun Q hQ => ?_⟩
      · exact (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective hM).resolve_left fun e => hM.ne_top (by
          simpa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.pow_le_self] using
            congrArg (Ideal.comap (Ideal.Quotient.mk (M ^ (k + 1)))) e)
      · have := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk (M ^ (k + 1))) Ideal.Quotient.mk_surjective (K := Q)
        have hk : M ^ (k + 1) ≤ Q.comap (Ideal.Quotient.mk _) := fun b hb => by simp [Ideal.Quotient.eq_zero_iff_mem.2 hb]
        exact (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q).symm.trans (congrArg _ (hM.eq_of_le this.ne_top (this.isPrime.le_of_pow_le hk)).symm)
    have : IsArtinianRing (A ⧸ M ^ (k + 1)) := by
      refine isArtinianRing_iff_krullDimLE_zero.2 (Ring.KrullDimLE.mk₀ fun q hq => ?_)
      have := hq.comap (Ideal.Quotient.mk (M ^ (k + 1)))
      have hk : M ^ (k + 1) ≤ q.comap (Ideal.Quotient.mk _) := fun b hb => by simp [Ideal.Quotient.eq_zero_iff_mem.2 hb]
      have e := hM.eq_of_le this.ne_top (this.le_of_pow_le hk)
      rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q, ← e]
      exact (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective hM).resolve_left fun e' => hq.ne_top (by
        rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q, ← e, e'])
    exact Ideal.Quotient.eq_zero_iff_mem.1 (h _ _ Ideal.Quotient.mk_surjective)
  have inf : a ∈ ⨅ k : ℕ, M ^ k • (⊤ : Submodule A A) := Submodule.mem_iInf _ |>.2 fun k => by
    simpa using Ideal.pow_le_pow_right (Nat.le_succ k) (mem k)
  obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff M a).1 inf
  have : (1 : A) - r.1 ∈ M := le (Submodule.mem_annihilator_span_singleton _ _ |>.2 (by rw [sub_smul, one_smul, hr, sub_self]))
  exact hM.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using add_mem this r.2))

theorem natDegree_le_of_monic_dvd {B : Type} [CommRing B] [Nontrivial B] {W W' : B[X]} (hW' : W'.Monic) (hW : W.Monic)
    (h : W' ∣ W) : W'.natDegree ≤ W.natDegree := by
  obtain ⟨c, rfl⟩ := h
  rw [natDegree_mul' (by simp [hW'.leadingCoeff, right_ne_zero_of_mul hW.ne_zero])]
  omega

variable {p : ℕ} [hpr : Fact p.Prime] {O B G : Type} [CommRing O] [hO : IsCoef p O] [CommRing B] [CommGroup G] [TopologicalSpace G]
  [hG : IsFiniteZpModule p G]

def Near (y : Pt O G B) (I : Ideal B) (W₀ : (Iwasawa O G)[X]) (W : B[X]) : Prop :=
  W₀.Monic ∧ (∀ i, ¬ IsUnit ((W₀ - (X - 1) ^ W₀.natDegree).coeff i)) ∧ W.Monic ∧ ∀ i, W.coeff i - y (W₀.coeff i) ∈ I

include hpr hO hG

theorem Near.mul {y : Pt O G B} {I : Ideal B} {W₀ W₁ : (Iwasawa O G)[X]} {W W' : B[X]} (h : Near y I W₀ W) (h' : Near y I W₁ W') :
    Near y I (W₀ * W₁) (W * W') := by
  obtain ⟨m, d, M, c⟩ := h
  obtain ⟨m', d', M', c'⟩ := h'
  have res {P : (Iwasawa O G)[X]} (n : ℕ) :
      (∀ i, ¬ IsUnit ((P - (X - 1) ^ n).coeff i)) ↔ P.map (residue _) = (X - 1) ^ n := by
    rw [← sub_eq_zero, show (X - 1 : (ResidueField (Iwasawa O G))[X]) ^ n = ((X - 1) ^ n : (Iwasawa O G)[X]).map (residue _) by simp,
      ← Polynomial.map_sub, Polynomial.ext_iff]
    refine forall_congr' fun i => ?_
    rw [coeff_map, coeff_zero, residue_eq_zero_iff]
    rfl
  have red {P : (Iwasawa O G)[X]} {Q : B[X]} :
      (∀ i, Q.coeff i - y (P.coeff i) ∈ I) ↔ Q.map (Ideal.Quotient.mk I) = (P.map y).map (Ideal.Quotient.mk I) := by
    rw [Polynomial.ext_iff]; simp [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  refine ⟨m.mul m', ?_, M.mul M', red.2 ?_⟩
  · rw [m.natDegree_mul m', res, Polynomial.map_mul, (res _).1 d, (res _).1 d', pow_add]
  · rw [Polynomial.map_mul, red.1 c, red.1 c', ← Polynomial.map_mul, ← Polynomial.map_mul]

theorem Near.dvd [IsNoetherianRing B] {y : Pt O G B} {I : Ideal B} [IsAdicComplete I B] (hp : (p : B) ∈ I)
    {W₀ : (Iwasawa O G)[X]} {W : B[X]} (hW : Near y I W₀ W) {P : B[X]}
    (h : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (g : B →+* R) (z : Pt O (G × Multiplicative ℤ_[p]) R),
      g.Finite → z.fst = y.map g → W.eval₂ g (z.snd.chr (.ofAdd 1) : R) = 0 → P.eval₂ g (z.snd.chr (.ofAdd 1) : R) = 0) : W ∣ P := by
  obtain ⟨z, z1, z2⟩ := exists_root y I hp W₀ hW.1 hW.2.1 W hW.2.2.1 hW.2.2.2
  rw [← AdjoinRoot.mk_eq_zero]
  refine eq_zero_of_artinian fun R _ _ _ q sq => ?_
  have := h R (q.comp (AdjoinRoot.of W)) (z.map q) ((RingHom.Finite.of_surjective q sq).comp (RingHom.finite_algebraMap.2 hW.2.2.1.finite_adjoinRoot)) (by rw [Pt.fst, Pt.map_pull, ← Pt.fst, z1, Pt.map_map])
  have e : (((z.map q).snd.chr (.ofAdd 1) : R)) = q (AdjoinRoot.root W) := by
    rw [← z2]; rfl
  rw [e, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero, ← hom_eval₂] at this
  rw [← AdjoinRoot.aeval_eq P]
  exact this rfl

theorem Near.eq [IsNoetherianRing B] {y : Pt O G B} {I : Ideal B} [IsAdicComplete I B] (hp : (p : B) ∈ I)
    {W₀ W₁ : (Iwasawa O G)[X]} {W W' : B[X]} (hW : Near y I W₀ W) (hW' : Near y I W₁ W')
    (h : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (g : B →+* R) (z : Pt O (G × Multiplicative ℤ_[p]) R),
      g.Finite → z.fst = y.map g → (W.eval₂ g (z.snd.chr (.ofAdd 1) : R) = 0 ↔ W'.eval₂ g (z.snd.chr (.ofAdd 1) : R) = 0)) : W = W' :=
  by
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact Subsingleton.elim _ _
  have d₁ := hW.dvd hp fun R _ _ _ g z f e => (h R g z f e).1
  have d₂ := hW'.dvd hp fun R _ _ _ g z f e => (h R g z f e).2
  exact (eq_of_monic_of_dvd_of_natDegree_le hW.2.2.1 hW'.2.2.1 d₁ (natDegree_le_of_monic_dvd hW'.2.2.1 hW.2.2.1 d₂)).symm

end ArtinAllFieldsProofs.DistinguishedPolynomialComparison
