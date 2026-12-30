import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rescaling.LocalIntegrality

open Polynomial Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.A
variable {R D k : Type} [CommRing R] [CommRing D] [Algebra R D] [Field k]

theorem et {B : R[X]} (m : B.Monic) (φ : R →+* k) (s : (B.map φ).Separable) :
    ∃ u w e, u * B + w * B.derivative = C e ∧ φ e ≠ 0 := by
  obtain ⟨u, w, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant (m := B.natDegree) (n := B.derivative.natDegree + 1) B B.derivative
    le_rfl (Nat.le_succ _) (.inr (Nat.succ_ne_zero _))
  refine ⟨u, w, _, by rw [← h]; ring, ?_⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ((natDegree_map_le (f := φ) (p := B.derivative)).trans (Nat.le_succ _))
  rw [← resultant_map_map, show B.derivative.natDegree + 1 = _ from hj, resultant_add_right_deg _ _ _ _ _ le_rfl,
    ← m.natDegree_map φ, (m.map φ).coeff_natDegree, one_pow, one_mul, ← derivative_map]
  exact resultant_ne_zero _ _ s

theorem gen {J : Type} [Fintype J] (b : J → D) (hb : Submodule.span R (Set.range b) = ⊤) (φ : R →+* k) (ψ : J → D →+* k)
    (hψ : ∀ j c, ψ j (algebraMap R D c) = φ c) (α : D) (inj : Function.Injective fun j => ψ j α) :
    ∃ (B u w : R[X]) (e : R), B.Monic ∧ u * B + w * B.derivative = C e ∧ φ e ≠ 0 ∧ aeval α B = 0 ∧
      ∀ x, ∃ Q : R[X], algebraMap R D e * x = aeval α Q := by
  classical
  have : Nontrivial R := φ.domain_nontrivial
  have sp : ∀ x : D, ∃ c : J → R, ∑ j, c j • b j = x := fun x =>
    (Submodule.mem_span_range_iff_exists_fun R).1 (hb ▸ Submodule.mem_top)
  choose c hc using sp
  have adj : ∀ (M : Matrix J J D) j, M.det * b j = (M.adjugate *ᵥ (M *ᵥ b)) j := fun M j => by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
  let M : Matrix J J R := of fun j => c (α * b j)
  have h0 : aeval α M.charpoly = 0 := by
    have q : (aeval α).toRingHom.mapMatrix M.charmatrix *ᵥ b = 0 := funext fun j => by
      have := hc (α * b j)
      simp only [Algebra.smul_def] at this
      simp [mulVec, dotProduct, charmatrix_apply, diagonal_apply, sub_mul, M, this, apply_ite (aeval α)]
    rw [← mul_one (aeval α _), ← hc 1, Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := adj ((aeval α).toRingHom.mapMatrix M.charmatrix) j
    rw [q, mulVec_zero, ← RingHom.map_det] at this
    rw [mul_smul_comm]
    exact smul_eq_zero_of_right _ this
  have rt : ∀ j, (M.charpoly.map φ).eval (ψ j α) = 0 := fun j => by
    have := congrArg (ψ j) h0
    rw [aeval_def, hom_eval₂, map_zero, show (ψ j).comp (algebraMap R D) = φ from RingHom.ext (hψ j)] at this
    rwa [eval_map]
  have e1 : M.charpoly.map φ = ∏ j, (X - C (ψ j α)) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) (M.charpoly_monic.map φ)
      (Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj) fun j => dvd_iff_isRoot.2 (rt j)) ?_
    rw [M.charpoly_monic.natDegree_map, charpoly_natDegree_eq_dim, natDegree_finset_prod_X_sub_C_eq_card, Finset.card_univ]
  obtain ⟨u, w, e, h1, h2⟩ := et M.charpoly_monic φ (e1 ▸ separable_prod_X_sub_C_iff.2 inj)
  let ε := Fintype.equivFin J
  let N : Matrix J J R := of fun i => c (α ^ (ε i : ℕ))
  have hN : (algebraMap R D).mapMatrix N *ᵥ b = fun i => α ^ (ε i : ℕ) := funext fun i => by
    rw [← hc (α ^ (ε i : ℕ))]; simp [mulVec, dotProduct, N, Algebra.smul_def]
  have h3 : φ N.det ≠ 0 := by
    have : φ.mapMatrix N * (of fun i j => ψ j (b i)) = (vandermonde fun j => ψ (ε.symm j) α)ᵀ.submatrix ε ε := by
      ext i j
      have := congrArg (ψ j) (congrFun hN i)
      simpa [mulVec, dotProduct, hψ, mul_apply] using this
    have q := congrArg det this
    rw [det_mul, det_submatrix_equiv_self, det_transpose, ← RingHom.map_det] at q
    exact left_ne_zero_of_mul (q ▸ det_vandermonde_ne_zero_iff.2 (inj.comp ε.symm.injective))
  refine ⟨_, C N.det * u, C N.det * w, N.det * e, M.charpoly_monic, by rw [C_mul, ← h1]; ring,
    by rw [map_mul]; exact mul_ne_zero h3 h2, h0, fun x => ⟨∑ j, C (e * c x j) * ∑ i, C (N.adjugate j i) * X ^ (ε i : ℕ), ?_⟩⟩
  conv_lhs => rw [← hc x]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := adj ((algebraMap R D).mapMatrix N) j
  rw [hN, ← RingHom.map_det, ← RingHom.map_adjugate] at this
  simp only [map_mul, map_sum, aeval_C, aeval_X_pow, Algebra.smul_def]
  refine Eq.trans ?_ (congrArg _ this)
  ring

theorem prim {r δ : ℕ} (φ : R →+* k) (A : Fin r → R[X]) (m : ∀ a, (A a).Monic ∧ (A a).natDegree = δ) (ρ : Fin δ → k)
    (hρ : ∀ a j, (A a).eval₂ φ (ρ j) = 0) (c : Fin r → R) (inj : Function.Injective fun j : Fin r → Fin δ => ∑ a, φ (c a) * ρ (j a)) :
    ∃ (B u w : R[X]) (e : R) (Q : Fin r → R[X]), B.Monic ∧ u * B + w * B.derivative = C e ∧ φ e ≠ 0 ∧
      ∀ (χ : R →+* ℂ) (t : Fin r → ℂ), (∀ a, (A a).eval₂ χ (t a) = 0) →
        B.eval₂ χ (∑ a, χ (c a) * t a) = 0 ∧ ∀ a, χ e * t a = (Q a).eval₂ χ (∑ a, χ (c a) * t a) := by
  classical
  have : Nontrivial R := φ.domain_nontrivial
  let J : Ideal (MP (Fin r) R) := Ideal.span (Set.range fun a => aeval (MvPolynomial.X a) (A a))
  let x : Fin r → MP (Fin r) R ⧸ J := fun a => Ideal.Quotient.mk J (MvPolynomial.X a)
  have lf : ∀ {F : Type} [Field F] (χ : R →+* F) (t : Fin r → F), (∀ a, (A a).eval₂ χ (t a) = 0) →
      ∃ ψ : MP (Fin r) R ⧸ J →+* F, (∀ c, ψ (algebraMap R _ c) = χ c) ∧ ∀ a, ψ (x a) = t a := fun χ t h => by
    have : J ≤ RingHom.ker (MvPolynomial.eval₂Hom χ t) := Ideal.span_le.2 (by
      rintro _ ⟨a, rfl⟩
      refine (hom_eval₂ _ _ _ _).trans (Eq.trans ?_ (h a))
      congr 1
      · ext; simp
      · simp)
    exact ⟨Ideal.Quotient.lift J _ this, fun c => MvPolynomial.eval₂Hom_C _ _ c, fun a => MvPolynomial.eval₂Hom_X' _ _ a⟩
  have x0 : ∀ a, aeval (x a) (A a) = 0 := fun a =>
    (aeval_algHom_apply (Ideal.Quotient.mkₐ R J) _ _).trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨a, rfl⟩))
  have sp : Submodule.span R (Set.range fun j : Fin r → Fin δ => ∏ a, x a ^ (j a : ℕ)) = ⊤ := by
    refine eq_top_iff.2 fun f _ => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective R J f
    rw [MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ R J), MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine sum_mem fun d _ => ?_
    rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have : ∀ a, x a ^ d a = ∑ i : Fin δ, (X ^ d a %ₘ A a).coeff i • x a ^ (i : ℕ) := fun a => by
      have q : (X ^ d a %ₘ A a).degree < δ := by
        rw [← (m a).2, ← degree_eq_natDegree (m a).1.ne_zero]; exact degree_modByMonic_lt _ (m a).1
      rw [← aeval_X_pow (R := R), ← aeval_modByMonic_eq_self_of_root (x0 a), aeval_def, eval₂_eq_sum,
        ← sum_fin _ (by simp) q]
      simp only [Algebra.smul_def]
    change ∏ a, x a ^ d a ∈ _
    simp only [this]
    rw [Fintype.prod_sum]
    refine sum_mem fun j _ => ?_
    rw [Finset.prod_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  choose ψ h1 h2 using fun j : Fin r → Fin δ => lf φ (fun a => ρ (j a)) fun a => hρ a _
  obtain ⟨B, u, w, e, a1, a2, a3, a4, a5⟩ := gen _ sp φ ψ h1 (∑ a, algebraMap R _ (c a) * x a) (by simpa only [map_sum, map_mul, h1, h2])
  choose Q hQ using a5
  refine ⟨B, u, w, e, fun a => Q (x a), a1, a2, a3, fun χ t h => ?_⟩
  obtain ⟨ω, k1, k2⟩ := lf χ t h
  have : ∀ P, ω (aeval (∑ a, algebraMap R _ (c a) * x a) P) = P.eval₂ χ (∑ a, χ (c a) * t a) := fun P => by
    rw [aeval_def, hom_eval₂, show ω.comp (algebraMap R _) = χ from RingHom.ext k1]
    simp only [map_sum, map_mul, k1, k2]
  exact ⟨by rw [← this, a4, map_zero], fun a => by rw [← this, ← hQ, map_mul, k1, k2]⟩

theorem sep_pow {r δ : ℕ} {ρ : Fin δ → k} (h : Function.Injective ρ) {S : Set k} (hS : S.Infinite) :
    ∃ μ ∈ S, Function.Injective fun j : Fin r → Fin δ => ∑ a : Fin r, μ ^ (a : ℕ) * ρ (j a) := by
  let P : (Fin r → Fin δ) → k[X] := fun j => ∑ a : Fin r, monomial a (ρ (j a))
  have q : ∀ j (a : Fin r), (P j).coeff a = ρ (j a) := fun j a => by
    simp [P, coeff_monomial, Fin.val_inj]
  have f : (⋃ s : {s : (Fin r → Fin δ) × (Fin r → Fin δ) // s.1 ≠ s.2}, {x | IsRoot (P s.1.1 - P s.1.2) x}).Finite :=
    Set.finite_iUnion fun s => finite_setOf_isRoot fun z => s.2 (funext fun a => h (by rw [← q, ← q, sub_eq_zero.1 z]))
  obtain ⟨μ, h1, h2⟩ := (hS.diff f).nonempty
  refine ⟨μ, h1, fun j j' z => by_contra fun n => h2 (Set.mem_iUnion.2 ⟨⟨(j, j'), n⟩, ?_⟩)⟩
  simpa [P, eval_finset_sum, sub_eq_zero, mul_comm] using z

end MumfordTateTateForms.LG.LevelRing.A
