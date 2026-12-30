import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LocalCorrespondenceExists
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.Burnside.MatrixAlgebras
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.IrreducibleWeilDeligneParameter
open ArtinSoluble ArtinSoluble.L NumberField Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem res_apply (j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p) (γ : DworkFamily.St.Γ p) (x : DworkFamily.St.Qb) : j (DworkFamily.St.res j γ x) = γ (j x) := by
  letI := j.toAlgebra
  exact AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars ℚ γ) DworkFamily.St.Qb x

theorem norm_inv (γ : PadicHodge.Γ p) (x : PadicHodge.Qp p) : ‖γ x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq p, ← PadicAlgCl.spectralNorm_eq p]
  exact (spectralNorm_eq_of_equiv γ x).symm

theorem norm_pow_sub {a b : PadicHodge.Qp p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) (N : ℕ) : ‖a ^ N - b ^ N‖ < 1 := by
  have : IsUltrametricDist (PadicHodge.Qp p) := inferInstance
  induction N with
  | zero => simp
  | succ N ih =>
    have e : a ^ (N + 1) - b ^ (N + 1) = a ^ N * (a - b) + (a ^ N - b ^ N) * b := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)) h
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hb) ih

theorem norm_int_le (j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p) (z : DworkFamily.St.Zb) : ‖j (z : DworkFamily.St.Qb)‖ ≤ 1 := by
  obtain ⟨f, fm, fz⟩ := z.2
  have hx : f.sum (fun i c => (c : PadicHodge.Qp p) * j (z : DworkFamily.St.Qb) ^ i) = 0 := by
    have := congrArg j fz
    rw [Polynomial.eval₂_eq_sum, map_zero, Polynomial.sum_def, map_sum] at this
    rw [Polynomial.sum_def]
    simp only [map_mul, map_pow, eq_intCast, map_intCast] at this
    exact this
  by_contra hlt
  rw [not_le] at hlt
  set x := j (z : DworkFamily.St.Qb)
  rw [Polynomial.sum_over_range _ (fun i => by simp), Finset.sum_range_succ, fm.coeff_natDegree, Int.cast_one, one_mul] at hx
  have e : ‖x‖ ^ f.natDegree = ‖∑ i ∈ Finset.range f.natDegree, (f.coeff i : PadicHodge.Qp p) * x ^ i‖ := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_right hx, norm_neg]
  rcases Nat.eq_zero_or_pos f.natDegree with d | d
  · simp [d] at e
  have : ‖∑ i ∈ Finset.range f.natDegree, (f.coeff i : PadicHodge.Qp p) * x ^ i‖ ≤ ‖x‖ ^ (f.natDegree - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_intCast_le_one _ _)).trans
      (pow_le_pow_right₀ hlt.le (by have := Finset.mem_range.1 hi; omega))
  exact absurd (e ▸ this) (not_le.2 (pow_lt_pow_right₀ hlt (by omega)))

theorem exists_int_near (j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p) (x : PadicHodge.Qp p) (hx : ‖x‖ ≤ 1) :
    ∃ z : DworkFamily.St.Zb, ‖x - j (z : DworkFamily.St.Qb)‖ < 1 := by
  have hi : IsIntegral ℚ_[p] x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  set m := minpoly ℚ_[p] x
  have mm : m.Monic := minpoly.monic hi
  have hc : ∀ i, ‖m.coeff i‖ ≤ 1 := (spectralValue_le_one_iff mm).1 (by
    rw [← PadicAlgCl.spectralNorm_eq p] at hx; exact hx)
  have hd : ∀ i, ∃ a : ℤ, ‖m.coeff i - a‖ < 1 := fun i => by
    obtain ⟨a, ha⟩ := (PadicInt.denseRange_intCast (p := p)).exists_dist_lt ⟨_, hc i⟩ one_pos
    refine ⟨a, ?_⟩
    change dist (m.coeff i) ((a : ℤ_[p]) : ℚ_[p]) < 1 at ha
    rw [dist_eq_norm] at ha
    simpa using ha
  choose a ha using hd
  let f : ℤ[X] := X ^ m.natDegree + ∑ i ∈ Finset.range m.natDegree, C (a i) * X ^ i
  have fm : f.Monic := by
    refine monic_X_pow_add ((degree_sum_le _ _).trans_lt ?_)
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => (degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi)
  have small : ‖f.eval₂ (Int.castRingHom (PadicHodge.Qp p)) x‖ < 1 := by
    have e : f.eval₂ (Int.castRingHom (PadicHodge.Qp p)) x =
        ∑ i ∈ Finset.range m.natDegree, ((a i : PadicHodge.Qp p) - algebraMap ℚ_[p] (PadicHodge.Qp p) (m.coeff i)) * x ^ i := by
      have e0 : aeval x m = 0 := minpoly.aeval _ _
      rw [mm.as_sum] at e0
      simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at e0
      simp only [f, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, sub_mul, Finset.sum_sub_distrib]
      rw [eq_neg_of_add_eq_zero_left e0]
      simp [neg_add_eq_sub]
    rw [e]
    obtain ⟨i, hi, le⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.range m.natDegree)
      (fun i => ((a i : PadicHodge.Qp p) - algebraMap ℚ_[p] (PadicHodge.Qp p) (m.coeff i)) * x ^ i)
    refine le.trans_lt ?_
    rw [norm_mul, norm_pow]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)) ?_
    rw [← map_intCast (algebraMap ℚ_[p] (PadicHodge.Qp p)), ← map_sub, PadicAlgCl.norm_extends, norm_sub_rev]
    exact ha i
  have split := (IsAlgClosed.splits (f.map (Int.castRingHom DworkFamily.St.Qb))).eq_prod_roots_of_monic (fm.map _)
  have e : f.eval₂ (Int.castRingHom (PadicHodge.Qp p)) x = ((f.map (Int.castRingHom DworkFamily.St.Qb)).roots.map fun z => x - j z).prod := by
    rw [show Int.castRingHom (PadicHodge.Qp p) = j.comp (Int.castRingHom DworkFamily.St.Qb) from (RingHom.ext_int _ _), ← Polynomial.eval₂_map, split,
      eval₂_multiset_prod, Multiset.map_map, ← split]
    simp
  by_contra none
  simp only [not_exists, not_lt] at none
  refine absurd small (not_lt.2 (e ▸ ?_))
  have far : ∀ z ∈ (f.map (Int.castRingHom DworkFamily.St.Qb)).roots, 1 ≤ ‖x - j z‖ := fun z hz => none ⟨z, f, fm, by
    have h2 := (mem_roots'.1 hz).2
    rwa [IsRoot, eval_map, ← algebraMap_int_eq] at h2⟩
  generalize (f.map (Int.castRingHom DworkFamily.St.Qb)).roots = s at far
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (far z (Multiset.mem_cons_self z s)) (ih fun y hy => far y (Multiset.mem_cons_of_mem hy))

theorem deg_of_isDeg {j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p} {P : Ideal DworkFamily.St.Zb} [P.IsMaximal] (hj : DworkFamily.St.Ind j P)
    (hp : (p : DworkFamily.St.Zb) ∈ P) (k : DworkFamily.St.Fld) [NumberField k] {γ : DworkFamily.St.Γ p} {n : ℤ}
    (h : WeilDeligneTheory.IsDeg k P (DworkFamily.St.res j γ) n) : ∃ a b : ℕ, PadicHodge.Deg γ a b := by
  obtain ⟨-, a, b, -, h⟩ := h
  obtain ⟨f, hf⟩ : ∃ f, GaloisComparison.qq k P = p ^ f := by
    have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Nat.finite_of_card_ne_zero (by
      exact (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ k P)).ne')
    have := Fintype.ofFinite (𝓞 k ⧸ P.under (𝓞 k))
    have : (P.under (𝓞 k)).IsPrime := inferInstance
    have : IsDomain (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.Quotient.isDomain _
    have hF : IsField (𝓞 k ⧸ P.under (𝓞 k)) := Finite.isField_of_domain _
    letI := hF.toField
    have : CharP (𝓞 k ⧸ P.under (𝓞 k)) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
      rw [← map_natCast (Ideal.Quotient.mk (P.under (𝓞 k))), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap, map_natCast]
      exact hp)
    obtain ⟨f, -, e⟩ := FiniteField.card (𝓞 k ⧸ P.under (𝓞 k)) p
    exact ⟨f, by rw [GaloisComparison.qq, Nat.card_eq_fintype_card, e]⟩
  refine ⟨f * a, f * b, fun x hx => ?_⟩
  rw [pow_mul, pow_mul, ← hf]
  obtain ⟨z, hz⟩ := exists_int_near j x hx
  have h1 := (hj _).1 (h z)
  have h2 : ‖γ (j (z : DworkFamily.St.Qb)) ^ GaloisComparison.qq k P ^ b - j (z : DworkFamily.St.Qb) ^ GaloisComparison.qq k P ^ a‖ < 1 := by
    rw [← res_apply]
    simp only [map_sub, map_pow] at h1
    exact h1
  have zi := norm_int_le j z
  have h3 : ‖γ x ^ GaloisComparison.qq k P ^ b - γ (j (z : DworkFamily.St.Qb)) ^ GaloisComparison.qq k P ^ b‖ < 1 :=
    norm_pow_sub (by rwa [norm_inv]) (by rwa [norm_inv]) (by rwa [← map_sub, norm_inv]) _
  have h4 : ‖j (z : DworkFamily.St.Qb) ^ GaloisComparison.qq k P ^ a - x ^ GaloisComparison.qq k P ^ a‖ < 1 :=
    norm_pow_sub zi hx (by rwa [norm_sub_rev]) _
  have : IsUltrametricDist (PadicHodge.Qp p) := inferInstance
  calc ‖γ x ^ GaloisComparison.qq k P ^ b - x ^ GaloisComparison.qq k P ^ a‖
      = ‖(γ x ^ GaloisComparison.qq k P ^ b - γ (j (z : DworkFamily.St.Qb)) ^ GaloisComparison.qq k P ^ b) +
          ((γ (j (z : DworkFamily.St.Qb)) ^ GaloisComparison.qq k P ^ b - j (z : DworkFamily.St.Qb) ^ GaloisComparison.qq k P ^ a) +
            (j (z : DworkFamily.St.Qb) ^ GaloisComparison.qq k P ^ a - x ^ GaloisComparison.qq k P ^ a))‖ := by congr 1; ring
    _ < 1 := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
        (max_lt h3 (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h2 h4)))

theorem nil_eq_zero {x : LocalCorrespondence.LF} {n : ℕ} {V : LocalCorrespondence.WD x n} (hV : V.Irr) {M : LocalCorrespondence.Mat n} (hM : IsNilpotent M)
    (c : x.W → ℂ) (hc : ∀ w, c w ≠ 0) (h : ∀ w, V.ρ w * M = c w • (M * V.ρ w)) : M = 0 := by
  let S : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (Matrix.mulVecLin M)
  have stab : ∀ (w : x.W), ∀ a ∈ S, Matrix.mulVec (V.ρ w) a ∈ S := by
    intro w a ha
    simp only [S, LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha ⊢
    have e := congrArg (fun A : LocalCorrespondence.Mat n => A.mulVec a) (h w)
    simp only [← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero, Matrix.smul_mulVec] at e
    exact (smul_eq_zero.1 e.symm).resolve_left (hc w)
  rcases hV.2 S stab with e | e
  · obtain ⟨m, hm⟩ := hM
    have inj : Function.Injective M.mulVec := by
      simpa [S, LinearMap.ker_eq_bot, Matrix.coe_mulVecLin] using e
    have u := Matrix.mulVec_injective_iff_isUnit.1 inj
    have : Nonempty (Fin n) := ⟨⟨0, hV.1⟩⟩
    exact absurd (hm ▸ u.pow m) not_isUnit_zero
  · refine Matrix.ext_iff_mulVec.2 fun a => ?_
    have : a ∈ S := e ▸ Submodule.mem_top
    simpa [S] using this

theorem span_eq_top {x : LocalCorrespondence.LF} {n : ℕ} {V : LocalCorrespondence.WD x n} (hV : V.Irr) :
    Submodule.span ℂ (Set.range fun w => V.ρ w) = ⊤ := by
  have hA := ArtinAllFieldsLemmas.BurnsideMatrixAlgebra.burnside_mat (Set.range fun w => V.ρ w)
    fun S hS => hV.2 S fun w => hS _ ⟨w, rfl⟩
  have hc : (Submonoid.closure (Set.range fun w => V.ρ w) : Set (LocalCorrespondence.Mat n)) = Set.range fun w => V.ρ w := by
    rw [show (Set.range fun w => V.ρ w) = (MonoidHom.mrange V.ρ : Set (LocalCorrespondence.Mat n)) from rfl, Submonoid.closure_eq]
  rw [← hc, ← Algebra.adjoin_eq_span, hA, Algebra.top_toSubmodule]

theorem wd_irr (k : DworkFamily.St.Fld) [NumberField k] {n : ℕ} (ι : DworkFamily.St.Ql p ≃+* ℂ) (ρ : DworkFamily.St.Rep p n)
    (j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p) (P : Ideal DworkFamily.St.Zb) [hP : P.IsMaximal] (hp : (p : DworkFamily.St.Zb) ∈ P) (hj : DworkFamily.St.Ind j P)
    (v : RamanujanSelberg.Pl k) (hv : v.asIdeal = P.under (𝓞 k)) (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (hV : V.Irr)
    (h : ∀ i : DworkFamily.St.Qb →+* (LocalCorrespondence.lf v).Kb, RegularReciprocity.St.Over v i → RegularReciprocity.St.IsWeilDeligneAtP True ι ρ i V 0) :
    ∃ rW, PadicHodge.IsWeilDeligneRepOf (DworkFamily.St.localGaloisSubgroup j k P) (DworkFamily.St.pullbackToLocalGalois j ρ) rW 0 ∧ ArtinAllFieldsProofs.EligibleFormCount.IsWeilDeligneIrreducible (DworkFamily.St.localGaloisSubgroup j k P) rW := by
  let pt : WeilDeligneTheory.Pt := ⟨k, inferInstance, v, P, hP, hv.symm⟩
  obtain ⟨⟨_, _, _, i, alg, ind, θ, img, deg, q, _⟩, e₁, e₂⟩ :=
    LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf v) pt (RegularReciprocity.WeilDeligneComparison₂.adicCompletionEquivOfEq rfl) (RegularReciprocity.WeilDeligneComparison₂.transport_of_place_eq rfl)
  dsimp only at e₁
  subst e₁
  dsimp only at e₂
  subst e₂
  have hi : RegularReciprocity.St.Over v i := fun y => (alg y).trans (congrArg _ (RegularReciprocity.WeilDeligneComparison₂.cEq_alg rfl _))
  obtain ⟨r, N, wd, -, full⟩ := h i hi j P ⟨hj, ind⟩
  obtain ⟨u, X, hu, comm, -, hN, hr⟩ := full trivial
  have nz : ∀ w : (LocalCorrespondence.lf v).W, LocalCorrespondence.LF.nrm 1 w ≠ 0 := by
    intro w
    refine Complex.cpow_ne_zero_iff.2 (Or.inl (Nat.cast_ne_zero.2 ?_))
    rw [← q]
    exact (WeilDeligneTheory.weil.phi pt).2.2.1.ne_bot
  have N0 : V.N = 0 := nil_eq_zero hV V.nil _ nz V.rel
  have u1 : u = 1 := by
    refine Units.ext (sub_eq_zero.1 (nil_eq_zero hV hu (fun _ => 1) (fun _ => one_ne_zero) fun w => ?_))
    rw [one_smul]; exact ((Commute.sub_left (comm w) (Commute.one_left _)).symm).eq
  have Nr : N = 0 := by
    rw [N0, mul_zero, Units.mul_left_eq_zero] at hN
    exact Matrix.map_injective ι.injective (by simpa using hN)
  subst Nr
  refine ⟨r, wd, ?_⟩
  let T : Submodule (PadicHodge.Qp p) (Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) :=
    Submodule.span _ {M | ∃ γ ∈ DworkFamily.St.localGaloisSubgroup j k P, ∃ a b : ℕ, PadicHodge.Deg γ a b ∧ r γ = M}
  let ψ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) (PadicHodge.Qp p) :=
    fun A => ((X : Matrix (Fin n) (Fin n) ℂ) * A * (↑X⁻¹ : Matrix (Fin n) (Fin n) ℂ)).map ι.symm
  have all : ∀ A, ψ A ∈ T := by
    intro A
    have hA : A ∈ Submodule.span ℂ (Set.range fun w => V.ρ w) := span_eq_top hV ▸ Submodule.mem_top
    induction hA using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨w, rfl⟩ := hB
      have hW : (θ w : DworkFamily.St.AbsGaloisRat) ∈ AutomorphyLiftingStatement.loc k P := WeilDeligneTheory.weilGroup_le_loc (θ w).2
      obtain ⟨γ, hγ⟩ : (θ w : DworkFamily.St.AbsGaloisRat) ∈ (PadicHodge.res j).range :=
        ((PadicHodge.trans p).range P j hj).symm ▸ hW.1
      have mem : γ ∈ DworkFamily.St.localGaloisSubgroup j k P := by
        show DworkFamily.St.res j γ ∈ DworkFamily.St.DecompositionGroupAt P ⊓ DworkFamily.St.Gal k
        exact (show DworkFamily.St.res j γ = θ w from hγ) ▸ hW
      have im : RegularReciprocity.St.IsWeilGroupImage i w (DworkFamily.St.res j γ) := fun z => by
        rw [show DworkFamily.St.res j γ = θ w from hγ]; exact img w z
      obtain ⟨a, b, hd⟩ : ∃ a b : ℕ, PadicHodge.Deg γ a b := by
        obtain ⟨m, hm⟩ := WeilDeligneTheory.mem_weilGroup_iff_exists_isDeg.1 (θ w).2
        exact deg_of_isDeg hj hp k ((show DworkFamily.St.res j γ = θ w from hγ).symm ▸ hm)
      refine Submodule.subset_span ⟨γ, mem, a, b, hd, ?_⟩
      have e := hr γ mem w im
      simp only [u1, one_zpow, Units.val_one, mul_one, LocalCorrespondence.LF.nrm, mul_zero, Complex.cpow_zero, one_smul] at e
      have : (r γ).map ι = (X : Matrix (Fin n) (Fin n) ℂ) * V.ρ w * (↑X⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
        rw [← e, Units.mul_inv_cancel_right]
      simp only [ψ, ← this]
      ext a b; simp
    | zero => simp [ψ]
    | add B C _ _ hB hC =>
      have : ψ (B + C) = ψ B + ψ C := by
        simp only [ψ, mul_add, add_mul]; exact Matrix.map_add _ (map_add _) _ _
      exact this ▸ T.add_mem hB hC
    | smul c B _ hB =>
      have : ψ (c • B) = ι.symm c • ψ B := by
        simp only [ψ, Matrix.mul_smul, Matrix.smul_mul]; exact Matrix.map_smul' _ _ _ (map_mul _)
      exact this ▸ T.smul_mem _ hB
  refine Submodule.eq_top_iff'.2 fun M => ?_
  have : ψ ((↑X⁻¹ : Matrix (Fin n) (Fin n) ℂ) * M.map ι * X) = M := by
    simp only [ψ, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
    ext a b; simp
  exact this ▸ all _

end ArtinAllFieldsProofs.IrreducibleWeilDeligneParameter
