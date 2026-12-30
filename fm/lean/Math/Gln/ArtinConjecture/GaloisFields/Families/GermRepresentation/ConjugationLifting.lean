import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open Polynomial Module Module.End
noncomputable section
namespace ArtinGaloisProofs.GermInertiaProjector

section trace
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem exists_mul_apply (N : End K V) {μ : K} {v : V} (hv : v ∈ N.maxGenEigenspace μ) {P : K[X]}
    (hP : P.eval μ ≠ 0) : ∃ b : K[X], aeval N (b * P) v = v := by
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace N μ v).1 hv
  obtain ⟨a, b, hab⟩ : IsCoprime ((X - C μ) ^ k) P :=
    ((irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr (by rwa [dvd_iff_isRoot])).pow_left
  refine ⟨b, ?_⟩
  have h1 : aeval N (a * (X - C μ) ^ k) v = 0 := by
    rw [map_mul, Module.End.mul_apply, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, hk,
      map_zero]
  have := congrArg (fun q => aeval N q v) hab
  simp only [map_add, LinearMap.add_apply, h1, zero_add, map_one, Module.End.one_apply] at this
  exact this

theorem aeval_apply_eq_zero (N : End K V) {F G : K[X]} (hFG : N.charpoly = F * G) {μ : K} {v : V}
    (hv : v ∈ N.maxGenEigenspace μ) (hF : F.eval μ ≠ 0) : aeval N G v = 0 := by
  obtain ⟨b, hb⟩ := exists_mul_apply N hv hF
  rw [← hb, ← Module.End.mul_apply, ← map_mul, show G * (b * F) = b * (F * G) by ring, ← hFG, map_mul,
    LinearMap.aeval_self_charpoly, mul_zero, LinearMap.zero_apply]

theorem idem_on (N : End K V) {F G e : K[X]} (hFG : N.charpoly = F * G) (hF : F ∣ e) (hG : G ∣ 1 - e)
    {μ : K} {v : V} (hv : v ∈ N.maxGenEigenspace μ) :
    (F.eval μ ≠ 0 → aeval N e v = v) ∧ (G.eval μ ≠ 0 → aeval N e v = 0) := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := hG
    have h0 := aeval_apply_eq_zero N hFG hv h
    have : aeval N (1 - e) v = 0 := by rw [hw, mul_comm, map_mul, Module.End.mul_apply, h0, map_zero]
    rw [map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at this
    exact this.symm
  · intro h
    obtain ⟨u, hu⟩ := hF
    have h0 := aeval_apply_eq_zero N (hFG.trans (mul_comm F G)) hv h
    rw [hu, mul_comm, map_mul, Module.End.mul_apply, h0, map_zero]

theorem trace_aeval [IsAlgClosed K] (N : End K V) {F G e : K[X]} (hFG : N.charpoly = F * G)
    (hc : IsCoprime F G) (hF : F ∣ e) (hG : G ∣ 1 - e) :
    LinearMap.trace K V (aeval N e) = (G.natDegree : K) := by
  classical
  have hind := independent_maxGenEigenspace N
  have hint : DirectSum.IsInternal N.maxGenEigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind (iSup_maxGenEigenspace_eq_top N)
  have hfin : {μ | N.maxGenEigenspace μ ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  have hcomm : Commute N (aeval N e) := by simpa using (Commute.all X e).map (aeval N)
  have hmaps : ∀ μ, Set.MapsTo (aeval N e) (N.maxGenEigenspace μ) (N.maxGenEigenspace μ) := fun μ _ hv =>
    mapsTo_maxGenEigenspace_of_comm hcomm μ hv
  rw [LinearMap.trace_eq_sum_trace_restrict' hint hfin hmaps]
  have hne : F * G ≠ 0 := hFG ▸ N.charpoly_monic.ne_zero
  have hG0 : G ≠ 0 := right_ne_zero_of_mul hne
  have each : ∀ μ, LinearMap.trace K _ ((aeval N e).restrict (hmaps μ)) = (G.rootMultiplicity μ : K) := by
    intro μ
    by_cases h : F.eval μ = 0
    · have hGμ : G.eval μ ≠ 0 := fun h' => by
        obtain ⟨a, b, hab⟩ := hc
        simpa [h, h'] using congrArg (eval μ) hab
      have : (aeval N e).restrict (hmaps μ) = 0 :=
        LinearMap.ext fun v => Subtype.ext ((idem_on N hFG hF hG v.2).2 hGμ)
      rw [this, map_zero, rootMultiplicity_eq_zero hGμ, Nat.cast_zero]
    · have : (aeval N e).restrict (hmaps μ) = LinearMap.id :=
        LinearMap.ext fun v => Subtype.ext ((idem_on N hFG hF hG v.2).1 h)
      rw [this, LinearMap.trace_id, LinearMap.finrank_maxGenEigenspace_eq, hFG, rootMultiplicity_mul hne,
        rootMultiplicity_eq_zero h, zero_add]
  simp_rw [each]
  have hsub : G.roots.toFinset ⊆ hfin.toFinset := by
    intro μ hμ
    rw [Multiset.mem_toFinset, mem_roots hG0] at hμ
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have h1 : N.charpoly.IsRoot μ := by rw [hFG, IsRoot, eval_mul, hμ.eq_zero, mul_zero]
    have h2 := (hasEigenvalue_iff_isRoot_charpoly N μ).2 h1
    exact fun h3 => (hasEigenvalue_iff.1 h2) (eq_bot_iff.2 (h3 ▸ eigenspace_le_maxGenEigenspace))
  rw [← Finset.sum_subset hsub (fun μ _ hμ => by
    rw [Multiset.mem_toFinset, mem_roots hG0] at hμ
    rw [rootMultiplicity_eq_zero hμ, Nat.cast_zero]), ← Nat.cast_sum]
  congr 1
  simp_rw [← count_roots]
  rw [Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree]

end trace


section field
variable {κ : Type} [Field κ] {n : ℕ}

theorem trace_toLin' (X : Matrix (Fin n) (Fin n) κ) : LinearMap.trace κ _ (Matrix.toLin' X) = X.trace := by
  rw [LinearMap.trace_eq_matrix_trace κ (Pi.basisFun κ (Fin n)), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']

theorem trace_aeval_mat [IsAlgClosed κ] (M : Matrix (Fin n) (Fin n) κ) {F G e : κ[X]} (hFG : M.charpoly = F * G)
    (hc : IsCoprime F G) (hF : F ∣ e) (hG : G ∣ 1 - e) : (aeval M e).trace = (G.natDegree : κ) := by
  have h1 := trace_aeval (Matrix.toLin' M) (by rw [Matrix.charpoly_toLin', hFG]) hc hF hG
  rw [← h1, ← trace_toLin']
  congr 1
  exact (aeval_algHom_apply (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) κ ≃ₐ[κ] _).toAlgHom M e).symm

theorem rank_of_aeval [CharZero κ] (M : Matrix (Fin n) (Fin n) κ) {F G e : κ[X]} (hFG : M.charpoly = F * G)
    (hc : IsCoprime F G) (hF : F ∣ e) (hG : G ∣ 1 - e) (hE : aeval M e * aeval M e = aeval M e) :
    finrank κ (LinearMap.range (Matrix.toLin' (aeval M e))) = G.natDegree := by
  let ι := algebraMap κ (AlgebraicClosure κ)
  let ψ : Matrix (Fin n) (Fin n) κ →+* Matrix (Fin n) (Fin n) (AlgebraicClosure κ) := ι.mapMatrix
  have hcomm : (algebraMap (AlgebraicClosure κ) (Matrix (Fin n) (Fin n) (AlgebraicClosure κ))).comp ι =
      ψ.comp (algebraMap κ (Matrix (Fin n) (Fin n) κ)) := RingHom.ext fun r => by
    ext i j
    simp only [RingHom.comp_apply, ψ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp
  have hmap : ψ (aeval M e) = aeval (M.map ι) (e.map ι) := map_aeval_eq_aeval_map hcomm e M
  have h1 := trace_aeval_mat (M.map ι) (F := F.map ι) (G := G.map ι) (e := e.map ι)
    (by rw [Matrix.charpoly_map, hFG, Polynomial.map_mul]) (hc.map (Polynomial.mapRingHom ι)) (Polynomial.map_dvd ι hF)
    (by simpa using Polynomial.map_dvd ι hG)
  rw [← hmap, natDegree_map] at h1
  have ht : (ψ (aeval M e)).trace = ι (aeval M e).trace := by
    simp [ψ, Matrix.trace, map_sum]
  have h2 : (aeval M e).trace = (G.natDegree : κ) := ι.injective (by rw [← ht, h1, map_natCast])
  have hf : IsIdempotentElem (Matrix.toLin' (aeval M e)) := by
    show Matrix.toLin' (aeval M e) * Matrix.toLin' (aeval M e) = Matrix.toLin' (aeval M e)
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hE]
  have h3 := (LinearMap.IsIdempotentElem.isProj_range _ hf).trace
  rw [trace_toLin', h2] at h3
  exact_mod_cast h3.symm

theorem conj_idem {b : ℕ} (hn : n = 2 * b + 1) (E : Matrix (Fin n) (Fin n) κ) (hE : E * E = E)
    (hr : finrank κ (LinearMap.range (Matrix.toLin' E)) = b) :
    ∃ Z : GL (Fin n) κ, Z.val * E * (Z⁻¹).val =
      Matrix.diagonal fun i : Fin n => if i.val ≤ n / 2 then 0 else 1 := by
  classical
  set f := Matrix.toLin' E with hfdef
  have hf : IsIdempotentElem f := by
    show f * f = f
    rw [Module.End.mul_eq_comp, hfdef, ← Matrix.toLin'_mul, hE]
  have hP := LinearMap.IsIdempotentElem.isProj_range f hf
  have hc : IsCompl (LinearMap.ker f) (LinearMap.range f) := hP.isCompl.symm
  have hk : finrank κ (LinearMap.ker f) = b + 1 := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [Module.finrank_fin_fun, hr] at this; omega
  let bK := Module.finBasisOfFinrankEq κ (LinearMap.ker f) hk
  let bR := Module.finBasisOfFinrankEq κ (LinearMap.range f) hr
  let B0 : Basis (Fin (b + 1) ⊕ Fin b) κ (Fin n → κ) :=
    (bK.prod bR).map (Submodule.prodEquivOfIsCompl _ _ hc)
  let σ : Fin (b + 1) ⊕ Fin b ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let B : Basis (Fin n) κ (Fin n → κ) := B0.reindex σ
  have hB0l : ∀ a, B0 (Sum.inl a) = (bK a : Fin n → κ) := fun a => by
    simp [B0, Submodule.coe_prodEquivOfIsCompl']
  have hB0r : ∀ a, B0 (Sum.inr a) = (bR a : Fin n → κ) := fun a => by
    simp [B0, Submodule.coe_prodEquivOfIsCompl']
  have hfB : ∀ j, f (B j) = (if j.val ≤ n / 2 then (0 : κ) else 1) • B j := by
    intro j
    obtain ⟨s, rfl⟩ := σ.surjective j
    rw [show B (σ s) = B0 s by simp [B]]
    rcases s with a | a
    · have hv : (σ (Sum.inl a)).val = a.val := by simp [σ]
      rw [hv, if_pos (by omega), zero_smul, hB0l]
      exact (bK a).2
    · have hv : (σ (Sum.inr a)).val = b + 1 + a.val := by simp [σ]
      rw [hv, if_neg (by omega), one_smul, hB0r]
      exact hP.map_id _ (bR a).2
  have hD : LinearMap.toMatrix B B f = Matrix.diagonal fun i : Fin n => if i.val ≤ n / 2 then 0 else 1 := by
    ext i j
    rw [LinearMap.toMatrix_apply, hfB, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have key := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b := Pi.basisFun κ (Fin n)) (b' := B)
    (c := Pi.basisFun κ (Fin n)) (c' := B) (f := f)
  rw [LinearMap.toMatrix_eq_toMatrix', hfdef, LinearMap.toMatrix'_toLin', hD] at key
  set P := (Pi.basisFun κ (Fin n)).toMatrix B
  set Q := B.toMatrix (Pi.basisFun κ (Fin n))
  have hQP : Q * P = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  have hPQ : P * Q = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  refine ⟨⟨Q, P, hQP, hPQ⟩, ?_⟩
  show Q * E * P = _
  set D := Matrix.diagonal fun i : Fin n => if i.val ≤ n / 2 then (0 : κ) else 1
  rw [← key, show Q * (P * D * Q) * P = (Q * P) * D * (Q * P) by simp only [Matrix.mul_assoc], hQP,
    Matrix.one_mul, Matrix.mul_one]

end field

section lift
variable {A : Type} [CommRing A] [IsLocalRing A] {n : ℕ}

theorem lift_conj (E D : Matrix (Fin n) (Fin n) A) (Z : GL (Fin n) (IsLocalRing.ResidueField A))
    (hZ : Z.val * E.map (IsLocalRing.residue A) * (Z⁻¹).val = D.map (IsLocalRing.residue A)) :
    ∃ Y : GL (Fin n) A, ∀ i j, (Y.val * E * (Y⁻¹).val) i j - D i j ∈ IsLocalRing.maximalIdeal A := by
  classical
  set r := IsLocalRing.residue A
  have hs : Function.Surjective r := IsLocalRing.residue_surjective
  let Yh : Matrix (Fin n) (Fin n) A := Z.val.map (Function.surjInv hs)
  have hY : Yh.map r = Z.val := by ext i j; simp [Yh, Function.surjInv_eq hs]
  have hdet : IsUnit Yh.det := by
    have h1 : r Yh.det = Z.val.det := by rw [← hY, RingHom.map_det]; rfl
    have h2 : Z.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 Z.isUnit |>.ne_zero
    by_contra h
    exact h2 (by rw [← h1]; exact (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 h))
  let Y : GL (Fin n) A := ⟨Yh, Yh⁻¹, Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet⟩
  have hYi : (Y⁻¹).val.map r = (Z⁻¹).val := by
    have e1 : (Y⁻¹).val.map r * Z.val = 1 := by
      rw [← hY, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul]
      show r.mapMatrix ((Y⁻¹).val * Y.val) = 1
      rw [Units.inv_mul, map_one]
    calc (Y⁻¹).val.map r = (Y⁻¹).val.map r * (Z.val * (Z⁻¹).val) := by rw [Units.mul_inv, mul_one]
      _ = (Z⁻¹).val := by rw [← mul_assoc, e1, one_mul]
  refine ⟨Y, fun i j => ?_⟩
  have hm : (Y.val * E * (Y⁻¹).val).map r = D.map r := by
    rw [← hZ, ← hYi, ← hY]
    simp only [← RingHom.mapMatrix_apply, map_mul]
    rfl
  have := congrFun (congrFun hm i) j
  simp only [Matrix.map_apply] at this
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, this, sub_self]

end lift

end ArtinGaloisProofs.GermInertiaProjector
