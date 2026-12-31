import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Weil
noncomputable section
namespace ArtinSoluble.L.PatchedFamilies.Tor
open Matrix Module LocalCorrespondence LocalCorrespondence.LF Z.Form.FC
variable {x : LF} {n : ℕ} {V U : WD x n}

theorem exists_diag (N : V.N = 0) (c : ∀ a b, Commute (V.ρ a) (V.ρ b)) :
    ∃ U, V.Iso U ∧ U.N = 0 ∧ (∀ u, (U.ρ u).IsDiag) ∧ V.ρ.ker ≤ U.ρ.ker := by
  have top := End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute (fun u => (V.ρ u).mulVecLin)
    (fun a b _ => (c a b).map toLinAlgEquiv') fun _ => End.iSup_maxGenEigenspace_eq_top _
  simp only [(V.ss _).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at top
  rw [Submodule.iSup_eq_span] at top
  obtain ⟨b, h⟩ : ∃ b : Basis (Fin n) ℂ (Fin n → ℂ), ∀ i, ∃ d : x.W → ℂ, ∀ u, V.ρ u *ᵥ b i = d u • b i := by
    let e := (Basis.ofSpan top.ge).indexEquiv (Pi.basisFun ℂ (Fin n))
    refine ⟨(Basis.ofSpan top.ge).reindex e, fun i => ?_⟩
    obtain ⟨d, h⟩ := Set.mem_iUnion.1 (Basis.ofSpan_subset top.ge ⟨e.symm i, rfl⟩)
    rw [Basis.reindex_apply]
    exact ⟨d, fun u => End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 h u)⟩
  choose d h using h
  obtain ⟨X, eX⟩ : IsUnit (Matrix.of fun a i => b i a) := linearIndependent_cols_iff_isUnit.1 b.linearIndependent
  obtain ⟨ρ, e⟩ : ∃ ρ : x.W →* Matrix (Fin n) (Fin n) ℂ, ∀ u, V.ρ u * X = X * ρ u :=
    ⟨⟨⟨fun u => X⁻¹.1 * (V.ρ u * X), by rw [map_one, one_mul, X.inv_mul]⟩, fun _ _ => by simp only [map_mul, mul_assoc, X.mul_inv_cancel_left]⟩,
      fun _ => (X.mul_inv_cancel_left _).symm⟩
  have le : V.ρ.ker ≤ ρ.ker := fun u (k : _ = _) => X.mul_right_inj.1 (by rw [← e, k]; simp)
  refine ⟨⟨ρ, 0, Subgroup.isOpen_mono le V.smooth, .zero, by simp, fun u => ?_⟩, iso_symm ⟨X, by simp [N], e⟩, rfl, fun u => ?_, le⟩
  · exact (LinearEquiv.isSemisimple_iff _ _ (toLin'OfInv X.inv_mul X.mul_inv)
      ((mulVecLin_mul X.val (ρ u)).symm.trans (e u ▸ mulVecLin_mul (V.ρ u) X.val))).2 (V.ss u)
  · have : ρ u = diagonal (d · u) := X.mul_right_inj.1 (by
      ext a i; rw [← e, mul_diagonal, eX]; exact (congrFun (h i u) a).trans (mul_comm _ _))
    exact show (ρ u).IsDiag from this ▸ isDiag_diagonal _

variable (V) in
def eig (c : {u : x.W // deg u = 0} → ℂ) : Submodule ℂ (Fin n → ℂ) := LinearMap.ker V.N.mulVecLin ⊓ ⨅ u, End.eigenspace (V.ρ u.1).mulVecLin (c u)⁻¹

theorem mem_eig {c y} : y ∈ eig V c ↔ V.N *ᵥ y = 0 ∧ ∀ u, V.ρ u.1 *ᵥ y = (c u)⁻¹ • y := by
  simp only [eig, Submodule.mem_inf, Submodule.mem_iInf, End.mem_eigenspace_iff]; rfl

theorem finrank_le (X : GL (Fin n) ℂ) {c : {u : x.W // deg u = 0} → ℂ} (c0 : ∀ u, c u ≠ 0) (hN : U.N * X.1 = X.1 * V.N)
    (hX : ∀ u, U.ρ u.1 * X.1 = c u • (X.1 * V.ρ u.1)) : finrank ℂ U.inertiaInvariantsKerMonodromy ≤ finrank ℂ (eig V c) := by
  refine (Submodule.finrank_mono fun y h => ?_).trans (Submodule.finrank_map_le X.1.mulVecLin _)
  obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.2 X.isUnit y
  have inj := mulVec_injective_iff_isUnit.2 X.isUnit
  rw [mem_inertiaInvariants_ker_monodromy₂] at h
  refine ⟨y, mem_eig.2 ⟨inj (by simpa [hN] using h.2), fun u => (eq_inv_smul_iff₀ (c0 u)).2 (inj ?_)⟩, rfl⟩
  rw [← h.1 u u.2, mulVec_mulVec, hX, mulVec_smul, smul_mulVec, mulVec_mulVec]

theorem natDegree_le {H : Polynomial ℂ} {Φ c} (h : ∀ t, H.eval t = LinearMap.det (1 - (t * c) • frob U Φ)) : H.natDegree ≤ finrank ℂ U.inertiaInvariantsKerMonodromy := by
  have b := finBasis ℂ U.inertiaInvariantsKerMonodromy
  obtain rfl : H = (c • LinearMap.toMatrix b b (frob U Φ)).charpolyRev := Polynomial.funext fun t => by
    rw [h, ← LinearMap.det_toMatrix b, charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j; by_cases h : i = j <;> simp [h] <;> ring
  rw [← reverse_charpoly]
  exact (Polynomial.reverse_natDegree_le _).trans (by simp)

theorem indep {ι : Type} [Fintype ι] {c : ι → _} (inj : c.Injective) : ∑ i, finrank ℂ (eig V (c i)) ≤ finrank ℂ ↥(⨆ i, eig V (c i)) := by
  classical
  let f : (∀ i, eig V (c i)) →ₗ[ℂ] ↥(⨆ i, eig V (c i)) := ∑ i, Submodule.inclusion (le_iSup (eig V <| c ·) i) ∘ₗ LinearMap.proj i
  refine (finrank_pi_fintype ℂ).ge.trans (LinearMap.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero f).2 fun y z => funext fun i => ?_))
  have key (s : Finset ι) : i ∉ s → ∃ a : ι → ℂ, ∑ j, a j • (y j).1 = 0 ∧ a i ≠ 0 ∧ ∀ j ∈ s, a j = 0 := by
    induction s using Finset.induction with
    | empty => exact fun _ => ⟨1, by simpa [f] using congrArg Subtype.val z⟩
    | insert k s _ ih =>
      rw [Finset.mem_insert, not_or]
      rintro ⟨ne, h⟩
      obtain ⟨a, e, a0, h⟩ := ih h
      obtain ⟨u, ne⟩ := Function.ne_iff.1 (inj.ne ne)
      refine ⟨fun j => a j * ((c j u)⁻¹ - (c k u)⁻¹), .trans ?_ (congr(V.ρ u *ᵥ $e - (c k u)⁻¹ • $e).trans (by simp)),
        by simp [a0, sub_eq_zero, ne], by simp +contextual [h]⟩
      rw [mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Fintype.sum_congr _ _ fun j => by rw [mulVec_smul, (mem_eig.1 (y j).2).2]; module
  obtain ⟨a, e, a0, h⟩ := key {i}ᶜ (by simp)
  rw [Fintype.sum_eq_single i fun j ne => by simp [h j, ne]] at e
  simpa [a0] using e

theorem toral {I : Type} [Fintype I] [Nonempty I] (c : I → x.W →* ℂˣ) {t e : ℕ} (pow : ∀ i u, c i u ^ e = 1)
    (fib : ∀ i (s : Finset I), (∀ j ∈ s, ∀ u, deg u = 0 → c j u = c i u) → s.card ≤ t) (d : t * n ≤ ∑ i, finrank ℂ (eig V fun u => c i u)) :
    ∃ U, V.Iso U ∧ U.N = 0 ∧ (∀ u, (U.ρ u).IsDiag) ∧ ∀ u, deg u = 0 → U.ρ u ^ e = 1 := by
  classical
  let r (i) (u : {u : x.W // deg u = 0}) : ℂ := c i u
  have t0 : 0 < t := ‹Nonempty I›.elim fun i => fib i {i} (by simp)
  have top : ⨆ k : Finset.univ.image r, eig V k.1 = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm (le_trans ?_ (indep Subtype.val_injective)))
    rw [finrank_fin_fun, Finset.sum_coe_sort _ fun k => finrank ℂ (eig V k)]
    refine Nat.le_of_mul_le_mul_left (d.trans ((Finset.sum_comp (fun k => finrank ℂ (eig V k)) r).trans_le ?_)) t0
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (Finset.forall_mem_image.2 fun i _ => Nat.mul_le_mul_right _
      (fib i _ fun j h u z => Units.ext (congrFun (Finset.mem_filter.1 h).2 ⟨u, z⟩)))
  have ext {A B : Matrix (Fin n) (Fin n) ℂ} (h : ∀ i y, V.N *ᵥ y = 0 → (∀ u, deg u = 0 → V.ρ u *ᵥ y = (c i u : ℂ)⁻¹ • y) → A *ᵥ y = B *ᵥ y) : A = B := by
    refine toLin'.injective (LinearMap.eqLocus_eq_top.1 (top_unique (top.ge.trans (iSup_le ?_))))
    rintro ⟨_, k⟩ y m
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 k
    exact h i y (mem_eig.1 m).1 fun u z => (mem_eig.1 m).2 ⟨u, z⟩
  have cen {u} (z : deg u = 0) (w) : Commute (V.ρ u) (V.ρ w) := ext fun i y _ h => by
    rw [← map_mul, show u * w = w * (w ^ (-1 : ℤ) * u * w) by group, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, h u z,
      h _ (by rw [Z.Weil.deg_mul, Z.Weil.deg_mul, Z.Weil.deg_zpow, z]; ring), map_mul, map_mul, _root_.zpow_neg_one, map_inv, inv_mul_cancel_comm]
  obtain ⟨U, i, N, dg, le⟩ := exists_diag (V := V) (ext fun _ _ h _ => by simp [h]) fun a b => by
    obtain ⟨Φ, h⟩ := exists_frob x
    obtain ⟨a, k, z, rfl⟩ := Z.Weil.decomp h a
    rw [map_mul]
    refine (cen z b).mul_left ?_
    obtain ⟨b, l, z, rfl⟩ := Z.Weil.decomp h b
    rw [map_mul]
    exact (cen z _).symm.mul_right ((Commute.zpow_zpow_self Φ k l).map _)
  exact ⟨U, i, N, dg, fun u z => (map_pow ..).symm.trans (le (ext fun i y _ h => by
    rw [h _ (by rw [← _root_.zpow_natCast, Z.Weil.deg_zpow, z, mul_zero]), map_pow, pow]; simp))⟩

end ArtinSoluble.L.PatchedFamilies.Tor
