import Mathlib
namespace ArtinSoluble.R.Nine
open Polynomial Module

variable {κ V : Type} [Field κ] [IsAlgClosed κ] [AddCommGroup V] [Module κ V] [FiniteDimensional κ V]

def RootsIn (φ T : End κ V) (h : κ[X]) : Prop :=
  ∀ α, h.rootMultiplicity α ≤ finrank κ ↥(LinearMap.ker T ⊓ φ.maxGenEigenspace α)

theorem RootsIn.dvd {φ T : End κ V} {h : κ[X]} (H : RootsIn φ T h) (h0 : h ≠ 0) : h ∣ φ.charpoly := by
  classical
  rw [IsAlgClosed.dvd_iff_roots_le_roots h0 φ.charpoly_monic.ne_zero, Multiset.le_iff_count]
  intro α
  rw [count_roots, count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]
  exact (H α).trans (Submodule.finrank_mono inf_le_right)

theorem charpoly_eq_of_rootsIn {φ T₁ T₂ : End κ V} {h₁ h₂ : κ[X]} (H₁ : RootsIn φ T₁ h₁)
    (H₂ : RootsIn φ T₂ h₂) (m₁ : h₁.Monic) (m₂ : h₂.Monic) (hc : IsCoprime h₁ h₂)
    (hd : h₁.natDegree + h₂.natDegree = finrank κ V) : φ.charpoly = h₁ * h₂ :=
  eq_of_monic_of_dvd_of_natDegree_le (m₁.mul m₂) φ.charpoly_monic
    (hc.mul_dvd (H₁.dvd m₁.ne_zero) (H₂.dvd m₂.ne_zero))
    (by rw [m₁.natDegree_mul m₂, hd, LinearMap.charpoly_natDegree])

theorem RootsIn.mul_aeval {φ T : End κ V} {h₁ h₂ : κ[X]} (H : RootsIn φ T h₁) (hc : IsCoprime h₁ h₂)
    (hφ : φ.charpoly = h₁ * h₂) : T * aeval φ h₂ = 0 := by
  rw [← LinearMap.ker_eq_top, eq_top_iff, ← End.iSup_maxGenEigenspace_eq_top φ, iSup_le_iff]
  intro α v hv
  have hv2 : aeval φ h₂ v ∈ φ.maxGenEigenspace α :=
    End.mapsTo_maxGenEigenspace_of_comm (by simpa using (Commute.all X h₂).map (aeval φ)) α hv
  rw [LinearMap.mem_ker, End.mul_apply]
  by_cases hα : h₁.IsRoot α
  · have h2 : ¬ h₂.IsRoot α := fun h2 => by
      obtain ⟨a, b, hab⟩ := hc
      simpa [hα.eq_zero, h2.eq_zero] using congrArg (eval α) hab
    have : LinearMap.ker T ⊓ φ.maxGenEigenspace α = φ.maxGenEigenspace α := by
      refine Submodule.eq_of_le_of_finrank_le inf_le_right ?_
      rw [LinearMap.finrank_maxGenEigenspace_eq, hφ, rootMultiplicity_mul (hφ ▸ φ.charpoly_monic.ne_zero),
        rootMultiplicity_eq_zero h2]
      exact H α
    exact (this.ge hv2).1
  · obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).mp hv2
    obtain ⟨a, b, hab⟩ : IsCoprime ((X - C α) ^ k) h₁ :=
      ((irreducible_X_sub_C α).coprime_iff_not_dvd.mpr (by rwa [dvd_iff_isRoot])).pow_left
    have h1 : aeval φ h₁ (aeval φ h₂ v) = 0 := by
      rw [← End.mul_apply, ← map_mul, ← hφ, LinearMap.aeval_self_charpoly]; rfl
    have := congrArg (fun q => aeval φ q (aeval φ h₂ v)) hab
    simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      LinearMap.add_apply, End.mul_apply, hk, h1, map_zero, map_one, End.one_apply, add_zero] at this
    rw [← this, map_zero]

omit [IsAlgClosed κ] [FiniteDimensional κ V] in
theorem exists_mul_mul_self (T : End κ V) : ∃ S : End κ V, T * S * T = T := by
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨S, hS⟩ := s.exists_extend
  refine ⟨S, LinearMap.ext fun v => ?_⟩
  have h1 := LinearMap.congr_fun hS ⟨T v, v, rfl⟩
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hs ⟨T v, v, rfl⟩)
  exact (congrArg T h1).trans h2

omit [IsAlgClosed κ] in
theorem rootsIn_of_dvd {φ T : End κ V} (hc : Commute T φ) {h : κ[X]}
    (H : ∀ α (A : End κ V), (X - C α) ^ h.rootMultiplicity α ∣ (φ + A * T).charpoly) : RootsIn φ T h := by
  intro α
  obtain ⟨S, hS⟩ := exists_mul_mul_self T
  refine ((le_rootMultiplicity_iff (LinearMap.charpoly_monic _).ne_zero).mpr (H α ((1 - (φ - α • 1)) * S))).trans ?_
  rw [← LinearMap.finrank_maxGenEigenspace_eq]
  refine Submodule.finrank_mono fun v hv => ?_
  rw [Submodule.mem_inf, LinearMap.mem_ker]
  rw [End.mem_maxGenEigenspace] at hv ⊢
  have hc' : Commute T (1 - (φ - α • 1)) :=
    (Commute.one_right _).sub_right (hc.sub_right ((Commute.one_right _).smul_right _))
  have hc2 : Commute T (φ - α • 1) := hc.sub_right ((Commute.one_right _).smul_right _)
  rw [add_sub_right_comm] at hv
  generalize φ - α • 1 = ψ at *
  have hT : T * (ψ + (1 - ψ) * S * T) = T := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, hc'.eq, mul_assoc _ T, mul_assoc, hS, hc2.eq]; noncomm_ring
  obtain ⟨k, hk⟩ := hv
  suffices T v = 0 ∧ (ψ ^ k) v = 0 from ⟨this.1, k, this.2⟩
  induction k generalizing v with
  | zero => simp at hk; simp [hk]
  | succ k ih =>
    rw [pow_succ, End.mul_apply] at hk
    obtain ⟨h1, h2⟩ := ih _ hk
    rw [← End.mul_apply, hT] at h1
    exact ⟨h1, by simpa [h1, pow_succ] using h2⟩

theorem blocks {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (ι : R →+* κ) (hι : Function.Injective ι)
    {φ T₁ T₂ : Matrix n n R} {h₁ h₂ : R[X]} (c₁ : Commute T₁ φ) (c₂ : Commute T₂ φ)
    (m₁ : h₁.Monic) (m₂ : h₂.Monic) (hc : IsCoprime (h₁.map ι) (h₂.map ι))
    (hd : h₁.natDegree + h₂.natDegree = Fintype.card n)
    (H₁ : ∀ α (A : Matrix n n κ), (X - C α) ^ (h₁.map ι).rootMultiplicity α ∣ (φ.map ι + A * T₁.map ι).charpoly)
    (H₂ : ∀ α (A : Matrix n n κ), (X - C α) ^ (h₂.map ι).rootMultiplicity α ∣ (φ.map ι + A * T₂.map ι).charpoly) :
    φ.charpoly = h₁ * h₂ ∧ T₁ * aeval φ h₂ = 0 ∧ T₂ * aeval φ h₁ = 0 := by
  let e : Matrix n n κ ≃ₐ[κ] End κ (n → κ) := Matrix.toLinAlgEquiv'
  have he : ∀ M, (e M).charpoly = M.charpoly := fun M => Matrix.charpoly_toLin' M
  let j : Matrix n n R →+* End κ (n → κ) := e.toRingEquiv.toRingHom.comp ι.mapMatrix
  have hj : Function.Injective j := e.injective.comp (Matrix.map_injective hι)
  have key : ∀ (T : Matrix n n R) (h : κ[X]), Commute T φ →
      (∀ α (A : Matrix n n κ), (X - C α) ^ h.rootMultiplicity α ∣ (φ.map ι + A * T.map ι).charpoly) →
      RootsIn (j φ) (j T) h := by
    intro T h c H
    refine rootsIn_of_dvd (c.map j) fun α A => ?_
    have := H α (e.symm A)
    rwa [← he, map_add, map_mul, e.apply_symm_apply] at this
  have r₁ := key _ _ c₁ H₁
  have r₂ := key _ _ c₂ H₂
  have hφ := charpoly_eq_of_rootsIn r₁ r₂ (m₁.map ι) (m₂.map ι) hc (by simp [m₁.natDegree_map, m₂.natDegree_map, hd])
  have hae : ∀ h : R[X], j (aeval φ h) = aeval (j φ) (h.map ι) := fun h =>
    map_aeval_eq_aeval_map (RingHom.ext fun r => by
      change algebraMap κ _ (ι r) = e _
      rw [← e.commutes]; congr 1; ext i k; simp [Matrix.algebraMap_matrix_apply, apply_ite ι]) h φ
  refine ⟨Polynomial.map_injective ι hι ?_, hj ?_, hj ?_⟩
  · rw [Polynomial.map_mul, ← hφ, ← Matrix.charpoly_map, ← he]; rfl
  · rw [map_mul, hae, map_zero]; exact r₁.mul_aeval hc hφ
  · rw [map_mul, hae, map_zero]; exact r₂.mul_aeval hc.symm (hφ.trans (mul_comm _ _))

end ArtinSoluble.R.Nine
