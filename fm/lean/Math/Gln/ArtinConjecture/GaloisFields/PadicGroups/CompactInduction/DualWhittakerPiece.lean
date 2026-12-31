import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SupportClass
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.InducedSpace
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DualInductionDeterminantParts
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem q_one (x : LocalCorrespondence.LF) : 1 < (x.q : ℝ) := SymplecticTransfer.one_lt_residueCard₇ (v := x.v)

theorem q_ne (x : LocalCorrespondence.LF) : (x.q : ℝ) ≠ 0 := (lt_trans one_pos (q_one x)).ne'

theorem exists_norm_eq_q_zpow {a : x.K} (h : a ≠ 0) : ∃ k : ℤ, ‖a‖ = (x.q : ℝ) ^ k := SymplecticTransfer.exists_norm_zpow h

theorem det_ne (g : x.G n) : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

theorem centerCompact_cls {k : x.G n} (hk : k ∈ CenterMulIntegralPoints x n) : ∃ j : ℤ, ‖k.val.det‖ = (x.q : ℝ) ^ ((n : ℤ) * j) := by
  obtain ⟨z, k₀, hk₀, rfl⟩ := hk
  obtain ⟨j, hj⟩ := exists_norm_eq_q_zpow z.ne_zero
  refine ⟨j, ?_⟩
  rw [Units.val_mul, scalarMatrix_val_eq_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow,
    hk₀.1.2, mul_one, hj, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]

theorem cls_mul {i : ℤ} {k g : x.G n} (hk : k ∈ CenterMulIntegralPoints x n) (hg : InCls i g) : InCls i (k * g) := by
  obtain ⟨a, ha⟩ := centerCompact_cls hk
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, ?_⟩
  rw [Units.val_mul, Matrix.det_mul, norm_mul, ha, hb, ← zpow_add₀ (q_ne x)]
  congr 1
  ring

theorem cls_left {i : ℤ} {k g : x.G n} (hk : k ∈ CenterMulIntegralPoints x n) : InCls i (k * g) ↔ InCls i g := by
  refine ⟨fun h => ?_, cls_mul hk⟩
  simpa using cls_mul (centreCompact_inv_mem hk) h

theorem cls_norm {i : ℤ} {g h : x.G n} (he : ‖g.val.det‖ = ‖h.val.det‖) : InCls i g ↔ InCls i h := by
  unfold InCls
  rw [he]

theorem cls_right {i : ℤ} {k g : x.G n} (hk : k ∈ CenterMulIntegralPoints x n) : InCls i (g * k) ↔ InCls i g :=
  (cls_norm (by rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm])).trans (cls_left hk)

theorem cls_ex (hn : 1 ≤ n) (g : x.G n) :
    ∃ i : Fin n, InCls (i : ℤ) g ∧ ∀ i' : Fin n, InCls (i' : ℤ) g → i' = i := by
  obtain ⟨m, hm⟩ := exists_norm_eq_q_zpow (det_ne g)
  have h0 : (0 : ℤ) < n := by exact_mod_cast hn
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = m % (n : ℤ) := ⟨(m % (n : ℤ)).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')⟩
  have hlt : r < n := by exact_mod_cast hr ▸ Int.emod_lt_of_pos m h0
  refine ⟨⟨r, hlt⟩, ⟨m / n, ?_⟩, ?_⟩
  · rw [hm]
    congr 1
    show m = (r : ℤ) + n * (m / n)
    rw [hr, Int.emod_add_mul_ediv]
  · rintro i' ⟨j, hj⟩
    have he : m = (i' : ℤ) + n * j := zpow_right_injective₀ (lt_trans one_pos (q_one x)) (q_one x).ne' (hm.symm.trans hj)
    refine Fin.ext ?_
    have h1 : (r : ℤ) = (i' : ℤ) := by
      rw [hr, he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i'.2)]
    exact_mod_cast h1.symm

def cut {V : Type} [Zero V] (i : ℤ) (f : x.G n → V) : x.G n → V := fun g => if InCls i g then f g else 0

theorem cut_mem (L : Lam x n) (i : ℤ) {f : x.G n → Module.Dual ℂ L.V} (hf : f ∈ cIndDSet L) :
    cut i f ∈ cIndDSet L := by
  obtain ⟨h1, ⟨C, hC⟩, ϖ, m, hϖ, hinv⟩ := hf
  refine ⟨fun k hk g => ?_, ⟨C, fun g hg => hC g fun h0 => hg (by simp [cut, h0])⟩, ϖ, m + 1, hϖ, fun X h g hX => ?_⟩
  · unfold cut
    by_cases hg : InCls i g
    · rw [if_pos hg, if_pos ((cls_left hk).2 hg), h1 k hk g]
    · rw [if_neg hg, if_neg (fun h => hg ((cls_left hk).1 h)), LinearMap.zero_comp]
  · unfold cut
    rw [hinv _ h g (inKm_pow_smul_of_le hϖ (by omega : m ≤ m + 1) hX)]
    by_cases hg : InCls i g
    · rw [if_pos hg, if_pos ((cls_right (mem_ZK_of_inKm hϖ (by omega) hX)).2 hg)]
    · rw [if_neg hg, if_neg (fun h' => hg ((cls_right (mem_ZK_of_inKm hϖ (by omega) hX)).1 h'))]

theorem main (hU : WhittakerFunctionalUnique) : DualWhittakerSupportClassShift := by
  intro x ψ n e ϖ ψ₀ β L σ T Λ hn _ _ _ _ _ hψc hψ hinj hrange hT hΛ
  by_cases hΛ0 : Λ = 0
  · exact ⟨0, fun i a g _ h => absurd (by rw [hΛ0]; rfl) h⟩
  have hmem : ∀ (i : ℤ) (a : σ.V), ∃ b, T b = cut i (T a) := fun i a => by
    have : cut i (T a) ∈ Set.range T := hrange ▸ cut_mem L i (hrange ▸ Set.mem_range_self a)
    exact this
  choose P hP using hmem
  let Pl : ℤ → σ.V →ₗ[ℂ] σ.V := fun i =>
    { toFun := P i
      map_add' := fun a b => hinj (funext fun g => by
        simp only [map_add, hP, Pi.add_apply, cut]
        split_ifs <;> simp)
      map_smul' := fun r a => hinj (funext fun g => by
        simp only [map_smul, hP, Pi.smul_apply, cut, RingHom.id_apply]
        split_ifs <;> simp) }
  have hwh : ∀ i, IsWhittakerFunctional ψ σ (Λ.comp (Pl i)) := by
    intro i u hu hu1 b
    have hd : u.val.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hu]
      exact Finset.prod_eq_one fun k _ => hu1 k
    have hc : P i (σ.π u b) = σ.π u (P i b) := hinj (funext fun g => by
      have : InCls i (g * u) ↔ InCls i g := cls_norm (by rw [Units.val_mul, Matrix.det_mul, hd, mul_one])
      rw [hT, hP, hP]
      simp only [cut, hT, this])
    show Λ (P i (σ.π u b)) = _ * Λ (P i b)
    rw [hc]
    exact hΛ u hu hu1 (P i b)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, Λ.comp (Pl (i₀ : ℤ)) ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hΛ0 (LinearMap.ext fun a => ?_)
    have hs : ∑ i : Fin n, P (i : ℤ) a = a := hinj (funext fun g => by
      obtain ⟨j, hj, hu⟩ := cls_ex hn g
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
      · rw [hP, cut, if_pos hj]
      · intro i _ hij
        rw [hP, cut, if_neg (fun h => hij (hu i h))]
      · exact fun h => absurd (Finset.mem_univ j) h)
    rw [← hs, map_sum]
    exact Finset.sum_eq_zero fun i _ => LinearMap.congr_fun (hall i) a
  obtain ⟨c, hc⟩ := hU x ψ hψc hψ n σ Λ (Λ.comp (Pl (i₀ : ℤ))) hΛ (hwh _) hΛ0
  refine ⟨(i₀ : ℤ), fun i a g ha hne => ?_⟩
  have hc0 : c ≠ 0 := fun h => hi₀ (by rw [hc, h, zero_smul])
  have hz : P (i₀ : ℤ) (σ.π g a) ≠ 0 := fun h => mul_ne_zero hc0 hne (by
    have := LinearMap.congr_fun hc (σ.π g a)
    simpa [Pl, h] using this.symm)
  obtain ⟨h, hh⟩ : ∃ h, T (P (i₀ : ℤ) (σ.π g a)) h ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz (hinj ((funext hall).trans (map_zero T).symm))
  rw [hP, cut] at hh
  split_ifs at hh with hcl
  · rw [hT] at hh
    obtain ⟨j, hj⟩ := ha _ hh
    obtain ⟨j', hj'⟩ := hcl
    refine ⟨j - j', ?_⟩
    rw [Units.val_mul, Matrix.det_mul, norm_mul, hj'] at hj
    refine mul_left_cancel₀ (zpow_ne_zero ((i₀ : ℤ) + n * j') (q_ne x)) ?_
    rw [hj, ← zpow_add₀ (q_ne x)]
    congr 1
    ring
  · exact (hh rfl).elim

end ArtinGaloisProofs.DualInductionDeterminantParts

open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.DualInductionDeterminantParts in
theorem ArtinGalois.EllipticWhittakerLocal.dualSupportClassShiftOfUniqueness_holds : ArtinGalois.EllipticWhittakerLocal.DualSupportClassShiftOfUniqueness := by
  unfold ArtinGalois.EllipticWhittakerLocal.DualSupportClassShiftOfUniqueness
  exact fun hU _ => main hU
