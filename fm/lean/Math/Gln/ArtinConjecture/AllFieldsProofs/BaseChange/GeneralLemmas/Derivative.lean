import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFieldsProofs.RatioQuotientCollision
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev}

abbrev der' (f : F.G → ℤ_[p]) (μ : S.Λ) : S.Λ := S.int ((Pt.univ ℤ_[p] S.LevelClassGroup).taylor μ) f

theorem der'_of {f : F.G → ℤ_[p]} (hf : S.IsFn f) (g : F.G) : der' f (of ℤ_[p] (S.toCl g)) = algebraMap ℤ_[p] S.Λ (f g) * of ℤ_[p] (S.toCl g) := by
  obtain ⟨c, rfl⟩ := hf
  rw [der', Pt.taylor_of, ← Algebra.smul_def, Lev.int_comp, moment_smul_left _ c.continuous, measureIntegral_of c.continuous, mul_comm, ← padicIntHom_unique (algebraMap ℤ_[p] S.Λ)]
  rfl

theorem der'_add {f : F.G → ℤ_[p]} (hf : S.IsFn f) (μ ν : S.Λ) : der' f (μ + ν) = der' f μ + der' f ν := by
  obtain ⟨c, rfl⟩ := hf
  simp only [der', map_add, Lev.int_comp, moment_add_left _ _ c.continuous]

theorem homs_mul {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) (a b : F.G) : η (a * b) = η a + η b := h.1 a b

theorem der'_hom_mul {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) (μ ν : S.Λ) : der' η (μ * ν) = der' η μ * ν + μ * der' η ν := by
  have hf := Lev.isFn_of_mem h
  rw [der', map_mul, hf.int_mul _ _ ![η, 1] ![1, η] (by simp [Fin.forall_fin_succ, hf, Lev.isFn_one]) fun a b => by simp [Fin.sum_univ_succ, h.1]]
  simp [der', Fin.sum_univ_succ, Lev.int_one, Pt.aug_taylor, Pt.univ]

theorem der'_dε_mul (μ ν : S.Λ) : der' F.dε (μ * ν) = der' F.dε μ * ν + (μ + F.q * der' F.dε μ) * der' F.dε ν := by
  rw [der', map_mul, Lev.int_dε_mul]
  simp [der', Pt.aug_taylor, Pt.univ]

theorem der'_prod_mul {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) (μ ν : S.Λ) :
    der' (F.dε * η) (μ * ν) = der' (F.dε * η) μ * ν + μ * der' (F.dε * η) ν + der' F.dε μ * der' η ν + der' η μ * der' F.dε ν
      + F.q * (der' (F.dε * η) μ * der' F.dε ν + der' F.dε μ * der' (F.dε * η) ν) := by
  have hf := Lev.isFn_of_mem h
  have hd : S.IsFn F.dε := Lev.isFn_dε
  rw [der', map_mul, (hd.mul hf).int_mul _ _ ![F.dε * η, 1, F.dε, η, (F.q : ℤ_[p]) • (F.dε * η), (F.q : ℤ_[p]) • F.dε] ![1, F.dε * η, η, F.dε, F.dε, F.dε * η]
    (by simp [Fin.forall_fin_succ, hf, hd, Lev.isFn_one, hd.mul hf, (hd.mul hf).smul, hd.smul]) fun a b => by
      simp [Fin.sum_univ_succ, F.dε_mul, F.ε_eq, h.1]; ring]
  simp [der', Fin.sum_univ_succ, Lev.int_one, Pt.aug_taylor, Pt.univ, hd.int_smul, (hd.mul hf).int_smul]
  ring

set_option maxHeartbeats 800000 in
theorem der'_hom_comp {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) (μ : S.Λ) : der' η (der' F.dε μ) = der' (F.dε * η) μ := by
  classical
  have hf := Lev.isFn_of_mem h
  have hd : S.IsFn F.dε := Lev.isFn_dε
  let Φ : S.Λ → S.Λ := fun μ => der' η (der' F.dε μ) - der' (F.dε * η) μ
  have add : ∀ μ ν, Φ (μ + ν) = Φ μ + Φ ν := fun μ ν => by
    simp only [Φ, der'_add hd, der'_add hf, der'_add (hd.mul hf)]; ring
  have mul : ∀ μ ν, Φ (μ * ν) = Φ μ * ν + μ * Φ ν + F.q * (Φ μ * der' F.dε ν + der' F.dε μ * Φ ν) := fun μ ν => by
    have e1 : der' η (1 : S.Λ) = 0 := by simpa using der'_hom_mul h 1 1
    have e : ∀ m : ℕ, der' η (m : S.Λ) = 0 := fun m => by
      induction m with
      | zero => simpa using der'_add hf 0 0
      | succ m ih => rw [Nat.cast_succ, der'_add hf, ih, e1, add_zero]
    simp only [Φ, der'_dε_mul, der'_prod_mul h, der'_add hf, der'_hom_mul h, e, zero_mul, zero_add]; ring
  have out : ∀ a, S.toCl (S.out a) = a := S.toCl_out
  have zof : ∀ a, Φ (of ℤ_[p] a) = 0 := fun a => by
    obtain ⟨g, rfl⟩ : ∃ g, S.toCl g = a := ⟨S.out a, out a⟩
    simp only [Φ]
    rw [der'_of hd, der'_of (hd.mul hf), der'_hom_mul h, der'_of hf]
    have : der' η (algebraMap ℤ_[p] S.Λ (F.dε g)) = 0 := by
      rw [der', Pt.taylor_algebraMap, Lev.int, ← mul_one (algebraMap _ (Iwasawa S.Λ S.LevelClassGroup) _), ← Algebra.smul_def, ← map_one (of S.Λ (G := S.LevelClassGroup)), moment_smul_left _ hf.continuous, measureIntegral_of hf.continuous]
      have : η (S.out 1) = 0 := h.2 _ ((QuotientGroup.eq_one_iff _).1 (out 1))
      simp [this]
    rw [this, Pi.mul_apply, map_mul]; ring
  have zC : ∀ c : ℤ_[p], Φ (algebraMap _ _ c) = 0 := fun c => by
    have one : (1 : F.G) ∈ clKer F.G S.set := one_mem _
    have k : ∀ f, S.IsFn f → f (1 : F.G) = 0 → der' f (algebraMap ℤ_[p] S.Λ c) = 0 := fun f hf f1 => by
      obtain ⟨k, rfl⟩ := hf
      rw [der', Pt.taylor_algebraMap, Lev.int_comp, ← mul_one (algebraMap _ (Iwasawa S.Λ S.LevelClassGroup) _), ← Algebra.smul_def, ← map_one (of S.Λ (G := S.LevelClassGroup)), moment_smul_left _ k.continuous, measureIntegral_of k.continuous]
      rw [Function.comp_apply, map_one] at f1
      simp [f1]
    have d1 : F.dε 1 = 0 := by
      have := F.dε_mul 1 1
      rwa [one_mul, map_one, Units.val_one, one_mul, left_eq_add] at this
    simp only [Φ]
    rw [k _ hd d1, k _ (hd.mul hf) (by simp [d1]), sub_zero, ← map_zero (algebraMap ℤ_[p] S.Λ)]
    rw [der', Pt.taylor_algebraMap, Lev.int, ← mul_one (algebraMap _ (Iwasawa S.Λ S.LevelClassGroup) _), ← Algebra.smul_def, ← map_one (of S.Λ (G := S.LevelClassGroup)), moment_smul_left _ hf.continuous, map_zero, map_zero, zero_mul]
  have main : ∀ μ (n : ℕ), Φ μ ∈ maximalIdeal S.Λ ^ n := fun μ n => by
    obtain ⟨c, hc⟩ := hd
    have hpΛ : (p : S.Λ) ∈ maximalIdeal S.Λ := PComplete.mem_maximalIdeal p _
    have hM : adicIdeal S.LevelClassGroup (maximalIdeal ℤ_[p]) ≤ maximalIdeal S.Λ := (maximalIdeal_eq (p := p) (A := ℤ_[p]) (G := S.LevelClassGroup)).ge
    obtain ⟨U₁, hU₁⟩ := adicCont_univChar S.LevelClassGroup (maximalIdeal ℤ_[p]) (PadicInt.maximalIdeal_eq_span_p.ge (Ideal.mem_span_singleton_self _)) n
    obtain ⟨U₂, e₂, he₂⟩ := (PointAux.eventually_exists_approximatesModPow c.continuous n).exists
    have hc1 : c 1 = 0 := by
      have := F.dε_mul 1 1
      rw [one_mul, map_one, Units.val_one, one_mul, left_eq_add, hc, Function.comp_apply, map_one] at this
      exact this
    let U : OpenSubgroup S.LevelClassGroup := U₁ ⊓ U₂
    have small : ∀ u ∈ U, of ℤ_[p] u - 1 ∈ maximalIdeal S.Λ ^ n ∧ der' F.dε (of ℤ_[p] u - 1) ∈ maximalIdeal S.Λ ^ n := fun u hu => by
      have h1 : of ℤ_[p] u - 1 ∈ maximalIdeal S.Λ ^ n := Ideal.pow_right_mono hM n (hU₁ u hu.1)
      refine ⟨h1, ?_⟩
      have e0 : der' F.dε (of ℤ_[p] u - 1) = algebraMap ℤ_[p] S.Λ (c u) * of ℤ_[p] u := by
        have k := der'_add (S := S) Lev.isFn_dε (of ℤ_[p] u - 1) 1
        rw [sub_add_cancel] at k
        have k1 : der' F.dε (1 : S.Λ) = 0 := by
          rw [← map_one (of ℤ_[p] (G := S.LevelClassGroup)), ← map_one S.toCl, der'_of Lev.isFn_dε, hc, Function.comp_apply, map_one S.toCl, hc1, map_zero, zero_mul]
        rw [k1, add_zero] at k
        rw [← k, ← out u, der'_of Lev.isFn_dε, hc, Function.comp_apply]
      rw [e0]
      refine Ideal.mul_mem_right _ _ ?_
      have d : (p : ℤ_[p]) ^ n ∣ c u := by
        have a := he₂ u; have b := he₂ 1
        rw [show ((u : S.LevelClassGroup) : S.LevelClassGroup ⧸ U₂.toSubgroup) = ((1 : S.LevelClassGroup) : S.LevelClassGroup ⧸ U₂.toSubgroup) from QuotientGroup.eq.2 (by simpa using hu.2)] at a
        simpa [hc1] using dvd_sub a b
      obtain ⟨a, ha⟩ := d
      rw [ha, map_mul, map_pow, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpΛ n)
    have aug0 : ∀ x ∈ augIdeal ℤ_[p] (U : Set S.LevelClassGroup), ∀ ν, Φ (ν * x) ∈ maximalIdeal S.Λ ^ n := fun x hx => by
      refine Submodule.span_induction (p := fun x _ => ∀ ν, Φ (ν * x) ∈ maximalIdeal S.Λ ^ n) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨u, hu, rfl⟩ ν
        have z : Φ (of ℤ_[p] u - 1) = 0 := by
          have k := add (of ℤ_[p] u - 1) 1
          rw [sub_add_cancel, zof, ← map_one (of ℤ_[p] (G := S.LevelClassGroup)), zof, add_zero] at k
          rw [map_one] at k; exact k.symm
        rw [mul, z, mul_zero, mul_zero, add_zero, add_zero]
        exact add_mem (Ideal.mul_mem_left _ _ (small u hu).1) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (small u hu).2))
      · intro ν; rw [mul_zero, ← map_zero (algebraMap ℤ_[p] S.Λ), zC]; exact zero_mem _
      · intro x y _ _ hx hy ν; rw [mul_add, add]; exact add_mem (hx ν) (hy ν)
      · intro a x _ hx ν; rw [smul_eq_mul, ← mul_assoc]; exact hx _
    have lev : ∀ z, ∃ μ₀ : S.Λ, proj U μ₀ = z ∧ Φ μ₀ = 0 := fun z => by
      induction z using Level.induction with
      | add x y hx hy =>
        obtain ⟨a, rfl, ha⟩ := hx; obtain ⟨b, rfl, hb⟩ := hy
        exact ⟨a + b, map_add _ _ _, by rw [add, ha, hb, add_zero]⟩
      | single g a =>
        refine ⟨algebraMap ℤ_[p] S.Λ a * of ℤ_[p] g, ?_, by rw [mul, zC a, zof g]; ring⟩
        rw [← Algebra.smul_def, map_smul, proj_of]
        simp [MonoidAlgebra.smul_single]
    obtain ⟨μ₀, e₀, z₀⟩ := lev (proj U μ)
    have := aug0 (μ - μ₀) ((ker_proj U).le (by rw [RingHom.mem_ker, map_sub, e₀, sub_self])) 1
    rw [one_mul] at this
    rw [show μ = (μ - μ₀) + μ₀ by ring, add, z₀, add_zero]; exact this
  refine sub_eq_zero.1 (IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal S.Λ) S.Λ) _ fun n => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]; exact main μ n

theorem apply_zetaMul_dε {R : Type} [CommRing R] [PComplete p R] (x : Pt ℤ_[p] S.LevelClassGroup R) {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) :
    x (S.zetaMul (F.dε * η)) = S.int (x.taylor S.zeta') η := by
  rw [← show der' η (der' F.dε S.zeta) = S.zetaMul (F.dε * η) from der'_hom_comp h _, Pt.taylor_apply]
  exact Lev.map_int _ (Lev.isFn_of_mem h) x

end ArtinAllFieldsProofs.RatioQuotientCollision
