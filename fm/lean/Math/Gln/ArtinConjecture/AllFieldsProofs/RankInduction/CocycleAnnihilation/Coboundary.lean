import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.CocycleAnnihilation.FormVanishing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicCocycle
open ArtinAllFields.Gal ArtinAllFields.Gal.Det

variable {n : ℕ} {R E Γ : Type} [CommRing R] [AddCommGroup E] [Module R E] [Group Γ]

theorem gam (X : Γ →* MatrixVectorAlgebra n R) (lam : R)
    (hs : ∀ Y : Mat n R, ∃ b ∈ Submodule.span R (Set.range fun g : Γ => X g), b.y = lam • Y)
    (y : Γ → MatrixVectorAlgebra n R →ₗ[R] E) (hy : ∀ g h a, y (g * h) a = y g a + y h (X g⁻¹ * a * X g))
    (hz : ∀ g j, y g (MatrixVectorAlgebra.z j) = 0) (hx : ∀ g, y g (X g) = 0) :
    ∃ ψ : MatrixVectorAlgebra n R →ₗ[R] E, ∀ g a, lam ^ 4 • y g a = ψ (X g⁻¹ * a * X g) - ψ a := by
  have Xinv : ∀ g, X g⁻¹ * X g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  have Xinv' : ∀ g, X g * X g⁻¹ = 1 := fun g => by rw [← map_mul, mul_inv_cancel, map_one]
  have K0 : ∀ g c, c.y = 0 → y g c = 0 := fun g c hc => MatrixVectorAlgebra.mem_of_z (W := LinearMap.ker (y g)) (hz g) hc
  have my : ∀ a c : MatrixVectorAlgebra n R, c.y = 0 → (a * c).y = 0 := fun a c hc => by rw [MatrixVectorAlgebra.mul_y, hc, orderMul_zero]
  have skew : ∀ g h, y g (X g * X h) = - y h (X h * X g) := fun g h => by
    have := hy g h (X (g * h))
    rw [hx, MonoidHom.map_mul, ← mul_assoc (X g⁻¹), Xinv, one_mul] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have der : ∀ g h b, y (g * h) (X (g * h) * b) = y g (X g * (X h * b)) + y h (X h * (b * X g)) := fun g h b => by
    rw [hy, MonoidHom.map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (X g⁻¹), Xinv, one_mul]
  have Amul : ∀ a ∈ Submodule.span R (Set.range fun g : Γ => X g), ∀ a' ∈ Submodule.span R (Set.range fun g : Γ => X g),
      a * a' ∈ Submodule.span R (Set.range fun g : Γ => X g) := by
    intro a ha a' ha'
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨g, rfl⟩ := ha
      induction ha' using Submodule.span_induction with
      | mem a' ha' =>
        obtain ⟨h, rfl⟩ := ha'
        exact Submodule.subset_span ⟨g * h, map_mul ..⟩
      | zero => simp
      | add c c' _ _ hc hc' => rw [mul_add]; exact add_mem hc hc'
      | smul r c _ hc => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hc
    | zero => simp
    | add c c' _ _ hc hc' => rw [add_mul]; exact add_mem hc hc'
    | smul r c _ hc => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hc
  have h1 : ∀ b ∈ Submodule.span R (Set.range fun g : Γ => X g), ∃ d : MatrixVectorAlgebra n R →ₗ[R] E, ∀ g, d (X g) = y g (X g * b) := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨h, rfl⟩ := hb
      exact ⟨-((y h).comp (LinearMap.mulLeft R (X h))), fun g => by simp [skew g h]⟩
    | zero => exact ⟨0, by simp⟩
    | add b b' _ _ hb hb' =>
      obtain ⟨d, hd⟩ := hb; obtain ⟨d', hd'⟩ := hb'
      exact ⟨d + d', fun g => by simp [hd, hd', mul_add]⟩
    | smul r b _ hb =>
      obtain ⟨d, hd⟩ := hb
      exact ⟨r • d, fun g => by simp [hd, mul_smul_comm]⟩
  choose b hbA hby using fun i k => hs (Matrix.single i k 1)
  choose d hd using fun i k => h1 _ (hbA i k)
  let êL : MatrixVectorAlgebra n R →ₗ[R] MatrixVectorAlgebra n R :=
    { toFun a := ∑ i, ∑ k, a.y i k • b i k
      map_add' a a' := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' r a := by simp [Finset.smul_sum, smul_smul] }
  have êL_apply : ∀ a, êL a = ∑ i, ∑ k, a.y i k • b i k := fun a => rfl
  have êL_y : ∀ a, (êL a).y = lam • a.y := fun a => by
    rw [êL_apply, MatrixVectorAlgebra.sum_y]
    simp only [MatrixVectorAlgebra.sum_y, MatrixVectorAlgebra.smul_y, hby]
    conv_rhs => rw [Matrix.matrix_eq_sum_single a.y]
    simp [Finset.smul_sum, smul_smul, mul_comm]
  have êL_mem : ∀ a, êL a ∈ Submodule.span R (Set.range fun g : Γ => X g) := fun a => by
    rw [êL_apply]; exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hbA i k)
  let ω : MatrixVectorAlgebra n R →ₗ[R] MatrixVectorAlgebra n R →ₗ[R] E := LinearMap.mk₂ R (fun a m => ∑ i, ∑ k, m.y i k • d i k a)
    (fun a a' m => by simp [smul_add, Finset.sum_add_distrib])
    (fun r a m => by simp [Finset.smul_sum, smul_comm r])
    (fun a m m' => by simp [add_smul, Finset.sum_add_distrib])
    (fun r a m => by simp [Finset.smul_sum, smul_smul])
  have ω_apply : ∀ a m, ω a m = ∑ i, ∑ k, m.y i k • d i k a := fun a m => rfl
  have ω_y : ∀ a m, m.y = 0 → ω a m = 0 := fun a m h => by simp [ω_apply, h]
  have ω_eq : ∀ a m m', m.y = m'.y → ω a m = ω a m' := fun a m m' h => by simp [ω_apply, h]
  have ωX : ∀ g m, ω (X g) m = lam • y g (X g * m) := fun g m => by
    have e : ω (X g) m = y g (X g * êL m) := by
      simp [ω_apply, hd, êL_apply, Finset.mul_sum]
    rw [e, ← map_smul, ← mul_smul_comm, ← sub_eq_zero, ← map_sub, ← mul_sub]
    exact K0 _ _ (my _ _ (by simp [êL_y]))
  have P3 : ∀ a ∈ Submodule.span R (Set.range fun g : Γ => X g), ∀ c ∈ Submodule.span R (Set.range fun g : Γ => X g), ω a c = - ω c a := by
    intro a ha c hc
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨g, rfl⟩ := ha
      induction hc using Submodule.span_induction with
      | mem c hc => obtain ⟨h, rfl⟩ := hc; rw [ωX, ωX, skew, smul_neg]
      | zero => simp
      | add c c' _ _ ih ih' => simp only [map_add, LinearMap.add_apply, ih, ih', neg_add]
      | smul r c _ ih => simp only [map_smul, LinearMap.smul_apply, ih, smul_neg]
    | zero => simp
    | add a a' _ _ ih ih' => simp only [map_add, LinearMap.add_apply, ih, ih', neg_add]
    | smul r a _ ih => simp only [map_smul, LinearMap.smul_apply, ih, smul_neg]
  have P4 : ∀ a ∈ Submodule.span R (Set.range fun g : Γ => X g), ∀ a' ∈ Submodule.span R (Set.range fun g : Γ => X g), ∀ c, ω (a * a') c = ω a (a' * c) + ω a' (c * a) := by
    intro a ha a' ha'
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨g, rfl⟩ := ha
      induction ha' using Submodule.span_induction with
      | mem a' ha' =>
        obtain ⟨h, rfl⟩ := ha'
        intro c
        rw [← MonoidHom.map_mul, ωX, ωX, ωX, der, smul_add]
      | zero => intro c; simp
      | add b b' _ _ ih ih' => intro c; simp only [mul_add, add_mul, map_add, LinearMap.add_apply, ih, ih']; abel
      | smul r b _ ih => intro c; simp only [mul_smul_comm, smul_mul_assoc, map_smul, LinearMap.smul_apply, ih, smul_add]
    | zero => intro c; simp
    | add b b' _ _ ih ih' => intro c; simp only [mul_add, add_mul, map_add, LinearMap.add_apply, ih, ih']; abel
    | smul r b _ ih => intro c; simp only [mul_smul_comm, smul_mul_assoc, map_smul, LinearMap.smul_apply, ih, smul_add]
  have P5 : ∀ a ∈ Submodule.span R (Set.range fun g : Γ => X g), ω a 1 = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨g, rfl⟩ := ha; rw [ωX, mul_one, hx, smul_zero]
    | zero => simp
    | add a a' _ _ ih ih' => simp [ih, ih']
    | smul r a _ ih => simp [ih]
  have L1 : ∀ dd ∈ Submodule.span R (Set.range fun g : Γ => X g), dd.y = 0 → ∀ c, lam • ω dd c = 0 := fun dd hd0 hdy c => by
    rw [← map_smul, ω_eq dd (lam • c) (êL c) (by rw [MatrixVectorAlgebra.smul_y, êL_y]), P3 _ hd0 _ (êL_mem c), ω_y _ _ hdy, neg_zero]
  let q : MatrixVectorAlgebra n R →ₗ[R] MatrixVectorAlgebra n R →ₗ[R] E := lam ^ 2 • (ω ∘ₗ êL)
  have q_apply : ∀ a m, q a m = lam • (lam • ω (êL a) m) := fun a m => by simp [q, pow_two, mul_smul]
  have sk1 : ∀ a m, lam • ω (êL a) m = -(lam • ω (êL m) a) := fun a m => by
    rw [← map_smul, ω_eq _ (lam • m) (êL m) (by rw [MatrixVectorAlgebra.smul_y, êL_y]), P3 _ (êL_mem a) _ (êL_mem m),
      ω_eq _ (êL a) (lam • a) (by rw [MatrixVectorAlgebra.smul_y, êL_y]), map_smul]
  have qsk : ∀ a m, q a m = - q m a := fun a m => by rw [q_apply, q_apply, sk1, smul_neg]
  have q51 : ∀ a b c, q (a * b) c = q a (b * c) + q b (c * a) := fun a b c => by
    have i1 : lam • ω (êL a * êL b) c = lam • (lam • ω (êL (a * b)) c) := by
      have hdd := L1 (êL a * êL b - lam • êL (a * b)) (sub_mem (Amul _ (êL_mem a) _ (êL_mem b))
        (Submodule.smul_mem _ _ (êL_mem _))) (by simp only [MatrixVectorAlgebra.sub_y, MatrixVectorAlgebra.mul_y, MatrixVectorAlgebra.smul_y, êL_y, smul_orderMul, orderMul_smul,
          sub_self]) c
      rwa [map_sub, LinearMap.sub_apply, smul_sub, map_smul, LinearMap.smul_apply, sub_eq_zero] at hdd
    have i2 : ω (êL a) (êL b * c) = lam • ω (êL a) (b * c) := by
      rw [← map_smul]; exact ω_eq _ _ _ (by simp only [MatrixVectorAlgebra.mul_y, MatrixVectorAlgebra.smul_y, êL_y, smul_orderMul])
    have i3 : ω (êL b) (c * êL a) = lam • ω (êL b) (c * a) := by
      rw [← map_smul]; exact ω_eq _ _ _ (by simp only [MatrixVectorAlgebra.mul_y, MatrixVectorAlgebra.smul_y, êL_y, orderMul_smul])
    rw [q_apply, q_apply, q_apply, ← i1, P4 _ (êL_mem a) _ (êL_mem b), i2, i3, smul_add]
  let ℓ : MatrixVectorAlgebra n R →ₗ[R] E :=
    { toFun a := ∑ i, ∑ k, a.y i k • (if i = k then 0 else q (MatrixVectorAlgebra.e i i) (MatrixVectorAlgebra.e i k)) +
        ∑ j, a.u j • q (MatrixVectorAlgebra.e j.succ j.castSucc) (MatrixVectorAlgebra.e j.castSucc j.succ)
      map_add' a a' := by simp only [MatrixVectorAlgebra.add_y, MatrixVectorAlgebra.add_u, Matrix.add_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' r a := by simp [Finset.smul_sum, smul_smul, smul_add] }
  have ℓe : ∀ i k, i ≠ k → ℓ (MatrixVectorAlgebra.e i k) = q (MatrixVectorAlgebra.e i i) (MatrixVectorAlgebra.e i k) := fun i k hik => by
    simp [ℓ, MatrixVectorAlgebra.e, Matrix.single_apply]
    rw [Fintype.sum_eq_single i (fun x hx => Finset.sum_eq_zero fun x1 _ => by simp [Ne.symm hx]),
      Fintype.sum_eq_single k (fun x1 hx1 => by simp [Ne.symm hx1])]
    simp [hik]
  have ℓz : ∀ j, ℓ (MatrixVectorAlgebra.z j) = q (MatrixVectorAlgebra.e j.succ j.castSucc) (MatrixVectorAlgebra.e j.castSucc j.succ) := fun j => by
    simp [ℓ, MatrixVectorAlgebra.z, Pi.single_apply]
  let Rf : MatrixVectorAlgebra n R →ₗ[R] MatrixVectorAlgebra n R →ₗ[R] E := LinearMap.mk₂ R (fun a m => q a m - ℓ (a * m - m * a))
    (fun a a' m => by simp only [map_add, LinearMap.add_apply, add_mul, mul_add, map_sub]; abel)
    (fun r a m => by
      rw [map_smul, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul, smul_sub])
    (fun a m m' => by simp only [map_add, add_mul, mul_add, map_sub]; abel)
    (fun r a m => by
      rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul, smul_sub])
  have Rf_apply : ∀ a m, Rf a m = q a m - ℓ (a * m - m * a) := fun a m => rfl
  have hR : ∀ a m, q a m = ℓ (a * m - m * a) := fun a m => sub_eq_zero.1 <| (Rf_apply a m).symm.trans <| rad Rf
    (fun a m ha => by
      rw [Rf_apply, q_apply, show êL a = 0 by simp [êL_apply, ha], MatrixVectorAlgebra.central ha m, sub_self]; simp)
    (fun a m => by
      rw [Rf_apply, Rf_apply, qsk, ← neg_sub (m * a) (a * m), map_neg]; abel)
    (fun a b c => by
      have e : a * b * c - c * (a * b) = (a * (b * c) - b * c * a) + (b * (c * a) - c * a * b) := by noncomm_ring
      rw [Rf_apply, Rf_apply, Rf_apply, q51, e, map_add]; abel)
    (fun a => by rw [Rf_apply, q_apply, P5 _ (êL_mem a), mul_one, one_mul, sub_self]; simp)
    (fun i k hik => by
      rw [Rf_apply, MatrixVectorAlgebra.e_left, MatrixVectorAlgebra.e_mul_ne (Ne.symm hik), sub_zero, ℓe i k hik, sub_self])
    (fun j => by rw [Rf_apply, ← MatrixVectorAlgebra.z_eq, ℓz, sub_self]) a m
  refine ⟨-ℓ, fun g a => ?_⟩
  have e1 : X g * (X g⁻¹ * a) = a := by rw [← mul_assoc, Xinv', one_mul]
  have s1 : lam • ω (êL (X g)) (X g⁻¹ * a) = lam • (lam • ω (X g) (X g⁻¹ * a)) := by
    have hdd := L1 (êL (X g) - lam • X g) (sub_mem (êL_mem _) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)))
      (by rw [MatrixVectorAlgebra.sub_y, MatrixVectorAlgebra.smul_y, êL_y, sub_self]) (X g⁻¹ * a)
    rwa [map_sub, LinearMap.sub_apply, smul_sub, map_smul, LinearMap.smul_apply, sub_eq_zero] at hdd
  have := hR (X g) (X g⁻¹ * a)
  rw [q_apply, s1, ωX, e1] at this
  rw [LinearMap.neg_apply, LinearMap.neg_apply, neg_sub_neg, ← map_sub, ← this,
    show lam ^ 4 = lam * (lam * (lam * lam)) by ring, mul_smul, mul_smul, mul_smul]
