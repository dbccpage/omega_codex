import Gln.ArtinConjecture.GaloisFields.RealGroups.OrthogonalIntegrals.PrincipalSeriesVector
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5_l2d
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

lemma eq_prod_lowLeft_pow_mul_det_pow (l : Fin N → ℤ) (hN : 0 < N) (hl : StrictMono l) (h : Matrix (Fin N) (Fin N) ℂ) :
    (∏ j : Fin N, ArtinGalois.KA.lowLeft h (j.val + 1) j.isLt ^ ee l j.rev)
      = (∏ j : Fin N, ArtinGalois.KA.lowLeft h (j.val + 1) j.isLt ^ (if j.val + 1 < N then (ee l j.rev).toNat else 0))
        * h.det ^ (2 * l ⟨0, hN⟩) := by
  have hlast : h.det ^ (2 * l ⟨0, hN⟩) = ∏ j : Fin N, if j.val + 1 < N then 1 else h.det ^ (2 * l ⟨0, hN⟩) := by
    rw [Finset.prod_eq_single (⟨N - 1, by omega⟩ : Fin N)]
    · rw [if_neg]; simp only; omega
    · intro j _ hj
      rw [if_pos]
      rcases Nat.lt_or_ge (j.val + 1) N with h1 | h1
      · exact h1
      · exact absurd (Fin.ext (by simp only; omega)) hj
    · simp
  rw [hlast, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j.val + 1 < N
  · rw [if_pos hj, if_pos hj, mul_one, ← zpow_natCast, Int.toNat_of_nonneg]
    unfold ee
    rw [if_pos (by simp [Fin.val_rev]; omega)]
    have := hl.monotone (show (⟨j.rev.val - 1, by omega⟩ : Fin N) ≤ j.rev by simp [Fin.le_def])
    omega
  · rw [if_neg hj, if_neg hj, pow_zero, one_mul, lowLeft_full h _ _ (by omega)]
    have : j.rev = (⟨0, hN⟩ : Fin N) := Fin.ext (by simp [Fin.val_rev]; omega)
    simp [ee, this]

def pol (l : Fin N → ℤ) (h : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∏ j : Fin N, ArtinGalois.KA.lowLeft h (j.val + 1) j.isLt ^ (if j.val + 1 < N then (ee l j.rev).toNat else 0)

def rest (l : Fin N → ℤ) (c m : ℤ) (g : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  g.det ^ m * (∏ j : Fin N, (((ArtinGalois.KA.dMin (g * gᴴ) j.val j.isLt.le).re : ℝ) : ℂ) ^ ae l j) * (‖g.det‖ : ℂ) ^ c

lemma smoothVector_eq_mul_polynomial (l : Fin N → ℤ) (hN : 0 < N) (hl : StrictMono l) (c : ℤ) (g : Matrix (Fin N) (Fin N) ℂ) :
    vv l c g = rest l c (2 * l ⟨0, hN⟩) g * pol l g := by
  unfold vv rest pol
  rw [vec_eq, eq_prod_lowLeft_pow_mul_det_pow l hN hl]
  ring

def W (N : ℕ) : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ → ℂ) :=
  Submodule.span ℂ (Set.range fun p : Fin N × Fin N => fun g : Matrix (Fin N) (Fin N) ℂ => g p.1 p.2)

lemma entry_mem (k : Matrix (Fin N) (Fin N) ℂ) (a q : Fin N) :
    (fun g : Matrix (Fin N) (Fin N) ℂ => (g * k) a q) ∈ W N := by
  have : (fun g : Matrix (Fin N) (Fin N) ℂ => (g * k) a q)
      = ∑ t : Fin N, k t q • (fun g : Matrix (Fin N) (Fin N) ℂ => g a t) := by
    funext g
    simp [Matrix.mul_apply, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, t), rfl⟩)

lemma prod_mem_pow {A : Type} [CommRing A] [Algebra ℂ A] (V : Submodule ℂ A) {ι : Type} (s : Finset ι) (f : ι → A)
    (n : ι → ℕ) (h : ∀ i ∈ s, f i ∈ V ^ n i) : (∏ i ∈ s, f i) ∈ V ^ (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact Submodule.one_le.1 le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    exact Submodule.mul_mem_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma lowLeft_mem (k : Matrix (Fin N) (Fin N) ℂ) (s : ℕ) (hs : s ≤ N) :
    (fun g : Matrix (Fin N) (Fin N) ℂ => ArtinGalois.KA.lowLeft (g * k) s hs) ∈ W N ^ s := by
  have : (fun g : Matrix (Fin N) (Fin N) ℂ => ArtinGalois.KA.lowLeft (g * k) s hs)
      = ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
          ∏ a : Fin s, (fun g : Matrix (Fin N) (Fin N) ℂ => (g * k) (tl (N - s) s (by omega) (σ a)) ⟨a.val, by omega⟩) := by
    funext g
    rw [lowLeft_eq, Matrix.det_apply']
    simp [Finset.prod_apply]
  rw [this]
  refine Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ ?_
  have h := prod_mem_pow (W N) (Finset.univ : Finset (Fin s))
    (fun a => fun g : Matrix (Fin N) (Fin N) ℂ => (g * k) (tl (N - s) s (by omega) (σ a)) ⟨a.val, by omega⟩)
    (fun _ => 1) (fun a _ => by rw [pow_one]; exact entry_mem k _ _)
  simpa using h

lemma pol_mem (l : Fin N → ℤ) :
    ∃ D : ℕ, ∀ k : Matrix (Fin N) (Fin N) ℂ, (fun g : Matrix (Fin N) (Fin N) ℂ => pol l (g * k)) ∈ W N ^ D := by
  let n : Fin N → ℕ := fun j => if j.val + 1 < N then (ee l j.rev).toNat else 0
  refine ⟨∑ j : Fin N, (j.val + 1) * n j, fun k => ?_⟩
  have : (fun g : Matrix (Fin N) (Fin N) ℂ => pol l (g * k))
      = ∏ j : Fin N, (fun g : Matrix (Fin N) (Fin N) ℂ => ArtinGalois.KA.lowLeft (g * k) (j.val + 1) j.isLt) ^ n j := by
    funext g
    simp only [pol, Finset.prod_apply, Pi.pow_apply, n]
  rw [this]
  refine prod_mem_pow _ _ _ _ fun j _ => ?_
  rw [pow_mul]
  exact Submodule.pow_mem_pow _ (lowLeft_mem k _ _) _

lemma uFin_vv (l : Fin N → ℤ) (hN : 0 < N) (hl : StrictMono l) (c : ℤ) : ArtinGalois.EllipticWhittakerLocal.IsUnitaryGroupFinite (vv l c) := by
  obtain ⟨D, hD⟩ := pol_mem l
  set R : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ → ℂ) := Submodule.span ℂ {rest l c (2 * l ⟨0, hN⟩)} with hR
  have hfg : (R * W N ^ D).FG :=
    (Submodule.fg_span_singleton _).mul ((Submodule.fg_span (Set.finite_range _)).pow D)
  unfold ArtinGalois.EllipticWhittakerLocal.IsUnitaryGroupFinite
  have : FiniteDimensional ℂ ↥(R * W N ^ D) := Module.Finite.iff_fg.2 hfg
  refine Submodule.finiteDimensional_of_le (S₂ := R * W N ^ D) (Submodule.span_le.2 ?_)
  rintro f ⟨k, hk, rfl⟩
  have hkk : k * kᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hk
  have hdk : ‖k.det‖ = 1 := by
    have h := congrArg (fun z : ℂ => ‖z‖) (congrArg Matrix.det hkk)
    simp only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, norm_mul, norm_star, norm_one] at h
    nlinarith [norm_nonneg k.det]
  have : (fun g : Matrix (Fin N) (Fin N) ℂ => vv l c (g * k)) = k.det ^ (2 * l ⟨0, hN⟩) •
      (rest l c (2 * l ⟨0, hN⟩) * fun g : Matrix (Fin N) (Fin N) ℂ => pol l (g * k)) := by
    funext g
    have h1 : g * k * (g * k)ᴴ = g * gᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k, hkk, Matrix.one_mul]
    rw [smoothVector_eq_mul_polynomial l hN hl]
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, rest, h1, Matrix.det_mul, mul_zpow, norm_mul, hdk, mul_one]
    ring
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (hD k))


lemma contDiff_apply_entry (a q : Fin N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun g : Matrix (Fin N) (Fin N) ℂ => g a q) :=
  contDiff_apply_apply ℝ ℂ a q

lemma contDiff_det_comp {ι : Type} [Fintype ι] [DecidableEq ι] (F : Matrix (Fin N) (Fin N) ℂ → Matrix ι ι ℂ)
    (h : ∀ a q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun g => F g a q)) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun g => (F g).det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)

lemma contDiff_re_minor_mul_conjTranspose (j : ℕ) (hj : j ≤ N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun g : Matrix (Fin N) (Fin N) ℂ => (((ArtinGalois.KA.dMin (g * gᴴ) j hj).re : ℝ) : ℂ)) := by
  refine Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp ?_)
  simp only [dMin_eq]
  refine contDiff_det_comp _ fun a q => ?_
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact ContDiff.sum fun t _ => (contDiff_apply_entry _ _).mul (Complex.conjCLE.contDiff.comp (contDiff_apply_entry _ _))

lemma contDiffOn_zpow_of_ne_zero {s : Set (Matrix (Fin N) (Fin N) ℂ)} {f : Matrix (Fin N) (Fin N) ℂ → ℂ} (m : ℤ)
    (h : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f s) (h0 : ∀ x ∈ s, f x ≠ 0) : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => f x ^ m) s := by
  cases m with
  | ofNat n => simpa using h.pow n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (h.pow (n + 1)).inv (fun x hx => pow_ne_zero _ (h0 x hx))

lemma contDiffOn_vv (l : Fin N → ℤ) (hN : 0 < N) (hl : StrictMono l) (c : ℤ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (vv l c) {g | IsUnit g.det} := by
  have hdet : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun g : Matrix (Fin N) (Fin N) ℂ => g.det) := contDiff_det_comp _ contDiff_apply_entry
  rw [show vv l c = fun g => rest l c (2 * l ⟨0, hN⟩) g * pol l g from funext (smoothVector_eq_mul_polynomial l hN hl c)]
  unfold rest pol
  refine ((((contDiffOn_zpow_of_ne_zero _ hdet.contDiffOn fun x hx => hx.ne_zero).mul (contDiffOn_prod fun j _ => ?_)).mul ?_).mul
    (contDiffOn_prod fun j _ => ?_))
  · exact contDiffOn_zpow_of_ne_zero _ (contDiff_re_minor_mul_conjTranspose _ _).contDiffOn fun x hx => Complex.ofReal_ne_zero.2 (dMin_pos hx _ _).ne'
  · refine contDiffOn_zpow_of_ne_zero _ (Complex.ofRealCLM.contDiff.comp_contDiffOn ?_)
      fun x hx => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx.ne_zero)
    exact hdet.contDiffOn.norm ℝ fun x hx => hx.ne_zero
  · simp only [lowLeft_eq]
    exact ((contDiff_det_comp _ fun a q => contDiff_apply_entry _ _).pow _).contDiffOn

end ArtinGaloisProofs.a5_l2d

theorem ArtinGalois.EllipticWhittakerLocal.l2d_holds : ArtinGalois.EllipticWhittakerLocal.L2d := by
  unfold ArtinGalois.EllipticWhittakerLocal.L2d ArtinGalois.EllipticWhittakerLocal.PrincipalSeriesTestVectorExists
  intro N l hN hl
  refine ⟨ArtinGaloisProofs.a5_l2d.vv l ((N : ℤ) - 1 - 2 * l ⟨0, hN⟩), ArtinGaloisProofs.a5_l2d.vv_mem_principalSeries l hN,
    ArtinGaloisProofs.a5_l2d.uFin_vv l hN hl _, ArtinGaloisProofs.a5_l2d.contDiffOn_vv l hN hl _, fun g hg => ?_⟩
  simp [ArtinGaloisProofs.a5_l2d.vv, hg]
