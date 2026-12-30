import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.Isoclinic.WeilDeligneFrobenius
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem l4b {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ} (hk : IsGround C k) (hp : p < C.N)
    (V : PadicHodge.LRep p C.N) (g : 𝔾 p) (hg : g ∈ C.B.LimitFieldOfE) (hm : C.Moves g) (𝒦 : PField p) (hf : FiniteDimensional ℚ_[p] 𝒦)
    (hT : IsGaloisTower₂ (C.B.fld (.ofField p k) g) 𝒦) (hc : IsCrys 𝒦 (hodge C w) V)
    (hwd : ∃ rW, PadicHodge.IsWeilDeligneRepOf (localGaloisGroupAt C k g) V rW 0 ∧ IsWeilDeligneIrreducible (localGaloisGroupAt C k g) rW) : Unbroken C w 𝒦 V := by
  have le : C.B.fld (LimitField.ofField p k) g ≤ 𝒦 := by
    clear hc hf
    induction hT with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans h.1
  have hrootF : C.B.j C.B.root ∈ C.B.fld (LimitField.ofField p k) g :=
    IntermediateField.mem_fixedField_iff _ _ |>.2 fun s hs => ((hk.loc g s).1 hs).1
  have hroot : C.B.j C.B.root ∈ 𝒦 := le hrootF
  obtain ⟨rW, hw, irr⟩ := hwd
  have hH : 𝒦.fixingSubgroup ≤ localGaloisGroupAt C k g := IntermediateField.fixingSubgroup_antitone le
  have ho := hc.1.1.1
  obtain ⟨f, hf, s₀, hs₀, d₀⟩ := EichlerShimuraIwahori.EmbeddingPlaceFrobenius.frob_open EichlerShimuraIwahori.rDw 𝒦.fixingSubgroup ho
  have hw' : PadicHodge.IsWeilDeligneRepOf 𝒦.fixingSubgroup V rW 0 := by
    obtain ⟨hr, H₀, W, o₀, l₀, hinv, hmon, hfr⟩ := hw
    exact ⟨hc.1.1, H₀ ⊓ 𝒦.fixingSubgroup, W, o₀.inter ho, inf_le_right, fun γ hγ => hinv γ hγ.1, hmon,
      fun γ hγ a b hd => hfr γ (hH hγ) a b hd⟩
  have hA : EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦.fixingSubgroup V f (rW s₀) := (EichlerShimuraIwahori.laws_holds p).wd _ _ V f rW 0 s₀ hf hc.1 hw' hs₀ d₀
  obtain ⟨m, m0, c, hpow⟩ := ArtinAllFieldsProofs.WeilDeligneIsocliny.scalar_pow hw irr (hH hs₀) d₀
  obtain ⟨r, r0, hdet, hroots⟩ := ArtinAllFieldsProofs.WeilDeligneIsocliny.iso_roots m0 hpow
  classical
  let a : (𝒦 →ₐ[ℚ_[p]] PadicAlgCl p) → ℤ := fun τ =>
    if τ ⟨C.B.j C.B.root, hroot⟩ = C.B.j C.B.root then -(w : ℤ) else 0
  have hsum : ∑ i, C.h i = 0 := by
    simp only [Const.h, ← Finset.mul_sum]
    have : ∑ i : Fin C.N, ((C.b : ℤ) - i.val) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (C.b : ℤ) - i), Finset.sum_sub_distrib]
      have h2 := Finset.sum_range_id_mul_two C.N
      have h3 : (∑ i ∈ Finset.range C.N, (i : ℤ)) * 2 = (C.N : ℤ) * ((C.N : ℤ) - 1) := by
        rw [show C.N - 1 = 2 * C.b by simp [Const.N]] at h2
        have h4 := congrArg (Nat.cast : ℕ → ℤ) h2
        push_cast [Const.N] at h4 ⊢
        linarith
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp only [Const.N] at h3 ⊢
      push_cast at h3 ⊢
      nlinarith
    rw [this, mul_zero]
  have hht : ∀ γ : PadicHodge.Γ p, PadicHodge.HasHT 𝒦.fixingSubgroup (ArtinAllFieldsProofs.WeilDeligneIsocliny.detT V) γ
      {a ((γ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p).comp 𝒦.val)} := fun γ => by
    have h1 := ArtinAllFieldsProofs.WeilDeligneIsocliny.ht_det hc.1 (hc.2 γ)
    have e : ∑ i, hodge C w γ i = a ((γ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p).comp 𝒦.val) := by
      simp only [hodge, a, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hsum, neg_zero, zero_sub]
      have e0 : ((γ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p).comp 𝒦.val) ⟨C.B.j C.B.root, hroot⟩ = γ (C.B.j C.B.root) := rfl
      rw [e0]
      by_cases hb : γ (C.B.j C.B.root) = C.B.j C.B.root
      · simp [hb, Finset.sum_ite_eq']
      · simp [hb]
    rwa [e] at h1
  have slope := EichlerShimuraIwahori.slope1T p 𝒦 (ArtinAllFieldsProofs.WeilDeligneIsocliny.detT V) f (rW s₀).det a hf (ArtinAllFieldsProofs.WeilDeligneIsocliny.crys_det hc.1)
    (ArtinAllFieldsProofs.WeilDeligneIsocliny.frobeniusMatrix_det hA) hht
  obtain ⟨σ, hσ⟩ : ∃ σ : PadicHodge.Γ p, σ (C.B.j C.B.root) = -C.B.j C.B.root := ArtinAllFieldsProofs.WeilDeligneIsocliny.flip C.B
  have sq : (C.B.j C.B.root) ^ 2 = -(C.B.d₀ : PadicAlgCl p) := by
    rw [← map_pow, C.B.root_sq, map_neg, map_natCast]
  have r_ne : C.B.j C.B.root ≠ 0 := fun h0 => by
    rw [h0] at sq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at sq
    exact C.B.squarefree.ne_zero (Nat.cast_eq_zero.1 (neg_eq_zero.1 sq.symm))
  have cl : ∀ τ : 𝒦 →ₐ[ℚ_[p]] PadicAlgCl p,
      τ ⟨C.B.j C.B.root, hroot⟩ = C.B.j C.B.root ∨ τ ⟨C.B.j C.B.root, hroot⟩ = -C.B.j C.B.root := fun τ => by
    apply sq_eq_sq_iff_eq_or_eq_neg.1
    rw [sq, ← map_pow, show (⟨C.B.j C.B.root, hroot⟩ : 𝒦) ^ 2 = -(C.B.d₀ : 𝒦) from Subtype.ext (by simpa using sq),
      map_neg, map_natCast]
  have htot : 2 * ∑ τ, a τ = -(w : ℤ) * Module.finrank ℚ_[p] 𝒦 := by
    let e : (𝒦 →ₐ[ℚ_[p]] PadicAlgCl p) ≃ (𝒦 →ₐ[ℚ_[p]] PadicAlgCl p) :=
      (AlgEquiv.refl : 𝒦 ≃ₐ[ℚ_[p]] 𝒦).arrowCongr σ
    have h1 : ∀ τ, a τ + a (e τ) = -(w : ℤ) := fun τ => by
      have he : e τ ⟨C.B.j C.B.root, hroot⟩ = σ (τ ⟨C.B.j C.B.root, hroot⟩) := rfl
      have ne : -C.B.j C.B.root ≠ C.B.j C.B.root := neg_ne_self.2 r_ne
      rcases cl τ with h | h
      · simp [a, he, h, hσ, ne]
      · simp [a, he, h, hσ, ne, map_neg]
    have h2 : ∑ τ, (a τ + a (e τ)) = 2 * ∑ τ, a τ := by
      rw [Finset.sum_add_distrib, e.sum_comp a]; ring
    rw [← h2, Finset.sum_congr rfl fun τ _ => h1 τ, Finset.sum_const, Finset.card_univ,
      AlgHom.card ℚ_[p] 𝒦 (PadicAlgCl p), nsmul_eq_mul]
    ring
  have hrN : r ^ (2 * C.N) = (p : ℝ) ^ (f * w) := by
    have hd : 0 < Module.finrank ℚ_[p] 𝒦 := Module.finrank_pos
    refine (pow_left_inj₀ (pow_nonneg r0 _) (by positivity) hd.ne').1 ?_
    have h1 : (‖(rW s₀).det‖ ^ Module.finrank ℚ_[p] 𝒦) ^ 2 = ((p : ℝ) ^ (f * w)) ^ Module.finrank ℚ_[p] 𝒦 := by
      rw [slope, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, norm_algebraMap', Padic.norm_p, ← zpow_natCast,
        ← zpow_mul, inv_zpow', ← pow_mul, ← zpow_natCast (p : ℝ)]
      congr 1
      push_cast
      linear_combination (-(f : ℤ)) * htot
    rw [← h1, hdet, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1; ring
  refine ⟨hroot, hc, f, rW s₀, hf, hA, fun s hs c0 cN => ?_⟩
  rw [hroots s hs, ← pow_mul]
  have S2 : ∀ j, j ≤ C.N → 2 * ∑ i : Fin C.N with i.val < j, C.h i = (C.κ : ℤ) * j * ((C.N : ℤ) - j) := fun j hj => by
    induction j with
    | zero => simp
    | succ j ih =>
      have hset : (Finset.univ.filter fun i : Fin C.N => i.val < j + 1) =
          insert ⟨j, hj⟩ (Finset.univ.filter fun i : Fin C.N => i.val < j) := by
        ext i; simp [Fin.ext_iff]; omega
      rw [hset, Finset.sum_insert (by simp), mul_add, ih (by omega)]
      simp only [Const.h, Const.N]
      push_cast
      ring
  rw [S2 s.card cN.le]
  refine lt_of_pow_lt_pow_left₀ C.N (zpow_nonneg (by positivity) _) ?_
  rw [← pow_mul, show s.card * 2 * C.N = 2 * C.N * s.card by ring, pow_mul, hrN, ← pow_mul,
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, zpow_lt_zpow_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)]
  have f0 : (0 : ℤ) < f := by exact_mod_cast hf.1
  have c0' : (0 : ℤ) < s.card := by exact_mod_cast c0
  have cN' : (s.card : ℤ) < C.N := by exact_mod_cast cN
  have κ0 : (0 : ℤ) < C.κ := by exact_mod_cast C.κ_pos
  have P : (0 : ℤ) < f * (C.κ * s.card * (C.N - s.card)) * C.N := by
    have : (0 : ℤ) < C.N - s.card := by omega
    have : (0 : ℤ) < C.N := by omega
    positivity
  have Q : (0 : ℤ) ≤ f * w * (C.N - s.card) := by
    have : (0 : ℤ) ≤ (C.N : ℤ) - s.card := by omega
    positivity
  push_cast at P Q ⊢
  nlinarith

end ArtinAllFieldsProofs.EligibleFormCount
