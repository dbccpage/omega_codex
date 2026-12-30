import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Conjugate
import Gln.ZilberPink.Siegel.ThetaHeightComparison.Conjugate
import Gln.ZilberPink.Siegel.WeaklySpecial.SymplecticAction

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Galois
open Matrix Filter Topology

open AbelianUniformBounds (ProfiniteIntegerRing)

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {σ : ℂ ≃+* ℂ}

def IsHom (τ : Matrix n n ℂ) (τ' : Matrix n' n' ℂ) (A : Matrix (n' ⊕ n') (n ⊕ n) ℤ) : Prop :=
  ofInt ℝ A * complexStructure τ = complexStructure τ' * ofInt ℝ A

theorem IsHom.of_smul {τ : Matrix n n ℂ} {τ' : Matrix n' n' ℂ} {A} {k : ℤ} (h : IsHom τ τ' (k • A))
    (hk : k ≠ 0) : IsHom τ τ' A := by
  rw [IsHom, ofInt_smul, Matrix.smul_mul, Matrix.mul_smul] at h
  exact smul_right_injective _ (Int.cast_ne_zero (α := ℝ) |>.2 hk) h

def IsModulus (τ : Matrix n n ℂ) (t : ℂ) : Prop :=
  IsOfFinOrder t ∨ ∃ y z : n ⊕ n → ℚ, t = ratTheta τ y / ratTheta τ z

section fin
variable {g : ℕ} {τ τ' : SiegelZilberPink.Pt g} {u : SiegelZilberPink.Mat g ProfiniteIntegerRing} {U : ℕ → SiegelZilberPink.Mat g ℤ}

theorem th_eq_ratTheta (τ : SiegelZilberPink.Pt g) (y) : SiegelZilberPink.th τ y = ratTheta τ y := by
  refine tsum_congr fun m => congrArg e ?_
  simp only [Complex.ofReal_ratCast, ← sub_eq_add_neg, add_sub_assoc, add_right_inj]
  simp only [dotProduct, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mark_iff (hU : Represents U u) : SiegelZilberPink.Mark σ τ τ' U ↔ IsConjugate σ τ τ' u := by
  have key {N : ℕ} (hN : 0 < N) {k : ℤ} (hk : (N : ProfiniteIntegerRing) ∣ cyclotomic σ - k) :
      Congr N ((U N)ᵀ * J _ ℤ * U N) (k • J _ ℤ) ↔ Congr N (uᵀ * J _ ProfiniteIntegerRing * u) (cyclotomic σ • J _ ProfiniteIntegerRing) := by
    have h₁ := ((hU N hN).transpose.mul (.refl (J _ ProfiniteIntegerRing))).mul (hU N hN)
    have h₂ := Congr.smul hk (J (Fin g) ProfiniteIntegerRing)
    rw [← congr_ofInt, ofInt_mul, ofInt_mul, ofInt_smul, ofInt_J, ofInt_transpose]
    exact ⟨fun h => h₁.trans (h.trans h₂.symm), fun h => h₁.symm.trans (h.trans h₂)⟩
  refine ⟨fun h => ⟨h.src, h.tgt, scales_iff.2 (eq_of_forall_congr fun N hN => ?_),
      h.val.imp fun κ k => ⟨k.1, fun y => ?_⟩⟩,
    fun h => ⟨h.source, h.target, fun N N' hN' d => ?_, fun N hN => ?_,
      h.eq.imp fun κ k => ⟨k.1, fun N N' hN' d m => ?_⟩⟩⟩
  · obtain ⟨k, h₁, h₂⟩ := h.mul N hN
    exact (key hN ((cyclotomic_spec hN).1 h₁)).1 h₂
  · obtain ⟨N, m, hN, rfl⟩ := exists_common_denominator y
    rw [adelicTheta_eq _ hN m (hU _ (by positivity)), ← th_eq_ratTheta, ← th_eq_ratTheta,
      k.2 N _ (by positivity) dvd_rfl]
  · exact congr_ofInt.1 ((hU N (Nat.pos_of_dvd_of_pos d hN')).symm.trans ((hU N' hN').of_dvd d))
  · obtain ⟨k, hk⟩ := exists_int (cyclotomic σ) hN
    exact ⟨k, (cyclotomic_spec hN).2 hk, (key hN hk).2 (scales_iff.1 h.scales ▸ .refl _)⟩
  · have hN : 0 < N := Nat.pos_of_dvd_of_pos (((dvd_pow_self N two_ne_zero).mul_left 2).trans d) hN'
    rw [th_eq_ratTheta, th_eq_ratTheta, k.2, adelicTheta_eq _ hN m ((hU N' hN').of_dvd d)]

theorem exists_of_mark (h : SiegelZilberPink.Mark σ τ τ' U) : ∃ u, Represents U u ∧ IsConjugate σ τ τ' u := by
  choose u hu using fun i j => exists_limit (U · i j) fun N N' a b => h.coh N N' a b i j
  have : Represents U (of u) := fun N hN i j => hu i j N hN
  exact ⟨_, this, (mark_iff this).1 h⟩

theorem markings_exist : SiegelZilberPink.GaloisMarkingExists :=
  SiegelZilberPink.ThetaGaloisAction.gal1 SiegelZilberPink.L1_holds SiegelZilberPink.L2_holds SiegelZilberPink.Bridge.base_holds SiegelZilberPink.Bridge.thetaPointConjugation_holds

theorem isConjugate_of_congr (hτ : τ ∈ upperHalfSpace _) (γ : SiegelZilberPink.Sp g) {N : ℕ} (h4 : 4 ∣ N)
    (h : Congr N γ.1 1 ∨ Congr N γ.1 (-1)) : ∃ u, IsConjugate 1 τ (SiegelZilberPink.act γ.1 τ) u ∧ Congr N u 1 := by
  have key (γ : SiegelZilberPink.Sp g) {τ} (hτ : τ ∈ upperHalfSpace _) (h : Congr 4 γ.1 1 ∨ Congr 4 γ.1 (-1)) :
      IsConjugate 1 τ (SiegelZilberPink.act γ.1 τ) (ofInt ProfiniteIntegerRing γ.1) :=
    (mark_iff fun _ _ => .refl _).1 ((SiegelZilberPink.ThetaGaloisAction.galoisMarkingComposition_holds_of_lemmas SiegelZilberPink.L1_holds SiegelZilberPink.L2_holds g).2 γ τ hτ h)
  have k := key γ hτ (h.imp (·.of_dvd h4) (·.of_dvd h4))
  rcases h with h | h
  · exact ⟨_, k, by simpa using congr_ofInt.2 h⟩
  · have k' := key ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ hτ (.inr (.refl _))
    have : SiegelZilberPink.toQ (-1 : SiegelZilberPink.Mat g ℤ) = -1 := by ext; simp [SiegelZilberPink.toQ, one_apply]
    rw [(SiegelZilberPink.L2_holds g).1, this, ((SiegelZilberPink.L2_holds g).2.2.1 τ).2] at k'
    refine ⟨_, k.mul k', ?_⟩
    rw [← ofInt_mul, ← ofInt_one (R := ProfiniteIntegerRing), congr_ofInt]
    simpa using h.mul (.refl (-1 : SiegelZilberPink.Mat g ℤ))

theorem exists_moduli_fin (hτ : τ ∈ upperHalfSpace _) {q : ℕ} (hq : 0 < q) :
    ∃ T : Set ℂ, T.Finite ∧ (∀ t ∈ T, IsModulus τ t) ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ t ∈ T, σ t = t) → ∃ u, IsConjugate σ τ τ u ∧ Congr q u 1 := by
  obtain ⟨M₁, p₁, h₁⟩ := markings_exist g
  obtain ⟨M₂, p₂, h₂⟩ := SiegelZilberPink.Bridge.base_holds g 1 one_pos
  obtain ⟨M, hM, d₁, d₂, d⟩ : ∃ M, 0 < M ∧ M₁ ∣ M ∧ M₂ ∣ M ∧ q ∣ M :=
    ⟨M₁ * M₂ * q, by positivity, ⟨M₂ * q, by ring⟩, ⟨M₁ * q, by ring⟩, by simp⟩
  have hN : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨h4, 𝒯, B⟩ := h₂ M hM d₂
  obtain ⟨c, hc⟩ : ∃ c, SiegelZilberPink.thetaNull₂ M τ c ≠ 0 := by
    obtain ⟨T, hT, h0⟩ := B.chi τ hτ
    exact (Finset.card_pos.1 (by rw [B.card T hT]; positivity)).imp (Finset.prod_ne_zero_iff.1 h0)
  refine ⟨insert (e (1 / (2 * M ^ 2 : ℕ))) (.range fun i => SiegelZilberPink.thetaNull₂ M τ i / SiegelZilberPink.thetaNull₂ M τ c),
    (Set.finite_range _).insert _, ?_⟩
  simp only [Set.forall_mem_insert, Set.forall_mem_range]
  refine ⟨⟨.inl ?_, fun i => .inr ⟨_, _, congrArg₂ _ (th_eq_ratTheta ..) (th_eq_ratTheta ..)⟩⟩,
    fun σ ⟨hζ, hσ⟩ => ?_⟩
  · rw [e, mul_one_div]
    exact (Complex.isPrimitiveRoot_exp _ hN.ne').isOfFinOrder hN.ne'
  obtain ⟨τ', U, hU, k, hk, hk'⟩ := h₁ M hM d₁ σ τ hτ
  obtain ⟨u, hu, h⟩ := exists_of_mark hU
  have hu₁ : Congr (2 * M ^ 2) u (ofInt ProfiniteIntegerRing 1) := by
    refine (hu _ hN).trans (congr_ofInt.2 ?_)
    rw [hk, ← SiegelZilberPink.ThetaGaloisAction.diagonalTwist_one]
    refine SiegelZilberPink.ThetaGaloisAction.Cg_dg_of_cast_eq (SiegelZilberPink.ThetaGaloisAction.ex_div_eq hN ?_)
    push_cast at hζ ⊢
    exact hk'.symm.trans hζ
  obtain ⟨κ, hκ, hv⟩ := h.eq
  have hnul (i) : σ (SiegelZilberPink.thetaNull₂ M τ i) = κ * SiegelZilberPink.thetaNull₂ M τ' i := by
    have := adelicTheta_eq τ' hM (fun j => (i j : ℕ)) hu₁
    simp only [one_mulVec, Int.cast_natCast] at this
    simp only [SiegelZilberPink.thetaNull₂, th_eq_ratTheta, hv, this]
  have hc' : SiegelZilberPink.thetaNull₂ M τ' c ≠ 0 := right_ne_zero_of_mul (hnul c ▸ (map_ne_zero σ).2 hc)
  obtain ⟨γ, hγ, he⟩ := B.sep τ' h.target τ hτ ⟨_, div_ne_zero hc hc', funext fun i => by
    have := hσ i
    rw [map_div₀, hnul, hnul] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp at this ⊢
    linear_combination -this⟩
  obtain ⟨v, h', hv₁⟩ := isConjugate_of_congr h.target γ (h4.mul_left 2) (B.cong γ hγ)
  rw [← he] at h'
  exact ⟨_, h'.mul h, by
    simpa using (hv₁.of_dvd (d.mul_left 2)).mul (hu₁.of_dvd ((d.pow two_ne_zero).mul_left 2))⟩

theorem IsConjugate.exists_endomorphism_fin (h : IsConjugate σ τ τ' u) {A} (hA : IsHom τ τ A) :
    ∃ A', IsHom τ' τ' A' ∧ u * ofInt ProfiniteIntegerRing A = ofInt ProfiniteIntegerRing A' * u := by
  obtain ⟨U, hU⟩ := exists_represents u
  obtain ⟨Δ, T, hΔ, h₁, h₂⟩ := SiegelZilberPink.ThetaGaloisAction.key_end (SiegelZilberPink.ThetaGaloisAction.datum SiegelZilberPink.L1_holds h.source)
    (SiegelZilberPink.ThetaGaloisAction.datum SiegelZilberPink.L1_holds h.target) (SiegelZilberPink.ThetaGaloisAction.mark_iff.1 ((mark_iff hU).2 h)).2.2 (φ := A) hA
  have h₃ : u * ofInt ProfiniteIntegerRing (Δ • A) = ofInt ProfiniteIntegerRing T * u := eq_of_forall_congr fun N hN => by
    refine ((hU N hN).mul (.refl _)).trans (.trans ?_ ((Congr.refl _).mul (hU N hN).symm))
    rw [← ofInt_mul, ← ofInt_mul, congr_ofInt]
    exact h₁ N hN
  rw [ofInt_smul, Matrix.mul_smul] at h₃
  obtain ⟨v, -, hv, -⟩ := h.exists_inverse
  have h₄ : ofInt ProfiniteIntegerRing T = (Δ : ProfiniteIntegerRing) • (u * ofInt ProfiniteIntegerRing A * v) := by rw [← Matrix.smul_mul, h₃, mul_assoc, hv, mul_one]
  choose A' hA' using fun i j => (intCast_dvd_iff (a := Δ) (b := T i j)).1 ⟨_, congrFun₂ h₄ i j⟩
  obtain rfl : T = Δ • of A' := Matrix.ext hA'
  refine ⟨of A', .of_smul h₂ hΔ, Matrix.ext fun i j => sub_eq_zero.1 (AbelianUniformBounds.P.CoherentResidues.two Δ _ hΔ ?_)⟩
  rw [ofInt_smul, Matrix.smul_mul] at h₃
  rw [zsmul_eq_mul, mul_sub, sub_eq_zero]
  exact congrFun₂ h₃ i j

end fin

section reindex
variable (f : n ≃ n')

omit [DecidableEq n] [DecidableEq n'] in
theorem reindex_mul {R : Type*} [CommRing R] (A B : Matrix n n R) :
    reindex f f (A * B) = reindex f f A * reindex f f B := by simp

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem ofInt_reindex {R : Type*} [CommRing R] (A : Matrix n n ℤ) :
    ofInt R (reindex f f A) = reindex f f (ofInt R A) := rfl

omit [Fintype n] [Fintype n'] in
theorem J_reindex (R : Type*) [CommRing R] : J n' R = reindex (f.sumCongr f) (f.sumCongr f) (J n R) := by
  ext (i | i) (j | j) <;> simp [J, one_apply]

theorem complexStructure_reindex (τ : Matrix n n ℂ) :
    complexStructure (reindex f f τ) = reindex (f.sumCongr f) (f.sumCongr f) (complexStructure τ) := by
  simp only [complexStructure, reindex_apply, ← submatrix_map, inv_submatrix_equiv, submatrix_mul_equiv]
  ext (i | i) (j | j) <;> rfl

theorem moebius_reindex (γ) (τ : Matrix n n ℂ) :
    moebius (reindex (f.sumCongr f) (f.sumCongr f) γ) (reindex f f τ) = reindex f f (moebius γ τ) := by
  have add (A B : Matrix n n ℂ) : reindex f f (A + B) = reindex f f A + reindex f f B := rfl
  simp only [moebius, denom, reindex_mul, ← inv_reindex, add]
  rfl

theorem isHom_reindex {τ τ' : Matrix n n ℂ} {A} :
    IsHom (reindex f f τ) (reindex f f τ') (reindex (f.sumCongr f) (f.sumCongr f) A) ↔ IsHom τ τ' A := by
  simp only [IsHom, complexStructure_reindex, ofInt_reindex, ← reindex_mul, EmbeddingLike.apply_eq_iff_eq]

omit [Fintype n] [Fintype n'] in
theorem Congr.reindex {R : Type*} [CommRing R] {q : ℕ} {u : Matrix n n R} (h : Congr q u 1) :
    Congr q (reindex f f u) 1 := fun i j => by simpa [one_apply] using h (f.symm i) (f.symm j)

end reindex

variable {τ τ' : Matrix n n ℂ} {u : Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing} {γ : Matrix (n ⊕ n) (n ⊕ n) ℤ}

omit [DecidableEq n] in
theorem exists_isConjugate (σ : ℂ ≃+* ℂ) (hτ : τ ∈ upperHalfSpace n) : ∃ τ' u, IsConjugate σ τ τ' u := by
  have f := Fintype.equivFin n
  obtain ⟨M, hM, h⟩ := markings_exist (Fintype.card n)
  obtain ⟨τ', U, h, -⟩ := h M hM dvd_rfl σ _ (reindex_mem_upperHalfSpace f hτ)
  obtain ⟨u, -, h⟩ := exists_of_mark h
  exact ⟨_, _, (reindex f f).symm_apply_apply τ ▸ h.reindex f.symm⟩

theorem exists_moduli (hτ : τ ∈ upperHalfSpace n) {q : ℕ} (hq : 0 < q) :
    ∃ T : Set ℂ, T.Finite ∧ (∀ t ∈ T, IsModulus τ t) ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ t ∈ T, σ t = t) → ∃ u, IsConjugate σ τ τ u ∧ Congr q u 1 := by
  have f := Fintype.equivFin n
  obtain ⟨T, hT, h₁, h₂⟩ := exists_moduli_fin (reindex_mem_upperHalfSpace f hτ) hq
  refine ⟨T, hT, fun t ht => Or.imp_right ?_ (h₁ t ht), fun σ hσ => ?_⟩
  · rintro ⟨y, z, h⟩
    rw [ratTheta_reindex, ratTheta_reindex] at h
    exact ⟨_, _, h⟩
  · obtain ⟨u, h, hu⟩ := h₂ σ hσ
    exact ⟨_, (reindex f f).symm_apply_apply τ ▸ h.reindex f.symm, hu.reindex _⟩

theorem IsConjugate.exists_endomorphism (h : IsConjugate σ τ τ' u) {A} (hA : IsHom τ τ A) :
    ∃ A', IsHom τ' τ' A' ∧ u * ofInt ProfiniteIntegerRing A = ofInt ProfiniteIntegerRing A' * u := by
  have f := Fintype.equivFin n
  have := (Matrix.reindex (f.sumCongr f) (f.sumCongr f)).surjective.exists.1
    ((h.reindex f).exists_endomorphism_fin ((isHom_reindex f).2 hA))
  simpa only [isHom_reindex, ofInt_reindex, ← reindex_mul, EmbeddingLike.apply_eq_iff_eq] using this

theorem Scales.mem_symplecticGroup (h : Scales 1 γ) : γ ∈ symplecticGroup n ℤ :=
  SymplecticGroup.mem_iff'.2 (by simpa using scales_iff.1 h)

theorem moebius_eq_of_commute (hτ : τ ∈ upperHalfSpace n) (hτ' : τ' ∈ upperHalfSpace n) (hγ : Scales 1 γ)
    (h : IsHom τ τ' γ) : moebius γ τ = τ' := by
  have f := Fintype.equivFin n
  have hs := (hγ.reindex f).mem_symplecticGroup
  obtain ⟨h₁, h₂⟩ := SiegelZilberPink.ThetaGaloisAction.complexStructure_act_int SiegelZilberPink.L2_holds ⟨_, hs⟩ (reindex_mem_upperHalfSpace f hτ)
  refine (reindex f f).injective ((moebius_reindex f γ τ).symm.trans ?_)
  exact (SiegelZilberPink.L1_holds _).2.1 h₁ (reindex_mem_upperHalfSpace f hτ')
    ((SiegelZilberPink.ThetaGaloisAction.isUnit_mr_of_det_ne_zero (SymplecticGroup.symplectic_det hs).ne_zero).mul_right_cancel
      (h₂.symm.trans ((isHom_reindex f).2 h)))

theorem eq_one_of_moebius_eq (hτ : τ ∈ upperHalfSpace n) (hγ : Scales 1 γ) (h : moebius γ τ = τ) {q : ℕ}
    (hq : 3 ≤ q) (hc : Congr q γ 1) : γ = 1 := by
  have f := Fintype.equivFin n
  obtain ⟨k, hk, h₁⟩ := AbcNumberFields.ThetaHeights.siegelFixedFiniteOrder_holds _ _ _ (hγ.reindex f).mem_symplecticGroup
    (reindex_mem_upperHalfSpace f hτ) ((moebius_reindex f γ τ).trans (by rw [h]))
  exact (reindex (f.sumCongr f) (f.sumCongr f)).injective
    ((AbcNumberFields.ThetaHeights.finiteOrderCongruentOne_holds _ _ q k hq hk h₁ (hc.reindex _)).trans (submatrix_one_equiv _).symm)

theorem complexStructure_spec (hτ : τ ∈ upperHalfSpace n) :
    complexStructure τ * complexStructure τ = -1 ∧ ((complexStructure τ)ᵀ * J n ℝ).PosDef := by
  have f := Fintype.equivFin n
  obtain ⟨h₁, h₂, h₃, -⟩ := (SiegelZilberPink.L1_holds _).1 _ (reindex_mem_upperHalfSpace f hτ)
  have hc : SiegelZilberPink.cx (reindex f f τ) = _ := complexStructure_reindex f τ
  rw [SiegelZilberPink.qf, ← eq_neg_of_add_eq_zero_left h₂, hc, J_reindex f, transpose_reindex, ← reindex_mul] at h₃
  rw [hc, ← reindex_mul] at h₁
  generalize f.sumCongr f = s at h₁ h₃
  exact ⟨(reindex s s).injective (h₁.trans (by simp [submatrix_neg])), by simpa using h₃.submatrix s.injective⟩

end MainClauses.AnabelianReciprocity.Forms.Siegel.Galois
