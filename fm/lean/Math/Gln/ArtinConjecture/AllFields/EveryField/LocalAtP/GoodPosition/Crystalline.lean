import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Eigenperiods.EigenrowInverse
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable [HasQuad K] {R : Type} [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R]
  [CompleteSpace R] (F : Frame K)

structure Splits (A : weil K → Matrix ν ν (Per p R)) (h : ν → ℤ) (k : ℕ) (X Y : Matrix ν ν (Per p R)) : Prop where
  col : ∀ w, A w * w.1 • X = algebraMap _ R (mono 1 (recip w)) ^ k • (X * .diagonal (A w).diag)
  row : ∀ w, .diagonal (A w).diag * w.1 • Y = algebraMap _ R (mono 1 (recip w)) ^ k • (Y * A w)
  mul : X * Y = Sen.lk R F (fun _ => 2 * k) • 1
  tri : ∀ i j, h i < h j → X i j = 0 ∧ Y i j = 0
  diag : ∀ i, X i i = Sen.lk R F (fun _ => k) ∧ Y i i = Sen.lk R F fun _ => k

theorem exists_perEquiv [NormedAlgebra C R] [Module.Finite C R] (h : IsHom p (algebraMap C R)) :
    ∃ e : R ⊗[C] Per p C ≃ₐ[R] Per p R, (∀ x, e (1 ⊗ₜ x) = Per.map h x) ∧ ∀ w x, e (periodTensorAction C R w x) = w • e x := by
  obtain ⟨e, he⟩ : ∃ e : R ⊗[C] Per p C →ₐ[R] Per p R, ∀ r x, e (r ⊗ₜ x) = r • Per.map h x := by
    let _ : Algebra C (Per p R) := ((algebraMap R _).comp (algebraMap C R)).toAlgebra
    have : IsScalarTower C R (Per p R) := .of_algebraMap_eq' rfl
    exact ⟨Algebra.TensorProduct.lift (Algebra.ofId R _) ⟨Per.map h, Per.map_algebraMap h⟩ fun _ _ => .all .., fun _ _ => rfl⟩
  refine ⟨.ofBijective e (CriticalPoints₂.bijective h e.toRingHom he), by simp [he], fun w x => ?_⟩
  induction x with
  | zero => simp
  | tmul r x => simp [periodTensorAction, he, smul_comm w r]
  | add x y a b => simp only [map_add, a, b, smul_add]

variable (hp : p ≠ 2)
include hp

theorem CriticalPoints₂.Tri.splits {A : weil K → Matrix ν ν (Per p R)} {h δ} (T : CriticalPoints₂.Tri A h δ) {κ : ℕ}
    (bd : ∀ i j (σ : Emb p K) (k : ℕ), wt ⇑(δ i / δ j) σ = k → k ≤ κ) : ∃ X Y, Splits F A h κ X Y := by
  choose x hx using T.col F hp bd
  choose y hy using T.row F hp bd
  refine ⟨(Matrix.of x)ᵀ, .of y, fun w => ?_, fun w => ?_, T.inverse F hp hx hy, fun i j k => ⟨(hx j).2.1 i k, (hy i).2.1 j k⟩,
    fun i => ⟨(hx i).1, (hy i).1⟩⟩ <;> ext i j
  · refine (congrFun ((hx j).2.2 w) i).trans ?_
    rw [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diag_apply, T.diag, ← Algebra.commutes, ← Algebra.smul_def, mul_smul]; rfl
  · rw [Matrix.diagonal_mul, Matrix.diag_apply, T.diag, ← Algebra.smul_def]; exact congrFun ((hy i).2.2 w) j

theorem exists_splits {A : weil K → Matrix ν ν (Per p R)} (c : Continuous A) (mul : ∀ v w, A (v * w) = A v * v.1 • A w)
    {h : ν → ℤ} (inj : h.Injective) (tri : ∀ w i j, h i < h j → A w i j = 0) {δ : ν → Kˣ →ₜ* Rˣ}
    (diag : ∀ w i, A w i i = algebraMap R _ (δ i (recip w)))
    (dom : ∀ i j, h j < h i → (∀ σ, Pos (δ i / δ j) σ) ∧ AvoidsH2Collisions (δ i / δ j) ∧ ∀ m, Avoids (δ i / δ j) (mono m)) :
    ∃ k X Y, Splits F A h k X Y := by
  have := Sen.char0 p R
  obtain ⟨κ, hκ⟩ := ((Set.finite_range fun x : ν × ν × Emb p K => wt ⇑(δ x.1 / δ x.2.1) x.2.2).preimage
    (Nat.cast_injective (R := R)).injOn).bddAbove
  exact ⟨κ, CriticalPoints₂.Tri.splits F hp ⟨c, mul, inj, tri, diag, dom⟩ fun i j σ k e => hκ ⟨(i, j, σ), e⟩⟩

variable {V : MatRep K.fixingSubgroup ν C} {h : ν → ℤ}

theorem IsOrd.exists_splits (o : IsOrd V h) {k : ℕ} (le : ∀ i j, h i - h j ≤ k) :
    ∃ X Y, Splits F (fun w => (V (weilToGalois w)).map (algebraMap C (Per p C))) h k X Y := (CriticalPoints₂.ord_tri o).splits F hp (CriticalPoints₂.ord_bd o le)

theorem IsOrd.exists_v2 (o : IsOrd V h) {i l : ν} (ne : i ≠ l) (ext : ∀ j, h l ≤ h j ∧ h j ≤ h i) :
    ∃ (f : Emb p K → cocycles (fun g => Matrix.of fun _ _ : Unit => V g i i / V g l l) →ₗ[C] C) (a : Emb p K → C), (∀ σ, f σ ≠ 0) ∧
      ∀ b, (∀ σ, f σ b ≠ a σ) → V2 (fun g => V g + .single i l (b.1 g () * V g l l)) l (h i - h l) := by
  obtain ⟨F⟩ := nonempty_frame K hp
  have lt : h l < h i := (ext i).1.lt_of_ne ((CriticalPoints₂.ord_inj o).ne ne.symm)
  obtain ⟨κ, hκ⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 lt.le)
  obtain ⟨x, xl, -, hx⟩ := (CriticalPoints₂.ord_tri o).col F hp (κ := κ) (CriticalPoints₂.ord_bd o fun a b => by have := ext a; have := ext b; omega) l
  let r : K.fixingSubgroup →ₜ* Matrix Unit Unit C :=
    { toFun g := .of fun _ _ => V g i i / V g l l
      map_one' := by ext; simp
      map_mul' a b := by ext; simp only [CriticalPoints₂.diag_eq_chG o]; simp [Matrix.mul_apply, mul_div_mul_comm]
      continuous_toFun := continuous_matrix fun _ _ => (o.cont.matrix_elem i i).div (o.cont.matrix_elem l l) (by simp [CriticalPoints₂.diag_eq_chG o]) }
  have dv (a b : Kˣ →ₜ* Cˣ) (u) : ((a / b) u : C) = a u / b u := Units.val_div_eq_div_val (a u) (b u)
  obtain ⟨-, two, av⟩ := CriticalPoints₂.pos_noH2_avoids_ch_div o i l lt
  obtain ⟨L, L0, hL⟩ := CriticalPoints₂.exists_log F hp (r := r) (κ := κ) (fun w => Matrix.ext fun _ _ => by
    rw [ofChar_apply, dv, ← CriticalPoints₂.diag_galK_eq_ch, ← CriticalPoints₂.diag_galK_eq_ch]; rfl) two av (by omega) fun σ => by rw [CriticalPoints₂.wt_ch_div, hκ, Int.cast_natCast]
  refine ⟨fun σ => (Sen.val F σ).toLinearMap ∘ₗ L, fun σ => Sen.val F σ (x i), fun σ => DFunLike.ne_iff.2 (L0 σ), fun b hb => ?_⟩
  specialize hL b
  change ∀ σ, Sen.val F σ (L b) ≠ Sen.val F σ (x i) at hb
  generalize L b = y at hb hL
  refine CriticalPoints₂.v2_of_val F (x - Pi.single i y) (fun w a => ?_) (fun w => by simp [ne, CriticalPoints₂.diag_galK_eq_ch o])
    fun σ => ⟨i, by simpa [sub_eq_zero] using (hb σ).symm⟩
  have e₁ : ∑ j, V (weilToGalois w) a j • w.1 • x j = (nrm C w ^ κ * V (weilToGalois w) l l) • x a := by rw [CriticalPoints₂.diag_galK_eq_ch o]; exact congrFun (hx w) a
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  rw [Fintype.sum_eq_single (f := fun j => Matrix.single i l _ a j • _) l fun j n => by simp [n.symm]]
  simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, e₁, hκ, zpow_natCast]
  rw [Fintype.sum_eq_single i fun j n => by simp [n]]
  obtain rfl | n := eq_or_ne i a
  · have e := congrArg ((V (weilToGalois w) l l * nrm C w ^ κ) • ·) (hL w)
    have xz : (Sen.xz C (fun _ : Emb p K => κ) (recip w) : C) = nrm C w ^ κ := CriticalPoints₂.xz_const ..
    beta_reduce at e
    rw [Sen.characterCoboundary_apply, dv, dv, ← CriticalPoints₂.diag_galK_eq_ch, ← CriticalPoints₂.diag_galK_eq_ch, xz, smul_sub, smul_smul, div_div,
      mul_div_cancel₀ _ (by rw [← xz, CriticalPoints₂.diag_galK_eq_ch o]; simp), ← Algebra.commutes, ← Algebra.smul_def] at e
    simp [ne, ne.symm, xl, (Sen.eigen_ellMonomial C F _ hp).smul, xz]
    generalize w.1 • y = z at e ⊢
    linear_combination (norm := module) -e
  · simp [n, n.symm, ne, o.tri _ a i ((ext a).2.lt_of_ne ((CriticalPoints₂.ord_inj o).ne n.symm)), mul_comm]

end ArtinAllFields.EF.LocalAtP
