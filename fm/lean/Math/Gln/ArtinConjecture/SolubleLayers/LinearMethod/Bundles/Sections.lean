import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.TaylorLeadingCoefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ClassicalPointExtension
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Sections
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Filter Chars Multivectors Function

section
open Matrix
variable {ι ρ ρ' B B' C : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Field C]
  {β : ρ → B} {β' : ρ' → B'} {z : Finset ι → (ρ → ρ ⊕ ρ) → C}

theorem span_range_eq_top {α : Type} {f : α → C} : Ideal.span (Set.range f) = ⊤ ↔ ∃ a, f a ≠ 0 :=
  ⟨fun h => by simpa using h.trans_ne top_ne_bot, fun ⟨a, n⟩ => Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨a, rfl⟩) n.isUnit⟩

theorem IsGauss.smul (h : IsGauss β z) (c : C) : IsGauss β fun J a => c ^ Fintype.card ρ * z J a := fun P hP => by
  let P' : Polynomial (MvPolynomial (Finset ι × Bal β) ℤ) := P.eval₂ (Int.castRingHom _) fun k => .X ^ Fintype.card ρ * .C (.X k)
  have mp {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (i i' x) : f (P.eval₂ i x) = P.eval₂ i' fun k => f (x k) :=
    (MvPolynomial.eval₂_comp_left ..).trans (by rw [Subsingleton.elim (f.comp i) i']; rfl)
  have ev {A : Type} [CommRing A] (x : _ → A) : P'.map (MvPolynomial.aeval x).toRingHom = P.eval₂ (Int.castRingHom _) fun k => .X ^ Fintype.card ρ * .C (x k) :=
    by refine (mp (Polynomial.mapRingHom (MvPolynomial.aeval (R := ℤ) x).toRingHom) (Int.castRingHom _) (Int.castRingHom _) _).trans ?_; simp
  have : P'.map (MvPolynomial.aeval fun k : Finset ι × Bal β => z k.1 k.2.1).toRingHom = 0 := Polynomial.ext fun n => (Polynomial.coeff_map ..).trans <|
    h _ fun A _ M N => (P'.coeff_map (MvPolynomial.aeval fun k : Finset ι × Bal β => minor M N k.1 k.2.1).toRingHom n).symm.trans (by
      rw [ev, ← Polynomial.coeff_zero n]; refine congrArg (fun q : Polynomial A => q.coeff n) ?_
      rw [← hP (Polynomial A) (M.map Polynomial.C) ((Polynomial.X : Polynomial A) • N.map Polynomial.C)]
      refine congrArg (P.eval₂ _) (funext fun k => ?_)
      rw [minor, RingHom.map_det, show (Polynomial.X : Polynomial A) ^ Fintype.card ρ = ∏ i : ι ⊕ ρ, i.elim 1 fun _ => .X by simp, ← det_mul_column, minor]
      congr 1; ext (i | i) j : 1 <;> simp)
  have := congrArg (Polynomial.evalRingHom c) this
  rw [ev, mp _ _ (algebraMap ℤ C), map_zero] at this
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, MvPolynomial.aeval_def] using this

omit [Fintype ι] [DecidableEq ι] in
theorem Cuts.smul [Nonempty ρ] {δ} {s : Bool → C} {A : Bool → _ → C} (h : Cuts β z δ fun t J => s t * A t J) (hs : ∀ t, s t ≠ 0) {c : C} (hc : c ≠ 0) :
    Cuts β (fun J a => c * z J a) (s true * s false * c ^ 2 * δ) A := by
  obtain ⟨H, b, d, e⟩ := h
  obtain ⟨u, hu⟩ : ∃ u : Bool → ρ → C, ∀ t, ∏ i, u t i = (s t * c)⁻¹ := ⟨fun t => Pi.mulSingle (Classical.arbitrary ρ) (s t * c)⁻¹, fun t => Fintype.prod_pi_mulSingle' ..⟩
  refine ⟨fun t => of fun i k => u t i * H t i k, fun t i k n => by simp [b t i k n], ?_, fun t J => ?_⟩
  · rw [show fromRows _ _ = of fun i k => Sum.elim (u true) (u false) i * fromRows (H true) (H false) i k by ext (i | i) k <;> rfl, det_mul_column, ← d]
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, hu]; field_simp [hs]
  · simp only [of_apply, Finset.prod_mul_distrib, hu, mul_mul_mul_comm _ _ c, ← Finset.mul_sum, ← e]; field_simp [hs]

variable (e : ρ' ≃ ρ) (hβ : ∀ i j, β' i = β' j ↔ β (e i) = β (e j))
include hβ

theorem IsGauss.reindex (h : IsGauss β z) : IsGauss β' fun J a => z J (e.arrowCongr (e.sumCongr e) a) := fun P hP => by
  let f (k : Finset ι × Bal β') : Finset ι × Bal β := (k.1, ⟨e.arrowCongr (e.sumCongr e) k.2.1, e.surjective.forall.2 fun i => by
    have := k.2.2 i; cases x : k.2.1 i <;> simpa [x, hβ] using this⟩)
  have := h (P.rename f) fun A _ M N => by
    let E := (Equiv.refl ι).sumCongr e
    rw [MvPolynomial.aeval_rename, ← hP A (M.submatrix id E) (N.submatrix (e.sumCongr e) E)]
    congr 2; ext k
    refine (det_submatrix_equiv_self E _).symm.trans (congrArg det ?_)
    ext (i | i) j <;> simp [E, f]
  rwa [MvPolynomial.aeval_rename] at this

omit [Fintype ι] [DecidableEq ι] in
theorem Cuts.reindex {δ A} (h : Cuts β z δ A) : Cuts β' (fun J a => z J (e.arrowCongr (e.sumCongr e) a)) δ A := by
  obtain ⟨H, b, d, eq⟩ := h
  refine ⟨fun t => (H t).submatrix e (e.sumCongr e), fun t i k n => b t _ _ (by cases k <;> exact (hβ _ _).not.1 n), ?_, fun t J => ?_⟩
  · rw [← d, ← det_submatrix_equiv_self (e.sumCongr e)]; congr 2; ext (i | i) j <;> rfl
  · rw [eq, ← (e.arrowCongr (e.sumCongr e)).sum_comp]
    exact Finset.sum_congr rfl fun a _ => by rw [← e.prod_comp]; simp
end

variable {p N : ℕ} [Fact p.Prime] {ι G G₁ C V : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]
  [CommGroup G₁] [TopologicalSpace G₁] [IsFiniteZpModule p G₁]
  [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [IsAlgClosed C] [IsScalarTower ℚ_[p] (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]

variable (N K) in
def basisEquiv : Slot N K ⊕ Slot N K ≃ Σ b : V × Fin N, Emb p (K b.1) :=
  .trans (β := Σ b : V × Fin N, Bool × Fin (half (K b.1)))
    ⟨Sum.elim (fun a => ⟨blockOf a, true, a.2.2⟩) fun a => ⟨blockOf a, false, a.2.2⟩, fun x => cond x.2.1 (.inl ⟨x.1.1, x.1.2, x.2.2⟩) (.inr ⟨x.1.1, x.1.2, x.2.2⟩),
      by rintro (a | a) <;> rfl, by rintro ⟨b, _ | _, j⟩ <;> rfl⟩ (.sigmaCongrRight fun b => .ofBijective _ (enum_bijective (K b.1)).1)

def embOf (b : V × Fin N) (k : Slot N K ⊕ Slot N K) : Emb p (K b.1) :=
  haveI : Nonempty (Emb p (K b.1)) := ⟨(K b.1).val⟩; invFun (Sigma.mk (β := fun b : V × Fin N => Emb p (K b.1)) b) (basisEquiv N K k)

variable {Fr : ∀ v, Blk.Frame (K v)} (Bd : ∀ v, Blk.Bd (Fr v))

open Classical in
theorem cuts_hPos {δ : Blocks N C K} (near : ∀ v i, Blk.Near (Bd v).c (δ v i)) (s : ∀ v i, Emb p (K v) → Blk.H (δ v i))
    (ne : ∀ v i, (Bd v).vol _ (s v i) ≠ 0) (Z : Finset ι → Multi δ) : Cuts blockOf (fun J a => Z J fun r => s r.1 r.2.1 (embOf (r.1, r.2.1) (a r)))
      (∏ b : V × Fin N, (Bd b.1).vol _ (s b.1 b.2)) fun t J => Z J (hPos Bd t δ) := by
  have ex (b : V × Fin N) : ∃ M : Matrix (Emb p (K b.1)) (Emb p (K b.1)) C, (Bd b.1).vol _ (s b.1 b.2) * M.det = 1 ∧
      ∀ σ, ∑ τ, M σ τ • s b.1 b.2 τ = (Bd b.1).h _ σ := by
    obtain ⟨h, eh⟩ := (Bd b.1).basis (near b.1 b.2)
    have v := ((Bd b.1).vol (δ b.1 b.2)).eq_smul_basis_det h
    rw [eh, (Bd b.1).vol_h (near _ _), one_smul] at v
    obtain ⟨li, sp⟩ := (h.is_basis_iff_det).2 (v ▸ ne b.1 b.2).isUnit
    rw [v, ← eh, ← Module.Basis.coe_mk li sp.ge]
    generalize Module.Basis.mk li sp.ge = t
    exact ⟨(t.toMatrix h).transpose, by rw [Matrix.det_transpose, h.det_apply, ← Matrix.det_mul]; simp, fun σ => t.sum_toMatrix_smul_self h σ⟩
  choose M d e using ex
  let H := (Matrix.blockDiagonal' M).submatrix (basisEquiv N K) (basisEquiv N K)
  have row (b σ) : ∑ k, Matrix.blockDiagonal' M ⟨b, σ⟩ (basisEquiv N K k) • s b.1 b.2 (embOf b k) = (Bd b.1).h _ σ := by
    have : Nonempty (Emb p (K b.1)) := ⟨σ⟩
    rw [← e, ← (basisEquiv N K).symm.sum_comp, Fintype.sum_sigma, Fintype.sum_eq_single b]
    · simp only [embOf, Equiv.apply_symm_apply, Matrix.blockDiagonal'_apply_eq,
        leftInverse_invFun (sigma_mk_injective (β := fun b : V × Fin N => Emb p (K b.1)) (i := b)) _]
    · intro c n; simp [Matrix.blockDiagonal'_apply_ne _ _ _ n.symm]
  refine ⟨fun t => cond t H.toRows₁ H.toRows₂, fun t i k n => ?_, ?_, fun t J => ?_⟩
  · have z (x y) (n : Sum.elim blockOf blockOf x ≠ Sum.elim blockOf blockOf y) : H x y = 0 :=
      Matrix.blockDiagonal'_apply_ne M (basisEquiv N K x).2 (basisEquiv N K y).2 (by cases x <;> cases y <;> exact n)
    cases t; exacts [z (.inr i) k n.symm, z (.inl i) k n.symm]
  · have : (Matrix.blockDiagonal' M).det = ∏ b, (M b).det := by
      let : LinearOrder (V × Fin N) := linearOrderOfSTO WellOrderingRel
      rw [(Matrix.blockTriangular_blockDiagonal' M).det_fintype]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype b).symm]
      congr 1; ext i j; exact Matrix.blockDiagonal'_apply_eq M b i j
    simp only [cond_true, cond_false, Matrix.fromRows_toRows, H, Matrix.det_submatrix_equiv_self, this, ← Finset.prod_mul_distrib, d, Finset.prod_const_one]
  · have : hPos Bd t δ = fun r => ∑ k, cond t H.toRows₁ H.toRows₂ r k • s r.1 r.2.1 (embOf (r.1, r.2.1) k) :=
      funext fun r => by cases t <;> exact (row (r.1, r.2.1) _).symm
    simp only [this, MultilinearMap.map_sum, MultilinearMap.map_smul_univ, smul_eq_mul]

theorem extends_of_pure [Fintype ι] [DecidableEq ι] [Nonempty (Slot N K)] (E : Edge p G) {β : Blocks N C K} {loc : ∀ v, (K v)ˣ →ₜ* G₁} {z}
    (an : IsAnalytic (C := C) β loc z) (hp : p ≠ 2) (χ₀ : Chars G₁ C) (π : G₁ →ₜ* G) {y : Finset ι → G₁ →ₜ* Multiplicative ℤ_[p]}
    (hy : ∀ J v u, y J (loc v u) = 1) (hl : ∀ v, Blk.IsLocal E (π.comp (loc v))) (ind : ∀ v, ∃ a b, Indep p (π (loc v a)) (π (loc v b)))
    {P g u : Chars G C → C} (hP : IsWeights E P) (hg : Chars.Hol g) (g0 : g ≠ 0) (hu : Chars.Hol u) (u0 : ∀ χ, u χ ≠ 0) {A : Chars G C → Bool → Finset ι → C}
    (H : ∀ᶠ χ in E.near C, g χ ≠ 0 → ∃ (Z : _ → Multi (blk β loc (χ₀ * χ.comp π))) (s : Bool → C), PureAt z y (χ₀ * χ.comp π) Z ∧ P χ ≠ 0 ∧
      s true * s false = P χ * u χ ∧ ∀ t J, Z J (hPos Bd t _) = s t * A χ t J) : Extends E (Fintype.card (Slot N K)) A := by
  classical
  have tw (χ : Chars G C) (v i) : blk β loc (χ₀ * χ.comp π) v i = Blk.twist (blk β loc χ₀ v i) (π.comp (loc v)) χ := by
    ext x; exact (mul_assoc (β v i x : C) (χ₀ (loc v x)) (χ (π (loc v x)))).symm
  have near : ∀ᶠ χ in E.near C, ∀ v i, Blk.Near (Bd v).c (blk β loc (χ₀ * χ.comp π) v i) := by
    simp only [tw, eventually_all]; exact fun v i => ((hl v).near (C := C) (blk β loc χ₀ v i) (Bd v).c).mono fun χ h => h _ fun u _ =>
      mul_comm (blk β loc χ₀ v i u : C) (χ (π (loc v u)))
  refine ⟨P, hP, _, H.and near, fun ϖ h0 h1 q hq => ?_⟩
  have af := affinoid_ball (p := p) (G := G) (C := C) h1
  let T {f : Chars G C → C} (h : Approx (Chars.ball C .univ ‖ϖ‖) f) : tateAlg (Chars.ball C (.univ : Set G) ‖ϖ‖) := ⟨(f ·), (mem_tateAlg af).2 ⟨f, h, fun _ => rfl⟩⟩
  obtain ⟨⟨x, hx⟩, qx, off⟩ := exists_off h0 h1 (blk β loc χ₀) (loc := fun v => π.comp (loc v)) ind hq
  have off (v i) : Blk.Off (blk β loc (χ₀ * x.comp π) v i) := by rw [tw]; exact off v i
  have sec (v i) : ∃ (s : Emb p (K v) → ∀ χ : Chars G C, Blk.H (blk β loc (χ₀ * χ.comp π) v i)) (d n : Chars G C → C),
      (∀ σ, Blk.IsSec (monomials G C) (Chars.ball C .univ ‖ϖ‖) (s σ)) ∧ Approx (Chars.ball C .univ ‖ϖ‖) d ∧ Approx (Chars.ball C .univ ‖ϖ‖) n ∧ d x ≠ 0 ∧ n x ≠ 0 ∧
      ∀ χ ∈ Chars.ball C .univ ‖ϖ‖, d χ ≠ 0 → d χ * (Bd v).vol _ (s · χ) = n χ := by
    have fam : Blk.IsFam (monomials G C) (Chars.ball C .univ ‖ϖ‖) fun χ => blk β loc (χ₀ * χ.comp π) v i := by simp only [tw]; exact Blk.isFam_twist af _ _
    obtain ⟨b, hb⟩ := span_range_eq_top.1 ((Bd v).span_vol (off v i))
    choose s hs e using fun σ => fam.exists_sec hp hx (off v i).2 (b σ)
    obtain ⟨_, d, hd, o, vol⟩ := fam.exists_vol hp (Bd v)
    obtain ⟨j, hj⟩ := span_range_eq_top.1 ((o x hx).1 (off v i))
    obtain ⟨n, hn, eq⟩ := vol s hs j
    exact ⟨s, d j, n, hs, approx_iff.2 (hd j), approx_iff.2 hn, hj, eq x hx (off v i) ▸ mul_ne_zero hj (by simpa only [e] using hb),
      fun χ m k => eq χ m ((o χ m).2 (span_range_eq_top.2 ⟨j, k⟩))⟩
  choose s d n hs hd hn d0 n0 vol using sec
  choose c hc c0 lead using fun J => approx_lead h0 h1 an hp χ₀ π (Fintype.card ι) (hy J) hx off
  choose f hf lead using fun J (a : Slot N K → _) => lead J (fun χ r => s r.1 r.2.1 (embOf (r.1, r.2.1) (a r)) χ) fun _ => hs _ _ _
  let Δ := ∏ b : V × Fin N, T (hd b.1 b.2)
  let m := Δ * ∏ J, T (hc J)
  have mr : m ∣ m ^ Fintype.card (Slot N K) := dvd_pow_self _ Fintype.card_ne_zero
  have mx : m.1 ⟨x, hx⟩ ≠ 0 := by simp [m, Δ, T, Finset.prod_eq_zero_iff, d0, c0]
  choose k hk using fun J => ((Finset.dvd_prod_of_mem (fun J => T (hc J)) (Finset.mem_univ J)).mul_left Δ).trans mr
  obtain ⟨l, hl⟩ := ((dvd_mul_right Δ _).trans mr).pow two_ne_zero
  have hl (χ) : (m.1 χ ^ Fintype.card (Slot N K)) ^ 2 = (∏ b : V × Fin N, d b.1 b.2 χ) * l.1 χ := congr(($hl).1 χ).trans (by simp [Δ, T])
  clear_value m
  obtain ⟨δ, hδ⟩ : ∃ δ : tateAlg (Chars.ball C (.univ : Set G) ‖ϖ‖), ∀ χ, δ.1 χ = u χ * l.1 χ * ∏ b : V × Fin N, n b.1 b.2 χ :=
    ⟨T (hu _ af) * l * ∏ b : V × Fin N, T (hn b.1 b.2), by simp [T]⟩
  have δx : δ.1 ⟨x, hx⟩ ≠ 0 := (hδ _).trans_ne (mul_ne_zero (mul_ne_zero (u0 _) (right_ne_zero_of_mul ((hl _).symm.trans_ne (pow_ne_zero _ (pow_ne_zero _ mx)))))
    (Finset.prod_ne_zero_iff.2 fun _ _ => n0 _ _))
  let e := (Fintype.equivFin (Slot N K)).symm
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin _ → Fin (Fintype.card (Slot N K)), ∀ i j, γ i = γ j ↔ blockOf (e i) = blockOf (e j) :=
    ⟨fun i => (Quotient.mk (Setoid.ker (blockOf ∘ e)) i).out, fun _ _ => Quotient.out_inj.trans Quotient.eq⟩
  have := tateAlg.isDomain (p := p) G h0 h1
  refine ⟨γ, fun J a => k J * T (hf J (e.arrowCongr (e.sumCongr e) a)), δ, T (hg _ af) * (m * δ), fun dv => δx ?_,
    mul_ne_zero (fun eq => g0 (funext ?_)) (mul_ne_zero (fun eq => mx (by simp [eq])) fun eq => δx (by simp [eq])), fun χ ne H => ?_⟩
  · obtain ⟨w, eq⟩ := dv; simp [eq, qx]
  · exact hg.eq_zero (p := p) (.of_mem (tiny_basis.mem_of_mem (norm_pos_iff.2 h0))) 1 fun η m => (congrArg g (one_mul η)).trans congr(($eq).1 ⟨η, m⟩)
  obtain ⟨H, near⟩ := H
  obtain ⟨gχ, mχ, δχ⟩ : g χ ≠ 0 ∧ m.1 χ ≠ 0 ∧ δ.1 χ ≠ 0 := (mul_ne_zero_iff.1 ne).imp id mul_ne_zero_iff.1
  obtain ⟨Z, t, pure, Pχ, bal, val⟩ := H gχ
  have vol (v i) := vol v i χ χ.2 (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul ((hl χ).symm.trans_ne (pow_ne_zero _ (pow_ne_zero _ mχ)))) (v, i) (Finset.mem_univ _))
  have cut := cuts_hPos Bd near (fun v i σ => s v i σ χ) (fun v i => right_ne_zero_of_mul ((vol v i).trans_ne
    (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul (hδ χ ▸ δχ)) (v, i) (Finset.mem_univ _)))) Z
  have eq (J a) : (k J * T (hf J a)).1 χ = m.1 χ ^ Fintype.card (Slot N K) * Z J fun r => s r.1 r.2.1 (embOf (r.1, r.2.1) (a r)) χ := by
    rw [show m.1 χ ^ _ = c J χ * (k J).1 χ from congr(($(hk J)).1 χ), mul_right_comm, ← lead J a χ χ.2 _ (pure.lead J _)]; exact mul_comm ((k J).1 χ) _
  have t0 := mul_ne_zero_iff.1 (bal.trans_ne (mul_ne_zero Pχ (u0 _)))
  simp only [val] at cut
  simp only [eq]
  have ga := ((pure.gauss fun v i k => s v i (embOf (v, i) k) χ).smul (m.1 χ)).reindex e hγ
  have cut := (cut.smul (Bool.rec t0.2 t0.1) (pow_ne_zero (Fintype.card (Slot N K)) mχ)).reindex e hγ
  rw [show t true * t false * _ * _ = P χ * δ.1 χ by simp only [hδ, hl, bal, ← vol, Finset.prod_mul_distrib]; ring] at cut
  with_reducible exact ⟨ga, cut⟩

end ArtinSoluble.L.LagrangianBundles
