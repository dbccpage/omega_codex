import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VectorBundleRank
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusSheaf
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk.SecAux

section Matrices
open Matrix
variable {R b c : Type} [CommRing R] [Fintype b] [Fintype c] [DecidableEq b] [DecidableEq c]
theorem exists_minors (d : Matrix c b R) (e : Matrix c c R) (ee : e * e = e) (ed : e * d = d) :
    ∃ (ι : Type) (_ : Fintype ι) (Δ : ι → R) (Y : ι → Matrix b c R), (∀ i, d * Y i = Δ i • e) ∧
      ∀ (S : Type) [CommRing S] (f : R →+* S) (X : Matrix b c S), d.map f * X = e.map f → ∃ a : ι → S, ∑ i, a i * f (Δ i) = 1 := by
  let D := fromCols d (1 - e)
  have (I : c → b ⊕ c) : ∃ Y : Matrix b c R, d * Y = (D.submatrix id I).det • e := by
    obtain ⟨Z, h⟩ : ∃ Z : Matrix (b ⊕ c) c R, e * D * Z = (D.submatrix id I).det • e :=
      ⟨(1 : Matrix (b ⊕ c) (b ⊕ c) R).submatrix id I * (D.submatrix id I).adjugate, by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, show D * (1 : Matrix (b ⊕ c) (b ⊕ c) R).submatrix id I = D.submatrix id I by
          ext; simp only [mul_apply, submatrix_apply, id, one_apply, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq'], mul_adjugate]; simp⟩
    rw [← Z.fromRows_toRows, mul_fromCols, fromCols_mul_fromRows] at h
    exact ⟨Z.toRows₁, by simpa [ed, mul_sub, ee] using h⟩
  choose Y hY using this
  refine ⟨_, inferInstance, _, Y, hY, fun S _ f X h => ?_⟩
  obtain ⟨Z, h⟩ : ∃ Z : Matrix (b ⊕ c) c S, D.map f * Z = 1 :=
    ⟨fromRows X 1, by simp [D, fromCols_map, fromCols_mul_fromRows, h, Matrix.map_sub]⟩
  refine ⟨fun I => ∏ i, Z (I i) i, Eq.trans ?_ ((congrArg det h).trans det_one)⟩
  simp only [det_apply', mul_apply, Fintype.prod_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp [Finset.prod_mul_distrib]; ring

theorem adjugate_ne_zero {C : Type} [Field C] [Nonempty c] (A : Matrix c c C) (w : c → C) (h : ∀ v, A *ᵥ v = 0 → ∃ t : C, t • w = v) :
    A.adjugate ≠ 0 := fun e => by
  obtain ⟨i, hi⟩ : ∃ i, w i = 0 → w = 0 := by
    by_contra! k; exact (k (Classical.arbitrary c)).2 (funext fun i => (k i).1)
  have : IsUnit A := mulVec_surjective_iff_isUnit.1 fun y => by
    obtain ⟨v, v0, hv⟩ := (exists_mulVec_eq_zero_iff (M := A.updateCol i y)).2 (by rw [← cramer_apply, cramer_eq_adjugate_mulVec, e]; simp)
    replace hv : A *ᵥ Function.update v i 0 + v i • y = 0 := by
      rw [← hv]; ext j
      simp only [mulVec, dotProduct, Pi.add_apply, Fintype.sum_eq_sum_compl_add i]
      simp +contextual [mul_comm, Finset.sum_congr rfl fun k (h : k ∈ ({i}ᶜ : Finset c)) =>
        show A j k * Function.update v i 0 k = A.updateCol i y j k * v k by simp_all]
    have : v i ≠ 0 := fun k => v0 <| by
      obtain ⟨t, rfl⟩ := h v (by rw [← k, Function.update_eq_self, k] at hv; simpa using hv)
      exact smul_eq_zero.2 ((mul_eq_zero.1 k).imp_right hi)
    exact ⟨-(v i)⁻¹ • Function.update v i 0, by rw [mulVec_smul, eq_neg_of_add_eq_zero_left hv]; simp [this]⟩
  exact (A.isUnit_iff_isUnit_det.1 this).ne_zero (by simpa [e] using A.mul_adjugate.symm)
end Matrices

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R S C : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  (F : Frame K) {δ δ' δ'' : Kˣ →ₜ* Rˣ} {σ : Emb p K} {k j m : Emb p K → ℕ} {f : R →+* S} {η η' : Kˣ →ₜ* Sˣ} {n i : ℕ}

variable (p C) in
theorem exists_quot {a : R} (h : ¬ IsUnit a) : ∃ (S : Type) (_ : NormedCommRing S) (_ : NormedAlgebra (PadicAlgCl p) S)
    (_ : NormOneClass S) (_ : IsUltrametricDist S) (_ : CompleteSpace S) (f : R →+* S), IsLin p f ∧ Continuous f ∧
    Function.Surjective f ∧ f a = 0 ∧ ∀ e : R →+* C, Continuous e → e a = 0 → ∃ g : S →+* C, Continuous g ∧ ∀ r, g (f r) = e r := by
  let I := (Ideal.span {a}).closure
  have : IsClosed (I : Set R) := isClosed_closure
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (Ideal.closure_ne_top _ (Ideal.span_singleton_ne_top h))
  refine ⟨R ⧸ I, inferInstance, inferInstance, ⟨((Ideal.Quotient.norm_mk_le I 1).trans norm_one.le).antisymm (one_le_norm_one _)⟩,
    .isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => le_of_forall_pos_lt_add fun ε hε => ?_, inferInstance,
    Ideal.Quotient.mk I, fun _ => rfl, continuous_quot_mk, Ideal.Quotient.mk_surjective,
    Ideal.Quotient.eq_zero_iff_mem.2 (subset_closure (Ideal.mem_span_singleton_self a)), fun e c k => ?_⟩
  · obtain ⟨x, rfl, hx⟩ := Ideal.Quotient.norm_mk_lt x hε
    obtain ⟨y, rfl, hy⟩ := Ideal.Quotient.norm_mk_lt y hε
    rw [← map_add, ← max_add_add_right]
    exact ((Ideal.Quotient.norm_mk_le I _).trans (IsUltrametricDist.norm_add_le_max x y)).trans_lt (max_lt_max hx hy)
  exact ⟨Ideal.Quotient.lift I e (closure_minimal ((Ideal.span_singleton_le_iff_mem (RingHom.ker e)).2 k) (isClosed_eq c continuous_const)),
    continuous_quot_lift _ c, fun _ => rfl⟩

theorem exists_up (δ : Kˣ →ₜ* Rˣ) (k : Emb p K → ℕ) : ∃ δ', Shift k δ' δ := ⟨δ * ∏ σ, emb R σ ^ k σ, fun u => by
  let e : (Kˣ →ₜ* Rˣ) →* R := ⟨⟨fun δ => δ u, rfl⟩, fun _ _ => rfl⟩
  rw [show ∀ δ : Kˣ →ₜ* Rˣ, (δ u : R) = e δ from fun _ => rfl]
  simp only [map_mul, map_prod, map_pow]; rfl⟩
theorem shift_sub (h : Shift k δ' δ) (h' : Shift m δ'' δ) (e : m = k + j) : Shift j δ'' δ' := fun u => by
  simp only [h u, h' u, e, Pi.add_apply, pow_add, Finset.prod_mul_distrib, map_mul, mul_assoc]
theorem exists_spec (h : Shift k δ' δ) (l : IsLin p f) (c : Continuous f) : ∃ η η', Spec f δ η ∧ Spec f δ' η' ∧ Shift k η' η :=
  ⟨_, _, (l.isHom c).spec δ, (l.isHom c).spec δ', fun u => by rw [push_apply, push_apply, h u, map_mul, l]⟩
theorem mono_add (a b : Emb p K → ℤ) (u : Kˣ) : mono (a + b) u = mono a u * mono b u := by
  simp [mono, ← Finset.prod_mul_distrib, zpow_add₀]


variable (hp : p ≠ 2)
include hp
theorem exp_zero (h : wt δ σ = (0 : ℕ)) : F.exp δ σ = 0 := by
  obtain ⟨s, c, k, e⟩ := F.exists_isPolar hp h
  rw [← one_smul R (F.exp δ σ), ← e, ← F.cls_isPolar hp h k, cls_eq_zero (F.isPolar_mem hp k)]
  exact ⟨fun _ => s, funext₂ fun w _ => by simpa [cob_apply, tw_apply] using (k w).symm⟩

open Classical in
theorem ker_single [Nontrivial R] (h : Shift (Pi.single σ n) δ' δ) (hi : i < n) (w : wt δ σ + i = 0) :
    Pos δ' σ ∧ LinearMap.ker (F.shift h) ≤ R ∙ F.exp δ' σ := by
  refine ⟨⟨n - i, by omega, by rw [h.wt_eq, Nat.cast_sub hi.le, Pi.single_eq_same]; linear_combination w⟩, ?_⟩
  rw [F.ker_shift hp h]
  · refine Submodule.span_mono ?_
    rintro _ ⟨τ, ⟨a, b⟩, rfl⟩
    exact congrArg (F.exp δ') (by_contra fun e => b (by simpa [Pos, h.wt_eq, e] using a))
  intro τ j hj
  obtain rfl : τ = σ := by_contra fun e => by simp [e] at hj
  refine (eq_or_ne j i).imp (by rintro rfl; exact w) fun e => ?_
  convert (sub_ne_zero.2 (Nat.cast_injective.ne e) : (j - i : PadicAlgCl p) ≠ 0).isUnit.map (algebraMap _ R) using 1
  rw [map_sub, map_natCast, map_natCast]; linear_combination w

theorem range_inf {ξ : Kˣ →ₜ* Rˣ} (h : Shift k δ' δ) (h' : Shift j δ'' δ) (e : Shift (k + j) ξ δ) (d : ∀ σ, k σ = 0 ∨ j σ = 0)
    {x y} (q : F.shift h x = F.shift h' y) : ∃ z, F.shift e z = F.shift h x := by
  have sc {k} {δ' δ : Kˣ →ₜ* Rˣ} (h : Shift k δ' δ) : (∀ w x, (∏ σ, F.ell R σ ^ k σ) • tw (ofChar δ') w x = tw (ofChar δ) w ((∏ σ, F.ell R σ ^ k σ) • x)) ∧
      ∀ c ∈ Z1 (ofChar δ'), (∏ σ, F.ell R σ ^ k σ) • c ∈ Z1 (ofChar δ) ∧ F.shift h (cls _ c) = cls _ ((∏ σ, F.ell R σ ^ k σ) • c) := by
    have v (a : Per p R) (x : Unit → Per p R) : a • x = (Matrix.of fun _ _ => a) *ᵥ x := by ext; simp [Matrix.mulVec, dotProduct]
    have v' (a : Per p R) (c : weil K → Unit → Per p R) : a • c = fun w => (Matrix.of fun _ _ => a) *ᵥ c w := funext fun w => v a (c w)
    simp only [v, v']
    exact ⟨(F.isPeriod h).mor.comm, fun c hc => ⟨(F.isPeriod h).mem hc, (F.isPeriod h).mul_cls hc⟩⟩
  obtain ⟨u, v, uv⟩ : IsCoprime (∏ σ, F.ell R σ ^ k σ) (∏ σ, F.ell R σ ^ j σ) := .prod_left fun σ _ => .prod_right fun τ _ => by
    obtain rfl | e := eq_or_ne σ τ
    · obtain e | e := d σ <;> simp only [e, pow_zero, isCoprime_one_left, isCoprime_one_right]
    · exact (F.isCoprime_ell hp σ e).pow
  have reg : IsLeftRegular (∏ σ, F.ell R σ ^ j σ) := .prod fun σ _ => .pow _ (F.isClosedEmbedding_mul hp σ).injective
  have g := shift_sub h e rfl
  obtain ⟨A, B, D⟩ := And.intro (sc h) (And.intro (sc h') (sc g))
  clear sc
  generalize ∏ σ, F.ell R σ ^ k σ = a, ∏ σ, F.ell R σ ^ j σ = b at *
  obtain ⟨x, hx, rfl⟩ := Coh.exists_cls x
  obtain ⟨y, hy, rfl⟩ := Coh.exists_cls y
  rw [(A.2 x hx).2, (B.2 y hy).2, cls_eq_iff (A.2 x hx).1 (B.2 y hy).1] at q
  obtain ⟨s, hs⟩ := q
  have x' := sub_mem hx (cob_mem (ofChar δ') (u • s))
  have y' := add_mem hy (cob_mem (ofChar δ'') (v • s))
  obtain ⟨z, hc, hz⟩ : ∃ z : weil K → Unit → Per p R, Continuous z ∧ b • z = x - cob (ofChar δ') (u • s) := by
    refine ⟨_, (x'.1.const_smul v).add (y'.1.const_smul u), funext₂ fun w i => ?_⟩
    have t : a • tw (ofChar δ') w (u • s) + b • tw (ofChar δ'') w (v • s) = tw (ofChar δ) w s := by
      rw [A.1, B.1, ← map_add, smul_smul, smul_smul, ← add_smul, mul_comm a, mul_comm b, uv, one_smul]
    replace t := congrFun t i
    replace hs := congrFun₂ hs w i
    simp only [cob_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at t hs ⊢
    linear_combination u * t + u * hs + (x w i - tw (ofChar δ') w (u • s) i) * uv
  have mz : z ∈ Z1 (ofChar ξ) := ⟨hc, fun v w => funext fun i => reg <| by
    have := x'.2 v w
    simp only [← hz, Pi.smul_apply, ← D.1, ← smul_add] at this
    exact congrFun this i⟩
  refine ⟨cls _ z, ?_⟩
  rw [← F.shift_shift h g e, (D.2 z mz).2, hz, (cls_eq_iff hx x').2 ⟨u • s, (sub_sub_cancel _ _).symm⟩]

variable [HasQuad K]
variable (S) in
theorem exists_span (δ : Kˣ →ₜ* Rˣ) : ∃ (N : ℕ) (s : Fin N → H δ), ∀ (f : R →+* S) η (h : Spec f δ η), IsLin p f → AvoidsH2Collisions η →
    Submodule.span S (.range fun i => h.map (s i)) = ⊤ := by
  obtain ⟨M, -, hM⟩ := exists_model hp δ
  obtain ⟨ι, _, Δ, Y, hY, hΔ⟩ := exists_minors M.d₁ M.e M.e_e M.e_d
  let P (i) : Matrix (Fin M.b) (Fin M.b) R := Δ i • 1 - Y i * M.d₁
  have hP (i) : M.d₁ * P i = 0 := by simp [P, Matrix.mul_sub, ← Matrix.mul_assoc, hY, M.e_d]
  let z {S : Type} [CommRing S] (f : R →+* S) (i : ι × Fin M.b) : LinearMap.ker (M.d₁.map f).mulVecLin :=
    ⟨fun j => f (P i.1 j i.2), funext fun j => by simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrArg (fun A => f (A j i.2)) (hP i.1)⟩
  refine ⟨_, fun i => M.κ (.refl _) (z _ ((Fintype.equivFin _).symm i)), fun f η h l o => eq_top_iff.2 fun x _ => ?_⟩
  obtain ⟨X, hX⟩ := (hM S f η h l).2 o
  obtain ⟨a, ha⟩ := hΔ S f X hX
  obtain ⟨x, rfl⟩ := M.surj h.over x
  have (i : ι) : f (Δ i) • x = ∑ j, x.1 j • z f (i, j) := by
    have e : (P i).map f = f (Δ i) • 1 - (Y i).map f * M.d₁.map f := by ext; simp [P, Matrix.mul_apply, Matrix.one_apply, apply_ite f]
    have : f (Δ i) • x.1 = (P i).map f *ᵥ x.1 := by
      rw [e, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, show M.d₁.map f *ᵥ x.1 = 0 from x.2]; simp [Matrix.smul_mulVec]
    ext j; simpa [z, Matrix.mulVec, dotProduct, mul_comm] using congrFun this j
  rw [← one_smul S x, ← ha]
  simp only [Finset.sum_smul, mul_smul, this, map_sum, map_smul]
  refine sum_mem fun i _ => Submodule.smul_mem _ _ (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fintype.equivFin _ (i, j), ?_⟩))
  simp only [Equiv.symm_apply_apply]
  exact M.map_κ _ h.over h.over rfl _ _ fun _ => rfl

theorem exists_chart {f : R →+* C} {η} (h : Spec f δ η) (l : IsLin p f) (o : Off η) : ∃ (g : R) (s : Emb p K → H δ)
    (d : H δ →ₗ[R] Emb p K → R) (b : Module.Basis (Emb p K) C (H η)), f g ≠ 0 ∧ (∀ x, g • x = ∑ σ, d x σ • s σ) ∧ ∀ σ, b σ = h.map (s σ) := by
  obtain ⟨N, g, s, d, a, b⟩ := exists_charts hp δ
  obtain ⟨i, hi⟩ : ∃ i, f (g i) ≠ 0 := by simpa using ((b C f η h l).1.1 o).trans_ne top_ne_bot
  obtain ⟨b, hb⟩ := (b C f η h l).2 i hi.isUnit
  exact ⟨_, _, _, b, hi, a i, hb⟩

theorem exists_adj (e : Shift k δ' δ) (o : Off δ) (o' : Off δ') {f : R →+* C} {η η'} (h : Spec f δ η) (h' : Spec f δ' η') (l : IsLin p f)
    (e' : Shift k η' η) {w} (hw : LinearMap.ker (F.shift e') ≤ C ∙ w) : ∃ t s, F.shift e t = wtPoly δ k • s ∧ h'.map t ≠ 0 := by
  classical
  obtain ⟨g, s, d, -, g0, hd, -⟩ := exists_chart hp h l (o.map h l)
  obtain ⟨-, x, -, b, -, -, hb⟩ := exists_chart hp h' l (o'.map h' l)
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Emb p K) (Emb p K) R, ∀ σ τ, d (F.shift e (x τ)) σ = A σ τ := ⟨_, fun _ _ => rfl⟩
  obtain ⟨c, hc⟩ : wtPoly δ k ∣ A.det := by
    obtain ⟨v, hv⟩ := F.exists_det_shift hp e o o'
    refine ⟨_, Eq.trans ?_ (hv (Matrix.detRowAlternating.compLinearMap d) x)⟩
    rw [← A.det_transpose]; exact congrArg Matrix.det (funext₂ fun _ _ => (hA _ _).symm)
  have lin {R P : Type} [CommRing R] [AddCommGroup P] [Module R P] {g : R} {y s : Emb p K → P} (A : Matrix (Emb p K) (Emb p K) R)
      (h : ∀ τ, g • y τ = ∑ σ, A σ τ • s σ) (v : Emb p K → R) : g • ∑ τ, v τ • y τ = ∑ σ, (A *ᵥ v) σ • s σ := by
    simp only [Finset.smul_sum, smul_comm g (v _), h, Matrix.mulVec, dotProduct, Finset.sum_smul, mul_comm (A _ _), mul_smul]
    exact Finset.sum_comm
  replace hd (τ) : g • F.shift e (x τ) = ∑ σ, A σ τ • s σ := by simp only [hd, hA]
  have : Nonempty (Emb p K) := ⟨K.val⟩
  have := adjugate_ne_zero (f.mapMatrix A) (b.equivFun w) fun v hv => by
    have := lin (f.mapMatrix A) (g := f g) (y := fun τ => F.shift e' (b τ)) (s := fun σ => h.map (s σ))
      (fun τ => by simpa [F.map_shift h h' l e e', hb] using congrArg h.map (hd τ)) v
    rw [hv] at this
    refine (Submodule.mem_span_singleton.1 (@hw (b.equivFun.symm v) (by simpa [g0] using this))).imp fun t ht => ?_
    rw [← map_smul, ht, LinearEquiv.apply_symm_apply]
  rw [← f.map_adjugate, Ne, ← Matrix.ext_iff] at this
  push Not at this
  obtain ⟨σ, τ, ne⟩ := this
  refine ⟨g • ∑ σ, A.adjugate σ τ • x σ, c • s τ, ?_, fun z => ne ?_⟩
  · have (σ : Emb p K) : (A *ᵥ fun σ => A.adjugate σ τ) σ = _ := congrFun₂ A.mul_adjugate σ τ
    simp only [map_smul, map_sum, lin A hd, this]
    simp [Matrix.one_apply, hc, mul_smul]
  · exact Fintype.linearIndependent_iff.1 b.linearIndependent (fun σ => f (A.adjugate σ τ)) (by simpa [g0, hb] using z) σ

open Classical in
variable (C) in
theorem exists_exp (e : Shift (Pi.single σ n) δ' δ) (o : Off δ) (o' : Off δ') (hi : i < n) : ∃ t s, F.shift e t = (wt δ σ + i) • s ∧
    ∀ (f : R →+* C) η (h : Spec f δ' η), IsLin p f → f (wt δ σ + i) = 0 → h.map t = F.exp η σ := by
  by_cases u : IsUnit (wt δ σ + i)
  · exact ⟨0, 0, by simp, fun f _ _ _ h => ((u.map f).ne_zero h).elim⟩
  obtain ⟨S, _, _, _, _, _, q, l, c, su, q0, hq⟩ := exists_quot p C u
  obtain ⟨η, η', h, h', e'⟩ := exists_spec e l c
  have := NormOneClass.nontrivial (G := S)
  have w : wt η σ + i = 0 := by simpa [h.wt_eq l] using q0
  obtain ⟨pos, ker⟩ := ker_single F hp e' hi w
  let J : Ideal S :=
    { carrier := {a | ∃ t s, F.shift e t = (wt δ σ + i) • s ∧ h'.map t = a • F.exp η' σ}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := fun ⟨t, s, a, b⟩ ⟨t', s', a', b'⟩ => ⟨t + t', s + s', by rw [map_add, a, a', smul_add], by rw [map_add, b, b', add_smul]⟩
      smul_mem' := fun r _ ⟨t, s, a, b⟩ => by
        obtain ⟨r, rfl⟩ := su r
        exact ⟨r • t, r • s, by rw [map_smul, a, smul_comm], by rw [map_smulₛₗ, b, smul_assoc]⟩ }
  obtain ⟨t, s, a, b⟩ := J.eq_top_iff_one.1 <| by_contra fun ne => by
    obtain ⟨C, _, _, _, _, g, lg, cg, hg⟩ := exists_point p ne
    obtain ⟨ξ, ξ', k, k', e''⟩ := exists_spec e' lg (AddMonoidHomClass.continuous_of_bound g 1 (by simpa using cg))
    obtain ⟨t, s, a, b⟩ := exists_adj F hp e o o' (k.comp h) (k'.comp h') (fun a => by simp [l a, lg a]) e''
      (ker_single F hp e'' hi (by simpa [k.wt_eq lg] using congrArg g w)).2
    obtain ⟨r, hr⟩ : wt δ σ + i ∣ wtPoly δ (Pi.single σ n) := Dvd.dvd.trans
      (Finset.dvd_prod_of_mem (fun i : ℕ => wt δ σ + i) (by simpa)) (Finset.dvd_prod_of_mem _ (Finset.mem_univ σ))
    rw [hr, mul_smul] at a
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1 (@ker (h'.map t) (by rw [LinearMap.mem_ker, ← F.map_shift h h' l e, a, map_smulₛₗ, q0, zero_smul]))
    exact b (by rw [← k'.map_map h' _ fun _ => rfl, ← hx, map_smulₛₗ, RingHom.mem_ker.1 (hg ⟨t, _, a, hx.symm⟩), zero_smul])
  refine ⟨t, s, a, fun f ξ k lf f0 => ?_⟩
  obtain ⟨g, cg, hg⟩ := hq f k.hom.cont f0
  have lg : IsLin p g := fun a => by rw [← l, hg, lf]
  have k' : Spec g η' ξ := ⟨lg.isHom cg, fun u => by rw [← h'.eq, hg, k.eq]⟩
  rw [← k'.map_map h' k hg, b, one_smul, F.map_exp hp k' lg pos]

open Classical Module in
theorem exists_basis_neg {δ : Kˣ →ₜ* Cˣ} (w : ∀ σ, wt δ σ = -k σ)
    (av : ∀ {j η}, Shift j η δ → ∀ m, Avoids η (mono m) ∧ Avoids η (mono m * absK)) : ∃ b : Basis (Emb p K) C (H δ),
    ∀ σ τ n η (e : Shift (Pi.single σ n) η δ), τ ≠ σ → b τ ∈ LinearMap.range (F.shift e) := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective
  have off {j η} (e : Shift j η δ) : Off η := ⟨fun m _ => (av e m).1, fun m _ => (av e m).2⟩
  have dim {j η} (e : Shift j η δ) : FiniteDimensional C (H η) ∧ finrank C (H η) = Fintype.card (Emb p K) :=
    ((off e).nonempty_basis hp).elim fun b => ⟨Module.Finite.of_basis b, finrank_eq_card_basis b⟩
  obtain ⟨_, d0⟩ := @dim 0 δ (by simp [Shift])
  choose ξ e using exists_up δ
  have (σ : Emb p K) : ∃ l : Dual C (H δ), ∀ x, l x = 0 ↔ ∃ y, F.shift (e (Pi.single σ (k σ + 1))) y = x := by
    have e := e (Pi.single σ (k σ + 1))
    obtain ⟨_, d⟩ := dim e
    have a := (Submodule.finrank_mono (ker_single F hp e (k σ).lt_add_one (by simp [w])).2).trans (finrank_span_le_card _)
    have b := (F.shift e).finrank_range_add_finrank_ker
    have c := (LinearMap.range (F.shift e)).finrank_quotient_add_finrank
    obtain ⟨l, hl⟩ := finrank_le_iff_exists_linearMap.1 (show finrank C (H δ ⧸ LinearMap.range (F.shift e)) ≤ finrank C C by
      rw [Set.toFinset_singleton, Finset.card_singleton] at a; rw [finrank_self]; omega)
    exact ⟨l ∘ₗ Submodule.mkQ _, fun x => (map_eq_zero_iff l hl).trans (Submodule.Quotient.mk_eq_zero _)⟩
  choose l hl using this
  have inj : Function.Injective (LinearMap.pi l) := (injective_iff_map_eq_zero _).2 fun x hx => by
    have (s : Finset (Emb p K)) : ∃ y, F.shift (e (∑ σ ∈ s, Pi.single σ (k σ + 1))) y = x := by
      induction s using Finset.cons_induction with
      | empty => exact (F.shift_bijective hp _ (by simp [wtPoly])).2 x
      | cons σ s hs ih =>
        obtain ⟨y, rfl⟩ := (hl σ x).1 (congrFun hx σ)
        obtain ⟨z, hz⟩ := ih
        rw [Finset.sum_cons]
        exact range_inf F hp _ _ (e _) (fun τ => by by_cases h : τ = σ <;> simp [h, hs]) hz.symm
    specialize this .univ
    rw [Finset.univ_sum_single] at this
    obtain ⟨y, rfl⟩ := this
    have pos (σ) : Pos (ξ fun σ => k σ + 1) σ := ⟨1, one_pos, by simp [(e _).wt_eq, w]⟩
    have neg (σ) : ¬ Pos δ σ := fun ⟨n, hn, h⟩ => by rw [w, neg_eq_iff_add_eq_zero] at h; norm_cast at h; omega
    obtain ⟨b, hb⟩ := F.exists_basis_exp hp pos (off (e _)).2 fun m => (av (e _) m).1
    rw [← LinearMap.mem_ker, F.ker_shift hp _ fun _ _ _ => (eq_or_ne _ 0).imp_right Ne.isUnit, ← hb]
    simp [pos, neg]
  let L := (LinearMap.pi l).linearEquivOfInjective inj (by rw [d0, finrank_fintype_fun_eq_card])
  refine ⟨.ofEquivFun L, fun σ τ n η h ne => ?_⟩
  obtain ⟨y, hy⟩ := (hl σ (Basis.ofEquivFun L τ)).1 (show L _ σ = 0 by simp [ne])
  rw [← hy]
  obtain le | le := le_total n (k σ + 1) <;> obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le le
  · exact ⟨_, F.shift_shift h (shift_sub (j := Pi.single σ j) h (e _) (by rw [hj, Pi.single_add])) _ y⟩
  have g := shift_sub (j := Pi.single σ j) (e (Pi.single σ (k σ + 1))) h (by rw [hj, Pi.single_add])
  obtain ⟨z, rfl⟩ := (F.shift_bijective hp g (IsUnit.prod_iff.2 fun ρ _ => IsUnit.prod_iff.2 fun i hi => by
    obtain rfl : ρ = σ := by_contra fun e => by simp [e] at hi
    simpa [(e _).wt_eq, w, add_comm 1 (i : C)] using Nat.cast_add_one_ne_zero i)).2 y
  exact ⟨z, (F.shift_shift _ g h z).symm⟩
end ArtinSoluble.L.Blk.SecAux
