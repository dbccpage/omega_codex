import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Representation
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts.RegularPoint
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.BlockStep₂.SheetValues
open ArtinSoluble ArtinSoluble.CA Gal MC.OperatorDuality IsLocalRing
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O R C : Type} [CommRing O] [CommRing R] [CommRing C]

theorem jacobi {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι R} (e : B * A = 1) (s : ι → Prop) [DecidablePred s] :
    (B.toSquareBlockProp (¬ s ·)).det = (A.toSquareBlockProp s).det * B.det := by
  let M (A B : Matrix ι ι R) : Matrix ι ι R := .of fun i k => if s k then A i k else B i k
  have a (A B) : (M A B).toSquareBlockProp s = A.toSquareBlockProp s := Matrix.ext fun _ k => if_pos k.2
  have b (A B) : (M A B).toSquareBlockProp (¬ s ·) = B.toSquareBlockProp (¬ s ·) := Matrix.ext fun _ k => if_neg k.2
  have : M (B * A) (B * 1) = B * M A 1 := by ext i k; by_cases h : s k <;> simp only [M, Matrix.mul_apply, Matrix.of_apply, h, if_true, if_false]
  replace := congrArg Matrix.det this
  rw [e, mul_one, Matrix.det_mul, (M 1 B).twoBlockTriangular_det s fun i x k y => (if_pos y).trans (Matrix.one_apply_ne fun e => x (e ▸ y)),
    (M A 1).twoBlockTriangular_det' s fun i x k y => (if_neg y).trans (Matrix.one_apply_ne fun e => y (e ▸ x)), a, a, b, b] at this
  simpa [Matrix.toSquareBlockProp, Matrix.toBlock_one_self, mul_comm] using this

section
variable (t : Fin n → R) {y k : Mat n R} {u : Bool}

theorem minor_dual_eq_mul_det (e : toMat t k * toMat t y = 1) (j : Fin n) : minor (t ∘ Fin.rev) j (rf k) = minor t j.rev y * (toMat t k).det := by
  refine .trans ?_ (jacobi e fun i => j.rev.1 < i.1)
  rw [minor, ← Matrix.det_submatrix_equiv_self (Fin.revPerm.subtypeEquiv (p := fun i : Fin (n + 1) => j.1 < i.1) (q := fun i => ¬ j.rev.1 < i.1) fun i => by simp; omega),
    Gal.blk, toMat_rev_rf_eq_rf_toMat, ← Matrix.det_transpose]; rfl

theorem rf_mem_tri (h : y ∈ tri n R u) : rf y ∈ tri n R u := fun i k o => h _ _ (by simpa [Out] using o)
theorem isUni_rf_uinv (h : IsUni u k) : IsUni u (rf (uinv t k)) := ⟨rf_mem_tri (h.uinv t).1.1, fun _ => (h.uinv t).1.2 _⟩

theorem uconj_rev_rf_y (h : IsUni u k) {a b : El n R} (e : b.y = rf a.y) : (unipotentConj (t ∘ Fin.rev) (rf (uinv t k)) b).y = rf (unipotentConj t k a).y := by
  have := congrArg (fun z => triangularAlgebraMul (t ∘ Fin.rev) z.y (rf k)) ((isUni_rf_uinv t h).uinv (t ∘ Fin.rev)).2.1
  simp only [groupMul_y_eq_algebraMul, orderMul_assoc, ← rf_omul_eq_omul_rev, show triangularAlgebraMul t k (uinv t k) = 1 from congrArg El.y (h.uinv t).2.2, antidiagReflect_one, orderMul_one, El.one_y, one_orderMul] at this
  simp only [unipotentConj, groupMul_y_eq_algebraMul, this, e, rf_omul_eq_omul_rev, orderMul_assoc]

theorem det_one (h : IsUni u k) {a : El n R} {v} (i : IsUni v (unipotentConj t k a).y) : (toMat t a.y).det = 1 := by
  have e := congrArg (fun z => (toMat t z.y).det) (h.uinv t).2.1
  have : (toMat t (unipotentConj t k a).y).det = 1 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, charpoly_tri t i.1, Polynomial.coeff_zero_eq_eval_zero]; simp [i.2, ← mul_pow]
  simp only [unipotentConj, groupMul_y_eq_algebraMul, toMat_orderMul, Matrix.det_mul, El.one_y, toMat_one, Matrix.det_one] at this e
  linear_combination this - (toMat t a.y).det * e
end

def dual (P : GPt F n R) : GPt F n R :=
  ⟨P.t ∘ Fin.rev, fun g => ⟨rf (P.x g⁻¹).y, fun j => (P.x g).e j.rev * (P.mat g⁻¹).det⟩, fun v => rf (uinv P.t (P.k v)), 0⟩

variable {P : GPt F n R}

theorem mat_dual (g) : (dual P).mat g = rf (P.mat g⁻¹) := toMat_rev_rf_eq_rf_toMat ..
theorem loc_dual (h : IsFlagged S R P) (v g) : ((dual P).loc v g).y = rf (P.loc v g⁻¹).y := uconj_rev_rf_y P.t (h.uni v) rfl

theorem isFlagged_dual [IsCNL R] [IsDomain R] (h : IsFlagged S R P) (ne : ∀ j, P.t j ≠ 0) : IsFlagged S R (dual P) := by
  have mul (a b) : P.mat (a * b) = P.mat a * P.mat b := by simp [GPt.mat, h.mul, toMat_orderMul]
  have A (g j) : ((dual P).x g).a (dual P).t j = (P.x g).a P.t j.rev * (P.mat g⁻¹).det := by
    simp only [El.a, dual, minor_dual_eq_mul_det P.t ((mul g⁻¹ g).symm.trans (by simp [GPt.mat, h.one])), GPt.mat, Function.comp]; ring
  have one (g) (e : P.x g = 1) : (dual P).x g = 1 := by
    have : (P.x g⁻¹).y = 1 := by simpa [e, h.one] using congrArg El.y (h.mul g g⁻¹).symm
    exact El.ext ((congrArg rf this).trans antidiagReflect_one) (funext (by simp [dual, e]))
  have T (v) (w : Wild v) (g) (m : g ∈ Dec v) : ((dual P).loc v g).y ∈ tri n R (up v) := by rw [loc_dual h]; exact rf_mem_tri (h.tri v w _ (inv_mem m))
  refine ⟨one _ h.one, fun a b => El.ext_a (dual P).t (fun _ => ne _) (by simp [dual, h.mul, rf_omul_eq_omul_rev]) fun j => ?_, fun i k => (h.cont_y k.rev i.rev).comp continuous_inv,
    fun j => (h.cont_e _).mul ?_, fun g m => one g (h.unr g m), fun v => isUni_rf_uinv _ (h.uni v), fun v w => (congrArg rf ?_).trans antidiagReflect_one, T, fun v w g m => ?_⟩
  · simp only [a_groupMul, A, h.mul, mul_inv_rev, mul, Matrix.det_mul]; ring
  · have this (Q : MvPolynomial (Fin (n + 1) × Fin (n + 1)) R) : IsCont R fun g : F.G => Q.eval fun a => P.mat g⁻¹ a.1 a.2 := by
      induction Q using MvPolynomial.induction_on with simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      | C a => exact .const _
      | add _ _ a b => exact a.add b
      | mul_X _ i a => exact a.mul ((IsCont.const _).mul ((h.cont_y i.1 i.2).comp continuous_inv))
    simpa only [RingHom.map_det, Matrix.mvPolynomialX_mapMatrix_eval] using this (Matrix.mvPolynomialX _ _ R).det
  · simpa [h.k_tame v w] using congrArg El.y ((h.uni v).uinv P.t).2.1
  obtain ⟨d, e⟩ := h.tors v w g m
  simp only [GPt.δ] at d ⊢
  have inv (i) : (P.loc v g⁻¹).y i i = 1 := by
    have := (triangularAlgebraMul_mem_triangular P.t (h.tri v w g m.1) (h.tri v w _ (inv_mem m.1))).2 i
    rw [d, one_mul, ← groupMul_y_eq_algebraMul] at this
    rw [← this, GPt.loc, GPt.loc, ← (h.uni v).uconj_gmul_distrib, ← h.mul, mul_inv_cancel, h.one, (h.uni v).uconj_one]; simp
  have d' (i) : ((dual P).loc v g).y i i = 1 := by rw [loc_dual h]; exact inv _
  refine ⟨d', funext fun j => ?_⟩
  have := A g j
  rw [det_one P.t (h.uni v) ⟨h.tri v w _ (inv_mem m.1), inv⟩ |> show _ → (P.mat g⁻¹).det = 1 from id, ← (h.uni v).a_unipotentConj P.t,
    ← IsUni.a_unipotentConj (dual P).t (k := (dual P).k v) (isUni_rf_uinv _ (h.uni v)), ← GPt.loc, ← GPt.loc] at this
  simpa [El.a, minor_tri _ (T v w g m.1), minor_tri _ (h.tri v w g m.1), d, d', e, show (dual P).t j ≠ 0 from ne _] using this

variable (S n) in
def opp : S.Tor (n + 1) →ₜ* S.Tor (n + 1) := ⟨.mk' (fun t i => (t i.rev)⁻¹) fun _ _ => funext fun _ => mul_inv _ _, continuous_pi fun _ => (continuous_apply _).inv⟩

theorem opp_emb (i a) : opp n S (S.emb i a) = (S.emb i.rev a)⁻¹ := funext fun k => congrArg Inv.inv
  (show (Pi.mulSingle i a : Fin (n + 1) → S.H) k.rev = (Pi.mulSingle i.rev a : Fin (n + 1) → S.H) k by simp only [Pi.mulSingle_apply, Fin.rev_eq_iff])
theorem opp_glob (i a) : opp n S (S.glob i a) = (S.glob i.rev a)⁻¹ := opp_emb ..

variable {x : ArtinAllFields.Pt O (S.Tor (n + 1)) C}

theorem interior_dual (h : S.IsInterior x.chr) : S.IsInterior (x.pull (opp n S)).chr := fun I ⟨f, c⟩ =>
  h (fun v => (I v).map Fin.revPerm.toEmbedding) ⟨by simpa only [Fld.Lev.IsFamily, Finset.card_map] using f, fun a m => by
    rw [← inv_eq_one, ← c a m, ArtinAllFields.Pt.chr_pull, ← map_inv]
    simp only [Fld.Lev.torusElementOfFamily, Finset.mem_map_equiv]; rfl⟩

variable [IsCoef p O]

theorem above_dual (h : IsFlagged S R P) {f : R →+* C} (a : (P.map f).Above x) : ((dual P).map f).Above (x.pull (opp n S)) := by
  have e {v : F.Prime} {g} (m : g ∈ Dec v) (i) : (x.pull (opp n S)).chr (S.emb i (S.loc v.place g)) = x.chr (S.emb i.rev (S.loc v.place (g⁻¹ : F.G))) := by
    rw [ArtinAllFields.Pt.chr_pull, opp_emb, ← map_inv, show S.loc v.place (g⁻¹ : F.G) = (S.loc v.place g)⁻¹ from
      (MonoidHom.mk' (fun g : ↥(v.place.D ⊓ F.G) => S.loc v.place g) fun a b => S.loc_mul a.2 b.2).map_inv ⟨g, m, g.2⟩]
  refine ⟨fun j => a.t_mem j.rev, ?_, fun v w g m i => ?_, fun v m w => ?_, fun g i => ?_⟩
  · have := congrArg (Submodule.map rf) a.span
    rw [Submodule.map_top, LinearMap.range_eq_top.2 fun y => ⟨_, rf_rf_eq_self y⟩, Submodule.map_span, ← Set.range_comp, ← inv_surjective.range_comp] at this
    exact this
  · rw [e m, ← a.wild v w _ (inv_mem m), GPt.δ_map, GPt.δ_map, GPt.δ, loc_dual h]; rfl
  · obtain ⟨k, u, H⟩ := a.tame v m w
    refine ⟨_, isUni_rf_uinv (P.map f).t u, fun g m => ?_⟩
    rw [show ((dual P).map f).t = (P.map f).t ∘ Fin.rev from rfl, uconj_rev_rf_y _ u (a := (P.map f).x g⁻¹) rfl]
    exact ⟨rf_mem_tri (H _ (inv_mem m)).1, fun i => by rw [e m]; exact (H _ (inv_mem m)).2 _⟩
  · rw [ArtinAllFields.Pt.chr_pull, opp_glob, ← map_inv, ← map_inv]; exact a.diag g⁻¹ i.rev

theorem chain_dual [IsLocalRing C] (h : EisensteinLadder.IsChainPt x.centre) : EisensteinLadder.IsChainPt (x.pull (opp n S)).centre := by
  have r : S.ratios (x.pull (opp n S)).centre = fun i j => S.ratios x.centre j.rev i.rev := funext₂ fun i j => by
    change ((x.pull (opp n S)).pull (S.glob i / S.glob j)).zp.centre = (x.pull (S.glob j.rev / S.glob i.rev)).zp.centre
    rw [ArtinAllFields.Pt.pull_pull, show (opp n S).comp (S.glob i / S.glob j) = S.glob j.rev / S.glob i.rev from ContinuousMonoidHom.ext fun a => by
      change opp n S (S.glob i a / S.glob j a) = S.glob j.rev a / S.glob i.rev a
      rw [map_div, opp_glob, opp_glob, inv_div_inv]]
  have c := h.chain
  have s := h.seed.seed
  generalize S.ratios x.centre = ℓ at r c s
  have k (i j : Fin (n + 1)) (l : i < j) (m : S.zeta ∈ ℓ i j) : S.IsLink (ℓ i j) ∧ i.1 + 1 = j := by
    obtain ⟨a, -, li, u⟩ := s j (by omega)
    obtain rfl := u i l m
    have : j.1 - 1 = i := congrArg Fin.val (u ⟨j.1 - 1, by omega⟩ (show j.1 - 1 < j.1 by omega) (c _ _ (show j.1 - 1 + 1 = j by omega)))
    exact ⟨li, by omega⟩
  refine ⟨h.f1, h.deep, h.large, ⟨Ideal.comap_isPrime _ _, sup_le ?_ (iSup_le fun i => Ideal.span_le.2 ?_), r ▸ fun j pos => ?_⟩, r ▸ fun i j e => c _ _ (by simp; omega)⟩
  · rw [Ideal.span_singleton_le_iff_mem, ArtinAllFields.Pt.centre_pull, Ideal.mem_comap, map_natCast]
    exact h.seed.eis_le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  · rintro _ ⟨_, ⟨a, m, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, ArtinAllFields.Pt.centre_pull, Ideal.mem_comap, map_sub, map_one, Iwasawa.push_of, opp_emb, ← map_inv]
    exact h.seed.eis_le (Ideal.mem_sup_right (Ideal.mem_iSup_of_mem i.rev (Iwasawa.of_sub_one_mem_augIdeal ⟨_, S.U.inv_mem m, rfl⟩)))
  · obtain ⟨i, e⟩ : ∃ i : Fin (n + 1), i.1 + 1 = j := ⟨⟨j.1 - 1, by omega⟩, Nat.sub_add_cancel pos⟩
    refine ⟨i, by omega, (k _ _ (Fin.rev_lt_rev.2 (by omega)) (c _ _ (by simp; omega))).1, fun a l m => ?_⟩
    have := (k _ _ (Fin.rev_lt_rev.2 l) m).2
    simp at this; omega

end ArtinAllFields.EF.BlockStep₂.SheetValues
