import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Projection.NakayamaFiniteAlgebra

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.I
variable {F σ : Type} [Field F] [Fintype σ]

def gr (x : σ → F) : MP σ F →ₗ[F] σ → F := LinearMap.pi fun i => (aeval x).toLinearMap ∘ₗ (pderiv i).toLinearMap
theorem gr_apply (x : σ → F) (f i) : gr x f i = eval x (pderiv i f) := rfl
def lf {R : Type} [CommRing R] (lam : σ → R) : MP σ R := ∑ i, C (lam i) * X i
theorem linearForm_isHomogeneous {R : Type} [CommRing R] (lam : σ → R) : (lf lam).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X R i).C_mul _
theorem eval2_linearForm_eq_sum {R A : Type} [CommRing R] [CommRing A] (lam : σ → R) (j : R →+* A) (x : σ → A) : (lf lam).eval₂ j x = ∑ i, j (lam i) * x i := by
  simp [lf, eval₂_sum]
theorem eval_linearForm₂ (lam x : σ → F) : eval x (lf lam) = lam ⬝ᵥ x := eval2_linearForm_eq_sum lam (RingHom.id F) x

theorem taylor (x : σ → F) (f : MP σ F) :
    f - C (eval x f) - ∑ i, C (gr x f i) * (X i - C (x i)) ∈ RingHom.ker (eval x) * RingHom.ker (eval x) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp [gr_apply]
  | add p q hp hq =>
    convert add_mem hp hq using 1
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  | mul_X p j hp =>
    have := Ideal.mul_mem_mul (show p - C (eval x p) ∈ RingHom.ker (eval x) by simp [RingHom.mem_ker])
      (show X j - C (x j) ∈ RingHom.ker (eval x) by simp [RingHom.mem_ker])
    convert add_mem this (Ideal.mul_mem_left _ (C (x j)) hp) using 1
    have : ∀ i, C (gr x (p * X j) i) * (X i - C (x i)) = C (x j) * (C (gr x p i) * (X i - C (x i))) +
        if i = j then C (eval x p) * (X j - C (x j)) else (0 : MP σ F) := fun i => by
      by_cases h : i = j
      · subst h; simp [gr_apply]; ring
      · simp [gr_apply, h, pderiv_X_of_ne (Ne.symm h)]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum, map_mul, eval_X]
    ring

theorem loc (I : Ideal (MP σ F)) (x : σ → F) (hx : ∀ f ∈ I, eval x f = 0) (h : ∀ v, ∃ g ∈ I, gr x g = v) :
    ∃ e, eval x e = 1 ∧ ∀ f, eval x f = 0 → e * f ∈ I := by
  obtain ⟨e, h1, h2⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := RingHom.ker (eval x)) (N := I)
    (IsNoetherian.noetherian (RingHom.ker (eval x))) le_rfl fun f hf => by
      obtain ⟨g, hg, k⟩ := h (gr x f)
      have := taylor x (f - g)
      rw [map_sub, map_sub (gr x), k, hx g hg, RingHom.mem_ker.1 hf] at this
      simpa using Submodule.add_mem_sup hg this
  exact ⟨e, by simpa [RingHom.mem_ker, sub_eq_zero] using h1, fun f hf => h2 (Submodule.smul_mem_pointwise_smul _ _ _ hf)⟩

theorem red [IsAlgClosed F] (I : Ideal (MP σ F)) (h : ∀ x, (∀ f ∈ I, eval x f = 0) → ∀ v, ∃ g ∈ I, gr x g = v) :
    let Z := {x : σ → F // ∀ f ∈ I, eval x f = 0}
    Finite Z ∧ (∀ f, (∀ x : Z, eval x.1 f = 0) → f ∈ I) ∧ ∀ w : Z → F, ∃ f, ∀ x : Z, eval x.1 f = w x := by
  classical
  intro Z
  choose e e1 e2 using fun x : Z => loc I x.1 x.2 (h x.1 x.2)
  have e3 : ∀ x y : Z, x ≠ y → eval y.1 (e x) = 0 := fun x y n => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 n)
    have := y.2 _ (e2 x (X i - C (x.1 i)) (by simp))
    rw [map_mul, map_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hi.symm)
  have top : I ⊔ Ideal.span (Set.range e) = ⊤ := by
    rw [← Ideal.radical_eq_top, ← vanishingIdeal_zeroLocus_eq_radical (K := F), eq_top_iff]
    intro f _ x hx
    have := hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨⟨x, fun f hf => hx f (Ideal.mem_sup_left hf)⟩, rfl⟩))
    exact absurd (this.symm.trans (e1 _)) zero_ne_one
  obtain ⟨i, hi, j, hj, k⟩ := Submodule.mem_sup.1 (top ▸ Submodule.mem_top : (1 : MP σ F) ∈ I ⊔ Ideal.span (Set.range e))
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hj
  have fin : Finite Z := Set.finite_univ_iff.1 (c.support.finite_toSet.subset fun x _ => by_contra fun n => by
    have := congrArg (eval x.1) k
    rw [map_add, x.2 i hi, Finsupp.sum, map_sum, Finset.sum_eq_zero fun y hy => by
      rw [smul_eq_mul, map_mul, e3 y x (fun e => n (e ▸ hy)), mul_zero]] at this
    simp at this)
  refine ⟨fin, fun f hf => ?_, fun w => ?_⟩
  · rw [← one_mul f, ← k, add_mul, Finsupp.sum, Finset.sum_mul]
    exact add_mem (I.mul_mem_right _ hi) (sum_mem fun y _ => by rw [smul_eq_mul, mul_assoc]; exact I.mul_mem_left _ (e2 y f (hf y)))
  · have := Fintype.ofFinite Z
    refine ⟨∑ y, C (w y) * e y, fun x => ?_⟩
    rw [map_sum, Finset.sum_eq_single x (fun y _ n => by rw [map_mul, e3 y x n, mul_zero]) (by simp)]
    simp [e1]

theorem gr_top {S : Set (MP σ F)} (hS : ∀ f ∈ S, ∃ e, f.IsHomogeneous e) (lam : σ → F) (hs : ∀ x ∈ Zs S, Smt S 0 x) (x : σ → F)
    (hx : ∀ f ∈ Ideal.span (insert (lf lam - 1) S), eval x f = 0) (v) : ∃ g ∈ Ideal.span (insert (lf lam - 1) S), gr x g = v := by
  classical
  have h1 : lam ⬝ᵥ x = 1 := by simpa [eval_linearForm₂, sub_eq_zero] using hx _ (Ideal.subset_span (Set.mem_insert _ _))
  have h2 : ∀ f ∈ S, eval x f = 0 := fun f hf => hx f (Ideal.subset_span (Set.mem_insert_of_mem _ hf))
  have h3 : Module.finrank F (Submodule.span F (gr x '' S)) + 0 + 1 = _ := hs x ⟨by rintro rfl; simp at h1, h2⟩
  let G := ((Ideal.span (insert (lf lam - 1) S)).restrictScalars F).map (gr x)
  have lt : Submodule.span F (gr x '' S) < G := by
    refine lt_of_le_of_ne (Submodule.span_le.2 (Set.image_mono fun f hf => Ideal.subset_span (Set.mem_insert_of_mem _ hf))) fun e => ?_
    have a : lam ∈ G := ⟨_, Ideal.subset_span (Set.mem_insert _ _), by ext i; simp [gr_apply, lf, Pi.single_apply, apply_ite]⟩
    have : ∀ w ∈ Submodule.span F (gr x '' S), w ⬝ᵥ x = 0 := fun w hw => by
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨f, hf, rfl⟩ := hw
        obtain ⟨e, he⟩ := hS f hf
        have := congrArg (eval x) he.sum_X_mul_pderiv
        simpa [h2 f hf, dotProduct, gr_apply, mul_comm] using this
      | zero => simp
      | add _ _ _ _ a b => simp [a, b]
      | smul _ _ _ a => simp [a]
    exact one_ne_zero (h1.symm.trans (this _ (e ▸ a)))
  have := Submodule.finrank_lt_finrank_of_lt lt
  have t : G = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm G.finrank_le (by rw [Module.finrank_fintype_fun_eq_card]; omega))
  exact (t ▸ Submodule.mem_top : v ∈ G)

theorem fin_alg [IsAlgClosed F] {n e : ℕ} {R : Type} [CommRing R] [Algebra (MP (Fin n) F) R] {S : Set (MP σ F)} (hS : ∀ f ∈ S, ∃ e, f.IsHomogeneous e)
    {l : MP σ F} (hl : l.IsHomogeneous 1) {t : Fin n → MP σ F} (he : 0 < e) (ht : ∀ i, (t i).IsHomogeneous e) (h0 : ∀ x ∈ Zs (S ∪ Set.range t), eval x l ≠ 0)
    (π : MP σ F →+* R) (hπ : Function.Surjective π) (ha : ∀ q : MP (Fin n) F, algebraMap _ R q = π (aeval t q)) (p0 : ∀ f ∈ S, π f = 0) (p1 : π l = 1) :
    Module.Finite (MP (Fin n) F) R := by
  classical
  let J := Ideal.span (insert l (S ∪ Set.range t))
  have : ∀ i, ∃ N, (X i : MP σ F) ^ N ∈ J := fun i => by
    refine Ideal.mem_radical_iff.1 ?_
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := F), zeroLocus_span]
    intro x hx
    have : x = 0 := by_contra fun n => h0 x ⟨n, fun f hf => hx f (.inr hf)⟩ (hx l (.inl rfl))
    simp [this]
  choose N hN using this
  let M := Submodule.span (MP (Fin n) F) ((fun d => π (monomial d 1)) '' Set.Iic (Finsupp.equivFunOnFinite.symm N))
  have sm : ∀ (q : MP (Fin n) F) f, π f ∈ M → π (f * aeval t q) ∈ M := fun q f h => by
    rw [map_mul, ← ha, mul_comm, ← Algebra.smul_def]; exact M.smul_mem _ h
  have key : ∀ k (d : σ →₀ ℕ) c, d.degree = k → π (monomial d c) ∈ M := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d c hd
      by_cases h : d ≤ Finsupp.equivFunOnFinite.symm N
      · simpa [mul_comm, C_mul_monomial] using sm (C c) _ (Submodule.subset_span ⟨d, h, rfl⟩)
      have gen : ∀ (s : MP σ F) e', s.IsHomogeneous e' → (∀ (d : σ →₀ ℕ) c, d.degree + e' = k → π (monomial d c * s) ∈ M) →
          ∀ g, π (homogeneousComponent k (g * s)) ∈ M := fun s e' hs H g => by
        induction g using MvPolynomial.induction_on' with
        | add p q hp hq => simpa only [add_mul, map_add] using add_mem hp hq
        | monomial u a =>
          rw [homogeneousComponent_of_mem ((isHomogeneous_monomial a rfl).mul hs)]
          split_ifs with h
          · exact H u a h.symm
          · simp
      have all : ∀ j ∈ J, ∀ g, π (homogeneousComponent k (g * j)) ∈ M := fun j hj => by
        induction hj using Submodule.span_induction with
        | mem s hs =>
          rcases hs with rfl | hs | ⟨i, rfl⟩
          · exact gen _ _ hl fun d c h => by rw [map_mul, p1, mul_one]; exact ih _ (by omega) d c rfl
          · obtain ⟨e', h'⟩ := hS s hs
            exact gen _ _ h' fun d c h => by simp [p0 s hs]
          · exact gen _ _ (ht i) fun d c h => by simpa only [aeval_X] using sm (X i) _ (ih _ (by omega) d c rfl)
        | zero => simp
        | add _ _ _ _ a b => intro g; simpa only [mul_add, map_add] using add_mem (a g) (b g)
        | smul c _ _ a => intro g; simpa only [smul_eq_mul, mul_assoc] using a (g * c)
      obtain ⟨i, hi⟩ := not_forall.1 h
      have le : Finsupp.single i (N i) ≤ d := Finsupp.single_le_iff.2 (not_le.1 hi).le
      have := all _ (hN i) (monomial (d - Finsupp.single i (N i)) c)
      rwa [X_pow_eq_monomial, monomial_mul, tsub_add_cancel_of_le le, mul_one,
        homogeneousComponent_of_mem (isHomogeneous_monomial c hd), if_pos rfl] at this
  refine ⟨Submodule.fg_def.2 ⟨_, (Set.finite_Iic _).image _, eq_top_iff.2 fun r _ => (?_ : r ∈ M)⟩⟩
  obtain ⟨f, rfl⟩ := hπ r
  rw [f.as_sum, map_sum]
  exact sum_mem fun d _ => key _ d _ rfl

end MumfordTateTateForms.LG.LevelRing.I
