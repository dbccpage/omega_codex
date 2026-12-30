import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Minors
namespace ArtinSoluble.G.Real
open Matrix Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {ι ι' K Δ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Field K]

theorem map_pminor {A B : Type} [CommRing A] [CommRing B] (j : A →+* B) (G : Matrix ι ι A) (J) : pminor (G.map j) J = j (pminor G J) :=
  (j.map_det _).symm

theorem pminor_empty (G : Matrix ι ι K) : pminor G ∅ = 1 := det_isEmpty

section
variable [CommGroup Δ] [Fintype Δ] [DecidableEq Δ]

def aug (H : Matrix (ι × Δ) (ι × Δ) K) : Matrix ι ι K := of fun q q' => ∑ g, H (q, 1) (q', g)

variable [CharP K p] {k : ℕ} (hΔ : Fintype.card Δ = p ^ k) {H : Matrix (ι × Δ) (ι × Δ) K}
  (inv : ∀ q q' h g g', H (q, h * g) (q', h * g') = H (q, g) (q', g'))
include hΔ inv

theorem det_eq : H.det = (aug H).det ^ p ^ k := by
  let f := MonoidAlgebra.lift K (Matrix Δ Δ K) Δ ⟨⟨fun g => of fun a b => if a * g = b then 1 else 0, by ext; simp [one_apply]⟩,
    fun g h => by ext a b; simp only [mul_apply, of_apply, ite_mul, one_mul, zero_mul]; simp [mul_assoc]⟩
  let e := MonoidAlgebra.lift K K Δ 1
  have : CharP (MonoidAlgebra K Δ) p := charP_of_injective_algebraMap' K p
  have h1 : ∀ x, x ^ p ^ k = algebraMap K _ (e x ^ p ^ k) := fun x => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [hp.out.ne_zero]
    | add x y a b => rw [add_pow_char_pow, a, b, map_add, add_pow_char_pow, map_add]
    | single g a => simp [e, ← hΔ]
  have h2 : ∀ x, (f x).det = e x ^ p ^ k := fun x => iterateFrobenius_inj K p k (by
    rw [iterateFrobenius_def, ← det_pow, ← map_pow, h1, f.commutes, Algebra.algebraMap_eq_smul_one, det_smul, det_one, mul_one, hΔ]; rfl)
  let M : Matrix ι ι (MonoidAlgebra K Δ) := of fun q q' => ∑ g, .single g (H (q, 1) (q', g))
  convert (det_det M f.toRingHom).symm.trans ((h2 _).trans (congrArg (· ^ p ^ k) (e.map_det M)))
  · ext ⟨q, a⟩ ⟨q', b⟩
    simpa [M, f, Matrix.sum_apply, ← eq_inv_mul_iff_mul_eq] using inv q q' a 1 (a⁻¹ * b)
  · ext; simp [M, e, aug]

theorem ev_eq (t : ι → K) : ev (pminor H) (t ∘ Prod.fst) = ev (pminor (aug H)) t ^ p ^ k := by
  rw [ev_pminor, ev_pminor, det_eq hΔ (by simp [one_apply, inv])]
  congr 2
  ext q q'
  by_cases e : q = q' <;> simp [aug, Finset.sum_add_distrib, Finset.mul_sum, one_apply, e, Finset.filter_eq]

theorem le_rank {r : ℕ} (h : r ≤ (aug H).rank) : p ^ k * r ≤ H.rank := by
  obtain ⟨a, b, h⟩ := (le_rank_iff _ _).1 h
  let e : Fin (p ^ k * r) ≃ Fin r × Δ := Fintype.equivOfCardEq (by simp [hΔ, mul_comm])
  refine (le_rank_iff _ _).2 ⟨Prod.map a id ∘ e, Prod.map b id ∘ e, ?_⟩
  rw [← submatrix_submatrix, det_submatrix_equiv_self, det_eq hΔ (by simp [inv])]
  exact pow_ne_zero _ h
end

def IsMat (a : Finset ι → K) : Prop := ∃ G : Matrix ι ι K, pminor G = a

variable {a b : Finset ι → K}

theorem IsMat.spec [IsAlgClosed K] (h : IsMat a) (s : Spec a b) : IsMat b :=
  exists_matrix_of_closure fun f hf => s f (h.choose_spec ▸ hf K _)

theorem IsMat.of_subsingleton [Subsingleton ι] (h : a ∅ = 1) : IsMat a := ⟨of fun _ _ => a .univ, funext fun J => by
  rcases J.eq_empty_or_nonempty with rfl | n
  · rw [h, pminor_empty]
  · exact (det_eq_elem_of_subsingleton _ ⟨_, n.choose_spec⟩).trans (congrArg a n.eq_univ.symm)⟩

theorem IsMat.all_slopes [IsAlgClosed K] [Uncountable K] (P : ι → Prop) [DecidablePred P] (h1 : a ∅ = 1)
    (h : ∀ t : ι → K, (∀ i : Subtype P, t i = 0) → ev a t ≠ 0 → IsMat (part (Subtype.val (p := P)) (slope a t)))
    {f : ι' → ι} (hf : Function.Injective f) (hP : ∀ i, P (f i)) {t : ι → K} (ht : ev a t ≠ 0) : IsMat (part f (slope a t)) := by
  obtain ⟨u, hu⟩ := exists_generic (σ' := ι) a
  let u₁ : ι → K := fun i => if P i then 0 else u i
  have n1 : ev a u₁ ≠ 0 := fun e => by
    have := hu K a 0 (.refl _) (ev (fun J => .X (.inl J)) fun i => if P i then 0 else .X (.inr i))
    simp only [ev, map_sum, map_mul, map_prod, apply_ite, map_zero, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, ite_self] at this
    exact one_ne_zero (h1.symm.trans ((ev_at_zero a).symm.trans (this e)))
  obtain ⟨A, _, i, g, y, inj, loc, e1, e2⟩ := (hu K a t (.refl _)).exists_hom
  have un : IsUnit (ev (fun J => y (.inl J)) fun i => y (.inr i)) := loc _ (by simpa [map_ev, e2] using ht)
  have n2 : ev a u ≠ 0 := by simpa [map_ev, e1] using un.map i
  refine .spec (a := part f (slope a u)) ?_ ((Spec.of_inj i inj g (part f (slope (fun J => y (.inl J)) fun i => y (.inr i)))).congr
    (by simp [part, map_slope _ un, e1]) (by simp [part, map_slope _ un, e2]))
  obtain ⟨G, hG⟩ := h u₁ (fun i => if_pos i.2) n1
  have ep : ∀ (b : Finset ι → K) (s : Subtype P → K), ev (part Subtype.val b) s = ev b fun i => if h : P i then s ⟨i, h⟩ else 0 :=
    fun b s => by
      rw [← ev_part (Subtype.val_injective (p := P)) b (by simp +contextual)]
      exact congrArg _ (funext fun i => by simp [i.2])
  have e3 : ∀ s, ev (pminor G) (u ∘ Subtype.val + s) = (ev a u₁)⁻¹ * ev a (u + fun i => if h : P i then s ⟨i, h⟩ else 0) := fun s => by
    rw [hG, ep, ev_slope, Ring.inverse_eq_inv]
    congr 2
    ext i; by_cases h : P i <;> simp [u₁, h]
  have e4 : ev (pminor G) (u ∘ Subtype.val) = (ev a u₁)⁻¹ * ev a u := by simpa [← Pi.zero_def] using e3 0
  have e5 : slope (pminor G) (u ∘ Subtype.val) = part Subtype.val (slope a u) := ev_injective fun s => by
    rw [ev_slope, e3, e4, ep, ev_slope, Ring.inverse_eq_inv, Ring.inverse_eq_inv]; field_simp
  rw [slope_pminor (by simp [e4, n1, n2])] at e5
  refine ⟨_, (part_pminor_eq_pminor_submatrix (Subtype.coind_injective hP hf) (matrixResolventSlope G (u ∘ Subtype.val))).symm.trans ?_⟩
  rw [e5]
  exact funext fun J => congrArg (slope a u) Finset.image_image

end ArtinSoluble.G.Real
