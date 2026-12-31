import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Defs
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Basic
namespace ArtinSoluble.G
open Matrix Charts
set_option linter.unusedSectionVars false
variable {σ σ' ι κ R R' R'' K K' : Type} [CommRing R] [CommRing R'] [CommRing R''] [Field K] [Field K']

section
variable {x : σ → R} {x' : σ → R'} {x'' : σ → R''}
theorem map_aeval_int₂ (j : R →+* R') (x : σ → R) (f : MvPolynomial σ ℤ) : j (MvPolynomial.aeval x f) = MvPolynomial.aeval (fun s => j (x s)) f :=
  MvPolynomial.comp_aeval_apply x j.toIntAlgHom f
theorem Spec.congr (h : Spec x x') {y : σ → R} {y' : σ → R'} (e : ∀ s, x s = y s) (e' : ∀ s, x' s = y' s) : Spec y y' := by
  rwa [← (funext e : x = y), ← (funext e' : x' = y')]
theorem Spec.refl (x : σ → R) : Spec x x := fun _ h => h
theorem Spec.trans (h : Spec x x') (h' : Spec x' x'') : Spec x x'' := fun f e => h' f (h f e)
theorem Spec.comp (h : Spec x x') (f : σ' → σ) : Spec (fun s => x (f s)) fun s => x' (f s) := fun g => by simpa [MvPolynomial.aeval_rename, Function.comp_def] using h (MvPolynomial.rename f g)
theorem Spec.of_hom (i : R'' →+* R) (f : R'' →+* R') (h : ∀ a, i a = 0 → f a = 0) (y : σ → R'') : Spec (fun s => i (y s)) fun s => f (y s) := fun g => by
  rw [← map_aeval_int₂, ← map_aeval_int₂]; exact h _
theorem Spec.of_inj (i : R'' →+* R) (h : Function.Injective i) (f : R'' →+* R') (y : σ → R'') : Spec (fun s => i (y s)) fun s => f (y s) :=
  .of_hom i f (fun a e => by rw [(map_eq_zero_iff _ h).1 e, map_zero]) y
private theorem closure_surj (x : σ → R) :
    Function.Surjective (MvPolynomial.aeval (R := ℤ) fun s => (⟨x s, Subring.subset_closure ⟨s, rfl⟩⟩ : Subring.closure (Set.range x))).toRingHom := by
  rintro ⟨a, ha⟩
  obtain ⟨f, rfl⟩ := (Subring.closure_le (t := (MvPolynomial.aeval (R := ℤ) x).toRingHom.range)).2 (by rintro _ ⟨s, rfl⟩; exact ⟨.X s, MvPolynomial.aeval_X _ _⟩) ha
  exact ⟨f, Subtype.ext (map_aeval_int₂ (Subring.closure (Set.range x)).subtype (fun s => ⟨x s, Subring.subset_closure ⟨s, rfl⟩⟩) f)⟩
theorem Spec.exists_closure (h : Spec x x') : ∃ f : Subring.closure (Set.range x) →+* R', ∀ s, f ⟨x s, Subring.subset_closure ⟨s, rfl⟩⟩ = x' s := by
  obtain ⟨f, hf⟩ : ∃ f : Subring.closure (Set.range x) →+* R', ∀ g : MvPolynomial σ ℤ,
      f (MvPolynomial.aeval (fun s => ⟨x s, Subring.subset_closure ⟨s, rfl⟩⟩) g) = MvPolynomial.aeval x' g :=
    ⟨_, RingHom.liftOfSurjective_comp_apply _ (closure_surj x) ⟨(MvPolynomial.aeval x').toRingHom, fun g hg =>
      h g ((map_aeval_int₂ (Subring.closure (Set.range x)).subtype (fun s => ⟨x s, Subring.subset_closure ⟨s, rfl⟩⟩) g).symm.trans (congrArg Subtype.val (RingHom.mem_ker.1 hg)) :)⟩⟩
  exact ⟨f, fun s => by simpa using hf (.X s)⟩
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_extend [IsAlgClosed K'] [Algebra R R'] [Algebra.IsIntegral R R'] (inj : Function.Injective (algebraMap R R')) (f : R →+* K') :
    ∃ g : R' →+* K', ∀ a, g (algebraMap R R' a) = f a := by
  have := RingHom.ker_isPrime f
  obtain ⟨Q, -, _, hQ⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f) (⊥ : Ideal R') (by rw [Ideal.comap_bot_of_injective _ inj]; exact bot_le)
  have : Q.LiesOver (RingHom.ker f) := ⟨hQ.symm⟩
  let _ := f.kerLift.toAlgebra
  have : FaithfulSMul (R ⧸ RingHom.ker f) K' := (faithfulSMul_iff_algebraMap_injective _ _).2 f.kerLift_injective
  let g : R' ⧸ Q →ₐ[R ⧸ RingHom.ker f] K' := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun a => g.commutes (Ideal.Quotient.mk _ a)⟩
theorem Spec.exists_hom {x : σ → K} {x' : σ → K'} (h : Spec x x') : ∃ (A : Type) (_ : CommRing A) (i : A →+* K) (f : A →+* K') (y : σ → A),
    Function.Injective i ∧ (∀ a, f a ≠ 0 → IsUnit a) ∧ (∀ s, i (y s) = x s) ∧ ∀ s, f (y s) = x' s := by
  let u : MvPolynomial σ ℤ →+* K := (MvPolynomial.aeval x).toRingHom
  let u' : MvPolynomial σ ℤ →+* K' := (MvPolynomial.aeval x').toRingHom
  have := RingHom.ker_isPrime u'
  let P := RingHom.ker u'
  let i : Localization.AtPrime P →+* K := IsLocalization.lift (M := P.primeCompl) (g := u) fun y => Ne.isUnit fun e => y.2 (h _ e)
  let f : Localization.AtPrime P →+* K' := IsLocalization.lift (M := P.primeCompl) (g := u') fun y => Ne.isUnit y.2
  have le : ∀ a, i a = 0 → f a = 0 := fun a => by
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl a
    simp only [i, f, IsLocalization.lift_mk'_spec, mul_zero]; exact h a
  refine ⟨_ ⧸ RingHom.ker i, inferInstance, i.kerLift, Ideal.Quotient.lift _ f le,
    fun s => Ideal.Quotient.mk _ (algebraMap (MvPolynomial σ ℤ) _ (.X s)), i.kerLift_injective, fun a ha => ?_,
    fun s => (IsLocalization.lift_eq (M := P.primeCompl) _ _).trans (MvPolynomial.aeval_X _ _), fun s => (IsLocalization.lift_eq (M := P.primeCompl) _ _).trans (MvPolynomial.aeval_X _ _)⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl a
  exact IsUnit.map _ ((IsLocalization.AtPrime.isUnit_mk'_iff _ P _ _).2 fun e => ha
    ((IsLocalization.lift_mk'_spec _ _ _ _).2 (by rw [mul_zero]; exact e)))
theorem Spec.extend [IsAlgClosed K'] {x : σ → K} {x' : σ → K'} (h : Spec x x') (y : σ' → K)
    (hy : ∀ s, IsIntegral (Subring.closure (Set.range x)) (y s)) : ∃ y', Spec (Sum.elim x y) (Sum.elim x' y') := by
  obtain ⟨f, hf⟩ := h.exists_closure
  obtain ⟨g, hg⟩ := exists_extend (R' := integralClosure (Subring.closure (Set.range x)) K) (by intro a b e; have := congrArg Subtype.val e; exact Subtype.ext this) f
  refine ⟨fun s => g ⟨y s, hy s⟩, (Spec.of_inj (Subalgebra.val _).toRingHom Subtype.val_injective g
    (Sum.elim (fun s => algebraMap (Subring.closure (Set.range x)) _ ⟨x s, Subring.subset_closure ⟨s, rfl⟩⟩) fun s => ⟨y s, hy s⟩)).congr ?_ ?_⟩
  · rintro (s | s) <;> rfl
  · rintro (s | s); exacts [(hg _).trans (hf s), rfl]
theorem Dom.spec {x' : σ → R} (h : Dom x x') (j : R →+* R') : Spec (fun s => j (x s)) fun s => j (x' s) := fun f e => by
  rw [← map_aeval_int₂] at e ⊢; exact zero_dvd_iff.1 (e ▸ map_dvd j (h f))
theorem exists_generic [Uncountable K] [Finite σ] [Finite σ'] (x : σ → K) : ∃ t : σ' → K,
    ∀ (k : Type) [Field k] (x' : σ → k) (t' : σ' → k), Spec x x' → Spec (Sum.elim x t) (Sum.elim x' t') := by
  let S := Subring.closure (Set.range x)
  have cp : ∀ (σ A : Type) [CommRing A] [Countable A] [Finite σ], Countable (MvPolynomial σ A) := fun σ A _ _ _ =>
    Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans (by simp))
  have : Countable S := (closure_surj x).countable
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis S K
  have : Infinite s := ⟨fun _ => by
    have := hs.isAlgebraic
    have := hs.1.aevalEquiv.surjective.countable
    exact not_countable (α := K) (Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max
      (Algebra.adjoin S (Set.range ((↑) : s → K))) K).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))⟩
  obtain ⟨e⟩ : Nonempty (σ' ↪ s) := (Cardinal.le_def _ _).1 (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _))
  refine ⟨(↑) ∘ e, fun k _ x' t' h => ?_⟩
  obtain ⟨f, hf⟩ := h.exists_closure
  refine (Spec.of_inj (MvPolynomial.aeval (R := S) (((↑) : s → K) ∘ e)).toRingHom (hs.1.comp e e.2) (MvPolynomial.eval₂Hom f t')
    (Sum.elim (fun s => .C ⟨x s, Subring.subset_closure ⟨s, rfl⟩⟩) .X)).congr ?_ ?_
  · rintro (s | s); exacts [MvPolynomial.aeval_C _ _, MvPolynomial.aeval_X _ _]
  · rintro (s | s) <;> simp [hf]
end
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem pminor_scale' (u v : ι → R) (G : Matrix ι ι R) (J) : pminor (of fun a b => u a * G a b * v b) J = (∏ i ∈ J, u i * v i) * pminor G J := by
  rw [Finset.prod_mul_distrib, mul_right_comm, ← J.prod_coe_sort, ← J.prod_coe_sort, ← det_diagonal, ← det_diagonal, pminor, pminor, ← det_mul, ← det_mul]
  congr 1; ext; simp
theorem ev_pminor (G : Matrix ι ι R) (t : ι → R) : ev (pminor G) t = (1 + diagonal t * G).det := by
  rw [add_comm]
  refine Eq.trans (Finset.sum_congr rfl fun J _ => ?_) (detRowAlternating.map_add_univ (diagonal t * G).row (1 : Matrix ι ι R).row).symm
  refine Eq.trans ?_ (det_piecewise_one_eq_submatrix_det (diagonal t * G) J).symm
  have := pminor_scale' t 1 G J
  simp only [Pi.one_apply, mul_one] at this
  rw [mul_comm, ← this, pminor]; congr 2; ext; simp
theorem ev_injective {a b : Finset ι → R} (h : ∀ t, ev a t = ev b t) : a = b := by
  funext J
  induction J using Finset.strongInduction with | _ J ih
  have := sub_eq_zero.2 (h fun i => if i ∈ J then 1 else 0)
  rw [ev, ev, ← Finset.sum_sub_distrib, Finset.sum_eq_single J _ (by simp)] at this
  · simpa [sub_eq_zero, Finset.prod_boole] using this
  intro I _ ne
  by_cases s : I ⊆ J
  · rw [ih I (Finset.ssubset_iff_subset_ne.2 ⟨s, ne⟩), sub_self]
  · obtain ⟨i, hi, n⟩ := Finset.not_subset.1 s
    rw [Finset.prod_eq_zero hi (if_neg n)]; simp
theorem ev_shift (a : Finset ι → R) (t s : ι → R) : ev (shift a t) s = ev a (t + s) := by
  rw [add_comm]
  simp only [ev, shift, Pi.add_apply, Finset.prod_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_sigma']
  have k : ∀ J I : Finset ι, I ⊆ Jᶜ → (J ∪ I) \ J = I := fun J I h => Finset.union_sdiff_cancel_left (Finset.subset_compl_iff_disjoint_left.1 h)
  refine Finset.sum_nbij' (fun x => ⟨x.1 ∪ x.2, x.1⟩) (fun x => ⟨x.2, x.1 \ x.2⟩) (fun _ _ => Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_powerset.2 Finset.subset_union_left⟩) (by simp [Finset.subset_iff]) ?_ ?_ ?_ <;>
    rintro ⟨J, I⟩ h <;> simp only [Finset.mem_sigma, Finset.mem_powerset] at h
  · simp [k J I h.2]
  · simp [h.2]
  · simp only [k J I h.2]; ring
theorem ev_part {f : κ → ι} (hf : Function.Injective f) (a : Finset ι → R) {t : ι → R} (ht : ∀ i ∉ Set.range f, t i = 0) :
    ev (part f a) (t ∘ f) = ev a t := by
  refine Fintype.sum_of_injective _ (Finset.image_injective hf) _ _ (fun J hJ => ?_) fun J => by rw [Finset.prod_image hf.injOn]; rfl
  obtain ⟨i, hi, n⟩ : ∃ i ∈ J, i ∉ Set.range f := by
    by_contra! h
    exact hJ (by simpa using Finset.subset_image_iff.1 (show J ⊆ Finset.univ.image f from fun i hi => by simpa using h i hi))
  rw [Finset.prod_eq_zero hi (ht i n), mul_zero]
theorem map_ev (j : R →+* R') (a : Finset ι → R) (t : ι → R) : j (ev a t) = ev (fun J => j (a J)) fun i => j (t i) := by simp [ev]
theorem map_slope (j : R →+* R') {a : Finset ι → R} {t : ι → R} (h : IsUnit (ev a t)) (J) :
    j (slope a t J) = slope (fun J => j (a J)) (fun i => j (t i)) J := by
  rw [slope, slope, ← map_ev, eq_comm, Ring.inverse_mul_eq_iff_eq_mul _ _ _ (h.map j), ← map_mul, Ring.mul_inverse_cancel_left _ _ h]; simp [shift]
theorem ev_at_zero (a : Finset ι → R) : ev a 0 = a ∅ := by simp [ev, zero_pow_eq]
theorem ev_slope (a : Finset ι → R) (t s : ι → R) : ev (slope a t) s = Ring.inverse (ev a t) * ev a (t + s) := by
  rw [← ev_shift]; simp only [ev, slope, Finset.mul_sum, mul_assoc]
theorem slope_zero {a : Finset ι → R} (h : a ∅ = 1) : slope a 0 = a := ev_injective fun s => by simp [ev_slope, ev_at_zero, h]
theorem slope_pminor {G : Matrix ι ι R} {t : ι → R} (h : IsUnit (ev (pminor G) t)) : slope (pminor G) t = pminor (matrixResolventSlope G t) := ev_injective fun s => by
  rw [ev_slope, Ring.inverse_mul_eq_iff_eq_mul _ _ _ h, mul_comm]
  simp only [ev_pminor] at h ⊢
  rw [← det_mul, add_mul, one_mul, matrixResolventSlope, mul_assoc, nonsing_inv_mul_cancel_right _ _ h, add_assoc, ← add_mul, diagonal_add]; rfl
theorem part_pminor_eq_pminor_submatrix {f : κ → ι} (hf : Function.Injective f) (G : Matrix ι ι R) : part f (pminor G) = pminor (G.submatrix f f) := funext fun J => by
  have := principalMinor_submatrix G ⟨f, hf⟩ J
  rw [Finset.map_eq_image] at this; exact this.symm
theorem pminor_transpose (G : Matrix ι ι R) : pminor Gᵀ = pminor G := funext fun _ => det_transpose (G.submatrix _ _)
theorem pminor_scale (u v : ι → R) (G : Matrix ι ι R) (J) : pminor (of fun a b => u a * G a b * v b) J = (∏ i ∈ J, u i * v i) * pminor G J := pminor_scale' u v G J
theorem pminor_gauge {d : ι → K} (hd : ∀ i, d i ≠ 0) (G : Matrix ι ι K) : pminor (gauge d G) = pminor G := funext fun J => by
  simpa [hd, gauge, div_eq_mul_inv] using pminor_scale d d⁻¹ G J
theorem pminor_dagger {c : ι → ι} (hc : Function.Injective c) (G : Matrix ι ι R) (J) : pminor (dagger c G) J = (-1) ^ J.card * pminor G (J.image c) := by
  simpa [← part_pminor_eq_pminor_submatrix hc, part, dagger, pminor_transpose] using pminor_scale (fun _ => -1) 1 (Gᵀ.submatrix c c) J
private theorem pminor_image (G : Matrix ι ι R) {f : κ → ι} (hf : Function.Injective f) : pminor G (Finset.univ.image f) = (G.submatrix f f).det :=
  (congrFun (part_pminor_eq_pminor_submatrix hf G) .univ).trans (det_submatrix_equiv_self (Equiv.subtypeUnivEquiv Finset.mem_univ) _)
theorem bracket_principalMinor (G : Matrix ι ι R) {i j} (h : i ≠ j) : br (pminor G) i j = -(G i j * G j i) := by
  have := pminor_image G (f := ![i, j]) (by simp [Function.Injective, Fin.forall_fin_two, h, h.symm])
  rw [show Finset.univ.image ![i, j] = {i, j} by ext; simp [eq_comm], det_fin_two] at this
  simp [br, this]
theorem tripleBracket_principalMinor (G : Matrix ι ι R) {i j k} (h : i ≠ j) (h' : i ≠ k) (h'' : j ≠ k) :
    tripleBracket (pminor G) i j k = G i j * G j k * G k i + G i k * G k j * G j i := by
  have := pminor_image G (f := ![i, j, k]) (by simp [Function.Injective, Fin.forall_fin_succ, h, h.symm, h', h'.symm, h'', h''.symm])
  rw [show Finset.univ.image ![i, j, k] = {i, j, k} by ext; simp [Fin.exists_fin_succ, eq_comm], det_fin_three] at this
  have b := fun {i j} (h : i ≠ j) => sub_eq_iff_eq_add.1 (bracket_principalMinor G h)
  simp [tripleBracket, this, b h, b h', b h'']; ring
theorem le_rank_iff (M : Matrix ι κ K) (n : ℕ) : n ≤ M.rank ↔ ∃ (a : Fin n → ι) (b : Fin n → κ), (M.submatrix a b).det ≠ 0 := by
  have rows : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ K), n ≤ M.rank → ∃ a : Fin n → ι, LinearIndependent K (M.submatrix a id).row := by
    intro ι κ _ _ M h
    obtain ⟨σ, a, inj, sp, li⟩ := exists_linearIndependent' K M.row
    have := Fintype.ofInjective a inj
    rw [rank_eq_finrank_span_row, ← sp, finrank_span_eq_card li, ← Fintype.card_fin n] at h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    exact ⟨a ∘ e, li.comp e e.2⟩
  constructor
  · intro h
    obtain ⟨a, ha⟩ := rows M h
    obtain ⟨b, hb⟩ := rows (M.submatrix a id)ᵀ (by rw [rank_transpose, ha.rank_matrix, Fintype.card_fin])
    exact ⟨a, b, ((isUnit_iff_isUnit_det _).1 ((linearIndependent_cols_iff_isUnit (A := M.submatrix a b)).1 hb)).ne_zero⟩
  · rintro ⟨a, b, h⟩
    simpa [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 h.isUnit)] using rank_submatrix_le M a b
theorem Spec.exists_pair {G : Pair ι K} {H : Pair ι K'} (h : Spec (ents G) (ents H)) : ∃ (A : Type) (_ : CommRing A) (i : A →+* K) (f : A →+* K') (M : Pair ι A),
    Function.Injective i ∧ (∀ a, f a ≠ 0 → IsUnit a) ∧ (fun e => (M e).map i) = G ∧ (fun e => (M e).map f) = H := by
  obtain ⟨A, _, i, f, y, inj, u, hi, hf⟩ := h.exists_hom
  exact ⟨A, _, i, f, fun e => of fun a b => y (e, a, b), inj, u, by ext; exact hi _, by ext; exact hf _⟩
theorem Spec.rank_le {G : Pair ι K} {H : Pair ι K'} (h : Spec (ents G) (ents H)) : (diff H).rank ≤ (diff G).rank := by
  obtain ⟨A, _, i, f, M, inj, -, rfl, rfl⟩ := h.exists_pair
  obtain ⟨a, b, n⟩ := (le_rank_iff (diff fun e => (M e).map f) _).1 le_rfl
  have k : ∀ {B : Type} [CommRing B] (j : A →+* B), ((diff fun e => (M e).map j).submatrix a b).det = j ((diff M).submatrix a b).det := fun j => by
    rw [j.map_det]; congr 1; ext; exact (map_sub j _ _).symm
  refine (le_rank_iff _ _).2 ⟨a, b, fun z => n ?_⟩
  rw [k i, map_eq_zero_iff _ inj] at z; rw [k f, z, map_zero]
theorem Spec.polys {G : Pair ι K} {H : Pair ι K'} (h : Spec (ents G) (ents H)) : Spec (polys G) (polys H) := by
  obtain ⟨A, _, i, f, M, inj, -, rfl, rfl⟩ := h.exists_pair
  exact (Spec.of_inj i inj f (ArtinSoluble.G.polys M)).congr (fun _ => i.map_det _) fun _ => f.map_det _
theorem Spec.alt [IsAlgClosed K'] {G : Pair ι K} (hG : ∀ e, IsSkew id (G e)) {a : Bool × Finset ι → K'} (h : Spec (ArtinSoluble.G.polys G) a) :
    ∃ H : Pair ι K', Spec (ents G) (ents H) ∧ (∀ e, IsSkew id (H e)) ∧ ArtinSoluble.G.polys H = a := by
  have m : ∀ e J, IsIntegral (Subring.closure (Set.range (ArtinSoluble.G.polys G))) (pminor (G e) J) := fun e J =>
    isIntegral_algebraMap (x := (⟨_, Subring.subset_closure ⟨(e, J), rfl⟩⟩ : Subring.closure (Set.range (ArtinSoluble.G.polys G))))
  obtain ⟨y, hy⟩ := h.extend (ents G) (by
    rintro ⟨e, i, j⟩
    rcases eq_or_ne i j with rfl | n
    · simpa [ents] using m e {i}
    refine .of_pow two_pos ?_
    rw [show ents G (e, i, j) ^ 2 = br (pminor (G e)) i j by rw [bracket_principalMinor _ n, show G e j i = _ from hG e i j, ents]; ring]
    exact (m e _).sub ((m e _).mul (m e _)))
  obtain ⟨A, _, i, f, z, inj, -, hi, hf⟩ := hy.exists_hom
  let M : Pair ι A := fun e => of fun a b => z (.inr (e, a, b))
  have hM : ∀ e a b, i (M e a b) = G e a b := fun _ _ _ => hi _
  refine ⟨fun e => (M e).map f, (Spec.of_inj i inj f (ents M)).congr (fun _ => hM _ _ _) fun _ => rfl, fun e a b => ?_, funext fun x => ?_⟩
  · exact (congrArg f (inj (by rw [map_neg, hM, hM]; exact hG e a b))).trans (map_neg f (M e a b))
  · refine Eq.trans ((f.map_det ((M x.1).submatrix _ _)).symm.trans (congrArg f (inj ?_))) (hf (.inl x))
    rw [hi, i.map_det]; exact congrArg det (Matrix.ext fun _ _ => hM _ _ _)

end ArtinSoluble.G
