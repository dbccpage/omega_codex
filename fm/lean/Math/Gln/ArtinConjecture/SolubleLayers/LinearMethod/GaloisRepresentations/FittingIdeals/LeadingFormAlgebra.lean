import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.QuotientDefs
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.ExpansionLemmas
noncomputable section
namespace ArtinSoluble.L.Rep.FittingLeadingForm
open Matrix Submodule Module Expansion Function
variable {R R' k ι n T V : Type} [CommRing R] [CommRing R'] [Field k] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  [AddCommGroup T] [AddCommGroup V] {r q : ℕ} {I : Ideal R}

theorem det_mem_of_spans {L : ι → Set (ι → R)} (h : ∀ M : Matrix ι ι R, (∀ i, M i ∈ L i) → M.det ∈ I) (M : Matrix ι ι R)
    (hM : ∀ i, M i ∈ span R (L i)) : M.det ∈ I := by
  choose m a v e using fun i => mem_span_set'.1 (hM i)
  rw [show M.det = detRowAlternating.toMultilinearMap fun i => ∑ j, a i j • (v i j).1 from congrArg det (funext e).symm,
    MultilinearMap.map_sum]
  refine sum_mem fun j _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact I.mul_mem_left _ (h _ fun i => (v i (j i)).2)

theorem fittLe_map {N : Submodule R (ι → R)} (h : FittLe N r I) (f : R →+* R') :
    FittLe (span R' ((f ∘ ·) '' (N : Set (ι → R)))) r (I.map f) := by
  classical
  intro t
  rw [← span_union]
  refine Fitting.det_mem_of_span fun M hM => ?_
  by_cases inj : Injective fun i => M i
  swap
  · obtain ⟨i, j, e, ne⟩ := not_injective_iff.1 inj
    rw [det_zero_of_row_eq ne e]; exact zero_mem _
  refine det_mem_of_spans (L := fun i => (f ∘ ·) '' {v | v ∈ N ∨ M i ∈ Set.range t}) (fun M' hM' => ?_) M fun i => ?_
  · choose v hv e using hM'
    rw [show M' = f.mapMatrix (of v) from (funext e).symm, ← f.map_det]
    refine Ideal.mem_map_of_mem _ (h (extend (fun i => M i) v 0 ∘ t) _ fun i => (hv i).elim mem_sup_left ?_)
    exact fun ⟨a, e⟩ => mem_sup_right (subset_span ⟨a, by rw [Function.comp_apply, e]; exact inj.extend_apply ..⟩)
  · obtain ⟨v, hv, e⟩ | m := hM i
    · exact subset_span ⟨v, .inl hv, e⟩
    refine span_mono ?_ ((Pi.basisFun R' ι).mem_span _)
    rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j 1, .inr m, by ext; simp [Pi.single_apply]⟩

theorem det_mem {N : Submodule R (ι → R)} {π : (n → R) →ₗ[R] (ι → R) ⧸ N} (hπ : Surjective π) {t : Fin r → ι → R}
    (h : ∀ M : Matrix ι ι R, (∀ i, M i ∈ N ⊔ span R (.range t)) → M.det ∈ I) (M : Matrix n n R)
    (hM : ∀ i, π (M i) ∈ span R (.range (N.mkQ ∘ t))) : M.det ∈ I := by
  rw [Set.range_comp, ← map_span] at hM
  let U := (span R (.range t)).map N.mkQ
  refine (fitt_le_iff_of_surjective (π := U.mkQ ∘ₗ π) (U.mkQ_surjective.comp hπ)).1 ?_ M fun i => (Quotient.mk_eq_zero _).2 (hM i)
  refine (fitt_le_iff_of_surjective (π := U.mkQ ∘ₗ N.mkQ) (U.mkQ_surjective.comp N.mkQ_surjective)).2 fun M hM => h M fun i => ?_
  rw [← comap_map_mkQ]; exact (Quotient.mk_eq_zero U).1 (hM i)

section Field
variable [Module k T] [Module k V] (F : (Fin q → k) [⋀^Fin r]→ₗ[k] V)
  (hF : LinearIndependent k fun I : Fin r ↪o Fin q => F fun i => Pi.single (I i) 1)

theorem exists_lin {σ : Type} {v : σ → V} (hv : LinearIndependent k v) (w : σ → T) : ∃ g : V →ₗ[k] T, ∀ i, g (v i) = w i := by
  obtain ⟨g, hg⟩ := ((Basis.span hv).constr k w).exists_extend
  refine ⟨g, fun i => ?_⟩
  have := congr($hg (Basis.span hv i))
  rw [Basis.constr_basis] at this
  simpa [Basis.span_apply] using this

include hF
theorem alt_ne_zero {a} (ha : LinearIndependent k a) : F a ≠ 0 := fun h0 => by
  obtain ⟨g, hg⟩ := exists_lin ha (Pi.basisFun k (Fin r))
  let G := (Pi.basisFun k (Fin r)).det.compLinearMap g
  obtain ⟨l, hl⟩ := exists_lin hF fun I => G fun i => Pi.single (I i) 1
  have : l.compAlternatingMap F = G := (Pi.basisFun k _).ext_alternating fun v hv => by
    rw [AlternatingMap.map_congr_perm _ _ (Tuple.sort v), G.map_congr_perm _ (Tuple.sort v)]
    simp only [Pi.basisFun_apply]
    exact congrArg _ (hl (.ofStrictMono _ ((Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Equiv.injective _)))))
  have := congr($this a)
  simp only [G, AlternatingMap.compLinearMap_apply, hg, Basis.det_self] at this
  simp [h0] at this

theorem exists_preimage (hq : q = 2 * r) (j : (Fin q → k) →ₗ[k] T) (h0 : ∀ a i, j (a i) = 0 → F a = 0) (l : Fin r ⊕ Fin r → T)
    (hl : LinearMap.range j ≤ span k (.range l)) : ∃ a, F a ≠ 0 ∧ ∀ i, j (a i) = l (.inl i) := by
  have inj : Injective j := (injective_iff_map_eq_zero j).2 fun v hv => by_contra fun ne => by
    have H (s) : s < r → ∃ a : Fin (s + 1) → Fin q → k, LinearIndependent k a ∧ ∃ i, a i = v := by
      induction s with
      | zero => exact fun _ => ⟨fun _ => v, (linearIndependent_unique_iff (ι := Fin 1)).2 ne, 0, rfl⟩
      | succ s ih =>
        intro h
        obtain ⟨a, ha, i, e⟩ := ih (by omega)
        obtain ⟨x, hx⟩ := exists_linearIndependent_cons_of_lt_finrank ha (by simp; omega)
        exact ⟨_, hx, i.succ, by simpa⟩
    obtain _ | r := r
    · exact ne (funext fun i => absurd i.2 (by omega))
    obtain ⟨a, ha, i, rfl⟩ := H r r.lt_succ_self
    exact alt_ne_zero F hF ha (h0 a i hv)
  have rk : finrank k (LinearMap.range j) = Fintype.card (Fin r ⊕ Fin r) := by
    rw [LinearMap.finrank_range_of_inj inj]; simp; omega
  have := FiniteDimensional.span_of_finite k (Set.finite_range l)
  have e := eq_of_le_of_finrank_le hl (rk ▸ finrank_range_le_card l)
  have li : LinearIndependent k l := linearIndependent_iff_card_eq_finrank_span.2 (by rw [← rk, e]; rfl)
  choose a ha using fun i => e.ge (subset_span ⟨.inl i, rfl⟩)
  exact ⟨a, alt_ne_zero F hF (.of_comp j ((show j ∘ a = l ∘ .inl from funext ha) ▸ li.comp _ Sum.inl_injective)), ha⟩
end Field

variable (f : R →+* k) (X Y : ι → R) in
def Free : Prop := ∀ c, form c X Y = 0 → ∀ J, f (c J) = 0

variable {f : R →+* k} {X Y : ι → R}

theorem Free.eq (h : Free f X Y) {c d} (hd : HasExpansion f (form c X Y) X Y d) (J) : f (c J) = d J := by
  obtain ⟨s, c', hs, e, hc⟩ := hd
  rw [mul_form] at e
  have := h (fun J => s * c J - c' J) (by simpa [form, sub_mul, sub_eq_zero] using e) J
  exact hs.mul_left_cancel (by simpa only [map_sub, map_mul, hc, sub_eq_zero] using this)

theorem Free.poly (h : Free f X Y) : Free (MvPolynomial.eval₂Hom f id) (fun i => .C (X i)) fun i => .C (Y i) := fun c hc J => by
  have this (m) := h (fun J => (c J).coeff m) (by
    simpa [form, ← Expansion.map_mono, MvPolynomial.coeff_sum, mul_comm (c _), mul_comm (mono X Y _)] using congrArg (MvPolynomial.coeff m) hc) J
  simp [MvPolynomial.eval₂_eq, this]

theorem Free.loc (h : Free f X Y) (M : Submonoid R) [Algebra R R'] [IsLocalization M R'] (g : R' →+* k)
    (hg : ∀ a, g (algebraMap _ _ a) = f a) : Free g (fun i => algebraMap _ _ (X i)) fun i => algebraMap _ _ (Y i) := fun c hc J => by
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite M c
  choose a ha using hs
  simp only [Algebra.smul_def] at ha
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff M R' (form a X Y)).1 (by simp only [map_form, ha, ← mul_form, hc, mul_zero])
  rw [mul_form] at ht
  have u (s : M) := ((IsLocalization.map_units R' s).map g).ne_zero
  simpa [← hg, ha, u] using h _ ht J

variable (B : Matrix n (n ⊕ Fin r ⊕ ι) R) (s F : Matrix ι (n ⊕ Fin r ⊕ ι) R)

def nums : (n ⊕ Fin r ⊕ ι → R) [⋀^Fin r]→ₗ[R] (Finset ι → R) where
  toFun t J := detRowAlternating (Sum.elim (fun i => B i) (Sum.elim t fun i => if i ∈ J then F i else s i))
  map_update_add' t i x y := by
    ext; simp only [Sum.elim_update_left, Sum.elim_update_right, AlternatingMap.map_update_add, Pi.add_apply]
  map_update_smul' t i x y := by
    ext; simp only [Sum.elim_update_left, Sum.elim_update_right, AlternatingMap.map_update_smul, Pi.smul_apply]
  map_eq_zero_of_eq' t i j e ne := funext fun _ =>
    AlternatingMap.map_eq_zero_of_eq _ _ (i := Sum.inr (Sum.inl i)) (j := Sum.inr (Sum.inl j)) e (by simpa)

theorem nums_apply (t J) : nums B s F t J = (fromRows B (fromRows (of t) (of fun i => if i ∈ J then F i else s i))).det := rfl

theorem map_nums (t J) : f (nums B s F t J) = nums (B.map f) (s.map f) (F.map f) (fun i => f ∘ t i) J := by
  rw [nums_apply, nums_apply, f.map_det]
  congr 1
  ext (i | i | i) j
  · rfl
  · rfl
  · by_cases h : i ∈ J <;> simp [h]

theorem det_eq_form (t) : (fromRows B (fromRows (of t) (diagonal X * F + diagonal Y * s))).det = form (nums B s F t) X Y := by
  let G := ((detRowAlternating (R := R) (n := n ⊕ Fin r ⊕ ι)).toMultilinearMap.currySum fun i => B i).currySum t
  rw [show diagonal X * F + diagonal Y * s = of ((fun i => X i • F i) + fun i => Y i • s i) by ext; simp]
  refine (G.map_add_univ _ _).trans (Finset.sum_congr rfl fun J _ => ?_)
  rw [mul_comm, mono_eq_prod]
  refine Eq.trans (congrArg G (funext fun i => ?_)) (G.map_smul_univ _ fun i => if i ∈ J then F i else s i)
  by_cases h : i ∈ J <;> simp [h]

theorem exists_nums {σ : Type} [Fintype σ] [DecidableEq σ] [Algebra R k] (sur : Surjective (algebraMap R k))
    (free : Free (algebraMap R k) X Y) {N : Submodule R (σ → R)} {l m : Fin r → σ → R} {Θ : R} {d}
    (h1 : FittLe N (r - 1) ⊥) (h2 : FittLe (N ⊔ span R (.range l)) 0 (.span {Θ})) (hd : HasExpansion (algebraMap R k) Θ X Y d)
    {π : (n ⊕ Fin r ⊕ ι → R) →ₗ[R] (σ → R) ⧸ N} (hπ : Surjective π) (h0 : ∀ i, π (fromRows B (diagonal X * F + diagonal Y * s) i) = 0)
    (e : (Fin (2 * r) → k) →ₗ[k] n ⊕ Fin r ⊕ ι → k) {Δ}
    (hΔ : Δ = (nums (B.map (algebraMap R k)) (s.map (algebraMap R k)) (F.map (algebraMap R k))).compLinearMap e)
    (sep : LinearIndependent k fun I : Fin r ↪o Fin (2 * r) => Δ fun i => Pi.single (I i) 1)
    (loc : ∀ (φ : (σ → R) ⧸ N →ₗ[R] k) (ψ : _ →ₗ[k] k), (∀ v, φ (π v) = ψ (algebraMap R k ∘ v)) →
      (∀ i, φ (N.mkQ (Sum.elim l m i)) = 0) → ∀ a, ψ (e a) = 0) : ∃ a, ∃ β : k, Δ a ≠ 0 ∧ Δ a = β • d := by
  have : RingHomSurjective (algebraMap R k) := ⟨sur⟩
  let red : (n ⊕ Fin r ⊕ ι → R) →ₛₗ[algebraMap R k] n ⊕ Fin r ⊕ ι → k :=
    ⟨⟨(algebraMap R k ∘ ·), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp [Algebra.smul_def]⟩
  let U := (LinearMap.ker π).map red
  choose L hL using fun i => hπ (N.mkQ (Sum.elim l m i))
  have key {a} {t : Fin r → _} (ht : ∀ i, red (t i) = e (a i)) {d} (h : HasExpansion (algebraMap R k) (form (nums B s F t) X Y) X Y d) :
      Δ a = d := funext fun J => by
    rw [← free.eq h, map_nums, hΔ, AlternatingMap.compLinearMap_apply]; simp only [← ht]; rfl
  have mem {q I} {u : Fin q → σ → R} (h : ∀ M : Matrix σ σ R, (∀ i, M i ∈ N ⊔ span R (.range u)) → M.det ∈ (I : Ideal R))
      (t : Fin r → _) (ht : ∀ i, π (t i) ∈ span R (.range (N.mkQ ∘ u))) : form (nums B s F t) X Y ∈ I := by
    rw [← det_eq_form]
    refine det_mem hπ h _ ?_
    rintro (i | i | i)
    exacts [Set.mem_of_eq_of_mem (h0 (.inl i)) (Submodule.zero_mem _), ht i, Set.mem_of_eq_of_mem (h0 (.inr i)) (Submodule.zero_mem _)]
  refine (exists_preimage Δ sep rfl (U.mkQ ∘ₗ e) (fun a i hi => ?_) (fun i => U.mkQ (red (L i))) ?_).imp fun a ⟨ne, ha⟩ => ?_
  · have this (j) : ∃ t, red t = e (a j) ∧ (j = i → π t = 0) := by
      obtain rfl | h := eq_or_ne j i
      · obtain ⟨t, h, e⟩ := (Quotient.mk_eq_zero U).1 hi
        exact ⟨t, e, fun _ => h⟩
      · exact (sur.comp_left (e (a j))).imp fun t e => ⟨e, h.elim⟩
    choose t ht z using this
    choose u hu using fun j => N.mkQ_surjective (π (t j))
    let E : {j // j ≠ i} ≃ Fin (r - 1) := Fintype.equivFinOfCardEq (by simp)
    have := mem (h1 fun j => u (E.symm j)) t fun j => by
      by_cases h : j = i
      · rw [z j h]; exact zero_mem _
      · exact subset_span ⟨E ⟨j, h⟩, by simp [← hu]⟩
    exact key ht ⟨1, 0, by simp, by rw [Ideal.mem_bot.1 this]; simp [form], by simp⟩
  · rintro _ ⟨a, rfl⟩
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun ψ hψ => ?_
    let g := (ψ ∘ₗ U.mkQ).restrictScalars R ∘ₗ (Algebra.linearMap R k).compLeft _
    obtain ⟨φ, hφ⟩ : ∃ φ : _ →ₗ[R] k, ∀ v, φ (π v) = g v :=
      ⟨(LinearMap.ker π).liftQ g (fun v hv => (congrArg ψ ((Quotient.mk_eq_zero U).2 ⟨v, hv, rfl⟩)).trans ψ.map_zero) ∘ₗ
        (π.quotKerEquivOfSurjective hπ).symm.toLinearMap, fun v => by simp; rfl⟩
    exact loc φ (ψ ∘ₗ U.mkQ) hφ (fun i => by rw [← hL, hφ]; exact (mem_dualAnnihilator ψ).1 hψ _ (subset_span ⟨i, rfl⟩)) a
  · choose t z ht using fun i => (Submodule.Quotient.eq U).1 (ha i)
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (mem (u := l) (fun M hM => h2 0 M fun i => mem_sup_left (hM i))
      (fun i => t i + L (.inl i)) fun i => subset_span ⟨i, by rw [map_add, z i, zero_add, hL]; rfl⟩)
    exact ⟨algebraMap R k b, ne, key (t := fun i => t i + L (.inl i)) (fun i => by rw [map_add, ht, sub_add_cancel]) (hb ▸ hd.mul_left b)⟩

omit B s F in
theorem exact_of_residue {m : Type} [Fintype m] [IsLocalHom f] (sur : Surjective f) {D : Matrix m n R} {C : Matrix n ι R}
    (h : D * C = 0) (e : n ≃ m ⊕ ι) (hC : ∀ x, C.map f *ᵥ x = 0 → x = 0) (hD : ∀ y, y ᵥ* D.map f = 0 → y = 0) [Module R T]
    {x : n → T} (hx : mvec D x = 0) : ∃ a, mvec C a = x := by
  obtain ⟨L, hL⟩ : ∃ L : Matrix ι n R, L * C = 1 := by
    obtain ⟨g, hg⟩ := (toLin' (C.map f)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 hC)
    obtain ⟨L, hL⟩ : ∃ L : Matrix ι n R, L.map f = g.toMatrix' := sur.comp_left.comp_left _
    have : (L * C).map f = 1 := by simpa [hL, LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' hg
    refine ⟨(L * C)⁻¹ * L, (Matrix.mul_assoc ..).trans (nonsing_inv_mul _ (.of_map f _ ?_))⟩
    rw [f.map_det, f.mapMatrix_apply, this]; simp
  have inj (y) (hy : y ᵥ* (fromRows D L).map f = 0) : y = 0 := by
    rw [← Sum.elim_comp_inl_inr y] at hy ⊢
    rw [fromRows_map, sumElim_vecMul_fromRows] at hy
    have := congrArg (· ᵥ* C.map f) hy
    simp only [add_vecMul, vecMul_vecMul, ← Matrix.map_mul, h, hL] at this
    replace : y ∘ .inr = 0 := by simpa using this
    rw [this, hD (y ∘ .inl) (by simpa [this] using hy)]; simp
  let G := (fromRows D L).submatrix e id
  have hG : IsUnit G.det := .of_map f _ (Ne.isUnit fun z => by
    obtain ⟨y, ne, hy⟩ := exists_vecMul_eq_zero_iff.2 ((f.map_det G).symm.trans z)
    have := inj _ ((submatrix_vecMul_equiv ((fromRows D L).map f) y e id).symm.trans hy)
    exact ne (e.symm.surjective.injective_comp_right this))
  have : mvec (fromRows D L) (mvec C (mvec L x)) = mvec (fromRows D L) x := by
    rw [← matVec_mul, ← matVec_mul, fromRows_mul, h, hL, fromRows_mul, Matrix.zero_mul, Matrix.one_mul]
    ext (i | i)
    exacts [Eq.trans (by simp [mvec]) (congrFun hx i).symm, rfl]
  replace : mvec G⁻¹ (mvec G (mvec C (mvec L x))) = mvec G⁻¹ (mvec G x) := congrArg _ (congrArg (· ∘ e) this)
  exact ⟨_, by simpa only [← matVec_mul G⁻¹, nonsing_inv_mul _ hG, matVec_one] using this⟩

end ArtinSoluble.L.Rep.FittingLeadingForm
