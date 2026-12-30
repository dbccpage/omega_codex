import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ComplexDefs
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
open IsLocalRing ArtinSoluble.CA Gal
open Polynomial hiding C
variable {A F R ι : Type} [CommRing A] [CommRing F] [CommRing R]

theorem adjoin_top [IsCNL A] [IsLocalRing F] [IsNoetherianRing F] [Algebra A F] [IsLocalHom (algebraMap A F)] [Fintype ι] {x : ι → F} (m : ∀ i, x i ∈ maximalIdeal F)
    (int : ∀ i, IsIntegral A (x i)) (sp : ∀ y, ∃ a, y - algebraMap A F a ∈ Ideal.span (.range x)) (y) : y ∈ Algebra.adjoin A (.range x) := by
  let M := (maximalIdeal A).map (algebraMap A F)
  have l0 : Ideal.span (.range x) ≤ maximalIdeal F := Ideal.span_le.2 (Set.range_subset_iff.2 m)
  have mM {a} (h : algebraMap A F a ∈ maximalIdeal F) : algebraMap A F a ∈ M := Ideal.mem_map_of_mem _ fun u => h (u.map _)
  have l1 : Ideal.span (.range x) ≤ M.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun Q ⟨l, q⟩ => Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by_contra fun ne => ?_)
    have key (P : A[X]) (h : aeval (x i) P ∈ Q) : algebraMap A F (P.coeff 0) ∈ Q ∧ aeval (x i) P.divX ∈ Q := by
      rw [← P.divX_mul_X_add, map_add, map_mul, aeval_X, aeval_C] at h
      have := l (mM ((Ideal.add_mem_iff_right _ (Ideal.mul_mem_left _ _ (m i))).1 (le_maximalIdeal q.ne_top h)))
      exact ⟨this, (q.mem_or_mem ((Q.add_mem_iff_left this).1 h)).resolve_right ne⟩
    have (n : ℕ) : ∀ P : A[X], aeval (x i) P ∈ Q → algebraMap A F (P.coeff n) ∈ Q := by
      induction n with
      | zero => exact fun P h => (key P h).1
      | succ n ih => exact fun P h => by simpa only [coeff_divX] using ih _ (key P h).2
    exact q.one_notMem (by simpa only [(minpoly.monic (int i)).coeff_natDegree, map_one] using this (minpoly A (x i)).natDegree (minpoly A (x i)) (by simp))
  have : Module.Finite A F := RingHom.finite_algebraMap.1 <| finite_of_radical (maximalIdeal A) _
    (le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 (map_maximalIdeal_le _)) fun y h => (sp y).elim fun a e =>
      (Submodule.sub_mem_iff_left M.radical (Ideal.le_radical (mM ((Submodule.sub_mem_iff_right _ h).1 (l0 e))))).1 (l1 e))
    (residue_surjective.forall.2 fun y => (sp y).imp fun a e => (Ideal.Quotient.eq.2 (l0 e)).symm)
  have (k : ℕ) : ∀ y, ∃ a ∈ Algebra.adjoin A (.range x), y - a ∈ Ideal.span (.range x) ^ k := by
    induction k with
    | zero => exact fun _ => ⟨0, by simp⟩
    | succ k ih =>
      choose b hb e using ih
      intro y
      obtain ⟨a, h⟩ := sp y
      obtain ⟨c, h⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
      refine ⟨algebraMap A F a + ∑ i, b (c i) * x i, add_mem (algebraMap_mem _ a) (sum_mem fun i _ => mul_mem (hb _) (Algebra.subset_adjoin ⟨i, rfl⟩)), ?_⟩
      simp only [← sub_sub, ← h, ← Finset.sum_sub_distrib, ← sub_mul, pow_succ]
      exact sum_mem fun i _ => Ideal.mul_mem_mul (e _) (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨k, l⟩ := Ideal.exists_pow_le_of_le_radical_of_fg l1 (IsNoetherian.noetherian _)
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (N := (Algebra.adjoin A (.range x)).toSubmodule) Module.Finite.fg_top (maximalIdeal_le_jacobson ⊥) (fun y _ => ?_) trivial
  obtain ⟨a, h, e⟩ := this k y
  rw [Ideal.smul_top_eq_map]
  exact Submodule.mem_sup.2 ⟨a, h, _, l e, add_sub_cancel ..⟩

theorem weier_fin [IsCNL A] [IsCNL F] (j : A →+* F) (lo : ∀ a, IsUnit (j a) → IsUnit a) (h : F →+* R) [Fintype ι] {x : ι → F} (m : ∀ i, x i ∈ maximalIdeal F)
    (int : ∀ i, (h.comp j).IsIntegralElem (h (x i))) (sp : ∀ y, ∃ a, y - j a ∈ Ideal.span (.range x)) (E : Subring R) (ha : ∀ a, h (j a) ∈ E) (hx : ∀ i, h (x i) ∈ E) (y) :
    h y ∈ E := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · exact Subsingleton.elim 0 (h y) ▸ E.zero_mem
  obtain ⟨G, _, _, π, i, su, inj, rfl⟩ : ∃ (G : Type) (_ : CommRing G) (_ : Nontrivial G) (π : F →+* G) (i : G →+* R), Function.Surjective π ∧ Function.Injective i ∧ i.comp π = h :=
    ⟨h.range, inferInstance, inferInstance, h.rangeRestrict, h.range.subtype, h.rangeRestrict_surjective, Subtype.val_injective, rfl⟩
  have := isCNL_of_surjective_of_nontrivial π su
  have l := su.isLocalHom
  let := (π.comp j).toAlgebra
  have : IsLocalHom (algebraMap A G) := ⟨fun a u => lo a (l.1 _ u)⟩
  exact Algebra.adjoin_le (S := (⟨(E.comap i).toSubsemiring, ha⟩ : Subalgebra A G)) (Set.range_subset_iff.2 hx) <|
    adjoin_top (A := A) (x := π ∘ x) (fun k u => m k (l.1 _ u)) (fun k => (int k).imp fun P h => ⟨h.1, inj (by rw [hom_eval₂, map_zero]; exact h.2)⟩)
      (su.forall.2 fun y => (sp y).imp fun a e => by rw [Set.range_comp, ← Ideal.map_span]; exact map_sub π y (j a) ▸ Ideal.mem_map_of_mem π e) (π y)

theorem weier {O σ α β : Type} [CommRing O] [IsCNL O] (φ : Ser O α →ₐ[O] Ser O σ) (ψ : Ser O β →ₐ[O] Ser O σ) (f : Ser O σ →+* R) (E : Subring R) (ha : ∀ a, f (φ a) ∈ E)
    (hx : ∀ i, f (ψ (Ser.X O i)) ∈ E) (int : ∀ i, (f.comp φ.toRingHom).IsIntegralElem (f (ψ (Ser.X O i)))) (y) : f (ψ y) ∈ E := by
  have ren {α β : Type} (g : α → β) : ∃ r : Ser O α →ₐ[O] Ser O β, ∀ i, r (Ser.X O i) = Ser.X O (g i) := AnalyticLocalRing.ex _ fun _ => Ser.X_mem _
  choose r hr using @ren
  have ev {α : Type} (y : Ser O α) : ∀ᶠ s : Finset α in .atTop, ∃ z, r (fun i : s => i.1) z = y := (SerAux.inc_res y).mono fun s h => by
    obtain ⟨e, k⟩ := Ser.exists_equiv (O := O) (σ := s)
    rw [Ser.hom_ext (r _) ((SerAux.inc O s).comp e.toAlgHom) (by simp [hr, k])]
    exact ⟨e.symm (SerAux.res O s y), by simpa using h⟩
  have cnl (α : Type) [Finite α] : IsCNL (Ser O α) :=
    have : IsCNL (MvPowerSeries α O) := {}
    (Ser.exists_equiv (O := O) (σ := α)).elim fun e _ => isCNL_of_surjective_of_nontrivial e.symm.toRingEquiv.toRingHom e.symm.surjective
  obtain ⟨s, y, rfl⟩ := (ev y).exists
  choose P mo rt using int
  obtain ⟨t, ht⟩ := (Filter.eventually_all.2 fun i : s => (P i).coeffs.eventually_all.2 fun c _ => ev c).exists
  obtain ⟨e, he⟩ := AnalyticLocalRing.ex (O := O) (Sum.elim (fun i : t => φ (Ser.X O i.1)) fun i : s => ψ (Ser.X O i.1))
    (Sum.forall.2 ⟨fun i (u : IsUnit (φ _)) => Ser.X_mem i.1 (u.of_map φ _), fun i (u : IsUnit (ψ _)) => Ser.X_mem i.1 (u.of_map ψ _)⟩)
  have e1 : ∀ a, e (r Sum.inl a) = φ (r (fun i : t => i.1) a) := AlgHom.congr_fun (Ser.hom_ext (e.comp (r Sum.inl)) (φ.comp (r _)) (by simp [hr, he]))
  have e2 : ∀ a, e (r Sum.inr a) = ψ (r (fun i : s => i.1) a) := AlgHom.congr_fun (Ser.hom_ext (e.comp (r Sum.inr)) (ψ.comp (r _)) (by simp [hr, he]))
  obtain ⟨π, hπ⟩ := AnalyticLocalRing.ex (O := O) (Sum.elim (fun i : t => Ser.X O i) fun _ : s => 0) (Sum.forall.2 ⟨fun _ => Ser.X_mem _, fun _ => zero_mem _⟩)
  rw [← e2]
  refine weier_fin (r (Sum.inl : t → t ⊕ s)).toRingHom (fun a (u : IsUnit (r _ a)) => u.of_map (r _) _) (f.comp e.toRingHom) (x := fun i : s => Ser.X O (.inr i))
    (fun _ => Ser.X_mem _) (fun i => ?_) (fun y => ⟨π y, Ser.sub_mem (.id O _) ((r Sum.inl).comp π) ?_ y⟩) E (by simp [e1, ha]) (by simp [he, hx]) _
  · obtain ⟨Q, k, -, m⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeffs_subset_range (f := (r fun i : t => i.1).toRingHom) _).2 (ht i)) (mo i)
    refine ⟨Q, m, .trans ?_ (rt i)⟩
    rw [← k, eval₂_map]
    exact congrArg₂ (eval₂ · · Q) (RingHom.ext fun a => congrArg f (e1 a)) (congrArg f (he _))
  · rintro (i | i)
    · simp [hπ, hr]
    · exact Ideal.subset_span ⟨i, by simp [hπ]⟩

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n k : ℕ} {S : D.K.Lev}

theorem lift_Q (B : Dat D.K k R) (E : Subring R) {v} (h : ∀ i, B.a v i ∈ E) : ∃ Q : E[X], Q.Monic ∧ B.Q v = Q.map E.subtype :=
  ⟨_, (Summands₂.mon_poly fun i => (⟨_, h i⟩ : E)).monic, by rw [Polynomial.map_add, Summands₂.map_poly, Polynomial.map_pow, map_X]; rfl⟩

structure Fac (f : 𝕋 O D.K n →+* R) (g : 𝕋 O D.K k →+* R) : Prop where
  w : g (uT O _ k).w ∈ f.range
  δ : ∀ v a i, g ((uT O _ k).δ v a i) ∈ f.range
  η : ∀ v (i : Fin _), (poly (f ∘ (uT O _ n).η v) %ₘ ((uT O _ k).map g).Q v).coeff i = g (Ser.X O (.η v i))
  dvd : ∀ v, ((uT O _ k).map g).Q v ∣ ((uT O _ n).map f).Q v

section
variable {f : 𝕋 O D.K n →+* R} {g : 𝕋 O D.K k →+* R} (h : Fac f g)
include h
theorem Fac.mem (E : Subring R) (m : ∀ r, f r ∈ E) (c) (a : ∀ v i, c = .η v i ∨ c = .a v i → ∀ i, g (Ser.X O (.a v i)) ∈ E) : g (Ser.X O c) ∈ E := by
  obtain (_ | ⟨v, γ, i⟩) | ⟨v, i⟩ | ⟨v, i⟩ := c
  · obtain ⟨r, e⟩ := h.w; have := m r; rwa [e] at this
  · obtain ⟨r, e⟩ := h.δ v γ i
    simpa [e, uT, Dat.of, Par.of] using m (r - 1)
  · obtain ⟨Q, mo, e⟩ := lift_Q ((uT O _ k).map g) E (a v i (.inl rfl))
    rw [← h.η, e, show poly (f ∘ (uT O _ n).η v) = _ from (Summands₂.map_poly E.subtype fun i => ⟨_, m ((uT O _ n).η v i)⟩).symm, ← map_modByMonic _ mo, coeff_map]
    exact Subtype.prop _
  · exact a v i (.inr rfl) i

theorem Fac.int (c) : f.IsIntegralElem (g (Ser.X O c)) := by
  let := f.toAlgebra
  refine h.mem (integralClosure (𝕋 O D.K n) R).toSubring (fun _ => isIntegral_algebraMap) c fun v _ _ i => ?_
  have := isIntegral_coeff_of_dvd _ _ (Summands₂.mon_Q (uT O _ n) v).monic (Summands₂.mon_Q ((uT O _ k).map g) v).monic ((h.dvd v).trans (Summands₂.Q_map ..).dvd) i
  rwa [Dat.Q, coeff_add, coeff_X_pow, if_neg i.2.ne, zero_add, Summands₂.coeff_poly] at this
end

theorem exists_disc {A : D.Cls} {𝔶 : Ideal (𝒰 O D.K n)} (y : IsBase A 𝔶) (hS : D.IsLevel A.set S) {v : TamePrime D.K} (m : v.1 ∈ S.primes) {f : 𝕋 O D.K n →+* R}
    (u : ∀ r ∉ hecke 𝔶, IsUnit (f r)) : (((uT O _ n).map f).Q v).Separable := by
  have key {R : Type} [CommRing R] (f : 𝕋 O D.K n →+* R) : IsUnit (f (((uT O _ n).Q v).resultant ((uT O _ n).Q v).derivative)) ↔ (((uT O _ n).Q v).map f).Separable := by
    have mo := (Summands₂.mon_Q (uT O _ n) v).monic
    generalize (uT O _ n).Q v = Q at mo
    obtain _ | _ := subsingleton_or_nontrivial R
    · exact iff_of_true (isUnit_of_subsingleton _) (separable_of_subsingleton _)
    obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := f) (p := Q.derivative))
    rw [← resultant_map_map, e, resultant_add_right_deg _ _ _ _ _ le_rfl, ← mo.natDegree_map f, (mo.map f).coeff_natDegree, one_pow, one_mul,
      isUnit_resultant_iff_isCoprime (mo.map f), separable_def, derivative_map]
  have := y.prime
  obtain ⟨K, _, s, z⟩ : ∃ (K : Type) (_ : Field K) (s : 𝒰 O D.K n →+* K), ∀ r, s r = 0 ↔ r ∈ 𝔶 := ⟨𝔶.ResidueField, inferInstance, _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩
  rw [Summands₂.Q_map]
  refine (key f).1 (u _ fun h => ((key (s.comp (data O _ n).toRingHom)).2 ?_).ne_zero ((z _).2 h))
  rw [← Polynomial.map_map, ← Summands₂.Q_map, show (uT O _ n).map (data O D.K n).toRingHom = _ from map_data, Summands₂.Q_dat, ← Matrix.charpoly_map, Matrix.charpoly_of_upperTriangular,
    separable_prod_X_sub_C_iff]
  · have d (y i) : toMat (uS O D.K n).t y i i = y i i := by rw [toMat, Matrix.of_apply, Gal.wt, Finset.prod_eq_one fun j _ => if_neg (by omega), one_mul]
    exact fun i k e => by_contra fun ne => y.sep ((hS.mem _ (S.mem_primes.1 m)).resolve_left v.2) ne ((z _).1 (by simpa [Sol.mat, d, sub_eq_zero] using e))
  · intro i k (l : k < i)
    rw [Matrix.map_apply, z, Matrix.sub_apply, Matrix.one_apply_ne l.ne', sub_zero, Sol.mat, toMat, Matrix.of_apply, Gal.wt]
    refine Ideal.mul_mem_right _ _ (Ideal.prod_mem _ (Finset.mem_univ ⟨k, by omega⟩) ?_)
    rw [if_pos ⟨le_rfl, l⟩]
    exact y.level.choose_spec (Ideal.mem_sup_left (Ideal.mem_sup_right (Cond.Eqn.mem (.zero _ trivial))))

section
variable {C : Cut n} {J : Ideal (𝕋 O D.K C.k')} {f : C.𝕋₃ O D.K →+* R} (h : C.prod ⊥ J ≤ RingHom.ker f)
include h

theorem eqn {r} (e : C.Eqn ((uT O _ n).map (C.in₀ O D.K).toRingHom) ((uT O _ _).map (C.in₁ O D.K).toRingHom) ((uT O _ _).map (C.in₂ O D.K).toRingHom) r) : f r = 0 :=
  h (Ideal.mem_sup_right (Ideal.subset_span e))
theorem eqn' {r s} (e : C.Eqn ((uT O _ n).map (C.in₀ O D.K).toRingHom) ((uT O _ _).map (C.in₁ O D.K).toRingHom) ((uT O _ _).map (C.in₂ O D.K).toRingHom) (r - s)) :
    f r = f s := by rw [← sub_eq_zero, ← map_sub, eqn h e]
theorem other {r} (m : r ∈ J) : f (C.in₂ O _ r) = 0 := h (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ m)))

theorem Q_eq (v) : ((uT O _ n).map (f.comp (C.in₀ O D.K).toRingHom)).Q v =
    ((uT O _ _).map (f.comp (C.in₁ O D.K).toRingHom)).Q v * ((uT O _ _).map (f.comp (C.in₂ O D.K).toRingHom)).Q v := by
  ext i
  simpa only [Summands₂.Q_map, ← Polynomial.map_map, ← Polynomial.map_mul, coeff_map, coeff_sub, map_sub, sub_eq_zero] using eqn h (.Q v i)

theorem fac₁ : Fac (f.comp (C.in₀ O D.K).toRingHom) (f.comp (C.in₁ O D.K).toRingHom) :=
  ⟨⟨(uT O _ n).w, eqn' h .w⟩, fun v a i => ⟨(uT O _ n).δ v a _, eqn' h (.δ v a i)⟩, fun v i => .trans (by
    rw [← coeff_map, map_modByMonic _ (Summands₂.mon_Q _ v).monic, Summands₂.map_poly, ← Summands₂.Q_map]; rfl) (eqn' h (.η v i)), fun v => ⟨_, Q_eq h v⟩⟩

variable (w : (uT O _ _).w ∈ J)
include w
theorem fac₂ : Fac (f.comp (C.in₀ O D.K).toRingHom) (f.comp (C.in₂ O D.K).toRingHom) :=
  ⟨⟨0, (map_zero _).trans (other h w).symm⟩, fun v a i => ⟨(uT O _ n).δ v a _, eqn' h (.δ' v a i)⟩, fun v i => .trans (by
    rw [← coeff_map, map_modByMonic _ (Summands₂.mon_Q _ v).monic, Summands₂.map_poly, ← Summands₂.Q_map]; rfl) (eqn' h (.η' v i)), fun v => Dvd.intro_left _ (Q_eq h v).symm⟩

theorem gen_all (E : Subring R) (m₀ : ∀ r, f (C.in₀ O _ r) ∈ E) (m₂ : ∀ r, f (C.in₂ O _ r) ∈ E) : ∀ r, f r ∈ E := by
  have x₀ (c) : Ser.X O (.inl c) = C.in₀ O D.K (Ser.X O c) := by rw [Cut.in₀, Ser.ev_X fun _ => Ser.X_mem _]
  have x₁ (c) : Ser.X O (.inr (.inl c)) = C.in₁ O D.K (Ser.X O c) := by rw [Cut.in₁, Ser.ev_X fun _ => Ser.X_mem _]
  have x₂ (c) : Ser.X O (.inr (.inr c)) = C.in₂ O D.K (Ser.X O c) := by rw [Cut.in₂, Ser.ev_X fun _ => Ser.X_mem _]
  refine weier (C.in₀ O D.K) (.id O _) f E m₀ ?_ ?_ <;> simp only [Sum.forall, AlgHom.id_apply, x₀, x₁, x₂]
  · refine ⟨fun _ => m₀ _, fun c => (fac₁ h).mem E m₀ c fun v _ _ i => ?_, fun _ => m₂ _⟩
    obtain ⟨P, -, a⟩ := lift_Q ((uT O _ _).map (f.comp (C.in₀ O D.K).toRingHom)) E (v := v) fun _ => m₀ _
    obtain ⟨Q, mo, b⟩ := lift_Q ((uT O _ _).map (f.comp (C.in₂ O D.K).toRingHom)) E (v := v) fun _ => m₂ _
    have : E.subtype ((P /ₘ Q).coeff i) ∈ E := Subtype.prop _
    rwa [← coeff_map, map_divByMonic _ mo, ← a, Q_eq h, b, mul_comm, mul_divByMonic_cancel_left _ (mo.map _), Dat.Q, coeff_add, coeff_X_pow, if_neg i.2.ne, zero_add,
      Summands₂.coeff_poly] at this
  · exact ⟨fun _ => RingHom.isIntegralElem_map _, (fac₁ h).int, (fac₂ h w).int⟩
end

theorem gen_frame {C : Cut n} {J : Ideal (𝕋 O D.K C.k')} {f : C.𝕋₃ O D.K →+* R} (h : C.prod ⊥ J ≤ RingHom.ker f) (w : (uT O _ _).w ∈ J) (rel : rel₀ O _ S ≤ J)
    {var : ι → TCo D.K C.k'} (mem : ∀ k v i, var k = .a v i → v.1 ∈ S.primes) (E : Subring R) (m₀ : ∀ r, f (C.in₀ O _ r) ∈ E)
    (m₂ : ∀ v i, v.1 ∈ S.primes → f (C.in₂ O _ (Ser.X O (.a v i))) ∈ E) : ∀ r, f (C.in₂ O _ (Ser.ev O (fun k => Ser.X O (var k)) r)) ∈ E := by
  refine weier (C.in₀ O D.K) ((C.in₂ O D.K).comp (Ser.ev O fun k => Ser.X O (var k))) f E m₀ (fun k => ?_) (fun k => ?_) <;>
    rw [AlgHom.comp_apply, Ser.ev_X fun _ => Ser.X_mem _]
  · by_cases! c : ∀ v i, var k = .η v i → v.1 ∈ S.primes
    · exact (fac₂ h w).mem E m₀ _ fun v i e j => m₂ v j (e.elim (c v i) (mem k v i))
    obtain ⟨v, i, e, n⟩ := c
    rw [e, other h (rel ?_)]
    · exact E.zero_mem
    simp only [rel₀, Ser.cut, Ideal.mem_iInf]
    exact fun _ _ _ _ _ _ h => congrFun (h.2 v n) i
  · exact (fac₂ h w).int _
end ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
