import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EndLemmas.Main
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Sums
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.KatzMeasure
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Polynomial
open EndLemmas (TamePrimeOfLevel)
variable {p : ℕ} [Fact p.Prime] {O B U U₁ U₂ Λ Λ' K : Type} [CommRing O] [IsScal p O] [CommRing B] [CommRing U] [CommRing U₁] [CommRing U₂] [CommRing Λ] [CommRing Λ']
  [Field K] {D : Setting p} {n b : ℕ} {S : D.K.Lev} {C : Cut n}

theorem local_finite [IsLocalRing U] [IsLocalRing Λ] {f : U →+* Λ} (fin : f.Finite) : IsLocalHom f :=
  ((local_hom_TFAE f).out 1 5).2 (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' f fin.to_isIntegral _))

theorem local_over [IsLocalRing U] [IsLocalRing Λ] [IsLocalRing B] {f : U →+* Λ} (fin : f.Finite) {e : Λ →+* B} {g} (h : e.comp f = g) (l : IsLocalHom g) : IsLocalHom e := by
  have m : (maximalIdeal B).comap g = maximalIdeal U := ((local_hom_TFAE g).out 1 5).1 l
  have : ((maximalIdeal B).comap e).IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' f fin.to_isIntegral _ (by rw [Ideal.comap_comap, h, m]; infer_instance)
  exact ((local_hom_TFAE e).out 1 5).2 (eq_maximalIdeal this)

theorem extend_inj [IsAlgClosed K] [IsDomain U] [IsDomain Λ] {f : U →+* Λ} (h : f.IsIntegral) {s : U →+* K} (a : Injective f) (b : Injective s) :
    ∃ e : Λ →+* K, ∀ x, e (f x) = s x := by
  algebraize [f, s]
  have := (faithfulSMul_iff_algebraMap_injective U Λ).2 a
  have := (faithfulSMul_iff_algebraMap_injective U K).2 b
  have e : Λ →ₐ[U] K := IsAlgClosed.lift
  exact ⟨e, e.commutes⟩

theorem extend [IsAlgClosed K] {f : U →+* Λ} (fin : f.Finite) {s : U →+* K} (le : RingHom.ker f ≤ RingHom.ker s) : ∃ e : Λ →+* K, e.comp f = s := by
  algebraize [f]
  have := RingHom.ker_isPrime s
  obtain ⟨Q, -, q, h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker s) (⊥ : Ideal Λ) le
  obtain ⟨e, k⟩ := extend_inj (f := Ideal.quotientMap Q f h.ge)
    (RingHom.Finite.to_isIntegral (.of_comp_finite (f := Ideal.Quotient.mk _) ((RingHom.Finite.of_surjective (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective).comp fin)))
    (Ideal.quotientMap_injective' h.le) s.kerLift_injective
  exact ⟨e.comp (Ideal.Quotient.mk Q), RingHom.ext fun a => k (Ideal.Quotient.mk _ a)⟩

theorem extend_sub [IsAlgClosed K] [Algebra U K] {f : U₁ →+* Λ} (fin : f.Finite) (i : U₁ →+* U) (le : RingHom.ker f ≤ (RingHom.ker (algebraMap U K)).comap i) :
    ∃ s : Set K, s.Finite ∧ (∀ x ∈ s, IsIntegral U x) ∧ ∀ B : Subalgebra U K, s ⊆ B → ∃ e : Λ →+* B, e.comp f = (algebraMap U B).comp i := by
  obtain ⟨e, h⟩ := extend (s := (algebraMap U K).comp i) fin le
  algebraize [f]
  obtain ⟨s, sp⟩ := Module.Finite.fg_top (R := U₁) (M := Λ)
  refine ⟨e '' s, s.finite_toSet.image _, Set.forall_mem_image.2 fun x _ => (IsIntegral.of_finite U₁ x).map_of_comp_eq i e h.symm,
    fun B l => ⟨e.codRestrict B fun x => ?_, RingHom.ext fun a => Subtype.ext (RingHom.congr_fun h a)⟩⟩
  obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.1 (sp.ge (Submodule.mem_top (x := x)))
  rw [map_sum]
  refine sum_mem fun x m => show e (f _ * x) ∈ B from ?_
  rw [map_mul, ← e.comp_apply, h]; exact mul_mem (B.algebraMap_mem _) (l ⟨x, m, rfl⟩)

theorem exists_roots [IsAlgClosed K] {F : K[X]} (m : F.Monic) (d : F.natDegree = n) : ∃ x : Fin n → K, F = ∏ i, (X - Polynomial.C (x i)) := by
  obtain ⟨l, e⟩ : ∃ l : List K, F.roots = l := ⟨_, F.roots.coe_toList.symm⟩
  rw [(IsAlgClosed.splits F).natDegree_eq_card_roots, e, Multiset.coe_card] at d
  subst d
  exact ⟨fun i => l[i.1], ((IsAlgClosed.splits F).eq_prod_roots_of_monic m).trans (by rw [e]; exact (Fin.prod_univ_fun_getElem l _).symm)⟩

theorem root_iff [IsDomain B] (x : Fin n → B) (a) : (∏ i, (X - Polynomial.C (x i))).eval a = 0 ↔ ∃ i, a = x i := by
  simp [eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

variable (S) in
theorem exists_ring [IsLocalRing U] {J 𝔵 : Ideal U} [IsCNL (U ⧸ J)] (q : 𝔵.IsPrime) (le : J ≤ 𝔵) {f : U₁ →+* Λ} {f' : U₂ →+* Λ'} (fin : f.Finite) (fin' : f'.Finite)
    (i : U₁ →+* U) (i' : U₂ →+* U) (k : RingHom.ker f ≤ 𝔵.comap i) (k' : RingHom.ker f' ≤ 𝔵.comap i') (P : Dat D.K n U) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsCNL B) (g : U →+* B), IsLocalHom g ∧ RingHom.ker g = 𝔵 ∧ (∃ e : Λ →+* B, e.comp f = g.comp i) ∧
      (∃ e : Λ' →+* B, e.comp f' = g.comp i') ∧ ∀ v : TamePrimeOfLevel S, ∃ x : Fin (n + 1) → B, (P.map g).Q v.1 = ∏ i, (X - Polynomial.C (x i)) := by
  obtain ⟨K, _, _, _, rfl⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra U K), RingHom.ker (algebraMap U K) = 𝔵 :=
    ⟨AlgebraicClosure 𝔵.ResidueField, inferInstance, inferInstance, inferInstance, by
      rw [IsScalarTower.algebraMap_eq U 𝔵.ResidueField, RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.ker_algebraMap_residueField]⟩
  obtain ⟨s, fs, is, hs⟩ := extend_sub fin i k
  obtain ⟨t, ft, it, ht⟩ := extend_sub fin' i' k'
  have lt (v : TamePrime D.K) : (poly (P.a v)).degree < (n + 1 : ℕ) := by
    simpa only [poly, C_mul_X_pow_eq_monomial] using degree_sum_fin_lt (P.a v)
  have mon (v : TamePrime D.K) : (P.Q v).Monic := monic_X_pow_add (lt v)
  choose x hx using fun v : TamePrimeOfLevel S => exists_roots (n := n + 1) ((mon v.1).map (algebraMap U K))
    (by rw [(mon _).natDegree_map, Dat.Q, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact lt _), natDegree_X_pow])
  obtain ⟨B, fB, sub⟩ : ∃ B : Subalgebra U K, Module.Finite U B ∧ s ∪ t ∪ .range (uncurry x) ⊆ B :=
    ⟨_, Algebra.finite_adjoin_of_finite_of_isIntegral ((fs.union ft).union (Set.finite_range (uncurry x))) (by
      rintro a ((m | m) | ⟨⟨v, j⟩, rfl⟩)
      exacts [is a m, it a m, ⟨_, mon v.1, by rw [← eval_map, hx, root_iff]; exact ⟨j, rfl⟩⟩]), Algebra.subset_adjoin⟩
  have ker : RingHom.ker (algebraMap U B) = RingHom.ker (algebraMap U K) := Ideal.ext fun _ => Subtype.ext_iff
  have fB := RingHom.finite_algebraMap.2 fB
  have c := isCNL_of_finite_of_isDomain (Ideal.Quotient.lift J (algebraMap U B) (le.trans ker.ge)) (.of_comp_finite (f := Ideal.Quotient.mk J) fB)
  refine ⟨B, inferInstance, inferInstance, c, _, local_finite fB, ker, hs B fun _ m => sub (.inl (.inl m)), ht B fun _ m => sub (.inl (.inr m)),
    fun v => ⟨fun j => ⟨x v j, sub (.inr ⟨(v, j), rfl⟩)⟩, map_injective B.val.toRingHom Subtype.val_injective ?_⟩⟩
  simpa [Dat.Q, Dat.map, poly, Polynomial.map_prod, Polynomial.map_sum] using hx v

variable [IsCNL B] [IsDomain B]

theorem number_end (dp : S.IsDeep) (e : C.k' = 0) (f : 𝕋 O D.K n →+* B) (l : IsLocalHom f) (le : rel₀ O n S ≤ RingHom.ker f)
    (sp : ∀ v : TamePrimeOfLevel S, ∃ x : Fin (n + 1) → B, ((uT O D.K n).map f).Q v.1 = ∏ i, (X - Polynomial.C (x i))) {P₁ P₂ χ} (h : EndLemmas.IsSum C ((uT O D.K n).map f) P₁ P₂)
    (o : EndLemmas.IsOne S P₂ χ) : ∃ δ, Numbers S ((uT O D.K n).map f) δ ∧ δ (bif C.first then .last n else 0) = χ := by
  have ei : (bif C.first then .last n else 0 : Fin (n + 1)) = sh C.c' (0 : Fin (C.k' + 1)) := Fin.ext <| by
    rw [FlaggedLoci.sh_val _ (DirectSums.half₂ (C := C)).le]
    have := C.sum
    cases h : C.first <;> simp [Cut.c', h] <;> omega
  generalize (bif C.first then .last n else 0 : Fin (n + 1)) = i at ei
  have ex (v : TamePrimeOfLevel S) : ∃ x : Fin (n + 1) → B, ((uT O D.K n).map f).Q v.1 = ∏ i, (X - Polynomial.C (x i)) ∧ -P₂.a v.1 0 = x i := by
    obtain ⟨x, k⟩ := sp v
    obtain ⟨j, r⟩ := (root_iff x _).1 (k ▸ h.root e v.1)
    exact ⟨fun a => x (Equiv.swap i j a), k.trans (Equiv.prod_comp (Equiv.swap i j) _).symm, by simpa using r⟩
  choose x hx xi using ex
  obtain ⟨δ, nb, fr⟩ := EndLemmas.exists_numbers dp f l le x hx
  generalize (uT O D.K n).map f = P at h nb ⊢
  refine ⟨δ, nb, MonoidHom.ext fun a => ?_⟩
  suffices key : ∀ (v : S.primes) y, (δ i (S.incl v y)).1 = χ (S.incl v y) by
    rw [← S.prod_incl_proj a, map_prod, map_prod]; exact Finset.prod_congr rfl fun v _ => Units.ext (key v _)
  intro v y
  by_cases w : Wild v.1
  · obtain ⟨g, rfl⟩ : ∃ g : Dec v.1, cl _ _ g.1.1 = y := let ⟨g, e⟩ := toCl_surjective _ _ y; ⟨⟨⟨g, g.2.2⟩, g.2.1⟩, (cl_of_mem g.2).trans e⟩
    rw [ei, ← S.loc_place, nb.wild ⟨v, w⟩, o.wild ⟨v, w⟩]
    exact sub_eq_zero.1 (h _ (.δ' ..))
  obtain ⟨v, rfl⟩ : ∃ u : TamePrimeOfLevel S, v = ⟨_, u.2⟩ := ⟨⟨⟨v, w⟩, v.2⟩, rfl⟩
  have a : (δ i (S.loc v.1.1.place (frob v.1.1))).1 = χ (S.loc v.1.1.place (frob v.1.1)) := by linear_combination fr v i - xi v - o.φ v
  have b := nb.chart v.1 v.2 i
  rw [fr, ← xi, h.η e, ← o.τ] at b
  rw [S.loc_place] at a b
  exact EndLemmas.deep_ext (v.deep dp) (EndLemmas.p_mem f l) ((δ i).comp (S.incl _).toMonoidHom) (χ.comp (S.incl _).toMonoidHom) (fun _ => nb.small _ _) (fun _ => o.small _) a b y

omit [IsCNL B] [IsDomain B] in
theorem dat_eq (g : 𝒰 O D.K n →+* B) : (uT O D.K n).map (g.comp (data O D.K n).toRingHom) = (uS O D.K n).dat.map g := by
  rw [← map_data]; generalize uT O D.K n = P, data O D.K n = f; rfl

theorem mat_one (P : Sol D.K 0 U) (g) : (P.x g).y 0 0 = P.mat g 0 0 := (one_mul _).symm

theorem exists_one (e : n = 0) (g : 𝒰 O D.K n →+* B) (l : IsLocalHom g) (le : Cond.all O n {} S ≤ RingHom.ker g) : ∃ χ : S.LevelClassGroup →* Bˣ,
    (∀ a, (χ (S.toCl a)).1 = g ((uS O D.K n).mat a 0 0)) ∧ EndLemmas.IsOne S ((uT O D.K n).map (g.comp (data O D.K n).toRingHom)) (χ.comp S.art.toMonoidHom) := by
  subst e
  let _ := (g.comp (algebraMap O _)).toAlgebra
  let f : 𝒰 O D.K 0 →ₐ[O] B := ⟨g, fun _ => rfl⟩
  have : IsLocalHom f := ⟨l.1⟩
  obtain ⟨χ, a, nb, -⟩ := EndLemmas.diag_sol (S := S) (P := (uS O D.K 0).map g) (EndLemmas.p_mem g l) ((sols_le_ker f).1 (le_sup_left.trans le))
    (fun a => by rw [Rep.sol_co_map]; exact map_nonunit g _ (Rep.universalSolution_coord_mem_maximalIdeal a)) (Subsingleton.elim _ _)
    fun v a i => (RingHom.sub_mem_ker_iff g).1 (@le (((uS O D.K 0).c v a).y i i - (uS O D.K 0).δ v a i) (Ideal.mem_sup_right (Cond.Eqn.mem (by
      generalize uS O D.K 0 = P; constructor))))
  rw [Sol.dat_map, ← dat_eq] at nb
  exact ⟨χ 0, fun x => (a 0 x).trans (congrArg g (mat_one (uS O D.K 0) x)), EndLemmas.isOne nb⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.KatzMeasure
