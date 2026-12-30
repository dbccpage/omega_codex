import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Correspondences.Germ

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Polynomial
open scoped Classical
section
variable {K L V H Γ : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V] [AddCommGroup H] [Module L H] [FiniteDimensional K V]
  (P : V →ₛₗ[algebraMap K L] H)
theorem exists_bases_map_eq_of_span_eq_top (sp : Submodule.span L (Set.range P) = ⊤) (rk : finrank K V = finrank L H) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (c : Basis (Fin (finrank K V)) L H), ∀ i, P (b i) = c i := by
  let b := finBasis K V
  refine ⟨b, basisOfTopLeSpanOfCardEqFinrank (fun i => P (b i)) ?_ (by simpa using rk), fun i => (congrFun (coe_basisOfTopLeSpanOfCardEqFinrank (fun i => P (b i)) _ _) i).symm⟩
  rw [← sp, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  rw [← b.sum_repr v, map_sum]
  exact sum_mem fun i _ => by rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
variable (g : Γ → End K V) (η : Γ → End L H)
theorem j0_dn (si : ∀ W : Submodule K V, (∀ γ, ∀ x ∈ W, g γ x ∈ W) → W = ⊥ ∨ W = ⊤) (ce : ∀ e : End K V, (∀ γ, Commute e (g γ)) → ∃ x : K, e = x • 1) (f : End K V) :
    f ∈ Algebra.adjoin K (Set.range g) := by
  set R := Algebra.adjoin K (Set.range g)
  have : IsSemisimpleModule R V := by
    rcases subsingleton_or_nontrivial V with h | h
    · infer_instance
    have : IsSimpleModule R V := (isSimpleModule_iff _ _).2 ⟨fun W => by
      have := si (W.restrictScalars K) fun γ x m => W.smul_mem (⟨g γ, Algebra.subset_adjoin ⟨γ, rfl⟩⟩ : R) m
      simpa using this⟩
    infer_instance
  let b := finBasis K V
  let f' : End (End R V) V := ⟨f.toAddHom, fun e v => by
    obtain ⟨x, hx⟩ := ce (e.restrictScalars K) fun γ => LinearMap.ext fun v => e.map_smul (⟨g γ, Algebra.subset_adjoin ⟨γ, rfl⟩⟩ : R) v
    have a : ∀ v, e v = x • v := LinearMap.congr_fun hx
    show f (e v) = e (f v)
    rw [a, a, map_smul]⟩
  obtain ⟨r, hr⟩ := jacobson_density f' (Finset.univ.image b)
  rw [show f = r.1 from b.ext fun i => hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
  exact r.2
variable (sp : Submodule.span L (Set.range P) = ⊤) (rk : finrank K V = finrank L H) (hP : ∀ γ v, P (g γ v) = η γ (P v))
include sp rk hP
theorem j0_top (si : ∀ W : Submodule K V, (∀ γ, ∀ x ∈ W, g γ x ∈ W) → W = ⊥ ∨ W = ⊤) (ce : ∀ e : End K V, (∀ γ, Commute e (g γ)) → ∃ x : K, e = x • 1) :
    Algebra.adjoin L (Set.range η) = ⊤ := by
  obtain ⟨b, c, h⟩ := exists_bases_map_eq_of_span_eq_top P sp rk
  have k : ∀ f ∈ Algebra.adjoin K (Set.range g), ∃ A ∈ Algebra.adjoin L (Set.range η), ∀ v, P (f v) = A (P v) := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem _ m => obtain ⟨e, rfl⟩ := m; exact ⟨_, Algebra.subset_adjoin ⟨e, rfl⟩, hP e⟩
    | algebraMap x => exact ⟨_, Subalgebra.algebraMap_mem _ (algebraMap K L x), fun v => by simp [LinearMap.map_smulₛₗ]⟩
    | add _ _ _ _ s t => obtain ⟨s, m, hs⟩ := s; obtain ⟨t, n, ht⟩ := t; exact ⟨s + t, add_mem m n, fun v => by simp [hs, ht]⟩
    | mul _ _ _ _ s t => obtain ⟨s, m, hs⟩ := s; obtain ⟨t, n, ht⟩ := t; exact ⟨s * t, mul_mem m n, fun v => by simp [hs, ht]⟩
  choose A m e using fun i j => k ((b.coord j).smulRight (b i)) (j0_dn g si ce _)
  refine eq_top_iff.2 fun B _ => ?_
  rw [show B = ∑ j, ∑ i, c.repr (B (c j)) i • A i j from c.ext fun l => ?_]
  · exact sum_mem fun j _ => sum_mem fun i _ => Subalgebra.smul_mem _ (m i j) _
  have : ∀ i j, A i j (c l) = if l = j then c i else 0 := fun i j => by
    rw [← h, ← e]; split_ifs with o <;> simp [o, h]
  simp [this]
theorem j0_sc (U : Set Γ) (ce : ∀ e : End K V, (∀ γ ∈ U, Commute e (g γ)) → ∃ x : K, e = x • 1) (A : End L H) (hA : ∀ γ ∈ U, Commute A (η γ)) : ∃ x : L, A = x • 1 := by
  obtain ⟨b, c, h⟩ := exists_bases_map_eq_of_span_eq_top P sp rk
  have mx : ∀ γ, LinearMap.toMatrix c c (η γ) = (LinearMap.toMatrix b b (g γ)).map (algebraMap K L) := fun γ => by
    ext i j
    rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← h, ← hP]
    conv_lhs => rw [← b.sum_repr (g γ (b j))]
    simp [-Basis.sum_repr, map_sum, LinearMap.map_smulₛₗ, h, Finsupp.single_apply, Algebra.algebraMap_eq_smul_one]
  set M := LinearMap.toMatrix c c A with hM
  have k : ∀ l : Dual K L, ∃ x : K, M.map l = x • 1 := fun l => by
    obtain ⟨x, hx⟩ := ce (Matrix.toLin b b (M.map l)) fun γ m => (LinearMap.toMatrix b b).injective (by
      have := congrArg (LinearMap.toMatrix c c) (hA γ m)
      rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, mx, ← hM] at this
      rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LinearMap.toMatrix_toLin]
      ext i j
      have := congrArg l (congrFun (congrFun this i) j)
      simpa [Matrix.mul_apply, mul_comm (M _ _), ← Algebra.smul_def, mul_comm (l _)] using this)
    exact ⟨x, by simpa using congrArg (LinearMap.toMatrix b b) hx⟩
  have q : ∀ i j i', M i j = if i = j then M i' i' else 0 := fun i j i' => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff K _).1 fun l => by
    obtain ⟨x, hx⟩ := k l
    have s := congrFun (congrFun hx i) j
    have t := congrFun (congrFun hx i') i'
    split_ifs with o <;> simp_all)
  rcases isEmpty_or_nonempty (Fin (finrank K V)) with o | ⟨⟨i⟩⟩
  · exact ⟨0, c.ext fun i => o.elim i⟩
  refine ⟨M i i, (LinearMap.toMatrix c c).injective ?_⟩
  ext s t
  rw [← hM, q s t i]
  simp [Matrix.one_apply]
end
theorem j0_mid {k L V H Γ : Type} [Field k] [Field L] [Algebra k L] [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H] [FiniteDimensional k V]
    (P : V →ₛₗ[algebraMap k L] H) (g : Γ → End k V) (η : Γ → End L H) (D : End k V) (θ : L) (Φ : k[X]) (ir : Irreducible Φ) (hD : aeval D Φ = 0) (hθ : aeval θ Φ = 0)
    (pD : ∀ v, P (D v) = θ • P v) (sp : Submodule.span L (Set.range P) = ⊤) (rk : finrank k V = finrank L H * Φ.natDegree) (hP : ∀ γ v, P (g γ v) = η γ (P v))
    (cm : ∀ γ, Commute (g γ) D) (U : Set Γ) (ce : ∀ e : End k V, Commute e D → (∀ γ ∈ U, Commute e (g γ)) → e ∈ Algebra.adjoin k {D}) :
    ((∀ W : Submodule k V, (∀ γ, ∀ x ∈ W, g γ x ∈ W) → W = ⊥ ∨ W = ⊤) → Algebra.adjoin L (Set.range η) = ⊤) ∧ ∀ A : End L H, (∀ γ ∈ U, Commute A (η γ)) → ∃ x : L, A = x • 1 := by
  have : Fact (Irreducible Φ) := ⟨ir⟩
  let K := AdjoinRoot Φ
  let ψ : K →ₐ[k] End k V := Ideal.Quotient.liftₐ (Ideal.span {Φ}) (aeval D) fun a m => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 m
    rw [map_mul, hD, zero_mul]
  let φ : K →ₐ[k] L := Ideal.Quotient.liftₐ (Ideal.span {Φ}) (aeval θ) fun a m => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 m
    rw [map_mul, hθ, zero_mul]
  let : Module K V := Module.compHom V ψ.toRingHom
  let : Algebra K L := φ.toRingHom.toAlgebra
  have sm : ∀ (q : k[X]) (v : V), (AdjoinRoot.mk Φ q : K) • v = aeval D q v := fun _ _ => rfl
  have : IsScalarTower k K V := ⟨fun a b v => show ψ (a • b) v = a • ψ b v by rw [map_smul]; rfl⟩
  have : FiniteDimensional K V := Module.Finite.of_restrictScalars_finite k K V
  have pq : ∀ (q : k[X]) v, P (aeval D q v) = aeval θ q • P v := fun q => by
    induction q using Polynomial.induction_on with
    | C a => intro v; simp [LinearMap.map_smulₛₗ]
    | add a b s t => intro v; simp [s, t, add_smul]
    | monomial n a s => intro v; rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval θ) _ X, End.mul_apply, s, aeval_X, aeval_X, pD, mul_smul]
  let P' : V →ₛₗ[algebraMap K L] H := ⟨P.toAddHom, fun a v => by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
    exact pq q v⟩
  let g' : Γ → End K V := fun γ => ⟨(g γ).toAddHom, fun a v => by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
    have : Commute (g γ) (aeval D q) := Algebra.commute_of_mem_adjoin_singleton_of_commute (R := k) (by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨q, rfl⟩) (cm γ)
    exact LinearMap.congr_fun this v⟩
  have r' : finrank K V = finrank L H := by
    have a := finrank_mul_finrank k K V
    rw [show finrank k K = Φ.natDegree from finrank_quotient_span_eq_natDegree, rk, mul_comm] at a
    exact mul_right_cancel₀ (natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible ir)).ne' a
  have c' : ∀ e : End K V, (∀ γ ∈ U, Commute e (g' γ)) → ∃ x : K, e = x • 1 := fun e h => by
    have := ce (e.restrictScalars k) (LinearMap.ext fun v => by simpa [← AdjoinRoot.mk_X, sm, -AdjoinRoot.mk_X, -map_smul] using e.map_smul (AdjoinRoot.mk Φ X) v)
      fun γ m => LinearMap.ext fun v => LinearMap.congr_fun (h γ m) v
    rw [Algebra.adjoin_singleton_eq_range_aeval] at this
    obtain ⟨q, hq⟩ := this
    exact ⟨AdjoinRoot.mk Φ q, LinearMap.ext fun v => (LinearMap.congr_fun hq v).symm⟩
  refine ⟨fun si => j0_top P' g' η sp r' hP (fun W h => ?_) fun e h => c' e fun γ _ => h γ, j0_sc P' g' η sp r' hP U c'⟩
  simpa using si (W.restrictScalars k) h
theorem j0_on {K F : Type} [Field K] [Field F] [Algebra K F] {s : Set (F ≃ₐ[K] F)} (h : s ∈ nhds 1) : ∃ U : OpenNormalSubgroup (F ≃ₐ[K] F), ∀ γ ∈ U.toSubgroup, γ ∈ s := by
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff K F s).1 h
  let N := IntermediateField.normalClosure K E F
  have st : ∀ σ : F ≃ₐ[K] F, N ≤ N.comap σ.toAlgHom := fun σ => normalClosure_le_iff.2 fun f _ ⟨x, e⟩ => (σ.toAlgHom.comp f).fieldRange_le_normalClosure ⟨x, congrArg σ e⟩
  refine ⟨⟨⟨N.fixingSubgroup, N.fixingSubgroup_isOpen⟩, ⟨fun a m σ => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x o => ?_⟩⟩, fun γ m => hE (IntermediateField.fixingSubgroup_antitone E.le_normalClosure m)⟩
  have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 m _ (st σ⁻¹ o)
  exact (congrArg σ this).trans (σ.apply_symm_apply x)
open IntermediateField AbsoluteGrothendieck.L0 in
theorem j0_of (rb : ProPGrothendieck.AbsoluteGenusZero.CompleteCurveMapsFreeValues) (v1 : ProPGrothendieck.AbsoluteGenusZero.N.V1) : ProPGrothendieck.AbsoluteGenusZero.N.J0 := by
  intro p _ F _ _ _ k u y π d m V _ _ ι g cc nw Y θ τ H _ _ j η ji jr hY hθ sy si ce
  obtain rfl : Y = fun _ => (Qb p)⟮u, y⟯ := funext fun i => Subsingleton.elim i 0 ▸ hY
  obtain ⟨fd, hD, cm, h⟩ := v1 p F k u y π d m V ι g cc nw
  let J : H →ₗ[ℂ_[p]] (Ge (Qb p)⟮u, y⟯ → ℂ_[p]) := Submodule.subtype _ ∘ₗ LinearMap.proj 0 ∘ₗ j
  have Ji : Function.Injective J := fun a b e => ji (funext fun i => Subsingleton.elim 0 i ▸ Subtype.ext e)
  have mv : ∀ (γ : GaloisGroupOverLine k u) w, CarriesFunctionTo γ (w 0).1 (τ γ w 0).1 := fun γ w => ((sy γ).1 0).2.2 w
  have un : ∀ (γ : GaloisGroupOverLine k u) {l a b : Ge (Qb p)⟮u, y⟯ → ℂ_[p]}, CarriesFunctionTo γ l a → CarriesFunctionTo γ l b → a = b := fun γ _ _ _ => j1_mv γ.toRingEquiv fun z o => (((sy γ).1 0).2.1 z).2 o
  have ev : ∀ x, η d x = θ • x := fun x => ji (by
    rw [(sy d).2, map_smul]
    exact End.mem_eigenspace_iff.1 (jr ▸ ⟨x, rfl⟩))
  have mJ : ∀ (γ : GaloisGroupOverLine k u) x, CarriesFunctionTo γ (J x) (J (η γ x)) := fun γ x => by
    have := mv γ (j x)
    rwa [← (sy γ).2] at this
  let Q : V → Ge (Qb p)⟮u, y⟯ → ℂ_[p] := fun v x => ∑ i ∈ Finset.range (p ^ (m + 1)), ι (g (d ^ i) v) x • θ⁻¹ ^ i
  obtain ⟨sp, rk⟩ := h θ hθ J.range Q (fun l => ⟨by
    rintro ⟨x, rfl⟩
    exact ⟨hc_mem.1 (j x 0).2, by rw [← map_smul, ← ev]; exact mJ d x⟩, fun ⟨a, b⟩ => by
    obtain ⟨x, e⟩ : (fun _ => ⟨l, hc_mem.2 a⟩) ∈ j.range := jr ▸ End.mem_eigenspace_iff.2 (funext fun i => Subsingleton.elim 0 i ▸ Subtype.ext (un d (mv d _) b))
    exact ⟨x, congrArg (fun w => (w 0).1) e⟩⟩) fun _ _ => rfl
  choose P₀ hP using fun v => show Q v ∈ J.range from sp ▸ Submodule.subset_span ⟨v, rfl⟩
  let P : V →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H := ⟨⟨P₀, fun a b => Ji (by
    rw [map_add, hP, hP, hP]; funext x; simp [Q, add_smul, Finset.sum_add_distrib])⟩, fun c a => Ji (by
    rw [map_smul]; simp only [hP]; funext x; simp [Q, ← Finset.smul_sum, mul_smul, ← Algebra.smul_def])⟩
  have eq : ∀ γ v, P (g γ v) = η γ (P v) := fun γ v => Ji (un γ (l := J (P v)) (by
    show CarriesFunctionTo γ (J (P₀ v)) (J (P₀ _))
    rw [hP, hP]
    intro a b e
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← nw.2.1 γ _ a b e, map_pow, ← End.mul_apply, ← End.mul_apply, ((cm γ).pow_right i).eq]) (mJ γ _))
  have pp : p.Prime := Fact.out
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ pp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) (p ^ (m + 1))
  have ir : Irreducible (cyclotomic (p ^ (m + 1)) ℚ_[p]) := by
    rw [← ProPGrothendieck.SenTheoryCharts.minpoly_padic_primitiveRoot_eq_cyclotomic (Nat.le_add_left 1 m) hζ]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral ζ)
  have mid := fun U : OpenNormalSubgroup (GaloisGroupOverLine k u) => j0_mid P g η (g d) θ _ ir (by rwa [← map_cyclotomic_int, ← algebraMap_int_eq, aeval_map_algebraMap])
    (by rw [hθ.minpoly_eq_cyclotomic_of_irreducible ir, minpoly.aeval]) (fun v => by rw [eq, ev])
    (Submodule.map_injective_of_injective Ji (by
      rw [Submodule.map_top, sp, Submodule.map_span, ← Set.range_comp]
      exact congrArg (fun f => Submodule.span _ (Set.range f)) (funext hP)))
    (by rw [rk, LinearMap.finrank_range_of_inj Ji, natDegree_cyclotomic, Nat.totient_prime_pow_succ pp]) eq cm U.toSubgroup fun e a b => ce U (by
      rintro _ ⟨γ, rfl | o, rfl⟩
      exacts [a.symm, (b γ o).symm])
  refine ⟨?_, fun A hA => ?_⟩
  · obtain ⟨U, -⟩ := j0_on (K := k⟮u⟯) (F := F) Filter.univ_mem
    exact (mid U).1 si
  obtain ⟨U, hU⟩ := j0_on hA
  exact (mid U).2 A hU
end ProPGrothendieck.AbsoluteGenusZero.N
