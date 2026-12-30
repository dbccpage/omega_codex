import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Wedge.Evaluation
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C Filter CocycleWedge
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
  (A : Rec.Ab K 𝒢) {a : ℕ} {s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p} {d : (Option (Fin a ⊕ Fin a) → K.fixingSubgroup) → Iwasawa ℤ_[p] 𝒢}

@[simp] theorem at₀_of (χ : Rec.Char p 𝒢) (g) : at₀ χ (Iwasawa.of _ g) = χ g := at_of χ g

theorem exists_span : ∃ (n : ℕ) (h : Fin n → K.fixingSubgroup → Iwasawa ℤ_[p] 𝒢), (∀ l, IsUniversalCharCocycle A (h l)) ∧ ∀ y : 𝒢,
    ∃ c : Fin n → K.fixingSubgroup →₀ Iwasawa ℤ_[p] 𝒢, ∀ (χ : Rec.Char p 𝒢) e, Rec.IsCocycle K (A.toGal χ) e → ∀ g : K.fixingSubgroup,
      (χ.toC y - A.eps.toC y) * e g = ∑ l, ((c l).sum fun x r => at₀ χ r * e x) * at₀ χ (h l g) := by
  obtain ⟨P⟩ := nonempty_universalCharacterModule A (Fintype.card_fin _)
  generalize Module.finrank ℚ_[p] K + 2 = n at P
  have q : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  refine ⟨n * n, fun l => P.pr.proj (Pi.single (q l).1 1) (q l).2, fun l => (isCoc_iff A).2 (P.pr.cc_proj _ _), fun y => ?_⟩
  obtain ⟨t, ht⟩ := exists_dot P y
  refine ⟨fun l => .single (P.x (q l).2) (t (q l).1), fun χ e z g => ?_⟩
  rw [← q.symm.sum_comp, Fintype.sum_prod_type, ← ht, dotProduct_comm, dotProduct, map_sum]
  simp only [coe_at, q.apply_symm_apply, Finsupp.sum_single_index, map_zero, zero_mul, mul_assoc, ← Finset.mul_sum,
    sum_proj P _ (isCocycle_iff.1 z), dotProduct_single, mul_one, map_mul, Finset.sum_mul]

theorem CocycleWedge.span_map {Λ F σ τ : Type} [CommRing Λ] [CommRing F] (S : Subring F) (φ : Λ →+* F) (m : ∀ x, φ x ∈ S) {u : σ → Λ} {v : τ → Λ}
    (h : Ideal.span (Set.range u) = Ideal.span (Set.range v)) : Submodule.span S (Set.range (φ ∘ u)) = Submodule.span S (Set.range (φ ∘ v)) := by
  have := congrArg (fun I => Submodule.map (Algebra.linearMap S F) (Ideal.map (φ.codRestrict S m) I)) h
  simp only [Ideal.map_span] at this
  simp only [Ideal.span, Submodule.map_span, ← Set.range_comp] at this
  exact this

theorem CocycleWedge.exists_pres {n : ℕ} (P : UniversalCharacterModule A (Fin (n + 2))) (h : Module.finrank ℚ_[p] K = n := by omega) :
    ∃ R : A.Pres n, (∀ χ i, R.r χ i = atC χ (P.r i)) ∧ ∀ χ (g : K.fixingSubgroup) i, R.fox χ g i = atC χ (P.u g i) := by
  obtain ⟨u, hu⟩ := Subtype.val_injective.surjective_comp_right P.u
  replace hu : ∀ g : K.fixingSubgroup, u g = P.u g := congrFun hu
  refine ⟨⟨h, fun i => P.x i, fun i => (P.x i).2, fun χ i => atC χ (P.r i), fun _ => (atC_mem K _).1, ?_,
    fun χ g i => atC χ (u g i), fun _ _ => (atC_mem K _).1, fun χ i => by ext; simp [hu, P.one, Pi.single_apply], fun χ c => ?_⟩,
    fun _ _ => rfl, fun χ g i => by rw [← hu]⟩
  · rw [← A.gal_surj.range_comp]
    refine (CocycleWedge.span_map (Rec.iwasawaFunctionRing₂ 𝒢 (Rec.CompletedUnramifiedIntegers p K)) (Pi.ringHom atC) (fun x => (atC_mem K x).1) P.span).trans
      (congrArg (fun f => Submodule.span _ (Set.range f)) (funext₂ fun g χ => (map_sub (atC χ) _ _).trans ?_))
    rw [evalChar_universalChar, atC_cyc A]; rfl
  · rw [isCocycle_iff, isCharacterCocycle_iff P]; simp only [← hu, Subtype.forall]; rfl

variable {A} (hd : IsDet₀ A d) (rk : Module.finrank ℚ_[p] K = 2 * a) {χ : Rec.Char p 𝒢} {e h : Fin a → PadicAbsoluteGaloisGroup₂ p → ℂ_[p]}
include hd rk

theorem existsUnique_wedge (hχ : A.Reg χ) (he : ∀ i, Rec.IsCocycle K (A.toGal χ) (e i)) (hh : ∀ i, Rec.IsCocycle K (A.toGal χ) (h i)) :
    ∃! x, IsWedge₀ A d χ e (fun i g => h i g) x :=
  (exists_vol hd rk hχ.2).some.existsUnique (zc_option_elim fun i => isCocycle_iff.1 (he i)) fun i => isCocycle_iff.1 (hh i)

theorem exists_dagger₀ (hχ : A.Reg χ) (he : ∀ i, Rec.IsCocycle K (A.toGal χ) (e i)) : ∃ c : Fin a → K.fixingSubgroup →₀ ℂ_[p],
    (∀ i, ∀ g ∈ (c i).support, g ∈ commutator K.fixingSubgroup) ∧ (∀ i j, Gal.val (c i) (fun g => e j g) = 0) ∧
      Gal.IsDagger (fun g => χ.toC (A.gal g)) (fun g => (at₀ χ (d g) : ℂ_[p])) (fun i g => e i g.1) c := by
  classical
  have := pos_of_rank rk
  obtain ⟨V⟩ := exists_vol hd rk hχ.2
  have z := zc_option_elim fun i => isCocycle_iff.1 (he i)
  obtain ⟨c, c0, H⟩ := V.exists_dagger z
  obtain ⟨g, hg⟩ := CocycleWedge.exists_ne A hχ.1
  rw [Rec.IwasawaFamilies.toC_one] at hg
  let c' (i) := ((cb A χ g)⁻¹ • (c i).mapDomain (commutatorOf g)).mapDomain Subtype.val
  have eq (i) {h} (z : IsCharacterCocycle A χ h) : Gal.val (c' i) h = Gal.val (c i) h := by
    rw [Gal.val, Finsupp.linearCombination_mapDomain, map_smul, inv_smul_eq_iff₀ (show cb A χ g ≠ 0 from hg)]
    exact (z.val_mapDomain_com g (c i)).trans (by rw [show Gal.val (c i) (cb A χ) = 0 from c0 i none, zero_mul, sub_zero, smul_eq_mul])
  refine ⟨c', fun i g m => ?_, fun i j => (eq i (z (some j))).trans (c0 i _), fun i => (eq i (z none)).trans (c0 i _), fun g => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m); exact x.2
  · exact mul_left_cancel₀ one_ne_zero ((V.dagger_iff (.id _) z 1 1 c').2 (fun h x zh hx => by
      rw [← H h x zh hx]; simp only [pl, RingHom.id_apply, fun i j => eq i (zh j)]) g)

theorem isDagger_iff {R : Type} [Field R] (f : ℂ_[p] →+* R) (w : R) (hχ : A.Reg χ) (he : ∀ i, Rec.IsCocycle K (A.toGal χ) (e i))
    {c : Fin a → K.fixingSubgroup →₀ R} :
    Gal.IsDagger (fun g => f (χ.toC (A.gal g))) (fun g => w * f (at₀ χ (d g))) (fun i g => f (e i g.1)) c ↔
      (∀ i, Gal.val (c i) (fun g => f (χ.toC (A.gal g)) - 1) = 0) ∧ ∀ (h : Fin a → PadicAbsoluteGaloisGroup₂ p → ℂ_[p]) x,
        (∀ i, Rec.IsCocycle K (A.toGal χ) (h i)) → IsWedge₀ A d χ e (fun i g => h i g) x →
        w * (Matrix.of fun i j => Gal.val (c i) fun g => f (h j g)).det = f x := by
  have := pos_of_rank rk
  have H := (exists_vol hd rk hχ.2).some.dagger_iff f (zc_option_elim fun i => isCocycle_iff.1 (he i)) w 1 c
  simp only [one_mul] at H
  simp only [Gal.IsDagger, Gal.app_mul, IsWedge₀, coe_at, isCocycle_iff]
  refine and_congr .rfl ((forall_congr' fun g => Eq.congr_right ?_).trans (H.trans ⟨fun k h => k _, fun k h => ?_⟩))
  · rw [f.map_det]; congr 1; ext i (_ | j) <;> simp
  · choose F hF using fun l => Subtype.val_injective.surjective_comp_right (h l)
    obtain rfl := funext hF
    exact k F

theorem exists_pres_wedge : ∃ R : A.Pres (a + a), ∀ χ (e h : Fin a → PadicAbsoluteGaloisGroup₂ p → ℂ_[p]) x, A.Reg χ → (∀ i, Rec.IsCocycle K (A.toGal χ) (e i)) →
    (∀ i, Rec.IsCocycle K (A.toGal χ) (h i)) → (R.IsWedge χ (Fin.append e h) x ↔ IsWedge₀ A d χ e (fun i g => h i g) x) := by
  obtain ⟨P, eq⟩ := exists_universalCharacterModule_det hd rk
  let σ : Fin (a + a + 1) ≃ Option (Fin a ⊕ Fin a) := (finSuccEquiv _).trans finSumFinEquiv.symm.optionCongr
  obtain ⟨q, q0, qs⟩ : ∃ q : Fin (a + a + 2) ≃ Unit ⊕ Option (Fin a ⊕ Fin a), q 0 = .inl () ∧ ∀ i, q i.succ = .inr (σ i) :=
    ⟨(finSuccEquiv _).trans (σ.optionCongr.trans ((Equiv.optionEquivSumPUnit _).trans (.sumComm _ _))), by simp⟩
  obtain ⟨R, hr, hu⟩ := CocycleWedge.exists_pres A (P.move q 1)
  refine ⟨R, fun χ e h x r he hh => ?_⟩
  let b := Matrix.vecCons (fun g => (A.toGal χ g : ℂ_[p]) - 1) (Fin.append e h)
  have eb (i) (g : K.fixingSubgroup) : b i g = Option.elim' (cb A χ) (Sum.elim (fun i g => e i g.1) fun i g => h i g.1) (σ i) g := by
    refine i.cases ?_ (Fin.addCases (fun i => ?_) fun i => ?_)
    · exact congrArg (· - 1) (Rec.UnitDeterminants.toGal_eq g.2)
    all_goals simp [b, σ, -Fin.natAdd_eq_addNat, -Equiv.optionCongr_symm]
  have z (i) := (R.iff χ (b i)).1 (by
    simp only [isCocycle_iff, eb]
    exact zc_option_elim (by rintro (i | i); exacts [isCocycle_iff.1 (he i), isCocycle_iff.1 (hh i)]) _)
  have r0 : R.r χ ≠ 0 := fun e => by
    obtain ⟨g, hg⟩ := CocycleWedge.exists_ne A r.2
    obtain ⟨t, ht⟩ := exists_dot (P.move q 1) (A.gal g)
    simp [← ht, dotProduct, ← hr, e] at hg
  have iff (x) : R.IsWedge χ (Fin.append e h) x ↔ ∀ u, (Matrix.of (Matrix.vecCons u fun i => b i ∘ R.x)).det = x * (R.r χ ⬝ᵥ u) := by
    rw [← Matrix.cons_head_tail fun i => b i ∘ R.x]; rfl
  have imp {x} (H : R.IsWedge χ (Fin.append e h) x) : IsWedge₀ A d χ e (fun i g => h i g) x := fun g => by
    refine Eq.trans ?_ ((Rec.UnitDeterminants.det_dot r0 (fun i => (z i).1) ((iff x).1 H) fun j => R.fox χ (g (σ j))).trans (congrArg _ (.symm ?_)))
    · rw [← Matrix.det_submatrix_equiv_self σ, ← Matrix.det_transpose]
      exact congrArg _ (Matrix.ext fun i j => (eb i (g (σ j))).symm.trans ((z i).2 _ (g (σ j)).2))
    · dsimp only
      rw [coe_at, eq, RingHom.map_det, ← Matrix.det_submatrix_equiv_self q]
      refine congrArg _ (Matrix.ext fun i j => i.cases ?_ fun i => ?_) <;> simp [q0, qs, hr, hu, CocycleWedge.Mod.move]
  obtain ⟨y, hy⟩ := Rec.UnitDeterminants.exists_wedge r0 fun i => (z i).1
  rw [← iff] at hy
  exact ⟨imp, fun H => (existsUnique_wedge hd rk r he hh).unique (imp hy) H ▸ hy⟩

end ArtinSoluble.L.CharacterCase
