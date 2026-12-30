import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.PlaneStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.EquivariantMapsBound

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.A
open Module Function TensorProduct ProPGrothendieck.AbsoluteGenusZero.N
section
variable {Q C V : Type} [Field Q] [Field C] [Algebra Q C] [AddCommGroup V] [Module Q V]
theorem a1_fld [FiniteDimensional Q V] (N : Submodule C (C ⊗[Q] V)) {u} (hu : u ∉ N) : ∃ K : IntermediateField Q C, FiniteDimensional Q K ∧
    ∀ (B : End Q V) (c : C), (∀ n ∈ N, B.baseChange C n ∈ N) → B.baseChange C u - c • u ∈ N → c ∈ K := by
  let T : Subalgebra Q (End Q V × C) :=
    { carrier := {x | (∀ n ∈ N, x.1.baseChange C n ∈ N) ∧ x.1.baseChange C u - x.2 • u ∈ N}
      mul_mem' := fun {x y} a b => ⟨fun n h => by rw [Prod.fst_mul, LinearMap.baseChange_mul]; exact a.1 _ (b.1 n h), by
        convert N.add_mem (a.1 _ b.2) (N.smul_mem y.2 a.2) using 1
        simp only [Prod.fst_mul, Prod.snd_mul, LinearMap.baseChange_mul, End.mul_apply, map_sub, map_smul]
        module⟩
      add_mem' := fun {x y} a b => ⟨fun n h => by rw [Prod.fst_add, LinearMap.baseChange_add]; exact N.add_mem (a.1 n h) (b.1 n h), by
        convert N.add_mem a.2 b.2 using 1
        simp only [Prod.fst_add, Prod.snd_add, LinearMap.baseChange_add, LinearMap.add_apply]
        module⟩
      algebraMap_mem' := fun r => by
        have e : ∀ n, (algebraMap Q (End Q V × C) r).1.baseChange C n = (algebraMap Q (End Q V × C) r).2 • n := fun n => by
          simp [Algebra.algebraMap_eq_smul_one, LinearMap.baseChange_smul, End.one_eq_id]
        exact ⟨fun n h => e n ▸ N.smul_mem _ h, by rw [e, sub_self]; exact N.zero_mem⟩ }
  have : FiniteDimensional Q T := FiniteDimensional.of_injective ((AlgHom.fst Q _ _).comp T.val).toLinearMap ((injective_iff_map_eq_zero _).2 fun x (h : x.1.1 = 0) => by
    have := x.2.2
    rw [h, LinearMap.baseChange_zero, LinearMap.zero_apply, zero_sub, neg_mem_iff] at this
    exact Subtype.ext (Prod.ext h (by_contra fun n => hu ((N.smul_mem_iff n).1 this))))
  let f := (AlgHom.snd Q _ _).comp T.val
  have fd : FiniteDimensional Q f.range := Module.Finite.of_surjective f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
  exact ⟨f.range.toIntermediateField fun x h => f.range.inv_mem_of_algebraic (x := ⟨x, h⟩) ((Algebra.IsAlgebraic.isAlgebraic (⟨x, h⟩ : f.range)).algHom f.range.val), fd,
    fun B c a b => ⟨⟨(B, c), a, b⟩, rfl⟩⟩
theorem mem_of_coordinates_over_subfield_mem (K : Type) [Field K] [Algebra Q K] [Algebra K C] [IsScalarTower Q K C] (z : C ⊗[Q] V) (Y : Submodule C (C ⊗[Q] V))
    (h : ∀ π : C →ₗ[K] K, AlgebraTensorModule.map (Algebra.linearMap K C) .id (AlgebraTensorModule.map π .id z) ∈ Y) : z ∈ Y := by
  let b := Basis.ofVectorSpace K C
  have : ∀ᶠ s : Finset _ in Filter.atTop, ∑ i ∈ s, b i • AlgebraTensorModule.map (Algebra.linearMap K C) .id (AlgebraTensorModule.map (b.coord i) .id z) = z := by
    clear h
    induction z with
    | zero => simp
    | add x y i j => filter_upwards [i, j] with s i j; simp only [map_add, smul_add, Finset.sum_add_distrib, i, j]
    | tmul x y =>
      filter_upwards [Filter.eventually_ge_atTop (b.repr x).support] with s hs
      have := b.linearCombination_repr x
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs _ (by simp)] at this
      conv_rhs => rw [← this, sum_tmul]
      exact Finset.sum_congr rfl fun i _ => by simp [smul_tmul', Algebra.smul_def, mul_comm]
  obtain ⟨s, hs⟩ := this.exists
  exact hs ▸ Y.sum_mem fun i _ => Y.smul_mem _ (h _)
end
section
variable {l : ℕ} [Fact l.Prime] {G Z : Type} [Group G] [AddCommGroup Z] [Module ℚ_[l] Z] (C : Cy l G Z)
theorem a1_two {F K : Type} [Field F] [Field K] [Algebra ℚ_[l] F] [Algebra ℚ_[l] K] [Algebra K F] [IsScalarTower ℚ_[l] K F] [FiniteDimensional ℚ_[l] K] (c : G → K) (hc : ∀ σ ∈ C.H, c σ ≠ 0)
    (Y : Submodule F (F ⊗[ℚ_[l]] Z)) (h : ∀ z ∈ Y, ∀ σ ∈ C.H, (C.t σ).baseChange F z = c σ • z) : finrank F Y ≤ 2 := by
  let W : Submodule K (K ⊗[ℚ_[l]] Z) := ⨅ σ ∈ C.H, End.eigenspace ((C.t σ).baseChange K) (c σ)
  have hW : ∀ z, z ∈ W ↔ ∀ σ ∈ C.H, (C.t σ).baseChange K z = c σ • z := fun z => by simp only [W, Submodule.mem_iInf, End.mem_eigenspace_iff]
  let e := (TensorProduct.congr (evalEquiv ℚ_[l] K) (.refl _ Z)).trans (dualTensorHomEquiv ℚ_[l] (Dual ℚ_[l] K) Z)
  have e0 : ∀ k y φ, e (k ⊗ₜ y) φ = φ k • y := fun k y φ => by simp [e, dualTensorHomEquiv]
  let g : G → End ℚ_[l] (Dual ℚ_[l] K) := fun σ => (LinearMap.mulLeft ℚ_[l] (c σ)).dualMap
  have e1 : ∀ σ z φ, e (c σ • z) φ = e z (g σ φ) ∧ e ((C.t σ).baseChange K z) φ = C.t σ (e z φ) := fun σ z φ => by
    induction z with
    | zero => simp
    | add x y i j => simp only [map_add, smul_add, LinearMap.add_apply, i, j, and_self]
    | tmul x y => simp [smul_tmul', e0, g]
  obtain ⟨_, b⟩ := s1_bound C g fun σ m => LinearMap.dualMap_bijective_iff.2 (mulLeft_bijective₀ _ (hc σ m))
  let f : W →ₗ[ℚ_[l]] equivariantMapSubmodule C g := (e.toLinearMap ∘ₗ W.subtype.restrictScalars _).codRestrict _ fun z σ m => LinearMap.ext fun φ =>
    (e1 σ z φ).1.symm.trans (by rw [← (hW _).1 z.2 σ m]; exact (e1 σ z φ).2)
  have fi : Injective f := fun x y k => Subtype.ext (e.injective (congrArg (fun z : equivariantMapSubmodule C g => z.1) k))
  have := FiniteDimensional.of_injective f fi
  have : FiniteDimensional K W := Module.Finite.of_restrictScalars_finite ℚ_[l] K W
  have r := (LinearMap.finrank_le_finrank_of_injective fi).trans b
  rw [Subspace.dual_finrank_eq, ← finrank_mul_finrank ℚ_[l] K W, mul_comm] at r
  let β := finBasis K W
  let ι : K ⊗[ℚ_[l]] Z →ₗ[K] F ⊗[ℚ_[l]] Z := AlgebraTensorModule.map (Algebra.linearMap K F) .id
  have : Y ≤ Submodule.span F (Set.range fun i => ι (β i)) := fun z m => mem_of_coordinates_over_subfield_mem K z _ fun π => by
    have a : AlgebraTensorModule.map π .id z ∈ W := (hW _).2 fun σ n => by
      rw [← map_smul, ← h z m σ n]
      clear m
      induction z with
      | zero => simp
      | add x y i j => simp only [map_add, i, j]
      | tmul x y => simp
    have := congrArg (ι ∘ₗ W.subtype) (β.sum_repr ⟨_, a⟩)
    rw [map_sum] at this
    refine (show _ = ι _ from this) ▸ Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have fd := FiniteDimensional.span_of_finite F (Set.finite_range fun i => ι (β i))
  exact (Submodule.finrank_mono this).trans ((finrank_range_le_card _).trans (by simpa using Nat.le_of_mul_le_mul_right r finrank_pos))
end
theorem a1_lin {F P Y : Type} [Field F] [AddCommGroup P] [Module F P] [AddCommGroup Y] [Module F Y] (S : Submodule F (P →ₗ[F] Y)) (r4 : finrank F S = 4) (r2 : finrank F P = 2) {x : P} (w0 : x ≠ 0)
    (e : S ⊓ (LinearMap.applyₗ x).ker = ⊥ ∨ finrank F ↥(S ⊓ (LinearMap.applyₗ x).ker) = 4) : ∃ (N : Submodule F P) (u : P), u ∉ N ∧
      (∀ A : End F P, (∃ c : F, A x = c • x) → (∀ n ∈ N, A n ∈ N) ∧ ∃ c : F, A u - c • u ∈ N) ∧ ∀ f ∈ S, (∀ n ∈ N, f n = 0) ∧ (f u = 0 → f = 0) := by
  rcases e with e | e
  · exact ⟨⊥, x, w0, fun A h => ⟨by simp, h.imp fun c e => sub_eq_zero.2 e⟩, fun f m => ⟨by simp, fun k => e.le ⟨m, k⟩⟩⟩
  have := finite_of_finrank_pos (four_pos.trans_eq r4.symm)
  have := finite_of_finrank_pos (two_pos.trans_eq r2.symm)
  have k := fun f (m : f ∈ S) => ((Submodule.eq_of_le_of_finrank_eq inf_le_left (e.trans r4.symm)).ge m).2
  have q := (F ∙ x).finrank_quotient_add_finrank
  rw [finrank_span_singleton w0, r2] at q
  obtain ⟨u, u0, hu⟩ := finrank_eq_one_iff'.1 (Nat.succ.inj q)
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hu : ∀ y, ∃ c : F, y - c • u ∈ F ∙ x := fun y => (hu (Submodule.Quotient.mk y)).imp fun c e => (Submodule.Quotient.eq _).1 e.symm
  refine ⟨_, u, fun m => u0 ((Submodule.Quotient.mk_eq_zero _).2 m), fun A ⟨c, e⟩ => ⟨fun n o => ?_, hu _⟩, fun f m => ?_⟩
  · obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 o
    rw [map_smul, e, smul_comm]
    exact Submodule.smul_mem _ _ o
  · have z : ∀ n ∈ F ∙ x, f n = 0 := (Submodule.span_singleton_le_iff_mem x f.ker).2 (k f m)
    refine ⟨z, fun o => LinearMap.ext fun y => ?_⟩
    obtain ⟨c, e⟩ := hu y
    simpa [o] using z _ e
theorem a1_st {l : ℕ} [Fact l.Prime] {w : ℕ} {G Z : Type} [Group G] [AddCommGroup Z] [Module ℚ_[l] Z] (C : Cy l G Z) (g : G → End ℚ_[l] (Fin w → ℚ_[l])) {E : Subfield ℂ_[l]} (a : E →ₙ+* End ℚ_[l] (Fin w → ℚ_[l]))
    {U : Submodule ℚ_[l] (Fin w → ℚ_[l])} (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] Z)) (la : IsEndomorphismLatticeOnPart C g a L) {f} (m : f ∈ Submodule.span ℂ_[l] (lp a L)) : (∀ i, (C.q i).baseChange ℂ_[l] ∘ₗ f ∈ Submodule.span ℂ_[l] (lp a L)) ∧
      ∀ σ ∈ C.I, ∀ B, ActsOnPlaneAs a (g σ) B → (C.t σ⁻¹).baseChange ℂ_[l] ∘ₗ f ∘ₗ B ∈ Submodule.span ℂ_[l] (lp a L) := by
  obtain ⟨-, -, -, h1, h2⟩ := la
  refine ⟨fun i => ?_, fun σ n B h => ?_⟩
  · refine (Submodule.span_le (p := (Submodule.span ℂ_[l] (lp a L)).comap (LinearMap.llcomp _ _ _ _ ((C.q i).baseChange ℂ_[l])))).2 ?_ m
    rintro _ ⟨o, j, hj, rfl⟩
    exact Submodule.subset_span ⟨o, _, (h2 j hj).1 i, by rw [LinearMap.comp_assoc, LinearMap.baseChange_comp (g := C.q i)]; rfl⟩
  · refine (Submodule.span_le (p := (Submodule.span ℂ_[l] (lp a L)).comap (LinearMap.llcomp _ _ _ _ ((C.t σ⁻¹).baseChange ℂ_[l]) ∘ₗ LinearMap.lcomp ℂ_[l] _ B))).2 ?_ m
    rintro _ ⟨o, j, hj, rfl⟩
    obtain ⟨j', m', e⟩ := (h2 j hj).2.2.2 σ n
    refine Submodule.subset_span ⟨o, j', m', LinearMap.ext fun y => ?_⟩
    have : j' ∘ₗ (a 1).codRestrict U o = C.t σ⁻¹ ∘ₗ (j ∘ₗ (a 1).codRestrict U o) ∘ₗ g σ := LinearMap.ext fun y =>
      e _ _ (by simp [← End.mul_apply, ← map_mul]) (LinearMap.congr_fun ((h1 σ (.inr n)).2.2 1).eq y).symm
    rw [this, LinearMap.baseChange_comp (g := C.t σ⁻¹), LinearMap.baseChange_comp (f := g σ)]
    exact congrArg (fun z => (C.t σ⁻¹).baseChange ℂ_[l] ((j ∘ₗ (a 1).codRestrict U o).baseChange ℂ_[l] z)) (h y)
theorem a1_of (a0 : A0) : A1 := by
  intro l _ w G Z _ _ _ C g E a U L la fs r2 v hv v0
  classical
  by_contra! hn
  have eq := fun f => ((a0 l w G Z C g E a U L la fs).2.2 f).1
  have h1 := la.2.2.2.1
  obtain ⟨r4, si⟩ := fs
  have hp : ∀ x, x ∈ pl a ↔ ∀ e : E, (a e).baseChange ℂ_[l] x = e.1 • x := fun z => by simp only [pl, Submodule.mem_iInf, End.mem_eigenspace_iff]
  have hA : ∀ σ ∈ C.H, ∃ A, ActsOnPlaneAs a (g σ) A ∧ Injective A := fun σ m => by
    obtain ⟨-, k, c⟩ := h1 σ (.inl m)
    refine ⟨((g σ).baseChange ℂ_[l]).restrict fun x n => (hp _).2 fun e => ?_, fun _ => rfl, (injective_iff_map_eq_zero _).2 fun x n => Subtype.ext ?_⟩
    · rw [← End.mul_apply, ← LinearMap.baseChange_mul, ← (c e).eq, LinearMap.baseChange_mul, End.mul_apply, (hp _).1 n, map_smul]
    · obtain ⟨s, hs⟩ := ((g σ).ker.liftQ _ k ∘ₗ (g σ).quotKerEquivRange.symm.toLinearMap).exists_extend
      have : a 1 = s * g σ := LinearMap.ext fun y => by simpa using (LinearMap.congr_fun hs ((g σ).quotKerEquivRange (Submodule.Quotient.mk y))).symm
      have o := (hp _).1 x.2 1
      rw [this, LinearMap.baseChange_mul, End.mul_apply, show (g σ).baseChange ℂ_[l] x.1 = 0 from congrArg Subtype.val n, map_zero] at o
      simpa using o.symm
  choose! A hA iA using hA
  have key : ∀ (N : Submodule ℂ_[l] (pl a)) u, u ∉ N → (∀ σ ∈ C.H, (∀ n ∈ N, A σ n ∈ N) ∧ ∃ c : ℂ_[l], A σ u - c • u ∈ N) →
      (∀ f ∈ Submodule.span ℂ_[l] (lp a L), (∀ n ∈ N, f n = 0) ∧ (f u = 0 → f = 0)) → False := fun N u hu hN hf => by
    obtain ⟨K, _, hK⟩ := a1_fld (N.map (pl a).subtype) (u := u.1) fun ⟨n, m, e⟩ => hu (Subtype.ext e ▸ m)
    have : ∀ σ ∈ C.H, ∃ c : K, c ≠ 0 ∧ A σ u - c.1 • u ∈ N := fun σ m => by
      obtain ⟨i, c, j⟩ := hN σ m
      refine ⟨⟨c, hK (g σ) c (by rintro _ ⟨n, o, rfl⟩; exact ⟨_, i n o, hA σ m n⟩) ⟨_, j, by rw [← hA σ m]; rfl⟩⟩, fun e => hu ?_, j⟩
      rw [show c = 0 from congrArg Subtype.val e, zero_smul, sub_zero] at j
      obtain ⟨n, e⟩ := LinearMap.injective_iff_surjective.1 (fun x y e => Subtype.ext (iA σ m (congrArg Subtype.val e)) : Injective ((A σ).restrict i)) ⟨_, j⟩
      exact iA σ m (congrArg Subtype.val e) ▸ n.2
    choose! c c0 hc using this
    let ε := (LinearMap.applyₗ u).domRestrict (Submodule.span ℂ_[l] (lp a L))
    have := a1_two C c c0 ε.range (by
      rintro _ ⟨f, rfl⟩ σ m
      have := (hf f f.2).1 _ (hc σ m)
      rw [map_sub, map_smul, sub_eq_zero] at this
      exact (LinearMap.congr_fun (eq f f.2 σ m _ (hA σ m)) u).symm.trans this)
    rw [LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun f e => Subtype.ext ((hf f f.2).2 e)), r4] at this
    omega
  have ev : ∀ σ ∈ (C.H : Set G) ∪ C.I, ∀ B, ActsOnPlaneAs a (g σ) B → ∃ c : ℂ_[l], B ⟨v, hv⟩ = c • ⟨v, hv⟩ := fun σ m B h => (hn σ m).imp fun c e => Subtype.ext ((h _).trans e)
  have w0 : (⟨v, hv⟩ : pl a) ≠ 0 := fun e => v0 (congrArg Subtype.val e)
  generalize (⟨v, hv⟩ : pl a) = x at ev w0
  obtain ⟨N, u, hu, i, j⟩ := a1_lin _ r4 r2 w0 (si _ inf_le_left fun f ⟨m, (k : f x = 0)⟩ => ⟨fun i => ⟨(a1_st C g a L la m).1 i, show _ = 0 by simp [k]⟩, fun σ n B h => ⟨(a1_st C g a L la m).2 σ n B h, show _ = 0 by
    obtain ⟨c, e⟩ := ev σ (.inr n) B h
    simp [e, k]⟩⟩)
  exact key N u hu (fun σ m => i _ (ev σ (.inl m) _ (hA σ m))) j
end ProPGrothendieck.FourPuncturedLine.A
