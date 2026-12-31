import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.GroupAlgebraFiltration.SurfaceRelation.IndependentWords
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Unipotent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.RingFiltration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Submodule FreeAlgebra Module Filter
open scoped Classical
theorem augmentation_mul_le_and_pow_eq_bot {R A Q : Type} [CommRing R] [Ring A] [Algebra R A] [Group Q] (ι : Q →* A) {c} (h : ∀ l : List Q, l.length = c → (l.map (ι · - 1)).prod = 0) {J} (e : J = span R (Set.range (ι · - 1))) : J * J ≤ J ∧ J ^ c = ⊥ := by
  subst e
  rw [span_mul_span, span_pow]
  refine ⟨span_le.2 ?_, span_eq_bot.2 fun x m => ?_⟩
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact Set.mem_of_eq_of_mem (by simp only [map_mul]; noncomm_ring) (sub_mem (sub_mem (subset_span ⟨a * b, rfl⟩) (subset_span ⟨a, rfl⟩)) (subset_span ⟨b, rfl⟩))
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 m
  choose q e using fun i => (f i).2
  simpa [Function.comp_def, ← e] using h (List.ofFn q) (by simp)
theorem exists_subgroup_sub_one_mem {R A G : Type} [CommRing R] [Ring A] [Algebra R A] [Group G] {J : Submodule R A} (h : J * J ≤ J) (t : 1 ⊔ J = ⊤) (v : G →* A) : ∃ D : Subgroup G, ∀ q, q ∈ D ↔ v q - 1 ∈ J :=
  have k := fun u x (m : x ∈ J) => pow_one J ▸ (mul_mem_pow_of_one_sup_eq_top h t one_ne_zero u ((pow_one J).symm ▸ m)).2
  ⟨⟨⟨⟨{q | v q - 1 ∈ J}, fun {a b} s w => by simpa [sub_mul] using add_mem (k (v b) _ s) w⟩, by simp⟩, fun {a} s => by simpa [sub_mul, ← map_mul] using neg_mem (k (v a⁻¹) _ s)⟩, fun _ => .rfl⟩
set_option maxHeartbeats 800000 in
theorem exists_universal_truncated_surface_algebra (R : Type) [CommRing R] {g : ℕ} (i : Fin g) (c : ℕ) : ∃ (A : Type) (_ : Ring A) (_ : Algebra R A) (v : FreeGroup (Fin g ⊕ Fin g) →* A) (J : Submodule R A) (e : Basis {w : List (Fin g ⊕ Fin g) // w.length < c ∧ ¬ [.inl i, .inr i] <:+: w} R A),
    v (rel (.of ∘ .inl) (.of ∘ .inr)) = 1 ∧ (∀ q, v q - 1 ∈ J) ∧ J * J ≤ J ∧ 1 ⊔ J = ⊤ ∧ J ^ c = ⊥ ∧ (∀ x, x ∈ J ↔ ∀ w, w.1.length < 1 → e.repr x w = 0) ∧ (∀ w, e w = (w.1.map fun s => v (.of s) - 1).prod) ∧
    ∀ (B : Type) [Ring B] [Algebra R B] (j : FreeGroup (Fin g ⊕ Fin g) →* B), j (rel (.of ∘ .inl) (.of ∘ .inr)) = 1 → (∀ l : List _, l.length = c → (l.map (j · - 1)).prod = 0) → ∃ f : A →ₐ[R] B, ∀ q, f (v q) = j q := by
  have lf : ∀ r (B : Type) [Ring B] [Algebra R B] (f : FreeAlgebra R (Fin g ⊕ Fin g) →ₐ[R] B), f r = 0 → (∀ x ∈ freeAugmentationSubmodule R _ ^ c, f x = 0) → ∃ f' : (_ ⧸ truncatedRelationIdeal r c) →ₐ[R] B, ∀ x, f' (Ideal.Quotient.mkₐ R _ x) = f x := fun r B _ _ f a b =>
    ⟨Ideal.Quotient.liftₐ _ f fun x m => (TwoSidedIdeal.mem_ker f).1 (TwoSidedIdeal.span_le.2 (by rintro x (rfl | m); exacts [(TwoSidedIdeal.mem_ker f).2 a, (TwoSidedIdeal.mem_ker f).2 (b x m)]) m), fun _ => rfl⟩
  obtain ⟨-, p2, -, p4, p5, p6, -⟩ := map_freeAugmentationSubmodule_properties (0 : FreeAlgebra R (Fin g ⊕ Fin g)) c rfl rfl
  obtain ⟨v, hv⟩ : ∃ v : FreeGroup (Fin g ⊕ Fin g) →* _, ∀ s, v (.of s) - 1 = Ideal.Quotient.mkₐ R (truncatedRelationIdeal 0 c) (ι R s) :=
    ⟨(Units.coeHom _).comp (FreeGroup.lift fun s => (IsNilpotent.isUnit_one_add ⟨c, p2.le (pow_mem_pow _ (p6 s) c)⟩).unit), by simp⟩
  have al : ∀ {A : Type} [Ring A] [Algebra R A] {J : Submodule R A} (v : FreeGroup (Fin g ⊕ Fin g) →* A), J * J ≤ J → 1 ⊔ J = ⊤ → (∀ s, v (.of s) - 1 ∈ J) → ∀ q, v q - 1 ∈ J := fun v a b m q =>
    let ⟨D, d⟩ := exists_subgroup_sub_one_mem a b v; (d q).1 ((Subgroup.closure_le D).2 (Set.range_subset_iff.2 fun s => (d _).2 (m s)) ((FreeGroup.closure_range_of _).ge trivial))
  have := surfaceRelation_sub_leading_term_mem_cube v (al v p4 p5 fun s => hv s ▸ p6 s) (.of ∘ .inl) (.of ∘ .inr)
  rw [← Submodule.map_pow] at this
  obtain ⟨h, h1, h2⟩ := this
  let μ : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) → R := fun s => s.1.elim (fun a => if s.2 = .inr a then 1 else 0) fun a => if s.2 = .inl a then -1 else 0
  obtain ⟨r, r1, r2⟩ : ∃ r, r - ∑ s, μ s • (ι R s.1 * ι R s.2) ∈ freeAugmentationSubmodule R _ ^ 3 ∧ Ideal.Quotient.mkₐ R (truncatedRelationIdeal 0 c) r = v (rel (.of ∘ .inl) (.of ∘ .inr)) - 1 :=
    ⟨h + _, (add_sub_cancel_right h _).symm ▸ h1, by rw [map_add, show Ideal.Quotient.mkₐ R (truncatedRelationIdeal 0 c) h = _ from h2]; simp [μ, hv, Fintype.sum_prod_type, Finset.sum_sub_distrib, ← sub_eq_add_neg]⟩
  have m0 : ∀ s ≠ Sum.inl i, μ (s, .inr i) = 0 := by rintro (s | s) o <;> simp_all [μ, eq_comm (a := i)]
  obtain ⟨q1, q2, q3, q4, q5, q6, -⟩ := map_freeAugmentationSubmodule_properties r c rfl rfl
  have sp := span_words_avoiding_pair_eq_top Sum.inl_ne_inr μ (by simp [μ]) m0 r1 c rfl rfl 1
  obtain ⟨f, hf⟩ := lf 0 _ (Ideal.Quotient.mkₐ R (truncatedRelationIdeal r c)) (map_zero _) fun x m => q2.le (q3 c x m)
  have fv : ∀ s, f (v (.of s)) - 1 = Ideal.Quotient.mkₐ R (truncatedRelationIdeal r c) (ι R s) := fun s => by rw [← hf, ← hv, map_sub, map_one]
  let e := Basis.mk (linearIndependent_words_avoiding_infix Sum.inl_ne_inr μ (by simp [μ]) m0 r1 c) sp.2
  refine ⟨_, _, _, f.toMonoidHom.comp v, _, e, sub_eq_zero.1 (show f _ - 1 = 0 by rw [← map_one f, ← map_sub, ← r2, hf, q1]), al _ q4 q5 fun s => Set.mem_of_eq_of_mem (fv s) (q6 s), q4, q5, q2,
    fun x => Iff.trans ⟨fun m => sp.1 (by rwa [pow_one]), fun m => span_le.2 (by rintro _ ⟨w, o, rfl⟩; exact (Submodule.pow_one _).le (submodule_pow_le_pow_of_mul_le q4 one_ne_zero o.1 (list_prod_map_mem_pow_length q6 w))) m⟩ (mem_span_words_iff_repr_eq_zero e (Basis.mk_apply _ _)),
    fun w => (Basis.mk_apply _ _ w).trans (congrArg (fun y => (w.1.map y).prod) (funext fun s => (fv s).symm)), fun B _ _ j j1 j2 => ?_⟩
  obtain ⟨l1, l2⟩ := augmentation_mul_le_and_pow_eq_bot (R := R) j j2 rfl
  let F := lift R fun s => j (.of s) - 1
  have z : ∀ x ∈ freeAugmentationSubmodule R _ ^ c, F x = 0 := fun x m => l2.le (pow_le_pow_left' (show (freeAugmentationSubmodule R _).map F.toLinearMap ≤ _ from map_le_iff_le_comap.2 (mul_le.2 fun t o => by
    clear o
    suffices ∀ x ∈ span R (Set.range (j · - 1)), F t * x ∈ span R (Set.range (j · - 1)) from fun y o => Set.mem_of_eq_of_mem (s := (span R (Set.range (j · - 1)) : Set B)) (map_mul F t y)
      (this _ (span_le (p := Submodule.comap F.toLinearMap (span R (Set.range (j · - 1)))) |>.2 (by rintro _ ⟨s, rfl⟩; exact subset_span (R := R) ⟨.of s, by simp [F]⟩) o))
    induction t using FreeAlgebra.induction with
    | grade0 r => exact fun x m => by rw [AlgHom.commutes, ← Algebra.smul_def]; exact smul_mem _ r m
    | grade1 s => exact fun x m => l1 (mul_mem_mul (subset_span ⟨.of s, by simp [F]⟩) m)
    | mul _ _ u v => exact fun x m => by rw [map_mul, mul_assoc]; exact u _ (v x m)
    | add _ _ u v => exact fun x m => by rw [map_add, add_mul]; exact add_mem (u x m) (v x m))) c ((Submodule.map_pow _ F c).le ⟨x, m, rfl⟩))
  obtain ⟨f0, e0⟩ := lf 0 B F (map_zero _) z
  have ex : ∀ {A : Type} [Ring A] [Algebra R A] (u : FreeGroup (Fin g ⊕ Fin g) →* A) (k : A →ₐ[R] B), (∀ s, k (u (.of s) - 1) = F (ι R s)) → ∀ q, k (u q) = j q := fun u k o =>
    DFunLike.congr_fun (FreeGroup.ext_hom (k.toMonoidHom.comp u) j fun s => by simpa [F] using o s)
  obtain ⟨f1, e1⟩ := lf r B F (by rw [← e0, r2, map_sub, ex v f0 fun s => by rw [hv, e0], j1, map_one, sub_self]) z
  exact ⟨f1, ex _ f1 fun s => (congrArg f1 (fv s)).trans (e1 _)⟩
set_option maxHeartbeats 800000 in
theorem truncatedGroupRingExists_holds : TruncatedGroupRingExists := by
  intro p _ Q _ _ _ _ _ _ g x _ hp sf c
  obtain ⟨A, _, _, v, J, e, v1, v2, j1, j2, j3, j4, he, un⟩ := exists_universal_truncated_surface_algebra ℤ_[p] ⟨0, sf.1.trans_lt' two_pos⟩ c
  have : Finite {w : List (Fin g ⊕ Fin g) // w.length < c ∧ ¬ [.inl ⟨0, sf.1.trans_lt' two_pos⟩, .inr ⟨0, sf.1.trans_lt' two_pos⟩] <:+: w} := (List.finite_length_lt _ c).subset fun _ o => o.1
  have fi := Module.Finite.of_basis e
  have dn : ∀ D : Subgroup Q, IsClosed (D : Set Q) → (∀ s, x s ∈ D) → ∀ y, y ∈ D := fun D d m => SurfaceGroupOuterActions.M.mk_dense hp sf D d (by rintro (i | i) <;> exact m _)
  let P : ℕ → Submodule ℤ_[p] A := fun n => LinearMap.range ((p : ℤ_[p]) ^ n • .id)
  have p1 : ∀ m n, P m * P n ≤ P (m + n) := fun m n => mul_le.2 (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, by simp [pow_add, smul_smul, mul_comm]⟩)
  have p0 : ∀ {M}, M ≤ P 0 := fun {_} a _ => ⟨a, by simp⟩
  have m1 : ∀ M N, (P 1 ⊔ M) * (P 1 ⊔ N) ≤ P 1 ⊔ M * N := fun M N => by
    rw [Submodule.sup_mul, Submodule.mul_sup M]
    exact sup_le (le_sup_of_le_left ((mul_le_mul' le_rfl p0).trans (p1 1 0))) (sup_le_sup_right ((mul_le_mul' p0 le_rfl).trans (p1 0 1)) _)
  have m2 : ∀ k, (P 1 ⊔ J) ^ k ≤ P 1 ⊔ J ^ k := fun k => by
    induction k with
    | zero => exact le_sup_right
    | succ k i => rw [pow_succ, pow_succ]; exact (mul_le_mul' i le_rfl).trans (m1 _ _)
  have m3 : ∀ n, (P 1 ⊔ J) ^ ((c + 1) * n) ≤ P n := fun n => by
    induction n with
    | zero => exact p0
    | succ n i => rw [Nat.mul_succ, pow_add]; exact (mul_le_mul' i ((m2 _).trans (by rw [pow_succ, j3, Submodule.bot_mul, sup_bot_eq]))).trans (p1 n 1)
  have an : Antitone fun m => (P 1 ⊔ J) ^ m * ⊤ := antitone_nat_of_succ_le fun m => by rw [pow_succ, mul_assoc]; exact mul_le_mul' le_rfl le_top
  have f1 : ∀ {a}, a ∈ P 1 ⊔ J → a ∈ (P 1 ⊔ J) ^ 1 * ⊤ := fun {a} m => mul_one a ▸ Submodule.mul_mem_mul (by rwa [pow_one]) trivial
  have rf : SurfaceGroupOuterActions.A.PadicRingFiltration p fun m => ((P 1 ⊔ J) ^ m * ⊤).toAddSubgroup := ⟨by simp, an, fun {m k _ _} a b => (show (P 1 ⊔ J) ^ m * ⊤ * ((P 1 ⊔ J) ^ k * ⊤) ≤ (P 1 ⊔ J) ^ (m + k) * ⊤ by
    rw [pow_add, mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl ((eq_or_ne k 0).elim (fun o => by simp [o]) fun o => (mul_assoc _ _ _).ge.trans (mul_le_mul' (mul_le.2 fun u _ w q => ?_) le_rfl))
    exact (mul_mem_pow_of_one_sup_eq_top ((m1 J J).trans (sup_le_sup_left j1 _)) (top_le_iff.1 (j2.ge.trans (sup_le_sup_left le_sup_right _))) o u q).1) (mul_mem_mul a b), f1 (mem_sup_left ⟨1, by simp [Nat.cast_smul_eq_nsmul]⟩)⟩
  have ev : FreeGroup.lift (Sum.elim (v.toHomUnits ∘ .of ∘ .inl) (v.toHomUnits ∘ .of ∘ .inr)) = v.toHomUnits := FreeGroup.ext_hom _ _ (by rintro (i | i) <;> simp)
  have zn : ∀ t, ‖zC p t‖ = ‖t‖ := fun t => norm_algebraMap' ℂ_[p] (t : ℚ_[p])
  have ce := (AddMonoidHomClass.isometry_of_norm _ zn).isClosedEmbedding
  choose L c1 c2 using fun w => (SurfaceGroupOuterActions.A.r1_core rf sf (v.toHomUnits ∘ .of ∘ .inl) (v.toHomUnits ∘ .of ∘ .inr) ((PadicSimpsonCocycles.map_surface_relator₃ _ _ _).symm.trans (Units.ext v1)) (by rintro (i | i) <;> exact ⟨f1 (mem_sup_right (v2 _)), by simp⟩)).2
    ((zC p).toAddMonoidHom.comp (e.coord w).toAddMonoidHom) (fun m => ‖(p : ℤ_[p])‖ ^ (m / (c + 1))) ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (PadicInt.norm_natCast_lt_one_iff.2 dvd_rfl)).comp (Nat.tendsto_div_const_atTop c.succ_ne_zero))
    fun m a o => by
      obtain ⟨b, rfl⟩ := ((mul_le_mul' (m3 _) p0).trans (p1 _ 0)) (an (Nat.mul_div_le m (c + 1)) o)
      refine (zn _).trans_le ?_
      simpa using mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  rw [ev, Sum.elim_comp_inl_inr] at c2
  have de : DenseRange (FreeGroup.lift x) := dn (FreeGroup.lift x).range.topologicalClosure (Subgroup.isClosed_topologicalClosure _) fun s => Subgroup.le_topologicalClosure _ ⟨.of s, by simp⟩
  choose L' c3 using fun y w => de.induction_on (p := fun y => L w y ∈ Set.range (zC p)) y (ce.isClosed_range.preimage (c1 w)) fun q => ⟨_, (c2 w q).symm⟩
  let _ := moduleTopology ℤ_[p] A
  have := IsModuleTopology.isTopologicalRing ℤ_[p] A
  have ce' := IsModuleTopology.continuous_of_linearMap e.equivFun.toLinearMap
  have : T2Space A := .of_injective_continuous e.equivFun.injective ce'
  have ci : Continuous fun y => e.equivFun.symm (L' y) := (IsModuleTopology.continuous_of_linearMap e.equivFun.symm.toLinearMap).comp (continuous_pi fun w => ce.isInducing.continuous_iff.2 ((c1 w).congr fun y => (c3 y w).symm))
  have iv : ∀ q, e.equivFun.symm (L' (FreeGroup.lift x q)) = v q := fun q => e.equivFun.symm_apply_eq.2 (funext fun w => ce.injective ((c3 _ w).trans (c2 w q)))
  obtain ⟨ι, ci, iv⟩ : ∃ ι : Q →* A, Continuous ι ∧ ∀ q, ι (FreeGroup.lift x q) = v q := ⟨⟨⟨_, by simpa using iv 1⟩, de.induction_on₂ (isClosed_eq (ci.comp continuous_mul) ((ci.comp continuous_fst).mul (ci.comp continuous_snd)))
    fun a b => (congrArg (e.equivFun.symm <| L' ·) (map_mul _ a b).symm).trans ((iv _).trans ((map_mul v a b).trans (congrArg₂ _ (iv a).symm (iv b).symm)))⟩, ci, iv⟩
  have cc : ∀ w, Continuous fun y => e.repr (ι y - 1) w := fun w => (continuous_apply w).comp (ce'.comp (ci.sub continuous_const))
  have ix : ∀ s, ι (x s) = v (.of s) := fun s => by simpa using iv (.of s)
  have op : ∀ n : ℕ, IsOpen {y | ∃ z, ι y - 1 = p ^ n • z} := fun n => by
    convert isOpen_iInter_of_finite fun w => (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (r := p ^ (-n : ℤ)) (zpow_ne_zero _ (NeZero.ne _))).preimage (cc w)
    ext y
    simp only [Set.mem_iInter, Set.mem_preimage, mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    exact ⟨fun ⟨z, o⟩ w => ⟨e.repr z w, by rw [o, map_nsmul]; simp⟩, fun o => by choose z o using o; exact ⟨e.equivFun.symm z, e.equivFun.injective (funext fun w => by rw [map_nsmul, e.equivFun.apply_symm_apply]; simpa using o w)⟩⟩
  refine ⟨A, _, _, ι, ⟨fi, op, fun l o => j3.le (o ▸ list_prod_map_mem_pow_length (fun y => (j4 _).2 fun w q => de.induction_on y (isClosed_eq (cc w) continuous_const) fun t => (j4 _).1 (iv t ▸ v2 t) w q) l)⟩, fun B _ _ j ⟨_, b2, b3⟩ => ?_, _, e, by simpa only [ix] using he⟩
  obtain ⟨f, hf⟩ := un B (j.comp (FreeGroup.lift x)) (by simp [PadicSimpsonCocycles.map_surface_relator₃, Function.comp_def, show rel (fun i => x (.inl i)) (fun i => x (.inr i)) = 1 from sf.2.1]) fun l o => by simpa [Function.comp_def] using b3 (l.map (FreeGroup.lift x)) (by simpa using o)
  refine ⟨f, funext fun y => sub_eq_zero.1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := B) (Ideal.span {(p : ℤ_[p])}) (Ideal.span_singleton_ne_top PadicInt.irreducible_p.not_isUnit)).le ((mem_iInf _).2 fun n => ?_))⟩
  obtain ⟨t, ⟨a, u⟩, b, w⟩ := de.exists_mem_open (((op n).inter (b2 n)).preimage (continuous_const_mul y⁻¹)) ⟨y, ⟨0, by simp⟩, 0, by simp⟩
  have k := hf t
  rw [← iv, MonoidHom.comp_apply, ← mul_inv_cancel_left y (FreeGroup.lift x t), map_mul ι, map_mul j, sub_eq_iff_eq_add.1 u, sub_eq_iff_eq_add.1 w] at k
  rw [Ideal.span_singleton_pow, show (f ∘ ι) y - j y = (p : ℤ_[p]) ^ n • (j y * b - f (ι y * a)) by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, smul_sub, sub_eq_sub_iff_add_eq_add, add_comm]; simpa only [mul_add, mul_one, map_add, mul_smul_comm, map_nsmul, Function.comp_apply] using k]
  exact smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
end ProPGrothendieck.VirtuallySolubleAction
