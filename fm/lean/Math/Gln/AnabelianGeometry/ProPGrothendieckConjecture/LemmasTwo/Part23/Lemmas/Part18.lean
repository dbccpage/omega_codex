import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open ProPGrothendieck.AbsoluteGenusZero Module Function IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
theorem mc_in {K H V Γ : Type} [Field K] [AddCommGroup H] [Module K H] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {η : Γ → End K H} {ρ : Γ → End K V} (s : ∀ W : Submodule K H, (∀ γ, ∀ x ∈ W, η γ x ∈ W) → W = ⊥ ∨ W = ⊤) {B : Set (H →ₗ[K] V)}
    (h : ∀ γ, ∀ T ∈ B, T ∘ₗ η γ = ρ γ ∘ₗ T) : ∃ (k : ℕ) (T : Fin k → _), (∀ l, T l ∈ B) ∧ (∀ v : Fin k → H, ∑ l, T l (v l) = 0 → v = 0) ∧ ∀ U ∈ B, U.range ≤ ⨆ l, (T l).range := by
  obtain ⟨_, ⟨k, T, a, b, rfl⟩, m⟩ := wellFounded_gt.has_min {W | ∃ (k : ℕ) (T : Fin k → _), (∀ l, T l ∈ B) ∧ (∀ v : Fin k → H, ∑ l, T l (v l) = 0 → v = 0) ∧ W = ⨆ l, (T l).range} ⟨_, 0, nofun, nofun, fun _ _ => Subsingleton.elim .., rfl⟩
  refine ⟨k, T, a, b, fun U u => by_contra fun n => ?_⟩
  have z := (s ((⨆ l, (T l).range).comap U) fun γ x o => Submodule.mem_comap.2 <| Set.mem_of_eq_of_mem (LinearMap.congr_fun (h γ U u) x) ((iSup_le fun l => by
    rintro _ ⟨y, rfl⟩; exact Submodule.mem_iSup_of_mem l ⟨_, LinearMap.congr_fun (h γ _ (a l)) y⟩ : _ ≤ (⨆ l, (T l).range).comap (ρ γ)) o)).resolve_right fun o => n (LinearMap.range_le_iff_comap.2 o)
  refine m _ ⟨_, Fin.cons U T, Fin.cases u a, fun v o => ?_, rfl⟩ (lt_of_le_of_ne (iSup_le fun l => le_iSup_of_le l.succ le_rfl) fun e => n ((le_iSup_of_le 0 le_rfl).trans e.ge))
  rw [Fin.sum_univ_succ] at o
  have : v 0 = 0 := z.le (Set.mem_of_eq_of_mem (eq_neg_of_add_eq_zero_left o) (neg_mem (sum_mem fun l _ => Submodule.mem_iSup_of_mem (p := fun l => (T l).range) l ⟨v l.succ, rfl⟩)) :)
  exact funext (Fin.cases this (congrFun (b (v ·.succ) (by simpa [this] using o))))
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] {r : ℕ} {C : Fin r → IntermediateField (Qb p) Ω}
theorem mc_S (cv : ∀ i, Cv (C i) ∅) (τ : ℂ_[p] ≃+* ℂ_[p]) (c : Continuous τ) (c' : Continuous τ.symm) : ∃ S : CurveHomProduct p C ≃+ CurveHomProduct p C, (∀ a y, S (a • y) = τ a • S y) ∧ (∀ B ∈ AbsoluteGenusZero.CurveCorrespondenceOperators p C, ∀ y, S (B y) = B (S y)) ∧ ∀ g σ a ρ, IsCurvePermutingAction C g σ a ρ → ∀ y, S (ρ y) = ρ (S y) := by
  let F := fun (τ : ℂ_[p] ≃+* ℂ_[p]) (c : Continuous τ) (y : CurveHomProduct p C) => show CurveHomProduct p C from fun i => have m := mem_hc_of_mem_span (y i); ⟨τ ∘ (y i).1, Submodule.subset_span ⟨c.comp m.1, fun u v => by simp [m.2.1], fun u o => by simp [m.2.2 u o]⟩⟩
  refine ⟨⟨⟨F τ c, F _ c', fun y => funext fun i => Subtype.ext (funext fun u => τ.symm_apply_apply _), fun y => funext fun i => Subtype.ext (funext fun u => τ.apply_symm_apply _)⟩, fun _ _ => funext fun i => Subtype.ext (funext fun u => map_add τ ..)⟩,
    fun a y => funext fun i => Subtype.ext (funext fun u => map_mul τ ..), ?_, fun g σ a ρ h y => funext (σ.surjective.forall.2 fun i => Subtype.ext (funext fun v => (exists_intertwining_geometric_element h i v).elim fun u o => (congrArg τ ((h i).2.2 y u v o)).trans ((h i).2.2 (F τ c y) u v o).symm))⟩
  rintro B ⟨i, j, a, N, f, -, h⟩ y
  refine funext fun k => Subtype.ext (funext fun u => show τ ((B y k).1 u) = (B (F τ c y) k).1 u from ?_)
  obtain rfl | n := eq_or_ne k j
  · have := (cv k).2.2.2.1
    have := isGalois_of_isAlgClosed_of_charZero (C k)
    have := compactSpace_Ge (C k)
    have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
    have pw : ∀ (z : CurveHomProduct p C) (n : ℕ), (z k).1 (u ^ n) = n * (z k).1 u := fun z n => n.rec (by simpa using (mem_hc_of_mem_span (z k)).2.1 1 1) fun n q => by rw [pow_succ, (mem_hc_of_mem_span (z k)).2.1, q]; push_cast; ring
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 N.toSubgroup.index_ne_zero_of_finite) ?_
    rw [← pw, ← map_natCast τ, ← map_mul, ← pw, (h y).2 ⟨_, N.toSubgroup.pow_index_mem u⟩, (h _).2 ⟨_, N.toSubgroup.pow_index_mem u⟩]
    exact τ.toAddEquiv.map_finsum _
  rw [(h y).1 k n, (h _).1 k n]; exact map_zero τ
theorem mc_abs {Γ H V : Type} [Group Γ] [AddCommGroup H] [Module ℂ_[p] H] [AddCommGroup V] [Module ℂ_[p] V] {ρ : Γ → End ℂ_[p] V} {𝓒 : Set (End ℂ_[p] V)}
    (hS : ∀ τ : ℂ_[p] ≃+* ℂ_[p], Continuous τ → Continuous τ.symm → ∃ S : V ≃+ V, (∀ a y, S (a • y) = τ a • S y) ∧ (∀ B ∈ 𝓒, ∀ y, S (B y) = B (S y)) ∧ ∀ γ y, S (ρ γ y) = ρ γ (S y)) {ω : Γ →* End ℂ_[p] H} {δ : Γ} {n : ℕ} {θ : ℂ_[p]} (n0 : n ≠ 0) (pr : IsPrimitiveRoot θ n)
    (sp : ⨆ μ : {μ : ℂ_[p] // IsPrimitiveRoot μ n}, (ω δ).eigenspace μ = ⊤) (hR : ∀ μ, IsPrimitiveRoot μ n → ∃ (τ : ℂ_[p] ≃+* ℂ_[p]) (R : H ≃+ H), Continuous τ ∧ Continuous τ.symm ∧ τ θ = μ ∧ (∀ a x, R (a • x) = τ a • R x) ∧ ∀ γ x, R (ω γ x) = ω γ (R x))
    {η : Γ →* End ℂ_[p] ((ω δ).eigenspace θ)} (hη : ∀ γ x, (η γ x).1 = ω γ x) {Z : Subfield ℂ_[p]} {ε : End ℂ_[p] V} {k} {T : Fin k → _ →ₗ[ℂ_[p]] V} (z : Z ≤ ℚ⟮θ⟯.toSubfield) (h2 : ∀ γ, True ∧ Commute ε (ρ γ) ∧ ∀ U ∈ Set.range T, U ∘ₗ η γ = ρ γ ∘ₗ U) (h3 : ε ∈ Submodule.span Z 𝓒) (h4 : ε * ε = ε) (h5 : ε ≠ 0) (h6 : ε.range = ⨆ U ∈ Set.range T, U.range) (t2 : ∀ v : Fin k → _, ∑ l, T l (v l) = 0 → v = 0) :
    ∃ (ε' : End ℂ_[p] V) (k : ℕ) (T : Fin k → H →ₗ[ℂ_[p]] V), ((∀ γ, Commute ε' (ρ γ) ∧ ∀ U ∈ Set.range T, U ∘ₗ ω γ = ρ γ ∘ₗ U) ∧ ε' ∈ Submodule.span (⊥ : Subfield ℂ_[p]) 𝓒 ∧ ε' * ε' = ε' ∧ ε' ≠ 0 ∧ ε'.range = ⨆ U ∈ Set.range T, U.range) ∧ Injective fun v : Fin k → H => ∑ l, T l (v l) := by
  classical
  rw [iSup_range] at h6
  have tr : ∀ l γ x, T l (η γ x) = ρ γ (T l x) := fun l γ => LinearMap.congr_fun ((h2 γ).2.2 _ ⟨l, rfl⟩)
  have it : IsIntegral ℚ θ := .of_pow n0.bot_lt (pr.pow_eq_one ▸ isIntegral_one)
  have := adjoin.finiteDimensional it
  let g := AdjoinSimple.gen ℚ θ
  have pg : IsPrimitiveRoot g n := .of_map_of_injective (f := ℚ⟮θ⟯.val) pr Subtype.val_injective
  choose τ R c1 c2 c3 c4 c5 using fun f : ℚ⟮θ⟯ →ₐ[ℚ] ℂ_[p] => hR _ (pg.map_of_injective f.injective)
  have ex : ∀ {f f' : ℚ⟮θ⟯ →ₐ[ℚ] ℂ_[p]}, f g = f' g → f = f' := fun o => (adjoin.powerBasis it).algHom_ext o
  have c6 : ∀ f (x : ℚ⟮θ⟯), τ f x = f x := fun f => DFunLike.congr_fun (ex (f := (τ f).toRingHom.toRatAlgHom.comp ℚ⟮θ⟯.val) (c3 f))
  choose S s1 s2 s3 using fun f => hS (τ f) (c1 f) (c2 f)
  obtain ⟨m, c, E, e0⟩ := Submodule.mem_span_set'.1 h3
  obtain ⟨e, e1⟩ : ∃ e : _ → End ℂ_[p] V, ∀ f, e f = ∑ i, τ f (c i) • (E i).1 := ⟨_, fun _ => rfl⟩
  have e2 : ∀ f y, e f (S f y) = S f (ε y) := fun f y => by
    rw [e1, ← e0, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]; exact Finset.sum_congr rfl fun i _ => ((s1 f (c i) _).trans (congrArg _ (s2 f _ (E i).2 y))).symm
  have e3 : ∀ f γ, Commute (e f) (ρ γ) := fun f γ => LinearMap.ext ((S f).surjective.forall.2 fun y => by rw [End.mul_apply, End.mul_apply, ← s3, e2, e2, ← s3, ← End.mul_apply, (h2 γ).2.1.eq, End.mul_apply])
  have ev : ∀ y ∈ ε.range, ρ δ y = θ • y := fun y o => End.mem_eigenspace_iff.1 ((h6.le.trans (iSup_le fun l => by
    rintro _ ⟨x, rfl⟩; exact End.mem_eigenspace_iff.2 (by rw [← tr, ← map_smul]; exact congrArg _ (Subtype.ext ((hη δ x).trans (End.mem_eigenspace_iff.1 x.2))))) : _ ≤ (ρ δ).eigenspace θ) o)
  have e4 : ∀ f f', ∀ y ∈ ε.range, e f (S f' y) = if f = f' then S f' y else 0 := fun f f' y o => by
    split_ifs with q
    · obtain ⟨y, rfl⟩ := o
      rw [q, e2, ← End.mul_apply, h4]
    obtain ⟨w, u⟩ := (S f).surjective (S f' y)
    have := LinearMap.congr_fun (e3 f δ).eq (S f' y)
    rw [End.mul_apply, End.mul_apply, ← s3, ev y o, s1, map_smul, c3, ← u, e2, ← s3, ev _ ⟨w, rfl⟩, s1, c3, ← sub_eq_zero, ← sub_smul, ← e2, u] at this
    exact (smul_eq_zero.1 this).resolve_left fun o => q (ex (sub_eq_zero.1 o).symm)
  have e5 : ∀ f, ∀ y ∈ ε.range, (∑ f, e f) (S f y) = S f y := fun f y o => by simp [e4 _ f y o]
  obtain ⟨P, p1, p2⟩ : ∃ P : H →ₗ[ℂ_[p]] (ω δ).eigenspace θ, (∀ x : (ω δ).eigenspace θ, P x = x) ∧ ∀ μ ≠ θ, ∀ x ∈ (ω δ).eigenspace μ, P x = 0 :=
    have q : IsCompl ((ω δ).eigenspace θ) (⨆ μ ≠ θ, (ω δ).eigenspace μ) := ⟨(ω δ).eigenspaces_iSupIndep θ, codisjoint_iff_le_sup.2 (sp.ge.trans (iSup_le fun μ => (eq_or_ne μ.1 θ).elim (fun o => o ▸ le_sup_left) fun o => le_sup_of_le_right (le_iSup₂_of_le _ o le_rfl)))⟩
    ⟨Submodule.projectionOnto _ _ q, Submodule.projectionOnto_apply_left q, fun μ o x m => Submodule.projectionOnto_apply_right q ⟨x, Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem o m)⟩⟩
  have p3 : ∀ f f' (x : (ω δ).eigenspace θ), P ((R f).symm (R f' x)) = if f = f' then x else 0 := fun f f' x => by
    split_ifs with q
    · rw [q, AddEquiv.symm_apply_apply, p1]
    exact p2 ((τ f).symm (f' g)) (fun o => q (ex ((c3 f).symm.trans ((τ f).symm_apply_eq.1 o).symm))) _ (End.mem_eigenspace_iff.2 ((R f).injective (by
      rw [c5, c4, AddEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, ← c5, End.mem_eigenspace_iff.1 x.2, c4, c3]; rfl)))
  have ind : ∀ A : AddSubgroup H, (∀ f (x : (ω δ).eigenspace θ), R f x ∈ A) → ∀ x, x ∈ A := fun A h x => Submodule.iSup_induction _ (motive := (· ∈ A)) (sp.ge trivial) (fun μ x m => by
    obtain ⟨t, -, -, -, q, -⟩ := hR _ μ.2
    obtain ⟨f, q⟩ : ∃ f : ℚ⟮θ⟯ →ₐ[ℚ] ℂ_[p], f g = μ := ⟨t.toRingHom.toRatAlgHom.comp ℚ⟮θ⟯.val, q⟩
    simpa using h f ⟨(R f).symm x, End.mem_eigenspace_iff.2 ((R f).injective (by rw [c5, c4, AddEquiv.apply_symm_apply, c3, End.mem_eigenspace_iff.1 m, ← q]; rfl))⟩) A.zero_mem fun _ _ => A.add_mem
  obtain ⟨U, u1⟩ : ∃ U : Fin k → H →ₗ[ℂ_[p]] V, ∀ l x, U l x = ∑ f, S f (T l (P ((R f).symm x))) := ⟨fun l => ⟨⟨fun x => ∑ f, S f (T l (P ((R f).symm x))), fun _ _ => by simp only [map_add, Finset.sum_add_distrib]⟩, fun b x => by
    rw [RingHom.id_apply]
    exact .trans (Finset.sum_congr rfl fun f _ => by rw [show (R f).symm (b • x) = (τ f).symm b • (R f).symm x from (R f).injective (by simp [c4]), map_smul, map_smul, s1, RingEquiv.apply_symm_apply]) Finset.smul_sum.symm⟩, fun _ _ => rfl⟩
  have u2 : ∀ l f (x : (ω δ).eigenspace θ), U l (R f x) = S f (T l x) := fun l f x => by rw [u1, Finset.sum_eq_single f (fun f' _ o => by simp [p3, o]) (by simp), p3, if_pos rfl]
  have tl : ∀ l x, T l x ∈ ε.range := fun l x => h6.ge (Submodule.mem_iSup_of_mem l ⟨x, rfl⟩)
  refine ⟨∑ f, e f, k, U, ⟨fun γ => ⟨.sum_left _ _ _ fun f _ => e3 f γ, ?_⟩, ?_, ?_, fun o => h5 (LinearMap.ext fun y => ?_), le_antisymm ?_ (iSup₂_le ?_)⟩, fun v w o => funext fun l => sub_eq_zero.1 ?_⟩
  · rintro _ ⟨l, rfl⟩
    exact LinearMap.ext (ind ((U l ∘ₗ ω γ).eqLocus (ρ γ ∘ₗ U l)).toAddSubgroup fun f x => show U l (ω γ _) = ρ γ (U l _) by rw [← c5, ← hη, u2, u2, tr, s3])
  · simp only [e1]
    rw [Finset.sum_comm]
    refine sum_mem fun i _ => ?_
    rw [← Finset.sum_smul, Finset.sum_congr rfl fun f _ => c6 f ⟨_, z (c i).2⟩, ← trace_eq_sum_embeddings]
    exact Submodule.smul_mem _ (⟨_, SubfieldClass.ratCast_mem _ _⟩ : (⊥ : Subfield ℂ_[p])) (Submodule.subset_span (E i).2)
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => LinearMap.ext ((S f).surjective.forall.2 fun y => by rw [End.mul_apply, e2, e5 f _ ⟨y, rfl⟩])
  · exact (map_eq_zero_iff _ (AddEquiv.injective _)).1 ((e5 ℚ⟮θ⟯.val _ ⟨y, rfl⟩).symm.trans (LinearMap.congr_fun o _))
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.sum_apply]
    refine sum_mem fun f _ => ?_
    obtain ⟨y, rfl⟩ := (S f).surjective y
    rw [e2]
    exact Submodule.iSup_induction _ (motive := fun y => S f y ∈ _) (h6.le ⟨y, rfl⟩) (by rintro l _ ⟨x, rfl⟩; exact Submodule.mem_iSup_of_mem (U l) (Submodule.mem_iSup_of_mem ⟨l, rfl⟩ ⟨_, u2 l f x⟩)) (by simp) fun _ _ a b => by rw [map_add]; exact add_mem a b
  · rintro _ ⟨l, rfl⟩ _ ⟨x, rfl⟩
    exact u1 l x ▸ sum_mem fun f _ => ⟨_, e5 f _ (tl ..)⟩
  have rc := ind ((∑ f, (R f).toAddMonoidHom.comp (((Submodule.subtype _ ∘ₗ P).toAddMonoidHom).comp (R f).symm.toAddMonoidHom)).eqLocus (.id _)) (fun f x => by
    rw [AddMonoidHom.eqLocus, ← AddSubgroup.mem_toAddSubmonoid, AddMonoidHom.mem_eqLocusM, AddMonoidHom.finsetSum_apply, Finset.sum_eq_single f (fun f' _ o => by simp [p3, o]) (by simp)]; simp [p1]) (v l - w l)
  refine (Eq.symm rc).trans ((AddMonoidHom.finsetSum_apply ..).trans (Finset.sum_eq_zero fun f _ => (congrArg (fun x : (ω δ).eigenspace θ => R f x) (congrFun (t2 (fun l => P ((R f).symm (v l - w l))) ((S f).injective ?_)) l)).trans (map_zero _)))
  have := congrArg (e f) (sub_eq_zero.2 o)
  simp only [← Finset.sum_sub_distrib, ← map_sub (U _)] at this
  simp only [u1, map_sum, fun f' l x => e4 f f' _ (tl l x), Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
  rwa [map_sum, map_zero, ← map_zero (e f)]
theorem mc_main {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup H] [Module ℂ_[p] H] {π : Γ → Qb p → Qb p} {ω : Γ →* End ℂ_[p] H} {δ : Γ} {n : ℕ} {θ : ℂ_[p]} (n0 : n ≠ 0) (pr : IsPrimitiveRoot θ n)
    (sp : ⨆ μ : {μ : ℂ_[p] // IsPrimitiveRoot μ n}, (ω δ).eigenspace μ = ⊤) (hR : ∀ μ, IsPrimitiveRoot μ n → ∃ (τ : ℂ_[p] ≃+* ℂ_[p]) (R : H ≃+ H), Continuous τ ∧ Continuous τ.symm ∧ τ θ = μ ∧ (∀ a x, R (a • x) = τ a • R x) ∧ ∀ γ x, R (ω γ x) = ω γ (R x))
    {η : Γ →* End ℂ_[p] ((ω δ).eigenspace θ)} (hη : ∀ γ x, (η γ x).1 = ω γ x) {Z ε k} {T : Fin k → _} (z : Z ≤ ℚ⟮θ⟯.toSubfield) (mo : IsCurveMotiveRealization C π η Z ε (Set.range T)) (t2 : ∀ v : Fin k → _, ∑ l, T l (v l) = 0 → v = 0) :
    ∃ (ε' : _) (k : ℕ) (T : Fin k → H →ₗ[ℂ_[p]] CurveHomProduct p C), IsCurveMotiveRealization C π ω ⊥ ε' (Set.range T) ∧ Injective fun v : Fin k → H => ∑ l, T l (v l) := by
  obtain ⟨σ, a, ρ, h1, h2, h3, h4, h5, h6⟩ := mo
  obtain ⟨ε', k, U, ⟨u, v⟩, w⟩ := mc_abs (fun τ c c' => (mc_S (fun i => (h1 i).1) τ c c').imp fun _ o => ⟨o.1, o.2.1, fun γ => o.2.2 _ _ _ _ (h2 γ).1⟩) n0 pr sp hR hη z (fun γ => ⟨trivial, (h2 γ).2⟩) h3 h4 h5 h6 t2
  exact ⟨ε', k, U, ⟨σ, a, ρ, h1, fun γ => ⟨(h2 γ).1, u γ⟩, v⟩, w⟩
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
