import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem additive_padicInt_eq_zero_of_map_one (f : ℤ_[p] → ℤ_[p]) (hf : ∀ a b, f (a + b) = f a + f b) (h1 : f 1 = 0) (a : ℤ_[p]) : f a = 0 := by
  let F : ℤ_[p] →+ ℤ_[p] := AddMonoidHom.mk' f hf
  have hn : ∀ (n : ℕ) (b : ℤ_[p]), F ((n : ℤ_[p]) * b) = (n : ℤ_[p]) * F b := fun n b => by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]
  have hk : ∀ k : ℕ, ‖F a‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := fun k => by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec k a)
    have e : a = ((a.appr k : ℕ) : ℤ_[p]) * 1 + ((p ^ k : ℕ) : ℤ_[p]) * b := by
      rw [mul_one, Nat.cast_pow, ← hb]; ring
    have h1' : F 1 = 0 := h1
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, e, map_add, hn, hn, h1', mul_zero, zero_add, Nat.cast_pow]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  by_contra h
  obtain ⟨k, hk'⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr h)
  exact absurd (hk k) (not_le.mpr hk')

theorem additive_cusp_eq_zero_of_rel_eq_one {G A : Type} [Group G] [AddCommGroup A] {g : ℕ} {α β : Fin g → G} {y : Fin 1 → G}
    (h : rel α β y = 1) (φ : G → A) (hφ : ∀ u v, φ (u * v) = φ u + φ v) : φ (y 0) = 0 := by
  let F : G →* Multiplicative A := MonoidHom.mk' (fun u => Multiplicative.ofAdd (φ u)) fun u v => by
    rw [hφ, ofAdd_add]
  have h1 := congrArg F h
  rw [rel, map_mul, map_one, map_list_prod, List.map_ofFn, List.prod_eq_one, one_mul] at h1
  · simpa [F] using h1
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    simp only [Function.comp, map_mul, map_inv]
    rw [mul_inv_cancel_comm, mul_inv_cancel]

theorem map_rel₃ {G G' : Type} [Group G] [Group G'] (f : G →* G') {g n : ℕ} (α β : Fin g → G) (y : Fin n → G) :
    f (rel α β y) = rel (fun i => f (α i)) (fun i => f (β i)) (fun c => f (y c)) := by
  simp only [rel, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv]

theorem exists_markSys_one_cusp {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g n : ℕ} {α β : Fin g → F}
    {x : Fin n → F} (hn : n = 1) (V : Subgroup F) (hV : V = ⊤) (h : MarkSys p α β x) :
    ∃ (α' β' : Fin g → V) (y : Fin 1 → V), MarkSys p α' β' y ∧ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf x V y ∧ ∃ c, (y 0 : F) = x c := by
  subst hn hV
  let e : F →* (⊤ : Subgroup F) := Subgroup.topEquiv.symm.toMonoidHom
  have he : Continuous e := continuous_id.subtype_mk _
  refine ⟨fun i => e (α i), fun i => e (β i), fun c => e (x c), ⟨h.1, h.2.1, ?_, fun P _ _ hP a b ξ hr => ?_⟩,
    ⟨fun c => ⟨c, 1, by simp [e]⟩, fun c t => ⟨c, t, trivial, by simp [e]⟩⟩, 0, rfl⟩
  · rw [← map_rel₃, h.2.2.1, map_one]
  · obtain ⟨t, ⟨h1, h2⟩, h3⟩ := h.2.2.2 P hP a b ξ hr
    refine ⟨t.comp (⊤ : Subgroup F).subtype, ⟨h1.comp_continuous continuous_subtype_val, h2⟩, fun t' ht' => ?_⟩
    rw [← h3 (t'.comp e) ⟨ht'.1.comp_continuous he, ht'.2⟩]
    rfl

theorem weight_one_form_eq_zero_of_one_cusp {X : Ctx p} (M : Mod X) (hn : X.P.n = 1) (hV : M.V = ⊤) 
    (hf : ∀ v : M.V, M.ab (v : X.F) = 0 → ∀ φ ∈ HomsOfWeight₂ p X.ρ M.V 1, φ v = 0) (y : M.up.V)
    (hy : M.up.ab (y : X.P.F) = 0) (φ : M.up.V → ℂ_[p]) (hφ : φ ∈ HomsOfWeight₂ p X.P.ρ M.up.V 1) : φ y = 0 := by
  obtain ⟨H, h1, h2, ⟨h3, h4⟩, h5⟩ := hφ
  have hm : ∀ u : X.P.F, u ∈ M.up.V := fun u => (M.hV u).2 (hV ▸ trivial)
  let F : X.P.F →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun u => Multiplicative.ofAdd (φ ⟨u, hm u⟩))
    fun u v => by rw [← ofAdd_add, ← h4]; rfl
  have hc : Continuous fun u : X.P.F => φ ⟨u, hm u⟩ := h3.comp (continuous_id.subtype_mk _)
  have hR : ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x ≤ F.ker := by
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal ?_)
      (isClosed_eq (continuous_ofAdd.comp hc) continuous_const)
    rintro _ ⟨c, rfl⟩
    obtain ⟨α', β', y', hM, -, c', hc'⟩ := exists_markSys_one_cusp hn M.up.V (eq_top_iff.mpr fun u _ => hm u) X.P.hyp.2.1
    have := additive_cusp_eq_zero_of_rel_eq_one hM.2.2.1 φ h4
    have hcc : c = c' := Fin.ext (by have := c.2; have := c'.2; omega)
    show Multiplicative.ofAdd (φ ⟨_, _⟩) = 1
    rw [show (⟨X.P.x c, hm _⟩ : M.up.V) = y' 0 from Subtype.ext (hcc ▸ hc'.symm), this]
    rfl
  have hE : ∀ u v : X.P.F, X.pr u = X.pr v → φ ⟨u, hm u⟩ = φ ⟨v, hm v⟩ := fun u v huv => by
    have := hR ((X.pr_ker (u⁻¹ * v)).1 (by rw [map_mul, map_inv, huv, inv_mul_cancel]))
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
    exact this
  let r : X.F → X.P.F := Function.surjInv X.pr_surjective₅
  have hr : ∀ v, X.pr (r v) = v := Function.surjInv_eq X.pr_surjective₅
  have hq : IsQuotientMap X.pr := (X.pr_cont.isClosedMap).isQuotientMap X.pr_cont X.pr_surjective₅
  have hc' : Continuous fun v : X.F => φ ⟨r v, hm _⟩ := hq.continuous_iff.mpr (by
    convert hc using 1
    funext u
    exact hE _ _ (hr _))
  have hw : (fun v : M.V => φ ⟨r v, hm _⟩) ∈ HomsOfWeight₂ p X.ρ M.V 1 := by
    refine ⟨H, h1, fun τ hτ => (X.mem_H0_iff₂ τ).1 (h2 hτ), ⟨hc'.comp continuous_subtype_val, fun u v => ?_⟩,
      fun σ hσ u hu => ?_⟩
    · rw [← h4]
      exact hE _ _ (by simp [hr])
    · rw [← h5 ⟨σ, h2 hσ⟩ hσ ⟨r u, hm _⟩ (hm _)]
      exact hE _ _ (by rw [hr, X.pr_eq ⟨σ, h2 hσ⟩ σ rfl, hr])
  have := hf ⟨X.pr y, (M.hV _).1 y.2⟩ ((M.hab _ y.2).symm.trans hy) _ hw
  exact (hE _ _ (hr _)).symm.trans this

theorem rel_one_cusp_eq_prod_commutator_mul {G : Type} [Group G] {g : ℕ} (a b : Fin g → G) (ξ : Fin 1 → G) :
    rel a b ξ = (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod * ξ 0 := by
  unfold rel
  rw [List.ofFn_succ (f := ξ), List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]

theorem freeProPBasis_marking_of_one_cusp {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {V : Subgroup F} {g : ℕ}
    {α β : Fin g → V} {y : Fin 1 → V} (h : MarkSys p α β y) :
    IsFreeProPBasis p V (g + g) fun r => Sum.elim α β (finSumFinEquiv.symm r) := by
  intro P _ _ hP a
  let a1 : Fin g → P := fun i => a (finSumFinEquiv (Sum.inl i))
  let b1 : Fin g → P := fun i => a (finSumFinEquiv (Sum.inr i))
  let ξ : Fin 1 → P := fun _ => ((List.ofFn fun i => a1 i * b1 i * (a1 i)⁻¹ * (b1 i)⁻¹).prod)⁻¹
  have hr : rel a1 b1 ξ = 1 := by rw [rel_one_cusp_eq_prod_commutator_mul, mul_inv_cancel]
  obtain ⟨t, ⟨ht1, ht2, ht3, -⟩, hu⟩ := h.2.2.2 P hP a1 b1 ξ hr
  refine ⟨t, ⟨ht1, fun r => ?_⟩, fun f ⟨hf1, hf2⟩ => hu f ⟨hf1, fun i => ?_, fun i => ?_, fun c => ?_⟩⟩
  · obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r
    simp only [Equiv.symm_apply_apply]
    cases s with
    | inl i => exact ht2 i
    | inr i => exact ht3 i
  · simpa only [Equiv.symm_apply_apply, Sum.elim_inl] using hf2 (finSumFinEquiv (Sum.inl i))
  · simpa only [Equiv.symm_apply_apply, Sum.elim_inr] using hf2 (finSumFinEquiv (Sum.inr i))
  · have hα : ∀ i, f (α i) = a1 i := fun i => by simpa only [Equiv.symm_apply_apply, Sum.elim_inl] using hf2 (finSumFinEquiv (Sum.inl i))
    have hβ : ∀ i, f (β i) = b1 i := fun i => by simpa only [Equiv.symm_apply_apply, Sum.elim_inr] using hf2 (finSumFinEquiv (Sum.inr i))
    have h1 := congrArg f h.2.2.1
    rw [map_rel₃, map_one, rel_one_cusp_eq_prod_commutator_mul] at h1
    simp only [hα, hβ] at h1
    rw [Subsingleton.elim c 0]
    exact eq_inv_of_mul_eq_one_right h1

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
