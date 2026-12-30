import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module Filter Topology
open scoped commutatorElement
section
variable {Γ : Type} [Group Γ]
theorem map_derivedSeries_derivedSeries (m d : ℕ) : (derivedSeries (derivedSeries Γ m) d).map (Subgroup.subtype _) = derivedSeries Γ (m + d) := by
  induction d with
  | zero => rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype, add_zero]
  | succ d ih => rw [derivedSeries_succ, Subgroup.map_commutator, ih]; rfl
theorem exists_common_eigenvector_of_commute₃ {K U I : Type} [Field K] [IsAlgClosed K] [AddCommGroup U] [Module K U] [FiniteDimensional K U] [Nontrivial U] (s : I → End K U) (c : ∀ i j, Commute (s i) (s j)) :
    ∃ v ≠ 0, ∃ χ : I → K, ∀ i, s i v = χ i • v := by
  obtain ⟨V, ⟨a, b⟩, m⟩ := IsArtinian.set_has_minimal {V : Submodule K U | V ≠ ⊥ ∧ ∀ i, ∀ v ∈ V, s i v ∈ V} ⟨⊤, top_ne_bot, fun _ _ _ => trivial⟩
  have := Submodule.nontrivial_iff_ne_bot.2 a
  have : ∀ i, ∃ μ : K, ∀ v ∈ V, s i v = μ • v := fun i => by
    obtain ⟨μ, h⟩ := End.exists_eigenvalue ((s i).restrict (b i))
    obtain ⟨w, h⟩ := h.exists_hasEigenvector
    refine ⟨μ, fun v o => End.mem_eigenspace_iff.1 ((inf_le_left.eq_of_not_lt (m (V ⊓ (s i).eigenspace μ) ⟨(Submodule.ne_bot_iff _).2 ⟨w, ⟨w.2, End.mem_eigenspace_iff.2 (congrArg Subtype.val h.apply_eq_smul)⟩,
      fun z => h.2 (Subtype.ext z)⟩, fun j u z => ⟨b j u z.1, End.mem_eigenspace_iff.2 ?_⟩⟩)).ge o).2⟩
    rw [← End.mul_apply, c i j, End.mul_apply, End.mem_eigenspace_iff.1 z.2, map_smul]
  choose χ h using this
  obtain ⟨v, o, n⟩ := (Submodule.ne_bot_iff _).1 a
  exact ⟨v, n, χ, fun i => h i v o⟩
variable [Group.IsSolvable Γ]
theorem derivedSeries_le_ker_of_card_le {H : Type} [Group H] [Finite H] (f : Γ →* H) {n : ℕ} (h : Nat.card H ≤ n) : derivedSeries Γ n ≤ f.ker := by
  have := Group.isSolvable_of_surjective f.rangeRestrict_surjective
  have k : ∀ i, derivedSeries f.range i = ⊥ ∨ (derivedSeries f.range i : Set f.range).ncard + i ≤ n := fun i => by
    induction i with
    | zero => exact .inr (by simpa using f.range.card_le_card_group.trans h)
    | succ i ih =>
      by_cases e : derivedSeries f.range i = ⊥
      · exact .inl (by simp [e])
      · have := Set.ncard_lt_ncard (s := (derivedSeries f.range (i + 1) : Set f.range)) (SetLike.coe_ssubset_coe.2 (Group.IsSolvable.commutator_lt_of_ne_bot e))
        have := ih.resolve_left e
        exact .inr (by omega)
  have := (Set.ncard_pos (s := (derivedSeries f.range n : Set f.range))).2 ⟨1, one_mem _⟩
  rw [← f.ker_rangeRestrict, ← Subgroup.map_eq_bot_iff]
  exact le_bot_iff.1 ((map_derivedSeries_le_derivedSeries _ n).trans ((k n).resolve_right (by omega)).le)
theorem weight_eq_on_derivedSeries_factorial {K U : Type} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U] (ρ : Representation K Γ U) {n : ℕ} (d : finrank K U ≤ n) (A : End K U) {v : U} (v0 : v ≠ 0) {χ : Γ → K}
    (h : ∀ g, (ρ g * A * ρ g⁻¹) v = χ g • v) : ∀ g ∈ derivedSeries Γ n.factorial, χ g = χ 1 := by
  have i := iSupIndep.iInf (fun g => End.eigenspace (ρ g * A * ρ g⁻¹)) fun _ => End.eigenspaces_iSupIndep _
  let X := {χ : Γ → K // (⨅ g, End.eigenspace (ρ g * A * ρ g⁻¹) (χ g)) ≠ ⊥}
  have : Fintype X := i.fintypeNeBotOfFiniteDimensional
  have k : ∀ χ : Γ → K, (⨅ g, End.eigenspace (ρ g * A * ρ g⁻¹) (χ g)) ≠ ⊥ ↔ ∃ v, (∀ g, (ρ g * A * ρ g⁻¹) v = χ g • v) ∧ v ≠ 0 := fun χ => by
    simp only [Submodule.ne_bot_iff, Submodule.mem_iInf, End.mem_eigenspace_iff]
  let _ : MulAction Γ X :=
    { smul g χ := ⟨fun h => χ.1 (g⁻¹ * h), ((k _).1 χ.2).elim fun v a => (k _).2 ⟨ρ g v, fun h => by rw [← map_smul, ← a.1]; simp, fun z => a.2 (by simpa using congrArg (ρ g⁻¹) z)⟩⟩
      one_smul χ := Subtype.ext (funext fun h => congrArg χ.1 (by simp))
      mul_smul a b χ := Subtype.ext (funext fun h => congrArg χ.1 (by simp [mul_assoc])) }
  intro g m
  have := derivedSeries_le_ker_of_card_le (MulAction.toPermHom Γ X) (by rw [Nat.card_perm, Nat.card_eq_fintype_card]; exact Nat.factorial_le (i.subtype_ne_bot_le_finrank.trans d)) m
  exact (congrFun (congrArg Subtype.val (DFunLike.congr_fun this (⟨χ, (k _).2 ⟨v, h, v0⟩⟩ : X))) g).symm.trans (congrArg χ (inv_mul_cancel g))
end
theorem soluble_linear_derived_length_bounded (r : ℕ) : ∃ d, ∀ (K U Γ : Type) [Field K] [IsAlgClosed K] [AddCommGroup U] [Module K U] [FiniteDimensional K U] [Group Γ] [Group.IsSolvable Γ] (ρ : Representation K Γ U), finrank K U ≤ r →
    ∀ g ∈ derivedSeries Γ d, ρ g = 1 := by
  classical
  induction r with
  | zero =>
    refine ⟨0, fun K U Γ _ _ _ _ _ _ _ ρ h g _ => ?_⟩
    have := finrank_zero_iff.1 (Nat.le_zero.1 h)
    exact Subsingleton.elim _ _
  | succ r ih =>
  obtain ⟨d, ih⟩ := ih
  have cm : ∀ {K U Γ : Type} [Field K] [AddCommGroup U] [Module K U] [Group Γ] (ρ : Representation K Γ U) n, (∀ a ∈ derivedSeries Γ n, ∀ b ∈ derivedSeries Γ n, Commute (ρ a) (ρ b)) → ∀ g ∈ derivedSeries Γ (n + 1), ρ g = 1 :=
    fun ρ n h => (Subgroup.commutator_le (H₃ := ρ.ker)).2 fun a x b y => by
      rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, h a x b y, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel_right, mul_inv_cancel, map_one]
  refine ⟨((r + 1) * (r + 1)).factorial + ((r + 1).factorial + (d + 1)), fun K U Γ _ _ _ _ _ _ so ρ h => ?_⟩
  have ex : ∃ i, ∀ g ∈ derivedSeries Γ i, ∃ c : K, ρ g = c • 1 := so.1.imp fun i e g m => ⟨1, by rw [Subgroup.mem_bot.1 (e.le m), map_one, one_smul]⟩
  have sp := Nat.find_spec ex
  obtain e | ⟨i, e⟩ := (Nat.find ex).eq_zero_or_eq_succ_pred.imp_right (⟨_, ·⟩ : _ → ∃ i, Nat.find ex = i + 1)
  · refine cm ρ _ fun a _ b _ => ?_
    obtain ⟨c, o⟩ := sp a (e ▸ trivial)
    exact o ▸ (Commute.one_left _).smul_left c
  obtain ⟨a, a1, a2⟩ := by simpa only [not_forall, not_exists] using Nat.find_min ex (i.lt_succ_self.trans_eq e.symm)
  rw [e] at sp
  have : Nontrivial U := not_subsingleton_iff_nontrivial.1 fun _ => a2 1 (Subsingleton.elim _ _)
  choose χ hχ using fun g : Γ => sp _ (Subgroup.commutator_mem_commutator ((derivedSeries_normal Γ i).conj_mem a a1 g) a1)
  have c1 := weight_eq_on_derivedSeries_factorial (ρ.linHom ρ) (n := (r + 1) * (r + 1)) (by rw [finrank_linearMap]; exact Nat.mul_le_mul h h) (ρ.linHom ρ a) ((Group.isUnit a).map ρ).ne_zero (χ := χ) fun g => by
    rw [← map_mul, ← map_mul, ← smul_one_mul, ← hχ, commutatorElement_def, ← map_mul, inv_mul_cancel_right, map_mul ρ _ (_⁻¹), map_mul ρ _ a]; rfl
  have c2 : ∀ g ∈ derivedSeries Γ ((r + 1) * (r + 1)).factorial, ρ ⁅g * a * g⁻¹, a⁆ = 1 := fun g m => by rw [hχ, c1 g m, ← hχ]; simp
  rw [← map_derivedSeries_derivedSeries]
  generalize derivedSeries Γ ((r + 1) * (r + 1)).factorial = H at c2
  let σ : Representation K H U := ρ.comp H.subtype
  obtain ⟨v, v0, μ, hμ⟩ := exists_common_eigenvector_of_commute₃ (fun g : H => σ g * ρ a * σ g⁻¹) fun x y => by
    change ρ _ * _ * ρ _ * (ρ _ * _ * ρ _) = ρ _ * _ * ρ _ * (ρ _ * _ * ρ _)
    have := congrArg (fun z => ρ y * z * ρ (a * (y.1⁻¹ * x * a * x.1⁻¹))) (c2 _ (y⁻¹ * x).2)
    simp only [mul_one, ← map_mul] at this ⊢
    convert this using 2 <;> simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_subtype] <;> group
  have c3 := weight_eq_on_derivedSeries_factorial σ h _ v0 hμ
  rintro _ ⟨g, m, rfl⟩
  rw [← map_derivedSeries_derivedSeries] at m
  obtain ⟨g, m, rfl⟩ := m
  generalize derivedSeries H (r + 1).factorial = J at *
  let τ : Representation K J U := σ.comp J.subtype
  obtain ⟨V, hV⟩ : ∃ V : Submodule K U, ∀ u, u ∈ V ↔ ∀ g : J, (τ g * ρ a * τ g⁻¹) u = μ 1 • u := ⟨⨅ g, End.eigenspace (τ g * ρ a * τ g⁻¹) (μ 1), fun u => by simp only [Submodule.mem_iInf, End.mem_eigenspace_iff]⟩
  have st : ∀ g, V ≤ V.comap (τ g) := fun g u o => (hV _).2 fun x => by rw [← map_smul, ← (hV _).1 o (g⁻¹ * x)]; simp
  have l1 := Submodule.finrank_lt (s := V) fun z => a2 (μ 1) (LinearMap.ext fun u => by simpa using (hV u).1 (z.ge trivial) 1)
  have l2 := V.finrank_quotient_add_finrank
  have l3 : finrank K V ≠ 0 := fun z => v0 ((Submodule.finrank_eq_zero.1 z).le ((hV v).2 fun x => c3 x x.2 ▸ hμ x))
  have k : ∀ x ∈ derivedSeries J d, ∀ y ∈ derivedSeries J d, ∀ u, τ x (τ y u) = τ x u + τ y u - u := fun x p y q u => by
    have : τ x (τ y u - u) = τ y u - u := congrArg Subtype.val (DFunLike.congr_fun (ih K V J (τ.subrepresentation V st) (by omega) x p)
      (⟨τ y u - u, (Submodule.Quotient.eq V).1 (DFunLike.congr_fun (ih K (U ⧸ V) J (τ.quotient V st) (by omega) y q) (V.mkQ u))⟩ : V))
    rw [map_sub, sub_eq_iff_eq_add'] at this
    rw [this, add_sub_assoc]
  exact cm τ d (fun x p y q => LinearMap.ext fun u => (k x p y q u).trans (by rw [add_comm]; exact (k y q x p u).symm)) g m
theorem exists_derivedSeries_le_ker_of_filtration (p : ℕ) [Fact p.Prime] {G M : Type} [Group G] [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T1Space M] (f : G →* M) (D : ℕ → Subgroup G) (i : (D 0).index ≠ 0)
    (c : ∀ j, ⁅D j, D j⁆ ≤ D (j + 1)) (t : ∀ k, Tendsto (fun n => f (k ^ p ^ n)) atTop (𝓝 1)) {d} (h : D d ≤ f.ker) : ∃ m, derivedSeries G m ≤ f.ker := by
  let := TopologicalSpace.induced f inferInstance
  have := topologicalGroup_induced f
  have : (D 0).FiniteIndex := ⟨i⟩
  have := Subgroup.finiteIndex_of_le (D 0).le_topologicalClosure
  have o := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (D 0).isClosed_topologicalClosure)
  have : IsPGroup p (G ⧸ (D 0).topologicalClosure.normalCore) := QuotientGroup.mk_surjective.forall.2 fun k =>
    (Tendsto.eventually (f := fun n => k ^ p ^ n) (by rw [nhds_induced, tendsto_comap_iff, map_one]; exact t k) (o.mem_nhds (one_mem _))).exists.imp fun n a => (QuotientGroup.mk_pow _ _ _).symm.trans ((QuotientGroup.eq_one_iff _).2 a)
  have := this.isNilpotent
  obtain ⟨m, e⟩ : Group.IsSolvable (G ⧸ (D 0).topologicalClosure.normalCore) := inferInstance
  refine ⟨m + d, le_trans ?_ (Subgroup.topologicalClosure_minimal _ h (isClosed_singleton.preimage continuous_induced_dom))⟩
  clear h
  induction d with
  | zero => exact fun g a => Subgroup.normalCore_le _ ((QuotientGroup.eq_one_iff g).1 (e.le (map_derivedSeries_le_derivedSeries (QuotientGroup.mk' _) m ⟨g, a, rfl⟩)))
  | succ d ih => exact Subgroup.commutator_le.2 fun a x b y => map_mem_closure₂ (f := fun a b : G => a * b * a⁻¹ * b⁻¹) (by fun_prop) (ih x) (ih y) fun a x b y => c d (Subgroup.commutator_mem_commutator x y)
theorem derivedLengthBounded_of_nodalCurveReduction (lg : LogarithmsOnPolynomialFunctions) : DerivedLengthBounded := by
  intro r
  obtain ⟨d, hd⟩ := soluble_linear_derived_length_bounded r
  refine ⟨d, ?_⟩
  intro p hp Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 W _ fr st ⟨K, le, n, ix, hK⟩
  have L := lg p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7
  generalize κ.range = G at *
  let ρ : Representation ℂ_[p] G W := ⟨⟨fun k => (LinearMap.funLeft _ _ k⁻¹.1).restrict fun φ m => (st φ m).2 _ k⁻¹.2, by ext; simp [LinearMap.funLeft]⟩, fun x y => by ext; simp [LinearMap.funLeft]⟩
  have e : ∀ k φ, (ρ k φ).1 = φ.1 ∘ k⁻¹.1 := fun _ _ => rfl
  let β := finBasis ℂ_[p] W
  let F := (LinearMap.toMatrixAlgEquiv β).toMonoidHom.comp ρ
  have t : ∀ k : G, Tendsto (fun n => F (k ^ p ^ n)) atTop (𝓝 1) := fun k => tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
    obtain ⟨W', _, _, a, -, -, b, -⟩ := L {(β j).1} (by simpa using (st _ (β j).2).1)
    have : Tendsto (fun n => ρ (k ^ p ^ n) (β j)) atTop (𝓝 (β j)) := tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun y => by
      have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
      have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℂ_[p])) (by
        rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one)).mul ((b k⁻¹ ⟨_, a _ (Finset.mem_singleton_self _)⟩).2.2 y)).add_const ((β j).1 y)
      simpa [e, p0, -map_pow] using this)
    convert ((β.coord i).continuous_of_finiteDimensional.tendsto _).comp this using 1
    · exact funext fun n => LinearMap.toMatrix_apply β β _ i j
    · simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  obtain ⟨m, hm⟩ := exists_derivedSeries_le_ker_of_filtration p F.toHomUnits (fun j => (dr K j).subgroupOf G) (by rwa [dr, derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype])
    (fun j => Subgroup.commutator_le.2 fun x u y v => (Subgroup.map_commutator _ _ K.subtype).ge (Subgroup.commutator_mem_commutator u v))
    (fun k => Units.isEmbedding_embedProduct.tendsto_nhds_iff.2 ((t k).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp ((t k⁻¹).congr fun n => by rw [inv_pow]; rfl)))) (d := n)
    fun k u => Units.ext ((congrArg (LinearMap.toMatrixAlgEquiv β) (LinearMap.ext fun φ => Subtype.ext (hK _ (inv_mem u) _ φ.2))).trans (map_one _))
  have : Group.IsSolvable ρ.toHomUnits.range := ⟨m, by
    rw [← map_derivedSeries_eq ρ.toHomUnits.rangeRestrict_surjective, Subgroup.map_eq_bot_iff, MonoidHom.ker_rangeRestrict]
    exact fun k u => Units.ext ((LinearMap.toMatrixAlgEquiv β).injective ((congrArg Units.val (hm u)).trans (map_one _).symm))⟩
  rintro _ ⟨k, u, rfl⟩ φ o
  exact congrArg Subtype.val (DFunLike.congr_fun (hd _ W _ ((Units.coeHom _).comp ρ.toHomUnits.range.subtype) fr _ (map_derivedSeries_le_derivedSeries ρ.toHomUnits.rangeRestrict d ⟨_, inv_mem u, rfl⟩)) ⟨φ, o⟩)
end ProPGrothendieck.VirtuallySolubleAction
