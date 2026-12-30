import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Module
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable {G T : Type} [Group G]
theorem nonempty_quotient_embedding {H : Subgroup G} {c : G → T} (h : ∀ x y, c x = c y → x⁻¹ * y ∈ H) : Nonempty (G ⧸ H ↪ T) :=
  ⟨⟨fun q => c q.out, fun q r e => by rw [← q.out_eq, ← r.out_eq]; exact QuotientGroup.eq.2 (h _ _ e)⟩⟩
variable [TopologicalSpace G] [IsTopologicalGroup G]
theorem exists_open_le_closed_subgroups_bounded_index (T : Type) [Finite T] {s : Set G} (f : s.Finite) (d : Dense (Subgroup.closure s : Set G)) :
    ∃ V : Subgroup G, IsOpen (V : Set G) ∧ ∀ H : Subgroup G, IsClosed (H : Set G) → Nonempty (G ⧸ H ↪ T) → V ≤ H := by
  have := f.to_subtype
  have : Finite {r : G →* Equiv.Perm T // IsOpen (r.ker : Set G)} := .of_injective (fun r (x : s) => r.1 x) fun r r' e => Subtype.ext (MonoidHom.ext fun x =>
    closure_minimal (t := r.1.eqLocus r'.1) ((Subgroup.closure_le _).2 fun y m => congrFun e ⟨y, m⟩) (Subgroup.isClosed_of_isOpen _
      (Subgroup.isOpen_mono (H₁ := r.1.ker ⊓ r'.1.ker) (fun _ m => Eq.trans m.1 (Eq.symm m.2)) (r.2.inter r'.2))) (d x))
  refine ⟨⨅ r : {r : G →* Equiv.Perm T // IsOpen (r.ker : Set G)}, r.1.ker, by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun r => r.2, fun H c ⟨ι⟩ => ?_⟩
  have : Finite (G ⧸ H) := .of_injective _ ι.injective
  have := H.finiteIndex_of_finite_quotient
  have e : ((Equiv.Perm.viaEmbeddingHom ι).comp (MulAction.toPermHom G (G ⧸ H))).ker = H.normalCore := by
    rw [← MonoidHom.comap_ker, (MonoidHom.ker_eq_bot_iff _).2 (Equiv.Perm.viaEmbeddingHom_injective ι), H.normalCore_eq_ker]
    rfl
  exact (iInf_le _ ⟨_, e ▸ Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed c)⟩).trans (e.le.trans H.normalCore_le)
theorem exists_zmod_character_ne_zero_of_abelian_quotient {K N : Subgroup G} (le : N ≤ K) (o : IsOpen (N : Set G)) (c : ∀ x ∈ K, ∀ y ∈ K, x * y * x⁻¹ * y⁻¹ ∈ N) {n : ℕ} [NeZero n] (i : N.index = n) {g : K} (h : g.1 ∉ N) :
    ∃ l : G → ZMod n, IsZeroExtendedHom K l ∧ l g ≠ 0 := by
  classical
  have d : Nat.card (K ⧸ N.subgroupOf K) ∣ n := i ▸ Subgroup.relIndex_dvd_index_of_le le
  have : Finite (K ⧸ N.subgroupOf K) := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero (NeZero.ne n) d)
  have : (N.subgroupOf K).Normal := ⟨fun a m b => by simpa [Subgroup.mem_subgroupOf] using mul_mem (c b b.2 a a.2) m⟩
  let _ : CommGroup (K ⧸ N.subgroupOf K) := { QuotientGroup.Quotient.group _ with
    mul_comm := by
      rintro ⟨a⟩ ⟨b⟩
      exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf, mul_assoc] using c _ (inv_mem b.2) _ (inv_mem a.2)) }
  have : NeZero (Monoid.exponent (K ⧸ N.subgroupOf K) : ℂ) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨φ, e⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (K ⧸ N.subgroupOf K) ℂ (a := g) fun e => h ((QuotientGroup.eq_one_iff g).1 e)
  have z := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).isUnit_unit (NeZero.ne n)
  let ψ := (φ.comp (QuotientGroup.mk' _)).codRestrict _ fun x => z.zpowers_eq.ge (show φ x ^ n = 1 by
    rw [← map_pow, orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_natCard _).trans d), map_one])
  let l : G → ZMod n := fun x => if m : x ∈ K then z.zmodEquivZPowers.symm (Additive.ofMul (ψ ⟨x, m⟩)) else 0
  have a : ∀ x ∈ K, ∀ y ∈ K, l (x * y) = l x + l y := fun x u y v => by
    simp only [l, dif_pos u, dif_pos v, dif_pos (mul_mem u v)]
    rw [← map_add, ← ofMul_mul, ← map_mul]
    rfl
  have b : ∀ x : K, l x = 0 ↔ φ x = 1 := fun x => by
    simp only [l, dif_pos x.2]
    rw [map_eq_zero_iff _ (AddEquiv.injective _), ofMul_eq_zero, Subtype.ext_iff]
    rfl
  refine ⟨l, ⟨((IsLocallyConstant.iff_eventually_eq l).2 fun x => ?_).continuous, fun x m => dif_neg m, a⟩, mt (b g).1 e⟩
  filter_upwards [(o.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp)] with y m
  by_cases u : x ∈ K
  · rw [← mul_inv_cancel_left x y, a x u _ (le m), (b ⟨_, le m⟩).2 ((congrArg φ ((QuotientGroup.eq_one_iff (N := N.subgroupOf K) _).2 m)).trans (map_one φ)), add_zero]
  · exact (dif_neg fun v => u (by simpa [mul_mem_cancel_right v] using le m)).trans (show l x = 0 from dif_neg u).symm
end
variable {p : ℕ} [Fact p.Prime]
theorem fg_and_exists_lattice_classes_mod_p {D : Type} [AddCommGroup D] [Module ℤ_[p] D] {d : ℕ} (β : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] D) {A : Submodule ℤ_[p] D} (le : A ≤ LinearMap.range β) :
    A.FG ∧ ∃ c : A → Fin d → ZMod p, ∀ a b, c a = c b → a.1 - b.1 ∈ A.map (LinearMap.lsmul ℤ_[p] D p) := by
  let e := (finBasis ℤ_[p] (A.comap β)).equivFun.symm
  have r : finrank ℤ_[p] (A.comap β) ≤ d := (Submodule.finrank_le _).trans (by simp)
  let π := e.toLinearMap ∘ₗ LinearMap.funLeft ℤ_[p] ℤ_[p] (Fin.castLE r)
  have s : Function.Surjective π := e.surjective.comp (LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castLE_injective r))
  choose u hu using fun a : A => show ∃ u, β (π u) = a by
    obtain ⟨v, h⟩ := le a.2
    obtain ⟨u, k⟩ := s ⟨v, show β v ∈ A from h ▸ a.2⟩
    exact ⟨u, k ▸ h⟩
  refine ⟨Submodule.map_comap_eq_self le ▸ (IsNoetherian.noetherian _).map β, fun a i => PadicInt.toZMod (u a i), fun a b h => ?_⟩
  choose w hw using fun i => show ∃ w, u a i - u b i = p * w by
    rw [← dvd_def, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact congrFun h i
  refine ⟨β (π w), (π w).2, ?_⟩
  rw [← hu, ← hu, ← map_sub, ← Submodule.coe_sub, ← map_sub, show u a - u b = (p : ℤ_[p]) • w from funext hw, map_smul, Submodule.coe_smul, map_smul]
  rfl
theorem exists_lattice_containing_evaluations {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (S : Submodule ℚ_[p] (Y → ℚ_[p])) [FiniteDimensional ℚ_[p] S] (c : ∀ f ∈ S, Continuous f) :
    ∃ (d : ℕ) (β : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] S → ℚ_[p]), ∀ y, (fun h : S => h.1 y) ∈ LinearMap.range β := by
  let e := finBasis ℚ_[p] S
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_pi fun i => c _ (e i).2).continuousOn
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm ℚ_[p] (max M 0)
  have t0 : 0 < ‖t‖ := (le_max_right _ _).trans_lt ht
  refine ⟨_, Fintype.linearCombination ℤ_[p] fun i h => t * e.repr h i, fun y => ⟨fun i => ⟨(e i).1 y / t, ?_⟩, funext fun h => ?_⟩⟩
  · rw [norm_div, div_le_one t0]
    exact ((norm_le_pi_norm (fun i => (e i).1 y) i).trans (hM y (Set.mem_univ y))).trans ((le_max_left _ _).trans ht.le)
  conv_rhs => rw [← e.sum_repr h]
  refine (congrFun (Fintype.linearCombination_apply ..) h).trans ?_
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => show (e i).1 y / t * (t * e.repr h i) = e.repr h i * (e i).1 y from ?_
  have := norm_pos_iff.1 t0
  field_simp
theorem exists_continuous_linear_factor_through_eval {Y : Type} {S : Submodule ℚ_[p] (Y → ℚ_[p])} {f : Y → ℂ_[p]} (h : f ∈ Submodule.span ℂ_[p] ((algebraMap _ _ ∘ ·) '' (S : Set (Y → ℚ_[p])))) :
    ∃ φ : (S → ℚ_[p]) →ₗ[ℚ_[p]] ℂ_[p], Continuous φ ∧ ∀ y, φ (fun h => h.1 y) = f y := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨h, m, rfl⟩ := h; exact ⟨Algebra.linearMap _ _ ∘ₗ .proj ⟨h, m⟩, (continuous_algebraMap ℚ_[p] ℂ_[p]).comp (continuous_apply _), fun _ => rfl⟩
  | zero => exact ⟨0, continuous_const, fun _ => rfl⟩
  | add _ _ _ _ a b => obtain ⟨φ, a, a'⟩ := a; obtain ⟨ψ, b, b'⟩ := b; exact ⟨φ + ψ, a.add b, fun y => congrArg₂ (· + ·) (a' y) (b' y)⟩
  | smul c _ _ a => obtain ⟨φ, a, a'⟩ := a; exact ⟨c • φ, continuous_const.mul a, fun y => congrArg (c * ·) (a' y)⟩
theorem admissibleFirstOrderConstant_of (sf : OpenSubgroupIsSurfaceGroup₂) : AdmissibleFirstOrderConstant := by
  intro p _ g n X O hp S ⟨_, hS, _⟩
  obtain ⟨_, _, ⟨T⟩, -⟩ := sf p g n X O hp
  have : CompactSpace O := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : IsTopologicalGroup O := inferInstanceAs (IsTopologicalGroup O.toSubgroup)
  have : MeasureValuedCocycles.Pf O := {}
  obtain ⟨d, β, hβ⟩ := exists_lattice_containing_evaluations S fun f m => (hS f m).1
  obtain ⟨V, oV, hV⟩ := exists_open_le_closed_subgroups_bounded_index (Fin d → ZMod p) (Set.toFinite _) T.dense
  refine ⟨⟨V.map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ oV⟩, Subgroup.map_subtype_le V, fun K kv nK f hf ⟨y₀, m₀, f₀⟩ => ?_⟩
  have ko : ∀ {y}, y ∈ K → y ∈ O := fun m => Subgroup.map_subtype_le V (kv m)
  let ev : X.F → S → ℚ_[p] := fun y h => h.1 y
  have ce : Continuous ev := continuous_pi fun h => (hS _ h.2).1
  let A := Submodule.span ℤ_[p] (ev '' K)
  have ma : ∀ {y}, y ∈ K → ev y ∈ A := fun m => Submodule.subset_span ⟨_, m, rfl⟩
  obtain ⟨fg, c, hc⟩ := fg_and_exists_lattice_classes_mod_p β (A := A) (Submodule.span_le.2 (by rintro _ ⟨y, -, rfl⟩; exact hβ y))
  set P := A.map (LinearMap.lsmul ℤ_[p] (S → ℚ_[p]) p)
  have : ContinuousSMul ℤ_[p] ℚ_[p] := ⟨(continuous_subtype_val.comp continuous_fst).mul continuous_snd⟩
  have cP : IsClosed (P : Set (S → ℚ_[p])) := (Submodule.isCompact_of_fg (fg.map _)).isClosed
  have mv : ∀ x ∈ O, ∀ x' ∈ O, x * x' ∈ K → ∀ {y y'}, ev y - ev y' ∈ P → ev (x * y * x') - ev (x * y' * x') ∈ P := by
    rintro x u x' u' k y y' ⟨a, m, e⟩
    let τ := LinearMap.funLeft ℤ_[p] ℚ_[p] fun h : S => (⟨_, ((hS _ ((hS _ h.2).2.2 x' u').2).2.2 x u).1⟩ : S)
    refine ⟨τ a, (Submodule.span_le.2 ?_ : A ≤ A.comap τ) m, congrArg τ e⟩
    rintro _ ⟨z, w, rfl⟩
    exact ma (y := x * z * x') (by simpa [mul_assoc] using mul_mem (nK.conj_mem z w x) k)
  have cj : ∀ x ∈ O, ∀ {y y'}, ev y - ev y' ∈ P → ev (x * y * x⁻¹) - ev (x * y' * x⁻¹) ∈ P := fun x u => mv x u _ (inv_mem u) (by simp)
  have ml : ∀ x ∈ K, ∀ {y y'}, ev y - ev y' ∈ P → ev (x * y) - ev (x * y') ∈ P := fun x u _ _ h => by simpa using mv x (ko u) 1 (one_mem _) (by simpa using u) h
  let N : Subgroup X.F :=
    { carrier := {y | y ∈ K ∧ ev y - ev 1 ∈ P}
      one_mem' := ⟨one_mem _, by simp⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, by simpa using add_mem (ml _ a.1 b.2) a.2⟩
      inv_mem' := fun a => ⟨inv_mem a.1, by simpa using neg_mem (ml _ (inv_mem a.1) a.2)⟩ }
  have oN : IsOpen (N : Set X.F) := by
    obtain ⟨ι⟩ := nonempty_quotient_embedding (H := N.subgroupOf K.toSubgroup) (c := fun y => c ⟨_, ma y.2⟩) fun x y e => ⟨(x⁻¹ * y).2, by simpa using ml _ (inv_mem x.2) (hc _ _ e.symm)⟩
    have : Finite (_ ⧸ N.subgroupOf K.toSubgroup) := .of_injective _ ι.injective
    have := (N.subgroupOf K.toSubgroup).finiteIndex_of_finite_quotient
    exact Subgroup.isOpen_mono (Subgroup.map_comap_le _ N) (K.isOpen.isOpenMap_subtype_val _ ((N.subgroupOf K.toSubgroup).isOpen_of_isClosed_of_finiteIndex
      ((K.isClosed.inter (cP.preimage (ce.sub continuous_const))).preimage continuous_subtype_val)))
  have cm : ∀ x ∈ K.toSubgroup, ∀ y ∈ K.toSubgroup, x * y * x⁻¹ * y⁻¹ ∈ N := fun x u y v => by
    let H : Subgroup O :=
      { carrier := {x | ev (x * y * x.1⁻¹) - ev y ∈ P}
        one_mem' := by simp
        mul_mem' := fun {a b} i j => by simpa [mul_assoc] using add_mem (cj _ a.2 j) i
        inv_mem' := fun {a} i => by simpa [mul_assoc] using neg_mem (cj _ (inv_mem a.2) i) }
    obtain ⟨x, w, rfl⟩ := kv u
    have := hV H (cP.preimage (f := fun x : O => ev (x * y * x.1⁻¹) - ev y) (by fun_prop)) (nonempty_quotient_embedding (c := fun x => c ⟨_, ma (nK.conj_mem y v x)⟩) fun a b e => by
      simpa [H, mul_assoc] using cj _ (inv_mem a.2) (hc _ _ e.symm)) w
    exact ⟨mul_mem (nK.conj_mem y v _) (inv_mem v), by simpa using mv 1 (one_mem _) _ (ko (inv_mem v)) (by simpa using v) this⟩
  obtain ⟨k, hk⟩ := X.M.S.pro ⟨N, oN⟩
  obtain ⟨φ, cφ, hφ⟩ := exists_continuous_linear_factor_through_eval (hf .id)
  replace hφ : ∀ y ∈ K, φ (ev y) = f y := fun y m => (hφ y).trans (Set.indicator_of_mem (ko m) _)
  obtain ⟨q, mq, hq⟩ := K.isClosed.isCompact.exists_isMaxOn ⟨_, m₀⟩ (cφ.comp ce).norm.continuousOn
  have sm : ∀ (r : ℤ_[p]) a, ‖φ (r • a)‖ = ‖r‖ * ‖φ a‖ := fun r a => by rw [show r • a = r.1 • a from rfl, map_smul, norm_smul]; rfl
  have bd : ∀ a ∈ A, ‖φ a‖ ≤ ‖f q‖ := fun a m => by
    induction m using Submodule.span_induction with
    | mem _ h => obtain ⟨y, m, rfl⟩ := h; exact hφ q mq ▸ hq m
    | zero => simp
    | add _ _ _ _ a b => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
    | smul r _ _ a => exact sm r _ ▸ (mul_le_of_le_one_left (norm_nonneg _) r.norm_le_one).trans a
  have q0 : 0 < ‖f q‖ := (norm_pos_iff.2 f₀).trans_le (hφ _ m₀ ▸ bd _ (ma m₀))
  refine ⟨q, mq, k, norm_pos_iff.1 q0, fun y m h => ?_⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have i : q⁻¹ * y ∈ N := by_contra fun o => by
    obtain ⟨l, a, b⟩ := exists_zmod_character_ne_zero_of_abelian_quotient (N := N) (fun _ m => m.1) oN cm hk (g := ⟨_, mul_mem (inv_mem mq) m⟩) o
    have := a.2.2 q mq _ (mul_mem (inv_mem mq) m)
    rw [mul_inv_cancel_left, h l a, left_eq_add] at this
    exact b this
  obtain ⟨a, u, e⟩ := ml q mq i.2
  have := sm p a
  rw [show (p : ℤ_[p]) • a = _ from e, mul_inv_cancel_left, mul_one, map_sub, hφ y m, hφ q mq, PadicInt.norm_p] at this
  rw [div_sub_one (norm_pos_iff.1 q0), norm_div, div_le_iff₀ q0, this]
  exact mul_le_mul_of_nonneg_left (bd a u) (by positivity)
end ProPGrothendieck.IR.J2
