import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.MovedGeneratorStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.HomomorphismAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.UniformNeighbourhoods

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom extendedHom_map_one isZeroExtendedHom_pow)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : MarkedLineFrame X)
theorem exists_locallyConstant_retraction_mod_open_normal (N : Subgroup M.B.Q) [N.Normal] (o : IsOpen (N : Set M.B.Q)) :
    ∃ t : X.Q →* M.B.Q ⧸ N, IsLocallyConstant t ∧ (∀ y, t (M.f y) = y) ∧ ∀ c, t (X.z (M.e (.inr c))) = 1 := by
  have := Subgroup.quotient_finite_of_isOpen N o
  obtain ⟨m, e⟩ := M.B.pro N o ‹_›
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := X.fr (M.B.Q ⧸ N) (.of_card e) (Sum.elim (fun c => (M.B.z (M.e' c) : M.B.Q ⧸ N)) 1 ∘ M.e.symm)
  refine ⟨t, t1, DFunLike.congr_fun ((M.B.fr _ (.of_card e) _).unique (y₁ := t.comp M.f) (y₂ := QuotientGroup.mk' N)
    ⟨t1.comp_continuous M.con.2.1, funext fun k => ?_⟩ ⟨ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ N o, rfl⟩), fun c => by simpa using congrFun t2 (M.e (.inr c))⟩
  obtain ⟨c, rfl⟩ := M.e'.surjective k
  simpa [(M.gen.1 c).1] using congrFun t2 (M.e (.inl c))
theorem frame_map_injective : Function.Injective M.f := (injective_iff_map_eq_one _).2 fun y h => by_contra fun n => by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ({y}ᶜ : Set M.B.Q)) isOpen_compl_singleton (Ne.symm n)
  obtain ⟨t, -, a, -⟩ := exists_locallyConstant_retraction_mod_open_normal M N.toSubgroup N.isOpen
  exact hN ((QuotientGroup.eq_one_iff y).1 (by rw [← a, h, map_one])) rfl
theorem exists_action_loop_eq_conj_chi_mul (e : M.B.E) (c) : ∃ t, ∀ s, M.B.κ e (M.v c (.ofAdd s)) = t * M.v c (.ofAdd (M.B.χ e * s)) * t⁻¹ := by
  have := M.B.inn.1
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (M.auxiliaryFullCondition.2.2.2.2.ge (Subgroup.mem_top e))
  obtain ⟨q, rfl⟩ := M.auxiliaryFullCondition.1.2.1 y
  have x1 : M.B.χ (M.φ a * M.B.j (M.i q)) = X.χ a := by
    rw [map_mul, MonoidHom.mem_ker.1 (M.B.geo.2.2.1 (M.B.inn.2 ⟨_, rfl⟩)), mul_one]; exact DFunLike.congr_fun M.auxiliaryFullCondition.2.2.1 a
  obtain ⟨t, h⟩ : ∃ t, ∀ s, M.B.κ (M.φ a) (M.v c (.ofAdd s)) = t * M.v c (.ofAdd (X.χ a * s)) * t⁻¹ := by
    cases c with
    | none => exact ⟨1, fun s => frame_map_injective M (by simpa [M.auxiliaryFullCondition.2.1, M.gen.2.2] using (M.lop a none).1 s)⟩
    | some c =>
      obtain ⟨t, h⟩ := (M.lop a none).2 c
      refine ⟨t, fun s => frame_map_injective M ?_⟩
      simp only [M.auxiliaryFullCondition.2.1, map_mul, map_inv, h, ← mul_inv_eq_of_eq_mul ((M.gen.1 c).2.2 _), (M.lop a _).1]
      group
  refine ⟨M.B.κ (M.φ a) q * t, fun s => ?_⟩
  rw [x1, map_mul, MulAut.mul_apply, action_inclusion_eq_conj M.auxiliaryFullCondition.1, map_mul, map_mul, h, map_inv]
  group
theorem mem_closed_subgroup_of_loops_mem (K : Subgroup M.B.Q) (k : IsClosed (K : Set M.B.Q)) (b) (h : ∀ c ≠ b, M.v c (.ofAdd 1) ∈ K) (y) : y ∈ K := by
  refine mem_closed_subgroup_of_frame_generators K k (fun i => ?_) y
  obtain ⟨d, rfl⟩ := M.e'.surjective i
  have g : ∀ c, some c ≠ b → M.B.z (M.e' c) ∈ K := fun c n => (M.gen.1 c).2.1 ▸ h _ n
  by_cases n : some d = b
  · subst n
    have u := (K.mul_mem_cancel_left (h none nofun)).1 (M.gen.2.1 ▸ K.one_mem)
    obtain ⟨s, t, e⟩ := List.append_of_mem (List.mem_finRange d)
    have nd := List.nodup_finRange M.k
    rw [e, List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at nd
    have w : ∀ l : List (Fin M.k), d ∉ l → (l.map (M.B.z ∘ M.e')).prod ∈ K := fun l m => K.list_prod_mem fun x a => by
      obtain ⟨c, v, rfl⟩ := List.mem_map.1 a
      exact g c fun r => m (Option.some.inj r ▸ v)
    rwa [List.ofFn_eq_map, e, List.map_append, List.prod_append, List.map_cons, List.prod_cons, K.mul_mem_cancel_left (w _ nd.1.1), K.mul_mem_cancel_right (w _ nd.1.2)] at u
  · exact g d n
theorem exists_continuous_cocycle_eq_index_mul {Q C : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [NormedField C] {O : Subgroup Q} [O.Normal] (o : IsOpen (O : Set Q))
    {θ : Q →* C} {f : Q → C} (h : IsZeroExtendedHom O f) (a : ∀ g y, f (g * y * g⁻¹) = θ g * f y) :
    ∃ D : Q → C, Continuous D ∧ (∀ x y, D (x * y) = D x + θ x * D y) ∧ ∀ y ∈ O, D y = O.index * f y := by
  have := Subgroup.quotient_finite_of_isOpen O o
  have := QuotientGroup.discreteTopology o
  let _ := Fintype.ofFinite (Q ⧸ O)
  have m : ∀ (g : Q) (x : Q ⧸ O), g * x.out * ((g : Q ⧸ O) * x).out⁻¹ ∈ O := fun g x => (QuotientGroup.eq_one_iff _).1 (by simp)
  refine ⟨fun g => ∑ x : Q ⧸ O, f (g * x.out * ((g : Q ⧸ O) * x).out⁻¹), continuous_finsetSum _ fun x _ => h.1.comp ((continuous_mul_const _).mul
    ((continuous_of_discreteTopology (f := fun u : Q ⧸ O => (u * x).out⁻¹)).comp QuotientGroup.continuous_mk)), fun x y => ?_, fun y u => ?_⟩
  · beta_reduce
    rw [← Equiv.sum_comp (Equiv.mulLeft (y : Q ⧸ O)) fun u => f (x * u.out * ((x : Q ⧸ O) * u).out⁻¹), Finset.mul_sum, add_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← a, ← h.2.2 _ (‹O.Normal›.conj_mem _ (m y u) x) _ (m _ _)]
    simp [mul_assoc]
  · simp [(QuotientGroup.eq_one_iff y).2 u, O.index_eq_card]
theorem equivariant_hom_eq_zero_of_loop_pow {O : Subgroup M.B.Q} [O.Normal] (o : IsOpen (O : Set M.B.Q)) {θ : M.B.Q →* ℂ_[p]} {f : M.B.F} {a b} (t : ∀ y ∈ O, θ y = 1)
    (r : ∀ c, c ≠ a → c ≠ b → θ (M.v c (.ofAdd 1)) = 1) (h : IsZeroExtendedHom O f) (e : ∀ g y, f (g * y * g⁻¹) = θ g * f y) (z : ∀ c, f (M.v c (.ofAdd 1) ^ O.index) = 0) (y) : f y = 0 := by
  have := Subgroup.quotient_finite_of_isOpen O o
  have n0 : (O.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
  obtain ⟨D, d1, d2, d3⟩ := exists_continuous_cocycle_eq_index_mul o h e
  have d0 : D 1 = 0 := by simpa using d2 1 1
  have c : Continuous θ := (((ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ O o).comp (QuotientGroup.lift O θ t)) :).continuous
  have k : ∀ c, θ (M.v c (.ofAdd 1)) = 1 → D (M.v c (.ofAdd 1)) = 0 := fun c u => by
    have w : ∀ n : ℕ, D (M.v c (.ofAdd 1) ^ n) = n * D (M.v c (.ofAdd 1)) := fun n => by
      induction n with
      | zero => simp [d0]
      | succ n i => rw [pow_succ', d2, i, u]; push_cast; ring
    simpa [z, n0] using (w _).symm.trans (d3 _ (O.pow_index_mem _))
  set β := D (M.v a (.ofAdd 1)) / (θ (M.v a (.ofAdd 1)) - 1) with hβ
  have := mem_closed_subgroup_of_loops_mem M ⟨⟨⟨{q | D q = β * (θ q - 1)}, fun {x y} (u : _ = _) (v : _ = _) => show _ = _ by rw [d2, u, v, map_mul]; ring⟩, by simp [d0]⟩, fun {x} (u : _ = _) => show _ = _ by
    have i := d2 x⁻¹ x
    have j := θ.map_mul x⁻¹ x
    rw [inv_mul_cancel] at i j
    rw [map_one] at j
    linear_combination d0 - i - θ x⁻¹ * u + β * j⟩ (isClosed_eq d1 (by fun_prop)) b (fun c n => show _ = _ by
      by_cases u : θ (M.v c (.ofAdd 1)) = 1
      · simp [u, k c u]
      · obtain rfl : c = a := by_contra fun v => u (r c v n)
        rw [hβ, div_mul_cancel₀ _ (sub_ne_zero.2 u)]) y
  by_cases u : y ∈ O
  · change _ = _ at this
    simpa [d3 y u, t y u, n0] using this
  · exact h.2.1 y u
theorem eventually_hom_action_eq_chi_inv_smul {O : Subgroup M.B.Q} (s : IsOpenStableSubgroup₂ O) {θ : M.B.Q →* ℂ_[p]} {f : M.B.F} {a b} (t : ∀ y ∈ O, θ y = 1)
    (r : ∀ c, c ≠ a → c ≠ b → θ (M.v c (.ofAdd 1)) = 1) (h : IsZeroExtendedHom O f) (e : ∀ g y, f (g * y * g⁻¹) = θ g * f y) :
    ∀ᶠ g in nhds (1 : M.B.E), ∀ y, f (M.B.κ g⁻¹ y) = ((M.B.χ⁻¹ g : ℤ_[p]) : ℚ_[p]) • f y := by
  have := normal_of_stable_of_isFibreMap M.auxiliaryFullCondition.1 s
  have := Subgroup.quotient_finite_of_isOpen O s.1
  have n0 : (O.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
  have l : ∀ c (u : ℤ_[p]), f (M.v c (.ofAdd (u * O.index))) = (u : ℚ_[p]) • f (M.v c (.ofAdd 1) ^ O.index) := fun c u =>
    PadicInt.denseRange_natCast.induction_on u (isClosed_eq (h.1.comp ((M.con.1 c).2.comp (f := fun u : ℤ_[p] => Multiplicative.ofAdd (u * O.index)) (by fun_prop)))
      (continuous_subtype_val.smul continuous_const)) fun n => by
        rw [PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul, ← isZeroExtendedHom_pow h (O.pow_index_mem _), ← map_pow, ← map_pow, ← ofAdd_nsmul, ← ofAdd_nsmul, nsmul_one, nsmul_eq_mul]
  have k : ∀ c, ∀ᶠ g in nhds (1 : M.B.E), f (M.B.κ g⁻¹ (M.v c (.ofAdd 1) ^ O.index)) = ((M.B.χ⁻¹ g : ℤ_[p]) : ℚ_[p]) • f (M.v c (.ofAdd 1) ^ O.index) := fun c => by
    have w : ∀ g, ∃ t, f (M.B.κ g⁻¹ (M.v c (.ofAdd 1) ^ O.index)) = θ t * ((M.B.χ⁻¹ g : ℤ_[p]) : ℚ_[p]) • f (M.v c (.ofAdd 1) ^ O.index) := fun g =>
      (exists_action_loop_eq_conj_chi_mul M g⁻¹ c).imp fun t u => by rw [← l, ← e, MonoidHom.inv_apply, ← map_inv M.B.χ, ← u, ← map_pow (M.v c), ← ofAdd_nsmul, nsmul_one]
    generalize M.v c (.ofAdd 1) ^ O.index = x at w ⊢
    by_cases z : f x = 0
    · exact .of_forall fun g => (w g).elim fun t u => by rw [u, z]; simp
    have c1 : Continuous fun g : M.B.E => f (M.B.κ g⁻¹ x) := h.1.comp (M.B.con.2.2.comp (continuous_inv.prodMk continuous_const))
    have c2 : Continuous fun g : M.B.E => ((M.B.χ⁻¹ g : ℤ_[p]) : ℚ_[p]) • f x := ((continuous_characterMatrixRep_inv M.B.con.2.1).matrix_elem () ()).smul continuous_const
    filter_upwards [(continuous_finsetSum (Finset.range O.index) fun i _ => (c1.pow i).mul (c2.pow (O.index - 1 - i))).continuousAt.eventually_ne (x := 1) (y := 0)
      (by simp only [Pi.mul_apply, Pi.pow_apply, inv_one, map_one]; simp [geom_sum₂_self, z, n0])] with g u
    obtain ⟨q, v⟩ := w g
    refine sub_eq_zero.1 ((mul_eq_zero.1 ((Commute.all _ _).geom_sum₂_mul O.index |>.trans ?_)).resolve_left u)
    beta_reduce
    rw [v, mul_pow, ← map_pow, t _ (O.pow_index_mem q), one_mul, sub_self]
  filter_upwards [eventually_all.2 k, eventually_rel_action_inv_of_diagonal (X := M.B) (R := fun x y => x⁻¹ * y ∈ O) fun q => (continuous_fst.inv.mul continuous_snd).continuousAt.eventually_mem
    (s.1.mem_nhds (by simp))] with g u v y
  refine sub_eq_zero.1 (equivariant_hom_eq_zero_of_loop_pow M s.1 (f := fun y => f (M.B.κ g⁻¹ y) - ((M.B.χ⁻¹ g : ℤ_[p]) : ℚ_[p]) • f y) t r ⟨(h.1.comp (continuous_action_automorphism _)).sub (h.1.const_smul ((M.B.χ⁻¹ g : ℤ_[p]) : ℚ_[p])), fun x n => ?_, fun x i y j => ?_⟩
    (fun x y => ?_) (fun c => sub_eq_zero.2 (u c)) y)
  · beta_reduce
    rw [h.2.1 x n, h.2.1 _ fun i => n (by simpa using s.2 g _ i)]; simp
  · beta_reduce
    rw [map_mul, h.2.2 _ i _ j, h.2.2 _ (s.2 _ _ i) _ (s.2 _ _ j), smul_add]; ring
  · beta_reduce
    rw [map_mul, map_mul, map_inv (M.B.κ _), e, e, ← mul_inv_cancel_left x (M.B.κ g⁻¹ x), map_mul θ, t _ (v x), mul_one, mul_sub, mul_smul_comm]
theorem CL_of_HA : LayerCohomologyBasis → TwoRamifiedPoints := by
  intro ha p _ X M Θ T O θ f a b nt op s t r h e
  classical
  obtain ⟨d, ρ, φ, tf, hm⟩ := ha.1 p M.B O s
  obtain ⟨-, i, g, -⟩ := ha.2 p M.B _ ρ φ O tf hm
  have w := eventually_hom_action_eq_chi_inv_smul M s t r h e
  obtain ⟨x, rfl⟩ := (g f).2 h
  have k : ∀ l : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p], Θ _ ρ *ᵥ (fun i => algebraMap _ ℂ_[p] (l (x i))) = -fun i => algebraMap _ ℂ_[p] (l (x i)) := fun l => funext fun j => by
    have := congrFun (congrFun (tensorDerivation_intertwine nt (continuous_characterMatrixRep_inv M.B.con.2.1) tf.1 (of fun i _ => l (x i)) (w.mono fun g u => Matrix.ext fun j _ => by
      have := congrArg l (congrFun (i (a₁ := bc (ρ g) *ᵥ x) (a₂ := ((M.B.χ⁻¹ g : ℤ_[p]) : ℚ_[p]) • x) (funext fun q => by
        rw [combination_rep_mulVec_apply tf, u]; simp [cb, Finset.smul_sum, smul_comm (φ _ q)])) j)
      simpa [bc_mulVec_apply, mul_apply, characterMatrixRep, mul_comm] using this.symm)) j) ()
    simpa [mul_apply, (tensorDerivation_characterMatrixRep nt M.B.con.2.1).2, mulVec, dotProduct] using this.symm
  let B := Module.Basis.ofVectorSpace ℚ_[p] ℂ_[p]
  have u : x = ∑ m ∈ Finset.univ.biUnion fun i => (B.repr (x i)).support, B m • fun i => algebraMap _ ℂ_[p] (B.coord m (x i)) := funext fun i => by
    rw [← B.linearCombination_repr (x i), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i => (B.repr (x i)).support) (Finset.mem_univ i)) _ (by simp)]
    simp [Algebra.smul_def, mul_comm]
  rw [op _ ρ φ tf, show Θ _ ρ *ᵥ x = -x by rw [u, mulVec_sum]; simp only [mulVec_smul, k, smul_neg, Finset.sum_neg_distrib]]
  exact (ntL φ).map_neg x
end ProPGrothendieck.SurfaceGroupOuterActions.K
