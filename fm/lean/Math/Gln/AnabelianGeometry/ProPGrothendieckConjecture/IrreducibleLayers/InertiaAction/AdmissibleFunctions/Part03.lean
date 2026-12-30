import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Multiplicative Module
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles
theorem re_pow {Z A : Type} [CommRing Z] [Ring A] [Algebra Z A] {I : Ideal A} {T : Submodule Z A} (h : ∀ x ∈ T, x ∈ I) (n : ℕ) : ∀ x ∈ T ^ n, x ∈ I ^ n := by
  induction n with
  | zero => intro x _; rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial
  | succ n i =>
    intro x m
    rw [pow_succ] at m
    rw [Submodule.pow_succ]
    exact Submodule.mul_induction_on m (fun a u b v => Ideal.mul_mem_mul (i a u) (h b v)) fun _ _ => add_mem
theorem re_fg {Z A A₀ : Type} [CommRing Z] [IsNoetherianRing Z] [Ring A] [Algebra Z A] [Ring A₀] [Algebra Z A₀] (φ : A →ₐ[Z] A₀) (nl : IsNilpotent (RingHom.ker φ)) {G : Set A} (f : G.Finite)
    {M₀ : Submodule Z A₀} (g : M₀.FG) (h : ∀ x ∈ Submonoid.closure G, φ x ∈ M₀) : (Algebra.adjoin Z G).toSubmodule.FG := by
  obtain ⟨R, hR⟩ : ∃ R, R = (Algebra.adjoin Z G).toSubmodule := ⟨_, rfl⟩
  have e : R = .span Z (Submonoid.closure G) := hR.trans (Algebra.adjoin_eq_span Z G)
  have rm : ∀ x ∈ R, ∀ y ∈ R, x * y ∈ R := hR ▸ fun _ a _ b => (Algebra.adjoin Z G).mul_mem a b
  have r1 : 1 ∈ R := hR ▸ (Algebra.adjoin Z G).one_mem
  have rG : ∀ x ∈ G, x ∈ R := hR ▸ fun _ a => Algebra.subset_adjoin a
  rw [← hR]
  obtain ⟨t, ht⟩ : (R.map φ.toLinearMap).FG := g.of_le (by rw [e, Submodule.map_span_le]; exact h)
  choose s s1 s2 using fun y : t => ht.le (Submodule.subset_span y.2)
  let M := Submodule.span Z (insert 1 (Set.range s))
  have mf : M.FG := Submodule.fg_span ((Set.finite_range s).insert 1)
  have mr : M ≤ R := Submodule.span_le.2 (by rintro _ (rfl | ⟨y, rfl⟩); exacts [r1, s1 y])
  have mm : R.map φ.toLinearMap ≤ M.map φ.toLinearMap := ht ▸ Submodule.span_le.2 fun y m => ⟨_, Submodule.subset_span (.inr ⟨⟨y, m⟩, rfl⟩), s2 _⟩
  let T := (Submodule.span Z G * M ⊔ M) ⊓ LinearMap.ker φ.toLinearMap
  have tf : T.FG := (((Submodule.fg_span f).mul mf).sup mf).of_le inf_le_left
  have k : R ≤ M ⊔ R * T := by
    refine e.le.trans (Submodule.span_le.2 fun x m => ?_)
    induction m using Submonoid.closure_induction_left with
    | one => exact Submodule.mem_sup_left (Submodule.subset_span (.inl rfl))
    | mul_left a u x _ i =>
      obtain ⟨y, v, z, w, rfl⟩ := Submodule.mem_sup.1 i
      obtain ⟨c, c1, c2⟩ := mm ⟨_, rm a (rG a u) y (mr v), rfl⟩
      rw [show a * (y + z) = c + (1 * (a * y - c) + a * z) by noncomm_ring]
      refine Submodule.add_mem_sup c1 (add_mem (Submodule.mul_mem_mul r1 ⟨sub_mem (Submodule.mem_sup_left (Submodule.mul_mem_mul (Submodule.subset_span u) v)) (Submodule.mem_sup_right c1), ?_⟩) ?_)
      · exact (map_sub _ _ _).trans (sub_eq_zero.2 c2.symm)
      · exact Submodule.mul_induction_on w (fun b o d q => mul_assoc a b d ▸ Submodule.mul_mem_mul (rm a (rG a u) b o) q) fun b d o q => mul_add a b d ▸ add_mem o q
  have l : ∀ n : ℕ, ∃ L : Submodule Z A, L.FG ∧ R ≤ L ⊔ R * T ^ n := fun n => by
    induction n with
    | zero => exact ⟨⊥, Submodule.fg_bot, by simp⟩
    | succ n i =>
      obtain ⟨L, a, b⟩ := i
      refine ⟨_, a.sup (mf.mul (tf.pow n)), b.trans ?_⟩
      rw [sup_assoc, pow_succ', ← mul_assoc, ← Submodule.sup_mul]
      exact sup_le_sup_left (mul_le_mul_left k _) _
  obtain ⟨N, hN⟩ := nl
  obtain ⟨L, a, b⟩ := l N
  have z : T ^ N = ⊥ := eq_bot_iff.2 fun x m => hN.le (re_pow (I := RingHom.ker φ) (T := T) (fun _ o => o.2) N x m)
  exact a.of_le (by simpa [z] using b)
section
variable {p : ℕ} [Fact p.Prime] {R : Type} [Ring R] [Algebra ℤ_[p] R] [TopologicalSpace R]
theorem re_uni [ContinuousAdd R] [ContinuousSMul ℤ_[p] R] {x : R} (h : IsNilpotent x) : Tendsto (fun m : ℕ => (x + 1) ^ p ^ m) atTop (𝓝 1) := by
  obtain ⟨N, h⟩ := h
  have e : ∀ n : ℕ, (x + 1) ^ n = ∑ k ∈ Finset.range N, Ring.choose (n : ℤ_[p]) k • x ^ k := fun n => by
    rw [(Commute.one_right x).add_pow, Finset.sum_subset (Finset.range_mono (Nat.le_add_right (n + 1) N)) fun k _ o => by simp [Nat.choose_eq_zero_of_lt (by simpa using o : n < k)],
      Finset.sum_subset (Finset.range_mono (Nat.le_add_left N (n + 1))) fun k _ o => by simp [pow_eq_zero_of_le (by simpa using o : N ≤ k) h]]
    exact Finset.sum_congr rfl fun k _ => by rw [Ring.choose_natCast, Nat.cast_smul_eq_nsmul, one_pow, mul_one, nsmul_eq_mul']
  have c : Continuous fun t : ℤ_[p] => ∑ k ∈ Finset.range N, Ring.choose t k • x ^ k := continuous_finsetSum _ fun k _ => (PadicInt.continuous_choose k).smul continuous_const
  have t := (c.tendsto ((0 : ℕ) : ℤ_[p])).comp (Nat.cast_zero (R := ℤ_[p]) ▸ tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)))
  rw [← e, pow_zero] at t
  exact t.congr fun m => by rw [e, Nat.cast_pow]; rfl
theorem re_lift [Module.Finite ℤ_[p] R] [Module.Free ℤ_[p] R] [IsModuleTopology ℤ_[p] R] {O : Type} [Group O] [TopologicalSpace O] [Pf O] {h k} (S : CuspidalExtension.ProPSurfaceGroup p h k O) (D : Subgroup (O × Rˣ)) (cl : IsClosed (D : Set (O × Rˣ)))
    (nl : ∀ r, (1, r) ∈ D → IsNilpotent (r.1 - 1)) {u v : Fin h → Rˣ} {w : Fin k → Rˣ} (e : CuspidalExtension.rel u v w = 1) (hu : ∀ i, (S.a i, u i) ∈ D) (hv : ∀ i, (S.b i, v i) ∈ D) (hw : ∀ i, (S.c i (ofAdd 1), w i) ∈ D) :
    ∃ t : O →* Rˣ, Continuous t ∧ (∀ y, (y, t y) ∈ D) ∧ (∀ i, t (S.a i) = u i ∧ t (S.b i) = v i) ∧ ∀ i, t (S.c i (ofAdd 1)) = w i := by
  have := IsModuleTopology.isTopologicalRing ℤ_[p] R
  have := IsModuleTopology.toContinuousSMul ℤ_[p] R
  let b := (Module.finBasis ℤ_[p] R).equivFun
  let H : R ≃ₜ (Fin _ → ℤ_[p]) := ⟨b.toEquiv, IsModuleTopology.continuous_of_linearMap b.toLinearMap, IsModuleTopology.continuous_of_linearMap b.symm.toLinearMap⟩
  have := H.symm.compactSpace
  have := H.symm.t2Space
  have := H.symm.totallyDisconnectedSpace
  have em := (Units.continuous_val.isClosedEmbedding (Units.val_injective (α := R))).isEmbedding
  have : TotallyDisconnectedSpace Rˣ := em.isTotallyDisconnected_range.1 (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have := isCompact_iff_compactSpace.1 cl.isCompact
  have : Pf D := {}
  have pp : CuspidalExtension.IsProPGroup₃ p D := Pp_of_pow_prime_pow_mem_nhds fun x U o => by
    obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds o
    obtain ⟨y, c⟩ := exists_clusterPt_of_compactSpace (map (fun m : ℕ => x ^ p ^ m) atTop)
    have y1 : y.1.1 = 1 := eq_of_forall_openNormal_quotient_eq fun W => by
      obtain ⟨n, a⟩ := isPGroup_quotient_of_Pp S.pro W (QuotientGroup.mk' _ x.1.1)
      obtain ⟨m, q, r⟩ := ((mapClusterPt_iff_frequently.1 c _ (((isLocallyConstant_quotient_mk_openNormalSubgroup W).comp_continuous (continuous_fst.comp continuous_subtype_val)).eventually_eq y)).and_eventually (eventually_ge_atTop n)).exists
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le r
      refine Eq.trans (Eq.symm q) ?_
      show QuotientGroup.mk' _ (x.1.1 ^ p ^ (n + m)) = _
      rw [map_pow, pow_add, pow_mul, a, one_pow, map_one]
    have t : Tendsto (fun m : ℕ => y ^ p ^ m) atTop (𝓝 1) := tendsto_subtype_rng.2 (Tendsto.prodMk_nhds (f := atTop) (mx := fun m : ℕ => y.1.1 ^ p ^ m) (my := fun m : ℕ => y.1.2 ^ p ^ m) (x := 1) (y := 1) (by simp [y1]) (em.tendsto_nhds_iff.2 (by
      simpa [Function.comp_def] using re_uni (p := p) (nl y.1.2 (y1 ▸ y.2)))))
    obtain ⟨m, a⟩ := (t.eventually ((isLocallyConstant_quotient_mk_openNormalSubgroup V).eventually_eq 1)).exists
    obtain ⟨n, q⟩ := (mapClusterPt_iff_frequently.1 c _ ((isLocallyConstant_quotient_mk_openNormalSubgroup V).eventually_eq y)).exists
    refine ⟨n + m, hV _ ?_⟩
    rw [pow_add, pow_mul, map_pow, show QuotientGroup.mk' _ (x ^ p ^ n) = _ from q, ← map_pow, a]
  let π := (MonoidHom.fst O Rˣ).comp D.subtype
  let τ := (MonoidHom.snd O Rˣ).comp D.subtype
  obtain ⟨t, t1, t2, t3⟩ := (surfaceUniversalProperty_holds p h k O S D pp (fun i => ⟨_, hu i⟩) (fun i => ⟨_, hv i⟩) (fun i => ⟨_, hw i⟩)
    (Subtype.ext (Prod.ext ((CuspidalExtension.map_rel _ _ _ π).trans S.one) ((CuspidalExtension.map_rel _ _ _ τ).trans e)))).exists
  have i := continuous_hom_ext_of_topological_generators S.dense (π.comp t.toMonoidHom) (.id O) (continuous_fst.comp (continuous_subtype_val.comp t.continuous_toFun)) continuous_id (by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [congrArg π (t1 i), congrArg π (t2 i), congrArg π (t3 i)])
  refine ⟨τ.comp t.toMonoidHom, continuous_snd.comp (continuous_subtype_val.comp t.continuous_toFun), fun y => ?_, fun i => ⟨congrArg τ (t1 i), congrArg τ (t2 i)⟩, fun i => congrArg τ (t3 i)⟩
  convert (t y).2 using 1
  exact Prod.ext (DFunLike.congr_fun i y).symm rfl
end
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {O : OpenSubgroup X.F} {A : Type} [Ring A] [Algebra ℂ_[p] A]
theorem re_bd [Algebra ℤ_[p] A] (s : ∀ (z : ℤ_[p]) (a : A), z • a = algebraMap ℚ_[p] ℂ_[p] z • a) {ρ : X.F → A} (h : IsAdmissibleFunction O ρ) : ∃ M : Submodule ℤ_[p] A, M.FG ∧ ∀ y ∈ O, ρ y ∈ M := by
  obtain ⟨_, S, sp, i⟩ := h
  have k : ∀ f ∈ Submodule.span ℂ_[p] ((algebraMap ℚ_[p] ℂ_[p] ∘ ·) '' (S : Set (X.F → ℚ_[p]))), ∀ a : A, ∃ M : Submodule ℤ_[p] A, M.FG ∧ ∀ y, f y • a ∈ M := fun f m => by
    induction m using Submodule.span_induction with
    | mem f m =>
      obtain ⟨f, m, rfl⟩ := m
      obtain ⟨b, hb⟩ := (isCompact_range (sp.2.1 f m).1).isBounded.exists_norm_le
      obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[p] (max b 0)
      have c0 := (le_max_right _ _).trans_lt hc
      refine fun a => ⟨_, Submodule.fg_span_singleton (algebraMap ℚ_[p] ℂ_[p] c • a), fun y => Submodule.mem_span_singleton.2
        ⟨⟨f y / c, by rw [norm_div, div_le_one c0]; exact (hb _ ⟨y, rfl⟩).trans ((le_max_left _ _).trans hc.le)⟩, ?_⟩⟩
      refine (s _ _).trans ?_
      show algebraMap ℚ_[p] ℂ_[p] (f y / c) • _ = algebraMap ℚ_[p] ℂ_[p] (f y) • a
      rw [smul_smul, ← map_mul, div_mul_cancel₀ _ (norm_pos_iff.1 c0)]
    | zero => exact fun a => ⟨⊥, Submodule.fg_bot, by simp⟩
    | add f f' _ _ u v =>
      intro a
      obtain ⟨M, u, u'⟩ := u a
      obtain ⟨M', v, v'⟩ := v a
      exact ⟨_, u.sup v, fun y => by rw [Pi.add_apply, add_smul]; exact Submodule.add_mem_sup (u' y) (v' y)⟩
    | smul c f _ u => exact fun a => (u (c • a)).imp fun M o => ⟨o.1, fun y => by rw [Pi.smul_apply, smul_eq_mul, mul_comm, mul_smul]; exact o.2 y⟩
  let b := Module.finBasis ℂ_[p] A
  choose M u v using fun j => k _ (i (b.coord j)) (b j)
  refine ⟨⨆ j, M j, Submodule.fg_iSup _ u, fun y m => b.sum_repr (ρ y) ▸ sum_mem fun j _ => Submodule.mem_iSup_of_mem j ?_⟩
  simpa [Set.indicator_of_mem (show y ∈ (O : Set X.F) from m)] using v j y
theorem re_am (th : AdmissibleSpaceThickening) (p2 : p ≠ 2) [Module.Finite ℂ_[p] A] {A₀ : Type} [Ring A₀] [Algebra ℂ_[p] A₀] (φ : A →ₐ[ℂ_[p]] A₀) (nl : IsNilpotent (RingHom.ker φ)) {ρ : X.F → A} {ρ₀} (h : IsAdmissibleFunction O ρ₀)
    (e : ∀ y ∈ O, φ (ρ y) = ρ₀ y) (m : ∀ x ∈ O, ∀ y ∈ O, ρ (x * y) = ρ x * ρ y) (c : ∀ l : Dual ℂ_[p] A, ContinuousOn (l ∘ ρ) O) : IsAdmissibleFunction O ρ := by
  have k : ∀ n : ℕ, ∃ S, IsStableFunctionSpace₂ O S ∧ ∀ l ∈ (LinearMap.ker φ.toLinearMap ^ 2 ^ n).dualAnnihilator, (O : Set X.F).indicator (l ∘ ρ) ∈ Submodule.span ℂ_[p] ((algebraMap _ _ ∘ ·) '' (S : Set (X.F → ℚ_[p]))) := fun n => by
    induction n with
    | zero =>
      obtain ⟨-, S, sp, i⟩ := h
      refine ⟨S, sp, fun l o => ?_⟩
      rw [pow_zero, pow_one, ← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at o
      obtain ⟨l, rfl⟩ := o
      exact Set.indicator_congr (f := l ∘ ρ₀) (fun y u => congrArg l (e y u).symm) ▸ i l
    | succ n i =>
      obtain ⟨S, sp, i⟩ := i
      obtain ⟨S', sp', -, t⟩ := th p g _ X O p2 S sp
      rw [pow_succ, pow_mul, sq]
      generalize LinearMap.ker φ.toLinearMap ^ 2 ^ n = J at i ⊢
      have q : ∀ a : O →₀ ℚ_[p], (∀ f ∈ S, (a.sum fun x r => r * f x) = 0) → (a.sum fun x r => algebraMap ℚ_[p] ℂ_[p] r • ρ x) ∈ J := fun a o => by
        refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff J _).1 fun l u => ?_
        have z : ∀ f ∈ Submodule.span ℂ_[p] ((algebraMap ℚ_[p] ℂ_[p] ∘ ·) '' (S : Set (X.F → ℚ_[p]))), (∑ x ∈ a.support, algebraMap ℚ_[p] ℂ_[p] (a x) * f x) = 0 := fun f v => by
          induction v using Submodule.span_induction with
          | mem f v =>
            obtain ⟨f, v, rfl⟩ := v
            simpa only [Finsupp.sum, map_sum, map_mul, map_zero, Function.comp_apply] using congrArg (algebraMap ℚ_[p] ℂ_[p]) (o f v)
          | zero => simp
          | add f f' _ _ u v => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, u, v, add_zero]
          | smul c f _ u => simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, u, mul_zero]
        rw [← z _ (i l u), Finsupp.sum, map_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [map_smul, Set.indicator_of_mem (show x.1 ∈ (O : Set X.F) from x.2)]; rfl
      refine ⟨S', sp', fun l o => t (l ∘ ρ) (c l) (fun a b u => ?_) .id⟩
      rw [← (Submodule.mem_dualAnnihilator l).1 o _ (Submodule.mul_mem_mul (q a fun f v => (u f v).1) (q b fun f v => (u f v).2))]
      simp only [Finsupp.sum, Finset.sum_mul_sum, map_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        rw [smul_mul_smul_comm, map_smul, ← map_mul, ← m _ x.2 _ y.2, Algebra.smul_def]; rfl
  obtain ⟨N, hN⟩ := nl
  obtain ⟨S, sp, i⟩ := k N
  have z : LinearMap.ker φ.toLinearMap ^ N = 0 := eq_bot_iff.2 fun x m => hN.le (re_pow (I := RingHom.ker φ) (T := LinearMap.ker φ.toLinearMap) (fun _ o => o) N x m)
  rw [pow_eq_zero_of_le Nat.lt_two_pow_self.le z] at i
  exact ⟨‹_›, S, sp, fun l => i l (by simp)⟩
end
theorem re_of (k3 : K3) (th : AdmissibleSpaceThickening) : RepresentationsFromValues := by
  classical
  intro p _ g n X O p2 h k S A A₀ _ _ _ _ _ φ ρ₀ u v w nl r0 e hu hw
  let f := (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])
  have fc : Continuous f := (continuous_algebraMap _ _).comp continuous_subtype_val
  let _ := Algebra.compHom A f
  let _ := Algebra.compHom A₀ f
  let ψ : A →ₐ[ℤ_[p]] A₀ := ⟨φ.toRingHom, fun z => φ.commutes _⟩
  have := r0.1.1
  have c0 := ((k3 p g n X O p2 A₀ A₀ A₀ ρ₀ ρ₀).2 r0.1).2.2.2.1
  have := ((finite_quotients_auxiliary_lemma_holds p X.F X.M.S.pro O.toSubgroup).2 O.isClosed).1
  have : Pf O := this
  have iv : ∀ (a : Aˣ) (y : O), φ a = ρ₀ y → φ (a⁻¹).1 = ρ₀ (y⁻¹).1 := fun a y o => left_inv_eq_right_inv (a := φ a) (by rw [← map_mul, a.inv_mul, map_one])
    (by rw [o, ← r0.2.2 _ y.2 _ (y⁻¹).2, ← r0.2.1]; exact congrArg ρ₀ (mul_inv_cancel _))
  let U := Set.range u ∪ Set.range v ∪ Set.range w
  have hU : ∀ a ∈ U, ∃ y : O, φ a = ρ₀ y := by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [⟨_, (hu i).1⟩, ⟨_, (hu i).2⟩, ⟨_, hw i⟩]
  have fU : U.Finite := ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  obtain ⟨M, mf, hM⟩ := re_bd (fun _ _ => rfl) r0.1
  let R := Algebra.adjoin ℤ_[p] (Units.val '' U ∪ Units.inv '' U)
  have : Module.Finite ℤ_[p] R := Module.Finite.iff_fg.2 (re_fg ψ nl ((fU.image _).union (fU.image _)) mf fun x m => by
    suffices ∃ y : O, φ x = ρ₀ y from this.elim fun y o => (show ψ x = ρ₀ y from o) ▸ hM _ y.2
    induction m using Submonoid.closure_induction with
    | mem x m =>
      obtain ⟨a, m, rfl⟩ | ⟨a, m, rfl⟩ := m
      exacts [hU a m, (hU a m).elim fun y o => ⟨_, iv a y o⟩]
    | one => exact ⟨1, (map_one φ).trans r0.2.1.symm⟩
    | mul a b _ _ i j =>
      obtain ⟨x, i⟩ := i
      obtain ⟨y, j⟩ := j
      exact ⟨x * y, by rw [map_mul, i, j]; exact (r0.2.2 _ x.2 _ y.2).symm⟩)
  have : IsTorsionFree ℤ_[p] R := .of_smul_eq_zero fun z a o => (smul_eq_zero.1 (show f z • a.1 = 0 from congrArg Subtype.val o)).imp
    (fun q => Subtype.ext ((map_eq_zero (algebraMap ℚ_[p] ℂ_[p])).1 q)) Subtype.ext
  let _ := moduleTopology ℤ_[p] R
  have : IsModuleTopology ℤ_[p] R := ⟨rfl⟩
  have lc : ∀ l : Dual ℂ_[p] A, Continuous fun r : R => l r.1 := fun l =>
    IsModuleTopology.continuous_of_linearMapₛₗ fc (⟨⟨fun r : R => l r.1, fun _ _ => l.map_add _ _⟩, fun z r => l.map_smul (f z) r.1⟩ : R →ₛₗ[f] ℂ_[p])
  let ι : Rˣ →* Aˣ := Units.map R.val.toMonoidHom
  let D : Subgroup (O × Rˣ) := ⟨⟨⟨{z | φ (ι z.2) = ρ₀ z.1}, fun {a b} i j => by
    show φ (ι (a.2 * b.2)) = _
    rw [map_mul, Units.val_mul, map_mul, i, j]; exact (r0.2.2 _ a.1.2 _ b.1.2).symm⟩, (map_one φ).trans r0.2.1.symm⟩, fun {a} i => iv (ι a.2) a.1 i⟩
  have up : ∀ a ∈ U, ∃ r, ι r = a := fun a m =>
    ⟨⟨⟨a.1, Algebra.subset_adjoin (.inl ⟨a, m, rfl⟩)⟩, ⟨a.2, Algebra.subset_adjoin (.inr ⟨a, m, rfl⟩)⟩, Subtype.ext a.3, Subtype.ext a.4⟩, rfl⟩
  choose u' u1 using fun i => up (u i) (.inl (.inl ⟨i, rfl⟩))
  choose v' v1 using fun i => up (v i) (.inl (.inr ⟨i, rfl⟩))
  choose w' w1 using fun i => up (w i) (.inr ⟨i, rfl⟩)
  obtain ⟨t, tc, t0, t1, t2⟩ := re_lift S D (by
      rw [show (D : Set (O × Rˣ)) = ⋂ l : Dual ℂ_[p] A₀, {z | l (φ (ι z.2)) = l (ρ₀ z.1)} from Set.ext fun z => ⟨fun o => Set.mem_iInter.2 fun l => congrArg l o, fun o =>
        sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => (map_sub l _ _).trans (sub_eq_zero.2 (Set.mem_iInter.1 o l)))⟩]
      exact isClosed_iInter fun l => isClosed_eq ((lc (l ∘ₗ φ.toLinearMap)).comp (Units.continuous_val.comp continuous_snd)) ((c0 l).domRestrict.comp continuous_fst))
    (fun r o => nl.imp fun N q => Subtype.ext (q.le (Ideal.pow_mem_pow (I := RingHom.ker φ) (x := (ι r).1 - 1) (by rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]; exact o.trans r0.2.1) N)))
    (u := u') (v := v') (w := w') (Units.map_injective (f := R.val.toMonoidHom) Subtype.val_injective ((CuspidalExtension.map_rel _ _ _ ι).trans (by simp only [u1, v1, w1, map_one]; exact e)))
    (fun i => (congrArg (fun a : Aˣ => φ a) (u1 i)).trans (hu i).1) (fun i => (congrArg (fun a : Aˣ => φ a) (v1 i)).trans (hu i).2) fun i => (congrArg (fun a : Aˣ => φ a) (w1 i)).trans (hw i)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : X.F → A, ∀ y : O, ρ y = ι (t y) := ⟨fun y => if m : y ∈ O then ι (t ⟨y, m⟩) else 0, fun y => dif_pos y.2⟩
  have a : ∀ y ∈ O, φ (ρ y) = ρ₀ y := fun y m => (congrArg φ (hρ ⟨y, m⟩)).trans (t0 _)
  have b : ∀ x ∈ O, ∀ y ∈ O, ρ (x * y) = ρ x * ρ y := fun x i y j => (hρ (⟨x, i⟩ * ⟨y, j⟩)).trans (by rw [map_mul, map_mul, Units.val_mul, ← hρ, ← hρ])
  refine ⟨ρ, ⟨re_am th p2 φ nl r0.1 a b fun l => continuousOn_iff_continuous_domRestrict.2 (((lc l).comp (Units.continuous_val.comp tc)).congr fun y => congrArg l (hρ y).symm),
    (hρ 1).trans (by rw [map_one, map_one]; rfl), b⟩, a, fun i => ?_, fun i => by rw [hρ, t2, w1]⟩
  rw [hρ, hρ, (t1 i).1, (t1 i).2, u1, v1]
  exact ⟨rfl, rfl⟩
end ProPGrothendieck.IR.J2
