import Gln.AnabelianGeometry.Foundations.TraceFormula.TwistedConjugacy.CommutantTensorProduct
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part02
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part05
noncomputable section
open Classical Matrix Polynomial Pointwise TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {V : P X.kb X.L}
  {Om : Type} [Field Om] {γ : GL (Fin k) K} {δ c : G X k}
attribute [local instance] Algebra.TensorProduct.rightAlgebra

def PowerDenominatorSubring {S I : Type} [CommRing S] (T : I → Subring S) (ε : S) : Subring S where
  carrier := {u | ∃ N : ℕ, ∀ i, ε ∈ T i → ε ^ N * u ∈ T i}
  mul_mem' := fun ⟨N, h⟩ ⟨M, h'⟩ => ⟨N + M, fun i e => by convert mul_mem (h i e) (h' i e) using 1; ring⟩
  add_mem' := fun ⟨N, h⟩ ⟨M, h'⟩ => ⟨N + M, fun i e => by
    convert add_mem (mul_mem (pow_mem e M) (h i e)) (mul_mem (pow_mem e N) (h' i e)) using 1; ring⟩
  neg_mem' := fun ⟨N, h⟩ => ⟨N, fun i e => by simpa using h i e⟩
  one_mem' := ⟨0, by simp⟩
  zero_mem' := ⟨0, by simp⟩

theorem integral_pow_mul_twistedConj (hT : MatrixToTensorAlgebra) (hR : AdjoinRingOverPlace) (hD : TwistedInvariantModuleDescent) (H : IsPlaceCycleAbove X x t V) (hk : 1 ≤ k) (hP : IsEllipticNormPair X γ δ) : ∃ u : G X k, Commute (io X γ) u ∧
    ∃ N M : ℕ, ∀ c : G X k, IsIntegralAbove₂ X x (c⁻¹ * io X γ * c) → IsIntegralAbove₂ X x (c⁻¹ * (io X γ ^ N * (u⁻¹ * δ * tg X u)) * c) ∧
      IsIntegralAbove₂ X x (c⁻¹ * (io X γ ^ M * (u⁻¹ * δ * tg X u)⁻¹) * c) := by
  have hX := H.H.ok
  have := finite_constantField_of_extension hX
  have := hX.1
  obtain ⟨E, _, _, _, _, _, ρ, e, ha, D⟩ := exists_ellipticElementLatticeData ka hX.2.1 hk hP.1
  obtain ⟨g, v₀, D⟩ := D x
  obtain ⟨s, μ, m1, m2, m3, m4, m5, m6⟩ := commutant_eq_range_tensorProduct hT hX hk hP D.eq ha
  let A := Algebra.adjoin ka (insert e.1 (insert e⁻¹.1 (Set.range (algebraMap x.1 E))))
  have a1 : e.1 ∈ A := Algebra.subset_adjoin (.inl rfl)
  have a2 : e⁻¹.1 ∈ A := Algebra.subset_adjoin (.inr (.inl rfl))
  obtain ⟨h1, h2, -⟩ := hR ka K E x A hX.2.1 (fun a h => Algebra.subset_adjoin (.inr (.inr ⟨⟨a, h⟩, rfl⟩)))
    (eq_top_iff.2 (ha ▸ Algebra.adjoin_mono (Set.singleton_subset_iff.2 a1)))
  obtain ⟨δ₀, e1⟩ := (m5 δ).1 hP.2.1
  have e0 : μ (1 ⊗ₜ e.1) = (io X γ).val := by rw [m3, one_smul, D.eq]; rfl
  obtain ⟨u, ⟨u, rfl⟩, hu⟩ := hD ka X.kb E s A m1 h1 h2 ⟨⟨_, a1⟩, ⟨_, a2⟩, Subtype.ext e.mul_inv, Subtype.ext e.inv_mul⟩ δ₀
    (m2 (by rw [m6 _ _ e1, hP.2.2, ← e0]))
  have := h1.2.1
  obtain ⟨d, d1, d2, d3⟩ := exists_denominator_baseChange A u.1
  obtain ⟨d', d4, d5, d6⟩ := exists_denominator_baseChange A u⁻¹.1
  have tm := fun y (h : y ∈ A) => Subalgebra.tmul_mem_baseChange h (1 : X.kb)
  have e2 : (1 : X.kb) ⊗ₜ[ka] (d * d') = 1 ⊗ₜ d * 1 ⊗ₜ d' := by simp
  have hν : u⁻¹.1 * (δ₀ * tt s u.1) ∈ A.baseChange X.kb := ((hu ((A.baseChange X.kb).toSubmodule.comap (LinearMap.mulLeft _ u⁻¹.1))
    ⟨fun a h y (hy : u⁻¹.1 * y ∈ A.baseChange X.kb) => show u⁻¹.1 * _ ∈ A.baseChange X.kb from mul_left_comm _ _ y ▸ mul_mem (tm a h) hy,
      d * d', mul_ne_zero d2 d5, show u⁻¹.1 * _ ∈ A.baseChange X.kb by convert mul_mem (tm d d1) d6 using 1; rw [e2]; ring,
      fun y (hy : u⁻¹.1 * y ∈ A.baseChange X.kb) => show _ ∈ A.baseChange X.kb by
        convert mul_mem (tm _ d4) (mul_mem d3 hy) using 1; rw [e2, mul_assoc _ u.1, Units.mul_inv_cancel_left]; ring⟩).2
    ⟨A.toSubmodule, fun y => show u⁻¹.1 * _ ∈ A.baseChange X.kb ↔ _ by rw [Units.inv_mul_cancel_left]; rfl⟩ u.1).2
    (show u⁻¹.1 * _ ∈ A.baseChange X.kb from u.inv_mul ▸ one_mem _)
  have hc := (m5 (Units.map μ u)).2 ⟨u, rfl⟩
  have e3 : μ (u⁻¹.1 * (δ₀ * tt s u.1)) = ((Units.map μ u)⁻¹ * δ * tg X (Units.map μ u)).val := by
    rw [map_mul, map_mul, e1, m4, ← mul_assoc]; rfl
  refine ⟨_, hc, ?_⟩
  have e4 := m6 _ _ e3
  rw [norm_twistedConj_of_localExtension H.H, hP.2.2, mul_assoc, hc.eq, inv_mul_cancel_left, ← e0] at e4
  generalize (Units.map μ u)⁻¹ * δ * tg X (Units.map μ u) = δ', u⁻¹.1 * (δ₀ * tt s u.1) = ν at *
  obtain ⟨tr, b, b', κ, Q⟩ := exists_cyclicCoverData_tensor (E := E) s m1
  have Q := Q A
  have hν' := mul_mem (Q.th _ (Q.nm hν (Module.finrank ka X.kb - 1))) (tm _ a2)
  have e6 : (1 : X.kb) ⊗ₜ[ka] e.1 * 1 ⊗ₜ e⁻¹.1 = 1 := by simp [Algebra.TensorProduct.one_def]
  have e5 : δ'⁻¹.val = _ := Units.inv_eq_of_mul_eq_one_right (show δ'.val * μ _ = 1 by
    rw [← e3, ← map_mul, ← mul_assoc, ← partialNorm_succ_left (θ := TensorTwistAlgHom s) ν (Module.finrank ka X.kb - 1), Nat.sub_add_cancel Q.n1,
      show nm (TensorTwistAlgHom s) _ ν = _ from m2 e4, e6, map_one])
  let T : G X k → Subring _ := fun c => (IntegralMatricesOverPlace X x k).comap ((MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct c⁻¹)).comp μ)
  have hT : ∀ c y, y ∈ T c ↔ c⁻¹.val * μ y * c.val ∈ IntegralMatricesOverPlace X x k := fun _ _ => Iff.rfl
  have k1 : ∀ a ∈ x.1, 1 ⊗ₜ algebraMap K E a ∈ PowerDenominatorSubring T (1 ⊗ₜ e.1) := fun a h => ⟨0, fun c _ => by
    rw [hT, pow_zero, one_mul, m3, one_smul, AlgHom.commutes,
      show MatrixBaseChangeHom X (algebraMap K _ a) = algebraMap X.L _ (algebraMap K X.L a) from Matrix.map_algebraMap _ _ (map_zero _) rfl,
      ← Algebra.commutes, Units.inv_mul_cancel_right, Algebra.algebraMap_eq_smul_one]
    exact fun W hW p q => mul_mem ((algebraMap_mem_place_over_iff hW).2 h) (one_mem (IntegralMatricesOverPlace X x k) W hW p q)⟩
  have k2 : ∀ y ∈ A.toSubmodule.baseChange X.kb, y ∈ PowerDenominatorSubring T (1 ⊗ₜ e.1) := baseChange_submodule_induction (fun a y h => by
    rw [show a ⊗ₜ[ka] y = a ⊗ₜ 1 * 1 ⊗ₜ y by simp]
    refine mul_mem ⟨0, fun c _ => by simpa [hT, m3] using smul_mem_integralMatricesOverPlace a (one_mem (IntegralMatricesOverPlace X x k))⟩ ?_
    refine Algebra.adjoin_induction (p := fun y _ => (1 : X.kb) ⊗ₜ[ka] y ∈ PowerDenominatorSubring T (1 ⊗ₜ e.1)) ?_
      (fun a => IsScalarTower.algebraMap_apply ka K E a ▸ k1 _ (x.2.1 a)) (fun _ _ _ _ h h' => by rw [tmul_add]; exact add_mem h h')
      (fun _ _ _ _ h h' => by simpa using mul_mem h h') h
    rintro _ (rfl | rfl | ⟨a, rfl⟩)
    exacts [⟨0, fun c h => by rwa [pow_zero, one_mul]⟩, ⟨1, fun c _ => by rw [pow_one, e6]; exact one_mem _⟩, k1 _ a.2]) fun _ _ => add_mem
  obtain ⟨N, hN⟩ := k2 _ hν
  obtain ⟨M, hM⟩ := k2 _ hν'
  simp only [hT, map_mul μ (_ ^ _), map_pow, e0, e3, ← e5] at hN hM
  exact ⟨N, M, fun c h => ⟨hN c h, hM c h⟩⟩

theorem mem_latticeClass_iff_isIntegralAbove {a b : G X k} (h : IsIntegralAbove₂ X x (a⁻¹ * (io X γ * a))) : (b : G X k ⧸ Kb X x 0) ∈ cl X x γ a ↔
    (∃ N : ℕ, IsIntegralAbove₂ X x (a⁻¹ * (io X γ ^ N * b))) ∧ ∃ N : ℕ, IsIntegralAbove₂ X x (b⁻¹ * (io X γ ^ N * a)) :=
  (mem_latticeClass_iff_of_isLatticeLE (isLatticeLE_mk_iff.2 h)).trans (and_congr (exists_congr fun _ => isLatticeLE_mk_iff) (exists_congr fun _ => isLatticeLE_mk_iff))

theorem latticeClass_eq_iff_isIntegralAbove {a b : G X k} (h : IsIntegralAbove₂ X x (a⁻¹ * (io X γ * a))) (h' : IsIntegralAbove₂ X x (b⁻¹ * (io X γ * b))) : cl X x γ b = cl X x γ a ↔
    (∃ N : ℕ, IsIntegralAbove₂ X x (a⁻¹ * (io X γ ^ N * b))) ∧ ∃ N : ℕ, IsIntegralAbove₂ X x (b⁻¹ * (io X γ ^ N * a)) :=
  Iff.trans ⟨fun e => e ▸ self_mem_latticeClass _, latticeClass_eq_of_mem (isLatticeLE_mk_iff.2 h) (isLatticeLE_mk_iff.2 h')⟩ (mem_latticeClass_iff_isIntegralAbove h)

theorem cy_cl_of_it_of_mem_cl (H : IsPlaceCycleAbove X x t V) (h : IsIntegralAbove₂ X x (c⁻¹ * (io X γ * c))) (h' : ((δ * tg X c : G X k) : G X k ⧸ Kb X x 0) ∈ cl X x γ c) :
    IsTwistedStableCosetClass X x δ γ (cl X x γ c) := ⟨c, rfl, latticeLE_smul_left_iff.1 (isLatticeLE_mk_iff.2 h), by
  convert h' using 1
  exact (QuotientGroup.eq.2 (by simpa [mul_assoc] using tg_mem_kb_zero H (inv_mul_out_mem_level_zero c))).symm⟩

theorem it_io_iff (hV : liesOverPlace₄ X x V) {g : GL (Fin k) K} : IsIntegralAbove₂ X x (io X g) ↔ IsIntegralAbove₂ (one ka K) x g :=
  ⟨fun h _ hW => (isIntegralAtPlace_io_iff (X := one ka K) hW).2 ((isIntegralAtPlace_io_iff hV).1 (h V hV)), fun h _ hW => (isIntegralAtPlace_io_iff hW).2 (h x rfl)⟩

theorem orbitalIntegral_unit_lemma_of_unitDescent : E0 → ClosureApproximationDescent → TwistedClassNorms → AdjoinRingOverPlace → TwistedInvariantModuleDescent → LocalUnitCountComparison := by
  intro h0 hB hC hR hD ka K _ _ _ X Om _ _ k hX hk x γ δ j hP _
  obtain ⟨⟨s, hs, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hX.2.1 x
  obtain ⟨V, hV⟩ := (localExtensionProperties_of_isUnif h0 hX hs).ex
  obtain ⟨t, H⟩ := exists_isPlaceCycleAbove h0 hX hV
  obtain ⟨t1, H1⟩ := exists_isPlaceCycleAbove (X := one ka K) (V := x) (x := x) h0 (h0 ka K X ℚ 1 hX le_rfl).1 rfl
  obtain ⟨u, hu, N, M, h⟩ := integral_pow_mul_twistedConj (matrixToTensorAlgebra_of_premises h0 hB hC) hR hD H hk hP
  have hZ := (((hC ka K X ℚ k hX hk δ).2 γ hP.1).2 hP).1
  have z1 : ∀ e : TwistedCentralizer₂ (one ka K) γ, Commute γ e.1 := fun e => (mul_eq_mul_twist_of_mem_twistedCentralizer e.2).symm
  have c1 : ∀ (a b : G X k) (n : ℕ), (u * a)⁻¹ * (io X γ ^ n * (u * b)) = a⁻¹ * (io X γ ^ n * b) := fun a b n => by
    rw [← mul_assoc _ u, (hu.pow_left n).eq]; group
  have c2 : ∀ (a b : GL (Fin k) K) (n : ℕ), IsIntegralAbove₂ X x ((u * io X a)⁻¹ * (io X γ ^ n * (u * io X b))) ↔ IsIntegralAbove₂ (one ka K) x (a⁻¹ * (γ ^ n * b)) :=
    fun a b n => by rw [c1, ← it_io_iff hV, map_mul, map_mul, map_inv, map_pow]
  have c3 : ∀ a, IsIntegralAbove₂ (one ka K) x (a⁻¹ * (γ * a)) → IsIntegralAbove₂ X x ((u * io X a)⁻¹ * (io X γ * (u * io X a))) := fun a => by
    simpa only [pow_one] using (c2 a a 1).2
  have c4 := (hu.inv_right.mul_right hP.2.1).mul_right (commute_io_tg hu)
  have c5 : ∀ a, δ * tg X (u * a) = u * (u⁻¹ * δ * tg X u * tg X a) := fun a => by rw [map_mul]; group
  generalize u⁻¹ * δ * tg X u = δ' at h c4 c5
  symm
  refine os_closure_eq_of_equivariant_matching (hU := uc_normal δ) (fun z Y => if_congr ⟨fun h => ?_, cy_smul₂ H hP z.2⟩ rfl rfl)
    (fun Y Y' => ∃ a : GL (Fin k) K, IsIntegralAbove₂ (one ka K) x (a⁻¹ * (γ * a)) ∧ Y = cl (one ka K) x γ a ∧ Y' = cl X x γ (u * io X a : G X k))
    (((io X).comp (TwistedCentralizer₂ (one ka K) γ).subtype).codRestrict _ fun e => (hZ _).2 ⟨e.1, z1 e, rfl⟩)
    ⟨fun a b h => Subtype.ext (Units.ext (matrixBaseChangeHom_injective (X := X) (congrArg (fun z : TwistedCentralizer₂ X δ => z.1.val) h))), fun c => ?_⟩
    (fun e => ⟨fun ⟨g, hg⟩ => (lattice_exists_conj_mem_maximalCompact_of_baseChange H.H hg).imp fun _ => io_mem_kb_zero H1.H, fun ⟨g, hg⟩ => ⟨io X g, ?_⟩⟩) ?_ ?_
    (fun Y h => ?_) (fun Y hY => ?_) ?_
  · have := cy_smul₂ H hP (inv_mem z.2) h
    rwa [Subgroup.smul_def, inv_smul_smul] at this
  · obtain ⟨e, h1, h2⟩ := (hZ _).1 c.2
    exact ⟨⟨e, Subgroup.subset_closure h1.symm⟩, Subtype.ext h2⟩
  · simpa using io_mem_kb_zero H.H (mem_level_zero_iff_forall_over.1 hg x rfl)
  · rintro _ _ _ _ ⟨a, ha, rfl, rfl⟩ ⟨b, hb, rfl, rfl⟩
    rw [latticeClass_eq_iff_isIntegralAbove hb ha, latticeClass_eq_iff_isIntegralAbove (c3 b hb) (c3 a ha)]
    simp only [c2]; rfl
  · rintro _ _ e ⟨a, ha, rfl, rfl⟩
    refine ⟨e.1 * a, ?_, smul_latticeClass_of_commute (z1 e), (smul_latticeClass_of_commute ((z1 e).map (io X))).trans (congrArg (fun g : G X k => cl X x γ g) ?_)⟩
    · convert ha using 1; rw [← mul_assoc γ, (z1 e).eq]; group
    · rw [map_mul, ← mul_assoc, (commute_of_commute_baseChange_irreducible hk hP.1 hu ((z1 e).map (io X))).eq, mul_assoc]; rfl
  · obtain ⟨c, h1, h2, -⟩ := (ite_ne_right_iff.1 h).1
    exact ⟨_, c.out, mul_assoc c.out⁻¹ _ _ ▸ h2, by rwa [QuotientGroup.out_eq'], rfl⟩
  · obtain ⟨c, rfl, h2, h3⟩ := (ite_ne_right_iff.1 hY).1
    obtain ⟨a, ha⟩ : ∃ a, c.out = u * a := ⟨u⁻¹ * c.out, by group⟩
    rw [mul_assoc, ha] at h2
    rw [ha, c5] at h3
    rw [← QuotientGroup.out_eq' c, ha] at h3 ⊢
    obtain ⟨L, hL⟩ := ((mem_latticeClass_iff_isIntegralAbove h2).1 h3).1
    have h4 : IsIntegralAbove₂ X x (a⁻¹ * io X γ * a) := by rw [mul_assoc, ← pow_one (io X γ), ← c1, pow_one]; exact h2
    have h5 : IsIntegralAbove₂ X x (a⁻¹ * (io X γ ^ (M + L) * tg X a)) := by
      convert isIntegralAbove_mul (h a h4).2 (c1 _ _ _ ▸ hL) using 1
      rw [← mul_assoc _ δ', (c4.pow_left L).eq]; group
    have h6 : ∀ i n : ℕ, IsIntegralAbove₂ X x (a⁻¹ * (tg X)^[i] (io X γ ^ ((M + L) * i + n) * a)) := fun i n => by
      induction i with
      | zero => 
        rw [mul_zero, zero_add]
        exact (isLatticeLE_mk_iff (b := io X γ ^ n * a)).1 (isLatticeLE_pow_smul (g := io X γ) (c := a) ((isLatticeLE_mk_iff (b := io X γ * a)).2 (by rwa [← mul_assoc])) n)
      | succ i ih =>
        convert isIntegralAbove_mul h5 (it_tg H ih) using 1
        simp only [iterate_succ_apply', iterate_map_mul, iterate_map_pow, iterate_fixed (twist_baseChange_generalLinear γ), map_mul, map_pow, map_inv,
          twist_baseChange_generalLinear]
        group
    obtain ⟨g, g1, g2⟩ := exists_rational_points_of_lattice H.H a
    have g2 : ∀ y : G X k, (∀ i < X.n, IsIntegralAbove₂ X x (a⁻¹ * (tg X)^[i] y)) → IsIntegralAbove₂ X x ((io X g)⁻¹ * y) := fun y h => g2 y.val fun i hi => by
      rw [← (Semiconj.iterate_right (f := Units.val) (ga := tg X) (gb := MatrixTwistHom X) (fun _ => rfl) i) y]; exact h i hi
    have g3 : IsIntegralAbove₂ (one ka K) x (g⁻¹ * (γ * g)) := (it_io_iff hV).1 (by
      rw [map_mul, map_inv]
      refine g2 _ fun i _ => ?_
      rw [iterate_fixed (twist_baseChange_generalLinear _), map_mul]
      convert isIntegralAbove_mul h4 g1 using 1; group)
    refine ⟨_, g, g3, rfl, (latticeClass_eq_iff_isIntegralAbove (c3 g g3) h2).2 ⟨⟨(M + L) * X.n, ?_⟩, 0, by rw [c1, pow_zero, one_mul]; exact g1⟩⟩
    rw [c1]
    exact g2 _ fun i hi => by have := h6 i ((M + L) * (X.n - i)); rwa [← mul_add, Nat.add_sub_cancel' hi.le] at this
  · rintro _ _ ⟨a, ha, rfl, rfl⟩
    have := h (io X a) (by simpa only [map_mul, map_inv, mul_assoc] using (it_io_iff hV).2 ha)
    refine (if_pos (cy_cl_of_it_of_mem_cl H1 ha ((mem_latticeClass_iff_isIntegralAbove ha).2 ⟨⟨0, by rw [pow_zero, one_mul]; exact ha⟩, 1, ?_⟩))).trans
      (if_pos (cy_cl_of_it_of_mem_cl H (c3 a ha) ((mem_latticeClass_iff_isIntegralAbove (c3 a ha)).2 ⟨⟨N, ?_⟩, M, ?_⟩))).symm
    · rw [pow_one, twist_trivial_extension, baseChange_trivial_extension, inv_mul_cancel]; exact one_mem (IntegralMatricesOverPlace _ x k)
    · rw [c5, c1, twist_baseChange_generalLinear]; simpa only [mul_assoc] using this.1
    · rw [c5, c1, twist_baseChange_generalLinear]
      convert this.2 using 1
      rw [(c4.pow_left M).inv_right.eq]; group
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
