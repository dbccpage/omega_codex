import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.Part01

noncomputable section
namespace ProPGrothendieck.SO.M
open ProPGrothendieck.MarkedSurfaceGroups (MarkedGroupWithDouble)
open ProPGrothendieck.SO.U AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution Multiplicative Subgroup
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime]
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] {g h : ℕ} {a b : Fin g → Q}
theorem om_eq_zero_of_cup_product_eq_zero (f : IsProPSurfaceGroup p a b) {v w : Fin h → Q} (r : rel v w = 1) {l m : Q →* Multiplicative ℤ_[p]} (cl : Continuous l) (cm : Continuous m) (z : om p a b l m = 0) : om p v w l m = 0 :=
  PadicInt.ext_of_toZModPow.1 fun k => by
  let φ := PadicInt.toZModPow (p := p) k
  have lc : IsLocallyConstant φ := (IsLocallyConstant.iff_continuous _).2 (CurveFamilyReduction.continuous_padicInt_toZModPow p k)
  have : Finite (kap_Heis (p ^ k)) := Nat.finite_of_card_ne_zero (by rw [kap_t_heis_card]; have := (Fact.out : p.Prime).pos; positivity)
  have F := f.2.2 (kap_Heis (p ^ k)) (.of_card (n := k * 3) (by rw [kap_t_heis_card, pow_mul]))
  let Z {G : Type} [Group G] (s : G → ZMod (p ^ k)) (h : ∀ x y, s (x * y) = s x + s y) : G →* kap_Heis (p ^ k) := .mk' (fun x => ⟨0, 0, s x⟩) fun x y => by simp [kap_t_heis_mul, h]
  obtain ⟨T, ⟨t, ta, tb⟩, -⟩ := F (fun i => ⟨φ (l (a i)).toAdd, φ (m (a i)).toAdd, 0⟩) (fun i => ⟨φ (l (b i)).toAdd, φ (m (b i)).toAdd, 0⟩) (by
    rw [SurfaceGroupOuterActions.K.heisenberg_relator_eq, kap_t_heis_one]; congr 1; simpa [om] using congrArg φ z)
  have U (s : kap_Heis (p ^ k) → ZMod (p ^ k)) (h : ∀ x y, s (x * y) = s x + s y) (l : Q →* Multiplicative ℤ_[p]) (cl : Continuous l) (x : ∀ i, s (T (a i)) = φ (l (a i)).toAdd ∧ s (T (b i)) = φ (l (b i)).toAdd) (y) :
      s (T y) = φ (l y).toAdd := congrArg kap_Heis.c (DFunLike.congr_fun ((F _ _ ((ProSigmaSurfaceGroups.rel_comp_map ((Z s h).comp T) a b).trans (by rw [f.2.1, map_one]))).unique (y₁ := (Z s h).comp T) (y₂ := Z (fun y => φ (l y).toAdd) (by simp)) ⟨t.comp (Z s h), rfl, rfl⟩
        ⟨(lc.comp_continuous (continuous_toAdd.comp cl)).comp fun x => (⟨0, 0, x⟩ : kap_Heis _), funext fun i => congrArg _ (x i).1.symm, funext fun i => congrArg _ (x i).2.symm⟩) y)
  have R : T (rel v w) = ⟨0, 0, φ (om p v w l m)⟩ := by
    simp [ProSigmaSurfaceGroups.map_surfaceRel, SurfaceGroupOuterActions.K.heisenberg_relator_eq, om, U (·.a) (fun _ _ => rfl) l cl fun i => ⟨congrArg (·.a) (congrFun ta i), congrArg (·.a) (congrFun tb i)⟩,
      U (·.b) (fun _ _ => rfl) m cm fun i => ⟨congrArg (·.b) (congrFun ta i), congrArg (·.b) (congrFun tb i)⟩]
  rw [r, map_one] at R
  rw [map_zero]
  exact (congrArg kap_Heis.c R).symm
omit [TopologicalSpace Q] in
theorem om_swap₂ (l m : Q →* Multiplicative ℤ_[p]) : om p a b l m = -om p a b m l := by
  rw [om, om, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
variable [IsTopologicalGroup Q]
theorem conj_pow_mem_sUnion_inertia {n : ℕ} {x : Fin (n + 1) → Q} {y : Q} (m : y ∈ ⋃₀ MarkedSurfaceGroups.In x) (t : Q) (k : ℕ) : t * y ^ k * t⁻¹ ∈ ⋃₀ MarkedSurfaceGroups.In x := by
  obtain ⟨S, rfl | ⟨c, q, rfl⟩, m⟩ := m
  · exact ⟨_, .inl rfl, by rw [show y = 1 from m]; simp⟩
  refine ⟨_, .inr ⟨c, t * q, rfl⟩, ?_⟩
  exact topologicalClosure_minimal _ (t := (Cyc (t * q * x c * (t * q)⁻¹)).comap (MulAut.conj t).toMonoidHom) (zpowers_le.2 (le_topologicalClosure _ (by
    convert mem_zpowers (t * q * x c * (t * q)⁻¹) using 1; simp [mul_assoc]))) ((isClosed_topologicalClosure _).preimage (show Continuous fun y => t * y * t⁻¹ by fun_prop)) (pow_mem (show y ∈ Cyc _ from m) k)
theorem continuous_conjNormal₅ (O : Subgroup Q) [O.Normal] (t : Q) : Continuous (MulAut.conjNormal t : O → O) := Continuous.subtype_mk (show Continuous fun y : O => t * y * t⁻¹ by fun_prop) _
theorem exists_continuous_transfer [CompactSpace Q] {O O' : Subgroup Q} [O'.Normal] (le : O' ≤ O) (o : IsOpen (O' : Set Q)) (f : O' →* Multiplicative ℤ_[p]) (c : Continuous f) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (t : K → O) (T : O →* Multiplicative ℤ_[p]), Continuous T ∧ ∀ u : O', T (inclusion le u) = ∏ k, f (MulAut.conjNormal (t k).1 u) := by
  have := O'.quotient_finite_of_isOpen o
  have : O'.FiniteIndex := finiteIndex_of_finite_quotient
  let := Fintype.ofFinite (O ⧸ O'.subgroupOf O)
  have m : ∀ (u : O) (k : O ⧸ O'.subgroupOf O), (((u • k).out⁻¹ * (u * k.out) : O) : Q) ∈ O' := fun u k =>
    mem_subgroupOf.1 (QuotientGroup.eq.1 ((QuotientGroup.out_eq' _).trans (MulAction.Quotient.mk_smul_out _ u k).symm))
  let T : O →* Multiplicative ℤ_[p] := .mk' (fun u => ∏ k, f ⟨_, m u k⟩) fun u v => by
    rw [← Equiv.prod_comp (MulAction.toPerm v) fun k => f ⟨_, m u k⟩, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => (congrArg f (Subtype.ext (by simp [mul_smul, mul_assoc]))).trans (map_mul f _ _)
  have e : ∀ u : O', T (inclusion le u) = ∏ k : O ⧸ O'.subgroupOf O, f (MulAut.conjNormal (k.out⁻¹).1 u) := fun u => Finset.prod_congr rfl fun k _ => congrArg f (Subtype.ext (by
    have : inclusion le u • k = k := by rw [← MulAction.Quotient.mk_smul_out, smul_eq_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (inclusion le u)).2 (mem_subgroupOf.2 u.2), one_mul, QuotientGroup.out_eq']
    simp [this, mul_assoc]))
  clear_value T
  refine ⟨O ⧸ O'.subgroupOf O, inferInstance, ⟨((1 : O) : O ⧸ O'.subgroupOf O)⟩, fun k => k.out⁻¹, T, continuous_of_continuousAt_one T ?_, e⟩
  have i : Topology.IsOpenEmbedding (inclusion le) := .inclusion le (o.preimage continuous_subtype_val)
  rw [← map_one (inclusion le), ← i.continuousAt_iff]
  exact ((continuous_finsetProd Finset.univ fun (k : O ⧸ O'.subgroupOf O) _ => c.comp (continuous_conjNormal₅ O' (k.out⁻¹).1)).congr fun u => (e u).symm).continuousAt
end
theorem levelTransfer_ev {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I} (h : IsIntersectionPairingFamily (Y := Y) I) (y : Y.Q) : ∃ L : Y.Q →* Multiplicative ℤ_[p], Continuous L ∧ (∀ z, (L z).toAdd = I ⊤ y z) ∧
    ∀ m : Y.Q →* Multiplicative ℤ_[p], Continuous m → (m y = 1 ↔ om p Y.a Y.b L m = 0) := by
  obtain ⟨a, s, -, -, b⟩ := h ⊤ isOpen_univ
  obtain ⟨e, he⟩ := b _ _ _ (isProPSurfaceGroup_comp_equiv (p := p) (topEquiv (G := Y.Q)).symm (continuous_id.subtype_mk _) continuous_subtype_val Y.sf)
  have o := (a _).2 ⟨y, trivial, rfl⟩
  refine ⟨.mk' (fun z => ofAdd (I ⊤ y z)) fun u v => o.2.2 u trivial v trivial, o.1, fun _ => rfl, fun m c => ?_⟩
  obtain ⟨z, -, hz⟩ := (a fun y => (m y).toAdd).1 ⟨c, by simp, by simp⟩
  have := he y z
  rw [s y z, hz] at this
  rw [← toAdd_eq_zero, ← neg_eq_zero, this, Units.mul_right_eq_zero]
  rfl
variable {M : MarkedGroupWithDouble p} (l : MarkedLevel M)
theorem exists_continuous_lift_of_ker_le₂ {P : Type} [Group P] [TopologicalSpace P] (f : l.O.toSubgroup →* P) (c : Continuous f) (k : l.q.ker ≤ f.ker) : ∃ r : l.Y.Q →* P, Continuous r ∧ ∀ u, r (l.q u) = f u := by
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.toOpenSubgroup.isClosed.isCompact
  have e := l.q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv l.sur) ⟨f, k⟩
  exact ⟨_, (l.con.isClosedMap.isQuotientMap l.con l.sur).continuous_iff.2 (c.congr fun u => (e u).symm), e⟩
theorem levelQuotient_eq_one_of_mem_inertia {u : l.O.toSubgroup} (m : u.1 ∈ ⋃₀ MarkedSurfaceGroups.In M.x) : l.q u = 1 := l.ker.ge (mem_sInf.2 fun _ h => h.2.2.2 m)
theorem ker_levelQuotient_le_ker_of_inertia (T : l.O.toSubgroup →* Multiplicative ℤ_[p]) (c : Continuous T) (k : ∀ u, u.1 ∈ ⋃₀ MarkedSurfaceGroups.In M.x → T u = 1) : l.q.ker ≤ T.ker := fun u m =>
  toAdd_eq_zero.1 (PadicInt.ext_of_toZModPow.1 fun n => by
    let φ := (PadicInt.toZModPow (p := p) n).toAddMonoidHom.toMultiplicative.comp T
    have : u ∈ φ.ker := mem_sInf.1 (l.ker.le m) _ ⟨inferInstance, (isOpen_discrete {0}).preimage ((CurveFamilyReduction.continuous_padicInt_toZModPow p n).comp (continuous_toAdd.comp c)), fun q a d =>
      (Nat.prime_dvd_prime_iff_eq a Fact.out).1 (a.dvd_of_dvd_pow (n := n) (d.trans (by rw [index_ker]; simpa using card_subgroup_dvd_card φ.range))),
      fun v o => show φ v = 1 by rw [MonoidHom.comp_apply, k v o, map_one]⟩
    rw [map_zero]
    exact this)
theorem exists_continuous_map_levelQuotient (l' : MarkedLevel M) (f : l'.O.toSubgroup →* l.O.toSubgroup) (c : Continuous f) (k : ∀ u, u.1 ∈ ⋃₀ MarkedSurfaceGroups.In M.x → (f u).1 ∈ ⋃₀ MarkedSurfaceGroups.In M.x) : ∃ r : l'.Y.Q →* l.Y.Q, Continuous r ∧ ∀ u, r (l'.q u) = l.q (f u) :=
  exists_continuous_lift_of_ker_le₂ l' (l.q.comp f) (l.con.comp c) fun u m => by
    have := klA (J := Subtype.val ⁻¹' ⋃₀ MarkedSurfaceGroups.In M.x) f c k (l'.ker.le m)
    rw [← l.ker] at this
    exact this
theorem exists_transfer_on_levelQuotient (l' : MarkedLevel M) [l'.O.toSubgroup.Normal] (le : l'.O.toSubgroup ≤ l.O.toSubgroup) (L' : l'.Y.Q →* Multiplicative ℤ_[p]) (c' : Continuous L') : ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (t : K → l.O.toSubgroup)
    (μ : l.Y.Q →* Multiplicative ℤ_[p]), Continuous μ ∧ ∀ u, μ (l.q (inclusion le u)) = ∏ k, L' (l'.q (MulAut.conjNormal (t k).1 u)) := by
  obtain ⟨K, _, _, t, T, cT, hT⟩ := exists_continuous_transfer le l'.O.isOpen (L'.comp l'.q) (c'.comp l'.con)
  have := l'.O.toSubgroup.quotient_finite_of_isOpen l'.O.isOpen
  obtain ⟨μ, cμ, hμ⟩ := exists_continuous_lift_of_ker_le₂ l T cT (ker_levelQuotient_le_ker_of_inertia l T cT fun u m => by
    have q := (hT ⟨_, l'.O.toSubgroup.pow_index_mem u.1⟩).trans (Finset.prod_eq_one fun j _ =>
      (congrArg L' (levelQuotient_eq_one_of_mem_inertia l' (by rw [MulAut.conjNormal_apply]; exact conj_pow_mem_sUnion_inertia m _ _))).trans (map_one _))
    rw [show inclusion le ⟨_, l'.O.toSubgroup.pow_index_mem u.1⟩ = u ^ l'.O.toSubgroup.index from Subtype.ext (coe_pow _ u _).symm, map_pow, ← toAdd_eq_zero, toAdd_pow, nsmul_eq_mul] at q
    exact toAdd_eq_zero.1 ((mul_eq_zero.1 q).resolve_left (Nat.cast_ne_zero.2 index_ne_zero_of_finite)))
  exact ⟨K, _, ‹_›, t, μ, cμ, fun u => (hμ _).trans (hT u)⟩
theorem levelProjectionFormula_of_hypothesis (hx : MarkExponentIsMultiplier) : LevelProjectionFormula := by
  intro p _ M l l' le y hy z hz H u₀ v₀ eu ev
  replace le : l'.O.toSubgroup ≤ l.O.toSubgroup := le
  obtain rfl : u₀ = inclusion le ⟨y, hy⟩ := Subtype.ext eu
  obtain rfl : v₀ = inclusion le ⟨z, hz⟩ := Subtype.ext ev
  have nm : l'.O.toSubgroup.Normal := l'.O.isNormal'
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily C.intersection_numbers_exist l.Y
  obtain ⟨I', hI'⟩ := exists_isIntersectionPairingFamily C.intersection_numbers_exist l'.Y
  obtain ⟨L', c', e', k'⟩ := levelTransfer_ev hI' (l'.q ⟨y, hy⟩)
  obtain ⟨L, c, e, k⟩ := levelTransfer_ev hI (l.q (inclusion le ⟨z, hz⟩))
  obtain ⟨ρ, cρ, hρ⟩ := exists_continuous_map_levelQuotient l l' (inclusion le) (continuous_subtype_val.subtype_mk _) fun _ o => o
  replace cρ : Continuous (L.comp ρ) := c.comp cρ
  choose κ cκ hκ using fun t : M.Q => exists_continuous_map_levelQuotient l' l' (MulAut.conjNormal (H := l'.O.toSubgroup) t).toMonoidHom (continuous_conjNormal₅ _ t) fun v o => show t * v.1 * t⁻¹ ∈ ⋃₀ MarkedSurfaceGroups.In M.x by simpa only [pow_one] using conj_pow_mem_sUnion_inertia o t 1
  replace hκ : ∀ t u, κ t (l'.q u) = l'.q (MulAut.conjNormal t u) := hκ
  obtain ⟨K, _, _, t, μ, cμ, hμ⟩ := exists_transfer_on_levelQuotient l l' le L' c'
  have z1 : μ (l.q (inclusion le ⟨z, hz⟩)) = 1 := (hμ _).trans (Finset.prod_eq_one fun j _ => by
    rw [← toAdd_eq_zero, e', ← pairing_zero_iff hI' isOpen_univ]; exact H _ (t j).2 _ _ rfl rfl)
  have z0 : om p (ρ ∘ l'.Y.a) (ρ ∘ l'.Y.b) L μ = 0 := om_eq_zero_of_cup_product_eq_zero l.Y.sf ((ProSigmaSurfaceGroups.rel_comp_map ρ l'.Y.a l'.Y.b).trans (by rw [l'.Y.sf.2.1, map_one])) c cμ ((k μ cμ).1 z1)
  have s1 : ∀ w, (μ (ρ w)).toAdd = ∑ j, (L' (κ (t j) w)).toAdd := l'.sur.forall.2 fun u => by simp only [hρ, hμ, hκ, toAdd_prod]
  have s2 : ∀ j w, L (ρ (κ (t j) w)) = L (ρ w) := fun j => l'.sur.forall.2 fun u => by
    rw [hκ, hρ, hρ, show inclusion le (MulAut.conjNormal (t j).1 u) = t j * inclusion le u * (t j)⁻¹ from rfl]; simp
  have s3 : ∀ j, om p (κ (t j) ∘ l'.Y.a) (κ (t j) ∘ l'.Y.b) (L.comp ρ) L' = om p l'.Y.a l'.Y.b (L.comp ρ) L' := fun j =>
    (hx p M l' (MulAut.conj (t j).1) 1 (fun _ => (t j).1) _ ⟨show Continuous fun y => (t j).1 * y * (t j).1⁻¹ by fun_prop, fun i => by rw [Units.val_one, (M.lop i).2]; rfl⟩
      (fun y => ⟨fun o => show y ∈ l'.O.toOpenSubgroup by simpa [mul_assoc] using nm.conj_mem' _ o (t j).1, fun o => nm.conj_mem _ o _⟩) (fun u v o => by rw [hκ]; exact congrArg _ (Subtype.ext o)) _ _ cρ c').trans (by simp)
  have s4 : (Fintype.card K : ℤ_[p]) * om p l'.Y.a l'.Y.b (L.comp ρ) L' = 0 := by
    rw [← z0, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_congr rfl fun j _ => s3 j]
    simp only [om, Function.comp_apply, MonoidHom.comp_apply, s1, s2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_comm
  have s5 := (k' _ cρ).2 (by rw [om_swap₂, (mul_eq_zero.1 s4).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero), neg_zero])
  rw [pairing_zero_iff hI isOpen_univ, (hI ⊤ isOpen_univ).2.1, ← e, neg_eq_zero, toAdd_eq_zero]
  exact (congrArg L (hρ ⟨_, hy⟩)).symm.trans s5
end ProPGrothendieck.SO.M
