import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FoxMatrixStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.AbelianCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.QuotientExtensionGroup

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
theorem proP_of_isOpen_subgroup₅ {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (hP : ProP p Q) {O : Subgroup Q} (o : IsOpen (O : Set Q)) : ProP p O := fun N a _ => by
  obtain ⟨e, he⟩ := exists_index_openSubgroup_eq_pow_of_proP Fact.out hP ⟨N.map O.subtype, o.isOpenMap_subtype_val _ a⟩
  exact ((Nat.dvd_prime_pow Fact.out).1 (he ▸ N.dvd_index_map (f := O.subtype) (by simp))).imp fun _ => And.right
theorem map_eq_one_of_mem_closure_commutator {V M : Type} [Group V] [TopologicalSpace V] [CommMonoid M] [TopologicalSpace M] [T2Space M] (f : V →* M) (c : Continuous f) {y : V} (h : y ∈ closure (commutator V : Set V)) : f y = 1 :=
  closure_minimal (t := {y | f y = 1}) (fun _ h => congrArg Units.val (MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker f.toHomUnits h))) (isClosed_eq c continuous_const) h
theorem exists_extension_of_continuous_additive₂ {Q A : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [AddGroup A] [TopologicalSpace A] {O : Subgroup Q} (o : IsOpen (O : Set Q)) {f : O → A} (c : Continuous f)
    (a : ∀ u v, f (u * v) = f u + f v) : ∃ l : Q → A, IsZeroExtendedHom O l ∧ ∀ y : O, l y = f y := by
  classical
  refine ⟨fun y => if h : y ∈ O then f ⟨y, h⟩ else 0, ⟨continuous_iff_continuousAt.2 fun y => ?_, fun x h => dif_neg h, fun x h y h' => ?_⟩, fun y => dif_pos y.2⟩
  · by_cases h : y ∈ O
    · exact ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 (c.congr fun z => by simp)) (o.mem_nhds h)
    · exact ContinuousOn.continuousAt (continuousOn_const.congr fun z hz => dif_neg hz) ((O.isClosed_of_isOpen o).isOpen_compl.mem_nhds h)
  · simp only [dif_pos h, dif_pos h', dif_pos (mul_mem h h')]
    exact a ⟨x, h⟩ ⟨y, h'⟩
theorem mvPowerSeries_coeff_single_one_mul {I R : Type} [CommRing R] (i : I) (a b : MvPowerSeries I R) : coeff (.single i 1) (a * b) = constantCoeff a * coeff (.single i 1) b + coeff (.single i 1) a * constantCoeff b := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp
def symplecticRow {R : Type} [CommRing R] {h : ℕ} (ξ : Fin h ⊕ Fin h → R) : Fin h ⊕ Fin h → R := Sum.elim (fun i => -ξ (.inr i)) fun i => ξ (.inl i)
theorem mu_eq_symplecticRow_dotProduct {R : Type} [CommRing R] {h : ℕ} (ξ w : Fin h ⊕ Fin h → R) : mu ξ w = symplecticRow ξ ⬝ᵥ w := by
  simp [mu, symplecticRow, dotProduct, Fintype.sum_sum_type, sub_eq_neg_add, Finset.sum_add_distrib]
theorem exists_eq_smul_symplecticRow {R : Type} [CommRing R] [IsDomain R] {h : ℕ} (o : Fin h) (r : Fin h ⊕ Fin h → MvPowerSeries (Fin h ⊕ Fin h) R) (hr : ∀ w, mu X w = 0 → r ⬝ᵥ w = 0) : ∃ m : MvPowerSeries (Fin h ⊕ Fin h) R, r = m • symplecticRow X := by
  classical
  have k : ∀ i j, r i * symplecticRow X j = r j * symplecticRow X i := fun i j => by
    have := hr (Pi.single i (symplecticRow X j) - Pi.single j (symplecticRow X i)) (by rw [mu_eq_symplecticRow_dotProduct, dotProduct_sub, dotProduct_single, dotProduct_single, mul_comm, sub_self])
    rwa [dotProduct_sub, dotProduct_single, dotProduct_single, sub_eq_zero] at this
  have d : X (.inl o) ∣ r (.inr o) * X (.inr o) := ⟨-r (.inl o), by
    have : r (.inl o) * X (.inl o) = r (.inr o) * -X (.inr o) := k (.inl o) (.inr o)
    linear_combination this⟩
  obtain ⟨m, hm⟩ : X (.inl o) ∣ r (.inr o) := X_dvd_iff.2 fun n hn => by
    have := X_dvd_iff.1 d (n + .single (.inr o) 1) (by simp [hn])
    rwa [X_def, coeff_add_mul_monomial, mul_one] at this
  have n : (X (.inl o) : MvPowerSeries (Fin h ⊕ Fin h) R) ≠ 0 := fun e => by simpa using congrArg (coeff (.single (.inl o) 1)) e
  refine ⟨m, funext fun j => mul_right_cancel₀ n ((k j (.inr o)).trans ?_)⟩
  rw [hm, Pi.smul_apply, smul_eq_mul]; ring
theorem comp_mem_continuousTwistedCocycles₂ {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] {ψ : V →* R} {k : V → V} (c : Continuous k) (m : ∀ u v, k (u * v) = k u * k v)
    (e : ∀ y, ψ (k y) = ψ y) {z} (hz : z ∈ ContinuousTwistedCocycles ψ) : z ∘ k ∈ ContinuousTwistedCocycles ψ :=
  (Submodule.span_le (p := (ContinuousTwistedCocycles ψ).comap (LinearMap.funLeft R R k))).2 (by
    rintro z ⟨a, b⟩
    exact Submodule.subset_span ⟨a.comp c, fun u v => show z (k (u * v)) = z (k u) + ψ u * z (k v) by rw [m, b, e]⟩) (show z ∈ Submodule.span R {c | Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v} from hz)
theorem surfaceFoxMatrixProducts_of (fx : FX) : SurfaceFoxMatrixProducts := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf hi hG O h x χ hO hx
  obtain ⟨f1, f2, -⟩ := fx p Q g a b G hp pp sf hi hG O h x χ hO hx
  obtain ⟨o, s, cχ, hχ⟩ := hx
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  obtain ⟨L, L1, -, L3, -, L5⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p O h _ _ (proP_of_isOpen_subgroup₅ pp o) s
  rw [Sum.elim_comp_inl_inr] at L1 L3
  have c0 : ∀ y, constantCoeff (χ y) = 1 := fun y => by
    obtain ⟨α, -, e⟩ := f1 y
    simpa [sub_eq_zero, eq_comm (a := (0 : ℤ_[p]))] using congrArg constantCoeff e
  have a1 : ∀ y : O, (∀ i, (L i y).toAdd = 0) → y ∈ closure (commutator O : Set O) := fun y hy =>
    L5 (commutator O).topologicalClosure (Subgroup.isClosed_topologicalClosure _) (fun u v => Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator trivial trivial)) y (.inl hy)
  have a2 : ∀ y : O, χ y = 1 → y ∈ closure (commutator O : Set O) := fun y hy => a1 y fun i => by
    classical
    have := L3 (.mk' (fun y => .ofAdd (coeff (.single i 1) (χ y))) fun u v => by rw [map_mul, mvPowerSeries_coeff_single_one_mul, c0, c0, one_mul, mul_one, add_comm, ofAdd_add])
      (continuous_ofAdd.comp ((WithPiTopology.continuous_coeff _ _).comp cχ)) y
    simpa [hy, hχ, coeff_one, coeff_index_single_X] using this.symm
  have a3 : ∀ y : O, χ y = 1 ↔ ∀ l : O →* Multiplicative ℤ_[p], Continuous l → l y = 1 := fun y =>
    ⟨fun e l c => map_eq_one_of_mem_closure_commutator l c (a2 y e), fun e => map_eq_one_of_mem_closure_commutator χ cχ (a1 y fun i => e _ (L1 i).1)⟩
  refine ⟨s.1, fun y => ⟨⟨a2 y, map_eq_one_of_mem_closure_commutator χ cχ⟩, a3 y, fun e l c => ?_, fun e => (a3 y).2 fun l c => ?_⟩, ?_⟩
  · have : T2Space (Multiplicative ℂ_[p]) := inferInstanceAs (T2Space ℂ_[p])
    exact map_eq_one_of_mem_closure_commutator (M := Multiplicative ℂ_[p]) (.mk' (fun y : O => .ofAdd (l y)) fun u v => c.2.2 _ u.2 _ v.2) (c.1.comp continuous_subtype_val) (a2 y e)
  · obtain ⟨m, m1, m2⟩ := exists_extension_of_continuous_additive₂ o (f := fun y => zC p (l y).toAdd) (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp (continuous_toAdd.comp c)) fun u v => by simp
    have := (m2 y).symm.trans (e m m1)
    exact PadicInt.coe_eq_zero.1 ((map_eq_zero (algebraMap ℚ_[p] ℂ_[p])).1 this)
  rintro k ⟨⟨_, ⟨c, hc, rfl⟩, k1⟩, k2⟩ k' ⟨⟨_, ⟨c', hc', rfl⟩, k1'⟩, k2'⟩
  refine ⟨⟨⟨_, ⟨c * c', mul_mem hc hc', rfl⟩, fun y => by rw [Function.comp_apply, k1, k1']; rfl⟩, fun l cl y => by rw [Function.comp_apply, k2 l cl, k2' l cl]⟩, ?_⟩
  rintro J - - J' - - J'' - - ⟨j, -⟩ ⟨j', -⟩ ⟨j'', -⟩
  have ck : Continuous k := continuous_induced_rng.2 (((hG c hc).1.comp continuous_subtype_val).congr fun y => (k1 y).symm)
  have mk : ∀ u v, k (u * v) = k u * k v := fun u v => Subtype.ext (by simp [k1])
  have ek : ∀ y, χ (k y) = χ y := fun y => by
    rw [← inv_mul_cancel_right (k y) y, map_mul, (a3 _).2 fun l cl => by simp [k2 l cl], one_mul]
  have F : ∀ {y α}, IsSurfaceFoxVector x χ y α → ∀ z ∈ ContinuousTwistedCocycles χ, z y = α ⬝ᵥ (z ∘ x) := fun H => H _ (.id _) continuous_id
  refine ⟨funext fun i => ?_, fun R _ ev w hw => funext fun i => ?_⟩
  · have := F (j i) (fun y => χ y - 1) (Submodule.subset_span ⟨cχ.sub continuous_const, fun u v => by simp only [map_mul]; ring⟩)
    simp only [ek, hχ, Function.comp_def, add_sub_cancel_left] at this
    exact this.symm
  · obtain ⟨m, hm⟩ := exists_eq_smul_symplecticRow ⟨0, by have := s.1; omega⟩ (J'' i - (J' * J) i) fun v hv => by
      obtain ⟨z, hz, rfl⟩ := (f2 _ (.id _) continuous_id v).1 hv
      have e : J *ᵥ (z ∘ x) = (z ∘ k) ∘ x := funext fun n => (F (j n) z hz).symm
      rw [sub_dotProduct, ← F (j'' i) z hz, sub_eq_zero]
      exact (F (j' i) _ (comp_mem_continuousTwistedCocycles₂ ck mk ek hz)).trans (by rw [← e]; exact congrFun (mulVec_mulVec _ J' J) i)
    have e : ev ∘ J'' i - ev ∘ (J' * J) i = ev m • symplecticRow (ev ∘ X) := funext fun n => by
      have := congrArg ev (congrFun hm n)
      cases n <;> simpa [symplecticRow] using this
    rw [mulVec_mulVec, ← Matrix.map_mul, ← sub_eq_zero]
    refine (sub_dotProduct _ _ _).symm.trans ((congrArg (· ⬝ᵥ w) e).trans ?_)
    simp only [smul_dotProduct, ← mu_eq_symplecticRow_dotProduct, hw, smul_zero]
end ProPGrothendieck.IR
