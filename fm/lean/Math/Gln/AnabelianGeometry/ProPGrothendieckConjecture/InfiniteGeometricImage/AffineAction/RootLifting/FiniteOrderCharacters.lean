import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootLifting.Eigenvalues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.DerivedGroup.SquareZeroAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.InverseCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Polynomial Matrix Multiplicative Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SO.U (proP_surfaceGroup₂ u_as)
variable {p : ℕ} [Fact p.Prime]
section
variable {V : Type} [Group V] [TopologicalSpace V] {θ : V →* ℂ_[p]} {κ : V → V}

theorem finite_cocycles_and_finrank_le_card {I : Type} [Fintype I] {x : I → V} (inj : ∀ c ∈ ContinuousTwistedCocycles θ, c ∘ x = 0 → c = 0) : Module.Finite ℂ_[p] (ContinuousTwistedCocycles θ) ∧ Module.finrank ℂ_[p] (IR.TwistedFirstCohomology θ) ≤ Fintype.card I := by
  have he : Function.Injective (LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ (ContinuousTwistedCocycles θ).subtype) := (injective_iff_map_eq_zero _).2 fun c z => Subtype.ext (inj c c.2 z)
  have := Module.Finite.of_injective _ he
  exact ⟨this, (Submodule.finrank_quotient_le _).trans ((LinearMap.finrank_le_finrank_of_injective he).trans (by simp))⟩

theorem not_eigenvalue_iff_le_sup_map [Module.Finite ℂ_[p] (ContinuousTwistedCocycles θ)] (hZ : ∀ c ∈ ContinuousTwistedCocycles θ, c ∘ κ ∈ ContinuousTwistedCocycles θ) (kθ : ∀ u, θ (κ u) = θ u) (t : ℂ_[p]) :
    ¬ isCohomologyEigenvalue θ κ t ↔ ContinuousTwistedCocycles θ ≤ TwistedCoboundaries θ ⊔ (ContinuousTwistedCocycles θ).map (LinearMap.funLeft ℂ_[p] ℂ_[p] κ - t • 1) := by
  have e : ∀ c : V → ℂ_[p], (LinearMap.funLeft ℂ_[p] ℂ_[p] κ - t • 1) c = fun u => c (κ u) - t * c u := fun c => funext fun u => by simp [LinearMap.funLeft_apply]
  rw [← quotient_injective_iff_le_sup_map (ContinuousTwistedCocycles θ) (TwistedCoboundaries θ) _ (fun c m => by rw [e]; exact sub_mem (hZ c m) (Submodule.smul_mem _ t m))
    (fun c m => by rw [e]; exact sub_mem (show c ∘ κ ∈ TwistedCoboundaries θ from (comp_eq_of_mem_Bc kθ m).symm ▸ m) (Submodule.smul_mem _ t m))]
  constructor
  · intro H c m h
    by_contra n
    exact H ⟨c, m, n, by rw [e] at h; exact h⟩
  · rintro H ⟨c, m, n, h⟩
    exact n (H c m (by rw [e]; exact h))

theorem induced_operator_iterate {A : Module.End ℂ_[p] (IR.TwistedFirstCohomology θ)} (on : IsActionOnCohomology θ κ A) (m : ℕ) : IsActionOnCohomology θ (κ^[m]) (A ^ m) := by
  induction m with
  | zero => exact fun c => ⟨c, rfl, rfl⟩
  | succ m i =>
    intro c
    obtain ⟨d, d1, d2⟩ := on c
    obtain ⟨e, e1, e2⟩ := i d
    exact ⟨e, by rw [e1, d1, Function.iterate_succ']; rfl, by rw [pow_succ, Module.End.mul_apply, d2, e2]⟩

theorem exists_eigenvalue_pow_eq_of_iterate [Module.Finite ℂ_[p] (IR.TwistedFirstCohomology θ)] {A : Module.End ℂ_[p] (IR.TwistedFirstCohomology θ)} (on : IsActionOnCohomology θ κ A) {m : ℕ} (m0 : 0 < m) {t : ℂ_[p]} (ev : isCohomologyEigenvalue θ (κ^[m]) t) : ∃ a, A.HasEigenvalue a ∧ a ^ m = t := by
  have := Module.End.hasEigenvalue_iff_mem_spectrum.1 ((isCohomologyEigenvalue_iff_hasEigenvalue (induced_operator_iterate on m)).1 ev)
  rw [spectrum.map_pow_of_pos A m0] at this
  obtain ⟨a, ha, rfl⟩ := this
  exact ⟨a, Module.End.hasEigenvalue_iff_mem_spectrum.2 ha, rfl⟩

theorem isCohomologyEigenvalue_iterate_pow {A : Module.End ℂ_[p] (IR.TwistedFirstCohomology θ)} (on : IsActionOnCohomology θ κ A) (m : ℕ) {a : ℂ_[p]} (ev : A.HasEigenvalue a) : isCohomologyEigenvalue θ (κ^[m]) (a ^ m) := by
  obtain ⟨v, hv⟩ := ev.exists_hasEigenvector
  exact (isCohomologyEigenvalue_iff_hasEigenvalue (induced_operator_iterate on m)).2 (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (hv.pow_apply m), hv.2⟩)

theorem hasEigenvalue_iff_of_det_eq_prod [Module.Finite ℂ_[p] (IR.TwistedFirstCohomology θ)] {A : Module.End ℂ_[p] (IR.TwistedFirstCohomology θ)} {r : ℕ} {z : Fin r → ℂ_[p]} (H : ∀ a : ℂ_[p], LinearMap.det (a • 1 - A) = ∏ i, (a - z i)) (a : ℂ_[p]) :
    A.HasEigenvalue a ↔ ∃ i, a = z i := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, IsRoot.def, LinearMap.eval_charpoly]
  change LinearMap.det (a • 1 - A) = 0 ↔ _
  rw [H, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]
end
section
variable {Q : Type} [Group Q] [TopologicalSpace Q]

theorem mem_coboundaries_of_restrict_mem {U' U : Subgroup Q} (le : U' ≤ U) {ψ : U →* ℂ_[p]} {c : U → ℂ_[p]} (cz : c ∈ ContinuousTwistedCocycles ψ) {v : U'} (nv : ∀ u : U, (u * Subgroup.inclusion le v * u⁻¹).1 ∈ U') (ψv : ψ (Subgroup.inclusion le v) ≠ 1)
    (m : c ∘ Subgroup.inclusion le ∈ TwistedCoboundaries (ψ.comp (Subgroup.inclusion le))) : c ∈ TwistedCoboundaries ψ := by
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 m
  have b := (mem_Zc_iff_continuous_cocycle.1 cz).2
  obtain ⟨d, hd⟩ : ∃ d : U → ℂ_[p], d = fun u => c u - s * (ψ u - 1) := ⟨_, rfl⟩
  have bd : ∀ u w, d (u * w) = d u + ψ u * d w := fun u w => by simp only [hd, b, map_mul]; ring
  have d0 : ∀ y : U', d (Subgroup.inclusion le y) = 0 := fun y => by
    have := congrFun hs y
    simp only [Pi.smul_apply, smul_eq_mul, MonoidHom.comp_apply, Function.comp_apply] at this
    rw [hd]
    linear_combination (-1 : ℂ_[p]) * this
  refine Submodule.mem_span_singleton.2 ⟨s, funext fun u => ?_⟩
  have ψc : ψ (u * Subgroup.inclusion le v * u⁻¹) = ψ (Subgroup.inclusion le v) := by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have dc : d (u * Subgroup.inclusion le v * u⁻¹) = 0 := d0 ⟨_, nv u⟩
  have e1 := bd u (Subgroup.inclusion le v)
  have e2 := bd (u * Subgroup.inclusion le v * u⁻¹) u
  rw [d0, mul_zero, add_zero] at e1
  rw [inv_mul_cancel_right, dc, ψc, zero_add] at e2
  have z : d u = 0 := by
    have : (ψ (Subgroup.inclusion le v) - 1) * d u = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ψv)
  rw [hd] at z
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination (-1 : ℂ_[p]) * z

variable [IsTopologicalGroup Q] [CompactSpace Q]
theorem exists_twist_isCohomologyEigenvalue {O U : Subgroup Q} (h : IsOpenAbelianQuotient O U) {ψ : Pt p U} (cψ : Continuous ψ) {κ : U → U} {κ' : O → O}
    (cm : ∀ y, Subgroup.inclusion h.2.1 (κ' y) = κ (Subgroup.inclusion h.2.1 y)) (cκ : Continuous κ) (mκ : ∀ u v, κ (u * v) = κ u * κ v) (cκ' : Continuous κ') (mκ' : ∀ u v, κ' (u * v) = κ' u * κ' v)
    (kψ : ∀ u, ψ (κ u) = ψ u) (kζ : ∀ (ζ : charactersTrivialOnSubgroup p h.2.1) u, ζ.1 (κ u) = ζ.1 u) (fU : ∀ ζ : charactersTrivialOnSubgroup p h.2.1, Module.Finite ℂ_[p] (ContinuousTwistedCocycles (ψ * ζ.1))) (fO : Module.Finite ℂ_[p] (ContinuousTwistedCocycles (ψ.comp (Subgroup.inclusion h.2.1))))
    {t : ℂ_[p]} (ev : isCohomologyEigenvalue (ψ.comp (Subgroup.inclusion h.2.1)) κ' t) : ∃ ζ : charactersTrivialOnSubgroup p h.2.1, isCohomologyEigenvalue (ψ * ζ.1) κ t := by
  by_contra! H
  have o : Continuous (Subgroup.inclusion h.2.1) := continuous_inclusion h.2.1
  have k' : ∀ y, (ψ.comp (Subgroup.inclusion h.2.1)) (κ' y) = (ψ.comp (Subgroup.inclusion h.2.1)) y := fun y => by simp only [MonoidHom.comp_apply, cm, kψ]
  refine (not_eigenvalue_iff_le_sup_map (fun c m => comp_mem_continuousTwistedCocycles₂ cκ' mκ' k' m) k' t).2 ?_ ev
  refine (coboundaries_sup_up_cocycles_eq h cψ).ge.trans (sup_le le_sup_left (iSup₂_le fun ζ z => ?_))
  rintro _ ⟨c, m, rfl⟩
  have kz : ∀ u, (ψ * ζ) (κ u) = (ψ * ζ) u := fun u => by
    change ψ (κ u) * ζ (κ u) = ψ u * ζ u
    rw [kψ, show ζ (κ u) = ζ u from kζ ⟨ζ, z⟩ u]
  have := fU ⟨ζ, z⟩
  obtain ⟨b, hb, _, ⟨e, he, rfl⟩, s⟩ := Submodule.mem_sup.1 ((not_eigenvalue_iff_le_sup_map (fun c m => comp_mem_continuousTwistedCocycles₂ cκ mκ kz m) kz t).1 (H ⟨ζ, z⟩) m)
  rw [← s, map_add]
  refine Submodule.add_mem_sup ?_ ⟨e ∘ Subgroup.inclusion h.2.1, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hb
    refine Submodule.mem_span_singleton.2 ⟨a, funext fun y => ?_⟩
    have z1 : ζ (Subgroup.inclusion h.2.1 y) = 1 := DFunLike.congr_fun z y
    simp [LinearMap.funLeft_apply, z1]
  · have := comp_mem_zc_comp o he
    rwa [mul_trivialOn_comp_inclusion h ψ ⟨ζ, z⟩] at this
  · funext y
    simp [LinearMap.funLeft_apply, cm]
end
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U B : Subgroup Y.Q}

theorem exists_generators_cocycle_values {W : Subgroup Y.Q} (o : IsOpen (W : Set Y.Q)) : ∃ (h : ℕ) (x : Fin h ⊕ Fin h → W), 0 < h ∧ CompactSpace W ∧ (∀ D : Subgroup W, IsClosed (D : Set W) → (∀ i, x i ∈ D) → ∀ y, y ∈ D) ∧
    ∀ θ : W →* ℂ_[p], Continuous θ → (∀ w, symplecticRow (θ ∘ x - 1) ⬝ᵥ w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles θ, c ∘ x = w) ∧ ∀ c ∈ ContinuousTwistedCocycles θ, c ∘ x = 0 → c = 0 := by
  obtain ⟨h, x, χ, u⟩ := u_as universalStatement_holds Y W o
  have ub := ub_of_uv proP_surfaceGroup₂ u
  have := ub.1
  obtain ⟨-, z2, z3⟩ := u_as sectionsFoxVectorsFibres_holds Y W h x χ W u (fv_holds₂ ub) (uc p W) ⟨id, 1, continuous_id, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩
  refine ⟨h, x, by have := u.2.1.1; omega, ub.1, fun D c m y => mem_closed_subgroup_of_generators_mem₄ ub D c m y, fun θ cθ => ⟨fun w => ?_, fun c hc e => funext fun y => ?_⟩⟩
  · rw [← mu_eq_symplecticRow_dotProduct]
    exact (z3 ⟨θ, cθ⟩ θ rfl).2.2 w
  · obtain ⟨α, -, hα⟩ := z2 y
    rw [hα ⟨θ, cθ⟩ c hc]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun e i)

theorem exists_finite_order_character_far_from_one (st : SO.U.IsSaturatedLatticePreimage U B) (o : IsOpen (U : Set Y.Q)) (S : Finset U) (hS : ∀ y ∈ S, y.1 ∉ B) {τ : ℝ} (τ1 : τ < 1) :
    ∃ ψ : U →* ℂ_[p], Continuous ψ ∧ (∃ n, ∀ u, ψ u ^ p ^ n = 1) ∧ B.subgroupOf U ≤ ψ.ker ∧ ∀ y ∈ S, τ < ‖ψ y - 1‖ := by
  classical
  obtain ⟨h, x, χ, u⟩ := u_as universalStatement_holds Y U o
  obtain ⟨n, π, cπ, -, kπ⟩ := SO.F.t0_pi st u
  obtain ⟨l, cl, hl⟩ := exists_padicInt_hom_ne_one_on_finset (p := p) (S.image π) (Finset.forall_mem_image.2 fun y m z => hS y m (kπ.ge (show π y = 1 from funext fun i => z (Pi.evalMonoidHom _ i) (continuous_apply i))))
  obtain ⟨J, hJ⟩ := root_of_unity_high_order_far_from_one (p := p) τ1
  obtain ⟨N, hN⟩ := ((eventually_all_finset S).2 fun y m => eventually_dvd_prime_pow_padicInt (a := (l (π y)).toAdd) (hl _ (Finset.mem_image_of_mem _ m))).exists
  obtain ⟨E, e1, -, e2⟩ := exists_padicInt_character_isPrimitiveRoot (p := p) (N + J + 1)
  have pw : ∀ (a : Multiplicative ℤ_[p]) (k : ℕ), E a ^ p ^ k = 1 ↔ (p : ℤ_[p]) ^ (N + J + 1) ∣ p ^ k * a.toAdd := fun a k => by
    rw [← map_pow, e2, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]
  refine ⟨E.comp (l.comp π), e1.continuous.comp (cl.comp cπ), ⟨N + J + 1, fun u => (pw _ _).2 (Dvd.intro _ rfl)⟩, fun y m => ?_, fun y m => hJ _ ⟨N + J + 1, (pw _ _).2 (Dvd.intro _ rfl)⟩ fun z => ?_⟩
  · change E (l (π y)) = 1
    rw [show π y = 1 from kπ.le m, map_one, map_one]
  · obtain ⟨w, hw⟩ := hN y m
    replace z : E (l (π y)) ^ p ^ J = 1 := z
    have := ((pw _ _).1 z).mul_right w
    rw [mul_assoc, ← hw, ← pow_add] at this
    exact absurd ((pow_dvd_pow_iff PadicInt.prime_p.ne_zero PadicInt.prime_p.not_isUnit).1 this) (by omega)

theorem mem_of_pow_mem_of_St (st : SO.U.IsSaturatedLatticePreimage U B) {y : Y.Q} (hy : y ∈ U) {n : ℕ} (n0 : n ≠ 0) (m : y ^ n ∈ B) : y ∈ B :=
  (st y).2 ⟨hy, fun l hl lb => by
    have : ∀ k : ℕ, l (y ^ k) = k * l y := fun k => by
      induction k with
      | zero => simpa using hl.2.2 1 U.one_mem 1 U.one_mem
      | succ k i =>
        rw [pow_succ, hl.2.2 _ (U.pow_mem hy k) _ hy, i]
        push_cast
        ring
    exact (mul_eq_zero.1 ((this n).symm.trans (lb _ m))).resolve_left (Nat.cast_ne_zero.2 n0)⟩

theorem exists_pow_trivial_mod_characteristic {N : Subgroup Y.Q} (cr : IsOpenCharacteristicSubgroup N) {k : MulAut Y.Q} (ck : Continuous k) : ∃ m : ℕ, 0 < m ∧ ∀ y, (k ^ m) y * y⁻¹ ∈ N := by
  have nn : N.Normal := ⟨fun y m q => cr.2 (MulAut.conj q) (show Continuous fun y => q * y * q⁻¹ by fun_prop) y m⟩
  have := N.quotient_finite_of_isOpen cr.1
  have ck' : Continuous ⇑(k⁻¹ : MulAut Y.Q) := ck.continuous_symm_of_equiv_compact_to_t2 (f := k.toEquiv)
  have hN : N.map (k : Y.Q ≃* Y.Q).toMonoidHom = N := le_antisymm (by rintro _ ⟨y, m, rfl⟩; exact cr.2 k ck y m) fun y m => ⟨k⁻¹ y, cr.2 k⁻¹ ck' y m, by simp⟩
  let φ : MulAut (Y.Q ⧸ N) := QuotientGroup.congr N N k hN
  have : Finite (MulAut (Y.Q ⧸ N)) := Finite.of_injective (fun e : MulAut (Y.Q ⧸ N) => (e : Y.Q ⧸ N → Y.Q ⧸ N)) DFunLike.coe_injective
  refine ⟨orderOf φ, orderOf_pos φ, fun y => ?_⟩
  have a : ∀ (m : ℕ) (y : Y.Q), (φ ^ m) (y : Y.Q ⧸ N) = ((k ^ m) y : Y.Q) := fun m => by
    induction m with
    | zero => exact fun y => rfl
    | succ m i =>
      intro y
      rw [pow_succ', MulAut.mul_apply, i, pow_succ', MulAut.mul_apply]
      rfl
  have e := a (orderOf φ) y
  rw [pow_orderOf_eq_one, MulAut.one_apply, eq_comm, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv] at e
  exact e

theorem coe_iterate_eq_pow_apply {W : Subgroup Y.Q} {k : MulAut Y.Q} {k' : W → W} (hk : ∀ y, (k' y : Y.Q) = k y) (m : ℕ) (y : W) : ((k'^[m]) y : Y.Q) = (k ^ m) y := by
  induction m with
  | zero => rfl
  | succ m i => rw [Function.iterate_succ_apply', hk, i, pow_succ', MulAut.mul_apply]
end ProPGrothendieck.SO.A
