import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.PresentationLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.LocalEquivalence

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise

def surfaceRelationWord (g n : ℕ) : FreeGroup (Ix g ⊕ Fin n) := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel (fun i => .of (.inl (.inl i))) (fun i => .of (.inl (.inr i))) fun i => .of (.inr i)
theorem lift_surfaceRelationWord {G : Type} [Group G] {g n : ℕ} (a : Ix g ⊕ Fin n → G) :
    FreeGroup.lift a (surfaceRelationWord g n) = AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel (fun i => a (.inl (.inl i))) (fun i => a (.inl (.inr i))) fun i => a (.inr i) := by
  simp [surfaceRelationWord, AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, map_list_prod, List.map_ofFn, Function.comp_def]
theorem heisenberg_lift_surfaceRelationWord {R : Type} [CommRing R] {g n : ℕ} (a b : Ix g → R) (r c : Fin n → R) :
    FreeGroup.lift (Sum.elim (fun i => (⟨a i, b i, 0⟩ : heisenbergGroupOver R)) fun i => ⟨0, r i, c i⟩) (surfaceRelationWord g n) = ⟨0, ∑ i, r i, ∑ i, c i + sy a b⟩ := by
  have : FreeGroup.lift (Sum.elim (fun i => (⟨a i, b i, 0⟩ : heisenbergGroupOver R)) fun i => ⟨0, r i, c i⟩) (surfaceRelationWord g n) =
      heisenbergAbelianHom (.ofAdd (∑ i, ((0 : R), a (.inl i) * b (.inr i) - a (.inr i) * b (.inl i)))) * heisenbergAbelianHom (.ofAdd (∑ i, (r i, c i))) := by
    rw [lift_surfaceRelationWord, AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, ofAdd_sum, ofAdd_sum, ← Fin.prod_ofFn, ← Fin.prod_ofFn, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
    congr 3
    funext i
    rw [heisenberg_commutator]; rfl
  rw [this]
  ext <;> simp [heisenbergAbelianHom, heisenberg_mul, Prod.fst_sum, Prod.snd_sum, sy, add_comm]

theorem exists_group_heisenberg_lift_and_hom_bound {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F]
    {g n : ℕ} {x : Ix g → F} {y : Fin n → F} (hp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p F) (h : AbsoluteGrothendieck.CurveSurfaceGroup.Pre p (x ∘ .inl) (x ∘ .inr) y) :
    (∀ (a b : Ix g → ℂ_[p]) (r c : Fin n → ℂ_[p]), ∑ i, r i = 0 → ∑ i, c i + sy a b = 0 → ∃ A B C : F → ℂ_[p], Continuous A ∧ Continuous B ∧ Continuous C ∧
      A ∘ x = a ∧ B ∘ x = b ∧ A ∘ y = 0 ∧ B ∘ y = r ∧ C ∘ y = c ∧ ∀ u v, A (u * v) = A u + A v ∧ B (u * v) = B u + B v ∧ C (u * v) = C u + C v + A u * B v) ∧
    ∀ A : F → ℂ_[p], Continuous A → (∀ u v, A (u * v) = A u + A v) → ∑ i, A (y i) = 0 ∧ ∀ u, ‖A u‖ ≤ max ‖A ∘ x‖ ‖A ∘ y‖ := by
  have hU : isOneRelatorProPGroup p (Sum.elim x y) (surfaceRelationWord g n) := by
    refine ⟨by rw [lift_surfaceRelationWord]; exact h.1, fun P _ _ hP a ha => ?_⟩
    rw [lift_surfaceRelationWord] at ha
    refine (existsUnique_congr fun t => ?_).1 (h.2 P hP _ _ _ ha)
    simp [funext_iff, and_assoc]
  have hD := denseRange_freeGroup_lift_of_oneRelator hp hU
  refine ⟨fun a b r c hr hc => ?_, fun A hA hm => ⟨?_, norm_hom_le_of_norm_generators_le hD hA hm (le_max_of_le_left (norm_nonneg _)) ?_⟩⟩
  · have hn : ‖(p : ℂ_[p])‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
    obtain ⟨A, B, C, a1, b1, c1, e, m⟩ := exists_heisenberg_coordinates_on_generators hU hD hn _ (by rw [heisenberg_lift_surfaceRelationWord a b r c, hr, hc]; rfl)
    exact ⟨A, B, C, a1, b1, c1, funext fun i => (congrArg heisenbergGroupOver.a (e (.inl i))).symm, funext fun i => (congrArg heisenbergGroupOver.b (e (.inl i))).symm,
      funext fun i => (congrArg heisenbergGroupOver.a (e (.inr i))).symm, funext fun i => (congrArg heisenbergGroupOver.b (e (.inr i))).symm, funext fun i => (congrArg heisenbergGroupOver.c (e (.inr i))).symm, m⟩
  · let f : F →* heisenbergGroupOver ℂ_[p] := MonoidHom.mk' (fun u => ⟨0, A u, 0⟩) fun u v => by simp [heisenberg_mul, hm]
    have := map_freeGroup_lift f (Sum.elim x y) (surfaceRelationWord g n)
    rw [hU.1, map_one, show f ∘ Sum.elim x y = Sum.elim (fun i => ⟨(0 : Ix g → ℂ_[p]) i, (A ∘ x) i, 0⟩) fun i => ⟨0, (A ∘ y) i, (0 : Fin n → ℂ_[p]) i⟩ from
      funext fun i => by cases i <;> rfl, heisenberg_lift_surfaceRelationWord] at this
    exact (congrArg heisenbergGroupOver.b this).symm
  · rintro (i | i)
    · exact (norm_le_pi_norm (A ∘ x) i).trans (le_max_left _ _)
    · exact (norm_le_pi_norm (A ∘ y) i).trans (le_max_right _ _)

def smallHomSubgroup {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (l : G →* Multiplicative ℂ_[p]) (ε : ℝ) (h : 0 < ε) : Subgroup G where
  carrier := {s | ‖(l s).toAdd‖ ≤ ε}
  one_mem' := by simpa using h.le
  mul_mem' := fun {a b} u v => by
    change ‖(l (a * b)).toAdd‖ ≤ ε
    rw [map_mul l, toAdd_mul]; exact ultrametric_norm_add_le_of_le_of_le u v
  inv_mem' := fun a => by simpa using a

theorem exists_continuous_additive_descent {p : ℕ} [Fact p.Prime] {G F : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group F] [TopologicalSpace F] [T2Space F]
    (π : G →* F) (hc : Continuous π) (hs : Function.Surjective π) (l : G →* Multiplicative ℂ_[p]) (ho : ∀ ε h, IsOpen (smallHomSubgroup l ε h : Set G))
    (hk : ∀ γ, π γ = 1 → ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → (∃ e, N.index = p ^ e) → l.ker ≤ N → γ ∈ N) :
    ∃ L : F → ℂ_[p], Continuous L ∧ (∀ u v, L (u * v) = L u + L v) ∧ ∀ γ, L (π γ) = (l γ).toAdd := by
  have hn : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  have k : π.ker ≤ l.ker := fun γ hγ => by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε h => ?_ : ‖(l γ).toAdd‖ ≤ 0)
    have : (smallHomSubgroup l ε h).Normal := ⟨fun a ha b => by
      change ‖(l (b * a * b⁻¹)).toAdd‖ ≤ ε
      rw [map_mul l, map_mul l, map_inv l, mul_inv_cancel_comm]; exact ha⟩
    have := Subgroup.quotient_finite_of_isOpen _ (ho ε h)
    rw [zero_add]
    refine hk γ hγ (smallHomSubgroup l ε h) ‹_› (ho ε h) (IsPGroup.iff_card.1 fun a => ?_) fun a ha => ?_
    · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hn).mul_const ‖(l a).toAdd‖
      rw [zero_mul] at this
      obtain ⟨m, hm⟩ := (this.eventually (gt_mem_nhds h)).exists
      refine ⟨m, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      change ‖(l (a ^ p ^ m)).toAdd‖ ≤ ε
      simpa using hm.le
    · change ‖(l a).toAdd‖ ≤ ε
      rw [show l a = 1 from ha]; simpa using h.le
  let L := π.liftOfSurjective hs ⟨l, k⟩
  have e : ∀ γ, L (π γ) = l γ := fun γ => π.liftOfRightInverse_comp_apply _ _ _ _
  refine ⟨fun u => (L u).toAdd, ?_, fun u v => by simp, fun γ => congrArg _ (e γ)⟩
  rw [(hc.isClosedMap.isQuotientMap hc hs).continuous_iff]
  refine continuous_iff_continuousAt.2 fun a => Metric.tendsto_nhds.2 fun ε h => ?_
  have : ∀ᶠ b in nhds a, a⁻¹ * b ∈ smallHomSubgroup l _ (half_pos h) :=
    (((ho _ (half_pos h)).preimage (continuous_const_mul a⁻¹)).mem_nhds (by simp))
  filter_upwards [this] with b hb
  change ‖(l (a⁻¹ * b)).toAdd‖ ≤ _ at hb
  simp only [Function.comp, e, dist_eq_norm]
  rw [map_mul, map_inv, toAdd_mul, toAdd_inv, neg_add_eq_sub] at hb
  linarith

section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {M : IntermediateField (Qb p) X.Ω}
theorem exists_pm_iff_pl_and_notMem_PP {V : X.ValuationRings} : (∃ w w', IsParameterWithDlog t B V w w') ↔ IsPlaceTrivialOnConstants ℚ_[p] V ∧ V ∉ X.PP t Bᶜ := by
  constructor
  · rintro ⟨w, w', h | h⟩
    · exact ⟨h.1.1, fun k => k.2.2 h.1.2.2⟩
    · exact ⟨h.1, fun k => h.2.1 k.2.1⟩
  · rintro ⟨h, k⟩
    by_cases m : t ∈ V
    · exact ⟨_, _, .inl ⟨⟨h, m, by_contra fun b => k ⟨h, m, b⟩⟩, rfl, rfl⟩⟩
    · exact ⟨_, _, .inr ⟨h, m, rfl, rfl⟩⟩
theorem Cs_subset_intermediateField : X.ConstantField₃ ⊆ M := by rintro _ ⟨a, rfl⟩; exact M.algebraMap_mem a
theorem fx_le_fx_insert_Cs (h : t ∈ M) : X.PointwiseFixingSubgroup M ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := Fx_le_Fx_of_subset (Set.insert_subset h Cs_subset_intermediateField)
theorem cg_smul_conj {V : X.ValuationRings} {s d : X.Au} (hd : d ∈ X.PointwiseFixingSubgroup M) (h : IsCanonicalInertiaGenerator X M V s) (hu : ∀ u, IsUniformiserIn X M (d • V) u → IsUniformiserIn X M V u) : IsCanonicalInertiaGenerator X M (d • V) (d * s * d⁻¹) := by
  refine ⟨mul_mem (mul_mem hd h.1) (inv_mem hd), by rw [mul_smul, mul_smul, inv_smul_smul, h.2.1], fun u m r k e => ?_⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h.2.2 u m _ (hu u k) (by rw [← map_pow, e]; exact mem_Fx_iff_forall_apply_eq.1 (inv_mem hd) u k.1), map_mul,
    mem_Fx_iff_forall_apply_eq.1 hd _ (Cs_subset_intermediateField ⟨_, rfl⟩), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
end
end ProPGrothendieck.PadicSimpsonCocycles
