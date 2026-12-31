import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Spanning.BasisSpan

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Matrix PowerSeries ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.MeasureValuedCocycles Subgroup
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [Pf E]
theorem isOpen_normalizer_of_isOpen {H N : Subgroup E} (o : IsOpen (H : Set E)) (h : ∀ e ∈ H, ∀ y ∈ N, e * y * e⁻¹ ∈ N) : IsOpen (normalizer (N : Set E) : Set E) :=
  isOpen_mono (fun e a => mem_normalizer_iff.2 fun y => ⟨h e a y, fun b => by simpa [mul_assoc] using h _ (inv_mem a) _ b⟩) o
theorem exists_pow_ne_zero_mem_of_isOpen {H : Subgroup E} (o : IsOpen (H : Set E)) (e : E) : ∃ k ≠ 0, e ^ k ∈ H := by
  have := H.quotient_finite_of_isOpen o
  obtain ⟨k, a, -, b⟩ := H.exists_pow_mem_of_index_ne_zero index_ne_zero_of_finite e
  exact ⟨k, a.ne', b⟩
theorem exists_bg_span_map_eq_top (ls : ClosedSubgroupChains) (hp : p ≠ 2) (W : FrobeniusGroupData₂ p E) {g : ℕ} {Γ : Subgroup E} (ρ : Γ →* doubledSquareMatrix (PadicAlgCl p)⟦X⟧ (g + 1)) (c1 : IsClosed (Γ : Set E)) (c2 : ∀ i k j, Continuous fun u => coeff j (ρ u i k))
    (ht : ∀ v : _ → ℤ, ∃ (e : Γ) (c : PadicAlgCl p), c ≠ 0 ∧ bsC (ρ e) = 1 + c • tv fun i => (v i : PadicAlgCl p)) (n : IsClosedWithOpenNormalizer W W.G) (u : Γ) (u1 : u.1 ∈ W.G) (u2 : bsC (ρ u) = 1)
    (u3 : ∀ c : (PadicAlgCl p)⟦X⟧, ρ u ≠ c • 1) : ∃ T, IsLargeSubgroupClass W T ∧ ∀ N ∈ T, ∀ (K : Type) [Field K] (f : _ →+* K), f X ≠ 0 → Submodule.span K ((fun u => (ρ u).map f) '' N.subgroupOf Γ) = ⊤ := by
  have k : ∀ N, IsClosedWithOpenNormalizer W N → ∀ v : _ → ℤ, ∃ e ∈ normalizer (N.subgroupOf Γ : Set Γ), ∃ c : PadicAlgCl p, c ≠ 0 ∧ bsC (ρ e) = 1 + c • tv fun i => (v i : PadicAlgCl p) := fun N a v => by
    obtain ⟨e, c, c0, h⟩ := ht v
    obtain ⟨k, k0, b⟩ := exists_pow_ne_zero_mem_of_isOpen a.2.2 e.1
    refine ⟨e ^ k, mem_normalizer_iff.2 fun y => mem_normalizer_iff.1 b y.1, k * c, mul_ne_zero (Nat.cast_ne_zero.2 k0) c0, ?_⟩
    rw [map_pow, map_pow, h]
    clear b k0
    induction k with
    | zero => simp
    | succ k i =>
      simp only [pow_succ, i, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, tv_mul_tv, Nat.cast_succ]; module
  refine ⟨{N | IsClosedWithOpenNormalizer W N ∧ ∃ (u : Γ) (m : ℕ), u.1 ∈ N ∧ u ∈ scalarModPowSubgroup ρ (m + 1) ∧ u ∉ scalarModPowSubgroup ρ (m + 2)}, ⟨⟨_, n, u, ?_⟩, fun N ⟨a, u, m, b, d, e⟩ => ⟨a, ⟨⟨?_, isClosed_topologicalClosure _, isOpen_normalizer_of_isOpen a.2.2 fun x h => ?_⟩,
    u ^ p, m, le_topologicalClosure _ (mem_sup_right (subset_closure ⟨_, b, rfl⟩)), pow_mem d _, fun h => e (mem_scalarModPowSubgroup_succ_of_pow_mem m.succ_ne_zero d (Fact.out : p.Prime).ne_zero h)⟩, fun U r σ c => ?_⟩⟩,
    fun N ⟨a, u, m, b, d, e⟩ => (exists_deep_nonscalar_and_span_eq_top (k N a) b m.succ_ne_zero d e).2⟩
  · by_contra! h
    exact u3 _ (eq_smul_one_of_forall_mem_scalarModPowSubgroup (.inl 0) fun m => scalarModPowSubgroup_antitone m.le_succ (Nat.rec (mem_scalarModPowSubgroup_one.2 u2) (fun m => h m u1) m))
  · exact (topologicalClosure_minimal _ (sup_le (commutator_le.2 fun y s z t => mul_mem (mul_mem (mul_mem s t) (inv_mem s)) (inv_mem t)) ((closure_le _).2 (by rintro _ ⟨y, h, rfl⟩; exact pow_mem h _))) a.2.1).trans a.1
  · have j := fun y => (mem_normalizer_iff.1 h y).1
    refine topologicalClosure_minimal _ (t := comap (MulAut.conj x).toMonoidHom (⁅N, N⁆ ⊔ closure ((· ^ p) '' N)).topologicalClosure) (sup_le (commutator_le.2 fun y s z t => le_topologicalClosure _ (mem_sup_left ?_)) ((closure_le _).2 ?_))
      ((isClosed_topologicalClosure _).preimage (show Continuous fun y => x * y * x⁻¹ by fun_prop))
    · rw [map_commutatorElement]
      exact commutator_mem_commutator (j y s) (j z t)
    · rintro _ ⟨y, s, rfl⟩
      exact le_topologicalClosure _ (mem_sup_right (subset_closure ⟨_, j y s, conj_pow⟩))
  · have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
    have : Pf U.toSubgroup := {}
    refine ⟨⟨inf_le_left.trans a.1, a.2.1.inter (U.isClosed.isClosedMap_subtype_val _ ?_), isOpen_normalizer_of_isOpen (H := _ ⊓ U.toSubgroup) (a.2.2.inter U.isOpen) ?_⟩, ?_⟩
    · exact (congrArg IsClosed (show (σ.toHomUnits.ker : Set U) = {y | σ y = 1} from Set.ext fun y => Units.ext_iff (u := σ.toHomUnits y))).mpr (isClosed_eq c continuous_const)
    · rintro x h _ ⟨s, y, t, rfl⟩
      exact ⟨(mem_normalizer_iff.1 h.1 _).1 s, _, (MonoidHom.normal_ker _).conj_mem y t ⟨x, h.2⟩, rfl⟩
    obtain ⟨m₀, h⟩ := Filter.eventually_atTop.1 (ls p U.toSubgroup r σ (fun m => (N ⊓ (scalarModPowSubgroup ρ (m + 1)).map Γ.subtype).comap U.toSubgroup.subtype) hp c
      (fun _ _ l => comap_mono (inf_le_inf_left _ (map_mono (scalarModPowSubgroup_antitone (Nat.succ_le_succ l))))) fun m => (a.2.1.inter (c1.isClosedMap_subtype_val _ (isClosed_scalarModPowSubgroup (.inl 0) c2))).preimage continuous_subtype_val)
    obtain ⟨m, l, u, b, d, e⟩ := (exists_deep_nonscalar_and_span_eq_top (k N a) b m.succ_ne_zero d e).1 m₀
    obtain ⟨j, j0, f⟩ := exists_pow_ne_zero_mem_of_isOpen U.isOpen u.1
    obtain ⟨i, i0, ⟨_, y0⟩, ⟨y1, y, y2, rfl⟩, q⟩ := h m l ⟨_, f⟩ ⟨pow_mem b j, u ^ j, pow_mem d j, rfl⟩
    refine ⟨(u ^ j) ^ i * y⁻¹, m, ⟨mul_mem (pow_mem (pow_mem b j) i) (N.inv_mem y1), ⟨_, f⟩ ^ i * (⟨_, y0⟩ : U)⁻¹, ?_, rfl⟩, mul_mem (pow_mem (pow_mem d j) i) (inv_mem (scalarModPowSubgroup_antitone (Nat.le_succ _) y2)),
      fun t => e (mem_scalarModPowSubgroup_succ_of_pow_mem m.succ_ne_zero d (mul_ne_zero j0 i0.ne') ?_)⟩
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
      exact Units.ext q
    · simpa [pow_mul] using mul_mem t y2
end ProPGrothendieck.MarkedExtensions₂.B
