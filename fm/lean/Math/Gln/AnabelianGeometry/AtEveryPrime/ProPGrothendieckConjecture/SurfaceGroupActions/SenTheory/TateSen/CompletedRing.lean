import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.CompletedRing
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.SplittingTransfer


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} (M : CompletedChartRing c) (ev : PlaceValuesAndConjugacyAtEveryPrime) (hp : 2 ≤ p)

def CompletedChartRing.jhAtEveryPrime : boundedUnramifiedSubring₂AtEveryPrime c ev hp →+* M.A where
  toFun f := M.j f
  map_one' := M.inj fun V => by rw [M.ej _ (1 : boundedUnramifiedSubring₂AtEveryPrime c ev hp).2, map_one, OneMemClass.coe_one, placeValue_one V.2.1]; rfl
  map_zero' := M.inj fun V => by rw [M.ej _ (0 : boundedUnramifiedSubring₂AtEveryPrime c ev hp).2, map_zero, ZeroMemClass.coe_zero, place_ev_zero V.2.1]; rfl
  map_mul' f g := M.inj fun V => by
    rw [map_mul, M.ej _ (f * g).2, M.ej _ f.2, M.ej _ g.2, MulMemClass.coe_mul, place_ev_mul V.2.1 (f.2.2.choose_spec _ V.2).1 (g.2.2.choose_spec _ V.2).1]; exact map_mul (algebraMap (Qb p) ℂ_[p]) _ _
  map_add' f g := M.inj fun V => by
    rw [map_add, M.ej _ (f + g).2, M.ej _ f.2, M.ej _ g.2, AddMemClass.coe_add, place_ev_add V.2.1 (f.2.2.choose_spec _ V.2).1 (g.2.2.choose_spec _ V.2).1]; exact map_add (algebraMap (Qb p) ℂ_[p]) _ _
include ev hp

theorem CompletedChartRing.j_act_atEveryPrime (s : c.G) {f : X.Ω} (h : f ∈ c.Rb) : s • M.j f = M.j (s.1 f) := M.inj fun W => by
  have m := smul_mem_Y_of_mem_G s⁻¹.2 W.2
  rw [M.eq s ⟨_, m⟩ W _ (smul_inv_smul s.1 W.1).symm, M.ej _ h, M.ej _ (map_mem_boundedUnramified_atEveryPrime ev hp s.2 h), padicAbsGalois_smul_coe, ← ev_smul_apply_eq_res_ev m.1 s.1 (h.2.choose_spec _ m).1]
  congr 2; exact smul_inv_smul s.1 W.1

theorem CompletedChartRing.j_inj_atEveryPrime (gm : MaximumPrinciple₂AtEveryPrime) {f g : X.Ω} (h : f ∈ c.Rb) (k : g ∈ c.Rb) (e : M.j f = M.j g) : f = g := sub_eq_zero.1 ((gm p X hp c).2.1 _ ((M.j_norm ((boundedUnramifiedSubring₂AtEveryPrime c ev hp).sub_mem h k) 0).1
  (by rw [show M.j (f - g) = M.j f - M.j g from map_sub (M.jhAtEveryPrime ev hp) ⟨f, h⟩ ⟨g, k⟩, e, sub_self, norm_zero])))

theorem tateSen_bound_transfer_to_completed_ring_atEveryPrime (gm : MaximumPrinciple₂AtEveryPrime) {J : Subgroup c.G} {K : Subgroup J} {K' : Subgroup X.Au} (hK : ∀ s, s ∈ K' ↔ ∃ u ∈ K, u.1.1 = s) (t : J) {C : ℝ} (h : KernelImageSplittingBound c.Bd t.1.1 (FixedElements₂ K' c.Rb) C) :
    KernelImageSplittingBound nb t (FixedElements₂ K ((M.jhAtEveryPrime ev hp).range : Set M.A)) C := by
  have m : ∀ f (hf : f ∈ c.Rb), M.j f ∈ FixedElements₂ K ((M.jhAtEveryPrime ev hp).range : Set M.A) ↔ f ∈ FixedElements₂ K' c.Rb := fun f hf =>
    ⟨fun a => ⟨hf, fun s hs => by
      obtain ⟨u, hu, rfl⟩ := (hK s).1 hs
      exact M.j_inj_atEveryPrime ev hp gm (map_mem_boundedUnramified_atEveryPrime ev hp u.1.2 hf) hf ((M.j_act_atEveryPrime ev hp u.1 hf).symm.trans (a.2 u hu))⟩,
    fun a => ⟨⟨⟨f, hf⟩, rfl⟩, fun u hu => (M.j_act_atEveryPrime ev hp u.1 hf).trans (congrArg M.j (a.2 _ ((hK _).2 ⟨u, hu, rfl⟩)))⟩⟩
  have d : ∀ y ∈ c.Rb, t • M.j y - M.j y = M.j (t.1.1 y - y) := fun y hy =>
    (congrArg (· - M.j y) (M.j_act_atEveryPrime ev hp t.1 hy)).trans (map_sub (M.jhAtEveryPrime ev hp) ⟨_, map_mem_boundedUnramified_atEveryPrime ev hp t.1.2 hy⟩ ⟨y, hy⟩).symm
  have d' : ∀ y ∈ c.Rb, t.1.1 y - y ∈ c.Rb := fun y hy => (boundedUnramifiedSubring₂AtEveryPrime c ev hp).sub_mem (map_mem_boundedUnramified_atEveryPrime ev hp t.1.2 hy) hy
  constructor
  · rintro _ ⟨⟨⟨f, hf⟩, rfl⟩, h1⟩ N hN
    obtain ⟨a, ha, y, hy, e1, e2, b1, b2⟩ := h.1 f ((m f hf).1 ⟨⟨⟨f, hf⟩, rfl⟩, h1⟩) N ((M.j_norm hf N).1 hN)
    refine ⟨_, (m a ha.1).2 ha, _, (m y hy.1).2 hy, (M.j_act_atEveryPrime ev hp t.1 ha.1).trans (congrArg M.j e1), ?_, (M.j_norm ha.1 _).2 b1, (M.j_norm hy.1 _).2 b2⟩
    rw [d y hy.1]
    exact (congrArg M.j e2).trans (map_add (M.jhAtEveryPrime ev hp) ⟨a, ha.1⟩ ⟨_, d' y hy.1⟩)
  · rintro _ ⟨⟨⟨y, hy⟩, rfl⟩, h1⟩ e
    replace e : t • (t • M.j y - M.j y) = t • M.j y - M.j y := e
    rw [d y hy] at e
    exact (M.j_act_atEveryPrime ev hp t.1 hy).trans (congrArg M.j (h.2 y ((m y hy).1 ⟨⟨⟨y, hy⟩, rfl⟩, h1⟩)
      (M.j_inj_atEveryPrime ev hp gm (map_mem_boundedUnramified_atEveryPrime ev hp t.1.2 (d' y hy)) (d' y hy) ((M.j_act_atEveryPrime ev hp t.1 (d' y hy)).symm.trans e))))

theorem completedRing_t1_atEveryPrime {T U : Set X.Ω} (st : c.IsFiniteStableSet U) {x : X.Ω} (xr : x ∈ c.Rb) (h : T1 (c.H ⊓ X.PointwiseFixingSubgroup T) (X.PointwiseFixingSubgroup U) x) (A B : Subgroup ((X.PointwiseFixingSubgroup T).subgroupOf c.G))
    (hA : ∀ s, s ∈ A ↔ s.1.1 ∈ c.H) (hB : ∀ s, s ∈ B ↔ s.1.1 ∈ X.PointwiseFixingSubgroup U) : T1 A B (M.j x) := by
  have : Finite (↥(c.H ⊓ X.PointwiseFixingSubgroup T) ⧸ (X.PointwiseFixingSubgroup U).subgroupOf _) := st_fin st (Subgroup.subtype _) fun s => h_le_g s.2.1
  have := Fintype.ofFinite (↥(c.H ⊓ X.PointwiseFixingSubgroup T) ⧸ (X.PointwiseFixingSubgroup U).subgroupOf _)
  obtain ⟨f, r⟩ : ∃ f : (↥(c.H ⊓ X.PointwiseFixingSubgroup T) ⧸ (X.PointwiseFixingSubgroup U).subgroupOf _) → X.Au, IsCosetRepresentativeSystem₂ (c.H ⊓ X.PointwiseFixingSubgroup T) (X.PointwiseFixingSubgroup U) f := ⟨_, isCosetRepresentativeSystem_out _ _⟩
  have fx : ∀ s ∈ A ⊓ B, s • M.j x = M.j x := fun s hs => (M.j_act_atEveryPrime ev hp s.1 xr).trans (congrArg M.j (h.1 _ ⟨⟨(hA s).1 hs.1, s.2⟩, (hB s).1 hs.2⟩))
  have r' : IsCosetRepresentativeSystem₂ A B fun q => ⟨⟨f q, h_le_g (r.1 q).1⟩, (r.1 q).2⟩ := ⟨fun q => (hA _).2 (r.1 q).1, fun s hs => by simp only [hB]; exact r.2 _ ⟨(hA s).1 hs, s.2⟩⟩
  refine ⟨fx, (trc_eq_sum_smul_of_representatives r' fx).trans ?_⟩
  let g := fun q => (⟨f q x, map_mem_boundedUnramified_atEveryPrime ev hp (h_le_g (r.1 q).1) xr⟩ : boundedUnramifiedSubring₂AtEveryPrime c ev hp)
  have e : (1 : boundedUnramifiedSubring₂AtEveryPrime c ev hp) = ∑ q, g q := Subtype.ext ((h.2.symm.trans (trc_eq_sum_smul_of_representatives r h.1)).trans (map_sum (boundedUnramifiedSubring₂AtEveryPrime c ev hp).subtype g _).symm)
  rw [← map_one (M.jhAtEveryPrime ev hp), e, map_sum]
  exact Finset.sum_congr rfl fun q _ => M.j_act_atEveryPrime ev hp ⟨f q, h_le_g (r.1 q).1⟩ xr

theorem Ok_of_Sl_completedRing_atEveryPrime (ku : KummerTowerGroupAtEveryPrime) (gm : MaximumPrinciple₂AtEveryPrime) (to' : TraceOneElementsExistAtEveryPrime) {T : Set X.Ω} {k : ℕ} {e : ℤ_[p]} (big : e = 0 ∨ 6 ≤ k ∧ e = p ^ k)
    (hr : ∀ a b : ℤ_[p], (∃ s ∈ c.G ⊓ X.PointwiseFixingSubgroup T, c.κ s = a ∧ X.χ s = b) ↔ (p : ℤ_[p]) ^ k ∣ a ∧ e ∣ b - 1)
    (T0 : Set X.Ω) (f0 : T0.Finite) (hT : T = T0 ∨ T = T0 ∪ X.ConstantField₃)
    (s1 : ∀ t ∈ c.G ⊓ X.PointwiseFixingSubgroup T, c.κ t = p ^ k → X.χ t = 1 → KernelImageSplittingBound c.Bd t (FixedElements₂ (c.H ⊓ X.PointwiseFixingSubgroup T) c.Rb) (p ^ 2))
    (s2 : ∀ g ∈ c.G ⊓ X.PointwiseFixingSubgroup T, c.κ g = 0 → (X.χ g : ℤ_[p]) = 1 + e → KernelImageSplittingBound c.Bd g (FixedElements₂ (c.G ⊓ X.PointwiseFixingSubgroup T ⊓ X.χ.ker) c.Rb) (p ^ 2)) : M.IsAdmissibleChartRing T k e := by
  refine ⟨(M.jhAtEveryPrime ev hp).range, Set.ext fun x => ⟨fun ⟨f, h⟩ => ⟨f, f.2, h⟩, fun ⟨f, hf, h⟩ => ⟨⟨f, hf⟩, h⟩⟩, ?_⟩
  rintro J i 𝒩 rfl hi h𝒩
  obtain rfl : i = c.G.subtype.comp (Subgroup.subtype _) := MonoidHom.ext hi
  have K := ku p X hp c
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have sm : ∀ x ∈ (M.jhAtEveryPrime ev hp).range, ∃ N ∈ 𝒩, ∀ s ∈ N, s • x = x := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨U, h1, h2, h3⟩ := (K.2.1 {f.1} (Set.finite_singleton _)).1
    subst h𝒩
    exact ⟨_, ⟨U, h3 (Set.singleton_subset_iff.2 f.2.1), h2, rfl⟩, fun s hs => (M.j_act_atEveryPrime ev hp s.1 f.2).trans (congrArg M.j (mem_Fx_iff_forall_apply_eq.1 hs _ (h1 rfl)))⟩
  refine ⟨⟨(M.nm _ _).2 fun V => by simp, fun s => M.iso s.1, ?_, big, fun s t => (K.1 _ s.1.2).2.2.2 _ t.1.2, fun a b => ?_, fun s => (K.1 _ s.1.2).2.1, ?_, fun x ε hε => ?_, ?_, ?_,
    fun t a b => tateSen_bound_transfer_to_completed_ring_atEveryPrime M ev hp gm (K' := c.H ⊓ X.PointwiseFixingSubgroup T) (fun s => ⟨fun h => ⟨⟨⟨s, h_le_g h.1⟩, h.2⟩, h.1, rfl⟩, fun ⟨u, hu, e⟩ => e ▸ ⟨hu, u.2⟩⟩) t (s1 _ ⟨t.1.2, t.2⟩ a b),
    fun t a b => tateSen_bound_transfer_to_completed_ring_atEveryPrime M ev hp gm (K' := c.G ⊓ X.PointwiseFixingSubgroup T ⊓ X.χ.ker) (fun s => ⟨fun h => ⟨⟨⟨s, h.1.1⟩, h.1.2⟩, h.2, rfl⟩, fun ⟨u, hu, e⟩ => e ▸ ⟨⟨u.1.2, u.2⟩, hu⟩⟩) t (s2 _ ⟨t.1.2, t.2⟩ a b)⟩, sm⟩
  · rintro s _ ⟨f, rfl⟩
    exact ⟨⟨_, map_mem_boundedUnramified_atEveryPrime ev hp s.1.2 f.2⟩, (M.j_act_atEveryPrime ev hp s.1 f.2).symm⟩
  · rw [← hr]; exact ⟨fun ⟨s, h⟩ => ⟨_, ⟨s.1.2, s.2⟩, h⟩, fun ⟨s, m, h⟩ => ⟨⟨⟨s, m.1⟩, m.2⟩, h⟩⟩
  · subst h𝒩
    refine ⟨⟨_, ∅, Set.empty_subset _, ⟨Set.finite_empty, fun _ _ _ h => h⟩, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨U, -, st, rfl⟩
      have := st_fin st (c.G.subtype.comp ((X.PointwiseFixingSubgroup T).subgroupOf c.G).subtype) fun s => s.1.2
      exact ⟨⟨fun n hn g => (st_conj st g.1.2 _).2 hn⟩, Subgroup.finiteIndex_of_finite_quotient⟩
    · rintro _ ⟨U, o, st, rfl⟩ _ ⟨U', o', st', rfl⟩
      exact ⟨_, ⟨U ∪ U', Set.union_subset o o', ⟨st.1.union st'.1, fun s hs x hx => hx.imp (st.2 s hs x) (st'.2 s hs x)⟩, rfl⟩,
        fun s hs => ⟨Fx_le_Fx_of_subset Set.subset_union_left hs, Fx_le_Fx_of_subset Set.subset_union_right hs⟩⟩
  · obtain ⟨_, ⟨f, hf, rfl⟩, h⟩ := M.de.exists_dist_lt x hε
    obtain ⟨N, hN, h2⟩ := sm _ ⟨⟨f, hf⟩, rfl⟩
    refine ⟨N, hN, fun s hs => ?_⟩
    rw [dist_eq_norm] at h
    beta_reduce
    rw [one_smul, show s • x - x = s • (x - M.j f) + -(x - M.j f) by rw [smul_sub, show s • M.j f = M.j f from h2 s hs]; ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((M.iso s.1 _).trans_le h.le) ((norm_neg _).trans_le h.le))
  · subst h𝒩
    rintro _ ⟨U, -, st, rfl⟩
    obtain ⟨m, hm⟩ := (K.2.1 _ (f0.union st.1)).2
    refine ⟨(p : ℝ) ^ (-m : ℤ), by positivity, fun s a b => ?_⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 a)
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 b)
    obtain ⟨v, v1, v2, v3, v4⟩ := hm a b
    have vT : v ∈ X.PointwiseFixingSubgroup T := by
      have v0 := Fx_le_Fx_of_subset Set.subset_union_left v1.2
      rcases hT with h | h
      · exact h ▸ v0
      · have : X.χ s.1.1 = 1 := chi_eq_one_of_mem_fixing (Fx_le_Fx_of_subset (h ▸ Set.subset_union_right) s.2)
        have b0 : b = 0 := by
          replace hb : (X.χ s.1.1 : ℤ_[p]) - 1 = p ^ m * b := hb
          simpa [this, (Fact.out : p.Prime).ne_zero] using hb
        exact mem_Fx_iff_forall_apply_eq.2 fun x hx => (h ▸ hx : x ∈ T0 ∪ X.ConstantField₃).elim (mem_Fx_iff_forall_apply_eq.1 v0 x) (mem_Fx_iff_forall_apply_eq.1 (v4 b0) x)
    rw [← mul_inv_cancel_left (⟨⟨v, v1.1⟩, vT⟩ : (X.PointwiseFixingSubgroup T).subgroupOf c.G) s]
    exact Subgroup.mul_mem_sup (Fx_le_Fx_of_subset Set.subset_union_right v1.2) (inv_mul_mem_of_kappa_eq_of_chi_eq_atEveryPrime ku hp v1.1 s.1.2 (v2.trans ha.symm) (Units.ext (v3.trans (eq_add_of_sub_eq' hb).symm)))
  · subst h𝒩
    rintro _ ⟨U, o, st, rfl⟩
    obtain ⟨x, x1, x2, x4, -⟩ := to' p X hp c U o st (c.H ⊓ X.PointwiseFixingSubgroup T) inf_le_left _ (one_lt_pow₀ p1 two_ne_zero)
    exact ⟨M.j x, ⟨⟨x, x1, _, x4⟩, rfl⟩, completedRing_t1_atEveryPrime M ev hp st ⟨x1, _, x4⟩ x2 _ _ (fun _ => Iff.rfl) fun _ => Iff.rfl, (M.j_norm ⟨x1, _, x4⟩ _).2 x4⟩

end

theorem ti_of_ev_ku_gm_ap_to_p0_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → KummerTowerGroupAtEveryPrime → MaximumPrinciple₂AtEveryPrime → ChartAlmostPurityAtEveryPrime → TraceOneElementsExistAtEveryPrime → NormalisedTracesOnTowerAtEveryPrime → ChartRingLevelsAtEveryPrime := by
  intro ev ku gm ap to' p0 p _ X hp c M
  have K := ku p X hp c
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have gc : ∀ g ∈ c.G, ∀ s, g * s * g⁻¹ ∈ c.GeometricTowerGroup ↔ s ∈ c.GeometricTowerGroup := fun g hg s => by rw [hg_iff, hg_iff, conj_mem_iff_mem_of_mem_group_atEveryPrime ku hp hg, conj_mem_fixing_iff_mem_fixing]
  have geo : ∀ (S T : Set X.Ω) (k n : ℕ) (a b : Fin n → X.Ω), S ⊆ c.UnramifiedElements → c.IsFiniteStableSet S → T.Finite → c.H ⊓ X.PointwiseFixingSubgroup S ≤ X.PointwiseFixingSubgroup T → (∀ i, c.Bd (a i) √p ∧ c.Bd (b i) 1) →
      (∀ s ∈ c.H, (s ∈ X.PointwiseFixingSubgroup S → ∑ i, b i * s (a i) = 1) ∧ (s ∉ X.PointwiseFixingSubgroup S → ∑ i, b i * s (a i) = 0)) → (∀ s ∈ X.PointwiseFixingSubgroup T, ∀ i, s • a i = a i ∧ s • b i = b i) →
      (∀ x : ℤ_[p], (∃ s ∈ c.G ⊓ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), c.κ s = x) ↔ (p : ℤ_[p]) ^ k ∣ x) → M.IsAdmissibleChartRing (T ∪ X.ConstantField₃) k 0 := fun S T k n a b hS st fT le ha id fx hr => by
    have ch : ∀ s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), X.χ s = 1 := fun s hs => chi_eq_one_of_mem_fixing (Fx_le_Fx_of_subset Set.subset_union_right hs)
    refine Ok_of_Sl_completedRing_atEveryPrime M ev hp ku gm to' (.inl rfl) (fun x y => ?_) T fT (.inr rfl) (fun t ht a1 _ => ?_) fun g hg _ _ => ⟨fun f hf N hN => ?_, fun y _ => smul_eq_self_of_smul_sub_fixed_atEveryPrime ku hp hg.1 y⟩
    · rw [← hr, zero_dvd_iff, sub_eq_zero]
      exact ⟨fun ⟨s, m, h1, h2⟩ => ⟨⟨s, m, h1⟩, by rw [← h2, ch s m.2]; rfl⟩, fun ⟨⟨s, m, h1⟩, h2⟩ => ⟨s, m, h1, by rw [h2, ch s m.2]; rfl⟩⟩
    · exact completedRing_splitting_atEveryPrime ku hp hS st ha id (K := c.H ⊓ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) (K' := c.GeometricTowerGroup) le_rfl (fun s hs => (hg_iff.1 hs).1) gc
        (fun s hs => ⟨(hg_iff.1 hs.1).1, mem_Fx_iff_forall_apply_eq.2 fun x hx => hx.elim (mem_Fx_iff_forall_apply_eq.1 (le ⟨(hg_iff.1 hs.1).1, hs.2⟩) x) (mem_Fx_iff_forall_apply_eq.1 (hg_iff.1 hs.1).2 x)⟩)
        (fun s hs => hg_iff.2 ⟨hs.1, Fx_le_Fx_of_subset Set.subset_union_right hs.2⟩) (fun s hs => h_le_g hs.1) (fun s hs => ⟨1, one_mem _, by simpa using hs⟩) ht.1
        (fun s hs => fx s (Fx_le_Fx_of_subset Set.subset_union_left (hs.elim (·.2) (· ▸ ht.2)))) (((p0 p X hp c k).1 t ht.1 a1).2 (Fx_le_Fx_of_subset Set.subset_union_right ht.2))
    · have B : c.Bd f (p ^ 2 * N) := by simpa using chart_Bd_mul (chart_Bd_mono chart_Bd_one (one_le_pow₀ p1.le (n := 2))) hN
      exact ⟨f, hf, 0, ⟨(boundedUnramifiedSubring₂AtEveryPrime c ev hp).zero_mem, fun s _ => smul_zero s⟩, hf.2 g ⟨hg, ch g hg.2⟩, by simp, B, by simpa using chart_Bd_sub B B⟩
  refine ⟨?_, fun S hS st hA => ?_⟩
  · have := geo ∅ ∅ 0 1 1 1 (Set.empty_subset _) ⟨Set.finite_empty, fun _ _ _ h => h⟩ Set.finite_empty inf_le_right (fun _ => ⟨chart_Bd_mono chart_Bd_one (Real.one_le_sqrt.2 p1.le), chart_Bd_one⟩)
      (fun s _ => ⟨fun _ => by simp, fun h => absurd (mem_Fx_iff_forall_apply_eq.2 fun _ h => h.elim) h⟩) (fun s _ _ => ⟨smul_one s, smul_one s⟩) fun x => by simpa using K.2.2.1 x
    rwa [Set.empty_union] at this
  obtain ⟨n, a, b, -, -, -, hab, id⟩ := ap p X hp c S √p st hA (Real.lt_sqrt_of_sq_lt (by simpa using p1))
  have f1 : (S ∪ (Set.range a ∪ Set.range b)).Finite := st.1.union ((Set.finite_range a).union (Set.finite_range b))
  obtain ⟨m, hm⟩ := (K.2.1 _ f1).2
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 6] with k km k6
  let T := insert (c.τ k) (insert (X.c (X.ζ k)) (S ∪ (Set.range a ∪ Set.range b)))
  have mT : ∀ s, s ∈ X.PointwiseFixingSubgroup T ↔ s (c.τ k) = c.τ k ∧ s (X.c (X.ζ k)) = X.c (X.ζ k) ∧ s ∈ X.PointwiseFixingSubgroup (S ∪ (Set.range a ∪ Set.range b)) := fun s => by simp only [mem_Fx_iff_forall_apply_eq, T, Set.forall_mem_insert]
  have sT : S ⊆ T := fun x h => .inr (.inr (.inl h))
  have le : c.H ⊓ X.PointwiseFixingSubgroup S ≤ X.PointwiseFixingSubgroup T := fun s hs => (mT s).2 ⟨mem_Fx_iff_forall_apply_eq.1 hs.1 _ (.inl ⟨k, rfl⟩), mem_Fx_iff_forall_apply_eq.1 hs.1 _ (.inr ⟨k, rfl⟩),
    mem_Fx_iff_forall_apply_eq.2 fun x hx => hx.elim (mem_Fx_iff_forall_apply_eq.1 hs.2 x) fun h => h.elim (fun ⟨i, e⟩ => e ▸ ((hab i).2.2 s hs).1) fun ⟨i, e⟩ => e ▸ ((hab i).2.2 s hs).2⟩
  have fx : ∀ s ∈ X.PointwiseFixingSubgroup T, ∀ i, s • a i = a i ∧ s • b i = b i := fun s hs i => ⟨mem_Fx_iff_forall_apply_eq.1 ((mT s).1 hs).2.2 _ (.inr (.inl ⟨i, rfl⟩)), mem_Fx_iff_forall_apply_eq.1 ((mT s).1 hs).2.2 _ (.inr (.inr ⟨i, rfl⟩))⟩
  have fT : T.Finite := (f1.insert _).insert _
  have ha := fun i => And.intro (hab i).1 (hab i).2.1
  have sur : ∀ x y : ℤ_[p], (p : ℤ_[p]) ^ k ∣ x → (p : ℤ_[p]) ^ k ∣ y - 1 → ∃ s ∈ c.G ⊓ X.PointwiseFixingSubgroup T, c.κ s = x ∧ X.χ s = y ∧ (y = 1 → s ∈ X.PointwiseFixingSubgroup X.ConstantField₃) := fun x y hx hy => by
    obtain ⟨u, hu⟩ := (pow_dvd_pow _ km).trans hx
    obtain ⟨v, hv⟩ := (pow_dvd_pow _ km).trans hy
    obtain ⟨s, h1, h2, h3, h4⟩ := hm u v
    rw [← hu] at h2
    rw [← hv, add_sub_cancel] at h3
    exact ⟨s, ⟨h1.1, (mT s).2 ⟨(apply_tau_eq_iff_pow_dvd (K.1 s h1.1).1 k).2 (h2 ▸ hx), (apply_zeta_eq_iff_pow_dvd_chi_sub_one s k).2 (h3 ▸ hy), h1.2⟩⟩, h2, h3, fun e => h4 (by simpa [e, (Fact.out : p.Prime).ne_zero] using hv)⟩
  refine ⟨T, sT, fT, fun x hx => mem_chart_subfield_of_fixed (tau_mem_Om_atEveryPrime ku hp) hS fun s hs => mem_Fx_iff_forall_apply_eq.1 (le ⟨(hg_iff.1 hs.1).1, hs.2⟩) x hx,
    le_antisymm (inf_le_inf_left _ (Fx_le_Fx_of_subset sT)) (le_inf inf_le_left le), ?_, geo S T k n a b hS st fT le ha id fx fun x => ⟨?_, fun h => ?_⟩⟩
  · refine Ok_of_Sl_completedRing_atEveryPrime M ev hp ku gm to' (.inr ⟨k6, rfl⟩) (fun x y => ⟨?_, fun h => ?_⟩) T fT (.inl rfl) (fun t ht a1 a2 => ?_) fun g hg a1 a2 => ?_
    · rintro ⟨s, hs, rfl, rfl⟩
      exact ⟨(apply_tau_eq_iff_pow_dvd (K.1 s hs.1).1 k).1 ((mT s).1 hs.2).1, (apply_zeta_eq_iff_pow_dvd_chi_sub_one s k).1 ((mT s).1 hs.2).2.1⟩
    · obtain ⟨s, h1, h2, h3, -⟩ := sur x y h.1 h.2
      exact ⟨s, h1, h2, h3⟩
    · exact completedRing_splitting_atEveryPrime ku hp hS st ha id (fun s hs => (hg_iff.1 hs).1) le_rfl (fun g hg => conj_mem_iff_mem_of_mem_group_atEveryPrime ku hp hg) (le_inf inf_le_left le) inf_le_left (fun s hs => h_le_g hs.1)
        (fun s hs => ⟨1, one_mem _, by simpa using hs⟩) ht.1 (fun s hs => fx s (hs.elim (·.2) (· ▸ ht.2))) (((p0 p X hp c k).1 t ht.1 a1).1 a2)
    · refine completedRing_splitting_atEveryPrime ku hp hS st ha id (K := c.G ⊓ X.PointwiseFixingSubgroup T ⊓ X.χ.ker) (K' := X.PointwiseFixingSubgroup {c.τ k} ⊓ X.χ.ker) (fun s hs => (hg_iff.1 hs).1) le_rfl (fun g hg => conj_mem_iff_mem_of_mem_group_atEveryPrime ku hp hg)
        (fun s hs => ⟨⟨h_le_g hs.1, le hs⟩, ((K.1 s (h_le_g hs.1)).2.1.1 hs.1).2⟩) (fun s hs => ⟨Fx_le_Fx_of_subset (Set.singleton_subset_iff.2 (.inl rfl)) hs.1.2, hs.2⟩) (fun s hs => hs.1.1)
        (fun s hs => ?_) hg.1 (fun s hs => fx s (hs.elim (·.1.2) (· ▸ hg.2))) ((p0 p X hp c k).2 g hg.1 (by omega) a1 a2)
      have e := mem_Fx_iff_forall_apply_eq.1 hs.1 _ rfl
      have sG : s ∈ c.G := mem_chartGroup_iff_fixes_coord.2 (by rw [← tau_add_pow_prime_pow_eq_tau c 0 k, zero_add, map_pow, e])
      obtain ⟨u, h1, h2, h3, -⟩ := sur _ 1 ((apply_tau_eq_iff_pow_dvd (K.1 s sG).1 k).1 e) (by simp)
      exact ⟨u, ⟨h1, Units.ext h3⟩, inv_mul_mem_of_kappa_eq_of_chi_eq_atEveryPrime ku hp h1.1 sG h2 ((Units.ext h3 : X.χ u = 1).trans (Eq.symm hs.2))⟩
  · rintro ⟨s, hs, rfl⟩
    exact (apply_tau_eq_iff_pow_dvd (K.1 s hs.1).1 k).1 (mem_Fx_iff_forall_apply_eq.1 hs.2 _ (.inl (.inl rfl)))
  · obtain ⟨s, h1, h2, -, h4⟩ := sur x 1 h (by simp)
    exact ⟨s, ⟨h1.1, mem_Fx_iff_forall_apply_eq.2 fun z hz => hz.elim (mem_Fx_iff_forall_apply_eq.1 h1.2 z) (mem_Fx_iff_forall_apply_eq.1 (h4 rfl) z)⟩, h2⟩

end ProPGrothendieck.SenTheoryCharts
