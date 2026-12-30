import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Existence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.FiniteExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] {χ : Γ →* ℤ_[p]ˣ}
theorem Od_matrix {A n : Type} [Fintype n] [DecidableEq n] [NormedRing A] [IsUltrametricDist A] [MulSemiringAction Γ A] (h : TateSenOneVariable χ A) : TateSenOneVariable χ (Mx n A) where
  one := Mx.one_le h.one
  iso := Mx.iso h.iso
  con x := continuous_matrix fun i j => h.con (x i j)
  cc := h.cc
  tr U N := by
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := h.tr U N
    let f : A →+* Mx n A := Matrix.scalar n
    have e : ∀ s : Γ, s • f x = f (s • x) := fun s => Matrix.diagonal_map (smul_zero s)
    have := Subgroup.finiteIndex_of_finite_quotient (H := N.toSubgroup)
    refine ⟨f x, ⟨fun s hs => by rw [e, h1 s hs], ?_⟩, (Mx.le_iff _ (by positivity)).2 fun i j => ?_⟩
    · simp only [e]
      rw [← map_finsum f (Set.toFinite _), h2, map_one]
    · show ‖Matrix.diagonal (fun _ => x) i j‖ ≤ _
      rw [Matrix.diagonal_apply]; split_ifs <;> simp [h3]
  tb U := (h.tb U).imp fun M a => ⟨a.1, fun ε e => (a.2 ε e).imp fun _ b => ⟨b.1, b.2.1, b.2.2.1, Mx.sl (by linarith [a.1]) b.2.2.2⟩⟩
end
theorem exists_traceOne_norm_le {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [NormedRing E] [MulSemiringAction G E] (χ : G →* ℤ_[p]ˣ) (H : Subgroup G) (o : IsOpen (H : Set G)) {c : ℝ}
    (h : ∀ A B : Subgroup G, IsOpen (A : Set G) → A ≤ B → (∀ g ∈ B, ∀ h ∈ A, g * h * g⁻¹ ∈ A) → ∃ x : E, (∀ s ∈ A ⊓ χ.ker, s • x = x) ∧ ‖x‖ ≤ c ∧ ∃ Q : Finset G, (∀ q ∈ Q, q ∈ B ⊓ χ.ker) ∧
      (∀ g ∈ B ⊓ χ.ker, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ A) ∧ ∑ q ∈ Q, q • x = 1) (U N : OpenNormalSubgroup H) : ∃ x : E, T1 (U.toSubgroup ⊓ (χ.comp H.subtype).ker) N.toSubgroup x ∧ ‖x‖ ≤ c := by
  obtain ⟨x, x1, x2, Q, q1, q2, q3⟩ := h ((U ⊓ N).toSubgroup.map H.subtype) (U.toSubgroup.map H.subtype) (o.isOpenMap_subtype_val _ (U ⊓ N).isOpen)
    (Subgroup.map_mono fun s hs => hs.1) (by rintro _ ⟨g, -, rfl⟩ _ ⟨n, hn, rfl⟩; exact ⟨_, (U ⊓ N).isNormal'.conj_mem n hn g, rfl⟩)
  choose r r1 r2 using fun q : Q => (q1 q q.2).1
  have fx : ∀ s ∈ U.toSubgroup ⊓ (χ.comp H.subtype).ker ⊓ N.toSubgroup, s • x = x := fun s hs => x1 _ ⟨⟨s, ⟨hs.1.1, hs.2⟩, rfl⟩, hs.1.2⟩
  have k : ∀ q, ∀ s ∈ U, (r q)⁻¹ * s ∈ N.toSubgroup ↔ q.1⁻¹ * s.1 ∈ (U ⊓ N).toSubgroup.map H.subtype := fun q s hs => by
    rw [← r2 q]
    exact ⟨fun a => ⟨_, ⟨U.mul_mem (U.inv_mem (r1 q)) hs, a⟩, rfl⟩, fun ⟨y, a, b⟩ => (Subtype.ext b : y = (r q)⁻¹ * s) ▸ a.2⟩
  have rp : IsCosetRepresentativeSystem₂ (U.toSubgroup ⊓ (χ.comp H.subtype).ker) N.toSubgroup r := ⟨fun q => ⟨r1 q, (congrArg χ (r2 q)).trans (q1 q q.2).2⟩, fun s hs => by
    obtain ⟨q, a, b⟩ := q2 s.1 ⟨⟨s, hs.1, rfl⟩, hs.2⟩
    exact ⟨⟨q, a.1⟩, (k _ s hs.1).2 a.2, fun y hy => Subtype.ext (b _ ⟨y.2, (k _ s hs.1).1 hy⟩)⟩⟩
  refine ⟨x, ⟨fx, (trc_eq_sum_smul_of_representatives rp fx).trans ?_⟩, x2⟩
  rw [← q3, ← Finset.sum_coe_sort Q]
  exact Finset.sum_congr rfl fun q _ => congrArg (· • x) (r2 q)
theorem exists_character_near_one_and_Sl {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [NormedRing E] [MulSemiringAction G E] (χ : G →* ℤ_[p]ˣ) [CompactSpace G] [TotallyDisconnectedSpace G] (I : Subgroup G) (H : Subgroup I) (o : IsOpen (H : Set I))
    (tb : ∀ U : OpenSubgroup G, ∃ M : ℝ, ∀ ε > 0, ∃ g ∈ U.1 ⊓ I, χ g ≠ 1 ∧ ‖(χ g : ℤ_[p]) - 1‖ < ε ∧ KernelImageSplittingBound nb g (FixedElements₂ (U.1 ⊓ I ⊓ χ.ker) (Set.univ : Set E)) M) (U : OpenNormalSubgroup H) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ ε > 0, ∃ g ∈ U, χ g.1.1 ≠ 1 ∧ ‖(χ g.1.1 : ℤ_[p]) - 1‖ < ε ∧ KernelImageSplittingBound nb g (FixedElements₂ (U.toSubgroup ⊓ ((χ.comp I.subtype).comp H.subtype).ker) (Set.univ : Set E)) M := by
  obtain ⟨W, w1, w2⟩ := isOpen_induced_iff.1 (o.isOpenMap_subtype_val _ U.isOpen)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one w1 (show (1 : I) ∈ Subtype.val ⁻¹' W from w2 ▸ ⟨1, U.one_mem, rfl⟩)
  let i := I.subtype.comp H.subtype
  let V : OpenSubgroup G := ⟨U.toSubgroup.map i ⊔ N.toSubgroup, Subgroup.isOpen_mono le_sup_right N.isOpen⟩
  have k : ∀ s ∈ V.1 ⊓ I, ∃ u ∈ U, i u = s := fun s hs => by
    obtain ⟨_, ⟨u, hu, rfl⟩, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hs.1
    have m : (⟨n, (mul_mem_cancel_left u.1.2).1 hs.2⟩ : I) ∈ Subtype.val ⁻¹' W := hN hn
    rw [w2] at m
    obtain ⟨v, hv, e⟩ := m
    exact ⟨u * v, U.mul_mem hu hv, by rw [map_mul]; exact congrArg (i u * ·) (congrArg Subtype.val e)⟩
  have e : FixedElements₂ (V.1 ⊓ I ⊓ χ.ker) (Set.univ : Set E) = FixedElements₂ (U.toSubgroup ⊓ ((χ.comp I.subtype).comp H.subtype).ker) Set.univ := Set.ext fun x =>
    ⟨fun a => ⟨trivial, fun s hs => a.2 (i s) ⟨⟨Subgroup.mem_sup_left ⟨s, hs.1, rfl⟩, s.1.2⟩, hs.2⟩⟩, fun a => ⟨trivial, fun s hs => by
      obtain ⟨u, hu, rfl⟩ := k s hs.1
      exact a.2 u ⟨hu, hs.2⟩⟩⟩
  obtain ⟨M, hM⟩ := tb V
  refine ⟨max M 1, le_max_right _ _, fun ε h => ?_⟩
  obtain ⟨g, g1, g2, g3, sl⟩ := hM ε h
  obtain ⟨u, hu, rfl⟩ := k g g1
  rw [e] at sl
  refine ⟨u, hu, g2, g3, fun f hf N hN => ?_, sl.2⟩
  obtain ⟨a, a1, y, y1, e1, e2, e3, e4⟩ := sl.1 f hf N hN
  have : M * N ≤ max M 1 * N := mul_le_mul_of_nonneg_right (le_max_left _ _) ((norm_nonneg f).trans hN)
  exact ⟨a, a1, y, y1, e1, e2, le_trans e3 this, le_trans e4 this⟩
theorem Od_inertiaCyclotomicChar_of_isOpen {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (H : Subgroup (padicInertiaSubgroup p)) (o : IsOpen (H : Set (padicInertiaSubgroup p))) : TateSenOneVariable ((inertiaCyclotomicChar p).comp H.subtype) ℂ_[p] where
  one := by simp
  iso s := norm_padicAbsGalois_smul s.1.1
  con x := (continuous_padicAbsGalois_orbit x).comp (continuous_subtype_val.comp continuous_subtype_val)
  cc := inertiaCyclotomicChar_cont.comp continuous_subtype_val
  tr U N := (exists_traceOne_norm_le (inertiaCyclotomicChar p) H o (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_three_le p (by have := (Fact.out : p.Prime).two_le; omega) 1 one_pos) U N).imp fun _ h => ⟨h.1, by simpa using h.2⟩
  tb := exists_character_near_one_and_Sl padicCyclotomicChar (padicInertiaSubgroup p) H o (tb_holds₃ p hp)
section
variable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {Γ : Type} [Group Γ] [TopologicalSpace Γ] {χ : Γ →* ℤ_[p]ˣ} (cc : Continuous fun s => (χ s : ℤ_[p]))
  {E E' F : Type} [NormedRing E] [MulSemiringAction Γ E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E] [NormedRing E'] [MulSemiringAction Γ E'] [NormedAlgebra ℚ_[p] E']
  [IsUltrametricDist E'] [CompleteSpace E'] [NormedRing F] [MulSemiringAction Γ F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F] [CompleteSpace F]
omit [IsUltrametricDist E] [CompleteSpace E] [IsUltrametricDist F] [CompleteSpace F] in
theorem map_padic_smul_of_continuous (f : E →+* F) (c : Continuous f) (a : ℚ_[p]) (x : E) : f (a • x) = a • f x :=
  (Padic.denseRange_ratCast p).induction_on a (isClosed_eq (c.comp (by fun_prop)) (by fun_prop)) fun q => map_ratCast_smul f ℚ_[p] ℚ_[p] q x
include hp cc
omit [IsUltrametricDist F] [CompleteSpace F] in
theorem senOperator_map (o : ‖(1 : E)‖ ≤ 1) (f : E →+* F) (c : Continuous f) (e : ∀ (s : Γ) x, f (s • x) = s • f x) {u : Γ → E} {P A : E} (g : OdG χ u P A) : OdG χ (fun s => f (u s)) (f P) (f A) := by
  filter_upwards [g, lo_small hp cc A (δ := (p : ℝ)⁻¹) (inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos))] with s a b l hl
  rw [← e, ← map_mul, a l hl, map_mul, (ey_holds₂ p E hp o _ (b.2 l hl)).2 F f c, map_padic_smul_of_continuous f c]
theorem senOperator_mul (o : ‖(1 : F)‖ ≤ 1) {u v : Γ → F} {P A Q B : F} (g : OdG χ u P A) (g' : OdG χ v Q B) (c1 : ∀ s : Γ, Commute (v s) (s • P)) (c2 : Commute A Q) (c3 : Commute A B) :
    OdG χ (fun s => u s * v s) (P * Q) (A + B) := by
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  filter_upwards [g, g', lo_small hp cc A p0, lo_small hp cc B p0] with s a a' b b' l hl
  rw [smul_mul', (c1 s).mul_mul_mul_comm, a l hl, a' l hl, (c2.smul_left _).exp_left.mul_mul_mul_comm, smul_add,
    ((ex_holds₂ p F hp o).1 _ _ (b.2 l hl) (b'.2 l hl)).2.2 ((c3.smul_left _).smul_right _)]
end
end ProPGrothendieck.SenTheoryCharts
