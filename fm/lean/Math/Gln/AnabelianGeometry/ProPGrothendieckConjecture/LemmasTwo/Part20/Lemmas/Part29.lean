import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.VertexCochainGluing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part32

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {k : ℕ} {G : CuspidalGraphOfGroups Q k 0} {O : Subgroup Q}
theorem tree_function_const_of_continuous_at_vertex [CompactSpace Q] [TotallyDisconnectedSpace Q] (hC : G.Conn p) (o : IsOpen (O : Set Q)) {Z : Type} [TopologicalSpace Z] [T1Space Z] (Φ : Fin (G.r + 1) → Q → Z)
    (h1 : ∀ v f, ∀ d ∈ G.D v, Φ v (f * d) = Φ v f) (h2 : ∀ e f, Φ (G.vo e) (f * G.t e) = Φ (G.vt e) f) (v0) (hc : Continuous fun u : O => Φ v0 u) (v f) : Φ v f = Φ v0 1 := by
  by_contra ne
  have W : IsOpen ((fun u : O => Φ v0 u) ⁻¹' {Φ v f}ᶜ) := isOpen_compl_singleton.preimage hc
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.isOpenMap_subtype_val _ W) ⟨1, Ne.symm ne, rfl⟩
  let I (Ψ : Fin (G.r + 1) → Q → Prop) : Prop := (∀ v f, ∀ d ∈ G.D v, Ψ v (f * d) ↔ Ψ v f) ∧ ∀ e f, Ψ (G.vo e) (f * G.t e) ↔ Ψ (G.vt e) f
  let B (v) (f : Q) : Prop := ∀ Ψ, I Ψ → (∀ u ∈ M, Ψ v0 u) → Ψ v f
  have B1 : I B := ⟨fun v f d m => ⟨fun b Ψ i j => (i.1 v f d m).1 (b Ψ i j), fun b Ψ i j => (i.1 v f d m).2 (b Ψ i j)⟩,
    fun e f => ⟨fun b Ψ i j => (i.2 e f).1 (b Ψ i j), fun b Ψ i j => (i.2 e f).2 (b Ψ i j)⟩⟩
  have B2 : ∀ u ∈ M, ∀ v f, B v f → B v (u * f) := fun u m v f b Ψ i j => b (fun v f => Ψ v (u * f))
    ⟨fun v f d n => by simpa only [mul_assoc] using i.1 v (u * f) d n, fun e f => by simpa only [mul_assoc] using i.2 e (u * f)⟩ fun u' m' => j _ (mul_mem m m')
  classical
  have := hC (fun v f => if B v f then 1 else 0) (fun v => (IsLocallyConstant.iff_exists_open _).2 fun f => ⟨(· * f⁻¹) ⁻¹' M, M.isOpen.preimage (continuous_mul_const _), by simp [one_mem], fun f' m =>
      if_congr ⟨fun b => by simpa using B2 _ (inv_mem m) v f' b, fun b => by simpa using B2 _ m v f b⟩ rfl rfl⟩)
    (fun v f d m => by simp only [B1.1 v f d m]) (fun e f => by simp only [B1.2 e f]) v v0 f 1
  rw [if_pos (show B v0 1 from fun Ψ _ j => j 1 (one_mem _))] at this
  have b : B v f := by_contra fun n => zero_ne_one ((if_neg n).symm.trans this)
  exact b (fun v' f' => Φ v' f' ≠ Φ v f) ⟨fun v f d m => by simp only [h1 v f d m], fun e f => by simp only [h2]⟩ (fun u m => by
    obtain ⟨u', a, rfl⟩ := hM m
    exact a) rfl
omit [IsTopologicalGroup Q] in
theorem exists_edge_at_vertex₃ (hC : G.Conn p) (k0 : 0 < k) (v) : ∃ e, v = G.vt e ∨ v = G.vo e := by
  by_contra n
  simp only [not_exists, not_or] at n
  have := hC (fun w _ => if w = v then 1 else 0) (fun _ => IsLocallyConstant.const _) (fun _ _ _ _ => rfl) (fun e _ => by rw [if_neg fun h => (n e).2 h.symm, if_neg fun h => (n e).1 h.symm]) v (G.vt ⟨0, k0⟩) 1 1
  rw [if_pos rfl, if_neg fun h => (n _).1 h.symm] at this
  exact one_ne_zero this
omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem mv_mem {D : Subgroup Q} {g y : Q} : y ∈ O ⊓ D.map (MulAut.conj g).toMonoidHom ↔ y ∈ O ∧ g⁻¹ * y * g ∈ D :=
  and_congr_right fun _ => ⟨by rintro ⟨d, m, rfl⟩; simpa [mul_assoc] using m, fun m => ⟨_, m, by simp [mul_assoc]⟩⟩
omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem commMonoid_hom_conj_eq {A : Type} [CommMonoid A] (χ : O →* A) (a z : O) : χ (a * z * a⁻¹) = χ z := by
  rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
theorem mv_S [CompactSpace Q] (o : IsOpen (O : Set Q)) (tf : ∀ d : Q, IsOfFinOrder d → d = 1) (c1 : ∀ e, G.c e ≠ 1) :
    ∃ (n : ℕ) (S : Finset O), (∀ q g : Q, g * q ^ n * g⁻¹ ∈ O) ∧ (∀ y ∈ S, y ≠ 1 ∧ ∃ i g, g * y.1 * g⁻¹ ∈ Cyc (G.c i)) ∧
      ∀ e g (z : O), z.1 = g * G.c e ^ n * g⁻¹ → ∀ (A : Type) [CommRing A] (χ : O →* A), χ z - 1 ∣ ∏ y ∈ S, (χ y - 1) := by
  classical
  have := O.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (Q ⧸ O)
  have := Subgroup.finiteIndex_of_finite_quotient (H := O)
  have n0 : O.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  generalize hN : O.normalCore.index = n at n0
  have hn : ∀ q g : Q, g * q ^ n * g⁻¹ ∈ O := fun q g => Subgroup.normalCore_le _ ((Subgroup.normalCore_normal _).conj_mem _ (hN ▸ Subgroup.pow_index_mem _ q) g)
  refine ⟨n, Finset.univ.image fun z : Fin k × (Q ⧸ O) => ⟨z.2.out⁻¹ * G.c z.1 ^ n * z.2.out⁻¹⁻¹, hn _ _⟩, hn, fun y m => ?_, fun e g z hz A _ χ => ?_⟩
  · obtain ⟨⟨e, x⟩, -, rfl⟩ := Finset.mem_image.1 m
    refine ⟨fun h => c1 e (tf _ (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero n0, ?_⟩)), e, x.out, ?_⟩
    · exact conj_eq_one_iff.1 (congrArg Subtype.val h)
    · simpa [mul_assoc, Cyc] using Subgroup.le_topologicalClosure _ (Subgroup.npow_mem_zpowers (G.c e) n)
  · obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul O g⁻¹
    rw [← commMonoid_hom_conj_eq χ a⁻¹ z]
    exact Finset.dvd_prod_of_mem (fun y => χ y - 1) (Finset.mem_image.2 ⟨(e, ((g⁻¹ : Q) : Q ⧸ O)), Finset.mem_univ _, Subtype.ext (by simp [ha, hz, mul_assoc])⟩)
theorem mv_two [CompactSpace Q] [TotallyDisconnectedSpace Q] {y : Fin 0 → Q} (hC : G.Conn p) (st : G.Str p y) (k0 : 0 < k) (o : IsOpen (O : Set Q)) {R : Type} [Field R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] (ψ : O →* R) (cψ : Continuous ψ) (n : ℕ) (hn : ∀ q g : Q, g * q ^ n * g⁻¹ ∈ O) (hψ : ∀ e g (z : O), z.1 = g * G.c e ^ n * g⁻¹ → ψ z ≠ 1) :
    MemberwiseBoundingCocycles ψ (LayerVertexGroups G O) ⊆ IR.TwistedCoboundaries ψ := by
  rintro c ⟨hz, hv⟩
  obtain ⟨cc, ca⟩ := IR.continuous_and_cocycle_of_mem_Zc₂ hz
  let Pl (v) (g : Q) (l : R) : Prop := ∀ y : O, g⁻¹ * y.1 * g ∈ G.D v → c y = l * (ψ y - 1)
  have ed := fun e => (SO.FiniteOrbits₃.edge_generator_eq_and_zpowers_mem st e).2 _ (Subgroup.npow_mem_zpowers (G.c e) n)
  have w1 : ∀ e g, ∃ z : O, g⁻¹ * z.1 * g ∈ G.D (G.vt e) ∧ (g * G.t e)⁻¹ * z.1 * (g * G.t e) ∈ G.D (G.vo e) ∧ ψ z ≠ 1 := fun e g =>
    ⟨⟨_, hn (G.c e) g⟩, by simpa [mul_assoc] using (ed e).1, by simpa [mul_assoc] using (ed e).2, hψ e g _ rfl⟩
  have wt : ∀ v g, ∃ z : O, g⁻¹ * z.1 * g ∈ G.D v ∧ ψ z ≠ 1 := fun v g => by
    obtain ⟨e, rfl | rfl⟩ := exists_edge_at_vertex₃ hC k0 v
    · exact (w1 e g).imp fun _ h => ⟨h.1, h.2.2⟩
    · obtain ⟨z, -, h, nz⟩ := w1 e (g * (G.t e)⁻¹)
      exact ⟨z, by simpa using h, nz⟩
  have un : ∀ v g l l', Pl v g l → Pl v g l' → l = l' := fun v g l l' a b => by
    obtain ⟨z, m, nz⟩ := wt v g
    exact mul_right_cancel₀ (sub_ne_zero.2 nz) ((a z m).symm.trans (b z m))
  have ex : ∀ v g, ∃ l, Pl v g l := fun v g => by
    obtain ⟨z, m, nz⟩ := wt v g
    refine ⟨c z / (ψ z - 1), fun y my => ?_⟩
    have := hv _ ⟨v, g, rfl⟩ y z (mv_mem.2 ⟨y.2, my⟩) (mv_mem.2 ⟨z.2, m⟩)
    rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.2 nz), this]
  choose Φ hΦ using ex
  have tr : ∀ v (a : O), Φ v a = ψ a * Φ v 1 - c a := fun v a => un v a _ _ (hΦ v a) fun y my => by
    have h := hΦ v 1 (a⁻¹ * y * a) (by simpa [mul_assoc] using my)
    have e1 := ca a (a⁻¹ * y * a)
    rw [show a * (a⁻¹ * y * a) = y * a by group, ca, h, show ψ (a⁻¹ * y * a) = ψ y by simpa using commMonoid_hom_conj_eq ψ a⁻¹ y] at e1
    linear_combination e1
  have key := tree_function_const_of_continuous_at_vertex hC o Φ (fun v f d m => un v f _ _ (fun y my => hΦ v (f * d) y (by simpa [mul_assoc] using (G.D v).mul_mem ((G.D v).mul_mem (inv_mem m) my) m)) (hΦ v f))
    (fun e f => by
      obtain ⟨z, a, b, nz⟩ := w1 e f
      exact mul_right_cancel₀ (sub_ne_zero.2 nz) ((hΦ _ _ z b).symm.trans (hΦ _ _ z a))) 0 (((cψ.mul continuous_const).sub cc).congr fun a => (tr 0 a).symm)
  refine Submodule.mem_span_singleton.2 ⟨Φ 0 1, funext fun a => ?_⟩
  have := (key 0 a).symm.trans (tr 0 a)
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination -this
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
