import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part38
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.QuotientByCuspPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {X : Mx (cy p K Ω) g n P E}
variable {ι : Ω →+* Qb p} (Y : LocalTripod X ι) {h : ℕ} {O : Subgroup P}
theorem k2_one {e} (a : (e, 1) ∈ PairsOverPlace X.π.toMonoidHom ι) : ∃ q, X.j q = e := (X.ex e).1 (AlgEquiv.ext fun y => ι.injective (a y))
theorem k2_rel {e e' σ} (a : (e, σ) ∈ PairsOverPlace X.π.toMonoidHom ι) (a' : (e', σ) ∈ PairsOverPlace X.π.toMonoidHom ι) (b : ActionSetCondition X e (Set.range Y.i)) (b' : ActionSetCondition X e' (Set.range Y.i)) : ∃ d, e = e' * X.j (Y.i d) := by
  have m : (e', σ)⁻¹ * (e, σ) ∈ pairsOverEmbedding X.π.toMonoidHom ι := mul_mem (inv_mem a') a
  rw [Prod.inv_mk, Prod.mk_mul_mk, inv_mul_cancel] at m
  obtain ⟨q, hq⟩ := k2_one m
  have c : X.j q ∈ k2N X (Set.range Y.i) := hq ▸ mul_mem (inv_mem b') b
  obtain ⟨d, rfl⟩ := Y.nm q fun d => (c _ _ (conj_relation_of_geometric X q _)).1 ⟨d, rfl⟩
  exact ⟨d, by rw [hq, mul_inv_cancel_left]⟩
theorem exists_leaf_conj_mem_of_normalizes {e e' σ} (a : (e, σ) ∈ PairsOverPlace X.π.toMonoidHom ι) (a' : (e', σ) ∈ PairsOverPlace X.π.toMonoidHom ι) (b : ActionSetCondition X e (Set.range Y.i)) (b' : ActionSetCondition X e' (Set.range Y.i)) {A} (c : ActionSetCondition X e' A) {x y}
    (k : ActionSendsTo X e x y) (u : x ∈ A) : ∃ d, Y.i d * y * (Y.i d)⁻¹ ∈ A := by
  obtain ⟨d, hd⟩ := k2_rel Y (e := e⁻¹) (e' := e'⁻¹) (σ := σ⁻¹) ((pairsOverEmbedding X.π.toMonoidHom ι).inv_mem a) ((pairsOverEmbedding X.π.toMonoidHom ι).inv_mem a') ((k2N X _).inv_mem b) ((k2N X _).inv_mem b')
  obtain rfl : e' = X.j (Y.i d) * e := by rw [← inv_inv e, hd]; group
  exact ⟨d, (c _ _ (k2_cm X (conj_relation_of_geometric X _ _) k)).1 u⟩
theorem k2_gen (H : Subgroup Y.D) (c : IsClosed (H : Set Y.D)) (a : Y.c 0 ∈ H) (b : Y.c 1 ∈ H) (d : Y.D) : d ∈ H := by
  have o : Y.c 0 * (Y.c 1 * Y.c 2) = 1 := by
    have := Y.T.one
    simp only [CuspidalExtension.rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, one_mul, mul_one] at this
    exact this
  refine c.closure_subset_iff.2 ((Subgroup.closure_le H).2 ?_) (Y.T.dense d)
  rintro _ ((⟨i, -⟩ | ⟨i, -⟩) | ⟨i, rfl⟩)
  · exact i.elim0
  · exact i.elim0
  have : Y.c 2 ∈ H := (H.mul_mem_cancel_left b).1 ((H.mul_mem_cancel_left a).1 (o ▸ H.one_mem))
  fin_cases i
  exacts [a, b, this]
theorem k2_ab (l : Y.D →* PadicCoordinateGroup p h) (c : Continuous l) (d : Y.D) : ∃ x : ℤ_[p] × ℤ_[p], (fun j => x.1 * (l (Y.c 0)).toAdd j + x.2 * (l (Y.c 1)).toAdd j) = (l d).toAdd := by
  let H : Subgroup Y.D :=
    { carrier := {d | ∃ x : ℤ_[p] × ℤ_[p], (fun j => x.1 * (l (Y.c 0)).toAdd j + x.2 * (l (Y.c 1)).toAdd j) = (l d).toAdd}
      one_mem' := ⟨0, funext fun j => by simp⟩
      mul_mem' := fun ⟨x, a⟩ ⟨y, b⟩ => ⟨x + y, funext fun j => by rw [map_mul, toAdd_mul, ← a, ← b]; simp; ring⟩
      inv_mem' := fun ⟨x, a⟩ => ⟨-x, funext fun j => by rw [map_inv, toAdd_inv, ← a]; simp; ring⟩ }
  refine k2_gen Y H ?_ ⟨(1, 0), by simp⟩ ⟨(0, 1), by simp⟩ d
  exact (isCompact_range (f := fun (x : ℤ_[p] × ℤ_[p]) j => x.1 * (l (Y.c 0)).toAdd j + x.2 * (l (Y.c 1)).toAdd j) (by fun_prop)).isClosed.preimage (continuous_toAdd.comp c)
variable [Pf P] [Pf E]
theorem k2_line {ψ : O →* ℂ_[p]} (c : Continuous ψ) (le : Set.range Y.i ⊆ O) (n1 : ψ ⟨Y.i (Y.c 0), le ⟨_, rfl⟩⟩ ≠ 1) {A} (hz : VanishingCrossedHoms X ψ (Set.range Y.i ∪ A) ⊆ VanishingCrossedHoms X ψ O) {e} (m : e ∈ characterStabilizer₅ X ψ)
    (ra : ∀ x y, ActionSendsTo X e x y → x ∈ A → ∃ d, Y.i d * y * (Y.i d)⁻¹ ∈ A) (f) (a : f ∈ VanishingCrossedHoms X ψ A) : ∃ μ, IsEigenclass₂ X ψ f e μ := by
  let ρ : Y.D →* O := Y.i.toMonoidHom.codRestrict O fun d => le ⟨d, rfl⟩
  have cρ : Continuous ρ := Y.i.continuous.subtype_mk _
  have key : ∀ G ∈ crossedHomsVanishingInKernel ψ (A ∪ ⋃₀ CuspGroups₄ X.S), G (ρ (Y.c 0)) = 0 → G (ρ (Y.c 1)) = 0 → ∀ y, ψ y = 1 → G y = 0 := fun G u g0 g1 y o => by
    refine (hz ⟨u.1, ?_⟩).2 y (.inl y.2) o
    rintro ⟨y, w⟩ ((⟨d, rfl⟩ | v) | v) o
    · exact k2_gen Y ((crossedHomZeros₂ u.1).comap ρ) (isClosed_eq ((IR.mem_Zc_iff_continuous_cocycle.1 u.1).1.comp cρ) continuous_const) g0 g1 d
    exacts [u.2 _ (.inl v) o, u.2 _ (.inr v) o]
  obtain ⟨τ, t1, t2, t3⟩ := k2_tau m
  have a' : f ∘ τ ∈ crossedHomsVanishingInKernel ψ (A ∪ ⋃₀ CuspGroups₄ X.S) := by
    refine ⟨(k2_hc (B := ∅) (B' := ∅) τ t1 t2 (fun _ u => u) ⟨a.1, fun _ u => u.elim⟩).1, ?_⟩
    rintro y (u | u) o
    · obtain ⟨d, v⟩ := ra _ _ (t3 y) u
      have w := k2_cc a.1 (ρ d) (τ y) ((t2 y).trans o)
      rw [a.2 _ (.inl v) ((geometric_mem_characterStabilizer X (ψ := ψ) (ρ d)).2 (τ y) _ (conj_relation_of_geometric X _ _) |>.trans ((t2 y).trans o))] at w
      exact (mul_eq_zero.1 w.symm).resolve_left ((Group.isUnit _).map ψ).ne_zero
    · exact a.2 _ (.inr (mem_cusp_groups_of_conj X e _ _ (t3 y) u)) ((t2 y).trans o)
  have n0 : ψ (ρ (Y.c 0)) - 1 ≠ 0 := sub_ne_zero.2 n1
  have nf : ∀ G ∈ crossedHomsVanishingInKernel ψ (A ∪ ⋃₀ CuspGroups₄ X.S), ∃ G' ∈ crossedHomsVanishingInKernel ψ (A ∪ ⋃₀ CuspGroups₄ X.S), G' (ρ (Y.c 0)) = 0 ∧ ∀ y, ψ y = 1 → G' y = G y := fun G u =>
    ⟨_, sub_mem u (Submodule.smul_mem _ (G (ρ (Y.c 0)) / (ψ (ρ (Y.c 0)) - 1)) (k2_cob c _)), by simp [n0], fun y o => by simp [o]⟩
  obtain ⟨G, g1, g2, g3⟩ := nf f a
  obtain ⟨G', g1', g2', g3'⟩ := nf _ a'
  refine ⟨G' (ρ (Y.c 1)) / G (ρ (Y.c 1)), fun x y k o => ?_⟩
  obtain rfl : y = τ x := Subtype.ext (((conj_relation_iff_eq_action X).1 k).trans ((conj_relation_iff_eq_action X).1 (t3 x)).symm)
  by_cases z : G (ρ (Y.c 1)) = 0
  · rw [z, div_zero, zero_mul, ← g3 _ ((t2 x).trans o)]
    exact key G g1 g2 z _ ((t2 x).trans o)
  · have := key _ (sub_mem g1' (Submodule.smul_mem _ (G' (ρ (Y.c 1)) / G (ρ (Y.c 1))) g1)) (by simp [g2, g2']) (by simp [z]) x o
    rw [Pi.sub_apply, Pi.smul_apply, g3 x o, g3' x o] at this
    exact sub_eq_zero.1 this
theorem isClosed_k2N {A : Set P} (c : IsClosed A) : IsClosed (k2N X A : Set E) := by
  have : (k2N X A : Set E) = ⋂ x ∈ A, (fun e => KernelConj X e x) ⁻¹' A ∩ (fun e => KernelConj X e⁻¹ x) ⁻¹' A := Set.ext fun e => by
    rw [Set.mem_iInter₂]
    exact ⟨fun a x u => ⟨(a x _ ((conj_relation_iff_eq_action X).2 rfl)).1 u, (a _ x ((k2_ci X).1 ((conj_relation_iff_eq_action X).2 rfl))).2 u⟩,
      fun a x y k => ⟨fun u => (conj_relation_iff_eq_action X).1 k ▸ (a x u).1, fun u => (conj_relation_iff_eq_action X).1 ((k2_ci X).2 k) ▸ (a y u).2⟩⟩
  rw [this]
  exact isClosed_biInter fun x _ => (c.preimage (continuous_kernelConj_apply X continuous_id continuous_const)).inter (c.preimage (continuous_kernelConj_apply X continuous_inv continuous_const))
theorem k2_u1 (o : IsOpen (O : Set P)) {l : O →* PadicCoordinateGroup p h} (c : Continuous l) (M : ℕ) : ∀ᶠ e in 𝓝 (1 : E), ∀ ω : PadicCoordinateGroup p h →* ℂ_[p], ω ^ p ^ M = 1 → e ∈ characterStabilizer₅ X (ω.comp l) := by
  have a : ∀ᶠ x in 𝓝 (1 : O), ∀ i, (p : ℤ_[p]) ^ M ∣ (l x).toAdd i := eventually_all.2 fun i => by
    have t : Continuous fun x => ‖(l x).toAdd i‖ := ((continuous_apply i).comp (continuous_toAdd.comp c)).norm
    refine (t.continuousAt.eventually_lt (continuousAt_const (y := (p : ℝ) ^ (-(M : ℤ)))) ?_).mono fun x u => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 u.le)
    simpa using pow_pos (Nat.cast_pos.2 hp.out.pos : (0 : ℝ) < p) M
  have b := o.isOpenMap_subtype_val.image_mem_nhds a
  have t : Continuous fun z : E × P => KernelConj X z.1 z.2 * z.2⁻¹ := (continuous_kernelConj_apply X continuous_fst continuous_snd).mul continuous_snd.inv
  refine (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e y => ∃ x : O, (∀ i, (p : ℤ_[p]) ^ M ∣ (l x).toAdd i) ∧ x = KernelConj X e y * y⁻¹)
    fun y _ => (t.continuousAt (x := (1, y))).preimage_mem_nhds (t := Subtype.val '' {x : O | ∀ i, (p : ℤ_[p]) ^ M ∣ (l x).toAdd i}) (by
      change _ ∈ 𝓝 (KernelConj X 1 y * y⁻¹)
      rw [map_one, MulAut.one_apply, mul_inv_cancel]
      exact b)).mono fun e k ω w => ⟨fun x y u => ?_, fun x y u => ?_⟩
  · obtain ⟨z, -, v⟩ := k x trivial
    rw [(conj_relation_iff_eq_action X).1 u, ← eq_mul_inv_iff_mul_eq.1 v]
    exact (O.mul_mem_cancel_left z.2).symm
  · obtain ⟨z, s, v⟩ := k x trivial
    rw [show y = z * x from Subtype.ext (((conj_relation_iff_eq_action X).1 u).trans (eq_mul_inv_iff_mul_eq.1 v).symm), map_mul, MonoidHom.comp_apply, k2_kill w _ s, one_mul]
variable [NumberField K] [IsAlgClosure K Ω]
theorem k2_lift {H : Subgroup E} (c : IsClosed (H : Set E)) (a : ∀ᶠ σ in 𝓝 1, ∃ e ∈ H, (e, σ) ∈ PairsOverPlace X.π.toMonoidHom ι) {N} (u : N ∈ 𝓝 (1 : E)) : ∀ᶠ σ in 𝓝 1, ∃ e ∈ H, e ∈ N ∧ (e, σ) ∈ PairsOverPlace X.π.toMonoidHom ι := by
  let T := pairsOverEmbedding X.π.toMonoidHom ι ⊓ H.comap (.fst _ _)
  have : CompactSpace T := isCompact_iff_compactSpace.1 ((isClosed_pairsOverEmbedding ι X.π.continuous).inter (c.preimage continuous_fst)).isCompact
  let f : T →* padicAbsGaloisGroup p := (MonoidHom.snd _ _).comp T.subtype
  have o := isOpenMap_of_isOpen_range_of_compact f (continuous_snd.comp continuous_subtype_val) (f.range.isOpen_of_mem_nhds (a.mono fun σ ⟨e, m, k⟩ => ⟨⟨(e, σ), k, m⟩, rfl⟩))
  refine mem_of_superset (o.image_mem_nhds (x := 1) ((continuous_fst.comp continuous_subtype_val).continuousAt.preimage_mem_nhds u)) ?_
  rintro _ ⟨z, m, rfl⟩
  exact ⟨_, z.2.2, m, z.2.1⟩
theorem k2_u0 {W} (w : W ∈ 𝓝 (1 : padicAbsGaloisGroup p)) : ∃ U : OpenSubgroup E, (∀ q, X.j q ∈ U) ∧ (∀ z ∈ PairsOverPlace X.π.toMonoidHom ι, z.1 ∈ U → z.2 ∈ W) ∧ ∀ᶠ σ in 𝓝 1, ∀ e, (e, σ) ∈ PairsOverPlace X.π.toMonoidHom ι → e ∈ U := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have c := isClosed_pairsOverEmbedding ι (π := X.π.toMonoidHom) X.π.continuous
  have c1 := (((c.inter ((isOpen_interior (s := W)).isClosed_compl.preimage continuous_snd)).isCompact.image continuous_fst).isClosed).isOpen_compl
  obtain ⟨U, u1, u2⟩ := co_sep (H := X.j.toMonoidHom.range) (isCompact_range X.j.continuous) c1 (by
    rintro _ ⟨q, rfl⟩ ⟨⟨e, τ⟩, ⟨a, b⟩, rfl : e = _⟩
    obtain rfl : τ = 1 := AlgEquiv.ext fun x => congrFun ((OrbifoldSurfaceGroup.denseRange_of_isAlgClosed₂ p ι).equalizer (isometry_bar τ).continuous continuous_id (funext fun y =>
      (a y).symm.trans (congrArg ι (DFunLike.congr_fun ((X.ex _).2 ⟨q, rfl⟩) y)))) x
    exact b (mem_interior_iff_mem_nhds.2 w))
  refine ⟨U, fun q => u1 ⟨q, rfl⟩, fun z a b => interior_subset (not_not.1 fun k => u2 b ⟨z, ⟨a, k⟩, rfl⟩), ?_⟩
  have c2 := (((c.inter (U.isOpen.isClosed_compl.preimage continuous_fst)).isCompact.image continuous_snd).isClosed).isOpen_compl
  refine mem_of_superset (c2.mem_nhds ?_) fun σ k e a => not_not.1 fun b => k ⟨(e, σ), ⟨a, b⟩, rfl⟩
  rintro ⟨⟨e, τ⟩, ⟨a, b⟩, rfl : τ = _⟩
  obtain ⟨q, rfl⟩ := k2_one a
  exact b (u1 ⟨q, rfl⟩)
end ProPGrothendieck.MotivicMarkedExtensions.G
