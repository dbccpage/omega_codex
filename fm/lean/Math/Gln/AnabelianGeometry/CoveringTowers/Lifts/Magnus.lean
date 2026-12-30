import Gln.AnabelianGeometry.CoveringTowers.Crowell.Topology
import Gln.AnabelianGeometry.CoveringTowers.Lifts.Defs
import Gln.AnabelianGeometry.CoveringTowers.Surface.Demushkin
import Gln.AnabelianGeometry.CoveringTowers.Surface.Lyndon
import Gln.AnabelianGeometry.CoveringTowers.Unique.Koszul

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

namespace Lifts

open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T]
  {K : Crowell p T} {W W' : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [Group W'] [TopologicalSpace W'] [IsTopologicalGroup W']

namespace Marking

variable (m : Marking K W)

theorem isKernelMap :
    Unique.IsKernelMap m.ab.toMonoidHom ⊤ (fun t => Iwasawa.of p t - 1) m.coord where
  commute s _ t _ := .all s t
  map_mul := m.coord_mul _ _
  map_conj _ ha := (m.coord_conj _ _ ha).trans (by simp [sub_smul])

theorem ab_commutator (x y : W) : m.ab ⁅x, y⁆ = 1 := m.isKernelMap.proj_commutator trivial trivial

theorem coord_mul_inv {x y : W} (hx : m.ab x = 1) (hy : m.ab y = 1) :
    m.coord (x * y⁻¹) = m.coord x - m.coord y := by
  rw [m.coord_mul _ _ hx (by simpa), m.isKernelMap.map_inv hy, sub_eq_add_neg]

def preimage (N : Submodule (Iwasawa p T) K.module) : Subgroup W where
  carrier := {x | m.ab x = 1 ∧ m.coord x ∈ N}
  one_mem' := ⟨map_one _, m.isKernelMap.map_one ▸ N.zero_mem⟩
  mul_mem' hx hy := ⟨by simp [hx.1, hy.1], m.coord_mul _ _ hx.1 hy.1 ▸ N.add_mem hx.2 hy.2⟩
  inv_mem' hx := ⟨by simp [hx.1], m.isKernelMap.map_inv hx.1 ▸ N.neg_mem hx.2⟩

instance preimage_normal (N : Submodule (Iwasawa p T) K.module) : (m.preimage N).Normal :=
  ⟨fun x hx w => ⟨by simp [hx.1], m.coord_conj w x hx.1 ▸ N.smul_mem _ hx.2⟩⟩

theorem isClosed_ab_eq_one : IsClosed {x | m.ab x = 1} := by
  simp only [m.ab_eq_one]
  exact isClosed_derived_succ (⊤ : Subgroup W) 0

theorem isClosed_preimage (N : Submodule (Iwasawa p T) K.module) : IsClosed (m.preimage N : Set W) :=
  m.continuousOn.preimage_isClosed_of_isClosed m.isClosed_ab_eq_one (K.isClosed_submodule N)

theorem isFullKernelMap :
    Unique.IsFullKernelMap m.ab.toMonoidHom ⊤ (fun t => Iwasawa.of p t - 1) m.coord where
  toIsKernelMap := m.isKernelMap
  proj_surjective := m.ab_surjective
  surjective := m.coord_surjective
  generate N hN v := by
    obtain ⟨x, hx, rfl⟩ := m.coord_surjective v
    exact ((derived_one_le_iff (m.isClosed_preimage N)).2
      (fun x hx y hy => ⟨m.ab_commutator x y, hN x y hx hy⟩) ((m.ab_eq_one x).1 hx)).2

theorem exists_descend [CompactSpace W] [T2Space W'] (θ : W →ₜ* W') (hθ : Function.Surjective θ)
    (h : θ.toMonoidHom.ker ≤ m.preimage ⊥) :
    ∃ m' : Marking K W', (∀ x, m'.ab (θ x) = m.ab x) ∧ ∀ x, m.ab x = 1 → m'.coord (θ x) = m.coord x := by
  obtain ⟨f, hf⟩ : ∃ f : W' →ₜ* T, ∀ x, f (θ x) = m.ab x :=
    ⟨_, Profinite.descend_apply θ hθ m.ab fun x hx => (h hx).1⟩
  obtain ⟨q, hq⟩ : ∃ q : W' → K.module, ∀ x, m.ab x = 1 → q (θ x) = m.coord x := by
    choose s hs using hθ
    refine ⟨fun y => m.coord (s y), fun x hx => ?_⟩
    rw [← sub_eq_zero, ← m.coord_mul_inv (by rwa [← hf, hs, hf]) hx]
    exact (h (by simp [hs])).2
  have hker (y : W') : f y = 1 ↔ y ∈ derived (⊤ : Subgroup W') 1 := by
    rw [← map_derived_top θ hθ]
    obtain ⟨x, rfl⟩ := hθ y
    exact ⟨fun hx => ⟨x, (m.ab_eq_one x).1 (hf x ▸ hx), rfl⟩,
      fun ⟨z, hz, e⟩ => e ▸ (hf z).trans ((m.ab_eq_one z).2 hz)⟩
  refine ⟨⟨f, fun t => ?_, hker, q, continuousOn_iff_isClosed.2 fun C hC => ?_,
    hθ.forall₂.2 fun x y hx hy => ?_, fun v => ?_, hθ.forall₂.2 fun w x hx => ?_⟩, hf, hq⟩
  · obtain ⟨x, rfl⟩ := m.ab_surjective t
    exact ⟨_, hf x⟩
  · refine ⟨_, θ.continuous.isClosedMap _
      (m.continuousOn.preimage_isClosed_of_isClosed m.isClosed_ab_eq_one hC),
      Set.ext <| hθ.forall.2 fun x => and_congr_left fun hx => ?_⟩
    replace hx := (hf x).symm.trans hx
    exact ⟨fun hC => ⟨x, ⟨hx, Set.mem_of_eq_of_mem (s := C) (hq x hx).symm hC⟩, rfl⟩,
      fun ⟨z, hz, e⟩ => e ▸ Set.mem_of_eq_of_mem (s := C) (hq z hz.1) hz.2⟩
  · rw [hf] at hx hy
    rw [← map_mul, hq _ (by simp [hx, hy]), hq x hx, hq y hy, m.coord_mul x y hx hy]
  · obtain ⟨x, hx, rfl⟩ := m.coord_surjective v
    exact ⟨θ x, (hf x).trans hx, hq x hx⟩
  · rw [hf] at hx
    rw [← map_inv, ← map_mul, ← map_mul, hq _ (by simp [hx]), hq x hx, hf, m.coord_conj w x hx]

end Marking

theorem exists_free_marking (K : Crowell p T) :
    ∃ m : Marking K (FreeProP p (Fin K.rank)), ∃ w ∈ m.preimage ⊥, fox m.ab w = K.relation := by
  classical
  have := K.isFree
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  obtain ⟨e, he⟩ := K.isBasis
  let π : FreeProP p (Fin K.rank) →ₜ* T := .comp e.symm (FreeProP.abelianize p _)
  have hπ : Function.Surjective π := e.symm.surjective.comp (FreeProP.abelianize_surjective p _)
  have hK : K.cycles = LinearMap.ker (Fox.boundary π) := by
    simp [Crowell.cycles, Fox.boundary, π, ← he]
  have hc {u} (hu : π u = 1) : fox π u ∈ K.cycles := by simp [hK, boundary_fox, hu]
  obtain ⟨q, hq⟩ : ∃ q : _ → K.module, ∀ {u} (hu : π u = 1), q u = K.mkQ ⟨_, hc hu⟩ :=
    ⟨fun u => if hu : π u = 1 then K.mkQ ⟨_, hc hu⟩ else 0, fun hu => by simp [hu]⟩
  obtain ⟨w, hw, hwK⟩ := exists_fox_eq hπ (v := K.relation) (hK.le K.sum_relation)
  refine ⟨⟨π, hπ, fun u => ?_, q, ?_, fun u v hu hv => ?_, K.mkQ_surjective.forall.2 fun v => ?_,
    fun u v hv => ?_⟩, w, ⟨hw, (hq hw).trans ((K.mkQ_eq_zero_iff _).2 ⟨1, by simp [hwK]⟩)⟩, hwK⟩
  · rw [← FreeProP.ker_abelianize]
    exact map_eq_one_iff _ e.symm.injective
  · exact continuousOn_iff_continuous_domRestrict.2 <| (K.continuous_mkQ.comp <|
      ((continuous_fox π).comp continuous_subtype_val).subtype_mk fun u => hc u.2).congr
        fun u => (hq u.2).symm
  · rw [hq hu, hq hv, hq (by simp [hu, hv]), ← map_add]
    exact congrArg _ (Subtype.ext (fox_mul_of_eq_one π hu v))
  · obtain ⟨u, hu, huv⟩ := exists_fox_eq hπ (hK.le v.2)
    exact ⟨u, hu, (hq hu).trans (congrArg _ (Subtype.ext huv))⟩
  · rw [hq hv, hq (by simp [hv]), ← map_smul]
    exact congrArg _ (Subtype.ext (fox_conj π u hv))

theorem exists_faithful_marking (K : Crowell p T) :
    ∃ (W : ProfiniteGrp.{0}) (m : Marking K W), m.Faithful ∧
      ∃ x : Fin K.rank → W, (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ := by
  obtain ⟨m, -⟩ := exists_free_marking K
  have := Profinite.totallyDisconnectedSpace_quotient _ (m.isClosed_preimage ⊥)
  have hθ := Profinite.quotientMap_surjective (m.preimage ⊥)
  obtain ⟨m', hf, hq⟩ := m.exists_descend _ hθ (Profinite.ker_quotientMap _).le
  refine ⟨.of (_ ⧸ m.preimage ⊥), m', hθ.forall.2 fun x hx h => ?_, _,
    topologicallyGenerates_iff.1 ((FreeProP.topologicallyGenerates p _).range_comp _ hθ)⟩
  replace hx := (hf x).symm.trans hx
  exact (QuotientGroup.eq_one_iff x).2 ⟨hx, (hq x hx).symm.trans h⟩

theorem exists_surface_marking (K : Crowell p T) {g : ℕ} (hg : K.rank = 2 * g) :
    Nonempty (Marking K (SurfaceGroup p g)) := by
  have := K.isFree
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  obtain ⟨m, w, hw, hwK⟩ := exists_free_marking K
  have h₀ := (exponents_eq_zero_iff w).2 ((m.ab_eq_one w).1 hw.1)
  obtain ⟨θ, hθ, hker⟩ := exists_presentation_of_isUnit ((Fintype.card_fin _).trans hg) h₀ <|
    isUnit_quadraticPart m.ab_surjective (fun x => (m.ab_eq_one x).1) h₀ fun a ha => by
      rw [← K.span_relation, ← hwK] at ha
      exact (Ideal.span_le (I := (TwoSidedIdeal.span _).asIdeal)).2 TwoSidedIdeal.subset_span ha
  exact (m.exists_descend θ hθ (hker.trans_le (consequences_le (m.isClosed_preimage ⊥) hw))).nonempty

theorem exists_hasCyclicCohomology (K : Crowell p T) :
    ∃ s t : T, Unique.HasCyclicCohomology ℤ_[p] ((fun t => Iwasawa.of p t - 1) '' (⊤ : Subgroup T))
      (Iwasawa.of p s - 1) (Iwasawa.of p t - 1)
      (Iwasawa.augmentationIdeal p T • ⊤ : Submodule (Iwasawa p T) K.module) := by
  obtain ⟨i, j, hij⟩ := Fin.nontrivial_iff_two_le.2 (le_trans (by simp) K.four_le)
  exact ⟨K.basis i, K.basis j, Unique.hasCyclicCohomology K hij (fun l => ⟨K.basis l, trivial, rfl⟩)
    (Set.image_subset_iff.2 fun t _ => Iwasawa.of_sub_one_mem t)⟩

namespace Marking

theorem Faithful.eq_of_coord {m : Marking K W} (h : m.Faithful) {x y : W} (hx : m.ab x = 1)
    (hy : m.ab y = 1) (e : m.coord x = m.coord y) : x = y :=
  mul_inv_eq_one.1 (h _ (by simp [hx, hy]) (by rw [m.coord_mul_inv hx hy, e, sub_self]))

theorem coord_commutator_sub (m : Marking K W) {x y x' y' : W} (hx : m.ab x' = m.ab x)
    (hy : m.ab y' = m.ab y) :
    m.coord ⁅x', y'⁆ - m.coord ⁅x, y⁆ = (Iwasawa.of p (m.ab x) - 1) • m.coord (y' * y⁻¹) -
      (Iwasawa.of p (m.ab y) - 1) • m.coord (x' * x⁻¹) := by
  have := m.isKernelMap.commutator_mul_mul (x := x) (y := y) (a := x' * x⁻¹) (b := y' * y⁻¹)
    trivial trivial (by simp [hx]) (by simp [hy])
  rwa [inv_mul_cancel_right, inv_mul_cancel_right, add_sub_assoc, ← sub_eq_iff_eq_add'] at this

theorem coord_commutator_sub_mem (m : Marking K W) {x y x' y' : W} (hx : m.ab x' = m.ab x)
    (hy : m.ab y' = m.ab y) : m.coord ⁅x', y'⁆ - m.coord ⁅x, y⁆ ∈
      Iwasawa.augmentationIdeal p T • (⊤ : Submodule (Iwasawa p T) K.module) :=
  m.coord_commutator_sub hx hy ▸ sub_mem (Submodule.smul_mem_smul (Iwasawa.of_sub_one_mem _) trivial)
    (Submodule.smul_mem_smul (Iwasawa.of_sub_one_mem _) trivial)

theorem Faithful.eq_of_commutator {m : Marking K W} (h : m.Faithful) {w x y : W}
    (hw : IsSMulRegular K.module (Iwasawa.of p (m.ab w) - 1)) (hxy : m.ab x = m.ab y)
    (e : m.coord ⁅w, x⁆ = m.coord ⁅w, y⁆) : x = y :=
  mul_inv_eq_one.1 <| h _ (by simp [hxy]) <| hw <| by
    simpa [e, m.isKernelMap.map_one] using (m.coord_commutator_sub (x := w) rfl hxy).symm

theorem continuous_coord_commutator (m : Marking K W) (w : W) : Continuous fun x : W => m.coord ⁅w, x⁆ :=
  m.continuousOn.comp_continuous (by fun_prop : Continuous fun x => w * x * w⁻¹ * x⁻¹)
    (m.ab_commutator w)

theorem exists_isHom [CompactSpace W'] (m : Marking K W) (m' : Marking K W') (h : m'.Faithful) :
    ∃ j, m.IsHom m' j := by
  have := K.isFree
  have := IsFree.t2Space p T
  obtain ⟨s, t, H⟩ := exists_hasCyclicCohomology K
  obtain ⟨φ, hφ : ∀ x, m'.ab (φ x) = m.ab x, hmul, c, hc⟩ := Unique.exists_approximate_hom
    (s₁ := s) (s₂ := t) m.isFullKernelMap m'.isFullKernelMap trivial trivial H
    fun y y' (e : m.ab y = m'.ab y') => ⟨DistribSMul.toLinearMap _ _ (Iwasawa.of p (m.ab y)), 1,
      fun _ => Submodule.smul_mem _ _, fun a ha => by simp [m.coord_conj y a ha],
      fun a ha => by simp [m'.coord_conj y' a ha, e]⟩
  let j : W →* W' := .mk' φ fun x y => (mul_inv_eq_one.1 (h _ (by simp [hφ]) (hmul x y))).symm
  have hj (x y : W) : m'.coord ⁅φ x, φ y⁆ = c • m.coord ⁅x, y⁆ :=
    (congrArg _ (map_commutatorElement j x y).symm).trans (hc _ (m.ab_commutator x y))
  refine ⟨⟨j, continuous_of_isClosed_graph (f := φ) ?_⟩, hφ, c, hc⟩
  obtain ⟨w, rfl⟩ := m.ab_surjective s
  have : φ.graph = {z | m.ab z.1 = m'.ab z.2 ∧ c • m.coord ⁅w, z.1⁆ = m'.coord ⁅φ w, z.2⁆} := by
    simp only [← hφ, ← hj]
    exact Set.ext fun z => ⟨fun (e : φ z.1 = z.2) => by simp [e],
      fun e => h.eq_of_commutator (hφ w ▸ H.regular.first) e.1 e.2⟩
  exact this ▸ (isClosed_eq m.ab.continuous.fst' m'.ab.continuous.snd').and
    (isClosed_eq ((m.continuous_coord_commutator w).fst'.const_smul c)
      (m'.continuous_coord_commutator _).snd')

variable {m : Marking K W} {m' : Marking K W'} {j j' : W →ₜ* W'}

theorem IsHom.surjective (hj : m.IsHom m' j) (h : m'.Faithful) : Function.Surjective j := fun y => by
  obtain ⟨c, hc⟩ := hj.coord
  obtain ⟨x, hx⟩ := m.ab_surjective (m'.ab y)
  obtain ⟨a, ha, e⟩ := m.coord_surjective (c⁻¹.val • m'.coord (y * (j x)⁻¹))
  refine ⟨a * x, (map_mul ..).trans (eq_mul_inv_iff_mul_eq.1 ?_)⟩
  exact h.eq_of_coord ((hj.ab a).trans ha) (by simp [hj.ab, hx]) (by simp [hc a ha, e, smul_smul])

theorem IsHom.existsUnique_conj (hj : m.IsHom m' j) (hj' : m.IsHom m' j') (h : m'.Faithful) :
    ∃! z, m'.ab z = 1 ∧ ∀ x, j' x = z * j x * z⁻¹ := by
  obtain ⟨s, t, H⟩ := exists_hasCyclicCohomology K
  obtain ⟨x₁, rfl⟩ := m.ab_surjective s
  obtain ⟨x₂, rfl⟩ := m.ab_surjective t
  obtain ⟨c, hc⟩ := hj.coord
  obtain ⟨c', hc'⟩ := hj'.coord
  have hab (x : W) : m'.ab (j' x) = m'.ab (j x) := by rw [hj.ab, hj'.ab]
  have hsub (x y : W) :
      m'.coord ⁅j' x, j' y⁆ - m'.coord ⁅j x, j y⁆ = (c' - c : ℤ_[p]) • m.coord ⁅x, y⁆ := by
    simp only [← map_commutatorElement, hc _ (m.ab_commutator x y), hc' _ (m.ab_commutator x y),
      sub_smul]
  have hcc : (c' - c : ℤ_[p]) = 0 := by
    let f : Module.End (Iwasawa p T) K.module := (c' - c : ℤ_[p]) • LinearMap.id
    have := m.isFullKernelMap.generate (.comap f (Iwasawa.augmentationIdeal p T • ⊤)) fun x y _ _ => by
      simpa [f, hsub] using m'.coord_commutator_sub_mem (hab x) (hab y)
    exact H.faithful _ (by simpa [f] using this)
  have cocycle (x : W) := (m'.coord_commutator_sub (hab x₁) (hab x)).symm
  simp only [hsub, hcc, zero_smul, sub_eq_zero, hj.ab] at cocycle
  obtain ⟨v, hv⟩ := H.regular.second _ _ (cocycle x₂)
  have key {z : W'} (hz : m'.ab z = 1) (x : W) :
      m'.coord ⁅z, j x⁆ = (Iwasawa.of p (m.ab x) - 1) • -m'.coord z := by
    simpa [m'.isKernelMap.map_one, hj.ab] using
      m'.coord_commutator_sub (x := 1) (x' := z) (y := j x) (by simpa) rfl
  obtain ⟨z, hz, e⟩ := m'.coord_surjective (-v)
  refine ⟨z, ⟨hz, fun x => mul_right_cancel (b := (j x)⁻¹) ?_⟩, fun z' hz' => ?_⟩
  · refine h.eq_of_coord (by simp [hab]) (m'.ab_commutator z (j x)) (H.regular.first ?_)
    beta_reduce
    rw [cocycle, hv, ← commutatorElement_def, key hz, e, neg_neg, smul_comm]
  · rw [hz'.2, ← commutatorElement_def, key hz'.1] at hv
    exact h.eq_of_coord hz'.1 hz (by rw [e, ← H.regular.first hv, neg_neg])

end Marking

end Lifts

end MainClauses.AnabelianReciprocity.Tower
