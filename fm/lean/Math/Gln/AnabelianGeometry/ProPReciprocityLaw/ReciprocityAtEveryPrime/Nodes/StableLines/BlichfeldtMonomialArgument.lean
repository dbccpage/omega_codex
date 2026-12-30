import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Clifford
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GaloisActionOnPuncturedCurveGroup
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.StableLines.TorelliPowerCommutators
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.PuncturedSurfaceGroups

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Lines
open Filter Topology Module Forms.Rigidity Forms.Moduli
open Density.Clifford (stabilizer)
open Density.Torelli (apply_eq_of_fixesClass)
open scoped commutatorElement Nat

namespace Monomial

section
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {σ : Representation k G V} {v : V}

theorem mem_stabilizer_line {g : G} : g ∈ stabilizer σ (k ∙ v) ↔ ∃ c : k, σ g v = c • v :=
  (Submodule.span_singleton_le_iff_mem v ((k ∙ v).comap (σ g))).trans (by simp [Submodule.mem_span_singleton, eq_comm])

theorem exists_weightSpace {A : Subgroup G} [hA : A.Normal] (ne : v ≠ 0) (h : A ≤ stabilizer σ (k ∙ v)) :
    ∃ W : Submodule k V, v ∈ W ∧ (∀ w ∈ W, A ≤ stabilizer σ (k ∙ w)) ∧ ∀ g, g ^ (finrank k V ^ 2)! ∈ stabilizer σ W := by
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one k ne
  choose c hc using fun a : A => mem_stabilizer_line.1 (h a.2)
  have coefficient (a) : c a = f (σ a v) := by simp [hc, hf]
  let χ (x : G) : A →* k := .comp ⟨⟨c, by simp [coefficient, hf]⟩, fun a b =>
    (coefficient _).trans (by simp [hc, hf, mul_comm])⟩ (MulAut.conjNormal x).toMonoidHom
  let W := ⨅ a : A, End.eigenspace (σ a) (c a)
  have mem {w} : w ∈ W ↔ ∀ a : A, σ a w = c a • w := by simp [W]
  have keeps {x y} (e : χ (x * y) = χ y) : x ∈ stabilizer σ W := fun w hw =>
    mem.2 <| (MulAut.conjNormal (x * y)).surjective.forall.2 fun a => by
      rw [show c (MulAut.conjNormal (x * y) a) = c (MulAut.conjNormal y a) from DFunLike.congr_fun e a, ← map_smul, ← mem.1 hw]
      simp
  refine ⟨W, mem.2 hc, fun w hw a ha => mem_stabilizer_line.2 ⟨_, mem.1 hw ⟨a, ha⟩⟩, fun g => by_contra fun out => ?_⟩
  have injective : Function.Injective fun i : Fin (finrank k V ^ 2 + 1) => χ (g ^ i.1) := .of_lt_imp_ne fun i j lt e => by
    obtain ⟨d, hd⟩ := Nat.dvd_factorial (m := j.1 - i.1) (n := finrank k V ^ 2) (by omega) (by omega)
    rw [hd, pow_mul] at out
    exact out (pow_mem (keeps (y := g ^ i.1) (by rw [pow_sub_mul_pow g lt.le, e])) d)
  have : LinearIndependent k fun i : Fin (finrank k V ^ 2 + 1) =>
      (f ∘ₗ σ (g ^ i.1) ∘ₗ LinearMap.applyₗ (σ (g ^ i.1)⁻¹ v) : Dual k (End k V)) := by
    refine .of_comp (LinearMap.pi fun a : A => Dual.eval k _ (σ a)) ?_
    convert (linearIndependent_monoidHom A k).comp _ injective using 1
    ext i a
    simp [χ, coefficient, -map_pow]
  simpa [finrank_linearMap, sq] using this.fintype_card_le_finrank

variable [IsAlgClosed k]

theorem exists_line {K : Subgroup G} [K.Normal] [K.FiniteIndex] [Group.IsNilpotent (G ⧸ K)] (ne : v ≠ 0)
    (h : K ≤ stabilizer σ (k ∙ v)) : ∃ w ≠ 0, ∀ g, g ^ (finrank k V ^ 2)! ∈ stabilizer σ (k ∙ w) := by
  let A (w : V) := (stabilizer σ (k ∙ w)).normalCore
  obtain ⟨v, ⟨ne, le⟩, maximal⟩ := exists_maximalFor_of_wellFoundedGT (fun w => w ≠ 0 ∧ K ≤ A w)
    (fun w => (A w).map (QuotientGroup.mk' K)) ⟨v, ne, Subgroup.normal_le_normalCore.2 h⟩
  obtain ⟨W, mem, scalar, power⟩ := exists_weightSpace (σ := σ) ne (Subgroup.normalCore_le _)
  have : Nontrivial W := nontrivial_of_ne ⟨v, mem⟩ 0 (by simpa using ne)
  have central {g} (hg : g ∈ stabilizer σ W) (h : ∀ x : G, ⁅g, x⁆ ∈ A v) : g ∈ A v := by
    obtain ⟨c, hc⟩ := End.exists_eigenvalue ((σ g).restrict hg)
    obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
    have le' : A v ≤ A w := Subgroup.normal_le_normalCore.2 (scalar w w.2)
    rw [← Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' K).trans_le le)]
    refine maximal (j := w) ⟨by simpa using hw.2, le.trans le'⟩ (Subgroup.map_mono le') ⟨g, fun x => ?_, rfl⟩
    simpa [commutatorElement_def, mul_assoc] using mul_mem (inv_mem (scalar w w.2 (h x)))
      (mem_stabilizer_line (g := g).2 ⟨c, congrArg Subtype.val hw.apply_eq_smul⟩)
  have core (i) : ∀ g ∈ (stabilizer σ W).normalCore, (g : G ⧸ K) ∈ Subgroup.upperCentralSeries (G ⧸ K) i → g ∈ A v := by
    induction i with
    | zero => exact fun g _ h => le (by simpa using h)
    | succ i ih => exact fun g hg h => central (Subgroup.normalCore_le _ hg) fun x => ih _
                     (Subgroup.commutator_le_left _ ⊤ (Subgroup.commutator_mem_commutator hg trivial))
                     (Subgroup.mem_upperCentralSeries_succ_iff.1 h x)
  obtain ⟨i, hi⟩ := Group.IsNilpotent.nilpotent (G ⧸ K)
  exact ⟨v, ne, fun g => Subgroup.normalCore_le _ <|
    core i _ (fun x => by simpa only [conj_pow] using power (x * g * x⁻¹)) (hi.ge trivial)⟩

theorem exists_fixed {N : Subgroup G} (σ : Representation k N V) {K : Subgroup N} [K.Normal] [K.FiniteIndex]
    [Group.IsNilpotent (N ⧸ K)] (ne : v ≠ 0) (h : ∀ g ∈ K, ∃ c : k, σ g v = c • v) :
    ∃ w ≠ 0, ∀ g : N, g.1 ∈ powerCommutators (finrank k V ^ 2)! N → σ g w = w := by
  obtain ⟨w, ne, hw⟩ := exists_line ne fun g hg => mem_stabilizer_line.2 (h g hg)
  have fixed {a b} (ha : a ∈ stabilizer σ (k ∙ w)) (hb : b ∈ stabilizer σ (k ∙ w)) : σ ⁅a, b⁆ w = w := by
    obtain ⟨c, hc⟩ := mem_stabilizer_line.1 (inv_mem ha)
    obtain ⟨d, hd⟩ := mem_stabilizer_line.1 (inv_mem hb)
    have : σ a⁻¹ (σ b⁻¹ w) = σ b⁻¹ (σ a⁻¹ w) := by simp only [hc, hd, map_smul, smul_comm c d]
    simp [commutatorElement_def, this]
  have : powerCommutators (finrank k V ^ 2)! N ≤ ((MulAction.stabilizer _ w).comap σ.asGroupHom).map N.subtype :=
    powerCommutators_le_iff.2 fun a ha b hb => ⟨_, fixed (hw ⟨a, ha⟩) (hw ⟨b, hb⟩), rfl⟩
  exact ⟨w, ne, fun g hg => (Subgroup.mem_map_iff_mem N.subtype_injective).1 (this hg)⟩

end

variable {p : ℕ} [Fact p.Prime] {D J : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {z : J → D}
  (C : PuncturedCurve p z) (U : OpenNormalSubgroup D) {q : C.E → Prop}

theorem exists_level (h : ∀ᶠ e in 𝓝 1, q e) : ∃ N : OpenNormalSubgroup C.E, ∀ e,
    (∀ x : U.toSubgroup, C.incl ((C.act e x)⁻¹ * x) ∈ N) → ∃ f, q f ∧ ∀ x : U.toSubgroup, C.act f x = C.act e x := by
  have : Nonempty (OpenNormalSubgroup C.E) := ⟨⊤, Subgroup.normal_top⟩
  refine exists_subset_nhds_of_compactSpace (U := {e | ∃ f, q f ∧ ∀ x : U.toSubgroup, C.act f x = C.act e x})
    (V := fun N : OpenNormalSubgroup C.E => {e | ∀ x : U.toSubgroup, C.incl ((C.act e x)⁻¹ * x) ∈ N})
    (fun M N => ⟨M ⊓ N, fun _ h x => (h x).1, fun _ h x => (h x).2⟩) (fun N => ?_) (mem_nhdsSet_iff_forall.2 fun e he => ?_)
  · simp only [Set.ofPred_forall, map_mul, map_inv, C.incl_act]
    exact isClosed_iInter fun x => N.isClosed.preimage (by fun_prop)
  have one (x : U.toSubgroup) : C.act e x = x := C.isClosedEmbedding.injective <| eq_of_forall_mk_eq fun N => by
    rw [QuotientGroup.eq, ← map_inv, ← map_mul]
    exact Set.mem_iInter.1 he N x
  rw [← map_mul_right_nhds_one, mem_map]
  filter_upwards [h] with f hf using ⟨f, hf, by simp [one]⟩

variable [CompactSpace D] [TotallyDisconnectedSpace D]

theorem exists_subgroup (hU : IsProPGroup p U.toSubgroup) (h : ∀ᶠ e in 𝓝 1, q e) :
    ∃ (K : Subgroup (C.torelli U)) (_ : K.Normal), K.FiniteIndex ∧ Group.IsNilpotent (C.torelli U ⧸ K) ∧
      ∀ α ∈ K, ∃ e, q e ∧ C.levelAut U e = α := by
  have := Descent.Levels.compactSpace_openSubgroup U.toOpenSubgroup
  obtain ⟨N, hN⟩ := exists_level C U (h.and (C.eventually_coe_levelAut U))
  obtain ⟨V, hV⟩ : ∃ V : OpenNormalSubgroup U.toSubgroup, ∀ x, x ∈ V.toSubgroup ↔ C.incl x ∈ N.toSubgroup :=
    ⟨⟨N.toOpenSubgroup.comap (C.incl.comp U.toSubgroup.subtype) (C.isClosedEmbedding.continuous.comp continuous_subtype_val),
      N.isNormal'.comap _⟩, fun _ => .rfl⟩
  have keeps (α : C.torelli U) (x) : α.1 x ∈ V.toSubgroup ↔ x ∈ V.toSubgroup := α.2.1.elim fun e he => by
    rw [hV, hV, he, C.incl_act, N.isNormal'.mem_comm_iff, inv_mul_cancel_left]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : C.torelli U →* MulAut (U.toSubgroup ⧸ V.toSubgroup), ∀ α (x : U.toSubgroup), ψ α x = α.1 x :=
    ⟨.mk' (fun α => QuotientGroup.congr _ _ α.1 <| Subgroup.ext fun x => Subgroup.mem_map_equiv.trans (keeps α⁻¹ x))
      fun _ _ => MulEquiv.ext (QuotientGroup.forall_mk.2 fun _ => rfl), fun _ _ => rfl⟩
  refine ⟨ψ.ker, inferInstance, inferInstance, IsPGroup.isNilpotent (p := p) (QuotientGroup.forall_mk.2 fun α => ?_),
    fun α hα => ?_⟩
  · obtain ⟨k, hk⟩ := Burnside.exists_pow_eq_one (hU V) (β := ψ α) <|
      QuotientGroup.forall_mk.2 fun x => Burnside.mem_frattini (hU V) fun χ => χ.eq_iff.1 <| by
        rw [hψ]
        exact apply_eq_of_fixesClass (α.2.2 x) (χ.comp (QuotientGroup.mk' _))
          (((isLocallyConstant_mk V).comp χ).isClosed_fiber 1)
    exact ⟨k, (QuotientGroup.eq_one_iff (α ^ p ^ k)).2 ((ψ.map_pow _ _).trans hk)⟩
  obtain ⟨e, he⟩ := α.2.1
  obtain ⟨f, hf, eq⟩ := hN e fun x => he x ▸ (hV ((α.1 x)⁻¹ * x)).1
    (by rw [← QuotientGroup.eq, ← hψ, MonoidHom.mem_ker.1 hα, MulAut.one_apply])
  exact ⟨f, hf.1, MulEquiv.ext fun x => Subtype.ext (by rw [hf.2, eq, he])⟩

end Monomial

theorem exists_exponent {p : ℕ} [Fact p.Prime] {D J : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [TotallyDisconnectedSpace D] {z : J → D} (C : PuncturedCurve p z) (h : IsPuncturedGroup p z)
    (U : OpenNormalSubgroup D) : ∃ n > 0, ∀ᶠ t in generic p U.toSubgroup,
      HasNoInvariants t (powerCommutators n (C.torelli U)) → C.HasNoLineAt t := by
  have := Descent.Levels.compactSpace_openSubgroup U.toOpenSubgroup
  obtain ⟨k, x, -, hx⟩ := h.exists_isFreeBasis
  obtain ⟨y, hy⟩ := hx.nielsen_schreier_index_formula (U := U.toSubgroup) U.isOpen
  refine ⟨((k * U.toSubgroup.index) ^ 2)!, Nat.factorial_pos _, ?_⟩
  filter_upwards [eventually_isOpen_ker, hy.eventually_ne_one] with t ht ne none
  have := hy.finiteDimensional_cohomology ht
  have fixes (α : C.torelli U) : FixesCharacter t α.1 := ⟨PuncturedCurve.continuous_of_mem_monodromy α.2.1,
    fun y => apply_eq_of_fixesClass (α.2.2 y) t (t.ker.isClosed_of_isOpen ht)⟩
  constructor <;> intro v hv <;> by_contra v0 <;> obtain ⟨K, _, _, _, cover⟩ := Monomial.exists_subgroup C U hy.1 hv
  · obtain ⟨w, w0, hw⟩ := Monomial.exists_fixed (K := K)
      ⟨⟨fun α => memberAction t α.1, memberAction_one⟩, fun α β => memberAction_mul (fixes α) (fixes β)⟩ v0
      fun α hα => (cover α hα).elim fun e ⟨h, eq⟩ => by rwa [eq] at h
    rw [hy.finrank_member ht ne] at hw
    exact w0 (none.1.le (mem_fixedSpace.2 fun α hα => hw ⟨α, powerCommutators_le hα⟩ hα))
  · obtain ⟨w, w0, hw⟩ := Monomial.exists_fixed (K := K) ⟨⟨fun α => pullback t t α⁻¹.1, pullback_one⟩,
      fun α β => pullback_mul (fixes β⁻¹).1 (fixes α⁻¹).1 (fixes β⁻¹).2 (fixes α⁻¹).2⟩ v0
      fun α hα => (cover α⁻¹ (inv_mem hα)).elim fun e ⟨h, eq⟩ => by rwa [eq] at h
    rw [hy.finrank_cohomology ht ne] at hw
    exact w0 (none.2.le (mem_fixedSpace.2 fun α hα => hw ⟨α, powerCommutators_le hα⟩⁻¹ (Subgroup.inv_mem _ hα)))

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Lines
