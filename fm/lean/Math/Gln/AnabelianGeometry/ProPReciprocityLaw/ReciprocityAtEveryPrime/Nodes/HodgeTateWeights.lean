import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GaloisActionOnPuncturedCurveGroup
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.HodgeTateWeights.ClassesFromCompleteCurves
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.HodgeTateWeights.ChevalleyWeilBoundsForEigenforms
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.HodgeTateWeights.EquivariantHodgeTateMap
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.HodgeTateWeights.HodgeTateVectors

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open Filter Topology Module Matrix Descent Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism
open AnabelianReciprocityLaw.DeRham (AxSenTate act)
open scoped TensorProduct

attribute [local instance] Levels.compactSpace_openSubgroup

variable {p g n w : ℕ} [Fact p.Prime]

namespace BothWeights

section
variable {k K L G : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Group G] {S : Submodule k L}

theorem exists_relation (rank : finrank k S ∈ Set.Ioo 0 n) {y : Fin n → K ⊗[k] L} (mem : ∀ i, y i ∈ S.baseChange K) :
    ∃ c : Fin n → K, ∑ i, c i • y i = 0 ∧ ∃ i, c i ≠ 0 := by
  choose x hx using mem
  have := Module.finite_of_finrank_pos rank.1
  exact Fintype.not_linearIndependent_iff.1 fun h => rank.2.not_ge <| by
    simpa using (LinearIndependent.of_comp (v := x) (S.subtype.baseChange K)
      (by simpa only [Function.comp_def, hx] using h)).fintype_card_le_finrank

variable (K) in
theorem exists_tmul_ne_zero [CharZero K] (rank : 0 < finrank k S) (hn : n ≠ 0) : ∃ y ∈ S, n • (1 : K) ⊗ₜ[k] y ≠ 0 := by
  obtain ⟨y, hy, ne⟩ := S.ne_bot_iff.1 (by rintro rfl; simp at rank)
  exact ⟨y, hy, Nat.cast_smul_eq_nsmul K n ((1 : K) ⊗ₜ[k] y) ▸ smul_ne_zero (Nat.cast_ne_zero.2 hn) (by simpa using ne)⟩

theorem mem_baseChange_eigenforms {t r : L} {ρ : G →* L ≃ₐ[k] L} {ψ : G →* kˣ} {x : K ⊗[k] L}
    (mem : x ∈ (polar k t).baseChange K)
    (h : ∀ γ, (differentialFormAction t r (ρ γ)).baseChange K x = (ψ γ : k) • x) : x ∈ (eigenforms t r ρ ψ).baseChange K := by
  classical
  let κ (M : Type) [AddCommGroup M] [Module k M] := TensorProduct.equivFinsuppOfBasisLeft (N := M) (Module.Free.chooseBasis k K)
  have map {M : Type} [AddCommGroup M] [Module k M] (f : M →ₗ[k] L) x i : κ L (f.baseChange K x) i = f (κ M x i) := by
    induction x with
    | tmul => simp [κ]
    | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
  rw [← (κ L).symm_apply_apply x, TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  refine Submodule.sum_mem _ fun i _ => Submodule.tmul_mem_baseChange_of_mem _ (mem_eigenforms.2 ⟨?_, fun γ => ?_⟩)
  · obtain ⟨x, rfl⟩ := mem
    exact map (polar k t).subtype x i ▸ Subtype.prop _
  · rw [← map, h, map_smul, Finsupp.smul_apply]

end

variable {D J : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {z : J → D} {C : PuncturedCurve p z} {U U' : OpenNormalSubgroup D} {A : C.Filling U'} {ψ : Character p U.toSubgroup}

namespace HodgeTateMap
variable {t r : A.Y.F} (T : HodgeTateMap A.Y t r)

omit [CompactSpace D] in
theorem map_conj {β : A.Q → ℂ_[p]} (hβ : IsCharacter ⊤ β) (γ : D) :
    T.map (β ∘ A.conj γ⁻¹) = (differentialFormAction t r (A.deck γ)).baseChange ℂ_[p] (T.map β) := by
  rw [T.equivariant (A.deck γ) (A.lift γ) (A.conj γ) (A.continuous_conj γ) (A.lift_coe γ) (A.lift_smul γ)
    ⟨((continuousOn_univ.1 hβ.1).comp (A.continuous_conj γ⁻¹)).continuousOn, fun a _ b _ => by
      simp only [Function.comp_apply, map_mul, hβ.2 _ trivial _ trivial]⟩]
  congr 2 with y
  simp

variable {le : U'.toSubgroup ≤ U.toSubgroup} {f : Basis (Fin n) (PadicAlgCl p) (cohomology ψ)}
  {φ : Fin n → A.Q → PadicAlgCl p} (hφ : ∀ i, IsCharacter ⊤ (φ i))
  (descends : ∀ i x, φ i (A.q x) = (f i).1 (Subgroup.inclusion le x))
  (rank : finrank (PadicAlgCl p) (eigenforms t r (A.deck.comp U.toSubgroup.subtype) ψ⁻¹) ∈ Set.Ioo 0 n)
include T hφ descends rank

theorem exists_weight_zero : ∃ c : Fin n → ℂ_[p], HasWeight A.Y (∑ i, c i • (algebraMap _ ℂ_[p] ∘ φ i)) 0 := by
  have hβ i := isCharacter_algebraMap (hφ i)
  have mem i : T.map (algebraMap _ ℂ_[p] ∘ φ i) ∈ (eigenforms t r (A.deck.comp U.toSubgroup.subtype) ψ⁻¹).baseChange ℂ_[p] := by
    refine mem_baseChange_eigenforms (T.mem (hβ i)) fun γ => (T.map_conj (hβ i) γ).symm.trans ?_
    rw [← T.map.map_smul_of_tower]
    refine congrArg _ (funext (A.surjective.forall.2 fun x => ?_))
    simp only [Function.comp_apply, Pi.smul_apply, A.conj_q, descends]
    rw [Algebra.smul_def, ← map_mul, MonoidHom.inv_apply, ← map_inv ψ, ← (f i).2.2]
    rfl
  obtain ⟨c, zero, i, ne⟩ := exists_relation rank mem
  refine ⟨c, .inl ⟨rfl, (T.eq_zero_iff (.sum hβ c)).1 ?_, fun h => ne ?_⟩⟩
  · simpa only [map_sum, map_smul] using zero
  have := (U'.toSubgroup.subgroupOf U.toSubgroup).quotient_finite_of_isOpen (U'.isOpen.preimage continuous_subtype_val)
  refine (forall_dual_apply_eq_zero_iff (PadicAlgCl p) _).1 fun l => Fintype.linearIndependent_iff.1 f.linearIndependent
    (l ∘ c) (eq_zero_of_restrict (U'.toSubgroup.subgroupOf U.toSubgroup) _ fun x hx => ?_) i
  have := congrArg l (congrFun h (A.q ⟨x, hx⟩))
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, descends, smul_eq_mul, mul_comm (c _), ← Algebra.smul_def,
    map_sum, map_smul, Pi.zero_apply, map_zero] at this
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
    mul_comm (l _)]
  exact this

omit hφ in
theorem exists_weight_one [RiemannExistence] (h : IsProSurfaceGroup p g A.Q)
    (hψ : U'.toSubgroup.subgroupOf U.toSubgroup ≤ ψ.ker) :
    ∃ c : Fin n → ℂ_[p], HasWeight A.Y (∑ i, c i • (algebraMap _ ℂ_[p] ∘ φ i)) 1 := by
  let N := U'.toSubgroup.subgroupOf U.toSubgroup
  have hN : IsOpen (N : Set U.toSubgroup) := U'.isOpen.preimage continuous_subtype_val
  have := N.quotient_finite_of_isOpen hN
  have := Fintype.ofFinite (U.toSubgroup ⧸ N)
  obtain ⟨R, hR⟩ : ∃ R : End ℂ_[p] (A.Q → ℂ_[p]), ∀ β,
      R β = ∑ a : U.toSubgroup ⧸ N, (ψ a.out : PadicAlgCl p) • (β ∘ A.conj a.out.1⁻¹) :=
    ⟨∑ a : U.toSubgroup ⧸ N, (ψ a.out : PadicAlgCl p) • LinearMap.funLeft ℂ_[p] ℂ_[p] (A.conj a.out.1⁻¹),
      fun β => LinearMap.sum_apply ..⟩
  obtain ⟨y, hy, ne⟩ := exists_tmul_ne_zero ℂ_[p] rank.1 (Fintype.card_ne_zero (α := U.toSubgroup ⧸ N))
  obtain ⟨holomorphic, eigen⟩ := mem_eigenforms.1 hy
  obtain ⟨β, hβ, image⟩ := T.surjective holomorphic
  replace ne : T.map (R β) ≠ 0 := by
    have (γ : U.toSubgroup) : T.map ((ψ γ : PadicAlgCl p) • (β ∘ A.conj γ.1⁻¹)) = 1 ⊗ₜ y := by
      rw [T.map.map_smul_of_tower, T.map_conj hβ, image, LinearMap.baseChange_tmul, ← TensorProduct.tmul_smul]
      exact congrArg _ ((congrArg _ (eigen γ)).trans (smul_inv_smul (ψ γ) y))
    simpa only [hR, map_sum, this, Finset.sum_const, Finset.card_univ] using ne
  obtain ⟨e, b, dual⟩ := A.Y.exists_isDualBasis h.1 ⊤
  rw [← show ∑ j, β (e j) • (fun y => padic ℂ_[p] (b j y)) = β from
    funext fun y => (IsDualBasis.padic (P := .of A.Q) ℂ_[p] dual).eq_sum hβ y trivial] at ne
  simp only [map_sum, map_smul] at ne
  obtain ⟨j, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  have hb : IsCharacter ⊤ fun y => padic (PadicAlgCl p) (b j y) := (IsDualBasis.padic (P := .of A.Q) _ dual).2 j
  obtain ⟨F, hF⟩ := exists_corestriction hN hψ (fun x => padic _ (b j (A.q (Subgroup.subgroupOfEquivOfLe le x))))
    ((continuousOn_univ.1 hb.1).comp (A.continuous.comp (continuous_subtype_val.subtype_val.subtype_mk _)))
    fun x y => by rw [map_mul, map_mul]; exact hb.2 _ trivial _ trivial
  refine ⟨fun i => algebraMap _ _ (f.repr F i), .inr ⟨rfl, fun zero => right_ne_zero_of_smul ne ?_⟩⟩
  rw [← (T.eq_zero_iff (isCharacter_of_mem zero)).2 zero, hR]
  refine congrArg _ (funext (A.surjective.forall.2 fun x => ?_))
  have := congrArg (algebraMap _ ℂ_[p]) ((congrArg (·.1 (Subgroup.inclusion le x)) (f.sum_repr F)).trans (hF ⟨_, x.2⟩))
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    Function.comp_apply, descends, A.conj_q] at this ⊢
  rw [this]
  exact Finset.sum_congr rfl fun a _ => Algebra.smul_def ..

end HodgeTateMap

theorem IsRamified.exists_vector [RiemannExistence] [TotallyDisconnectedSpace D] (ramified : IsRamified z ψ)
    (tate : AxSenTate p) {k : ℕ} {x : Fin (k + 1) → D} (free : IsFreeBasis p x)
    (fillings : ∀ U' ≤ U, ∃ (A : C.Filling U') (g : ℕ), 2 ≤ g ∧ IsProSurfaceGroup p g A.Q)
    (isOpen : IsOpen (ψ.ker : Set U.toSubgroup)) (f : Basis (Fin n) (PadicAlgCl p) (cohomology ψ))
    (hn : n = k * U.toSubgroup.index) (hw : w ≤ 1) :
    ∃ v : Fin n → ℂ_[p], v ≠ 0 ∧ ∀ᶠ e in 𝓝 1, ∀ M : Matrix (Fin n) (Fin n) (PadicAlgCl p),
      (∀ i y, (f i).1 (C.levelAut U e y) = ∑ j, M i j * (f j).1 y) →
      M.map (algebraMap _ ℂ_[p]) *ᵥ (act (C.proj e) ∘ v) = cyclotomicValue (C.proj e) ^ w • v := by
  obtain ⟨U', sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U.isOpen.isOpenMap_subtype_val _ isOpen) ⟨1, ψ.ker.one_mem, rfl⟩
  have le : U'.toSubgroup ≤ U.toSubgroup := fun x hx => (sub hx).elim fun y h => h.2 ▸ y.2
  have hψ : U'.toSubgroup.subgroupOf U.toSubgroup ≤ ψ.ker := fun x hx =>
    (Subtype.val_injective.mem_set_image (a := x) (s := ψ.ker)).1 (sub hx)
  obtain ⟨A₀, g₀, hg₀, h₀⟩ := fillings U le_rfl
  obtain ⟨A, g, hg, h⟩ := fillings U' le
  obtain ⟨t, r, pencil⟩ := A.Y.exists_isCanonicalPencil hg h
  obtain ⟨T⟩ := nonempty_hodgeTateMap h A.Y pencil
  have rank := A.finrank_eigenforms A₀ le hg₀ h₀ h pencil ψ⁻¹ (fun x hx => inv_eq_one.2 (hψ hx)) (n := n) <| by
    rw [hn, mul_assoc, mul_comm U.toSubgroup.index, Subgroup.relIndex_mul_index le]
    exact two_mul_genus_le free A h
  choose φ hφ descends using fun i => ramified.exists_descent A le hψ (f i)
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℂ_[p], HasWeight A.Y (∑ i, c i • (algebraMap _ ℂ_[p] ∘ φ i)) w := by
    interval_cases w
    exacts [T.exists_weight_zero hφ descends rank, T.exists_weight_one descends rank h hψ]
  obtain ⟨v, ne, hv⟩ := BothWeights.exists_vector (P := .of A.Q) (Y := A.Y) tate h hg hφ hc
  refine ⟨v, ne, ?_⟩
  filter_upwards [Tendsto.eventually C.map_proj.le hv, A.eventually_conj _ univ_mem, C.eventually_coe_levelAut U,
    C.eventually_coe_levelAut U'] with e hv ⟨γ, _, conj⟩ coe coe' M hM
  refine hv M fun i => A.surjective.forall.2 fun x => ?_
  have := (hφ i).map_conj γ⁻¹ (A.Y.aut (C.proj e).toRingEquiv (A.q x))
  rw [inv_inv, ← conj, descends] at this
  refine this.symm.trans ?_
  simp only [descends, ← hM]
  exact congrArg _ (Subtype.ext ((coe' x).trans (coe (Subgroup.inclusion le x)).symm))

end BothWeights

open BothWeights in
theorem membersHaveBothWeights [RiemannExistence] (tate : AxSenTate p) (fillings : LevelsHaveFillings p) :
    MembersHaveBothWeights p := by
  intro D J _ _ _ _ _ z C h
  obtain ⟨k, x, -, free⟩ := h.exists_isFreeBasis
  filter_upwards [eventually_isRamified h, eventually_forall_le_atBot.2 (fillings D J z C h)] with U ramified fillings
  obtain ⟨_, level⟩ := free.nielsen_schreier_index_formula (U := U.toSubgroup) U.isOpen
  filter_upwards [ramified, eventually_isOpen_ker, level.eventually_ne_one] with t ramified ht ne r b τ hτ w hw
  let ψ : Character p U.toSubgroup := (Units.map (τ : PadicAlgCl p →* PadicAlgCl p)).comp t
  have ker x : ψ x = 1 ↔ t x = 1 := by simp [ψ, Units.ext_iff, -Units.val_eq_one]
  have hψ : IsOpen (ψ.ker : Set U.toSubgroup) := (Subgroup.ext ker : ψ.ker = t.ker) ▸ ht
  have := level.finiteDimensional_cohomology ht
  have := level.finiteDimensional_cohomology hψ
  have rank : r = k * U.toSubgroup.index := by rw [← level.finrank_member ht ne, finrank_eq_card_basis b, Fintype.card_fin]
  let f := b.dualBasis.map (evalEquiv (PadicAlgCl p) (cohomology t)).symm
  have mem i : τ ∘ (f i).1 ∈ cohomology ψ := by
    obtain ⟨continuous, out, add, conj⟩ := mem_cohomology.1 (f i).2
    simp only [mem_cohomology, Ne, ker, Function.comp_apply]
    exact ⟨hτ.continuous.comp continuous, fun x hx => by rw [out x hx, map_zero],
      fun x hx y hy => by rw [add x hx y hy, map_add], fun γ x => by rw [conj, map_mul]; rfl⟩
  have independent : LinearIndependent (PadicAlgCl p) fun i => (⟨_, mem i⟩ : cohomology ψ) :=
    Fintype.linearIndependent_iff.2 fun c hc i => (map_eq_zero τ.symm).1 <| Fintype.linearIndependent_iff.1
      f.linearIndependent (τ.symm ∘ c) (Subtype.ext (funext fun x => by simpa using congrArg (τ.symm <| ·.1 x) hc)) i
  obtain ⟨v, v0, hv⟩ := IsRamified.exists_vector (ψ := ψ) (by simpa only [BothWeights.IsRamified, Ne, ker] using ramified) tate free
    fillings hψ (.mk independent (independent.span_eq_top_of_card_eq_finrank' (by
      rw [level.finrank_cohomology hψ (by simpa only [Ne, MonoidHom.ext_iff, MonoidHom.one_apply, ker] using ne),
        Fintype.card_fin, rank])).ge) rank hw
  refine ⟨v, v0, ?_⟩
  filter_upwards [hv, (C.tendsToOne_levelAut U).fixesCharacter ht] with e hv fixes s isometry hs
  rw [show ⇑s = act (C.proj e) from UniformSpace.Completion.ext isometry.continuous (AnabelianReciprocityLaw.DeRham.continuous_act _)
    fun c => (hs c).trans (AnabelianReciprocityLaw.DeRham.act_coe _ c).symm]
  refine hv _ fun i y => ?_
  have coord (m : Member t) i : b.repr m i = m (f i) := by simp [f]
  have := congrFun (LinearMap.toMatrix_mulVec_repr b b (memberAction t (C.levelAut U e)) (memberClass t y)) i
  simpa only [Basis.mk_apply, Function.comp_apply, mulVec, dotProduct, memberAction_memberClass fixes, coord,
    memberClass_apply, map_sum, map_mul, Matrix.map_apply] using congrArg τ this.symm

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
