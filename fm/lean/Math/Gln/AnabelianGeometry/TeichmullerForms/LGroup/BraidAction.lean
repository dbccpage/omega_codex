import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Action.NestedLoops
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Action.Sphere
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.TripodMap

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

namespace Action
variable {n : ℕ} {l l' m : Completion (Multiplicative ℤ)} {f f' : Tripod} {φ φ' : Aut Tripod}
  {α α' : Aut (ProSurface 0 n)} {β : Aut (ProSurface 0 (n + 1))}

theorem IsNormalised.unique (H : IsNormalised l f φ) (H' : IsNormalised l' f' φ') (e : outer φ = outer φ') :
    l = l' ∧ f = f' := by
  obtain ⟨γ, rfl⟩ := outer_eq_outer.1 e
  have key {i : Fin 3} {δ : Tripod} (hl : power (η (c i) : Tripod) l' ≠ 1)
      (h : δ * power (η (c i)) l' * δ⁻¹ = power (η (c i)) l) : ∃ k, power (η (c i)) k = δ :=
    mem_inertia.1 (inertia_malnormal (by omega) hl (mem_inertia.2 ⟨_, rfl⟩) (mem_inertia.2 ⟨_, h.symm⟩)).2
  have inj := power_c_injective (g := 0) (n := 3) (by omega)
  have hl (i : Fin 3) : power (η (c i) : Tripod) l' ≠ 1 := by
    rw [map_ne_one_iff _ (inj i)]
    rintro rfl
    have : (η (c 0) : Tripod) = 1 := by simpa using H'.apply_x
    simpa using congrArg (word (Multiplicative.ofAdd (1 : ZMod 2)) 1) this
  obtain ⟨j, hj⟩ := key (δ := γ) (hl 0) (by simpa [H'.apply_x, power_conj] using H.apply_x)
  obtain ⟨k, hk⟩ := key (δ := f * γ * f'⁻¹) (hl 1)
    (by simpa only [Aut.mul_apply, H'.apply_y, innerAut_apply, mul_assoc, mul_inv_rev, inv_inv,
      mul_inv_cancel_left, mul_inv_cancel, mul_one] using congr(f * $H.apply_y * f⁻¹))
  obtain rfl : 1 = γ := by
    simpa [← hj, one_power, word_eq_one H.commutator, word_eq_one H'.commutator] using
      congrArg (word (η (c 0) : Tripod) 1) hk
  refine ⟨inj 0 (by simp [← H.apply_x, H'.apply_x]), mul_inv_eq_one.1 ?_⟩
  have := congrArg (word 1 (η (c 1) : Tripod)) hk
  rw [map_power, word_y, hk] at this
  simpa [word_eq_one H.commutator, word_eq_one H'.commutator] using this

theorem aut_ext (h : ∀ k, α (η (loop n k)) = α' (η (loop n k))) : α = α' :=
  Aut.ext <| Completion.ext <| DFunLike.congr_fun <|
    loop_ext (f := α.hom.1.comp η) (f' := α'.hom.1.comp η) h

def Acts (l : Completion (Multiplicative ℤ)) (f : Tripod) (α : Aut (ProSurface 0 n)) : Prop :=
  ∀ k, α (η (loop n k)) = act l f (fun j => η (loop n j)) k

theorem Acts.unique (h : Acts l f α) (h' : Acts l f α') : α = α' := aut_ext fun k => (h k).trans (h' k).symm

theorem Acts.mul (H : IsNormalised l f φ) (h : Acts l f α) (h' : Acts l' f' α') :
    Acts (power l l') (f * φ f') (α * α') := fun k => by
  rw [Aut.mul_apply, h', map_act, funext h, act_act H]

theorem exists_acts (H : IsNormalised l f φ) (n) : ∃ α : Aut (ProSurface 0 n), Acts l f α := by
  obtain ⟨e, he⟩ := exists_hom n (act l f fun j => η (loop n j)) (by simp [act, one_power])
    fun k hk => by simp [act, loop_of_le hk, one_power]
  let S := (Completion.lift e).1.range
  have hS : IsClosed (S : Set (ProSurface 0 n)) := (isCompact_range (Completion.lift e).continuous).isClosed
  have mem := mem_of_act_mem H hS fun k => ⟨_, (Completion.lift_η ..).trans (he k)⟩
  have onto : Surjective (Completion.lift e) := fun x => denseRange_η.induction_on (p := (· ∈ S)) x hS <|
    mem_of_generators (S.comap η) (by simp) (by simp) fun i => c_eq_loop i ▸ mul_mem (inv_mem (mem _)) (mem _)
  exact ⟨.ofBijective _ ⟨Completion.injective_of_surjective _ onto, onto⟩,
    fun k => (Completion.lift_η ..).trans (he k)⟩

variable (n) in
def geometric : Subgroup (Aut (ProSurface 0 n)) where
  carrier := {p | Extends p 1}
  one_mem' := extends_of_mem_braids (h := le_rfl) (one_mem _)
  mul_mem' := Extends.mul (φ := 1) (φ' := 1)
  inv_mem' := Extends.inv (φ := 1)

theorem isClosed_geometric : IsClosed (geometric n : Set (Aut (ProSurface 0 n))) :=
  isClosed_extends.preimage (continuous_id.prodMk continuous_const)

theorem lGroup_lemma1 (γ) : inn γ ∈ geometric n := extends_of_mem_braids (innerAut_mem_braids le_rfl γ)

theorem conj_mem_iff {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {S : Set G} (hS : IsClosed S) {x : G} (h : ∀ p ∈ S, x * p * x⁻¹ ∈ S) (p) : x * p * x⁻¹ ∈ S ↔ p ∈ S := by
  refine ⟨fun hp => ?_, h p⟩
  have (k : ℕ) : x ^ k * (x * p * x⁻¹) * (x ^ k)⁻¹ ∈ S :=
    k.rec (by simpa) fun _ ih => by simpa [pow_succ', mul_assoc] using h _ ih
  simpa [mul_assoc] using (hS.preimage (f := fun y => y * (x * p * x⁻¹) * y⁻¹)
    (by fun_prop)).mem_of_mapClusterPt (mapClusterPt_self_zpow_atTop_pow x (-1)) (.of_forall this)

variable (H : IsDrinfeldPair m f φ)
include H

theorem Acts.apply_c (h : Acts (exponent m) f α) (i : Fin n) : α (η (c i)) =
    inn (path f (fun j => η (loop n j)) i * ((power (η (loop n i)) m)⁻¹ * word (η (c i)) (η (loop n i)) f))
      (power (η (c i)) (exponent m)) := by
  conv_lhs => rw [c_eq_loop, map_mul, map_mul, map_inv, map_inv, h, h,
    act_succ H (y := η (c i)) (by simp [loop_succ]), inv_mul_cancel_left]

theorem Acts.keepsCusps (hn : 3 ≤ n) (h : Acts (exponent m) f α) : KeepsCusps α := fun i =>
  (mapsCusp_iff (by omega)).2 ⟨_, _, h.apply_c H i⟩

theorem Acts.conj_halfTwist (hn : 2 ≤ n) (h : Acts (exponent m) f β) (i : Fin n) :
    β * hatAut (halfTwist i) * β⁻¹ ∈ geometric _ := by
  have semiconj {p : Aut (ProSurface 0 (n + 1))} {x y} : SemiconjBy p (inn x) (inn y) ↔ p x = y := by
    rw [SemiconjBy, ← mul_inv_eq_iff_eq_mul, conj_innerAut, (innerAut_injective (by omega)).eq_iff]
  have half {x : ℕ → ProSurface 0 (n + 1)} {p} : IsHalfTwist (fun k => inn (x k)) i p ↔
      (∀ k : ℕ, k ≠ i + 1 → p (x k) = x k) ∧ p ((x i)⁻¹ * x (i + 1)) = (x (i + 1))⁻¹ * x (i + 2) := by
    simp only [← semiconj, map_mul inn, map_inv inn]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  obtain ⟨S, hS, head, tail⟩ := exists_twist (n + 1) (i + 1)
  have image : act (exponent m) f (fun k => inn (η (loop (n + 1) k))) = fun k => inn (β (η (loop _ k))) :=
    funext fun k => h k ▸ (map_act (ContinuousMonoidHom.mk inn continuous_innerAut) k).symm
  have key := ((half (x := fun k => η (loop _ k)) (p := hatAut (halfTwist i))).2
    (by simp +contextual [halfTwist_loop, mul_assoc])).act H (S := hatAut S)
    (fun k hk => semiconj.2 (by simp [head k hk, mul_assoc])) fun k hk => semiconj.2 (by simp [tail k hk])
  have hs : hatAut (halfTwist i) ∈ geometric _ := extends_hatAut _ _ (isConj_halfTwist i)
  have hΦ := inv_mem (word_mem (w := f) isClosed_geometric
    (mul_mem (lGroup_lemma1 (η (loop _ (i + 1)))) (extends_hatAut S 1 hS)) (pow_mem hs 2))
  obtain ⟨Θ, hΘ, key⟩ : ∃ Θ ∈ geometric _, IsHalfTwist (fun k => inn (β (η (loop _ k)))) i Θ :=
    ⟨_, mul_mem (mul_mem hΦ (power_mem isClosed_geometric hs)) (inv_mem hΦ), image ▸ key⟩
  obtain ⟨fixed, moved⟩ := half.1 key
  rw [map_mul, map_inv, fixed i (by omega), inv_mul_eq_iff_eq_mul] at moved
  rwa [mul_inv_eq_of_eq_mul (c := Θ) (aut_ext fun k => ?_)]
  by_cases hk : k = i + 1 <;> simp [halfTwist_loop, hk, fixed, moved, mul_assoc]

theorem Acts.isStep (hn : 3 ≤ n) (hα : Acts (exponent m) f α) (hβ : Acts (exponent m) f β) : IsStep α β := by
  have fill : ∀ x, hat fillLast (β x) = α (hat fillLast x) := Completion.ext <| DFunLike.congr_fun <|
    loop_ext (f := (hat fillLast).1.comp (β.hom.1.comp η)) (f' := α.hom.1.comp ((hat fillLast).1.comp η))
      fun k => by simp [hα k, hβ k, map_act]
  have cusps := keepsCusps_iff.1 (hβ.keepsCusps H (by omega))
  refine ⟨fill, ⟨1, cusps⟩, cusps _, conj_mem_iff (Subgroup.isClosed_topologicalClosure _) fun p hp => ?_⟩
  have le : pushes 0 n ≤ (geometric _).comap (inn β).hom.1 := by
    obtain _ | n := n
    · omega
    exact Subgroup.topologicalClosure_minimal _ (Subgroup.map_le_iff_le_comap.2 <| braidGroup_le
      (fun γ => by simp [conj_innerAut, lGroup_lemma1]) (hβ.conj_halfTwist H (by omega)) (by omega))
      (isClosed_geometric.preimage (map_continuous (inn β)))
  obtain ⟨q, hq⟩ := Extends.exists_isStep (β := β * p * β⁻¹) (by omega) (le hp)
    (((cusps _).mul (keepsCusps_of_mem_braids hp _)).mul (cusps _).inv)
  obtain ⟨γ, hγ⟩ := fill_of_mem_braids hp
  obtain rfl : q = inn (α γ) := Aut.ext <| ((hat_surjective (fill_surjective (n.le_add_right 1))).comp
    (EquivLike.surjective β)).forall.2 fun x => (hq.fill_apply _).symm.trans (by simp [fill, hγ])
  exact hq.mem_pushes (by omega)

theorem Acts.eq_on_tripod {α : Aut Tripod} (h : Acts (exponent m) f α) : φ = inn (power (η (c 0)) m) * α := by
  have ext {ψ : Aut Tripod} (e : φ.hom = ψ.hom) : φ = ψ := Aut.ext fun w => congr($e w)
  refine ext (Tripod.hom_ext ?_ ?_) <;>
    simp only [Aut.coe_hom, Aut.mul_apply, h.apply_c H, (isNormalised H).apply_x, (isNormalised H).apply_y,
      innerAut_apply]
  · simp [path, one_power, word_eq_one H.commutator, (power_commute (commute_power (.refl _))).mul_inv_cancel]
  · simp [path, loop_succ, word_eq_one H.commutator, ← inv_word H (η (c 0)) (η (c 1) : Tripod), mul_assoc]

theorem Acts.extends (hn : 3 ≤ n) (h : Acts (exponent m) f α) : Extends α φ := by
  choose B hB using exists_acts (isNormalised H)
  have tower : IsTower 3 B := fun N hN => (hB N).isStep H hN (hB _)
  obtain ⟨ψ, hψ⟩ := tower.exists_extends (by omega)
  rw [h.unique (hB n)]
  refine Nat.le_induction (hψ.congr rfl ?_) (fun N hN ih => ih.step (by omega) (tower N hN)) n hn
  rw [← hψ.outer_eq ((hB 3).keepsCusps H le_rfl)]
  exact outer_eq_outer.2 ⟨_, (hB 3).eq_on_tripod H⟩

end Action
open HyperbolicCurveLGroup.Action

theorem IsDrinfeldPair.extends {m f φ} (h : IsDrinfeldPair m f φ) : KeepsCusps φ ∧ Extends φ φ := by
  obtain ⟨α, hα⟩ := exists_acts (isNormalised h) 3
  exact (hα.extends h le_rfl).value (by omega)

theorem exists_action {s : ℕ} (hs : 3 ≤ s) (GT : Subgroup (Out Tripod))
    (hGT : (GT : Set _) = grothendieckTeichmuller) : ∃ S : GT →ₜ* Aut (ProSurface 0 s), ∀ t,
    KeepsCusps (S t) ∧ (∃ φ, outer φ = t.1 ∧ Extends (S t) φ) ∧ ∀ i : Fin s, ∃ γ m,
      S t (η (c i)) = γ * (power (η (c i)) m ^ 2 * η (c i)) * γ⁻¹ ∧
      ∀ (A : Type) [CommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
        (χ : ProSurface 0 s →ₜ* A), χ (η (Fin.partialProd c i.castSucc)) = 1 → χ γ = 1 := by
  have (t : GT) : ∃ m f φ, IsDrinfeldPair m f φ ∧ outer φ = t.1 := by
    obtain ⟨φ, ⟨m, f, H⟩, e⟩ := hGT.le t.2
    exact ⟨m, f, φ, H, e⟩
  choose m f φ H e using this
  have N (t) := isNormalised (H t)
  choose S hS using fun t => exists_acts (N t) s
  have unique {t : GT} {l f φ α} (hφ : IsNormalised l f φ) (hα : Acts l f α) (ht : outer φ = t.1) : S t = α := by
    obtain ⟨rfl, rfl⟩ := hφ.unique (N t) (ht.trans (e t).symm)
    exact (hS t).unique hα
  refine ⟨⟨.mk' S fun t t' => unique ((N t).mul (N t')) ((hS t).mul (N t) (hS t')) (by simp [e]), ?_⟩,
    fun t => ⟨(hS t).keepsCusps (H t) hs, ⟨_, e t, (hS t).extends (H t) hs⟩, fun i => ?_⟩⟩
  · have closed : IsClosed {p : _ × _ × _ × Aut (ProSurface 0 s) |
        IsNormalised p.1 p.2.1 p.2.2.1 ∧ Acts p.1 p.2.1 p.2.2.2} := by
      simp only [isNormalised_iff, Acts, act, innerAut_apply, Set.ofPred_and, Set.ofPred_forall]
      refine .inter (.inter (isClosed_closure.preimage ?_) (.inter (isClosed_eq ?_ ?_) (isClosed_eq ?_ ?_)))
        (isClosed_iInter fun k => isClosed_eq ?_ ?_) <;> fun_prop
    refine continuous_of_isClosed_graph (f := S) ?_
    convert (closed.isCompact.image (f := fun p => (outer p.2.2.1, p.2.2.2)) (by fun_prop)).isClosed.preimage
      (f := fun p : GT × _ => (p.1.1, p.2)) (by fun_prop)
    exact Set.ext fun p => ⟨fun h => ⟨(_, _, _, _), ⟨N p.1, hS p.1⟩, Prod.ext (e _) h⟩,
      fun ⟨q, hq, h⟩ => (unique hq.1 hq.2 congr(($h).1)).trans congr(($h).2)⟩
  · have := (hS t).apply_c (H t) i
    rw [power_exponent] at this
    refine ⟨_, _, this, fun A _ _ _ _ χ (hχ : χ (η (loop s i)) = 1) => ?_⟩
    have comm (u v : A) := word_eq_one (H t).commutator (.all u v)
    have (h : ℕ → A) (k) : path (f t) h k = 1 := by induction k <;> simp [path, *]
    simp [map_path, this, hχ, comm, one_power]

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
