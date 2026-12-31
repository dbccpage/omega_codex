import Gln.AnabelianGeometry.CoveringTowers.Surface.Covers
import Gln.AnabelianGeometry.CoveringTowers.Surface.Relator

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Pairing

open Function

variable {p g : ℕ} [Fact p.Prime]

section Cycle

variable {Γ Γ' A F : Type*} [Group Γ] [Group Γ'] [AddCommGroup A] [FunLike F Γ Γ']
  [MonoidHomClass F Γ Γ'] (f : F) (x : Fin g ⊕ Fin g → Γ)

def handle (k : Fin g) : Γ := x (.inl k) * x (.inr k) * (x (.inl k))⁻¹ * (x (.inr k))⁻¹

def initial (k : ℕ) : Γ := ((List.ofFn (handle x)).take k).prod

def positive : Fin g ⊕ Fin g → Γ
  | .inl k => initial x k
  | .inr k => initial x k * x (.inl k)

def negative : Fin g ⊕ Fin g → Γ
  | .inl k => initial x k * x (.inl k) * x (.inr k) * (x (.inl k))⁻¹
  | .inr k => initial x k * handle x k

def evaluate (c : Γ → Γ → A) : A := ∑ j, (c (positive x j) (x j) - c (negative x j) (x j))

theorem map_handle (k : Fin g) : f (handle x k) = handle (fun i => f (x i)) k := by simp [handle]

theorem map_initial (k : ℕ) : f (initial x k) = initial (fun i => f (x i)) k := by
  simp [initial, map_list_prod, comp_def, map_handle]

theorem map_positive (j) : f (positive x j) = positive (fun i => f (x i)) j := by
  cases j <;> simp [positive, map_initial]

theorem map_negative (j) : f (negative x j) = negative (fun i => f (x i)) j := by
  cases j <;> simp [negative, map_initial, map_handle]

theorem evaluate_comp (c : Γ' → Γ' → A) :
    evaluate (fun i => f (x i)) c = evaluate x fun u v => c (f u) (f v) := by
  simp only [evaluate, map_positive, map_negative]

theorem initial_mem {S : Subgroup Γ} (h : ∀ k, handle x k ∈ S) (k : ℕ) : initial x k ∈ S :=
  S.list_prod_mem fun _ hy => List.forall_mem_ofFn_iff.2 h _ (List.mem_of_mem_take hy)

theorem initial_eq_one {T : Type*} [CommGroup T] (x : Fin g ⊕ Fin g → T) (k : ℕ) : initial x k = 1 :=
  initial_mem x (S := ⊥) (by simp [handle]) k

theorem evaluate_eq_sub {c : Γ → Γ → A} (h : Γ → A) (hc : ∀ u v, h (u * v) = h u + h v + c u v) :
    evaluate x c = h (surfaceRelator x) - h 1 := by
  have hc (u v) : c u v = h (u * v) - (h u + h v) := by rw [hc, add_sub_cancel_left]
  have hg : surfaceRelator x = initial x g := by rw [initial, List.take_of_length_le (by simp)]; rfl
  rw [hg, show (1 : Γ) = initial x 0 from rfl, ← Finset.sum_range_sub fun k => h (initial x k),
    Finset.sum_range, evaluate, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : initial x (k + 1) = initial x k * handle x k := by simp [initial, List.prod_take_succ]
  simp only [hc, this, positive, negative, handle, mul_assoc, inv_mul_cancel, mul_one]
  abel

end Cycle

theorem topologicallyGenerates_dual : TopologicallyGenerates (Set.range fun j =>
    negative (FreeProP.gen p (ι := Fin g ⊕ Fin g)) j * (positive (FreeProP.gen p) j)⁻¹) := by
  let x := FreeProP.gen p (ι := Fin g ⊕ Fin g)
  refine .of_forall_eq_top fun U hU h => (FreeProP.topologicallyGenerates_conj fun j =>
    positive x (.inr (j.elim id id)) * x (.inr (j.elim id id))).eq_top hU ?_
  rintro _ ⟨k | k, rfl⟩
  · simpa [x, positive, negative, handle, mul_assoc] using U.inv_mem (h ⟨.inr k, rfl⟩)
  · simpa [x, positive, negative, mul_assoc] using h ⟨.inl k, rfl⟩

variable {Q A : Type} [Group Q] [TopologicalSpace Q] [AddCommGroup A] [TopologicalSpace A]

structure IsTwoCocycle (c : Q → Q → A) : Prop where
  continuous : Continuous (uncurry c)
  one_right : ∀ u, c u 1 = 0
  mul_left : ∀ u v w, c (u * v) w = c v w + (c u (v * w) - c u v)

variable (p g Q) in
structure Presentation where
  hom : FreeProP p (Fin g ⊕ Fin g) →ₜ* Q
  surjective : Surjective hom
  ker_eq : hom.toMonoidHom.ker = consequences (relator p g)

namespace Presentation

def ofBijective (θ : SurfaceGroup p g →ₜ* Q) (hθ : Bijective θ) : Presentation p g Q where
  hom := θ.comp (SurfaceGroup.presentation p g)
  surjective := hθ.2.comp (SurfaceGroup.presentation_surjective p g)
  ker_eq := (Subgroup.ext fun _ => map_eq_one_iff θ hθ.1).trans (SurfaceGroup.ker_presentation p g)

theorem nonempty_of_isOpenIn {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}
    {L : Subgroup Φ.group} (hg : 1 ≤ g) (hL : IsOpenIn L Φ.kernel) :
    Nonempty (Presentation p ((g - 1) * L.relIndex Φ.kernel + 1) L) := by
  obtain ⟨e⟩ := Φ.nonempty_equiv
  let i : SurfaceGroup p g →ₜ* Φ.group := (Profinite.subtypeMap Φ.kernel).comp (e.symm : _ →ₜ* Φ.kernel)
  obtain ⟨θ, hθ, h⟩ := SurfaceGroup.exists_embedding hg (U := L.comap i.toMonoidHom)
    (hL.isOpen.preimage e.symm.continuous)
  rw [← show (L.comap i.toMonoidHom).index = L.relIndex Φ.kernel from
    (L.subgroupOf Φ.kernel).index_comap_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective]
  refine ⟨ofBijective ⟨(i.comp θ).toMonoidHom.codRestrict L fun u => h.le ⟨u, rfl⟩,
    (i.comp θ).continuous.subtype_mk _⟩ ⟨fun u v huv => ?_, fun x => ?_⟩⟩
  · exact hθ (e.symm.injective (Subtype.ext (Subtype.ext_iff.1 huv :)))
  · have hx : i (e ⟨x, hL.le x.2⟩) = x := congrArg Subtype.val (e.symm_apply_apply _)
    obtain ⟨u, hu⟩ := h.ge (show i (e ⟨x, hL.le x.2⟩) ∈ L by rw [hx]; exact x.2)
    exact ⟨u, Subtype.ext ((congrArg i hu).trans hx)⟩

variable (P : Presentation p g Q)

def gen (i : Fin g ⊕ Fin g) : Q := P.hom (FreeProP.gen p i)

omit [Fact p.Prime] in
@[simp]
theorem hom_gen (i : Fin g ⊕ Fin g) : P.hom (FreeProP.gen p i) = P.gen i := rfl

omit [Fact p.Prime] in
theorem topologicallyGenerates : TopologicallyGenerates (Set.range P.gen) :=
  (FreeProP.topologicallyGenerates p _).range_comp _ P.surjective

omit [Fact p.Prime] in
@[simp]
theorem hom_relator : P.hom (relator p g) = 1 := P.ker_eq.ge (mem_consequences _)

omit [Fact p.Prime] in
@[simp]
theorem surfaceRelator_gen : surfaceRelator P.gen = 1 :=
  (map_surfaceRelator P.hom _).symm.trans P.hom_relator

variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (φ : Q →* Q)

theorem pairing_lemma1 : ∃ a : Iwasawa p Q,
    fox P.hom (surfaceRelator fun i => surjInv P.surjective (φ (P.gen i))) =
      a • fox P.hom (relator p g) := by
  refine (exists_fox_eq_smul_iff P.surjective P.hom_relator _).2 <| Subgroup.mem_sup_left <|
    P.ker_eq.le <| (map_surfaceRelator P.hom _).trans ?_
  simp only [surjInv_eq, ← map_surfaceRelator φ, surfaceRelator_gen, map_one]

def degree : ℤ_[p] := Iwasawa.augmentation p Q (P.pairing_lemma1 φ).choose

variable [IsTopologicalAddGroup A] [Module ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
  [TotallyDisconnectedSpace A] {c : Q → Q → A}

theorem evaluate_map [CompactSpace A] (hc : IsTwoCocycle c) :
    evaluate P.gen (fun u v => c (φ u) (φ v)) = P.degree φ • evaluate P.gen c := by
  choose l l_of using fun v => Iwasawa.exists_integral p ⟨(c · v), hc.continuous.uncurry_right v⟩
  choose r r_of using fun u => Iwasawa.exists_integral p ⟨c u, hc.continuous.uncurry_left u⟩
  have hl (u v a) : l v (Iwasawa.of p u * a) = l v a + r u (a * (Iwasawa.of p v - 1)) := by
    induction a using Iwasawa.induction_on with
    | closed =>
      exact isClosed_eq ((l v).continuous.comp (continuous_const_mul _))
        ((l v).continuous.add ((r u).continuous.comp (continuous_mul_const _)))
    | of w =>
      rw [mul_sub_one, ← map_mul, ← map_mul, map_sub, l_of, l_of, r_of, r_of]
      exact hc.mul_left u w v
    | add a b ha hb => simp only [mul_add, add_mul, map_add, ha, hb]; abel
  let L : (Fin g ⊕ Fin g → Iwasawa p Q) →L[ℤ_[p]] A := ∑ j, l (P.gen j) ∘L .proj j
  have hL (u v) : L (Iwasawa.of p u • fox P.hom v) = L (fox P.hom v) + c u (P.hom v) := by
    have : c u (P.hom v) = r u (Iwasawa.of p (P.hom v) - Iwasawa.of p 1) := by
      simp only [map_sub, r_of, ContinuousMap.coe_mk, hc.one_right, sub_zero]
    rw [this, map_one, ← boundary_fox, Fox.boundary_apply]
    simp [-Fintype.sum_sum_type, L, hl, Finset.sum_add_distrib]
  have primitive (y : Fin g ⊕ Fin g → _) :
      evaluate (fun i => P.hom (y i)) c = L (fox P.hom (surfaceRelator y)) := by
    rw [evaluate_comp, evaluate_eq_sub y (fun u => L (fox P.hom u)), fox_one, map_zero, sub_zero]
    exact fun u v => by rw [fox_mul, map_add, hL, add_assoc]
  have smul (a : Iwasawa p Q) : L (a • fox P.hom (relator p g)) =
      Iwasawa.augmentation p Q a • L (fox P.hom (relator p g)) := by
    induction a using Iwasawa.induction_on with
    | closed =>
      exact isClosed_eq (L.continuous.comp (continuous_pi fun _ => continuous_mul_const _))
        (Iwasawa.continuous_augmentation.smul continuous_const)
    | of w => simp [hL, hc.one_right]
    | add a b ha hb => simp only [add_smul, map_add, ha, hb]
  have := smul (P.pairing_lemma1 φ).choose
  rw [← (P.pairing_lemma1 φ).choose_spec, ← primitive, ← primitive] at this
  simpa only [surjInv_eq, hom_gen, evaluate_comp φ, degree] using this

theorem evaluate_map_of_fg (hc : IsTwoCocycle c) {S : Submodule ℤ_[p] A} (hS : S.FG)
    (h : ∀ u v, c u v ∈ S) :
    evaluate P.gen (fun u v => c (φ u) (φ v)) = P.degree φ • evaluate P.gen c := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 (Submodule.isCompact_of_fg hS)
  have := P.evaluate_map φ (c := fun u v => (⟨c u v, h u v⟩ : S)) ⟨hc.continuous.subtype_mk _,
    fun _ => Subtype.ext (hc.one_right _), fun _ _ _ => Subtype.ext (hc.mul_left ..)⟩
  simpa [evaluate] using congrArg Subtype.val this

end Presentation

end MainClauses.AnabelianReciprocity.Tower.Exact.Pairing
