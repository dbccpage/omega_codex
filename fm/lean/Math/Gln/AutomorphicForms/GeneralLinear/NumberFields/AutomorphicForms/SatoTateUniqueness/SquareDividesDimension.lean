import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.ProjectiveLifting

open Function Subgroup Topology Matrix
open ModelCorollaries.Statement (Rep)
open GaussianFoundations.Lie
open scoped commutatorElement Classical

noncomputable section
namespace GeneralLinearForms.Unique.Image.SquareP
open FactorP LiftsP
attribute [local instance] ModelCorollaries.Statement.compactSpace_unitary
variable {K : Cpt} {d : ℕ}

theorem dec (p : IsTopologicallyPerfect K) (A B : Subgroup K) [B.Normal] (b : IsClosed (B : Set K)) (h : ∀ x, ∃ u ∈ B, ∃ v ∈ A, u * v = x) (x : K) :
    ∃ u ∈ B, ∃ v ∈ ⁅A, A⁆.topologicalClosure, u * v = x := by
  refine mem_sup_of_normal_left.1 ((p _ (closed_sup b (isClosed_topologicalClosure _)) fun x y => ?_).ge (mem_top x))
  obtain ⟨u, hu, x, hx, rfl⟩ := h x
  obtain ⟨v, hv, y, hy, rfl⟩ := h y
  refine mem_sup_of_normal_left.2 ⟨⁅u * x, v * y⁆ * ⁅x, y⁆⁻¹, ?_, _, le_topologicalClosure _ (commutator_mem_commutator hx hy), inv_mul_cancel_right _ _⟩
  rw [← QuotientGroup.eq_one_iff]
  simp [commutatorElement_def, (QuotientGroup.eq_one_iff _).2 hu, (QuotientGroup.eq_one_iff _).2 hv]

theorem cl_le {A : Subgroup K} (a : IsClosed (A : Set K)) : ⁅A, A⁆.topologicalClosure ≤ A :=
  topologicalClosure_minimal _ (commutator_le.2 fun _ hx _ hy => A.mul_mem (A.mul_mem (A.mul_mem hx hy) (A.inv_mem hx)) (A.inv_mem hy)) a

theorem commutator_commute_of_mem_center {U : Type} [Group U] {x y z : U} (h : ⁅x, y⁆ ∈ center U) (k : ⁅x, z⁆ ∈ center U) : ⁅y, z⁆ * x = x * ⁅y, z⁆ := by
  have e (w : U) : x * w * x⁻¹ = ⁅x, w⁆ * w := by rw [commutatorElement_def]; group
  have : x * ⁅y, z⁆ * x⁻¹ = ⁅y, z⁆ := by
    rw [conjugate_commutatorElement, e, e]
    generalize ⁅x, y⁆ = c at h
    generalize ⁅x, z⁆ = d at k
    rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_mul_right_eq_mul_conj,
      commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 k y), commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 h _).symm,
      ← mem_center_iff.1 h, one_mul, ← mem_center_iff.1 k]
    simp
  exact (mul_inv_eq_iff_eq_mul.1 this).symm

theorem exists_factors [ConnectedSpace K] (p : IsTopologicallyPerfect K) (τ : Rep K d) (i : IrrOn Set.univ τ) : ∃ (ι : Type) (_ : Finite ι) (S : ι → Type) (_ : ∀ c, Group (S c)) (F : K →* ∀ c, S c),
    Surjective F ∧ (∀ x, F x = 1 ↔ τ x ∈ center _) ∧ ∀ c, FactorP.Top ((Pi.evalMonoidHom S c).comp F).ker := by
  let f : K →ₜ* ProjectiveUnitaryGroup d := (proj _).comp τ
  let L := f.toMonoidHom.range
  have : CompactSpace L := isCompact_iff_compactSpace.1 (isCompact_range f.continuous)
  have : ConnectedSpace L := isConnected_iff_connectedSpace.1 (isConnected_range f.continuous)
  obtain ⟨ι, _, S, ⟨e⟩⟩ := exists_prod_simple (G := L) ((eq_bot_iff_forall _).2 (by
    rintro ⟨_, k, rfl⟩ m
    obtain ⟨c, q⟩ := i.2 (τ k).1 fun x _ => congrArg Subtype.val (LiftsP.comm p τ (τ k) (fun x => (congrArg Subtype.val (mem_center_iff.1 m ⟨_, x, rfl⟩)).symm) x).eq
    exact Subtype.ext ((QuotientGroup.eq_one_iff (τ k)).2 (mem_center_iff.2 fun u => Subtype.ext (by simp [q])))))
  let F : K →ₜ* ∀ i, (S i).G := ⟨(e : L →* _).comp f.toMonoidHom.rangeRestrict, e.continuous.comp (f.continuous.subtype_mk _)⟩
  let E : (∀ i, (S i).G) →ₜ* ProjectiveUnitaryGroup d := ⟨L.subtype.comp (e.symm : (∀ i, (S i).G) →* L), e.symm.continuous.subtype_val⟩
  have sF : Surjective F := e.surjective.comp f.toMonoidHom.rangeRestrict_surjective
  have iE : Injective E := Subtype.val_injective.comp e.symm.injective
  have EF (x) : E (F x) = τ x := congrArg Subtype.val (e.symm_apply_apply _)
  clear_value E F
  refine ⟨ι, inferInstance, fun c => (S c).G, inferInstance, F.toMonoidHom, sF, fun x => ?_, fun c => ?_⟩
  · rw [← QuotientGroup.eq_one_iff, ← EF]
    exact (map_eq_one_iff E iE).symm
  · exact top_ker (S c).simple ⟨(Pi.evalMonoidHom _ c).comp F.toMonoidHom, (continuous_apply c).comp F.continuous⟩ ((surjective_eval c).comp sF)

theorem pair (h71 : St_two) (p : IsTopologicallyPerfect K) (τ : Rep K d) (i : IrrOn Set.univ τ) (P m : Subgroup K) [P.Normal] [m.Normal] (cP : IsClosed (P : Set K)) (cm : IsClosed (m : Set K))
    (h : ∀ x, ∃ u ∈ P, ∃ v ∈ m, u * v = x) (n : ∀ x ∈ P, x ∈ m → τ x ∈ center _) :
    ∃ a b, d = a * b ∧ (∀ x ∈ ⁅P, P⁆.topologicalClosure, x ∈ m → τ x ^ a = 1) ∧ ∀ x ∈ ClosedCommutatorWith m, ∀ ζ : ℂ, (τ x).1 = ζ • 1 → ζ ^ b = 1 := by
  have c : ∀ x ∈ P, ∀ y ∈ m, Commute (τ x) (τ y) := fun x hx y hy => by
    obtain ⟨u, hu, v, hv, rfl⟩ := dec p m P cP h y
    rw [map_mul]
    refine Commute.mul_right (mem_center_iff.1 (n u hu ((m.mul_mem_cancel_right (cl_le cm hv)).1 hy)) _) ?_
    have z : ∀ w ∈ m, ⁅τ x, τ w⁆ ∈ center _ := fun w hw => by
      rw [← map_commutatorElement]
      exact n _ (commutator_le_left P m (commutator_mem_commutator hx hw)) (commutator_le_right P m (commutator_mem_commutator hx hw))
    refine (mem_centralizer_singleton_iff.1 (topologicalClosure_minimal (t := (centralizer {τ x}).comap τ.toMonoidHom) _ (commutator_le.2 fun a ha b hb => ?_)
      ((Set.isClosed_centralizer _).preimage τ.continuous) hv)).symm
    rw [mem_comap, map_commutatorElement, mem_centralizer_singleton_iff]
    exact commutator_commute_of_mem_center (z a ha) (z b hb)
  obtain ⟨a, b, e, ha, hb⟩ := h71 d (P.map τ.toMonoidHom) (m.map τ.toMonoidHom) (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact c x hx y hy)
    ⟨i.1, fun M k => i.2 M fun x _ => by
      obtain ⟨u, hu, v, hv, rfl⟩ := h x
      rw [val_mul]
      exact (k (τ u) (.inl ⟨u, hu, rfl⟩)).mul_right (k (τ v) (.inr ⟨v, hv, rfl⟩))⟩
  refine ⟨a, b, e, fun x hx xm => ?_, fun x hx => hb _ ?_⟩
  · obtain ⟨ζ, q⟩ := i.2 (τ x).1 fun g _ => congrArg Subtype.val (mem_center_iff.1 (n x (cl_le cP hx) xm) (τ g)).symm
    have := ha (τ x) (topologicalClosure_minimal (t := comap τ.toMonoidHom ⁅P.map τ.toMonoidHom, P.map τ.toMonoidHom⁆.topologicalClosure) _ (commutator_le.2 fun a ha b hb => ?_)
      ((isClosed_topologicalClosure _).preimage τ.continuous) hx) ζ q
    · exact Subtype.ext (by rw [SubmonoidClass.coe_pow, q, smul_pow, this]; simp)
    · rw [mem_comap, map_commutatorElement]
      exact le_topologicalClosure _ (commutator_mem_commutator ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
  · refine topologicalClosure_minimal (t := comap τ.toMonoidHom ⁅m.map τ.toMonoidHom, m.map τ.toMonoidHom⁆.topologicalClosure) _ (commutator_le.2 fun a _ b hb => ?_)
      ((isClosed_topologicalClosure _).preimage τ.continuous) hx
    obtain ⟨u, hu, v, hv, rfl⟩ := h a
    have : τ.toMonoidHom ⁅u * v, b⁆ = ⁅τ v, τ b⁆ := by
      show τ _ = _
      rw [map_commutatorElement, map_mul, (c u hu v hv).eq, commutatorElement_mul_left_eq_conj_mul, (c u hu b hb).commutator_eq]
      simp
    rw [mem_comap, this]
    exact le_topologicalClosure _ (commutator_mem_commutator ⟨v, hv, rfl⟩ ⟨b, hb, rfl⟩)

theorem core (h71 : St_two) [ConnectedSpace K] (p : IsTopologicallyPerfect K) (τ : Rep K d) (i : IrrOn Set.univ τ) (z : K) (hz : ∀ m, FactorP.Top m → z ∈ ClosedCommutatorWith m) {ζ : ℂ} (q : (τ z).1 = ζ • 1)
    {l : ℕ} (hl : l.Prime) (r : IsPrimitiveRoot ζ l) : l ^ 2 ∣ d := by
  obtain ⟨ι, _, S, _, F, sF, kF, t⟩ := exists_factors p τ i
  have := Fintype.ofFinite ι
  obtain ⟨m, mm, t⟩ : ∃ m : ι → Subgroup K, (∀ c x, x ∈ m c ↔ F x c = 1) ∧ ∀ c, FactorP.Top (m c) := ⟨_, fun _ _ => Iff.rfl, t⟩
  have nm (c) := (t c).normal
  obtain ⟨P, mP, nP, cP⟩ : ∃ P : ι → Subgroup K, (∀ c x, x ∈ P c ↔ ∀ k ≠ c, F x k = 1) ∧ (∀ c, (P c).Normal) ∧ ∀ c, IsClosed (P c : Set K) :=
    ⟨fun c => ⨅ k : {k // k ≠ c}, m k, fun c x => by simp [mem_iInf, mm], fun c => normal_iInf_normal fun k => nm k, fun c => by
      rw [coe_iInf]; exact isClosed_iInter fun k => (t k).closed⟩
  have one {c x} (a : x ∈ P c) (b : x ∈ m c) : F x = 1 := funext fun k => by
    by_cases h : k = c
    · subst h; exact (mm _ _).1 b
    · exact (mP _ _).1 a k h
  have sing (c) (s : S c) : ∃ u ∈ P c, F u = Pi.mulSingle c s := by
    obtain ⟨u, e⟩ := sF (Pi.mulSingle c s)
    exact ⟨u, (mP _ _).2 fun k h => by simp [e, h], e⟩
  choose a b e ha hb using fun c => pair h71 p τ i (P c) (m c) (cP c) (t c).closed (fun x => by
    obtain ⟨u, hu, e⟩ := sing c (F x c)
    exact ⟨u, hu, u⁻¹ * x, (mm _ _).2 (by simp [e]), by simp⟩) fun x a b => (kF x).1 (one a b)
  have all (s : Finset ι) : ∃ D : Subgroup K, D.Normal ∧ IsClosed (D : Set K) ∧ (∀ c ∈ s, ⁅P c, P c⁆.topologicalClosure ≤ D) ∧ (∀ k ∉ s, D ≤ m k) ∧
      ∀ x ∈ D, F x = 1 → τ x ^ (∏ c ∈ s, a c) = 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊥, inferInstance, isClosed_singleton, by simp, by simp, by simp⟩
    | insert c s n ih =>
      obtain ⟨D, _, cD, l₁, l₂, o⟩ := ih
      have := Subgroup.is_normal_topologicalClosure ⁅P c, P c⁆
      refine ⟨⁅P c, P c⁆.topologicalClosure ⊔ D, inferInstance, closed_sup (isClosed_topologicalClosure _) cD, fun k h => ?_, fun k h => ?_, fun x h w => ?_⟩
      · rcases Finset.mem_insert.1 h with rfl | h
        · exact le_sup_left
        · exact le_sup_of_le_right (l₁ k h)
      · rw [Finset.mem_insert, not_or] at h
        exact sup_le (fun x y => (mm _ _).2 ((mP _ _).1 (cl_le (cP c) y) k h.1)) (l₂ k h.2)
      · obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup_of_normal_left.1 h
        have um : u ∈ m c := ((m c).mul_mem_cancel_right (l₂ c n hv)).1 ((mm _ _).2 (congrFun w c))
        have Fu := one (cl_le (cP c) hu) um
        rw [map_mul, Fu, one_mul] at w
        have cm : Commute (τ u) (τ v) := (mem_center_iff.1 ((kF u).1 Fu) _).symm
        rw [map_mul, cm.mul_pow, Finset.prod_insert n, pow_mul, ha c u hu um, pow_mul', o v hv w]
        simp
  obtain ⟨D, _, cD, l₁, -, o⟩ := all .univ
  obtain ⟨u, hu, v, hv, rfl⟩ := dec p F.ker D cD (fun x => by
    obtain ⟨u, hu, e⟩ : F x ∈ D.map F := pi_mem_of_mulSingle_mem _ fun c => by
      obtain ⟨y, hy, e⟩ := sing c (F x c)
      obtain ⟨u, hu, v, hv, rfl⟩ := dec p (P c) (m c) (t c).closed (fun x => by
        obtain ⟨u, hu, e⟩ := sing c (F x c)
        exact ⟨x * u⁻¹, (mm _ _).2 (by simp [e]), u, hu, by simp⟩) y
      rw [map_mul, one (((P c).mul_mem_cancel_right (cl_le (cP c) hv)).1 hy) hu, one_mul] at e
      exact ⟨v, l₁ c (Finset.mem_univ c) hv, e⟩
    exact ⟨u, hu, u⁻¹ * x, by simp [MonoidHom.mem_ker, e], by simp⟩) z
  have v1 : τ v = 1 := topologicalClosure_minimal (t := componentMapKernel τ) _ (commutator_le.2 fun x _ y h => by
    rw [mem_continuousHomKer_iff, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mem_center_iff.1 ((kF y).1 h) _) (isClosed_continuousHomKer τ) hv
  have q' := q
  rw [map_mul, v1, mul_one] at q'
  have w := congrArg Subtype.val (o u hu ((kF u).2 (mem_center_iff.2 fun g => Subtype.ext (by simp [q']))))
  rw [SubmonoidClass.coe_pow, q', smul_pow] at w
  have w' : ζ ^ (∏ c, a c) = 1 := by simpa using congrFun (congrFun w ⟨0, i.1⟩) ⟨0, i.1⟩
  obtain ⟨c, -, h⟩ := (hl.prime.dvd_finsetProd_iff _).1 (r.dvd_of_pow_eq_one _ w')
  rw [e c, sq]
  exact mul_dvd_mul h (r.dvd_of_pow_eq_one _ (hb c _ (hz _ (t c)) ζ q))
end GeneralLinearForms.Unique.Image.SquareP

namespace GeneralLinearForms.Unique.Image
open FactorP
theorem s_square (h45 : St_centre) (h71 : St_two) : St_square := fun G _ _ τ z _ i m q hl r => by
  have : ConnectedSpace (DerivedCompactGroup G) := conn (G := G) h45
  refine SquareP.core (K := DerivedCompactGroup G) h71 (pf (G := G) h45) τ i z (fun n t => ?_) q hl r
  have := (mem_Nn (map_subtype_le n) z).2 (mem_iInf.1 (mem_iInf.1 m.2 _) ((map_subtype_mem_maximalSubgroups_iff n).2 t))
  rwa [subgroupOf, comap_map_eq_self_of_injective (Der G).subtype_injective] at this
end GeneralLinearForms.Unique.Image
