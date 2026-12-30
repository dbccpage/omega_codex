import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.IdealDefs
import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.AugmentedRing
open IsLocalRing Ideal RingTheory.Sequence ArtinAllFields ArtinAllFields.CyclicPatchedModules

variable {A : Type} [CommRing A] {I J K : Ideal A} {x y z p t γ L : A}

theorem mem_sup : z ∈ J ⊔ span {x} ↔ ∃ v, z - v * x ∈ J := by
  rw [sup_comm, mem_span_singleton_sup]
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨a, by simpa using hb⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, _, hv, by ring⟩

theorem mul_mem_of_ann (h : Ann J x y) : x * y ∈ J := (h y).2 (mem_sup.2 ⟨1, by simp⟩)

theorem ann_mk (h0 : x * y ∈ J) (h : ∀ z, x * z ∈ J → z ∈ J ⊔ span {y}) : Ann J x y := fun z =>
  ⟨h z, fun hz => by
    obtain ⟨v, hv⟩ := mem_sup.1 hz
    convert add_mem (J.mul_mem_left x hv) (J.mul_mem_left v h0) using 1; ring⟩

theorem sup_span_mul_le (a : A) : J ⊔ span {a * x} ≤ J ⊔ span {x} :=
  sup_le_sup_left (by simpa [span_singleton_le_iff_mem] using mul_mem_left _ a (mem_span_singleton_self x)) _

theorem link_step (h1 : Ann I t γ) (h2 : Ann I γ t) (r1 : Reg I x) (r2 : Reg (I ⊔ span {t}) x) :
    Reg (I ⊔ span {γ}) x ∧ Ann (I ⊔ span {x}) t γ ∧ Ann (I ⊔ span {x}) γ t := by
  have r3 : Reg (I ⊔ span {γ}) x := fun z hz => by
    refine (h1 z).1 (r1 _ ?_)
    have : t * (x * z) ∈ I := (h1 _).2 hz
    rwa [mul_left_comm] at this
  refine ⟨r3, ann_mk (mem_sup_left (mul_mem_of_ann h1)) fun z hz => ?_,
    ann_mk (mem_sup_left (mul_mem_of_ann h2)) fun z hz => ?_⟩
  · obtain ⟨w, hw⟩ := mem_sup.1 hz
    obtain ⟨v, hv⟩ := mem_sup.1 (r2 w (mem_sup.2 ⟨z, by convert neg_mem hw using 1; ring⟩))
    have : t * (z - x * v) ∈ I := by convert add_mem hw (I.mul_mem_left x hv) using 1; ring
    obtain ⟨c, hc⟩ := mem_sup.1 ((h1 _).1 this)
    rw [sup_right_comm]
    exact mem_sup.2 ⟨v, mem_sup.2 ⟨c, by convert hc using 1; ring⟩⟩
  · obtain ⟨w, hw⟩ := mem_sup.1 hz
    obtain ⟨v, hv⟩ := mem_sup.1 (r3 w (mem_sup.2 ⟨z, by convert neg_mem hw using 1; ring⟩))
    have : γ * (z - x * v) ∈ I := by convert add_mem hw (I.mul_mem_left x hv) using 1; ring
    obtain ⟨c, hc⟩ := mem_sup.1 ((h2 _).1 this)
    rw [sup_right_comm]
    exact mem_sup.2 ⟨v, mem_sup.2 ⟨c, by convert hc using 1; ring⟩⟩

theorem reg_swap (hp : Reg J p) (hL : Reg (J ⊔ span {p}) L) : Reg (J ⊔ span {L}) p := fun z hz => by
  obtain ⟨w, hw⟩ := mem_sup.1 hz
  obtain ⟨v, hv⟩ := mem_sup.1 (hL w (mem_sup.2 ⟨z, by convert neg_mem hw using 1; ring⟩))
  exact mem_sup.2 ⟨v, hp _ (by convert add_mem hw (J.mul_mem_left L hv) using 1; ring)⟩

theorem ann_congr {x' y' : A} (h : Ann J x y) (hx : J ⊔ span {x'} = J ⊔ span {x}) (hy : J ⊔ span {y'} = J ⊔ span {y}) :
    Ann J x' y' := fun z => by
  rw [hy, ← h z]
  have key : ∀ a b, J ⊔ span {a} = J ⊔ span {b} → b * z ∈ J → a * z ∈ J := fun a b e hb => by
    obtain ⟨v, hv⟩ := mem_sup.1 (e ▸ mem_sup_right (mem_span_singleton_self a) : a ∈ J ⊔ span {b})
    convert add_mem (J.mul_mem_right z hv) (J.mul_mem_left v hb) using 1; ring
  exact ⟨key _ _ hx.symm, key _ _ hx⟩

section local_
variable [IsLocalRing A] [IsNoetherianRing A]

theorem krull (hp : p ∈ maximalIdeal A) (h : ∀ n, z ∈ J ⊔ span {p ^ n}) : z ∈ J := by
  have ne : span {p} ≠ ⊤ := fun e => (maximalIdeal.isMaximal A).ne_top (top_le_iff.1 (e ▸ (span_singleton_le_iff_mem _).2 hp))
  refine Ideal.Quotient.eq_zero_iff_mem.1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := A ⧸ J) _ ne).le ((Submodule.mem_iInf _).2 fun n => ?_))
  rw [Ideal.smul_top_eq_map, Ideal.span_singleton_pow]
  exact Ideal.mem_quotient_iff_mem_sup.2 (sup_comm J _ ▸ h n)

theorem reg_of_mod (hp : p ∈ maximalIdeal A) (rp : Reg J p) (rL : Reg (J ⊔ span {p}) L) : Reg J L := fun z hz => by
  refine krull hp fun n => ?_
  induction n generalizing z with
  | zero => exact mem_sup.2 ⟨z, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := mem_sup.1 (rL z (mem_sup_left hz))
    obtain ⟨w, hw⟩ := mem_sup.1 (ih v (rp _ (by convert sub_mem hz (J.mul_mem_left L hv) using 1; ring)))
    exact mem_sup.2 ⟨w, by convert add_mem hv (J.mul_mem_left p hw) using 1; ring⟩

theorem ann_lift (hp : p ∈ maximalIdeal A) (rp : Reg J p) (h : Ann (J ⊔ span {p}) x y) (h0 : x * y ∈ J) : Ann J x y := by
  refine ann_mk h0 fun z hz => krull hp fun n => ?_
  induction n generalizing z with
  | zero => exact mem_sup.2 ⟨z, by simp⟩
  | succ n ih =>
    have hz' := (h z).1 (mem_sup_left hz)
    rw [sup_right_comm] at hz'
    obtain ⟨w, hw⟩ := mem_sup.1 hz'
    obtain ⟨v, hv⟩ := mem_sup.1 hw
    have : x * w ∈ J := rp _ (by convert sub_mem (sub_mem hz (J.mul_mem_left v h0)) (J.mul_mem_left x hv) using 1; ring)
    obtain ⟨c, hc⟩ := mem_sup.1 (ih w this)
    obtain ⟨d, hd⟩ := mem_sup.1 hc
    exact mem_sup.2 ⟨c, mem_sup.2 ⟨v + p * d, by convert add_mem hv (J.mul_mem_left p hd) using 1; ring⟩⟩

theorem cm_cast (e : I = J) (h : IsCM (A ⧸ I)) : IsCM (A ⧸ J) := e ▸ h

theorem cm_of_le (hm : maximalIdeal A ∈ I.minimalPrimes) (le : I ≤ J) : IsCM (A ⧸ J) := by
  have : Ring.KrullDimLE 0 (A ⧸ J) := Ring.KrullDimLE.mk₀ fun Q hQ => by
    haveI := hQ
    have lQ : J ≤ Q.comap (Ideal.Quotient.mk J) := fun a ha => by
      show Ideal.Quotient.mk J a ∈ Q
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]; exact Q.zero_mem
    have e := le_antisymm (le_maximalIdeal (hQ.comap (Ideal.Quotient.mk J)).ne_top)
      (hm.2 ⟨hQ.comap _, le.trans lQ⟩ (le_maximalIdeal (hQ.comap (Ideal.Quotient.mk J)).ne_top))
    have hmax : (Q.comap (Ideal.Quotient.mk J)).IsMaximal := e ▸ maximalIdeal.isMaximal A
    rw [← map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q]
    exact Or.resolve_left (map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective hmax)
      (by rw [map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q]; exact hQ.ne_top)
  have : IsArtinianRing (A ⧸ J) := isArtinianRing_iff_krullDimLE_zero.2 this
  exact IsCM.of_artinian

theorem cm_top : IsCM (A ⧸ (⊤ : Ideal A)) := ⟨fun P hP => (hP.ne_top (Subsingleton.elim _ _)).elim⟩

theorem weaklyRegular_single (hr : Reg I x) : IsWeaklyRegular (A ⧸ I) [Ideal.Quotient.mk I x] := by
  rw [isWeaklyRegular_cons_iff]
  refine ⟨isSMulRegular_iff_right_eq_zero_of_smul.2 fun y hy => ?_, IsWeaklyRegular.nil _ _⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hy
  exact Ideal.Quotient.eq_zero_iff_mem.2 (hr y hy)

noncomputable def supEquiv (I : Ideal A) (x : A) :
    ((A ⧸ I) ⧸ Ideal.ofList [Ideal.Quotient.mk I x]) ≃+* A ⧸ (I ⊔ span {x}) :=
  (Ideal.quotEquivOfEq (by simp [Ideal.map_span])).trans (DoubleQuot.quotQuotEquivQuotSup I (span {x}))

theorem cm_sup (h : IsCM (A ⧸ I)) (hr : Reg I x) : IsCM (A ⧸ I ⊔ span {x}) := by
  haveI := IsCM.quotient_regular (weaklyRegular_single hr)
  exact IsCM.of_equiv (supEquiv I x)

theorem cm_of_sup (hx : x ∈ maximalIdeal A) (hne : I ≠ ⊤) (hr : Reg I x) (h : IsCM (A ⧸ I ⊔ span {x})) : IsCM (A ⧸ I) := by
  haveI : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hne
  haveI : IsLocalRing (A ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  haveI := IsCM.of_equiv (supEquiv I x).symm
  refine IsCM.of_quotient (l := [Ideal.Quotient.mk I x]) ⟨weaklyRegular_single hr, fun e => ?_⟩
  have := (IsLocalRing.le_maximalIdeal hne)
  refine (show (Ideal.ofList [Ideal.Quotient.mk I x] : Ideal (A ⧸ I)) ≠ ⊤ from fun e' => ?_) (by simpa using e.symm)
  have : (span {x}).map (Ideal.Quotient.mk I) = ⊤ := by simpa [Ideal.map_span] using e'
  have h1 : span {x} ⊔ I = ⊤ := by
    rw [eq_top_iff_one]; exact Ideal.mem_quotient_iff_mem_sup.1 (by rw [this]; trivial)
  exact (maximalIdeal.isMaximal A).ne_top (top_le_iff.1 (h1 ▸ sup_le ((span_singleton_le_iff_mem _).2 hx) (le_maximalIdeal hne)))

theorem reg_of_avoid (h : IsCM (A ⧸ I)) (hx : ∀ P ∈ I.minimalPrimes, x ∉ P) : Reg I x := fun z hz => by
  have hn : Ideal.Quotient.mk I x ∈ nonZeroDivisors (A ⧸ I) := IsCM.mem_nonZeroDivisors fun P hP hmem =>
    hx (P.comap (Ideal.Quotient.mk I)) (by rw [Ideal.minimalPrimes_eq_comap]; exact ⟨P, hP, rfl⟩) hmem
  refine Ideal.Quotient.eq_zero_iff_mem.1 ((mul_right_mem_nonZeroDivisors_eq_zero_iff hn).1 ?_)
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_comm]
  exact hz

theorem exists_reg₂ (hI : IsCM (A ⧸ I)) (hK : IsCM (A ⧸ K)) (nI : maximalIdeal A ∉ I.minimalPrimes)
    (nK : maximalIdeal A ∉ K.minimalPrimes) : ∃ x ∈ maximalIdeal A, Reg I x ∧ Reg K x := by
  classical
  by_contra hno
  have hfin : (I.minimalPrimes ∪ K.minimalPrimes).Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing A I).union (Ideal.finite_minimalPrimes_of_isNoetherianRing A K)
  have sub : (maximalIdeal A : Set A) ⊆ ⋃ P ∈ (hfin.toFinset : Set (Ideal A)), (P : Set A) := fun x hx => by
    by_contra hu
    simp only [Set.mem_iUnion, exists_prop, Set.Finite.coe_toFinset, Set.mem_union, not_exists, not_and] at hu
    exact hno ⟨x, hx, reg_of_avoid hI fun P hP => hu P (Or.inl hP), reg_of_avoid hK fun P hP => hu P (Or.inr hP)⟩
  obtain ⟨P, hP, le⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥ (fun P hP _ _ => by
    rcases (Set.Finite.mem_toFinset hfin).1 hP with h | h <;> exact h.1.1)).1 sub
  rcases (Set.Finite.mem_toFinset hfin).1 hP with h | h
  · exact nI (le_antisymm (le_maximalIdeal h.1.1.ne_top) le ▸ h)
  · exact nK (le_antisymm (le_maximalIdeal h.1.1.ne_top) le ▸ h)

theorem cm_link (h0 : IsCM (A ⧸ I)) (h1 : IsCM (A ⧸ I ⊔ span {t})) (a : Ann I t γ) (b : Ann I γ t) :
    IsCM (A ⧸ I ⊔ span {γ}) := by
  revert h0 h1 a b
  induction I using (wellFounded_gt (α := Ideal A)).induction with | _ I ih
  intro h0 h1 a b
  by_cases top : I ⊔ span {γ} = ⊤
  · exact cm_cast top.symm cm_top
  by_cases ttop : I ⊔ span {t} = ⊤
  · have : γ ∈ I := by
      obtain ⟨v, hv⟩ := mem_sup.1 (ttop ▸ Submodule.mem_top : (1 : A) ∈ I ⊔ span {t})
      convert add_mem (I.mul_mem_left γ hv) (I.mul_mem_left v (mul_mem_of_ann a)) using 1; ring
    exact cm_cast (sup_eq_left.2 ((span_singleton_le_iff_mem _).2 this)).symm h0
  by_cases mI : maximalIdeal A ∈ I.minimalPrimes
  · exact cm_of_le mI le_sup_left
  by_cases mK : maximalIdeal A ∈ (I ⊔ span {t}).minimalPrimes
  · exfalso
    have rt : Reg I t := reg_of_avoid h0 fun P hP ht => mI (by
      have e := hP.1.1
      have := mK.2 ⟨hP.1.1, sup_le hP.1.2 ((span_singleton_le_iff_mem _).2 ht)⟩ (le_maximalIdeal hP.1.1.ne_top)
      rwa [← le_antisymm (le_maximalIdeal hP.1.1.ne_top) this])
    refine ttop ((eq_top_iff_one _).2 ((b 1).1 ?_))
    simpa using rt γ (mul_mem_of_ann a)
  obtain ⟨x, hx, r1, r2⟩ := exists_reg₂ h0 h1 mI mK
  obtain ⟨r3, a', b'⟩ := link_step a b r1 r2
  have hnx : x ∉ I := fun hmem => top (by
    rw [eq_top_iff_one]; exact mem_sup_left (r1 1 (by simpa using hmem)))
  refine cm_of_sup hx top r3 (cm_cast (sup_right_comm _ _ _) (ih (I ⊔ span {x}) ?_ (cm_sup h0 r1) ?_ a' b'))
  · exact left_lt_sup.2 (by simpa [span_singleton_le_iff_mem] using hnx)
  · exact cm_cast (sup_right_comm _ _ _) (cm_sup h1 r2)

end local_

end ArtinAllFieldsProofs.AugmentedRing
