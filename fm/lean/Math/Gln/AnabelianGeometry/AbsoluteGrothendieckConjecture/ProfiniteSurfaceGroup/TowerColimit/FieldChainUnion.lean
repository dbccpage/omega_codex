import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerColimit
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

def co_f {k : Type} [Field k] {KK : ℕ → Type} [∀ i : ℕ, Field (KK i)] [∀ i : ℕ, Algebra k (KK i)]
    (j : ∀ i : ℕ, KK i →ₐ[k] KK (i + 1)) (m n : ℕ) (h : m ≤ n) : KK m →ₐ[k] KK n :=
  Nat.leRecOn h (@fun i g => (j i).comp g) (AlgHom.id k _)

theorem co_lim {k : Type} [Field k] {KK : ℕ → Type} [∀ i : ℕ, Field (KK i)] [∀ i : ℕ, Algebra k (KK i)]
    (j : ∀ i : ℕ, KK i →ₐ[k] KK (i + 1)) {E : Type} [Group E] (ac : ∀ i : ℕ, E →* RingAut (KK i))
    (hj : ∀ (i : ℕ) (e : E) (z : KK i), j i (ac i e z) = ac (i + 1) e (j i z)) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ι : ∀ i : ℕ, KK i →ₐ[k] L) (al : E →* RingAut L),
      (∀ (i : ℕ) (z : KK i), ι (i + 1) (j i z) = ι i z) ∧ (∀ w : L, ∃ (i : ℕ) (z : KK i), ι i z = w) ∧
      ∀ (i : ℕ) (e : E) (z : KK i), al e (ι i z) = ι i (ac i e z) := by
  have h0 : ∀ (m : ℕ) (z : KK m), co_f j m m le_rfl z = z := fun m z => by
    rw [co_f, Nat.leRecOn_self]; rfl
  have h1 : ∀ (m n : ℕ) (h : m ≤ n) (h' : m ≤ n + 1) (z : KK m), co_f j m (n + 1) h' z = j n (co_f j m n h z) :=
    fun m n h h' z => by rw [co_f, Nat.leRecOn_succ h]; rfl
  have : DirectedSystem KK (co_f j · · ·) := ⟨fun m z => h0 m z, fun n m l h h' z => by
    induction n, h' using Nat.le_induction with
    | base => rw [h0]
    | succ n h' ih => rw [h1 m n h', ih, h1 l n (h.trans h')]⟩
  have h2 : ∀ (e : E) (m n : ℕ) (h : m ≤ n) (z : KK m), co_f j m n h (ac m e z) = ac n e (co_f j m n h z) :=
    fun e m n h z => by
      induction n, h using Nat.le_induction with
      | base => rw [h0, h0]
      | succ n h ih => rw [h1 m n h, h1 m n h, ih, hj]
  let L : Type := DirectLimit KK (co_f j)
  let r : E → L →+* L := fun e => DirectLimit.Ring.lift KK (co_f j) L
    (fun i => (DirectLimit.Ring.of KK (co_f j) i).comp (ac i e : KK i ≃+* KK i).toRingHom) fun m n h z => by
      change DirectLimit.Ring.of KK (co_f j) n (ac n e _) = DirectLimit.Ring.of KK (co_f j) m (ac m e z)
      rw [← h2, DirectLimit.Ring.of_f]
  have hr : ∀ (e : E) (i : ℕ) (z : KK i), r e ⟦⟨i, z⟩⟧ = ⟦⟨i, ac i e z⟩⟧ := fun _ _ _ => rfl
  have hm : ∀ (e e' : E) (w : L), r (e * e') w = r e (r e' w) := fun e e' w => by
    obtain ⟨i, z, rfl⟩ := DirectLimit.exists_eq_mk _ w
    rw [hr, hr, hr, map_mul]; rfl
  have ho : ∀ w : L, r 1 w = w := fun w => by
    obtain ⟨i, z, rfl⟩ := DirectLimit.exists_eq_mk _ w
    rw [hr, map_one]; rfl
  let al : E →* RingAut L := MonoidHom.mk' (fun e =>
    { r e with
      invFun := r e⁻¹
      left_inv := fun w => (hm _ _ w).symm.trans (by rw [inv_mul_cancel, ho])
      right_inv := fun w => (hm _ _ w).symm.trans (by rw [mul_inv_cancel, ho]) }) fun e e' => RingEquiv.ext (hm e e')
  refine ⟨L, inferInstance, inferInstance, fun i => DirectLimit.Algebra.of KK (co_f j) i, al, fun i z => ?_,
    fun w => ?_, fun _ _ _ => rfl⟩
  · have h := DirectLimit.Ring.of_f (G := KK) (f := co_f j) (Nat.le_succ i) z
    rw [h1 i i le_rfl, h0] at h
    exact h
  · obtain ⟨i, z, rfl⟩ := DirectLimit.exists_eq_mk _ w
    exact ⟨i, z, rfl⟩

theorem co_cap {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (N : ℕ → Subgroup F) [∀ i : ℕ, (N i).Normal] (h1 : ∀ i : ℕ, IsClosed (N i : Set F)) (h2 : ∀ i : ℕ, N (i + 1) ≤ N i)
    (h3 : ∀ f : F, (∀ i : ℕ, f ∈ N i) → f = 1) {A : Subgroup F} (hA : IsClosed (A : Set F)) {f : F}
    (hf : ∀ i : ℕ, f ∈ A ⊔ N i) : f ∈ A := by
  have hc : ∀ i : ℕ, IsClosed {a : F | a ∈ A ∧ a⁻¹ * f ∈ N i} := fun i =>
    hA.inter ((h1 i).preimage (continuous_inv.mul continuous_const))
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i : ℕ => {a : F | a ∈ A ∧ a⁻¹ * f ∈ N i}) (fun i a ha => ⟨ha.1, h2 i ha.2⟩) (fun i => by
      obtain ⟨a, ha, m, hm, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hf i)
      exact ⟨a, ha, by simpa using hm⟩) (hc 0).isCompact hc
  rw [Set.mem_iInter] at ha
  rw [← inv_mul_eq_one.1 (h3 _ fun i => (ha i).2)]
  exact (ha 0).1

theorem co_val {k : Type} [Field k] {KK : ℕ → Type} [∀ i : ℕ, Field (KK i)] [∀ i : ℕ, Algebra k (KK i)]
    (j : ∀ i : ℕ, KK i →ₐ[k] KK (i + 1)) {L : Type} [Field L] [Algebra k L] (ι : ∀ i : ℕ, KK i →ₐ[k] L)
    (h1 : ∀ (i : ℕ) (z : KK i), ι (i + 1) (j i z) = ι i z) (h2 : ∀ w : L, ∃ (i : ℕ) (z : KK i), ι i z = w)
    (O : ∀ i : ℕ, Place k (KK i)) (hO : ∀ (i : ℕ) (z : KK i), j i z ∈ (O (i + 1)).1 ↔ z ∈ (O i).1) :
    ∃ P : Place k L, ∀ (i : ℕ) (z : KK i), ι i z ∈ P.1 ↔ z ∈ (O i).1 := by
  have up : ∀ (m n : ℕ) (_ : m ≤ n) (z : KK m), ∃ z' : KK n, ι n z' = ι m z ∧ (z' ∈ (O n).1 ↔ z ∈ (O m).1) :=
    fun m n h z => by
      induction n, h using Nat.le_induction with
      | base => exact ⟨z, rfl, Iff.rfl⟩
      | succ n h ih =>
        obtain ⟨z', a1, a2⟩ := ih
        exact ⟨j n z', (h1 n z').trans a1, (hO n z').trans a2⟩
  have two : ∀ {a b : L}, (∃ (i : ℕ) (z : KK i), ι i z = a ∧ z ∈ (O i).1) →
      (∃ (i : ℕ) (z : KK i), ι i z = b ∧ z ∈ (O i).1) →
      ∃ (i : ℕ) (z z' : KK i), ι i z = a ∧ ι i z' = b ∧ z ∈ (O i).1 ∧ z' ∈ (O i).1 := by
    rintro _ _ ⟨i, z, rfl, hz⟩ ⟨i', z', rfl, hz'⟩
    obtain ⟨u, u1, u2⟩ := up i _ (le_max_left i i') z
    obtain ⟨v, v1, v2⟩ := up i' _ (le_max_right i i') z'
    exact ⟨_, u, v, u1, v1, u2.2 hz, v2.2 hz'⟩
  let P : ValuationSubring L :=
    { carrier := {w | ∃ (i : ℕ) (z : KK i), ι i z = w ∧ z ∈ (O i).1}
      mul_mem' := fun ha hb => by
        obtain ⟨i, z, z', rfl, rfl, a, b⟩ := two ha hb
        exact ⟨i, z * z', map_mul _ _ _, mul_mem a b⟩
      add_mem' := fun ha hb => by
        obtain ⟨i, z, z', rfl, rfl, a, b⟩ := two ha hb
        exact ⟨i, z + z', map_add _ _ _, add_mem a b⟩
      one_mem' := ⟨0, 1, map_one _, one_mem _⟩
      zero_mem' := ⟨0, 0, map_zero _, zero_mem _⟩
      neg_mem' := fun ⟨i, z, a, b⟩ => ⟨i, -z, by rw [map_neg, a], neg_mem b⟩
      mem_or_inv_mem' := fun w => by
        obtain ⟨i, z, rfl⟩ := h2 w
        exact ((O i).1.mem_or_inv_mem z).imp (fun h => ⟨i, z, rfl, h⟩) fun h => ⟨i, z⁻¹, map_inv₀ _ _, h⟩ }
  have hP : ∀ (i : ℕ) (z : KK i), ι i z ∈ P ↔ z ∈ (O i).1 := fun i z => by
    refine ⟨?_, fun h => ⟨i, z, rfl, h⟩⟩
    rintro ⟨i', z', a, b⟩
    obtain ⟨u, u1, u2⟩ := up i _ (le_max_left i i') z
    obtain ⟨v, v1, v2⟩ := up i' _ (le_max_right i i') z'
    obtain rfl : u = v := (ι _).injective (u1.trans (v1.trans a).symm)
    exact u2.1 (v2.2 b)
  refine ⟨⟨P, fun c => ?_, fun h => (O 0).2.2 (eq_top_iff.2 fun z _ => (hP 0 z).1 (h ▸ ValuationSubring.mem_top _))⟩, hP⟩
  rw [← (ι 0).commutes c, hP]
  exact (O 0).2.1 c

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerColimit
