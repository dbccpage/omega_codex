import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Lemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GenericTwist.CharacterLists
noncomputable section
namespace ArtinSoluble.L.Purity₂.PurityLeadingForms
variable {k Γ Y κ ι : Type} [Field k] [Group Γ] [MulAction Γ Y] {N L : Subgroup Γ} {η η' : Γ → kˣ} {Q : Set Y}

variable (Q L η) in
def eigs : Submodule k (Y → k) where
  carrier := {u | Eig L η u ∧ ∀ z ∉ Q, u z = 0}
  zero_mem' := ⟨.zero, fun _ _ => rfl⟩
  add_mem' a b := ⟨a.1.add b.1, fun z n => by simp [a.2 z n, b.2 z n]⟩
  smul_mem' c _ a := ⟨a.1.smul c, fun z n => by simp [a.2 z n]⟩

variable (Q L η) in
def ord : ℕ := Module.finrank k (eigs L η Q)

theorem exists_eig_on (c : IsChar L η) {z : Y} (h : SameAt L z η 1) : ∃ u : Y → k, Eig L η u ∧ u z = 1 ∧ ∀ t ∉ orb L z, u t = 0 := by
  obtain ⟨u, o, e⟩ := exists_eig c z h
  refine ⟨(orb L z).indicator (u ·), fun l m t => ?_, by simp [mem_orb_self, o], fun t n => by simp [n]⟩
  by_cases h : t ∈ orb L z <;> simp [h, smul_mem_orb m, e l m]

theorem ord_eq [Finite κ] (c : IsChar L η) {w : κ → Y} (mem : ∀ z, z ∈ Q ↔ ∃ i, z ∈ orb L (w i)) (inj : ∀ i j, w i ∈ orb L (w j) → i = j) :
    FiniteDimensional k (eigs L η Q) ∧ ord L η Q = Nat.card {i // SameAt L (w i) η 1} := by
  have := Fintype.ofFinite {i // SameAt L (w i) η 1}
  suffices e : eigs L η Q ≃ₗ[k] ({i // SameAt L (w i) η 1} → k) from ⟨e.symm.finiteDimensional, e.finrank_eq.trans (by simp)⟩
  refine .ofBijective (LinearMap.funLeft k k (w ·.1) ∘ₗ Submodule.subtype _) ⟨(injective_iff_map_eq_zero _).2 fun u e => ?_, fun a => ?_⟩
  · ext z
    by_contra n
    obtain ⟨i, l, m, rfl⟩ := (mem z).1 (by_contra fun h => n (u.2.2 z h))
    rw [u.2.1 l m] at n
    have n := right_ne_zero_of_mul n
    exact n (congrFun e ⟨i, fun l m s => Units.ext ((mul_eq_right₀ n).1 ((u.2.1 l m _).symm.trans (congrArg _ s)))⟩)
  choose u e o z using fun i : {i // SameAt L (w i) η 1} => exists_eig_on c i.2
  refine ⟨∑ i, a i • ⟨u i, e i, fun t n => z i t fun m => n ((mem t).2 ⟨_, m⟩)⟩, funext fun j => ?_⟩
  rw [map_sum, Finset.sum_apply, Fintype.sum_eq_single j fun i n => by simp [z i _ (mt (inj j i) (Subtype.coe_ne_coe.2 n.symm))]]
  simp [o]

theorem ord_le [N.FiniteIndex] [Fintype ι] {θ : ι → Γ → kˣ} (li : Lists N L θ) (c : IsChar L η) (st : ∀ l ∈ L, ∀ z ∈ Q, l • z ∈ Q)
    [∀ i, FiniteDimensional k (eigs L (η * θ i) Q)] : ord N η Q ≤ ∑ i, ord L (η * θ i) Q := by
  let b (i) := (Units.coeHom k).comp (li.char i).1.hom
  have ind : LinearIndependent k fun i => ⇑(b i) := (linearIndependent_monoidHom L k).comp b fun i j e =>
    li.inj i j fun g m => Units.ext (DFunLike.congr_fun e (⟨g, m⟩ : L))
  have ind (a a' : ι → k) (h : ∀ l ∈ L, ∑ i, a i * θ i l = ∑ i, a' i * θ i l) : a = a' :=
    funext (Fintype.linearIndependent_iffₛ.1 ind a a' (funext fun l => by simp only [Finset.sum_apply]; exact h l l.2))
  have span (f : Γ → k) (h : ∀ n ∈ N, ∀ l ∈ L, f (n * l) = f l) : ∃ a : ι → k, ∀ l ∈ L, ∑ i, a i * θ i l = f l := by
    have := Fintype.ofFinite (L ⧸ N.subgroupOf L)
    let A := Matrix.vecMulLinear (R := k) (.of fun i (q : L ⧸ N.subgroupOf L) => (θ i q.out.1⁻¹ : k))
    have key (f : Γ → k) (h : ∀ n ∈ N, ∀ l ∈ L, f (n * l) = f l) (a) (e : A a = fun q => f q.out.1⁻¹) (l) (m : l ∈ L) : ∑ i, a i * θ i l = f l := by
      obtain ⟨n, o⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf L) ⟨l, m⟩⁻¹
      have k : n.1.1⁻¹ ∈ N := n⁻¹.2
      simpa [A, Matrix.vecMul, dotProduct, o, h _ k l m, fun i => (li.char i).1 _ (li.le k) l m, fun i => (li.char i).2 _ k]
        using congrFun e (QuotientGroup.mk ⟨l, m⟩⁻¹)
    exact ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A) (by simp [li.card, Subgroup.relIndex, Subgroup.index])).1
      ((injective_iff_map_eq_zero _).2 fun a e => ind _ _ (by simpa using key 0 (by simp) a e)) _).imp (key f h)
  let A : (∀ i, eigs L (η * θ i) Q) →ₗ[k] Y → k := ∑ i, Submodule.subtype _ ∘ₗ LinearMap.proj i
  refine (Submodule.finrank_mono (t := A.range) fun u h => ?_).trans (A.finrank_range_le.trans (Module.finrank_pi_fintype k).le)
  choose a e using fun z => span (fun l => u (l • z) / η l) fun n i l j => by
    simp [mul_smul, h.1 n i, c n (li.le i) l j, mul_div_mul_left]
  refine ⟨fun i => ⟨(a · i), fun g m z => congrFun (ind _ (fun i => η g * θ i g * a z i) fun l j => ?_) i,
    fun z n => congrFun (ind _ 0 fun l j => ?_) i⟩, funext fun z => ?_⟩
  · trans η g * ∑ i, a z i * θ i (l * g)
    · rw [e _ l j, e _ _ (mul_mem j m), c l j g m, mul_smul]; push_cast; field_simp
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(li.char i).1 l j g m]; push_cast; ring
  · simpa [e _ l j] using h.2 (l • z) fun m => n (by simpa using st _ (inv_mem j) _ m)
  · simpa [A, c.map_one, fun i => (li.char i).1.map_one] using e z 1 (one_mem _)

end ArtinSoluble.L.Purity₂.PurityLeadingForms
