import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.BernsteinRelations
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.KoszulPermutation.RepresentedOperators
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.KoszulPermutation.PermTw
open CategoryTheory _root_.ArtinAllFields.EF.An _root_.ArtinAllFields.EF.An.IwahoriModuleEnd ArtinSoluble ArtinSoluble.L

variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] (V : Places p K)

def hXt {R : Type} [CommRing R] (M : ∀ u, LocalMonoidModule N R (V.𝒦 u)) (a : V.ι × Fin N) : V.ind M ⟶ V.ind M :=
  V.hecke M a.1 (IwahoriModuleEnd.X (V.ϖ a.1) (V.q a.1) a.2)

theorem X_mem' (u : V.ι) (k : Fin N) : IwahoriModuleEnd.X (V.ϖ u) (V.q u) k ∈ IwahoriModuleEnd.ring (intg (V.𝒦 u) N) := (V.unif u).X_mem_ring_intg k

section
variable {V} {R : Type} [CommRing R] {M : ∀ u, LocalMonoidModule N R (V.𝒦 u)} (h : V.Good M)
  (hA : ∀ u, IsAct (intg (V.𝒦 u) N) fun g => (M u).A g)
include h hA

theorem hecke_sub' {u : V.ι} {a b : IwahoriModuleEnd (V.𝒦 u) N} (ha : a ∈ IwahoriModuleEnd.ring (intg (V.𝒦 u) N)) (hb : b ∈ IwahoriModuleEnd.ring (intg (V.𝒦 u) N)) :
    V.hecke M u (a - b) = V.hecke M u a - V.hecke M u b := by
  have e := h.hecke_add (hA u) (sub_mem ha hb) hb
  rw [sub_add_cancel] at e
  rw [e, add_sub_cancel_right]

theorem hecke_nsmul' {u : V.ι} {a : IwahoriModuleEnd (V.𝒦 u) N} (ha : a ∈ IwahoriModuleEnd.ring (intg (V.𝒦 u) N)) (q : ℕ) :
    V.hecke M u (q • a) = q • V.hecke M u a := by
  induction q with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    have e := h.hecke_add (hA u) (zero_mem (IwahoriModuleEnd.ring (intg (V.𝒦 u) N))) (zero_mem (IwahoriModuleEnd.ring (intg (V.𝒦 u) N)))
    rw [add_zero] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  | succ q ih => rw [succ_nsmul, succ_nsmul, h.hecke_add (hA u) (nsmul_mem ha q) ha, ih]

theorem hXt_comm (a a' : V.ι × Fin N) : hXt V M a ≫ hXt V M a' = hXt V M a' ≫ hXt V M a := by
  obtain ⟨u, i⟩ := a
  obtain ⟨v, j⟩ := a'
  simp only [hXt]
  obtain rfl | n := eq_or_ne u v
  · rw [← h.hecke_mul (hA u) (X_mem' V u i) (X_mem' V u j), ← h.hecke_mul (hA u) (X_mem' V u j) (X_mem' V u i),
      ((V.unif u).X_comm i j).eq]
  · exact h.hecke_comm n (hA u) (X_mem' V u i) (hA v) (X_mem' V v j)

theorem list_rep (u : V.ι) (L : List (IwahoriModuleEnd (V.𝒦 u) N))
    (hL : ∀ z ∈ L, z ∈ {x | ∃ i j : Fin N, i ≠ j ∧ x = V.q u • IwahoriModuleEnd.X (V.ϖ u) (V.q u) i - IwahoriModuleEnd.X (V.ϖ u) (V.q u) j}) :
    L.prod ∈ IwahoriModuleEnd.ring (intg (V.𝒦 u) N) ∧ (∀ a, V.hecke M u L.prod ≫ hXt V M a = hXt V M a ≫ V.hecke M u L.prod) ∧
    ∀ (e b : ℕ) (y : V.ι → Fin N → R), (∀ u i i', i ≠ i' → (V.q u : R) * y u i - y u i' ∣ (p : R) ^ b) →
      Rep (hXt V M) p e b (fun a => y a.1 a.2) (V.hecke M u L.prod) L.length := by
  induction L with
  | nil =>
    simp only [List.prod_nil, h.hecke_one, List.length_nil]
    exact ⟨one_mem _, fun a => by rw [Category.id_comp, Category.comp_id], fun e b y _ => rep_id⟩
  | cons z L ih =>
    obtain ⟨m, c, r⟩ := ih fun w hw => hL w (List.mem_cons_of_mem z hw)
    obtain ⟨i, j, hij, rfl⟩ := hL _ List.mem_cons_self
    have hz : V.q u • IwahoriModuleEnd.X (V.ϖ u) (V.q u) i - IwahoriModuleEnd.X (V.ϖ u) (V.q u) j ∈ IwahoriModuleEnd.ring (intg (V.𝒦 u) N) :=
      sub_mem (nsmul_mem (X_mem' V u i) _) (X_mem' V u j)
    have hZ : V.hecke M u (V.q u • IwahoriModuleEnd.X (V.ϖ u) (V.q u) i - IwahoriModuleEnd.X (V.ϖ u) (V.q u) j) =
        V.q u • hXt V M (u, i) - hXt V M (u, j) := by
      rw [hecke_sub' h hA (nsmul_mem (X_mem' V u i) _) (X_mem' V u j), hecke_nsmul' h hA (X_mem' V u i)]; rfl
    rw [List.prod_cons, h.hecke_mul (hA u) hz m, hZ, List.length_cons]
    refine ⟨mul_mem hz m, fun a => ?_, fun e b y hy => ?_⟩
    · rw [Category.assoc, c, ← Category.assoc, ← comm_factor (V.q u) (u, i) (u, j) (fun a' => hXt_comm h hA a a'),
        Category.assoc]
    · rw [add_comm]
      exact rep_comp (rep_factor (V.q u) (u, i) (u, j) (hy u i j hij)) (r e b y hy) c
end

theorem main (π : V.ι → Equiv.Perm (Fin N)) : ∃ m : ℕ, ∀ (R : Type) [CommRing R] (M : ∀ u, LocalMonoidModule N R (V.𝒦 u)),
    V.Good M → (∀ u, IsAct (intg (V.𝒦 u) N) fun g => (M u).A g) →
    ∃ T T' : V.ind M ⟶ V.ind M, (∀ u k, T ≫ hXt V M (u, k) = hXt V M (u, π u k) ≫ T ∧
        T' ≫ hXt V M (u, π u k) = hXt V M (u, k) ≫ T') ∧
      T ≫ T' = T' ≫ T ∧ ∀ (e b : ℕ) (y : V.ι → Fin N → R), (∀ u i i', i ≠ i' → (V.q u : R) * y u i - y u i' ∣ (p : R) ^ b) →
      ∃ (l : R) (s : V.ι × Fin N → (V.ind M ⟶ V.ind M)), l ∣ (p : R) ^ (m * b) ∧
        (∀ a a', s a ≫ hXt V M a' = hXt V M a' ≫ s a) ∧
        p ^ (m * e) • (T ≫ T') = l • 𝟙 _ + ∑ a, s a ≫ (p ^ e • hXt V M a - y a.1 a.2 • 𝟙 _) := by
  classical
  choose τ hτ τ' hτ' hc hπ hcl using fun u => (V.unif u).exists_perm (π u)
  choose L hL hLp using fun u => Submonoid.exists_list_of_mem_closure (hcl u)
  refine ⟨∑ u, (L u).length, fun R _ M h hA => ?_⟩
  have claim : ∀ s : Finset V.ι, ∃ T T' : V.ind M ⟶ V.ind M,
      (∀ u ∈ s, ∀ k, T ≫ hXt V M (u, k) = hXt V M (u, π u k) ≫ T ∧ T' ≫ hXt V M (u, π u k) = hXt V M (u, k) ≫ T') ∧
      (∀ v ∉ s, ∀ z ∈ IwahoriModuleEnd.ring (intg (V.𝒦 v) N), T ≫ V.hecke M v z = V.hecke M v z ≫ T ∧
        T' ≫ V.hecke M v z = V.hecke M v z ≫ T') ∧
      T ≫ T' = T' ≫ T ∧
      ∀ (e b : ℕ) (y : V.ι → Fin N → R), (∀ u i i', i ≠ i' → (V.q u : R) * y u i - y u i' ∣ (p : R) ^ b) →
        Rep (hXt V M) p e b (fun a => y a.1 a.2) (T ≫ T') (∑ u ∈ s, (L u).length) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨𝟙 _, 𝟙 _, fun u hu => absurd hu (Finset.notMem_empty u), fun v _ z _ => ⟨by simp, by simp⟩, rfl,
        fun e b y _ => ?_⟩
      rw [Finset.sum_empty, Category.comp_id]
      exact rep_id
    | insert u s hu ih =>
      obtain ⟨T, T', hI, hC, hTT, hR⟩ := ih
      have cu := hC u hu
      have hne : ∀ v ∈ s, u ≠ v := fun v hv e => hu (e ▸ hv)
      have hHH : V.hecke M u (τ u) ≫ V.hecke M u (τ' u) = V.hecke M u (τ' u) ≫ V.hecke M u (τ u) := by
        rw [← h.hecke_mul (hA u) (hτ u) (hτ' u), ← h.hecke_mul (hA u) (hτ' u) (hτ u), (hc u).eq]
      have e1 : (T ≫ V.hecke M u (τ u)) ≫ (T' ≫ V.hecke M u (τ' u)) =
          (T ≫ T') ≫ (V.hecke M u (τ u) ≫ V.hecke M u (τ' u)) := by
        simp only [Category.assoc]
        rw [← Category.assoc (V.hecke M u (τ u)) T', (cu _ (hτ u)).2.symm, Category.assoc]
      have e2 : (T' ≫ V.hecke M u (τ' u)) ≫ (T ≫ V.hecke M u (τ u)) =
          (T' ≫ T) ≫ (V.hecke M u (τ' u) ≫ V.hecke M u (τ u)) := by
        simp only [Category.assoc]
        rw [← Category.assoc (V.hecke M u (τ' u)) T, (cu _ (hτ' u)).1.symm, Category.assoc]
      refine ⟨T ≫ V.hecke M u (τ u), T' ≫ V.hecke M u (τ' u), fun v hv k => ?_, fun v hv z hz => ?_,
        by rw [e1, e2, hTT, hHH], fun e b y hy => ?_⟩
      · rcases Finset.mem_insert.1 hv with rfl | hv
        · simp only [hXt]
          constructor
          · rw [Category.assoc, ← h.hecke_mul (hA v) (hτ v) (X_mem' V v k), (hπ v k).1,
              h.hecke_mul (hA v) (X_mem' V v _) (hτ v), ← Category.assoc, (cu _ (X_mem' V v _)).1, Category.assoc]
          · rw [Category.assoc, ← h.hecke_mul (hA v) (hτ' v) (X_mem' V v _), (hπ v k).2,
              h.hecke_mul (hA v) (X_mem' V v _) (hτ' v), ← Category.assoc, (cu _ (X_mem' V v _)).2, Category.assoc]
        · obtain ⟨i1, i2⟩ := hI v hv k
          have n := hne v hv
          simp only [hXt] at i1 i2 ⊢
          constructor
          · rw [Category.assoc, h.hecke_comm n (hA u) (hτ u) (hA v) (X_mem' V v k), ← Category.assoc, i1, Category.assoc]
          · rw [Category.assoc, h.hecke_comm n (hA u) (hτ' u) (hA v) (X_mem' V v _), ← Category.assoc, i2,
              Category.assoc]
      · have n : u ≠ v := fun e => hv (e ▸ Finset.mem_insert_self u s)
        obtain ⟨i1, i2⟩ := hC v (fun m => hv (Finset.mem_insert_of_mem m)) z hz
        constructor
        · rw [Category.assoc, h.hecke_comm n (hA u) (hτ u) (hA v) hz, ← Category.assoc, i1, Category.assoc]
        · rw [Category.assoc, h.hecke_comm n (hA u) (hτ' u) (hA v) hz, ← Category.assoc, i2, Category.assoc]
      · obtain ⟨m, c, r⟩ := list_rep h hA u (L u) (hL u)
        rw [Finset.sum_insert hu, add_comm, e1, ← h.hecke_mul (hA u) (hτ u) (hτ' u), ← hLp u]
        exact rep_comp (hR e b y hy) (r e b y hy) c
  obtain ⟨T, T', hI, -, hTT, hR⟩ := claim Finset.univ
  exact ⟨T, T', fun u k => hI u (Finset.mem_univ u) k, hTT, fun e b y hy => hR e b y hy⟩

end ArtinAllFieldsProofs.KoszulPermutation.PermTw
