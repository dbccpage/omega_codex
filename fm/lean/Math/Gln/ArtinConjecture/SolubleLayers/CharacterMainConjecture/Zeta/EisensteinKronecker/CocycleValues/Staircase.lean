import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Staircases.Alternating
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Equivariant
noncomputable section
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.Val
open Z.K StaircaseComplexes Finsupp
variable {ι V M Γ I : Type} [AddCommGroup V] [AddCommGroup M] [CommGroup Γ] [MulAction Γ I]

theorem kos_mem' {T : ι → V → V} {c : List ι → V} {J : List ι} {H : AddSubgroup V}
    (h : ∀ g (K : List ι), K.Sublist J → K.length + 1 = J.length → T g (c K) ∈ H) : kos T c J ∈ H := by
  induction J generalizing c with
  | nil => exact zero_mem _
  | cons a J ih => exact sub_mem (h _ _ (by simp) rfl) (ih fun g K s l => h g _ (s.cons_cons a) (by simpa))

theorem stair_sub {d : V →+ V} {T : ι → V →+ V} {A B u e e'} (h : IsKoszulStaircase d (T ·) A B u e) (h' : IsKoszulStaircase d (T ·) A B u e') :
    IsKoszulStaircase d (T ·) A B u fun J => e J - e' J := fun J s =>
  ⟨sub_mem (h J s).1 (h' J s).1, by rw [kos_sub, map_sub, sub_sub_sub_comm]; exact sub_mem (h J s).2 (h' J s).2⟩

theorem stair_end {d : V →+ V} {T : ι → V →+ V} {A B : ℕ → AddSubgroup V} {u e} (st : IsKoszulStaircase d (T ·) A B u e)
    (dd : ∀ v, d (d v) = 0) (TT : ∀ a b v, T a (T b v) = T b (T a v)) (dT : ∀ a v, d (T a v) = T a (d v))
    (TA : ∀ j g, ∀ v ∈ A j, T g v ∈ A j) (TB : ∀ j g, ∀ v ∈ B j, T g v ∈ B j) (le : ∀ j, A j ≤ B j)
    (eA : ∀ j < u.length, ∀ x ∈ A (j + 1), d x = 0 → ∃ a ∈ A j, d a = x)
    (eB : ∀ j < u.length, ∀ x ∈ B (j + 1), d x = 0 → ∃ a ∈ B j, d a = x) (h0 : ∃ a ∈ A u.length, d a = d (e [])) :
    ∃ h : List ι → V, (∀ J, h J ∈ B 0) ∧ ∃ a ∈ A 0, d a = d (e u - kos (T ·) h u) := by
  suffices ∀ k j, u.length = j + k → ∃ h : List ι → V, (∀ J, h J ∈ B j) ∧
      ∀ J : List ι, J.Sublist u ∧ J.length = k → ∃ a ∈ A j, d a = d (e J - kos (T ·) h J) from
    (this u.length 0 (by simp)).imp fun h k => ⟨k.1, k.2 u (by simp)⟩
  intro k
  induction k with intro j hj
  | zero => exact ⟨0, by simp, fun J h => by simpa [List.length_eq_zero_iff.1 h.2, kos, hj] using h0⟩
  | succ k ih =>
    obtain ⟨h, hB, q⟩ := ih (j + 1) (by omega)
    have (J : List ι) : ∃ b ∈ B j, J.Sublist u ∧ J.length = k → e J - kos (T ·) h J - d b ∈ A (j + 1) := by
      by_cases s : J.Sublist u ∧ J.length = k; swap
      · exact ⟨0, zero_mem _, fun h => (s h).elim⟩
      obtain ⟨a, ha, z⟩ := q J s
      obtain ⟨b, hb, z⟩ := eB j (by omega) (e J - kos (T ·) h J - a) (sub_mem (sub_mem (by convert (st J s.1).1 using 2; omega)
        (kos_mem fun g K _ => TB _ _ _ (hB K))) (le _ ha)) (by rw [map_sub, z, sub_self])
      exact ⟨b, hb, fun _ => by simpa [z]⟩
    choose b hb q using this
    refine ⟨b, hb, fun J s => eA j (by omega) _ ?_ (dd _)⟩
    have x := (st J s.1).2
    rw [show u.length - J.length = j by omega] at x
    have y : kos (T ·) (fun J => e J - kos (T ·) h J - d (b J)) J ∈ A (j + 1) :=
      kos_mem' fun g K a l => TA _ _ _ (q K ⟨a.trans s.1, by omega⟩)
    rw [kos_sub, kos_sub, kos_kos TT, ← kos_hom d dT] at y
    simpa using add_mem x y

variable (g : ι → Γ)

def move (i : ι) (z : List Γ →₀ ℤ) : List Γ →₀ ℤ := z.mapDomain (List.map (g i * ·)) - z

def chainAux : ℕ → List ι → List Γ →₀ ℤ
  | 0, _ => single [1] 1
  | n + 1, J => (kos (move g) (chainAux n) J).mapDomain (· ++ [1])

def chain (J : List ι) : List Γ →₀ ℤ := chainAux g J.length J

theorem chain_nil : chain g [] = single [1] 1 := rfl

theorem chain_eq {J : List ι} (h : J ≠ []) : chain g J = (kos (move g) (chain g) J).mapDomain (· ++ [1]) := by
  obtain ⟨a, J, rfl⟩ := List.exists_cons_of_ne_nil h
  exact congrArg (mapDomain _) (kos_congr fun K l => by rw [chain, Nat.succ_injective l])

theorem chain_mem {S : AddSubgroup M} {f : List Γ → M} {J : List ι} (h : ∀ t, t.length = J.length + 1 → f t ∈ S) :
    linearCombination ℤ f (chain g J) ∈ S := by
  induction hn : J.length generalizing J f with
  | zero => obtain rfl := List.length_eq_zero_iff.1 hn; simpa [chain_nil] using h [1] rfl
  | succ n ih =>
    rw [chain_eq g (by grind), linearCombination_mapDomain]
    refine kos_mem (H := S.comap (linearCombination ℤ _).toAddMonoidHom) fun i K l => ?_
    simp only [AddSubgroup.mem_comap, move, map_sub, LinearMap.toAddMonoidHom_coe, linearCombination_mapDomain]
    apply sub_mem <;> exact ih (fun t e => h _ (by simp; omega)) (by omega)

variable {R : Type} [CommRing R] [Module R M] {ρ : Representation R Γ M}

variable (ρ I) in
def op (i : ι) : (List I → M) →+ List I → M := (cochainRep ρ I (g i)).toAddMonoidHom - .id _

theorem op_apply (i) (c : List I → M) : op I g ρ i c = cochainRep ρ I (g i) c - c := rfl

theorem op_comm (a b) (c : List I → M) : op I g ρ a (op I g ρ b c) = op I g ρ b (op I g ρ a c) := by
  simp only [op_apply, (cochainRep ρ I _).map_sub, ← Module.End.mul_apply, ← map_mul, mul_comm]; abel

theorem cob_op (a) (c : List I → M) : cobHom (op I g ρ a c) = op I g ρ a (cobHom c) := by
  rw [op_apply, map_sub, cobHom_apply, cochainRep_cob]; rfl

def steps (c : List I → M) (x : I) (J : List ι) (s : List I) : M :=
  linearCombination ℤ (fun t : List Γ => c (t.map (· • x) ++ s)) (chain g J)

theorem cob_steps {c : List I → M} (hc : Equivariant ρ c) (z : ∀ s, cob c s = 0) (x : I) (J : List ι) :
    cob (steps g c x J) - kos (op I g ρ ·) (steps g c x) J = if J.length = 0 then c else 0 := by
  have cone {f : List I → M} (z : ∀ s, cob f s = 0) : cob (fun s => f (x :: s)) = f := funext fun s => (sub_eq_zero.1 (z (x :: s))).symm
  induction hn : J.length generalizing J with
  | zero => obtain rfl := List.length_eq_zero_iff.1 hn; unfold steps; simpa [kos, chain_nil] using cone z
  | succ n ih =>
    have e : steps g c x J = fun s => kos (op I g ρ ·) (steps g c x) J (x :: s) := by
      let F : (List Γ →₀ ℤ) →+ List I → M :=
        .mk' (fun z s => linearCombination ℤ (fun t : List Γ => c (t.map (· • x) ++ s)) z) fun _ _ => funext fun _ => map_add _ _ _
      rw [show kos _ (steps g c x) J = F _ from (kos_hom F (T := move g) (fun i z => ?_) (chain g) J).symm]
      · ext s; rw [steps, chain_eq g (by grind)]; simp [F, Function.comp_def]
      rw [move, map_sub, op_apply, sub_left_inj]; ext s
      simp only [F, AddMonoidHom.mk'_apply, cochainRep_apply, linearCombination_mapDomain]
      simp [linearCombination_apply, map_finsuppSum, ← hc _, Function.comp_def, mul_smul]
    have y : kos (op I g ρ ·) (fun J => cobHom (steps g c x J) - kos (op I g ρ ·) (steps g c x) J) J = 0 :=
      kos_mem (H := ⊥) fun i K l => by
        rw [cobHom_apply, ih K (by omega)]; split_ifs <;> simp [op_apply, equivariant_iff.1 hc]
    rw [kos_sub, kos_kos (op_comm g), sub_zero, ← kos_hom _ (cob_op (I := I) (ρ := ρ) g)] at y
    rw [e, cone (congrFun y)]; simp

theorem chain_cob {β : List Γ → M} (h : ∀ (γ : Γ) s, β (s.map (γ * ·)) = β s) (h0 : β [] = 0) (u : List ι) :
    linearCombination ℤ (cob β) (chain g u) = 0 := by
  have eq : Equivariant (1 : Representation ℤ Γ M) β := h
  have st (J) : cobHom (steps g (cob β) 1 J - if J.length = 0 then β else 0) -
      kos (op Γ g (1 : Representation ℤ Γ M) ·) (fun J => steps g (cob β) 1 J - if J.length = 0 then β else 0) J = 0 := by
    rw [kos_sub, map_sub, sub_sub_sub_comm, cobHom_apply, cob_steps g eq.cob (by simp), apply_ite cobHom, map_zero, cobHom_apply, sub_sub_cancel]
    exact kos_mem (H := ⊥) fun i K _ => by split_ifs <;> simp [op_apply, equivariant_iff.1 eq]
  obtain ⟨k, -, _, rfl, e⟩ := stair_end (A := ⊥) (B := ⊤) (u := u) (fun J _ => ⟨trivial, st J⟩) (fun _ => funext fun _ => cob_cob)
    (op_comm g) (cob_op g) (by simp) (by simp) (by simp) (by rintro _ _ _ rfl _; exact ⟨0, rfl, map_zero _⟩)
    (fun _ _ f _ z => ⟨fun s => f (1 :: s), trivial, funext fun s => (sub_eq_zero.1 (congrFun z (1 :: s))).symm⟩)
    ⟨0, rfl, (map_zero _).trans (sub_eq_zero.1 (st [])).symm⟩
  have z : kos (op Γ g (1 : Representation ℤ Γ M) ·) k u [] = 0 :=
    kos_mem (H := (Pi.evalAddMonoidHom (fun _ : List Γ => M) []).ker) fun i K _ => sub_self (k K [])
  simpa [cob, z, ite_apply, h0, steps] using (congrFun e [1]).symm

open Equiv in
theorem laplace {n : ℕ} (F : (Fin (n + 1) → ι) → M) (a : Fin (n + 1) → ι) : ∑ π : Perm (Fin (n + 1)), (π.sign : ℤ) • F (a ∘ π) =
    ∑ i : Fin (n + 1), (-1) ^ i.1 • ∑ π : Perm (Fin n), (π.sign : ℤ) • F (Fin.cons (a i) ((a ∘ i.succAbove) ∘ π)) := by
  simp only [Finset.smul_sum, ← Fintype.sum_prod_type', smul_smul]
  refine (Fintype.sum_bijective (fun q : _ × _ => (Perm.decomposeFin.symm (0, q.2)).trans (Fin.cycleRange q.1).symm) ?_ _ _ fun q => ?_).symm
  · refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, Fintype.card_congr Perm.decomposeFin.symm⟩
    rintro ⟨i, π⟩ ⟨j, τ⟩ e
    obtain rfl : i = j := by simpa using congr($e 0)
    exact Prod.ext rfl (Equiv.ext fun k => by simpa using congr($e k.succ))
  · congr 1
    · simp [Perm.sign_trans]
    · congr 1; ext k; cases k using Fin.cases <;> simp

theorem chain_kuhn {n : ℕ} (a : Fin n → ι) (f : List Γ → M) (h : ∀ t, ¬ t.Nodup → f t = 0) :
    linearCombination ℤ f (chain g (.ofFn a)) = ∑ π : Equiv.Perm (Fin n), (π.sign : ℤ) •
      f (.ofFn fun i : Fin (n + 1) => ∏ k : Fin n, if k.1 < i.rev.1 then g ((a ∘ π) k) else 1) := by
  induction n generalizing f with
  | zero => simp [chain_nil]
  | succ n ih =>
    rw [laplace fun a => f (.ofFn fun i : Fin (n + 2) => ∏ k : Fin (n + 1), if k.1 < i.rev.1 then g (a k) else 1),
      chain_eq g (by simp), linearCombination_mapDomain, kos_ofFn, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, move, map_sub, linearCombination_mapDomain, ih, ih, ← Finset.sum_sub_distrib]
    · refine congrArg _ (Finset.sum_congr rfl fun π _ => ?_)
      rw [← smul_sub, sub_eq_self.2 ?_]
      · refine congrArg _ (congrArg f ?_)
        rw [List.ofFn_succ_last (n := n + 1), List.map_ofFn]
        simp only [Function.comp_def, Fin.rev_last, Fin.rev_castSucc, Fin.prod_univ_succ, Fin.val_succ, Fin.val_zero, Nat.not_lt_zero,
          if_false, Finset.prod_const_one, Fin.cons_zero, Fin.cons_succ, Nat.succ_pos, if_true, Nat.add_lt_add_iff_right]
      · apply h; rw [List.ofFn_succ_last]; simp [List.nodup_append]
    · exact fun t k => h _ fun l => k l.of_append_left
    · exact fun t k => h _ fun l => k (l.of_append_left.of_map _)

end ArtinSoluble.C.Zeta.EisensteinKronecker.Val
