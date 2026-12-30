import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Linear.SubspaceLattice
noncomputable section
namespace ArtinAllFields.Kron.KroneckerKatzMeasure
open ArtinSoluble.Z.K hiding IsDist
variable {V V' I M N Γ X k : Type} [AddCommGroup M] [AddCommGroup N] [Group Γ]

theorem cob_append (c : List V → M) (a b) : cob c (a ++ b) = cob (fun a => c (a ++ b)) a + (-1 : ℤ) ^ a.length • cob (fun b => c (a ++ b)) b := by
  induction a generalizing c with
  | nil => simp
  | cons x a ih => simp only [List.cons_append, cob_cons, ih, List.length_cons]; module

theorem prism_map {f : V' → V} {a : V → V} {b : V' → V'} (h : ∀ v, a (f v) = f (b v)) (c : List V → M) (s : List V') :
    prism a id c (s.map f) = prism b id (fun s => c (s.map f)) s := by
  induction s generalizing c <;> simp [prism, *]

def simplexCubeProduct (τ : I → V → V) (c : List V → M) : List I → List V → M
  | [] => c
  | ξ :: t => simplexCubeProduct τ (prism (τ ξ) id c) t

variable {τ : I → V → V} {c c' : List V → M} {t : List I} {s : List V}

theorem map_simplexCubeProduct (f : M →+ N) : f (simplexCubeProduct τ c t s) = simplexCubeProduct τ (fun s => f (c s)) t s := by
  induction t generalizing c <;> simp only [simplexCubeProduct, map_prism, *]

theorem simplexCubeProduct_sub : simplexCubeProduct τ (fun s => c s - c' s) t s = simplexCubeProduct τ c t s - simplexCubeProduct τ c' t s := by
  induction t generalizing c c' with
  | nil => rfl
  | cons ξ t ih => simp only [simplexCubeProduct, ← ih, ← prism_sub]

theorem simplexCubeProduct_nil (h : c [] = 0) : simplexCubeProduct τ c t [] = 0 := by
  induction t generalizing c with
  | nil => exact h
  | cons ξ t ih => exact ih rfl

theorem simplexCubeProduct_mem (S : AddSubgroup M) (P : V → Prop) (st : ∀ ξ ∈ t, ∀ v, P v → P (τ ξ v)) (hs : ∀ v ∈ s, P v)
    (h : ∀ l : List V, l.length = s.length + t.length → (∀ v ∈ l, P v) → c l ∈ S) : simplexCubeProduct τ c t s ∈ S := by
  induction t generalizing c with
  | nil => exact h s rfl hs
  | cons ξ t ih =>
    rw [List.forall_mem_cons] at st
    refine ih st.2 fun l e p => prism_mem fun l' m e' => h l' (by rw [e', e]; rfl) fun v hv => ?_
    obtain ⟨w, hw, rfl | rfl⟩ := m v hv
    exacts [st.1 _ (p _ hw), p _ hw]

theorem simplexCubeProduct_map {τ' : I → V' → V'} {f : V' → V} {a : I → I} (h : ∀ ξ v, τ (a ξ) (f v) = f (τ' ξ v)) (s : List V') :
    simplexCubeProduct τ c (t.map a) (s.map f) = simplexCubeProduct τ' (fun s => c (s.map f)) t s := by
  induction t generalizing c with
  | nil => rfl
  | cons ξ t ih => simp only [List.map_cons, simplexCubeProduct, ih, prism_map (h ξ)]

theorem cube_eq_simplexCubeProduct {L : Type} [CompleteLattice L] (ker : I → L) (c : List L → M) : Lin.kernelCubeValue ker c t = simplexCubeProduct (ker · ⊓ ·) c t [⊤] := by
  induction t generalizing c <;> simp only [simplexCubeProduct, Lin.kernelCubeValue, *]

theorem prism_map_eq_zero_of_comm {a b : V → V} (comm : ∀ v, a (b v) = b (a v)) (h : ∀ s : List V, c (s.map b) = 0) (s : List V) : prism a id c (s.map b) = 0 :=
  (prism_map comm c s).trans (prism_mem (S := (⊥ : AddSubgroup M)) fun s _ _ => h s)

theorem simplexCubeProduct_cob (comm : ∀ ξ η v, τ ξ (τ η v) = τ η (τ ξ v)) (dead : ∀ ξ ∈ t, ∀ s : List V, c (s.map (τ ξ)) = 0) :
    simplexCubeProduct τ (cob c) t s = cob (simplexCubeProduct τ c · s) t + (-1 : ℤ) ^ t.length • cob (simplexCubeProduct τ c t) s := by
  induction t generalizing c with
  | nil => simp [simplexCubeProduct]
  | cons ξ t ih =>
    rw [List.forall_mem_cons] at dead
    rw [simplexCubeProduct, show prism (τ ξ) id (cob c) = fun s => c s - cob (prism (τ ξ) id c) s by simp [cob_prism, dead.1], simplexCubeProduct_sub,
      ih fun η m => prism_map_eq_zero_of_comm (comm ξ η) (dead.2 η m)]
    simp only [cob_cons, simplexCubeProduct, List.length_cons]; module

theorem stair (S : AddSubgroup M) (d : M →+ M) (ρ : Γ → M →+ M) (one : ∀ b, ρ 1 b = b) (mul : ∀ g g' b, ρ g (ρ g' b) = ρ (g' * g) b)
    (comm : ∀ g b, d (ρ g b) = ρ g (d b)) (st : ∀ g, ∀ b ∈ S, ρ g b ∈ S) (ex : ∀ b ∈ S, d b = 0 → ∃ a ∈ S, d a = b)
    (D : List Γ → M) (mem : ∀ s, D s ∈ S) (nil : D [] = 0) (eqv : ∀ g s, ρ g (D (s.map (g * ·))) = D s) (cl : ∀ s, d (D s) + cob D s = 0) :
    ∃ h : List Γ → M, h [] = 0 ∧ ∀ s, h s ∈ S ∧ d (h s) = D s + cob h s ∧ ∀ g, ρ g (h (s.map (g * ·))) = h s := by
  choose! pr p1 p2 using ex
  obtain ⟨h, e⟩ := Lin.exists_rec (fun s b a => a = s.head?.elim 0 fun g => ρ g⁻¹ (pr (ρ g (D s + b)))) fun _ _ _ => ⟨_, rfl⟩
  have z : h [] = 0 := e []
  refine ⟨h, z, fun s => ?_⟩
  induction l : s.length using Nat.strong_induction_on generalizing s with | _ n ih
  cases hd : s.head? with
  | none => simp [List.head?_eq_none_iff.1 hd, z, nil]
  | some g =>
    replace ih (t : List Γ) (e : t.length + 1 = s.length) := ih t.length (by omega) t rfl
    have a := st g _ (add_mem (mem s) (cob_mem (c := h) fun t _ e => (ih t e).1))
    have b : d (ρ g (D s + cob h s)) = 0 := by
      rw [comm, d.map_add, map_cob, cob_congr fun t _ e => (ih t e).2.1, cob_add, cob_cob, add_zero, cl, map_zero]
    rw [e s, hd, Option.elim_some]
    refine ⟨st _ _ (p1 _ a b), by rw [comm, p2 _ a b, mul, mul_inv_cancel, one], fun g' => ?_⟩
    rw [e, List.head?_map, hd, Option.map_some, Option.elim_some, mul, ← mul g g', (ρ g').map_add, eqv, cob_map, map_cob, cob_congr fun t _ e => (ih t e).2.2 g']
    simp

variable [Field k] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

theorem exists_solve [Module k M] (v : I → M) (a : I → k) (h : ∀ (s : Finset I) (c : I → k), ∑ i ∈ s, c i • v i = 0 → ∑ i ∈ s, c i * a i = 0) :
    ∃ f : M →ₗ[k] k, ∀ i, f (v i) = a i := by
  obtain ⟨f, e⟩ := (LinearMap.range_dualMap_eq_dualAnnihilator_ker (Finsupp.linearCombination k v)).ge
    ((Submodule.mem_dualAnnihilator (Finsupp.linearCombination k a)).2 fun c => h c.support c)
  exact ⟨f, fun i => by simpa using LinearMap.congr_fun e (.single i 1)⟩

variable {O : List I → Set X} (op : ∀ t, IsOpen (O t)) (cone : ∀ y, ∃ 𝓕 : Filter I, 𝓕.NeBot ∧ ∀ t, y ∈ O t → ∀ᶠ ξ in 𝓕, y ∈ O (ξ :: t))
include op cone

theorem exists_prim (σ : List I → Set X → k) (d : ∀ t, IsDist (O t) (σ t)) (cl : ∀ t U, IsTest (O t) U → cob (σ · U) t = 0) :
    ∃ h : List I → Set X → k, (∀ t, IsDist (O t) (h t)) ∧ ∀ t U, IsTest (O t) U → cob (h · U) t = σ t U := by
  obtain ⟨f, e⟩ := exists_solve (I := {z : _ × _ // IsTest (O z.1) z.2}) (fun i => cob (fun t => i.1.2.indicator fun _ => Finsupp.single t (1 : k)) i.1.1)
    (fun i => σ i.1.1 i.1.2) fun s c e => by
      refine sum_eq_zero_of_local (s := s) (m := fun i U => c i * σ i.1.1 U) (fun i _ => (d _).const_mul _) (fun i _ => i.2) fun y => ?_
      obtain ⟨𝓕, _, g⟩ := cone y
      obtain ⟨ξ, g⟩ := (s.eventually_all.2 fun i _ => Filter.eventually_imp_distrib_left.2 fun m : y ∈ i.1.2 => g _ (i.2.3 m)).exists
      filter_upwards [s.eventually_all.2 fun i h => Filter.eventually_imp_distrib_left.2 fun m => eventually_isTest ((op _).mem_nhds (g i h m))] with W w
      replace e := congrArg (Finsupp.linearCombination k fun t => σ (ξ :: t) W) (congrFun e y)
      rw [Finset.sum_apply, map_sum, Pi.zero_apply, map_zero] at e
      refine (Finset.sum_congr rfl fun i h => ?_).trans e
      split_ifs with m
      · simp [cob_apply, map_cob, m, show σ i.1.1 W = _ from sub_eq_zero.1 (cl _ _ (w i h m))]
      · simp [cob_apply, m]
  exact ⟨fun t U => f (U.indicator fun _ => .single t 1), fun t _ _ _ _ d => (congrArg f (Set.indicator_union_of_disjoint d _)).trans (f.map_add _ _),
    fun t U u => (map_cob f _ t).symm.trans (e ⟨(t, U), u⟩)⟩

open Classical in
theorem join_exact (anti : ∀ s t, s ⊆ t → O t ⊆ O s) (a : Γ → I → I) (x : Γ → X ≃ₜ X) (a1 : a 1 = id) (x1 : ∀ y, x 1 y = y) (am : ∀ g g', a g ∘ a g' = a (g * g'))
    (xm : ∀ g g' y, x g (x g' y) = x (g * g') y) (st : ∀ g t, Set.MapsTo (x g) (O t) (O (t.map (a g))))
    (D : List I → List Γ → Set X → k) (d : ∀ t s, IsDist (O t) (D t s)) (nil : ∀ t U, D t [] U = 0)
    (eqv : ∀ g t s U, IsTest (O t) U → D (t.map (a g)) (s.map (g * ·)) (x g '' U) = D t s U)
    (cl : ∀ t s U, IsTest (O t) U → cob (D · s U) t + (-1) ^ t.length * cob (D t · U) s = 0) {U} (u : IsTest (O []) U) (inv : ∀ g, x g '' U = U) :
    ∃ h : List Γ → k, h [] = 0 ∧ (∀ g s, h (s.map (g * ·)) = h s) ∧ ∀ s, D [] s U + cob h s = 0 := by
  have test (g t U) : IsTest (O (List.map (a g) t)) (x g '' U) ↔ IsTest (O t) U :=
    ⟨fun u => by simpa [Set.image_image, am, xm, a1, x1] using u.image _ (st g⁻¹ _), (·.image _ (st g t))⟩
  let S : AddSubgroup (List I → Set X → k) := .ofSub {b | ∀ t, IsDist (O t) (b t) ∧ ∀ U, ¬ IsTest (O t) U → b t U = 0} ⟨0, fun _ => ⟨.zero, by simp⟩⟩
    fun _ a _ b t => ⟨(a t).1.add (b t).1.neg, fun U n => by simp [(a t).2 U n, (b t).2 U n]⟩
  have tr {b : List I → Set X → k} (d : ∀ t, IsDist (O t) (b t)) : (fun t U => if IsTest (O t) U then b t U else 0) ∈ S :=
    fun t => ⟨(d t).congr fun _ u => if_pos u, fun _ n => if_neg n⟩
  obtain ⟨h, z, H⟩ := stair S (.mk' (fun b t U => if IsTest (O t) U then (-1) ^ t.length * cob (b · U) t else 0) fun _ _ => by
      ext t U; by_cases u : IsTest (O t) U <;> simp [u, cob_add, mul_add])
    (fun g => .mk' (fun b t U => b (t.map (a g)) (x g '' U)) fun _ _ => rfl) (by simp [a1, x1]) (by simp [Set.image_image, am, xm])
    (by simp [test, cob_map]) (fun g b h t => ⟨(h _).1.image _ (st g t), fun U n => (h _).2 _ ((test ..).not.2 n)⟩) (fun b m e => by
      obtain ⟨h, d, e⟩ := exists_prim op cone (fun t U => (-1) ^ t.length * b t U) (fun t => (m t).1.const_mul _) fun t U u => by
        rw [cob_congr (c' := fun s => (-1) ^ (t.length - 1) * b s U) fun s _ e => by simp [← e], cob_mul]
        simpa [u] using congrFun₂ e t U
      refine ⟨_, tr d, funext₂ fun t U => ?_⟩
      simp only [AddMonoidHom.mk'_apply]; split_ifs with u
      · rw [cob_congr (c' := (h · U)) fun s le _ => if_pos (u.mono (anti _ _ le)), e t U u, ← mul_assoc, ← mul_pow]; simp
      · exact ((m t).2 U u).symm)
    _ (fun s => tr (d · s)) (by ext; simp [nil]) (by simp +contextual [test, eqv]) fun s => by
      ext t U; by_cases u : IsTest (O t) U
      · have : cob (fun t => if IsTest (O t) U then D t s U else 0) t = cob (D · s U) t := cob_congr fun s le _ => if_pos (u.mono (anti _ _ le))
        simp [cob_apply, u, this, eq_neg_of_add_eq_zero_left (cl t s U u), ← mul_assoc, ← mul_pow]
      · simp [cob_apply, u]
  exact ⟨(h · [] U), by simp [z], fun g s => by simpa [inv] using congrFun₂ ((H s).2.2 g) [] U,
    fun s => by simpa [u, cob_apply] using (congrFun₂ (H s).2.1 [] U).symm⟩

end ArtinAllFields.Kron.KroneckerKatzMeasure
