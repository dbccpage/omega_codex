import Gln.ArtinConjecture.AllFields.Chains.CrossProduct
noncomputable section
open scoped Classical TensorProduct
open Function
namespace ArtinAllFields.Ch.CrossCap
open ArtinSoluble.Z.K hiding ExactAt cob
open Shuffle Models
variable {I J X M N : Type} [AddCommGroup M] [AddCommGroup N] {g g' : ℕ}

theorem AW_fun_add (m n : List I → List I → M) (s) : AlexanderWhitney (fun t u => m t u + n t u) s = AlexanderWhitney m s + AlexanderWhitney n s := by simp [← sub_eq_iff_eq_add, ← AW_fun_sub]
theorem AW_fun_zero (s : List I) : AlexanderWhitney (fun _ _ => (0 : M)) s = 0 := (map_alexanderWhitney₂ (0 : M →+ M) 0 s).symm

theorem aw_AW_assoc (m : List I → List I → List I → M) (n : ∀ t u, m t [] u = 0) (s) : aw g (fun r u => AlexanderWhitney (m · · u) r) s = AlexanderWhitney (fun t => aw g (m t)) s := by
  have k (m : List I → List I → List I → M) : AlexanderWhitney (fun r u => AlexanderWhitney (m · · u) r) s = AlexanderWhitney (fun t => AlexanderWhitney (m t)) s := by
    induction s generalizing m with
    | nil => rfl
    | cons x s ih => simp only [AlexanderWhitney, AW_fun_add, ih]; abel
  have e {m : List I → List I → M} (h : ∀ u, m [] u = 0) : aw g m = _ := (CapAux.AW_ite_length_eq_take_drop g h).symm
  rw [e fun _ => rfl, funext fun t => e (n t), ← k]
  congr; ext r u; split_ifs <;> simp [AW_fun_zero]

theorem exists_sublists_aw_eq (g) (s : List I) : ∃ t ⊆ s, ∃ u ⊆ s, (t ≠ [] → t.length + g = s.length ∧ u.length = g + 1) ∧ ∀ {M : Type} (m : _ → _ → M), aw g m s = m t u :=
  ⟨_, s.take_subset (s.length - g), _, s.drop_subset (s.length - (g + 1)), fun n => by have := List.length_pos_iff.2 n; simp at this ⊢; omega, fun _ => rfl⟩

theorem cob_ev (c : List I → X → M) (w s) : cob (fun t => ev (fun i => c t i) w) s = ev (fun i => cob (c · i) s) w := by
  induction s generalizing c <;> simp [cob_cons, ev_sub, *]

def tw (m : List I → List I → M) (t u : List I) : M := (-1 : ℤ) ^ ((t.length + 1) * (u.length + 1)) • m u t

theorem tw_cob (m : List I → List I → M) (t u) : cob₂ (tw m) t u = tw (cob₂ m) t u := by
  have a : cob (tw m · u) t = cob (fun r => (-1 : ℤ) ^ (t.length * (u.length + 1)) • m u r) t := cob_congr fun r _ l => by rw [tw, l]
  have b : cob (tw m t) u = cob (fun r => (-1 : ℤ) ^ ((t.length + 1) * u.length) • m r t) u := cob_congr fun r _ l => by rw [tw, l]
  rw [cob₂, a, b]
  simp only [tw, cob₂, cob_smul, add_mul, mul_add, mul_one, one_mul, pow_add]
  rcases neg_one_pow_eq_or ℤ t.length with p | p <;> rcases neg_one_pow_eq_or ℤ u.length with q | q <;> rw [p, q] <;> module

def one (m : List I → List I → M) (s : List I) : M := ev (fun x => m x.1.l x.2.l) (hl (square I I) (fun i => (i, i)) (fun s => AlexanderWhitney b₂ s - AlexanderWhitney (tw b₂) s) s)

@[simp] theorem one_nil (m : List I → List I → M) : one m [] = 0 := by simp [one, hl, b₁]

theorem one_map (f : I → J) (m : List J → List J → M) (s) : one m (List.map f s) = one (fun t u => m (t.map f) (u.map f)) s := by
  rw [one, ← natural_hl (U := square I I) (T := fun s => AlexanderWhitney b₂ s - AlexanderWhitney (tw b₂) s) (f := f) (fun i => (i, i)) (fun i => (i, i)) (fun i => square_cone f f (i, i))
    (fun s => by simp [map_alexanderWhitney₂, AW_list_map, tw, b₂_map]) s]
  simp [one, map_ev]

theorem one_mem {m : List I → List I → M} {S : AddSubgroup M} {s} (h : ∀ t ⊆ s, ∀ u ⊆ s, t ≠ [] → t.length + u.length = s.length + 2 → m t u ∈ S) : one m s ∈ S := by
  refine ev_mem (mem_sp_and (hl_mem_sp_rk_eq_length _ (fun s => ?_) s) (hl_mem _ (fun x m => square_in m m) fun t l => ?_))
    fun x k => h _ k.2.1 _ k.2.2 x.1.ne (by have := k.1; simp only [square, NonemptySimplex.len] at this ⊢; omega)
  · exact sub_mem (AW_mem_addSubgroup fun _ _ _ _ _ l => b₂_rk l) (AW_mem_addSubgroup fun _ _ _ _ _ l => zsmul_mem (b₂_rk (by omega)) _)
  · exact sub_mem (AW_mem_addSubgroup fun _ a _ b _ _ => b₂_in (List.Subset.trans a l) (List.Subset.trans b l))
      (AW_mem_addSubgroup fun _ a _ b _ _ => zsmul_mem (b₂_in (List.Subset.trans b l) (List.Subset.trans a l)) _)

theorem cob_one (m : List I → List I → M) (l : ∀ u, m [] u = 0) (r : ∀ t, m t [] = 0) (δ : M →+ M) (h : ∀ t u, δ (m t u) = cob₂ m t u) (s) :
    cob (one m) s = AlexanderWhitney m s - AlexanderWhitney (tw m) s - δ (one m s) := by
  have k {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) (m) (t u : List I) : f (tw m t u) = tw (fun t u => f (m t u)) t u := map_zsmul ..
  have := boundary_listConeHomotopy (U := square I I) (T := fun s => AlexanderWhitney b₂ s - AlexanderWhitney (tw b₂) s) (fun i => (i, i)) (by simp [AlexanderWhitney]) (fun s => by
    simp only [map_sub, map_alexanderWhitney₂, k, bd_b₂, ← tw_cob, AW_cob_eq_cob_AW_add_sub, cob_sub]; simp [tw]) (fun s => by
    simp only [map_sub, map_alexanderWhitney₂, k, ε_b₂, sub_eq_zero]; congr; ext t u; rcases t with _ | ⟨x, _ | _⟩ <;> simp [tw]) s
  have := congrArg (ev fun x : NonemptySimplex I × NonemptySimplex I => m x.1.l x.2.l) this
  simp only [map_sub, map_alexanderWhitney₂, k, map_cob, map_ev, show ∀ x, (square I I).bd x = cob₂ b₂ x.1.l x.2.l from fun _ => rfl, map_cob₂, ev_b₂ m l r] at this
  simp only [one, map_ev, h]; rw [this, sub_sub_cancel]; rfl

variable (g g') in
def four (m : List I → List I → List I → List I → M) : List I → M :=
  aw g' fun r u' => aw g (fun r u => one (m · u · u') r) r - one (fun t t' => aw g (m · · t' u') t) r

theorem map_four (f : M →+ N) (m) (r : List I) : f (four g g' m r) = four g g' (fun t u t' u' => f (m t u t' u')) r := by simp [four, aw, one, map_ev]

theorem four_map (f : I → J) (m : _ → _ → _ → _ → M) (r : List I) :
    four g g' m (r.map f) = four g g' (fun t u t' u' => m (t.map f) (u.map f) (t'.map f) (u'.map f)) r := by
  simp only [four, aw, List.length_map, ← List.map_take, ← List.map_drop, one_map]

theorem four_mem {m : List I → List I → List I → List I → M} {S : AddSubgroup M} {r} (h : ∀ t ⊆ r, ∀ u ⊆ r, ∀ t' ⊆ r, ∀ u' ⊆ r,
    (t ≠ [] → t.length + t'.length + g + g' = r.length + 2) → m t u t' u' ∈ S) : four g g' m r ∈ S := by
  have ne {t s : List I} (l : t ⊆ s) (n : t ≠ []) : s ≠ [] := List.ne_nil_of_mem (l (List.head_mem n))
  obtain ⟨s, a, u', b, l, e⟩ := exists_sublists_aw_eq g' r
  rw [four, e]
  replace h := fun t (p : t ⊆ s) u (q : u ⊆ s) t' (k : t' ⊆ s) => h t (List.Subset.trans p a) u (List.Subset.trans q a) t' (List.Subset.trans k a) u' b
  refine sub_mem ?_ (one_mem fun v p t' q n k => ?_)
  · obtain ⟨v, a, u, b, l', e⟩ := exists_sublists_aw_eq g s
    rw [e]
    exact one_mem fun t p t' q n k => h t (List.Subset.trans p a) u b t' (List.Subset.trans q a) fun _ => by have := l' (ne p n); have := l (ne a (ne p n)); omega
  · obtain ⟨t, a, u, b, l', e⟩ := exists_sublists_aw_eq g v
    rw [e]
    exact h t (List.Subset.trans a p) u (List.Subset.trans b p) t' q fun n' => by have := l' n'; have := l (ne p n); omega

theorem four_add (m m' : _ → _ → _ → _ → M) (r : List I) : four g g' m r + four g g' m' r = four g g' (m + m') r := by simp [four, aw, one, ev_add, add_sub_add_comm]

theorem four_congr {s s'} {m m' : List (I × J) → List (I × J) → List (I × J) → List (I × J) → M} (h : ∀ t u t' u', t.map Prod.fst ⊆ s ∧ u.map Prod.fst ⊆ s →
    t'.map Prod.snd ⊆ s' ∧ u'.map Prod.snd ⊆ s' → m t u t' u' = m' t u t' u') : ez (four g g' m) s s' = ez (four g g' m') s s' := eilenbergZilber_congr₂ fun r _ _ p q => by
  rw [← sub_add_cancel m m', ← four_add, add_eq_right, ← AddSubgroup.mem_bot]
  exact four_mem fun t a u b t' a' u' b' _ => sub_eq_zero.2 (h t u t' u' ⟨fun i k => (p i).1 (List.map_subset _ a k), fun i k => (p i).1 (List.map_subset _ b k)⟩
    ⟨fun i k => (q i).1 (List.map_subset _ a' k), fun i k => (q i).1 (List.map_subset _ b' k)⟩)

theorem ez_four_add_ez_four (m m' : _ → _ → _ → _ → M) (s : List I) (s' : List J) : ez (four g g' m) s s' + ez (four g g' m') s s' = ez (four g g' (m + m')) s s' := by
  simp only [← eilenbergZilber_add₂, four_add]

theorem smul_ez_four {R : Type} [DistribSMul R M] (r : R) (m : _ → _ → _ → _ → M) (s : List I) (s' : List J) : r • ez (four g g' m) s s' = ez (four g g' (r • m)) s s' := by
  rw [← ez_fun_smul]; exact congrArg (ez · s s') (funext (map_four (DistribSMul.toAddMonoidHom _ r) m))

theorem AW_congr_of_forall_eq {m m' : List I → List I → M} {s} (h : ∀ t u, m t u = m' t u) : AlexanderWhitney m s = AlexanderWhitney m' s := by rw [funext₂ h]

theorem cob_aw' {m : List I → List I → M} (n : ∀ u, m [] u = 0) (cl : ∀ t u, cob (m t) u = 0) (s) : cob (aw g m) s = aw g (fun t u => cob (m · u) t) s := by
  rw [coboundary_alexanderWhitney₂ g (funext n)]; simp [aw, cl]

theorem cob_four (even : Even g) (m : List I → List I → List I → List I → M) (δ : M →+ M) (n : ∀ u t' u', m [] u t' u' = 0) (n' : ∀ t u u', m t u [] u' = 0)
    (cl : ∀ t u t' u', cob (m t · t' u') u = 0) (cl' : ∀ t u t' u', cob (m t u t' ·) u' = 0) (h : ∀ u u' t t', δ (m t u t' u') = cob₂ (m · u · u') t t') (r) :
    AlexanderWhitney (fun s s' => aw g' (fun t' u' => aw g (m · · t' u') s) s') r + (δ (four g g' m r) + cob (four g g' m) r) =
      aw g' (fun r u' => aw g (fun r u => AlexanderWhitney (m · u · u') r) r) r := by
  rw [← aw_AW_assoc _ (by simp [aw, n']), four, cob_aw' (by simp [aw]) (by simp [aw, one, cob_sub, cob_ev, cl'])]
  obtain ⟨r, -, u', -, -, e⟩ := exists_sublists_aw_eq g' r
  simp only [e, cob_sub]
  rw [cob_aw' (by simp) (by simp [one, cob_ev, cl]), cob_one _ (by simp [aw, n]) (by simp [aw, n']) δ fun s t' => ?_]
  · have : AlexanderWhitney (tw fun t t' => aw g (m · · t' u') t) r = aw g (fun r u => AlexanderWhitney (tw (m · u · u')) r) r := by
      rw [aw_AW_assoc (fun t' t u => tw (m · u · u') t' t) (by simp [tw, n])]
      congr; ext t' s
      obtain ⟨t, -, u, -, l, e⟩ := exists_sublists_aw_eq g s
      by_cases z : t = []; simp [tw, e, z, n]
      simp only [tw, e, ← (l z).1, pow_mul', pow_add, even.neg_one_pow, mul_one]
    rw [this]
    obtain ⟨s, -, u, -, -, e⟩ := exists_sublists_aw_eq g r
    simp only [e, map_sub]
    rw [cob_one _ (n u · u') (n' · u u') δ (h u u')]; abel
  rw [cob₂, cob_aw' (n · t' u') (cl · · t' u')]
  obtain ⟨t, -, u, -, l, e⟩ := exists_sublists_aw_eq g s
  by_cases z : t = []; simp [e, z, n]
  simp only [e, h, cob₂, ← (l z).1, pow_add, even.neg_one_pow, mul_one]

variable {R Γ Γ' Δ Δ' I' J' A A' B B' : Type} [CommRing R] [Group Γ] [Group Γ'] [Group Δ] [Group Δ'] [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B'] {Φ : Sys R Γ I A} {Φ' : Sys R Γ' I' A'} {Ψ : Sys R Δ J B} {Ψ' : Sys R Δ' J' B'}

section
variable {M' N' : Type} [AddCommGroup M'] [AddCommGroup N'] [Module R M] [Module R N] [Module R M'] [Module R N'] [DifferentialGrading M] [DifferentialGrading N] [DifferentialGrading M'] [DifferentialGrading N']

theorem d_tmul' (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) {n : ℤ} {x : M} (m : x ∈ DifferentialGrading.X n) (y : N) : d (x ⊗ₜ[R] y) = d x ⊗ₜ y + (n.negOnePow : ℤ) • (x ⊗ₜ[R] d y) := by
  obtain l | l := lt_or_ge n 0
  · obtain rfl : x = 0 := (hM.neg n l).le m; simp
  · lift n to ℕ using l; rw [d_tmul hM hN m, Int.coe_negOnePow_natCast]

theorem exists_shift (a : IsDifferentialGraded R M) (b : IsDifferentialGraded R N) (f K : M →ₗ[R] N) : ∃ E : M →ₗ[R] N, ∀ x, E x = f x + (d (K x) + K (d x)) :=
  ⟨⟨⟨fun x => f x + (d (K x) + K (d x)), fun _ _ => by simp only [map_add]; abel⟩, by simp [a.d_smul, b.d_smul]⟩, fun _ => rfl⟩

end

variable (Φ) in
structure Term (n : A → List I → List I → Ψ.Ch) (s t u : List I) : Prop where
  lin : LinOn (Φ.sub s) (n · t u)
  null : ∀ a ∈ Φ.sub s, a ∈ Φ.null s → n a t u = 0
  inv : ∀ γ, ∀ a ∈ Φ.sub s, n (Φ.ρ γ a) (t.map (Φ.act γ)) (u.map (Φ.act γ)) = n a t u
  d : ∀ a ∈ Φ.sub s, d (n a t u) = cob (n a · u) t
  closed : ∀ a ∈ Φ.sub s, cob (n a t) u = 0

theorem exists_term {q π c} (h : Φ.IsCocycle Ψ q π g c) (v : Φ.Valid) (w : Ψ.Valid) : ∃ n : A → List I → List I → Ψ.Ch, (∀ a u, n a [] u = 0) ∧
    (∀ a t u, n a t u ∈ DifferentialGrading.X (t.length - 1)) ∧ (∀ a t {u}, u.length = g + 1 → n a t u = Ψ.of (t.map π) (c u a)) ∧
    (∀ {s a}, a ∈ Φ.sub s → Φ.cap Ψ π g c (Φ.of s a) = aw g (n a) s) ∧ ∀ {s t u}, t ⊆ s ∧ u ⊆ s → Term Φ n s t u := by
  refine ⟨fun a t u => if u.length = g + 1 then Ψ.of (t.map π) (c u a) else 0, by simp, fun a t u => ?_, fun _ _ _ l => if_pos l, fun {s a} m => ?_, fun {s t u} k => ?_⟩
  · dsimp only; split_ifs; exacts [Sys.of_mem (by simp), zero_mem _]
  · rw [h.cap_of v w m, aw]; obtain e | ⟨-, e⟩ := CapAux.faces g s; simp [e]; exact (if_pos e).symm
  by_cases z : t = []; exact ⟨⟨by simp [z], by simp [z]⟩, by simp [z], by simp [z], by simp [z], by simp [z]⟩
  have sub {u a} (p : u ⊆ s) (l : u.length = g + 1) (m : a ∈ Φ.sub s) : c u a ∈ Ψ.sub (t.map π) := w.sub_anti (by simpa) (List.map_subset _ k.1) (h.sub s u p l a m)
  have cl (a) (m : a ∈ Φ.sub s) : cob (fun u => if u.length = g + 1 then Ψ.of (t.map π) (c u a) else 0) u = 0 := by
    by_cases l : u.length = g + 2
    · rw [cob_congr fun r _ e => if_pos (by omega), ← (Ψ.isCo_of.lin _).apply_cob fun r p e => sub (List.Subset.trans p k.2) (by omega) m]
      exact w.of_null_le (h.closed s u k.2 l a m) (List.map_subset _ k.1)
    · rw [cob_congr fun r _ e => if_neg (by omega)]; simp
  by_cases l : u.length = g + 1; swap; exact ⟨⟨by simp [l], by simp [l]⟩, by simp [l], by simp [l], by simp [l], cl⟩
  have le := v.sub_anti (List.ne_nil_of_length_eq_add_one l) k.2
  replace sub {a} := @sub u a k.2 l
  refine ⟨⟨fun a i b j => ?_, fun r a i => ?_⟩, fun a i z => ?_, fun γ a i => ?_, fun a i => ?_, cl⟩ <;> simp only [List.length_map, if_pos l]
  · rw [(h.lin u l).add a (le i) b (le j), (Ψ.isCo_of.lin _).add _ (sub i) _ (sub j)]
  · rw [(h.lin u l).smul r a (le i), (Ψ.isCo_of.lin _).smul r _ (sub i)]
  · exact w.of_null_le (h.null s u k.2 l a i z) (List.map_subset _ k.1)
  · rw [h.list_act, h.eqv γ u l a (le i), Ψ.isCo_of.inv _ _ _ (sub i) (w.sub_act _ _ _ (sub i))]
  · rw [w.d_of (sub i), cob_map]

set_option maxHeartbeats 400000 in
theorem exists_map {q q' π π' c c'} (h : Φ.IsCocycle Ψ q π g c) (h' : Φ'.IsCocycle Ψ' q' π' g' c') (v : Φ.Valid) (v' : Φ'.Valid) (w : Ψ.Valid) (w' : Ψ'.Valid)
    (even : Even g) : ∃ T : Φ.Ch ⊗[R] Φ'.Ch →ₗ[R] Ψ.Ch ⊗[R] Ψ'.Ch, Htpy R (-g + -g') T (TensorProduct.map (Φ.cap Ψ π g c) (Φ'.cap Ψ' π' g' c')) ∧
      ∀ s s', ∀ a ∈ Φ.sub s, ∀ b ∈ Φ'.sub s', T (Φ.of s a ⊗ₜ Φ'.of s' b) = ez (aw g' fun r u' => aw g (fun r u => AlexanderWhitney (fun t t' =>
        Ψ.of ((t.map Prod.fst).map π) (c (u.map Prod.fst) a) ⊗ₜ Ψ'.of ((t'.map Prod.snd).map π') (c' (u'.map Prod.snd) b)) r) r) s s' := by
  obtain ⟨n, nil, deg, eq, cap, T⟩ := exists_term h v w
  obtain ⟨n', nil', deg', eq', cap', T'⟩ := exists_term h' v' w'
  let m (a b) (t u t' u' : List (I × I')) := n a (t.map Prod.fst) (u.map Prod.fst) ⊗ₜ[R] n' b (t'.map Prod.snd) (u'.map Prod.snd)
  have U := KunnethModels.univ_pair v v'
  have W := w.isDifferentialGraded₂.tensor w'.isDifferentialGraded₂
  obtain ⟨K, hK⟩ := U.ex _ (fun x a b => ez (four g g' (m a b)) x.1.l x.2.l) (by
    refine ⟨fun x b _ => ⟨fun a i a' j => ?_, fun r a i => ?_⟩, fun x a _ => ⟨fun b i b' j => ?_, fun r b i => ?_⟩, fun x a i b j z => ?_, fun γ γ' x a i b j => ?_⟩
    · rw [ez_four_add_ez_four]; exact four_congr fun _ _ _ _ p _ => by simp [m, (T p).lin.add a i a' j, TensorProduct.add_tmul]
    · rw [smul_ez_four]; exact four_congr fun _ _ _ _ p _ => by simp [m, (T p).lin.smul r a i, TensorProduct.smul_tmul']
    · rw [ez_four_add_ez_four]; exact four_congr fun _ _ _ _ _ p => by simp [m, (T' p).lin.add b i b' j, TensorProduct.tmul_add]
    · rw [smul_ez_four]; exact four_congr fun _ _ _ _ _ p => by simp [m, (T' p).lin.smul r b i]
    · refine (four_congr fun _ _ _ _ p q => ?_).trans ((smul_ez_four (0 : R) 0 _ _).symm.trans (zero_smul ..))
      obtain z | z := z; simp [m, (T p).null a i z]; simp [m, (T' q).null b j z]
    · simp only [KunnethModels.pair_map, Prod.map_fst, Prod.map_snd, NonemptySimplex.l_map, ez_list_map_map, four_map]
      exact four_congr fun _ _ _ _ p q => by simp only [m]; rw [← (T p).inv γ a i, ← (T' q).inv γ' b j]; simp [comp_def])
  have F := (KunnethModels.chain_alexanderWhitney I I').comp (KunnethModels.chain_eilenbergZilber I I')
  obtain ⟨f, hf, -⟩ := F.exists v v' U U
  have C := Cross.isHom_map v.isDifferentialGraded₂ v'.isDifferentialGraded₂ w.isDifferentialGraded₂ w'.isDifferentialGraded₂ (h.isHom v w) (h'.isHom v' w') (by simpa using even)
  obtain ⟨E, hE⟩ := exists_shift U.isDG W (TensorProduct.map (Φ.cap Ψ π g c) (Φ'.cap Ψ' π' g' c') ∘ₗ f) K
  refine ⟨E, .trans ⟨K, fun k x => ?_, fun x => by rw [hE]; exact add_sub_cancel_left ..⟩ (((F.htpy v v' U f hf).left C).cast (zero_add _)), ?_⟩
  · refine fun mx => U.le k ((DifferentialGrading.X _).comap K.toAddMonoidHom) (fun x l a i b j => ?_) mx
    rw [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, hK x a i b j]
    refine ez_mem_of_forall_mem fun r _ e _ _ => four_mem fun t _ u _ t' _ u' _ e' => ?_
    by_cases z : t = []; simp [m, z, nil]
    have := e' z
    exact KunnethModels.tmul_mem (deg a (t.map Prod.fst) (u.map Prod.fst)) (deg' b (t'.map Prod.snd) (u'.map Prod.snd))
      (by simp only [KunnethModels.pair_toModel, square, NonemptySimplex.len, List.length_map] at l e ⊢; omega)
  rintro (_ | ⟨i, s⟩) s' a ha b hb; simp
  obtain _ | ⟨j, s'⟩ := s'; simp
  obtain ⟨x, e₁, e₂⟩ : ∃ x : NonemptySimplex I × NonemptySimplex I', i :: s = x.1.l ∧ j :: s' = x.2.l := ⟨(⟨i, s⟩, ⟨j, s'⟩), rfl, rfl⟩
  rw [e₁] at ha; rw [e₂] at hb
  rw [e₁, e₂, hE, LinearMap.comp_apply, hf x a ha b hb, hK x a ha b hb, U.d_gen x a ha b hb, (KunnethModels.pair I I').formula.given (k := fun (x : NonemptySimplex I × NonemptySimplex I') a b => Φ.of x.1.l a ⊗ₜ[R] Φ'.of x.2.l b)
    (g := fun (x : NonemptySimplex I × NonemptySimplex I') a b => ez (four g g' (m a b)) x.1.l x.2.l)
    (T' := .of) (x := x) v v' K (by simpa only [KunnethModels.Given, ev_of] using hK) ha hb, map_ev _ FreeAbelianGroup.of]
  simp only [ev_of, KunnethModels.pair_toModel, square, map_cob₂, ev_b₂ (ez (four g g' (m a b))) (by simp) (by simp), map_eilenbergZilber₂]
  rw [cob₂, ← eilenbergZilber_coboundary₃ (by simp [four, aw]), ← eilenbergZilber_add₂, ← eilenbergZilber_add₂]
  refine eilenbergZilber_congr₂ fun r ne _ p q => ?_
  obtain ⟨L, ρ, hρ, r, rfl⟩ : ∃ (L : Type) (ρ : L → I × I'), (∀ t, (List.map ρ t).map Prod.fst ⊆ x.1.l ∧ (t.map ρ).map Prod.snd ⊆ x.2.l) ∧ ∃ t, List.map ρ t = r :=
    ⟨{y // y ∈ r}, Subtype.val, fun t => have l : t.map Subtype.val ⊆ r := List.forall_mem_map.2 fun y _ => y.2
      ⟨fun i k => (p i).1 (List.map_subset _ l k), fun i k => (q i).1 (List.map_subset _ l k)⟩, _, r.attach_map_subtype_val⟩
  replace T (t u) := T ⟨(hρ t).1, (hρ u).1⟩
  replace T' (t u) := T' ⟨(hρ t).2, (hρ u).2⟩
  have c₁ (y : Ψ'.Ch) (c : List L → Ψ.Ch) (s) : cob (fun t => c t ⊗ₜ[R] y) s = cob c s ⊗ₜ y := (map_cob ((TensorProduct.mk R _ _).flip y) c s).symm
  have c₂ (y : Ψ.Ch) (c : List L → Ψ'.Ch) (s) : cob (fun t => y ⊗ₜ[R] c t) s = y ⊗ₜ cob c s := (map_cob (TensorProduct.mk R _ _ y) c s).symm
  have key := cob_four (g' := g') even (fun t u t' u' => m a b (t.map ρ) (u.map ρ) (t'.map ρ) (u'.map ρ)) d (by simp [m, nil]) (by simp [m, nil'])
    (fun t u _ _ => by have := (T t u).closed a ha; simp only [cob_map] at this; simp only [m, c₁, this, TensorProduct.zero_tmul])
    (fun _ _ t u => by have := (T' t u).closed b hb; simp only [cob_map] at this; simp only [m, c₂, this, TensorProduct.tmul_zero]) (fun u u' t t' => by
      simp only [m, cob₂, c₁, c₂, d_tmul' w.isDifferentialGraded₂ w'.isDifferentialGraded₂ (deg _ _ _), (T t u).d a ha, (T' t' u').d b hb, cob_map, List.length_map, Int.negOnePow_sub]
      simp [sub_eq_add_neg, Int.coe_negOnePow_natCast]) r
  simp only [cob_map, four_map]
  refine .trans (congrArg (· + _) ?_) (key.trans ?_)
  · rw [ev_b₁ (AlexanderWhitney fun t u : List (I × I') => b₂ (t.map Prod.fst) (u.map Prod.snd)), AlexanderWhitney, smul_zero, sub_zero, map_alexanderWhitney₂, ← LinearMap.toAddMonoidHom_coe, map_alexanderWhitney₂, AW_list_map]
    refine AW_congr_of_forall_eq fun t t' => ?_
    rw [ev_b₂ (fun s t => Φ.of s a ⊗ₜ[R] Φ'.of t b) (by simp) (by simp)]
    by_cases z : t = []; simp [z, aw, m, nil]
    by_cases z' : t' = []; simp [z', aw, m, nil']
    rw [LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul, cap (v.sub_anti (by simpa) (hρ t).1 ha), cap' (v'.sub_anti (by simpa) (hρ t').2 hb)]
    simp [aw, m]
  have am (g) (m : _ → _ → Ψ.Ch ⊗[R] Ψ'.Ch) (r) : aw g m (List.map ρ r) = aw g (fun t u => m (t.map ρ) (u.map ρ)) r := by simp [aw]
  obtain ⟨r₁, -, u', -, l', e'⟩ := exists_sublists_aw_eq g' r
  obtain ⟨r₂, le, u, -, l, e⟩ := exists_sublists_aw_eq g r₁
  simp only [am, AW_list_map, e, e']
  by_cases z : r₂ = []; simp [z, AlexanderWhitney]
  refine AW_congr_of_forall_eq fun t t' => ?_
  dsimp only [m]; rw [eq, eq']
  · simpa using (l' (List.ne_nil_of_mem (le (List.head_mem z)))).2
  · simpa using (l z).2

end ArtinAllFields.Ch.CrossCap
