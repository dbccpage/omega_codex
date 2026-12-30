import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Equivariant

namespace ArtinSoluble.Z.K.DolbeaultComparison

variable {X X' B B' : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup B'] [Module ℂ B'] {D : X → Module.End ℂ B}
  {c c' : List X → B} {l : List X}

def koszulCoboundary₂ (D : X → Module.End ℂ B) (c : List X → B) : List X → B
  | [] => 0
  | x :: l => D x (c l) - koszulCoboundary₂ D (fun t => c (x :: t)) l

theorem map_koszulDifferential {D' : X → Module.End ℂ B'} (f : B →ₗ[ℂ] B') (h : ∀ x t, f (D x (c t)) = D' x (f (c t))) :
    f (koszulCoboundary₂ D c l) = koszulCoboundary₂ D' (fun t => f (c t)) l := by
  induction l generalizing c with
  | nil => exact f.map_zero
  | cons x l ih => rw [koszulCoboundary₂, koszulCoboundary₂, map_sub, h, ih fun _ _ => h _ _]

theorem koszulDifferential_map (π : X' → X) (l : List X') : koszulCoboundary₂ D c (l.map π) = koszulCoboundary₂ (fun x => D (π x)) (fun t => c (t.map π)) l := by
  induction l generalizing c <;> simp [koszulCoboundary₂, *]

theorem koszulDifferential_add₂ : koszulCoboundary₂ D (fun t => c t + c' t) l = koszulCoboundary₂ D c l + koszulCoboundary₂ D c' l := by
  induction l generalizing c c' <;> simp [koszulCoboundary₂, *, add_sub_add_comm]

theorem koszulDifferential_smul₂ (a : ℂ) : koszulCoboundary₂ D (fun t => a • c t) l = a • koszulCoboundary₂ D c l := by induction l generalizing c <;> simp [koszulCoboundary₂, *, smul_sub]

variable (D) in
def kdL : Module.End ℂ (List X → B) := ⟨⟨koszulCoboundary₂ D, fun _ _ => funext fun _ => koszulDifferential_add₂⟩, fun a _ => funext fun _ => koszulDifferential_smul₂ a⟩

@[simp] theorem koszulDifferentialLinear_apply : kdL D c = koszulCoboundary₂ D c := rfl
@[simp] theorem koszulDifferential_zero : koszulCoboundary₂ D (fun _ => 0) l = 0 := congrFun (kdL D).map_zero l
theorem koszulDifferential_neg : koszulCoboundary₂ D (fun t => -c t) l = -koszulCoboundary₂ D c l := congrFun ((kdL D).map_neg c) l
theorem koszulDifferential_sub₂ : koszulCoboundary₂ D (fun t => c t - c' t) l = koszulCoboundary₂ D c l - koszulCoboundary₂ D c' l := congrFun ((kdL D).map_sub c c') l

theorem koszulDiff_sum {ι : Type} (u : Finset ι) (c : ι → List X → B) : koszulCoboundary₂ D (fun t => ∑ i ∈ u, c i t) l = ∑ i ∈ u, koszulCoboundary₂ D (c i) l := by
  simpa [Finset.sum_fn] using congrFun (map_sum (kdL D) c u) l

theorem koszulDifferential_one_eq_coboundary : koszulCoboundary₂ (fun _ => 1) c l = cob c l := by induction l generalizing c <;> simp [koszulCoboundary₂, cob, *]

theorem koszulDifferential_koszulDifferential (h : ∀ x y b, D x (D y b) = D y (D x b)) : koszulCoboundary₂ D (koszulCoboundary₂ D c) l = 0 := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih => simp only [koszulCoboundary₂, koszulDifferential_sub₂, ih, map_koszulDifferential (D x) fun y _ => h x y _, sub_zero, sub_self]

theorem koszulDifferential_mem {S : Submodule ℂ B} (h : ∀ x t, t ⊆ l → t.length + 1 = l.length → x ∈ l → D x (c t) ∈ S) : koszulCoboundary₂ D c l ∈ S := by
  induction l generalizing c with
  | nil => exact zero_mem _
  | cons x l ih =>
    exact sub_mem (h _ _ (by simp) rfl (by simp)) (ih fun y t a b c => h _ _ (List.cons_subset_cons _ a) (by simpa) (by simp [c]))

theorem koszulDifferential_congr (h : ∀ t, t ⊆ l → t.length + 1 = l.length → c t = c' t) : koszulCoboundary₂ D c l = koszulCoboundary₂ D c' l := by
  rw [← sub_eq_zero, ← koszulDifferential_sub₂]; exact koszulDifferential_mem (S := ⊥) fun x t a b _ => by simp [h t a b]

theorem koszulDiff_ofFn {n : ℕ} (v : Fin (n + 1) → X) :
    koszulCoboundary₂ D c (.ofFn v) = ∑ i : Fin (n + 1), (-1 : ℂ) ^ i.1 • D (v i) (c (.ofFn fun j => v (i.succAbove j))) := by
  induction n generalizing c with
  | zero => simp [koszulCoboundary₂]
  | succ n ih => rw [List.ofFn_succ, koszulCoboundary₂, ih, Fin.sum_univ_succ (n := n + 1)]; simp [pow_succ, sub_eq_add_neg]

variable (D) in
def im (N M : Submodule ℂ B) : List X → Submodule ℂ B
  | [] => N
  | x :: l => im N M l ⊔ M.map (D x)

variable {N M S : Submodule ℂ B}

theorem im_le : im D N M l ≤ S ↔ N ≤ S ∧ ∀ x ∈ l, ∀ m ∈ M, D x m ∈ S := by
  induction l with
  | nil => simp [im]
  | cons x l ih => rw [im, sup_le_iff, ih, Submodule.map_le_iff_le_comap, List.forall_mem_cons]; tauto

theorem le_im : N ≤ im D N M l := (im_le.1 le_rfl).1
theorem mem_im {x m} (hx : x ∈ l) (hm : m ∈ M) : D x m ∈ im D N M l := (im_le.1 le_rfl).2 x hx m hm
theorem im_mono {l'} (h : M ≤ S) (k : l ⊆ l') : im D N M l ≤ im D N S l' := im_le.2 ⟨le_im, fun _ a _ b => mem_im (k a) (h b)⟩

theorem im_map {D' : X → Module.End ℂ B'} {N' M'} (f : B →ₗ[ℂ] B') (hN : ∀ b ∈ N, f b ∈ N') (hM : ∀ b ∈ M, f b ∈ M')
    (h : ∀ x ∈ l, ∀ b ∈ M, f (D x b) = D' x (f b)) {b} (hb : b ∈ im D N M l) : f b ∈ im D' N' M' l :=
  (im_le (S := .comap f _)).2 ⟨fun b hb => le_im (hN b hb), fun x hx m hm => by
    rw [Submodule.mem_comap, h x hx m hm]; exact mem_im hx (hM m hm)⟩ hb

theorem mem_im_cons {x b} : b ∈ im D N M (x :: l) ↔ ∃ m ∈ M, b - D x m ∈ im D N M l :=
  Submodule.mem_sup.trans ⟨by rintro ⟨a, ha, _, ⟨m, hm, rfl⟩, rfl⟩; exact ⟨m, hm, by simpa⟩,
    fun ⟨m, hm, h⟩ => ⟨_, h, _, ⟨m, hm, rfl⟩, sub_add_cancel _ _⟩⟩

theorem depth (comm : ∀ x y b, D x (D y b) = D y (D x b)) (hN : ∀ x, ∀ b ∈ N, D x b ∈ N) (hM : ∀ x, ∀ b ∈ M, D x b ∈ M) {E : List X}
    (reg : ∀ a x b, a.reverse ++ x :: b = E → ∀ m ∈ M, D x m ∈ im D N M a → m ∈ im D N M a) (q : ℕ) :
    ∀ a b, a.reverse ++ b = E → q ≤ b.length → ∀ w : List X → B, (∀ l, l.length = q → w l ∈ M) →
      (∀ l, l.length = q + 1 → koszulCoboundary₂ D w l ∈ im D N M a) → (q = b.length → w b ∈ im D N M E) →
      ∃ u : List X → B, (∀ l, l.length + 1 = q → u l ∈ M) ∧ ∀ l, l.length = q → w l - koszulCoboundary₂ D u l ∈ im D N M a := by
  induction q with
  | zero =>
    intro a b e _ w hw cl top
    refine ⟨0, by simp, ?_⟩
    simp only [List.length_eq_zero_iff, forall_eq, koszulCoboundary₂, sub_zero]
    obtain _ | ⟨x, b⟩ := b
    · exact im_mono le_rfl (by simp [← e]) (top rfl)
    · exact reg a x b e _ (hw _ rfl) (by simpa [koszulCoboundary₂] using cl [x] rfl)
  | succ q ih =>
    rintro a (_ | ⟨x, b⟩) e le w hw cl top
    · simp at le
    obtain ⟨u, -, hu⟩ := ih (x :: a) b (by simpa) (by simpa using le) (fun t => w (x :: t)) (fun l h => hw _ (by simpa))
      (fun l h => mem_im_cons.2 ⟨_, hw l h, sub_mem_comm_iff.1 (cl (x :: l) (by simpa))⟩) fun h => top (by simpa)
    simp only [mem_im_cons] at hu
    choose! v hv hu using hu
    refine ⟨v, fun l h => hv l (by omega), fun l h => reg a x b e _
      (sub_mem (hw l h) (koszulDifferential_mem fun y t _ _ _ => hM _ _ (hv t (by omega)))) ?_⟩
    have : koszulCoboundary₂ D (fun t => w (x :: t) - koszulCoboundary₂ D u t - D x (v t)) l ∈ im D N M a :=
      koszulDifferential_mem fun y t _ _ _ => im_map (D y) (hN y) (hM y) (fun _ _ _ _ => comm _ _ _) (hu t (by omega))
    simpa [koszulCoboundary₂, koszulDifferential_sub₂, koszulDifferential_koszulDifferential comm, map_koszulDifferential (D x) fun y _ => comm x y _] using add_mem (cl (x :: l) (by simpa)) this

theorem choice (N : Submodule ℂ B) (Q : B → B' → Prop) (add : ∀ a b a' b', Q a b → Q a' b' → Q (a + a') (b + b'))
    (smul : ∀ (r : ℂ) a b, Q a b → Q (r • a) (r • b)) (h : ∀ a ∈ N, ∃ b, Q a b) : ∃ f : B →ₗ[ℂ] B', ∀ a ∈ N, Q a (f a) := by
  obtain ⟨f, hf⟩ := exists_linear_choice (R := ℂ) (fun a : N => Q a) (fun _ _ _ _ => add _ _ _ _) (fun _ _ _ => smul _ _ _) fun a => h a a.2
  obtain ⟨g, rfl⟩ := f.exists_extend
  exact ⟨g, fun a ha => hf ⟨a, ha⟩⟩

variable {I : Type}

@[simp] def fv : List (I ⊕ X) → Option I
  | [] => none
  | .inl i :: _ => some i
  | .inr _ :: l => fv l

@[simp] theorem fv_inr_eq : fv (I := I) (l.map .inr) = none := by induction l <;> simp [*]

theorem exists_map_inr_of_fv_eq_none : ∀ {l : List (I ⊕ X)}, fv l = none → ∃ t : List X, l = t.map .inr
  | [], _ => ⟨[], rfl⟩
  | .inr x :: l, h => let ⟨t, e⟩ := exists_map_inr_of_fv_eq_none (l := l) h; ⟨x :: t, by simp [e]⟩

theorem inl_mem_of_firstInl_eq {i} : ∀ {l : List (I ⊕ X)}, fv l = some i → .inl i ∈ l
  | .inl _ :: _, h => by simp_all
  | .inr _ :: l, h => List.mem_cons_of_mem _ (inl_mem_of_firstInl_eq (l := l) h)

theorem fv_eq_none_of_subset {l t : List (I ⊕ X)} (h : fv l = none) (s : t ⊆ l) : fv t = none := by
  obtain ⟨l, rfl⟩ := exists_map_inr_of_fv_eq_none h
  exact Option.eq_none_iff_forall_ne_some.2 fun i e => by simpa using s (inl_mem_of_firstInl_eq e)

theorem firstInl_map {I' : Type} (f : I → I') (g : X → X') : ∀ l : List (I ⊕ X), fv (l.map (Sum.map f g)) = (fv l).map f
  | [] | .inl _ :: _ => rfl
  | .inr _ :: l => firstInl_map f g l

variable (D) in
abbrev tot : I ⊕ X → Module.End ℂ B := Sum.elim (fun _ => 1) D

theorem tot_comm (h : ∀ x y b, D x (D y b) = D y (D x b)) (x y : I ⊕ X) (b) : tot D x (tot D y b) = tot D y (tot D x b) := by
  cases x <;> cases y <;> first | rfl | exact h _ _ _

theorem tot_mem (h : ∀ x, ∀ b ∈ M, D x b ∈ M) (x : I ⊕ X) {b} (hb : b ∈ M) : tot D x b ∈ M := by cases x; exacts [hb, h _ _ hb]

variable (D S M) in
def IsKoszulExactAt (q : ℕ) (y : List X → B) : Prop := ∃ u : List X → B, (∀ l, u l ∈ S) ∧ ∀ l, l.length = q → y l - koszulCoboundary₂ D u l ∈ M

variable (I X) in
def tc (S : Submodule ℂ B) (r : ℕ) : AddSubgroup (List (I ⊕ X) → B) where
  carrier := {c | (∀ l, fv l = none → c l = 0) ∧ ∀ l : List _, l.length = r → c l ∈ S}
  zero_mem' := by simp
  add_mem' a b := ⟨fun l h => by simp [a.1 l h, b.1 l h], fun l h => add_mem (a.2 l h) (b.2 l h)⟩
  neg_mem' := by simp

variable {Γ : Type} [Group Γ] [MulAction Γ I] [MulAction Γ X] {ρ : Representation ℂ Γ B}

variable (ρ D) in
structure Stable (S : Submodule ℂ B) : Prop where
  op : ∀ x, ∀ b ∈ S, D x b ∈ S
  smul : ∀ γ, ∀ b ∈ S, ρ γ b ∈ S

variable (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) (hS : Stable D ρ S)
include free hS

theorem acyclic_totalCochains (r) : Acyclic (cochainRep ρ (I ⊕ X)) (tc X I S r) := by
  obtain ⟨g, hg⟩ := exists_frame free
  have f : ∀ (γ : Γ) (l : List (I ⊕ X)), fv (l.map (γ • ·)) = (fv l).map (γ • ·) := fun γ => firstInl_map _ _
  refine .of_mean (fun γ c h => ⟨fun l e => ?_, fun l e => hS.smul _ _ (h.2 _ (by simpa))⟩)
    (.mk' (fun f l => (fv l).elim 0 fun i => f (g i) l) fun _ _ => funext fun l => by cases e : fv l <;> simp [e])
    (fun f h => ⟨fun l e => by simp [e], fun l k => by cases e : fv l <;> simp [e, (h _).2 l k]⟩)
    (fun c h => funext fun l => by cases e : fv l <;> simp [e, h.1 l])
    fun γ c => funext fun l => by cases e : fv l <;> simp [e, cochainRep_apply, f, hg]
  simp [cochainRep_apply, h.1 (l.map (γ⁻¹ • ·)), f, e]

variable (hM : Stable D ρ M) (le : M ≤ S) (comm : ∀ x y b, D x (D y b) = D y (D x b))
  (eqv : ∀ γ x b, ρ γ (D x b) = D (γ • x) (ρ γ b)) {n : ℕ}
  (ex : ∀ q < n, ∀ y : List X → B, (∀ l, l.length = q → y l ∈ S) → (∀ l, l.length = q + 1 → koszulCoboundary₂ D y l ∈ M) → IsKoszulExactAt D M S q y) (i : I)
include hM le comm eqv ex

theorem exists_invariant {z} (hz : z ∈ tc X I S (n + 1)) (cl : ∀ l, l.length = n + 1 + 1 → koszulCoboundary₂ (tot D) z l ∈ M)
    (inv : ∀ γ l, l.length = n + 1 → cochainRep ρ _ γ z l - z l ∈ M) (top : IsKoszulExactAt D M S n fun l => z (.inl i :: l.map .inr)) :
    ∃ e : List I → B, e [] = 0 ∧ Equivariant ρ e ∧ ∀ s, s.length = n + 1 → z (s.map .inl) - cob e s ∈ M := by
  let d := (kdL (tot (I := I) D)).toAddMonoidHom
  have dd : ∀ c, d (d c) = 0 := fun c => funext fun l => koszulDifferential_koszulDifferential (tot_comm comm)
  have dm : ∀ {S r c}, Stable D ρ S → c ∈ tc X I S r → d c ∈ tc X I S (r + 1) := fun s h =>
    ⟨fun l e => (koszulDifferential_congr fun t a _ => h.1 t (fv_eq_none_of_subset e a)).trans koszulDifferential_zero, fun l e => koszulDifferential_mem fun x t _ _ _ => tot_mem s.op x (h.2 t (by omega))⟩
  have de : ∀ γ c, d (cochainRep ρ _ γ c) = cochainRep ρ _ γ (d c) := fun γ c => funext fun l => by
    change _ = ρ γ (koszulCoboundary₂ _ _ (l.map _))
    rw [koszulDifferential_map, map_koszulDifferential (D' := tot D) (ρ γ) (by rintro (x | x) t <;> simp [eqv])]; rfl
  have key : ∀ {q z}, z ∈ tc X I S (q + 1) → (∀ l, l.length = q + 1 + 1 → koszulCoboundary₂ (tot D) z l ∈ M) →
      (IsKoszulExactAt D M S q fun l => z (.inl i :: l.map .inr)) → ∃ e ∈ tc X I S q, z - d e ∈ tc X I M (q + 1) := by
    intro q z hz cl ⟨u, hu, h⟩
    let y := fun l => z (.inl i :: l) - koszulCoboundary₂ (tot D) (fun t => u (t.filterMap Sum.getRight?)) l
    have m : ∀ l, l.length = q → (if fv l = none then y l else 0) ∈ M := fun l e => by
      split_ifs with k
      · obtain ⟨l, rfl⟩ := exists_map_inr_of_fv_eq_none k
        simpa [y, koszulDifferential_map, Function.comp_def] using h l (by simpa using e)
      · exact zero_mem _
    have he : (fun l => y l - if fv l = none then y l else 0) ∈ tc X I S q := ⟨fun l e => by simp [e], fun l e =>
      sub_mem (sub_mem (hz.2 _ (by simpa)) (koszulDifferential_mem fun x _ _ _ _ => tot_mem hS.op x (hu _))) (le (m l e))⟩
    refine ⟨_, he, (sub_mem hz (dm hS he)).1, fun l e => ?_⟩
    change z l - koszulCoboundary₂ _ _ l ∈ M
    rw [koszulDifferential_sub₂, koszulDifferential_sub₂, koszulDifferential_koszulDifferential (tot_comm comm), sub_zero, ← sub_add]
    exact add_mem (cl (.inl i :: l) (by simpa)) (koszulDifferential_mem fun x t _ _ _ => tot_mem hM.op x (m t (by omega)))
  have ac : ∀ q ≤ n, Acyclic (cochainRep ρ _) (tc X I S q ⊓ (tc X I M (q + 1)).comap d) := fun q => by
    induction q with
    | zero =>
      rw [inf_eq_left.2 fun c h => dm hM ⟨h.1, by simp [h.1 [] rfl]⟩]; exact fun _ => acyclic_totalCochains free hS _
    | succ q ih =>
      intro h
      convert Acyclic.image d de (acyclic_totalCochains free hS q) (acyclic_totalCochains free hM (q + 1)) (ih (by omega)) using 1
      refine le_antisymm ?_ (sup_le ?_ fun z h => ⟨⟨h.1, fun l e => le (h.2 l e)⟩, dm hM h⟩)
      · intro z ⟨a, b⟩
        obtain ⟨e, he, k⟩ := key a b.2 (ex q h _ (fun l e => a.2 _ (by simpa)) fun l e => by
          simpa [d, koszulCoboundary₂, koszulDifferential_map, a.1 _ fv_inr_eq] using b.2 (.inl i :: l.map .inr) (by simpa))
        exact AddSubgroup.mem_sup.2 ⟨_, ⟨e, he, rfl⟩, _, k, add_sub_cancel _ _⟩
      · rintro _ ⟨c, h, rfl⟩; exact ⟨dm hS h, by simp [dd]⟩
  obtain ⟨e, he, k⟩ := key hz cl top
  obtain ⟨e', ⟨a, b⟩, h⟩ := (ac n le_rfl).exists_invariant (c := e) fun γ => AddSubgroup.mem_inf.2 ⟨sub_mem ((acyclic_totalCochains free hS _).smul γ e he) he, by
    have : cochainRep ρ _ γ z - z ∈ tc X I M (n + 1) := ⟨(sub_mem ((acyclic_totalCochains free hS _).smul γ z hz) hz).1, inv γ⟩
    simpa [de] using sub_mem (add_mem this k) ((acyclic_totalCochains free hM _).smul γ _ k)⟩
  refine ⟨fun s => e' (s.map .inl), by simpa [he.1 [] rfl] using a.1 [] rfl,
    fun γ s => by simpa [Function.comp_def] using equivariant_iff.2 h γ (s.map .inl), fun s hs => ?_⟩
  have : z - d e' ∈ tc X I M (n + 1) := by simpa using add_mem k (AddSubgroup.mem_comap.1 b)
  simpa [d, koszulDifferential_map, koszulDifferential_one_eq_coboundary] using this.2 (s.map .inl) (by simpa)

theorem exists_invariant_hom (ρ' : Representation ℂ Γ B') (N : Submodule ℂ B') (hN : ∀ γ, ∀ a ∈ N, ρ' γ a ∈ N)
    (z : List (I ⊕ X) → B' →ₗ[ℂ] B) (h0 : ∀ l, fv l = none → z l = 0) (hz : ∀ a ∈ N, ∀ l, z l a ∈ S)
    (cl : ∀ a ∈ N, ∀ l, l.length = n + 1 + 1 → koszulCoboundary₂ (tot D) (z · a) l ∈ M)
    (inv : ∀ a ∈ N, ∀ γ l, z (l.map (γ • ·)) (ρ' γ a) = ρ γ (z l a)) (top : ∀ a ∈ N, IsKoszulExactAt D M S n fun l => z (.inl i :: l.map .inr) a) :
    ∃ e : List I → B' →ₗ[ℂ] B, e [] = 0 ∧ (∀ γ s a, e (s.map (γ • ·)) (ρ' γ a) = ρ γ (e s a)) ∧
      ∀ a ∈ N, ∀ s, s.length = n + 1 → z (s.map .inl) a - cob (e · a) s ∈ M := by
  let D' : X → Module.End ℂ (B' →ₗ[ℂ] B) := fun x => LinearMap.llcomp ℂ B' B B (D x)
  have st : ∀ {S}, Stable D ρ S → Stable D' (ρ'.linHom ρ) (N.compatibleMaps S) := fun s =>
    ⟨fun x f h a ha => s.op x _ (h ha), fun γ f h a ha => s.smul γ _ (h (hN _ a ha))⟩
  have ap : ∀ c l a, koszulCoboundary₂ D' c l a = koszulCoboundary₂ D (c · a) l := fun c l a => map_koszulDifferential (LinearMap.applyₗ a) fun _ _ => rfl
  have ch : ∀ {q y}, (∀ a ∈ N, IsKoszulExactAt D M S q fun l => (y l : B' →ₗ[ℂ] B) a) → IsKoszulExactAt D' (N.compatibleMaps M) (N.compatibleMaps S) q y := by
    intro q y h
    obtain ⟨f, hf⟩ := choice N (fun a (u : List X → B) => (∀ l, u l ∈ S) ∧ ∀ l, l.length = q → y l a - kdL D u l ∈ M)
      (fun _ _ _ _ h k => ⟨fun l => add_mem (h.1 l) (k.1 l), fun l e => by
        simpa only [map_add, Pi.add_apply, add_sub_add_comm] using add_mem (h.2 l e) (k.2 l e)⟩)
      (fun r _ _ h => ⟨fun l => S.smul_mem r (h.1 l), fun l e => by
        simpa only [map_smul, Pi.smul_apply, smul_sub] using M.smul_mem r (h.2 l e)⟩) h
    exact ⟨fun l => LinearMap.proj (φ := fun _ => B) l ∘ₗ f, fun l a ha => (hf a ha).1 l, fun l e a ha => by simpa [ap] using (hf a ha).2 l e⟩
  obtain ⟨e, e0, h, k⟩ := exists_invariant free (st hS) (st hM) (fun f h a ha => le (h ha))
    (fun x y f => LinearMap.ext fun _ => comm x y _) (fun γ x f => LinearMap.ext fun _ => eqv γ x _)
    (fun q hq y h k => ch fun a ha => ex q hq _ (fun l e => h l e ha) fun l e => ap y l a ▸ k l e ha) i (z := z)
    ⟨h0, fun l _ a ha => hz a ha l⟩ (fun l e a ha => by
      have : koszulCoboundary₂ (tot D') z l a = koszulCoboundary₂ (tot D) (z · a) l := map_koszulDifferential (LinearMap.applyₗ a) (by rintro (x | x) _ <;> rfl)
      rw [Submodule.mem_comap, this]; exact cl a ha l e)
    (fun γ l _ a ha => by simp [cochainRep_apply, inv a ha]) (ch top)
  refine ⟨e, e0, fun γ s a => by simp [h γ s], fun a ha s hs => ?_⟩
  rw [← show cob e s a = cob (e · a) s from map_cob (LinearMap.applyₗ a) e s]; exact k s hs ha

end ArtinSoluble.Z.K.DolbeaultComparison
