import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Equivariant
namespace ArtinSoluble.Z.K.PadicKroneckerClass
variable {Γ V I A B : Type} [Group Γ] [MulAction Γ V] [AddCommGroup A] [AddCommGroup B] {act : Γ → A →+ A} {n : ℕ} {s : List V}

def Eqv (act : Γ → A →+ A) (h : List V → A) : Prop := ∀ (γ : Γ) s, h (s.map (γ • ·)) = act γ (h s)

theorem Eqv.cob {h : List V → A} (e : Eqv act h) : Eqv act (cob h) := fun γ s => by simp only [cob_map, map_cob, e γ]

def fix (F : (List V → A) → List V → A) (s : List V) : A := F (fun t => if t.length < s.length then fix F t else 0) s
termination_by s.length

theorem exists_rec (free : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1) (mul : ∀ γ δ a, act (γ * δ) a = act γ (act δ a))
    (Rel : List V → A → A → Prop) (inv : ∀ γ s b a, Rel s b a → Rel (s.map (γ • ·)) (act γ b) (act γ a)) (a₀ : A)
    (fixed : ∀ γ, act γ a₀ = a₀) (nil : Rel [] 0 a₀)
    (step : ∀ s ≠ [], ∀ h : List V → A, (∀ t : List V, t.length + 1 = s.length → Rel t (cob h t) (h t)) → ∃ a, Rel s (cob h s) a) :
    ∃ h, Eqv act h ∧ h [] = a₀ ∧ ∀ s, Rel s (cob h s) (h s) := by
  obtain ⟨g, hg⟩ := exists_frame free
  obtain ⟨h, h0, h1⟩ : ∃ h : List V → A, h [] = a₀ ∧ ∀ v s, h (v :: s) =
      act (g v) (Classical.epsilon (Rel ((v :: s).map ((g v)⁻¹ • ·)) (cob h ((v :: s).map ((g v)⁻¹ • ·))))) := by
    refine ⟨fix fun h s => s.casesOn a₀ fun v _ => act (g v) (Classical.epsilon (Rel (s.map ((g v)⁻¹ • ·)) (cob h (s.map ((g v)⁻¹ • ·))))),
      by rw [fix], fun v s => ?_⟩
    rw [fix]
    exact congrArg (fun b => act _ (Classical.epsilon (Rel _ b))) (cob_congr fun t _ l => if_pos (by rw [List.length_map] at l; omega))
  have e : Eqv act h := fun γ s => by cases s <;> simp [h0, h1, fixed, hg, mul, Function.comp_def, mul_smul]
  refine ⟨h, e, h0, fun s => ?_⟩
  induction l : s.length generalizing s with
  | zero => rwa [List.length_eq_zero_iff.1 l, h0]
  | succ m ih =>
    obtain ⟨v, s, rfl⟩ := List.exists_cons_of_length_eq_add_one l
    have := inv (g v) _ _ _ (Classical.epsilon_spec (step ((v :: s).map ((g v)⁻¹ • ·)) (by simp) h fun t k =>
      ih t (by rw [List.length_map] at k; omega)))
    rw [← h1, ← e.cob] at this
    simpa [Function.comp_def] using this

def sd : ℕ → (List (V × List V) → A) → List V → A
  | 0, c, _ => c []
  | _ + 1, _, [] => 0
  | n + 1, c, v :: s => cob (fun t => sd n (fun u => c ((v, s) :: u)) t) (v :: s)

def hm : ℕ → (List V → A) → List V → A
  | 0, _, _ => 0
  | _ + 1, _, [] => 0
  | n + 1, c, v :: s => c (v :: v :: s) - sd (n + 1) (fun u => c (v :: u.map Prod.fst)) (v :: s) -
      cob (fun t => hm n (fun u => c (v :: u)) t) (v :: s)

theorem map_sd (f : A →+ B) (c) : f (sd n c s) = sd n (fun u => f (c u)) s := by
  induction n generalizing c s <;> cases s <;> simp [sd, map_cob, *]
theorem map_cochainHomotopy (f : A →+ B) (c) : f (hm n c s) = hm n (fun u => f (c u)) s := by
  induction n generalizing c s <;> cases s <;> simp [hm, map_cob, map_sd, *]
theorem sd_sub (c c' : _ → A) : sd n (fun u => c u - c' u) s = sd n c s - sd n c' s := by
  induction n generalizing c c' s <;> cases s <;> simp [sd, cob_sub, *]
theorem cochainHomotopy_sub (c c' : _ → A) : hm n (fun u => c u - c' u) s = hm n c s - hm n c' s := by
  induction n generalizing c c' s <;> cases s <;> simp [hm, cob_sub, sd_sub, *]; abel

theorem sd_map (f : V → V) (c : _ → A) : sd n c (s.map f) = sd n (fun u => c (u.map (Prod.map f (.map f)))) s := by
  induction n generalizing c s <;> cases s <;> simp only [sd, List.map_cons, List.map_nil]
  rw [← List.map_cons, cob_map]; simp [*]
theorem cochainHomotopy_map (f : V → V) (c : _ → A) : hm n c (s.map f) = hm n (fun u => c (u.map f)) s := by
  induction n generalizing c s <;> cases s <;> simp only [hm, List.map_cons, List.map_nil]
  rw [← List.map_cons, cob_map, sd_map]; simp [*, Function.comp_def]

theorem sd_cob (c : _ → A) (l : s.length = n) : sd n (cob c) s = cob (sd (n - 1) c) s := by
  induction n generalizing c s with
  | zero => rw [List.length_eq_zero_iff.1 l]; rfl
  | succ n ih =>
    obtain ⟨v, s, rfl⟩ := List.exists_cons_of_length_eq_add_one l
    refine (cob_congr fun t _ k => (sd_sub _ _).trans (congrArg _ (ih _ (by omega)))).trans ?_
    simp [cob_sub]

theorem homotopy_coboundary_eq (c : _ → A) (l : s.length = n) : hm n (cob c) s = c s - sd n (fun u => c (u.map Prod.fst)) s - cob (hm (n - 1) c) s := by
  induction n generalizing c s with
  | zero => simp [List.length_eq_zero_iff.1 l, sd, hm]
  | succ n ih =>
    obtain ⟨v, s, rfl⟩ := List.exists_cons_of_length_eq_add_one l
    rw [hm]
    generalize v :: s = s at l
    simp only [cob_cons, sd_sub, cochainHomotopy_sub, cob_sub, cob_map, sd_cob _ l,
      cob_congr (s := s) fun t _ k => ih (fun u => c (v :: u)) (s := t) (by omega), cob_cob, Nat.add_sub_cancel]
    abel

def Flag (u : List (V × List V)) : Prop := ∀ a ∈ u, ∀ b ∈ u, a.1 :: a.2 ⊆ b.1 :: b.2 ∨ b.1 :: b.2 ⊆ a.1 :: a.2

theorem Flag.least {u : List (V × List V)} (h : Flag u) (ne : u ≠ []) : ∃ a ∈ u, ∀ b ∈ u, a.1 :: a.2 ⊆ b.1 :: b.2 := by
  obtain ⟨a, ha, min⟩ := u.finite_toSet.exists_minimalFor (fun a => {v | v ∈ a.1 :: a.2}) _ (List.exists_mem_of_ne_nil u ne)
  exact ⟨a, ha, fun b hb => (h a ha b hb).elim id (min hb)⟩

theorem sd_mem {S : AddSubgroup A} {c} (h : ∀ u : List (V × List V), u.length = n → Flag u → (∀ a ∈ u, a.1 :: a.2 ⊆ s) → c u ∈ S) :
    sd n c s ∈ S := by
  induction n generalizing c s with
  | zero => exact h [] rfl nofun nofun
  | succ n ih =>
    obtain _ | ⟨v, s⟩ := s
    · exact zero_mem S
    rw [sd]
    refine cob_mem fun t ht _ => ih fun u l f le => ?_
    have : ∀ a ∈ (v, s) :: u, a.1 :: a.2 ⊆ v :: s := List.forall_mem_cons.2 ⟨fun _ h => h, fun a k => List.Subset.trans (le a k) ht⟩
    exact h _ (by simp [l]) (List.forall_mem_cons.2 ⟨fun b k => .inr (this b k), fun a k =>
      List.forall_mem_cons.2 ⟨.inl (List.Subset.trans (le a k) ht), f a k⟩⟩) this

theorem hm_mem {S : AddSubgroup A} {c} (h : ∀ u : List V, u.length = n + 1 → c u ∈ S) (l : s.length = n) : hm n c s ∈ S := by
  induction n generalizing c s with
  | zero => exact zero_mem S
  | succ n ih =>
    obtain ⟨v, s, rfl⟩ := List.exists_cons_of_length_eq_add_one l
    exact sub_mem (sub_mem (h _ (congrArg _ l)) (sd_mem fun u k _ _ => h _ (by simp [k])))
      (cob_mem fun t _ k => ih (fun u k => h _ (by simp [k])) (by omega))

def Exact (δ : A →+ A) (M : ℕ → AddSubgroup A) (N : AddSubgroup A) (r : ℕ) : Prop :=
  ∀ a ∈ M r, δ a ∈ N → ∃ b ∈ M (r + 1), a - δ b ∈ N

variable (act) in
structure IsMap (δ : A →+ A) (x : List V → A) : Prop where
  free : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1
  mul : ∀ γ γ' a, act (γ * γ') a = act γ (act γ' a)
  comm : ∀ γ a, δ (act γ a) = act γ (δ a)
  eqv : Eqv act x
  chain : ∀ s, δ (x s) = cob x s

variable {δ : A →+ A} {x : List V → A} {Bd : List V → Prop}

theorem IsMap.cycle (m : IsMap act δ x) (f : I → V) (h : List I → A) (s : List I) :
    δ (x (s.map f) - cob h s) = cob (fun t => x (t.map f) - cob h t - δ (h t)) s := by
  simp [cob_sub, map_cob, m.chain, cob_map]

theorem IsMap.exists_bdry (m : IsMap act δ x) (down : ∀ s t, t ⊆ s → Bd s → Bd t) (inv : ∀ (γ : Γ) s, Bd (s.map (γ • ·)) → Bd s)
    (M : List V → ℕ → AddSubgroup A) (N : List V → AddSubgroup A) (anti : ∀ s t, t ⊆ s → M s ≤ M t ∧ N s ≤ N t)
    (smul : ∀ γ t a, (∀ r, a ∈ M t r → act γ a ∈ M (t.map (γ • ·)) r) ∧ (a ∈ N t → act γ a ∈ N (t.map (γ • ·))))
    (mem : ∀ t s, x s ∈ M t s.length) (nil : ∀ t, x [] ∈ N t) (ex : ∀ v t, Bd (v :: t) → ∀ r ≠ 0, Exact δ (M (v :: t)) (N (v :: t)) r) :
    ∃ H, Eqv act H ∧ H [] = 0 ∧ ∀ s, Bd s → H s ∈ M [] (s.length + 1) ∧ x s - cob H s - δ (H s) ∈ N [] := by
  obtain ⟨_, sm⟩ : ∃ _ : MulAction Γ (V × List V), ∀ (γ : Γ) (a : V × List V), γ • a = Prod.map (γ • ·) (.map (γ • ·)) a :=
    ⟨{ smul γ := Prod.map (γ • ·) (.map (γ • ·))
       one_smul a := show Prod.map _ _ _ = _ by simp [Prod.map]
       mul_smul _ _ a := show Prod.map _ _ _ = Prod.map _ _ (Prod.map _ _ _) by simp [Prod.map, mul_smul] }, fun _ _ => rfl⟩
  obtain ⟨h, e, h0, hh⟩ := exists_rec (V := V × List V) (fun γ a e => m.free γ a.1 (by rw [sm] at e; exact congr($e.1))) m.mul
    (fun u b a => Flag u → (∀ q ∈ u, Bd (q.1 :: q.2)) → ∀ t, (∀ q ∈ u, t ⊆ q.1 :: q.2) →
      a ∈ M t (u.length + 1) ∧ x (u.map Prod.fst) - b - δ a ∈ N t) (by
      intro γ u b a H
      have c : ∀ q : V × List V, (γ • q).1 :: (γ • q).2 = (q.1 :: q.2).map (γ • ·) := by simp [sm]
      rw [(MulAction.surjective γ).list_map.forall]
      simp only [Flag, List.forall_mem_map, c, List.map_subset_iff _ (MulAction.injective (β := V) γ), List.length_map]
      refine fun f bd t le => (H f (fun q k => inv γ _ (bd q k)) t le).imp ((smul γ t _).1 _) fun k => ?_
      simpa [← m.eqv γ, m.comm, Function.comp_def, sm] using (smul γ t _).2 k) 0 (by simp) (by simp [nil]) (by
      intro u ne h ih
      by_cases c : Flag u ∧ ∀ q ∈ u, Bd (q.1 :: q.2)
      swap; exact ⟨0, fun f bd => (c ⟨f, bd⟩).elim⟩
      obtain ⟨q, hq, min⟩ := c.1.least ne
      have H := fun t (ht : t ⊆ u) l => ih t l (fun a ha b hb => c.1 a (ht ha) b (ht hb)) (fun a k => c.2 a (ht k)) _ fun a k => min a (ht k)
      obtain ⟨a, h₁, h₂⟩ := ex _ _ (c.2 q hq) u.length (by simpa) (x (u.map Prod.fst) - cob h u)
        (sub_mem (by simpa using mem _ (u.map Prod.fst)) (cob_mem fun t ht l => l ▸ (H t ht l).1))
        (by rw [m.cycle]; exact cob_mem fun t ht l => (H t ht l).2)
      exact ⟨a, fun _ _ t le => ⟨(anti _ t (le q hq)).1 _ h₁, (anti _ t (le q hq)).2 h₂⟩⟩)
  refine ⟨fun s => sd s.length h s + hm s.length x s, fun γ s => ?_, by simp [sd, hm, h0], fun s bd => ?_⟩
  · simp only [List.length_map, map_add, sd_map, cochainHomotopy_map, map_sd, map_cochainHomotopy, ← e γ, m.eqv γ, sm]
  have H := fun (u : List (V × List V)) f (le : ∀ a ∈ u, a.1 :: a.2 ⊆ s) => hh u f (fun q k => down _ _ (le q k) bd) [] (by simp)
  refine ⟨add_mem (sd_mem fun u l f le => l ▸ (H u f le).1) (hm_mem (fun u l => l ▸ mem _ u) rfl), ?_⟩
  convert sd_mem (n := s.length) fun u _ f le => (H u f le).2 using 1
  rw [cob_congr (c' := fun t => sd (s.length - 1) h t + hm (s.length - 1) x t) fun t _ l => by simp [← l]]
  simp only [sd_sub, sd_cob _ rfl, map_add, map_sd, map_cochainHomotopy, m.chain, homotopy_coboundary_eq _ rfl, cob_add]
  abel

theorem IsMap.exists_extend (m : IsMap act δ x) (down : ∀ s t, t ⊆ s → Bd s → Bd t) (inv : ∀ (γ : Γ) s, Bd (s.map (γ • ·)) → Bd s)
    {M : ℕ → AddSubgroup A} {N : AddSubgroup A} {d : ℕ} (smul : ∀ γ a, (∀ r, a ∈ M r → act γ a ∈ M r) ∧ (a ∈ N → act γ a ∈ N))
    (mem : ∀ s, x s ∈ M s.length) (ex : ∀ r ≠ 0, r < d → Exact δ M N r) (nil : x [] ∈ N) {H}
    (eH : Eqv act H) (H0 : H [] = 0) (hH : ∀ s, Bd s → H s ∈ M (s.length + 1) ∧ x s - cob H s - δ (H s) ∈ N) :
    ∃ h, Eqv act h ∧ h [] = 0 ∧ ∀ s : List V, s.length = d → x s - cob h s ∈ M d ∧ δ (x s - cob h s) ∈ N ∧
      (Bd s → ∃ b ∈ M (d + 1), x s - cob h s - δ b ∈ N) := by
  obtain ⟨h, e, h0, hh⟩ := exists_rec m.free m.mul
    (fun s b a => a ∈ M (s.length + 1) ∧ (Bd s → a = H s) ∧ (s.length < d → x s - b - δ a ∈ N)) (fun γ s b a k =>
      ⟨(smul γ _).1 _ (by simpa using k.1), fun bd => by rw [eH, k.2.1 (inv γ s bd)], fun l => by
        simpa [m.eqv γ, m.comm] using (smul γ _).2 (k.2.2 (by simpa using l))⟩) 0 (by simp) (by simp [nil, H0]) (by
      intro s ne h ih
      by_cases bd : Bd s
      · rw [cob_congr fun t ht l => (ih t l).2.1 (down s t ht bd)]
        exact ⟨_, (hH s bd).1, fun _ => rfl, fun _ => (hH s bd).2⟩
      by_cases lt : s.length < d
      swap; exact ⟨0, by simp [bd, lt]⟩
      obtain ⟨a, h₁, h₂⟩ := ex _ (by simpa) lt (x (s.map id) - cob h s) (sub_mem (by simp [mem]) (cob_mem fun t _ l => l ▸ (ih t l).1))
        (by rw [m.cycle]; exact cob_mem fun t _ l => by simpa using (ih t l).2.2 (by omega))
      exact ⟨a, h₁, (bd · |>.elim), fun _ => by simpa using h₂⟩)
  refine ⟨h, e, h0, ?_⟩
  rintro s rfl
  refine ⟨sub_mem (mem s) (cob_mem fun t _ l => l ▸ (hh t).1), ?_, fun bd => ?_⟩
  · have := m.cycle id h s
    simp only [List.map_id] at this
    rw [this]; exact cob_mem fun t _ l => (hh t).2.2 (by omega)
  · rw [cob_congr fun t ht _ => (hh t).2.1 (down s t ht bd)]; exact ⟨_, hH s bd⟩

def tot (b : List V → List I → A) (t : List V) (s : List I) : A := cob (b · s) t + (-1 : ℤ) ^ t.length • cob (b t) s

theorem tot_nil (b : List V → List I → A) (s) : tot b [] s = cob (b []) s := by simp [tot]
theorem tot_cons (b : List V → List I → A) (v t s) : tot b (v :: t) s = b t s - tot (fun t s => b (v :: t) s) t s := by
  simp only [tot, cob_cons, List.length_cons]; module

theorem tot_append (c : List V → A) (f : I → V) (t) (s : List I) : tot (fun t s => c (t ++ s.map f)) t s = cob c (t ++ s.map f) := by
  induction t generalizing c with
  | nil => simp [tot_nil, cob_map]
  | cons v t ih => simp [tot_cons, cob_cons, ← ih]

theorem cob_obstruction (z y : List V → List I → A) (t s) :
    cob (fun s => z t s - cob (y · s) t) s = (-1 : ℤ) ^ t.length • (tot z t s - cob (fun u => z u s - tot y u s) t) := by
  rw [cob_sub, cob_sub, cob_congr (c := fun u => tot y u s) (c' := fun u => cob (y · s) u - (-1 : ℤ) ^ t.length • cob (y u) s)
    fun u _ l => by rw [tot, ← l]; module, cob_sub, cob_cob, cob_smul, cob_comm y, tot]
  obtain e | e := neg_one_pow_eq_or ℤ t.length <;> rw [e] <;> module

def aw (f : I → V) (b : List V → List I → A) : List I → A
  | [] => 0
  | x :: s => b [f x] (x :: s) - aw f (fun t u => b (f x :: t) u) s

variable (f : I → V) (b b' : List V → List I → A) (s : List I)

theorem alexanderWhitney_sub : aw f (fun t u => b t u - b' t u) s = aw f b s - aw f b' s := by
  induction s generalizing b b' <;> simp [aw, *]; abel
theorem map_alexanderWhitney₃ (e : A →+ B) : e (aw f b s) = aw f (fun t u => e (b t u)) s := by induction s generalizing b <;> simp [aw, *]
theorem alexanderWhitney_map {g : I → I} {g' : V → V} (h : ∀ i, f (g i) = g' (f i)) : aw f b (s.map g) = aw f (fun t u => b (t.map g') (u.map g)) s := by
  induction s generalizing b <;> simp [aw, *]

theorem coboundary_alexanderWhitney : cob (aw f b) s = b [] s - b (s.map f) [] - aw f (tot b) s := by
  induction s generalizing b <;> simp [aw, cob_cons, cob_sub, tot_cons, tot_nil, alexanderWhitney_sub, *]; abel

variable {f b s} in
theorem alexanderWhitney_mem {σ : Type} [SetLike σ A] [AddSubgroupClass σ A] {S : σ} (h : ∀ t ⊆ s.map f, ∀ u ⊆ s, b t u ∈ S) : aw f b s ∈ S := by
  induction s generalizing b with
  | nil => exact zero_mem S
  | cons x s ih =>
    exact sub_mem (h _ (by simp) _ fun _ h => h) (ih fun t ht u hu => h _ (List.cons_subset_cons _ ht) u (List.subset_cons_of_subset _ hu))

end ArtinSoluble.Z.K.PadicKroneckerClass
