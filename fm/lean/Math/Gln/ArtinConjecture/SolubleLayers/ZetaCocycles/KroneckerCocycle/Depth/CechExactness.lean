import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
open Filter
namespace ArtinSoluble.Z.K.Depth
variable {R R' X κ I : Type} [CommRing R] [CommRing R']

def Dep (P : Ideal R) : ℕ → Ideal R → Prop
  | 0, _ => True
  | n + 1, I => ∃ t ∈ P, (∀ g, t * g ∈ I → ∃ u ∉ P, u * g ∈ I) ∧ Dep P n (.span {t} ⊔ I)

theorem Dep.comap {π : R →+* R'} (hπ : Function.Surjective π) {P : Ideal R'} {n I} (h : Dep P n I) :
    Dep (P.comap π) n (I.comap π) := by
  induction n generalizing I with
  | zero => trivial
  | succ n ih =>
    obtain ⟨t, m, reg, h⟩ := h
    obtain ⟨t, rfl⟩ := hπ t
    refine ⟨t, m, fun g k => by simpa [hπ.exists] using reg (π g) (by simpa using k), ?_⟩
    have := Ideal.comap_map_of_surjective π hπ (.span {t} ⊔ I.comap π)
    rw [Ideal.map_sup, Ideal.map_comap_of_surjective π hπ, Ideal.map_span, Set.image_singleton, sup_assoc,
      (sup_eq_left (a := I.comap π)).2 (Ideal.comap_mono bot_le)] at this
    exact this ▸ ih h

theorem Dep.of_family [Fintype κ] {P I : Ideal R} (t : κ → R) (m : ∀ i, t i ∈ P)
    (h : ∀ s : Set κ, ∀ i ∉ s, ∀ g, t i * g ∈ .span (t '' s) ⊔ I → ∃ u ∉ P, u * g ∈ .span (t '' s) ⊔ I) : Dep P (Fintype.card κ) I := by
  classical
  suffices ∀ s : Finset κ, Dep P s.card (.span (t '' (↑s)ᶜ) ⊔ I) by simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => trivial
  | insert i s n ih =>
    rw [Finset.card_insert_of_notMem n]
    refine ⟨t i, m i, h _ i (by simp), ?_⟩
    rwa [← sup_assoc, ← Ideal.span_insert, ← Set.image_insert_eq, show insert i (↑(insert i s) : Set κ)ᶜ = (↑s)ᶜ by
      ext j; by_cases e : j = i <;> simp [e, n]]

theorem uniform [Finite κ] {V : Type} [AddCommGroup V] [Module R V] (W : Submonoid R) (S : List κ → Submodule R V) (c : List κ → V)
    (r : ℕ) (h : ∀ s, s.length = r → ∃ u ∈ W, u • c s ∈ S s) : ∃ u ∈ W, ∀ s, s.length = r → u • c s ∈ S s := by
  choose! u m h using h
  obtain ⟨T, hT⟩ := (List.finite_length_eq κ r).exists_finset
  refine ⟨∏ s ∈ T, u s, prod_mem fun s k => m s ((hT s).1 k), fun s k => ?_⟩
  obtain ⟨v, e⟩ := Finset.dvd_prod_of_mem u ((hT s).2 k)
  rw [e, mul_comm, mul_smul]; exact Submodule.smul_mem _ _ (h s k)

variable {A : Subring (X → ℂ)} (f : κ → A) (S N : Submodule A (X → ℂ)) {s t : List κ} {v w : X → ℂ}

theorem sm (a : A) (v : X → ℂ) : a • v = a.1 * v := rfl

variable {S} in
theorem mem_of (h : w ∈ S) (e : v = w := by simp only [Pi.smul_apply, sm, Subring.coe_mul, Subring.coe_pow]; ring) : v ∈ S := e ▸ h

def pr (t : List κ) : A := ⟨(t.map fun j => (f j).1).prod, list_prod_mem (by simp)⟩

@[simp] theorem listProd_nil : pr f [] = 1 := rfl
@[simp] theorem listProd_cons (j) : pr f (j :: t) = f j * pr f t := rfl

def loc (t : List κ) : Submodule A (X → ℂ) where
  carrier := {v | ∃ m : ℕ, pr f t ^ m • v ∈ S}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨m, h⟩ ⟨n, k⟩ => ⟨m + n, mem_of (add_mem (S.smul_mem (pr f t ^ n) h) (S.smul_mem (pr f t ^ m) k))⟩
  smul_mem' := fun a _ ⟨m, h⟩ => ⟨m, mem_of (S.smul_mem a h)⟩

@[simp] theorem loc_nil : loc f S [] = S := by ext; simp [loc]

def Cyc (r : ℕ) (c : List κ → X → ℂ) : Prop :=
  (∀ s, s.length = r → c s ∈ loc f S s) ∧ ∀ s, s.length = r + 1 → cob c s ∈ loc f N s

def ann (r : ℕ) (c : List κ → X → ℂ) : Ideal A where
  carrier := {a | ∃ d : List κ → X → ℂ, (∀ s, s.length + 1 = r → d s ∈ loc f S s) ∧ ∀ s, s.length = r → a • c s - cob d s ∈ loc f N s}
  zero_mem' := ⟨fun _ => 0, by simp⟩
  add_mem' := fun ⟨d, h, k⟩ ⟨d', h', k'⟩ => ⟨fun s => d s + d' s, fun s e => add_mem (h s e) (h' s e), fun s e => by
    rw [cob_add, add_smul, add_sub_add_comm]; exact add_mem (k s e) (k' s e)⟩
  smul_mem' := fun a _ ⟨d, h, k⟩ => ⟨fun s => a • d s, fun s e => Submodule.smul_mem _ a (h s e), fun s e => by
    rw [cob_smul, smul_eq_mul, mul_smul, ← smul_sub]; exact Submodule.smul_mem _ a (k s e)⟩

variable {f S N} {r : ℕ} {c : List κ → X → ℂ}

theorem dvd_listProd_of_mem {j} (h : j ∈ t) : f j ∣ pr f t := by
  induction h with
  | head => exact dvd_mul_right (f j) (pr f _)
  | tail i _ ih => exact ih.mul_left (f i)

theorem loc_cancel {j} (h : j ∈ t) {n : ℕ} : f j ^ n • v ∈ loc f S t → v ∈ loc f S t := fun ⟨m, k⟩ => by
  obtain ⟨g, e⟩ := dvd_listProd_of_mem (f := f) h
  refine ⟨m + n, ?_⟩
  rw [e] at k ⊢
  exact mem_of (S.smul_mem (g ^ n) k)

theorem loc_mono (h : s ⊆ t) : v ∈ loc f S s → v ∈ loc f S t := fun ⟨m, k⟩ => by
  induction s generalizing v with
  | nil => exact ⟨0, by simpa using k⟩
  | cons j s ih =>
    rw [listProd_cons] at k
    have k : pr f s ^ m • f j ^ m • v ∈ S := mem_of k
    exact loc_cancel (h List.mem_cons_self) (ih (List.subset_of_cons_subset h) ⟨m, k⟩ k)

theorem loc_le {j} (h : j ∈ t) (le : ∀ v ∈ S, ∃ n : ℕ, f j ^ n • v ∈ N) : loc f S t ≤ loc f N t := fun _ ⟨m, k⟩ =>
  let ⟨n, l⟩ := le _ k; loc_cancel h (n := n) ⟨m, mem_of l⟩

theorem cob_loc (h : ∀ t, t.length + 1 = s.length → c t ∈ loc f S t) : cob c s ∈ loc f S s :=
  cob_mem fun t a b => loc_mono a (h t b)

theorem Cyc.smul (h : Cyc f S N r c) (a : A) : Cyc f S N r fun s => a • c s :=
  ⟨fun s e => Submodule.smul_mem _ a (h.1 s e), fun s e => by rw [cob_smul]; exact Submodule.smul_mem _ a (h.2 s e)⟩

theorem ann_smul {a b : A} : a ∈ ann f S N r (fun s => b • c s) ↔ a * b ∈ ann f S N r c :=
  exists_congr fun d => by simp only [mul_smul]

theorem Cyc.kill (h : Cyc f S N r c) {a : A} (k : ∀ v ∈ S, a • v ∈ N) : a ∈ ann f S N r c :=
  ⟨fun _ => 0, by simp, fun s e => by rw [cob_zero]; exact (h.1 s e).imp fun m l => mem_of (k _ l)⟩

variable [Finite κ]

theorem Cyc.torsion (h : Cyc f S N r c) {Q : Ideal A} (hQ : Q.IsPrime) (le : ann f S N r c ≤ Q) (j) : f j ∈ Q := by
  have key {S v s} : v ∈ loc f S (j :: s) → ∃ u ∈ Submonoid.powers (f j), u • v ∈ loc f S s := fun ⟨m, k⟩ =>
    ⟨f j ^ m, ⟨m, rfl⟩, m, by rw [listProd_cons] at k; exact mem_of k⟩
  obtain ⟨u, hu, a⟩ : ∃ u ∈ Submonoid.powers (f j), ∀ s, s.length + 1 = r → u • c (j :: s) ∈ loc f S s := by
    cases r with
    | zero => exact ⟨1, one_mem _, by simp⟩
    | succ r => simpa using uniform _ (loc f S) (fun s => c (j :: s)) r fun s e => key (h.1 _ (by simpa))
  obtain ⟨v, hv, b⟩ := uniform _ (loc f N) (fun s => cob c (j :: s)) r fun s e => key (h.2 _ (by simpa))
  obtain ⟨m, e : _ ^ _ = _⟩ := mul_mem hu hv
  refine hQ.mem_of_pow_mem m (le ⟨fun s => v • u • c (j :: s), fun s k => Submodule.smul_mem _ v (a s k), fun s k => ?_⟩)
  simp only [cob_cons] at b
  rw [e, cob_smul, cob_smul]
  exact mem_of (Submodule.smul_mem _ u (b s k))

variable {P : Ideal A} [hP : P.IsPrime]

theorem Cyc.step (h : Cyc f S N r c) {t : A} (reg : ∀ v ∈ S, t • v ∈ N → ∃ u ∉ P, u • v ∈ N) {N' : Submodule A (X → ℂ)}
    (hN : ∀ v, v ∈ N' ↔ ∃ w ∈ S, v - t • w ∈ N) (ih : ∀ k c, k + 1 = r → Cyc f S N' k c → ∃ u ∉ P, u ∈ ann f S N' k c)
    (ht : t ∈ ann f S N r c) : ∃ u ∉ P, u ∈ ann f S N r c := by
  obtain ⟨b, b1, b2⟩ := ht
  obtain ⟨u, hu, d, d1, d2⟩ : ∃ u ∉ P, ∃ d : List κ → X → ℂ, (∀ s, s.length + 1 = r → d s ∈ loc f S s) ∧
      ∀ s, s.length = r → t • (u • c s - cob d s) ∈ loc f N s := by
    obtain _ | r := r
    · exact ⟨1, P.one_notMem, b, b1, by simpa using b2⟩
    obtain ⟨u, hu, e, -, he⟩ := ih r b rfl ⟨by simpa using b1, fun s k => by
      obtain ⟨m, x⟩ := b2 s k
      obtain ⟨n, y⟩ := h.1 s k
      exact ⟨m + n, (hN _).2 ⟨_, S.smul_mem (pr f s ^ m) y, mem_of (neg_mem (N.smul_mem (pr f s ^ n) x))⟩⟩⟩
    have dec {v s} : v ∈ loc f N' s → ∃ w ∈ loc f S s, v - t • w ∈ loc f N s := fun ⟨m, k⟩ => by
      obtain ⟨w, x, y⟩ := (hN _).1 k
      have e : pr f s ^ (m + 1) • (w / (pr f s).1 ^ m) = pr f s • w := by
        simp only [sm]; ext z; by_cases h : (pr f s).1 z = 0 <;> simp [h]; field_simp; ring
      exact ⟨_, ⟨m + 1, mem_of (S.smul_mem _ x) e⟩, m + 1, by
        rw [smul_sub, smul_comm _ t, e]; exact mem_of (N.smul_mem (pr f s) y)⟩
    choose! d d1 d2 using fun s k => dec (he s k)
    refine ⟨u, hu, d, by simpa using d1, fun s k => ?_⟩
    have := cob_loc (s := s) (c := fun s => u • b s - cob e s - t • d s) fun t l => d2 t (by omega)
    simp only [cob_sub, cob_smul, cob_cob] at this
    exact mem_of (add_mem (Submodule.smul_mem _ u (b2 s k)) this)
  obtain ⟨v, hv, k⟩ := uniform P.primeCompl (loc f N) (fun s => u • c s - cob d s) r fun s k => by
    obtain ⟨m, x⟩ := d2 s k
    obtain ⟨n, y⟩ := sub_mem (Submodule.smul_mem _ u (h.1 s k)) (cob_loc fun t l => d1 t (l.trans k))
    obtain ⟨v, hv, z⟩ := reg _ (S.smul_mem (pr f s ^ m) y) (mem_of (N.smul_mem (pr f s ^ n) x))
    exact ⟨v, hv, m + n, mem_of z⟩
  exact ⟨v * u, hP.mul_notMem hv hu, fun s => v • d s, fun s l => Submodule.smul_mem _ v (d1 s l), fun s l => by
    rw [cob_smul]; exact mem_of (k s l)⟩

theorem Cyc.depth {n} {𝔞 : Ideal A} (dep : Dep P n 𝔞) {e} (he : e ∈ S) (gen : ∀ v ∈ S, ∃ u ∉ P, ∃ g : A, u • v = g • e)
    (kill : ∀ a ∈ 𝔞, ∀ v ∈ S, a • v ∈ N) (rel : ∀ g : A, g • e ∈ N → ∃ u ∉ P, u * g ∈ 𝔞)
    (max : ∀ Q : Ideal A, Q.IsPrime → 𝔞 ≤ Q → (∀ j, f j ∈ Q) → Q.IsMaximal) (hr : r < n) (h : Cyc f S N r c) :
    ∃ u ∉ P, u ∈ ann f S N r c := by
  induction n generalizing 𝔞 N r c with
  | zero => omega
  | succ n ih =>
  obtain ⟨t, tP, reg, dep⟩ := dep
  obtain ⟨N', hN⟩ : ∃ N' : Submodule A (X → ℂ), ∀ v, v ∈ N' ↔ ∃ w ∈ S, v - t • w ∈ N :=
    ⟨S.map (LinearMap.lsmul A _ t) ⊔ N, fun v => by simp [Submodule.mem_sup, ← eq_sub_iff_add_eq']⟩
  have step {c} (h : Cyc f S N r c) := h.step (P := P) (t := t) (fun v m k => by
    obtain ⟨u, hu, g, eg⟩ := gen v m
    obtain ⟨u', hu', l⟩ := rel (t * g) (by rw [mul_smul, ← eg]; exact mem_of (N.smul_mem u k))
    obtain ⟨u'', hu'', l⟩ := reg (u' * g) (by rwa [mul_left_comm])
    exact ⟨_, hP.mul_notMem hu'' (hP.mul_notMem hu' hu), by simpa only [mul_smul, eg] using kill _ l e he⟩) hN
    fun k c hk => ih dep (fun a m v k => by
      obtain ⟨x, y, hy, rfl⟩ := Ideal.mem_span_singleton_sup.1 m
      exact (hN _).2 ⟨_, S.smul_mem x k, by rw [add_smul]; exact mem_of (kill y hy v k)⟩) (fun g m => by
      obtain ⟨w, hw, k⟩ := (hN _).1 m
      obtain ⟨u, hu, g', eg⟩ := gen w hw
      obtain ⟨u', hu', l⟩ := rel (u * g - t * g') (by rw [sub_smul, mul_smul t, ← eg]; exact mem_of (N.smul_mem u k))
      exact ⟨_, hP.mul_notMem hu' hu, Ideal.mem_span_singleton_sup.2 ⟨u' * g', _, l, by ring⟩⟩)
      (fun Q a b => max Q a (le_sup_right.trans b)) (by omega)
  let W : Submonoid A :=
    { carrier := {t | ∀ g, t * g ∈ ann f S N r c → ∃ u ∉ P, u * g ∈ ann f S N r c}
      one_mem' := fun g k => ⟨1, P.one_notMem, k⟩
      mul_mem' := fun {a b} x y g k => by
        obtain ⟨u, hu, k⟩ := x (b * g) (by rwa [← mul_assoc])
        obtain ⟨v, hv, k⟩ := y (u * g) (by rwa [mul_left_comm])
        exact ⟨_, hP.mul_notMem hv hu, by rwa [mul_assoc]⟩ }
  by_contra no
  obtain ⟨Q, hQ, le, d⟩ := (ann f S N r c).exists_le_prime_disjoint W (Set.disjoint_left.2 fun a m w =>
    no (by simpa only [mul_one] using w 1 (by rwa [mul_one])))
  rw [Set.disjoint_left] at d
  have eq := (max Q hQ (fun a m => le (h.kill (kill a m))) (h.torsion hQ le)).eq_of_le hP.ne_top
    fun a m => by_contra fun n => d m fun g k => ⟨a, n, k⟩
  exact d (eq.ge tP) fun g k => by simpa only [ann_smul] using step (h.smul g) (ann_smul.2 k)

variable (f S N r) in
theorem exactAt_loc {π : A →+* R} (hπ : Function.Surjective π) (𝔞 : Ideal R) (kill : ∀ a, π a ∈ 𝔞 → ∀ v ∈ S, a • v ∈ N)
    (H : ∀ P : Ideal R, P.IsPrime → 𝔞 ≤ P → (∀ j, π (f j) ∈ P) → P.IsMaximal ∧ (∃ n > r, Dep P n 𝔞) ∧ ∃ e ∈ S, ∃ u, π u ∉ P ∧
      (∀ v ∈ S, ∃ g : A, u • v = g • e) ∧ ∀ g : A, g • e ∈ N → π (u * g) ∈ 𝔞) :
    ExactAt (fun t => (loc f S t : Set (X → ℂ))) (fun t => loc f N t) r := fun c h1 h2 => by
  have h : Cyc f S N r c := ⟨h1, h2⟩
  suffices 1 ∈ ann f S N r c by obtain ⟨d, k⟩ := this; exact ⟨d, by simpa using k⟩
  by_contra no
  obtain ⟨P, hP, le⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).2 no)
  have ex (Q : Ideal A) (hQ : Q.IsPrime) (le : 𝔞.comap π ≤ Q) : ∃ P : Ideal R, P.IsPrime ∧ 𝔞 ≤ P ∧ P.comap π = Q :=
    have k := (Ideal.comap_mono bot_le).trans le
    ⟨_, Ideal.map_isPrime_of_surjective hπ k, Ideal.le_map_of_comap_le_of_surjective π hπ le,
      (Ideal.comap_map_of_surjective π hπ _).trans (sup_eq_left.2 k)⟩
  obtain ⟨P, a, b, rfl⟩ := ex P hP.isPrime fun a m => le (h.kill (kill a m))
  obtain ⟨-, ⟨n, hn, dep⟩, e, he, u, hu, gen, rel⟩ := H P a b (h.torsion hP.isPrime le)
  obtain ⟨v, hv, k⟩ := h.depth (dep.comap hπ) he (fun v m => ⟨u, hu, gen v m⟩) kill (fun g m => ⟨u, hu, rel g m⟩) (fun Q a b c => by
    obtain ⟨Q, a', b', rfl⟩ := ex Q a b
    have := (H Q a' b' c).1
    exact Ideal.comap_isMaximal_of_surjective π hπ) hn
  exact hv (le k)

omit [Finite κ] in
theorem exactAt_of_loc (f : κ → A) (S N : List I → Submodule A (X → ℂ)) (N' : List I → Set (X → ℂ))
    (hS : ∀ s t, s ⊆ t → S s ≤ S t) (hN : ∀ s t, s ⊆ t → N s ≤ N t) (eq : ∀ s, ∀ v ∈ S s, v ∈ N s ↔ v ∈ N' s)
    (sub : ∀ j, ∃ i, ∀ s, (∀ v ∈ S (i :: s), ∃ n : ℕ, f j ^ n • v ∈ S s) ∧ ∀ v ∈ N (i :: s), ∃ n : ℕ, f j ^ n • v ∈ N s)
    (row : ∀ s, ∀ k ≤ r, ExactAt (fun t => (loc f (S s) t : Set (X → ℂ))) (fun t => loc f (N s) t) k) :
    ExactAt (fun s => S s) N' r := by
  have := exactAt_of_double (S := fun s => loc f (S s)) (N := fun s => loc f (N s)) r
    (fun _ _ _ _ a b _ h => loc_mono b (h.imp fun _ k => hS _ _ a k)) (fun _ _ _ _ a b _ h => loc_mono b (h.imp fun _ k => hN _ _ a k))
    (fun s k e => row s k (by omega)) fun t k n _ => by
      obtain ⟨j, m⟩ := List.exists_mem_of_ne_nil t n
      obtain ⟨i, h⟩ := sub j
      exact exactAt_of_cone i (fun s => loc_le m (h s).1) (fun s => loc_le m (h s).2) k
  simp only [loc_nil] at this
  intro c h k
  obtain ⟨d, a, b⟩ := this c h fun s e => (eq s _ (cob_mem fun t x y => hS _ _ x (h t (by omega)))).2 (k s e)
  exact ⟨d, a, fun s e => (eq s _ (sub_mem (h s e) (cob_mem fun t x y => hS _ _ x (a t (by omega))))).1 (b s e)⟩

end ArtinSoluble.Z.K.Depth
