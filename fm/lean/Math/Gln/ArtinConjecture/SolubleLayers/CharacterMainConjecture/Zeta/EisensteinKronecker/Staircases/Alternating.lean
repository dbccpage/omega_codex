import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.KoszulStaircases
noncomputable section
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.StaircaseComplexes
variable {ι κ V W G D R : Type} [AddCommGroup V] [AddCommGroup W] [CommGroup G] [AddCommGroup D] [CommRing R]

theorem kos_hom (F : V →+ W) {T : ι → V → V} {T' : ι → W → W} (h : ∀ g v, F (T g v) = T' g (F v)) (c J) : F (kos T c J) = kos T' (fun J => F (c J)) J := by
  induction J generalizing c <;> simp [kos, *]
theorem kos_map (T : ι → V → V) (g : κ → ι) (c) (J : List κ) : kos T c (J.map g) = kos (fun j => T (g j)) (fun J => c (J.map g)) J := by
  induction J generalizing c <;> simp [kos, *]
theorem kos_congr {T : ι → V → V} {c c' : List ι → V} {J : List ι} (h : ∀ K : List ι, K.length + 1 = J.length → c K = c' K) : kos T c J = kos T c' J := by
  induction J generalizing c c' with
  | nil => rfl
  | cons g s ih => rw [kos, kos, h s rfl, ih fun K e => h (g :: K) (congrArg Nat.succ e)]
theorem kos_mem {T : ι → V → V} {c : List ι → V} {J : List ι} {H : AddSubgroup V} (h : ∀ g (K : List ι), K.length + 1 = J.length → T g (c K) ∈ H) : kos T c J ∈ H := by
  induction J generalizing c with
  | nil => exact zero_mem H
  | cons g s ih => exact sub_mem (h g s rfl) (ih fun x K e => h x (g :: K) (congrArg Nat.succ e))
theorem kos_sub (T : ι → V →+ V) (c c' : List ι → V) (J) : kos (T ·) (fun J => c J - c' J) J = kos (T ·) c J - kos (T ·) c' J := by
  induction J generalizing c c' <;> simp [kos, *]; abel
theorem kos_kos {T : ι → V →+ V} (h : ∀ a b v, T a (T b v) = T b (T a v)) (c J) : kos (T ·) (kos (T ·) c) J = 0 := by
  induction J generalizing c with
  | nil => rfl
  | cons g s ih => simp only [kos]; rw [kos_sub, ih, kos_hom (T g) (T' := (T ·)) (h g)]; simp
theorem kos_ofFn (T : ι → V → V) (c) {r} (g : Fin (r + 1) → ι) : kos T c (.ofFn g) = ∑ i : Fin (r + 1), (-1) ^ i.1 • T (g i) (c (.ofFn (g ∘ i.succAbove))) := by
  induction r generalizing c with
  | zero => simp [kos]
  | succ r ih => rw [List.ofFn_succ, kos, ih, Fin.sum_univ_succ (n := r + 1)]; simp [pow_succ, sub_eq_add_neg, Function.comp_def]

def Alt (c : List ι → V) : Prop := ∀ s a b t, c (s ++ a :: b :: t) = -c (s ++ b :: a :: t)

theorem Alt.kos {c : List ι → V} (h : Alt c) (T : ι → V →+ V) : Alt (kos (T ·) c) := fun s a b t => by
  induction s generalizing c with
  | nil =>
    have := kos_hom (-.id V) (T := (T ·)) (T' := (T ·)) (by simp) (fun t => c (b :: a :: t)) t
    have e := h [] a b
    simp only [List.nil_append, AddMonoidHom.neg_apply, AddMonoidHom.id_apply, Zeta.kos] at *
    rw [funext e, ← this]; abel
  | cons g s ih => simp only [List.cons_append, Zeta.kos]; rw [h s, ih (c := fun t => c (g :: t)) fun s => h (g :: s), map_neg]; abel

theorem Alt.perm {c : List ι → V} (h : Alt c) {r} (g : Fin r → ι) (π : Equiv.Perm (Fin r)) : c (.ofFn (g ∘ π)) = (π.sign : ℤ) • c (.ofFn g) := by
  have sw : ∀ {r} {c : List ι → V}, Alt c → ∀ (g : Fin (r + 1) → ι) (i : Fin r), c (.ofFn (g ∘ Equiv.swap i.castSucc i.succ)) = -c (.ofFn g) := by
    intro r
    induction r with
    | zero => exact fun _ _ i => i.elim0
    | succ r ih =>
      intro c h g i
      induction i using Fin.cases with
      | zero => simpa [Equiv.swap_apply_def, Fin.succ_succ_ne_one] using h [] (g 1) (g 0) (.ofFn fun i : Fin r => g i.succ.succ)
      | succ i =>
        rw [List.ofFn_succ, List.ofFn_succ (f := g), ← ih (c := fun t => c (g 0 :: t)) (fun s => h (g 0 :: s)) _ i, ← Fin.succ_castSucc]
        simp only [Function.comp_def, (Fin.succ_injective _).swap_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
  cases r with
  | zero => simp [Subsingleton.elim π 1]
  | succ r =>
    induction π using Submonoid.dense_induction _ (Equiv.Perm.mclosure_swap_castSucc_succ r) generalizing g with
    | mem _ m => obtain ⟨i, rfl⟩ := m; rw [sw h, Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne]; simp
    | one => simp
    | mul x y a b => rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, b, a, smul_smul, map_mul, mul_comm]; rfl

theorem odd_choice [IsAddTorsionFree V] (Γ : AddSubgroup (V × W)) : ∃ π : V → W, (∀ x, π (-x) = -π x) ∧ ∀ x, (∃ y, (x, y) ∈ Γ) → (x, π x) ∈ Γ := by
  classical
  choose! f hf using fun x (h : ∃ y, (x, y) ∈ Γ) => h
  refine ⟨fun x => if WellOrderingRel x (-x) then f x else if WellOrderingRel (-x) x then -f (-x) else 0, fun x => ?_, fun x h => ?_⟩
  · simp only [neg_neg]; split_ifs with a b; exacts [(asymm a b).elim, by simp, rfl, by simp]
  · beta_reduce; split_ifs with a b
    · exact hf x h
    · simpa using neg_mem (hf (-x) (h.elim fun y m => ⟨-y, neg_mem m⟩))
    · rw [self_eq_neg.1 (((trichotomous_of WellOrderingRel x (-x)).resolve_left a).resolve_right b)]; exact zero_mem Γ

theorem lift [Module.Projective ℤ D] (Γ : AddSubgroup (V × W)) (x : D →+ V) (h : ∀ a, ∃ y, (x a, y) ∈ Γ) : ∃ y : D →+ W, ∀ a, (x a, y a) ∈ Γ := by
  let H := Γ.comap (x.prodMap (.id W))
  obtain ⟨s, e⟩ := Module.projective_lifting_property ((AddMonoidHom.fst D W).comp H.subtype).toIntLinearMap .id fun a => (h a).elim fun y m => ⟨⟨(a, y), m⟩, rfl⟩
  exact ⟨((AddMonoidHom.snd D W).comp H.subtype).comp s.toAddMonoidHom, fun a => (congrArg (fun t => (x t, (s a).1.2) ∈ Γ) (DFunLike.congr_fun e a)).mp (s a).2⟩

def rel (d : V →+ V) (A B : AddSubgroup V) : AddSubgroup (V × V) := B.comap (.snd V V) ⊓ A.comap (d.comp (.snd V V) - .fst V V)

theorem stair [IsAddTorsionFree V] {d : V →+ V} {T : ι → V →+ V} (TT : ∀ a b v, T a (T b v) = T b (T a v)) (dT : ∀ a v, d (T a v) = T a (d v)) (n : ℕ)
    (A B : ℕ → AddSubgroup V) (TA : ∀ j g, ∀ v ∈ A j, T g v ∈ A j) (TB : ∀ j g, ∀ v ∈ B j, T g v ∈ B j)
    (ex : ∀ j < n, ∀ x ∈ B (j + 1), d x ∈ A (j + 2) → ∃ y, (x, y) ∈ rel d (A (j + 1)) (B j)) {β : List ι → V} (alt : Alt β)
    (hβ : ∀ j ≤ n, ∀ J : List ι, J.length + j = n + 1 → β J ∈ B j ∧ d (β J) = -kos (T ·) β J) (e₀ : V) (h0 : ∀ g, T g e₀ ∈ B n ∧ T g (d e₀ - β []) ∈ A (n + 1)) :
    ∃ e, Alt e ∧ e [] = e₀ ∧ (∀ j < n, ∀ J : List ι, J.length + j = n → e J ∈ B j ∧ d (e J) - (kos (T ·) e J + β J) ∈ A (j + 1)) ∧
      ∀ J : List ι, J.length = n + 1 → kos (T ·) e J + β J ∈ B 0 ∧ d (kos (T ·) e J + β J) ∈ A 1 := by
  let Ok := fun (e : List ι → V) j => j < n → ∀ J : List ι, J.length + j = n → e J ∈ B j ∧ d (e J) - (kos (T ·) e J + β J) ∈ A (j + 1)
  have nxt : ∀ e : List ι → V, e [] = e₀ → ∀ j ≤ n, Ok e j → ∀ J : List ι, J.length + j = n + 1 → kos (T ·) e J + β J ∈ B j ∧ d (kos (T ·) e J + β J) ∈ A (j + 1) := by
    intro e z j le ok J l
    have : ∀ g (K : List ι), K.length + 1 = J.length → T g (e K) ∈ B j ∧ T g (d (e K) - kos (T ·) e K - β K) ∈ A (j + 1) := fun g K k => by
      rcases le.eq_or_lt with rfl | lt
      · simpa [List.length_eq_zero_iff.1 (show K.length = 0 by omega), z, kos] using h0 g
      · rw [sub_sub]; exact (ok lt K (by omega)).imp (TB _ g _) (TA _ g _)
    refine ⟨add_mem (kos_mem fun g K k => (this g K k).1) (hβ j le J l).1, ?_⟩
    have := kos_mem (T := (T ·)) fun g K k => (this g K k).2
    rwa [kos_sub, kos_sub, kos_kos TT, sub_zero, sub_eq_add_neg, ← (hβ j le J l).2, ← kos_hom d dT, ← map_add] at this
  have : ∀ m ≤ n, ∃ e, Alt e ∧ e [] = e₀ ∧ ∀ j ≥ m, Ok e j := fun m le => by
    induction le using Nat.decreasingInduction with
    | self => exact ⟨fun J => if J.length = 0 then e₀ else 0, by simp [Alt], rfl, fun j a b => by omega⟩
    | of_succ m lt ih =>
      obtain ⟨e, al, z, ok⟩ := ih
      obtain ⟨π, odd, hπ⟩ := odd_choice (rel d (A (m + 1)) (B m))
      refine ⟨fun J => if J.length + m = n then π (kos (T ·) e J + β J) else e J, fun s a b t => ?_, by simp [lt.ne, z], fun j ge lt J l => ?_⟩
      · beta_reduce; rw [al s, al.kos T s, alt s, ← neg_add, odd]; simp [neg_ite]
      beta_reduce
      rw [kos_congr (c := fun J => if J.length + m = n then π (kos (T ·) e J + β J) else e J) (c' := e) fun K k => if_neg (by omega)]
      rcases ge.eq_or_lt with rfl | ge
      · have := nxt e z _ lt (ok _ le_rfl) J (by omega)
        rw [if_pos l]; exact hπ _ (ex _ lt _ this.1 this.2)
      · rw [if_neg (by omega)]; exact ok j ge lt J l
  obtain ⟨e, al, z, ok⟩ := this 0 n.zero_le
  exact ⟨e, al, z, fun j => ok j j.zero_le, nxt e z 0 n.zero_le (ok 0 le_rfl)⟩

structure Exact (d : V →+ V) (L : G →* AddMonoid.End V) (r : ℕ) (A : ℕ → AddSubgroup V) : Prop where
  stable : ∀ j g, ∀ v ∈ A j, L g v ∈ A j
  exact : ∀ j < r, ∀ v ∈ A (j + 1), d v = 0 → v ∈ (A j).map d

variable {d : V →+ V} (L : G →* AddMonoid.End V) {r : ℕ} {A B : ℕ → AddSubgroup V}

theorem L_mul (a b v) : L a (L b v) = L (a * b) v := by rw [map_mul]; rfl

theorem Exact.trunc (h : Exact d L r A) (dL : ∀ g v, d (L g v) = L g (d v)) : ∃ A', Exact d L (r + 1) A' ∧ (∀ j ≤ r, A' j = A j) ∧ A' (r + 1) = (A r).map d := by
  refine ⟨fun j => if j ≤ r then A j else (A r).map d, ⟨fun j g v m => ?_, fun j lt v m z => ?_⟩, fun _ k => if_pos k, by simp⟩
  · split_ifs at m ⊢
    exacts [h.1 j g v m, m.elim fun x k => ⟨_, h.1 _ g x k.1, by rw [dL, k.2]⟩]
  · rw [if_pos (by omega)]; split_ifs at m with k
    exacts [h.2 j k v m z, (by omega : r = j) ▸ m]

theorem power (dL : ∀ g v, d (L g v) = L g (d v)) (hA : ∀ j g, ∀ v ∈ A j, L g v ∈ A j) (hB : ∀ j g, ∀ v ∈ B j, L g v ∈ B j) (ε : V →+ W) (inv : ∀ g, ∀ v ∈ B 0, ε (L g v) = ε v)
    {g : ι → G} {u c} (s : IsKoszulStaircase d (fun j v => L (g j) v - v) A B u c) (m : ℕ) :
    ∃ e, IsKoszulStaircase d (fun j v => L (g j ^ m) v - v) A B u e ∧ e [] = c [] ∧ ε (e u) = m ^ u.length • ε (c u) := by
  obtain ⟨N, hN⟩ : ∃ N : ι → V →+ V, ∀ j v, N j v = ∑ k ∈ .range m, L (g j ^ k) v := ⟨fun j => .mk' (fun v => ∑ k ∈ .range m, L (g j ^ k) v) (by simp [Finset.sum_add_distrib]), fun _ _ => rfl⟩
  obtain ⟨P, P0, P1⟩ : ∃ P : List ι → V →+ V, (∀ v, P [] v = v) ∧ ∀ j J v, P (j :: J) v = N j (P J v) := ⟨List.foldr (fun j => (N j).comp) (.id V), fun _ => rfl, fun _ _ _ => rfl⟩
  have NL : ∀ j x v, N j (L x v) = L x (N j v) := by simp only [hN, map_sum, L_mul, mul_comm, implies_true]
  have PL : ∀ J x v, P J (L x v) = L x (P J v) := fun J => by induction J with | nil => simp [P0] | cons j J ih => simp [P1, ih, NL]
  have Pd : ∀ J v, d (P J v) = P J (d v) := fun J v => by induction J with | nil => simp [P0] | cons j J ih => simp only [P1, ih, hN, map_sum, dL]
  have Pm : ∀ {H : AddSubgroup V}, (∀ g, ∀ v ∈ H, L g v ∈ H) → ∀ J, ∀ v ∈ H, P J v ∈ H := fun h J v k => by
    induction J with | nil => rwa [P0] | cons j J ih => rw [P1, hN]; exact sum_mem fun _ _ => h _ _ ih
  have Pε : ∀ J, ∀ v ∈ B 0, ε (P J v) = m ^ J.length • ε v := fun J v k => by
    induction J with | nil => simp [P0] | cons j J ih => simp only [P1, hN, map_sum, inv _ _ (Pm (hB 0) J v k), ih]; simp [pow_succ', mul_smul]
  have Pk : ∀ J (c : List ι → V), kos (fun j v => L (g j ^ m) v - v) (fun J => P J (c J)) J = P J (kos (fun j v => L (g j) v - v) c J) := fun J => by
    induction J with
    | nil => simp [kos]
    | cons j J ih =>
      intro c
      simp only [kos, P1]
      rw [← kos_hom (N j) (T := fun j v => L (g j ^ m) v - v) (fun _ _ => by rw [map_sub, NL]), ih]
      simp only [map_sub, PL, sub_left_inj]
      simp only [hN, L_mul, ← pow_succ, ← Finset.sum_sub_distrib]
      rw [Finset.sum_range_sub fun k => L (g j ^ k) (P J (c J))]; simp
  exact ⟨fun J => P J (c J), fun J h => ⟨Pm (hB _) J _ (s J h).1, by rw [Pk, Pd, ← map_sub]; exact Pm (hA _) J _ (s J h).2⟩, P0 _, Pε u _ (by simpa using (s u (.refl _)).1)⟩

theorem double [IsAddTorsionFree V] [DistribMulAction G D] [Module.Projective ℤ D] (dd : ∀ v, d (d v) = 0) (dL : ∀ g v, d (L g v) = L g (d v))
    (hA : Exact d L r A) (hB : Exact d L r B) (le : ∀ j, A j ≤ B j) (A0 : ∀ v ∈ A 0, v = 0) (inj : ∀ v ∈ B 0, d v = 0 → v = 0)
    (ε : V →+ R) (inv : ∀ g, ∀ v ∈ B 0, ε (L g v) = ε v) (t : D →+ ℤ) (tg : ∀ (g : G) a, t (g • a) = t a) {o : D} (t1 : t o = 1)
    (z : D →+ V) (zA : ∀ a, z a ∈ A (r + 1)) (dz : ∀ a, d (z a) = 0) (zg : ∀ g a, L g (z a) - z (g • a) ∈ (A r).map d) (z0 : ∀ a, t a = 0 → z a ∈ (B r).map d) :
    ∃ (E : (Fin r → G) → D →+ R) (b : List G → V), (∀ g a, E g a ∈ (B 0).map ε) ∧ (∀ g (π : Equiv.Perm (Fin r)), E (g ∘ π) = (π.sign : ℤ) • E g) ∧ b [] = z o ∧
      (∀ g : Fin (r + 1) → G, IsKoszulStaircase d (fun j v => L (g j) v - v) ⊥ B (.finRange _) fun J => b (J.map g)) ∧
      (∀ (g : Fin (r + 1) → G) a, ∑ i : Fin (r + 1), (-1) ^ i.1 * E (g ∘ i.succAbove) (g i • a - a) = (-1) ^ r * (t a * ε (b (.ofFn g)))) ∧
      ∀ (u : Fin r → G) a, t a = 0 → (∀ j, u j • a = a) → ∃ e, IsKoszulStaircase d (fun j v => L (u j) v - v) A B (.finRange r) e ∧ d (e []) = z a ∧ ε (e (.finRange r)) = E u a := by
  obtain ⟨A', hA', eA, tA⟩ := hA.trunc L dL
  obtain ⟨B', hB', eB, tB⟩ := hB.trunc L dL
  obtain ⟨b, ab, b0, hb⟩ : ∃ b, Alt b ∧ b [] = z o ∧ ∀ j (J : List G), J.length + j = r + 1 → b J ∈ B j ∧ d (b J) = kos (fun g v => L g v - v) b J := by
    obtain ⟨b, ab, b0, hb, -⟩ := stair (d := d) (T := fun g => .mk' (fun v => L g v - v) fun _ _ => by rw [map_add]; abel)
      (fun a b v => by simp [-map_mul, L_mul, mul_comm]; abel) (by simp [dL]) (r + 1) ⊥ B' (by simp) (fun j g v m => sub_mem (hB'.1 j g v m) m)
      (fun j lt x m k => (hB'.2 j lt x m k).imp fun y h => ⟨h.1, sub_eq_zero.2 h.2⟩) (β := 0) (by simp [Alt])
      (fun j _ J _ => ⟨zero_mem _, (map_zero d).trans (zero_eq_neg.2 (kos_mem (H := ⊥) (by simp)))⟩) (z o) fun g =>
        ⟨by rw [tB]; simpa using add_mem (AddSubgroup.map_mono (le r) (zg g o)) (z0 (g • o - o) (by simp [tg])), by simp [dz]⟩
    refine ⟨b, ab, b0, fun j J l => ?_⟩
    rcases J with _ | ⟨g, J⟩
    · rw [b0, show j = r + 1 by simpa using l]; exact ⟨le _ (zA o), dz o⟩
    · have k : j ≤ r := by simp at l; omega
      simpa [eB j k, sub_eq_zero] using hb j (by omega) _ l
  obtain ⟨T, hT⟩ : ∃ T : G → (D →+ V) →+ D →+ V, ∀ g f a, T g f a = L g (f a) - f (g • a) :=
    ⟨fun g => AddMonoidHom.compHom (L g) - (DistribSMul.toAddMonoidHom D g).compHom', fun _ _ _ => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → V →+ D →+ V, ∀ n v a, μ n v a = -((-1) ^ n • t a • v) :=
    ⟨fun n => -((-1) ^ n • ((smulAddHom ℤ V).comp t).flip), fun _ _ _ => rfl⟩
  let all : AddSubgroup V → AddSubgroup (D →+ V) := fun H => ⟨⟨⟨{f | ∀ a, f a ∈ H}, fun x y a => H.add_mem (x a) (y a)⟩, fun _ => H.zero_mem⟩, fun x a => H.neg_mem (x a)⟩
  obtain ⟨e₀, h0⟩ := lift (rel d ⊥ (B r)) (z + μ 0 (z o)) fun a => (z0 (a - t a • o) (by simp [t1])).imp fun y h => ⟨h.1, sub_eq_zero.2 (h.2.trans (by simp [hμ, sub_eq_add_neg]))⟩
  have d0 : ∀ a, d (e₀ a) = z a + μ 0 (z o) a := fun a => sub_eq_zero.1 (h0 a).2
  have : IsAddTorsionFree (D →+ V) := DFunLike.coe_injective.isAddTorsionFree (AddMonoidHom.coeFn D V)
  have st : ∀ {r A}, Exact d L r A → ∀ j g, ∀ f ∈ all (A j), T g f ∈ all (A j) := fun h j g f m a => by rw [hT]; exact sub_mem (h.1 j g _ (m a)) (m _)
  have top : ∀ j ≤ r, ∀ v, d v ∈ A' (j + 1) → d v ∈ (A j).map d := fun j k v m => eA j k ▸ hA'.2 j (by omega) _ m (dd v)
  obtain ⟨e, ae, rfl, he, fin⟩ := stair (d := AddMonoidHom.compHom d) (T := T) (fun a b f => by ext; simp [-map_mul, hT, L_mul, smul_smul, mul_comm]; abel)
    (fun a f => by ext; simp [hT, dL]) r (fun j => all (A' j)) (fun j => all (B j)) (st hA') (st hB) (fun j lt x m k => by
      obtain ⟨y, h⟩ := lift (rel d (A (j + 1)) (B j)) x fun a => by
        obtain ⟨v, hv, e⟩ := top _ lt (x a) (k a)
        exact (hB.2 j lt _ (sub_mem (m a) (le _ hv)) (by simp [e])).imp fun y h => ⟨h.1, by simpa [h.2] using hv⟩
      rw [eA _ lt]; exact ⟨y, fun a => (h a).1, fun a => (h a).2⟩)
    (β := fun J => μ J.length (b J)) (fun s x y u => by beta_reduce; rw [ab s]; simp) (fun j k J l => ⟨fun a => by rw [hμ]; exact neg_mem (zsmul_mem (zsmul_mem (hb j J l).1 _) _), by
      rw [kos_congr (c' := fun K => (-μ J.length) (b K)) fun K k => by ext; simp [hμ, ← k, pow_succ],
        ← kos_hom (-μ J.length) (T := fun g v => L g v - v) fun g v => by ext; simp [hT, hμ, tg], ← (hb j J l).2]
      ext; simp [hμ]⟩)
    e₀ fun g => ⟨st hB r g _ fun a => (h0 a).1, fun a => by rw [tA, hT]; simpa [d0, b0] using zg g a⟩
  replace he : ∀ j (J : List G), J.length + j = r → ∀ a, e J a ∈ B j ∧ d (e J a) - (kos (T ·) e J a + μ J.length (b J) a) ∈ A (j + 1) := fun j J l a => by
    rcases J with _ | ⟨g, J⟩
    · rw [show j = r by simpa using l]; exact ⟨(h0 a).1, by simpa [d0, kos, b0] using zA a⟩
    · have k : j < r := by simp at l; omega
      rw [← eA _ k]; exact ⟨(he j k _ l).1 a, (he j k _ l).2 a⟩
  have m0 : ∀ (g : Fin r → G) a, e (.ofFn g) a ∈ B 0 := fun g a => (he 0 _ (by simp) a).1
  refine ⟨fun g => ε.comp (e (.ofFn g)), b, fun g a => ⟨_, m0 g a, rfl⟩, fun g π => by ext; simp [ae.perm], b0, fun g J s => ?_, fun g a => ?_, fun u a a0 ua => ?_⟩
  · exact (hb _ (J.map g) (by have := s.length_le; simp at this ⊢; omega)).imp id fun h => sub_eq_zero.2 (h.trans (kos_map _ g b J))
  · obtain ⟨m, k⟩ := fin (.ofFn g) List.length_ofFn
    obtain ⟨v, hv, dv⟩ := top 0 r.zero_le _ (k a)
    have := congrArg ε (inj _ (m a) (dv.symm.trans (by rw [A0 v hv, map_zero])))
    rw [kos_ofFn, List.length_ofFn] at this
    generalize List.ofFn g = J at this ⊢
    simp [hT, hμ, inv _ _ (m0 _ _), mul_sub] at this ⊢
    linear_combination -this
  · refine ⟨fun J => e (J.map u) a, fun J s => (he _ (J.map u) (by have := s.length_le; simp at this ⊢; omega) a).imp id fun h => ?_, by simp [d0, hμ, a0], by simp [List.ofFn_eq_map]⟩
    have : kos _ (fun J => e (J.map u)) J a = _ := kos_hom (AddMonoidHom.eval a) (T := fun j => T (u j)) (T' := fun j v => L (u j) v - v) (by simp [hT, ua]) _ J
    simpa [hμ, a0, kos_map, this] using h

end ArtinSoluble.C.Zeta.EisensteinKronecker.StaircaseComplexes
