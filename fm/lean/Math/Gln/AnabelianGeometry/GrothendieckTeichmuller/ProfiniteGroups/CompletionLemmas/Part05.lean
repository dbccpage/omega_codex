import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace FreeProfiniteGroupLemmas
open Finset

theorem OrbitGraphClosure.graph {E F C A : Type} [Fintype E] [Fintype C] [DecidableEq F] [DecidableEq C]
    [CommGroup A] (f : E → F) (g : E → C)
    (hc : ∀ S : Setoid C, (∀ a b, f a = f b → S (g a) (g b)) → ∀ c d, S c d)
    (ρ : C → A) (hρ : ∏ c, ρ c = 1) :
    ∃ r : E → A, (∀ v, ∏ a with f a = v, r a = 1) ∧ ∀ c, ∏ a with g a = c, r a = ρ c := by
  classical
  let W : Subgroup (C → A) :=
    { carrier := {ρ | ∃ r : E → A, (∀ v, ∏ a with f a = v, r a = 1) ∧
        ∀ c, ∏ a with g a = c, r a = ρ c}
      one_mem' := ⟨1, by simp, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨r, h1, h2⟩ ⟨t, h3, h4⟩
        exact ⟨fun a => r a * t a, fun v => by rw [prod_mul_distrib, h1, h3, one_mul],
          fun c => by rw [prod_mul_distrib, h2, h4]; rfl⟩
      inv_mem' := by
        rintro _ ⟨r, h1, h2⟩
        exact ⟨fun a => (r a)⁻¹, fun v => by rw [prod_inv_distrib, h1, inv_one],
          fun c => by rw [prod_inv_distrib, h2]; rfl⟩ }
  let S : Setoid C :=
    { r := fun c d => ∀ m : A, (Pi.mulSingle c m / Pi.mulSingle d m : C → A) ∈ W
      iseqv := ⟨fun c m => by simp, fun h m => by simpa using W.inv_mem (h m),
        fun h k m => by simpa using W.mul_mem (h m) (k m)⟩ }
  have hS := hc S (by
    intro a b hab m
    refine ⟨fun t => (if t = a then m else 1) / (if t = b then m else 1), fun v => ?_, fun c => ?_⟩
    · simp [prod_div_distrib, prod_ite_eq', hab]
    · simp [prod_div_distrib, Pi.mulSingle_apply, eq_comm])
  change ρ ∈ W
  rcases isEmpty_or_nonempty C with hC | ⟨⟨d⟩⟩
  · rw [Subsingleton.elim ρ 1]; exact W.one_mem
  have := W.prod_mem (t := univ) (fun c _ => hS c d (ρ c))
  convert this
  funext t
  by_cases ht : t = d <;>
    simp [prod_div_distrib, Finset.prod_apply, Pi.mulSingle_apply, ht, hρ]

theorem OrbitGraphClosure.orb {G X : Type} [Group G] [MulAction G X] (y : G) (w : X) (e : ℕ) (h0 : 0 < e)
    (h1 : y ^ e • w = w) (q : X) : (∃ k : ℕ, y ^ k • q = w) ↔ ∃ j < e, y ^ j • w = q := by
  have hm : ∀ m, y ^ (e * m) • w = w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, mul_smul, h1, ih]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k * (e - 1) % e, Nat.mod_lt _ h0, ?_⟩
    apply MulAction.injective (y ^ k)
    show y ^ k • _ = y ^ k • _
    rw [hk]
    conv_lhs => rw [← hm (k * (e - 1) / e), ← mul_smul, ← mul_smul, mul_assoc, ← pow_add,
      Nat.mod_add_div, ← pow_add]
    obtain ⟨e, rfl⟩ : ∃ t, e = t + 1 := ⟨e - 1, by omega⟩
    convert hm k using 3
    simp; ring
  · rintro ⟨j, hj, rfl⟩
    exact ⟨e - j, by rw [← mul_smul, ← pow_add, Nat.sub_add_cancel hj.le, h1]⟩

theorem OrbitGraphClosure.cocycle_one_left {G A : Type} [Group G] [CommGroup A] {c : G → G → A}
    (hc : ∀ p q v, c (p * q) v = c p (q * v) * c q v) (v : G) : c 1 v = 1 := by
  simpa using hc 1 1 v

theorem OrbitGraphClosure.cocycle_conj_pow_eq_prod {G A : Type} [Group G] [CommGroup A] {c : G → G → A} {V : Subgroup G}
    (hc : ∀ p q v, c (p * q) v = c p (q * v) * c q v) (hV : ∀ p v u, u ∈ V → c p (v * u) = c p v)
    (y v : G) (e : ℕ) (h : v⁻¹ * y ^ e * v ∈ V) :
    c (v⁻¹ * y ^ e * v) 1 = ∏ j ∈ range e, c y (y ^ j * v) := by
  have h1 : ∀ e, c (y ^ e) v = ∏ j ∈ range e, c y (y ^ j * v) := by
    intro e
    induction e with
    | zero => simp [OrbitGraphClosure.cocycle_one_left hc]
    | succ e ih => rw [pow_succ', hc, ih, prod_range_succ, mul_comm]
  have h2 := hc v (v⁻¹ * y ^ e * v) 1
  have h3 := hV v 1 _ h
  rw [one_mul] at h3
  rw [mul_one, h3, show v * (v⁻¹ * y ^ e * v) = y ^ e * v by group, hc, mul_one, mul_comm] at h2
  rw [← h1, mul_left_cancel h2]

theorem OrbitGraphClosure.cocycle_prod_eq_one_of_relation {G A : Type} [Group G] [CommGroup A] {c : G → G → A}
    (hc : ∀ p q v, c (p * q) v = c p (q * v) * c q v) {n : ℕ} {x s : ℕ → G}
    (hs : ∀ i ≤ n, s i = x i * s (i + 1)) (s0 : s 0 = 1) (s1 : s (n + 1) = 1) (v : G) :
    ∏ i : Fin (n + 1), c (x i) (s (i + 1) * v) = 1 := by
  have : ∀ k ≤ n + 1, (∏ i ∈ range k, c (x i) (s (i + 1) * v)) * c (s k) v = 1 := by
    intro k
    induction k with
    | zero => simp [s0, OrbitGraphClosure.cocycle_one_left hc]
    | succ k ih =>
      intro hk
      rw [prod_range_succ, mul_assoc, ← hc, ← hs k (by omega), ih (by omega)]
  have h := this _ le_rfl
  rwa [s1, OrbitGraphClosure.cocycle_one_left hc, mul_one, prod_range] at h

theorem OrbitGraphClosure.core {G X C A : Type} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
    [Finite X] [Fintype C] [CommGroup A] {n : ℕ} {x s : ℕ → G}
    (hs : ∀ i ≤ n, s i = x i * s (i + 1)) (s1 : s (n + 1) = 1)
    (gen : ∀ K : Subgroup G, (∀ p, (∀ q : X, p • q = q) → p ∈ K) → (∀ i ≤ n, x i ∈ K) → K = ⊤)
    (ι : C → Fin (n + 1)) (w : C → X) (e : C → ℕ) (h0 : ∀ c, 0 < e c)
    (h1 : ∀ c, x (ι c) ^ e c • w c = w c)
    (h2 : ∀ c k, 0 < k → x (ι c) ^ k • w c = w c → e c ≤ k)
    (hu : ∀ (i : Fin (n + 1)) (q : X), ∃! c, ι c = i ∧ ∃ k : ℕ, x i ^ k • q = w c) (ρ : C → A) :
    (∃ r : Fin (n + 1) × X → A, (∀ v : X, ∏ i : Fin (n + 1), r (i, s (i + 1) • v) = 1) ∧
      ∀ c, ∏ j ∈ range (e c), r (ι c, x (ι c) ^ j • w c) = ρ c) ↔ ∏ c, ρ c = 1 := by
  classical
  have := Fintype.ofFinite X
  choose g0 hg hg' using hu
  let g : Fin (n + 1) × X → C := fun a => g0 a.1 a.2
  let f : Fin (n + 1) × X → X := fun a => (s (a.1 + 1))⁻¹ • a.2
  have hf : ∀ (r : Fin (n + 1) × X → A) v,
      ∏ i : Fin (n + 1), r (i, s (i + 1) • v) = ∏ a with f a = v, r a := by
    intro r v
    refine prod_nbij (fun i => (i, s (i + 1) • v)) (by simp [f]) ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ h; exact congrArg Prod.fst h
    · rintro ⟨i, q⟩ h
      have h : f (i, q) = v := by simpa using h
      exact ⟨i, by simp, by simp [← h, f]⟩
  have hgg : ∀ (r : Fin (n + 1) × X → A) c,
      ∏ j ∈ range (e c), r (ι c, x (ι c) ^ j • w c) = ∏ a with g a = c, r a := by
    intro r c
    refine prod_nbij (fun j => (ι c, x (ι c) ^ j • w c)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      simp only [mem_filter, mem_univ, true_and]
      exact (hg' _ _ c ⟨rfl, (OrbitGraphClosure.orb _ _ _ (h0 c) (h1 c) _).2 ⟨j, mem_range.1 hj, rfl⟩⟩).symm
    · have key : ∀ a b, a < b → b < e c → x (ι c) ^ a • w c ≠ x (ι c) ^ b • w c := by
        intro a b hab hb h
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab.le
        rw [pow_add, mul_smul] at h
        have := h2 c k (by omega) (MulAction.injective _ h).symm
        omega
      intro a ha b hb h
      have h := congrArg Prod.snd h
      simp only [coe_range, Set.mem_Iio] at ha hb
      rcases lt_trichotomy a b with t | t | t
      · exact absurd h (key _ _ t hb)
      · exact t
      · exact absurd h.symm (key _ _ t ha)
    · rintro ⟨i, q⟩ h
      have h : g0 i q = c := by simpa using h
      obtain ⟨t1, t2⟩ := hg i q
      rw [h] at t1 t2
      subst t1
      obtain ⟨j, hj, rfl⟩ := (OrbitGraphClosure.orb _ _ _ (h0 c) (h1 c) _).1 t2
      exact ⟨j, by simpa using hj, rfl⟩
  simp only [hf, hgg]
  constructor
  · rintro ⟨r, a1, a2⟩
    simp only [← a2]
    rw [prod_fiberwise univ g r, ← prod_fiberwise univ f r]
    simp [a1]
  · refine OrbitGraphClosure.graph f g (fun S hS => ?_) ρ
    let φ : X → Quotient S := fun v => ⟦g (0, s (0 + 1) • v)⟧
    have hφ : ∀ a, φ (f a) = ⟦g a⟧ := fun a => Quotient.sound (hS _ _ (by simp [f]))
    let K : Subgroup G :=
      { carrier := {p | ∀ v, φ (p • v) = φ v}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb v => by rw [mul_smul, ha, hb]
        inv_mem' := fun {a} ha v => by rw [← ha, smul_inv_smul] }
    have k1 : ∀ i ≤ n, (s (i + 1))⁻¹ * s i ∈ K := by
      intro i hi v
      have a1 := hφ (⟨i, by omega⟩, x i • s (i + 1) • v)
      have a2 := hφ (⟨i, by omega⟩, s (i + 1) • v)
      obtain ⟨t, k, hk⟩ := hg ⟨i, by omega⟩ (x i • s (i + 1) • v)
      have a3 := hg' _ (s (i + 1) • v) _ ⟨t, k + 1, by rw [pow_succ, mul_smul]; exact hk⟩
      simp only [f, g, inv_smul_smul] at a1 a2
      rw [hs i hi, mul_smul, mul_smul, a1, a2, a3]
    have k2 : ∀ k i, i + k = n + 1 → s i ∈ K := by
      intro k
      induction k with
      | zero => intro i hi; obtain rfl : i = n + 1 := hi; rw [s1]; exact K.one_mem
      | succ k ih =>
        intro i hi
        simpa using K.mul_mem (ih (i + 1) (by omega)) (k1 i (by omega))
    have k3 : K = ⊤ := gen K (fun p hp v => by rw [hp]) (fun i hi => by
      have := K.mul_mem (k2 (n + 1 - i) i (by omega)) (K.inv_mem (k2 (n - i) (i + 1) (by omega)))
      rwa [hs i hi, mul_inv_cancel_right] at this)
    have k4 : ∀ c, g (ι c, w c) = c := fun c => (hg' _ _ c ⟨rfl, 0, by simp⟩).symm
    intro c d
    apply Quotient.exact
    rw [← k4 c, ← k4 d, ← hφ, ← hφ]
    obtain ⟨p, hp⟩ := MulAction.exists_smul_eq G (f (ι d, w d)) (f (ι c, w c))
    rw [← hp]
    exact (k3 ▸ Subgroup.mem_top p : p ∈ K) _

theorem OrbitGraphClosure.cl_eq {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] {n : ℕ} {x : ℕ → P}
    (h : seg x 0 (n + 1) = 1) :
    cl (Set.range fun i : Fin n => x (i + 1)) = cl (x '' Set.Iic n) := by
  unfold cl
  congr 1
  apply le_antisymm
  · apply Subgroup.closure_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i + 1, i.2, rfl⟩
  · have k : ∀ i, 1 ≤ i → i ≤ n →
        x i ∈ Subgroup.closure (Set.range fun i : Fin n => x (i + 1)) := fun i h1 h2 =>
      Subgroup.subset_closure ⟨⟨i - 1, by omega⟩, by simp [Nat.sub_add_cancel h1]⟩
    rw [Subgroup.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · simp only [seg, Nat.sub_zero, List.range'_succ, List.map_cons, List.prod_cons] at h
      rw [eq_inv_of_mul_eq_one_left h]
      refine Subgroup.inv_mem _ (Subgroup.list_prod_mem _ ?_)
      intro t ht
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
      rw [List.mem_range'_1] at hj
      exact k j (by omega) (by omega)
    · exact k i h1 hi

theorem q2_of (h : P1.All) (hf : FreenessUniversalProperty₂) (hc : CocycleExistence₂) (hq : Q1) : Q2 := by
  intro P _ _ _ n x U R y hfree hseg hU hnd hR hun ρ
  classical
  let : CommGroup ProfiniteInt₃ := { (inferInstance : Group ProfiniteInt₃) with mul_comm := h.zh.1 }
  have hcoc := hc P (Fin n) (fun i => x (i + 1)) U hfree
  rw [OrbitGraphClosure.cl_eq hseg] at hcoc
  have hidx := ((h.cl P P).2.2.2.2.2.1 U _ (Subgroup.isClosed_topologicalClosure _) hU).2
  have hx : ∀ i ≤ n, x i ∈ cl (x '' Set.Iic n) := fun i hi =>
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, hi, rfl⟩)
  have hgen : ∀ K : Subgroup P, OpenIn K (cl (x '' Set.Iic n)) → (∀ i ≤ n, x i ∈ K) →
      cl (x '' Set.Iic n) ≤ K := fun K hK hi =>
    Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le _).2 (by rintro _ ⟨i, a, rfl⟩; exact hi i a))
      ((h.cl P P).2.2.2.2.2.1 K _ (Subgroup.isClosed_topologicalClosure _) hK).1
  change U.relIndex (cl (x '' Set.Iic n)) ≠ 0 at hidx
  generalize cl (x '' Set.Iic n) = G at *
  replace hcoc := hcoc hU
  obtain ⟨hUG, N, hN⟩ := hU
  let V := U.subgroupOf G
  have : V.FiniteIndex := ⟨hidx⟩
  obtain ⟨x', hx'⟩ : ∃ x' : ℕ → G, ∀ i ≤ n, (x' i).1 = x i :=
    ⟨fun i => if hi : i ≤ n then ⟨x i, hx i hi⟩ else 1, fun i hi => by simp [hi]⟩
  obtain ⟨s, hs, s0, s1⟩ : ∃ s : ℕ → G, (∀ i ≤ n, s i = x' i * s (i + 1)) ∧ s 0 = 1 ∧
      s (n + 1) = 1 := by
    refine ⟨fun i => ⟨seg x i (n + 1), Subgroup.list_prod_mem _ ?_⟩, fun i hi => ?_,
      Subtype.ext hseg, Subtype.ext (by simp [seg])⟩
    · intro t ht
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
      rw [List.mem_range'_1] at hj
      exact hx j (by omega)
    · apply Subtype.ext
      simp only [Subgroup.coe_mul, hx' i hi, seg]
      rw [show n + 1 - i = (n + 1 - (i + 1)) + 1 by omega, List.range'_succ]
      simp
  have hact : ∀ p v w : G, p • (v : G ⧸ V) = w ↔ w.1⁻¹ * p.1 * v.1 ∈ U := by
    intro p v w
    rw [MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simp [mul_assoc]
  choose r1 r2 e r3 r4 using hR
  let C := {c // c ∈ R.toFinset}
  have m : ∀ c : C, c.1 ∈ R := fun c => List.mem_toFinset.1 c.2
  let ι : C → Fin (n + 1) := fun c => ⟨c.1.1, Nat.lt_succ_of_le (r1 _ (m c))⟩
  let w : C → G := fun c => ⟨c.1.2, r2 _ (m c)⟩
  have hxι : ∀ c k, (x' (ι c) ^ k).1 = x c.1.1 ^ k := fun c k => by
    rw [Subgroup.coe_pow, hx' _ (r1 _ (m c))]
  have hy : ∀ c : C, (⟨(y c.1).1, hUG (y c.1).2⟩ : G) =
      (w c)⁻¹ * x' (ι c) ^ e _ (m c) * w c := fun c => by
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hxι]
    exact r4 _ _
  have hyV : ∀ c : C, (w c)⁻¹ * x' (ι c) ^ e _ (m c) * w c ∈ V := fun c => hy c ▸ (y c.1).2
  have core := OrbitGraphClosure.core (X := G ⧸ V) hs s1 (by
      intro K k1 k2
      have := hgen (K.map G.subtype) ⟨Subgroup.map_subtype_le _, N, by
        rintro p ⟨a, b⟩
        refine ⟨⟨p, a⟩, k1 _ fun q => ?_, rfl⟩
        obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective q
        rw [hact]
        exact hN ⟨G.mul_mem (G.mul_mem (G.inv_mem v.2) a) v.2,
          N.isNormal'.conj_mem' _ b _⟩⟩ (fun i hi => ⟨x' i, k2 i hi, hx' i hi⟩)
      rw [eq_top_iff]
      intro p _
      obtain ⟨q, a, b⟩ := this p.2
      rwa [← Subtype.ext b])
    ι (fun c => w c) (fun c => e _ (m c)) (fun c => (r3 _ _).1)
    (fun c => by rw [hact, hxι]; exact (r3 _ _).2.1)
    (fun c k hk a => by rw [hact, hxι] at a; exact (r3 _ _).2.2 k hk a)
    (by
      intro i q
      obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective q
      have hi : i.1 ≤ n := Nat.le_of_lt_succ i.2
      obtain ⟨t, ⟨a, k, b⟩, u⟩ := hun i hi v.1 v.2
      refine ⟨⟨(i, t), List.mem_toFinset.2 a⟩, ⟨rfl, k, ?_⟩, ?_⟩
      · rw [hact, Subgroup.coe_pow, hx' _ hi]; exact b
      · rintro c ⟨rfl, k, b⟩
        rw [hact, hxι] at b
        exact Subtype.ext (Prod.ext rfl (u c.1.2 ⟨m c, k, b⟩)))
    (fun c => ρ c.1)
  have hp : (R.map ρ).prod = ∏ c : C, ρ c.1 := by
    rw [Finset.prod_coe_sort, List.prod_toFinset _ hnd]
  rw [hp, ← core]
  constructor
  · rintro ⟨θ, hθ⟩
    have mem : ∀ (p : G) (q : G ⧸ V), (p • q).out.1⁻¹ * p.1 * q.out.1 ∈ U := fun p q => by
      rw [← hact]; simp
    let d : G → G ⧸ V → ProfiniteInt₃ := fun p q => θ ⟨_, mem p q⟩
    let c : G → G → ProfiniteInt₃ := fun p v => d p v
    have c1 : ∀ p q v, c (p * q) v = c p (q * v) * c q v := by
      intro p q v
      show d (p * q) v = d p (q • (v : G ⧸ V)) * d q v
      simp only [d]
      rw [← map_mul]
      congr 1
      apply Subtype.ext
      simp only [mul_smul, Subgroup.coe_mul]
      group
    have c2 : ∀ p v u, u ∈ V → c p (v * u) = c p v := fun p v u hu => by
      simp only [c, QuotientGroup.mk_mul_of_mem v hu]
    refine ⟨fun a => d (x' a.1) a.2, fun q => ?_, fun k => ?_⟩
    · obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective q
      exact OrbitGraphClosure.cocycle_prod_eq_one_of_relation c1 hs s0 s1 v
    · refine (OrbitGraphClosure.cocycle_conj_pow_eq_prod c1 c2 _ _ _ (hyV k)).symm.trans ?_
      rw [← hy, ← hθ _ (m k)]
      have o : (((1 : G) : G ⧸ V).out).1 ∈ U := by
        simpa using (hact 1 ((1 : G) : G ⧸ V).out 1).1 (by simp)
      have o' := (hact ⟨(y k.1).1, hUG (y k.1).2⟩ 1 1).2 (by simp)
      have : θ ((⟨_, o⟩ : U)⁻¹ * y k.1 * ⟨_, o⟩) = θ (y k.1) := by
        rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
      rw [← this]
      simp only [c, d]
      congr 1
      apply Subtype.ext
      simp only [o', Subgroup.coe_mul, Subgroup.coe_inv]
  · rintro ⟨r, a1, a2⟩
    obtain ⟨c, c0, c1, c2, c3⟩ := hcoc fun i q =>
      if hq : ∃ v : G, (v.1 : P ⧸ U) = q then r (i.succ, (hq.choose : G)) else 1
    have c4 : ∀ (i : Fin n) v, c (x' i.succ) v = r (i.succ, v) := by
      intro i v
      have ex : ∃ t : G, (t.1 : P ⧸ U) = v.1 := ⟨v, rfl⟩
      rw [show x' i.succ = ⟨x (i + 1), hx _ i.2⟩ from Subtype.ext (hx' _ i.2), c3, dif_pos ex]
      congr 2
      have t := QuotientGroup.eq.1 ex.choose_spec
      exact QuotientGroup.eq.2 t
    have c5 : ∀ (i : Fin (n + 1)) v, c (x' i) v = r (i, v) := by
      intro i
      refine Fin.cases (fun v => ?_) c4 i
      have b := (OrbitGraphClosure.cocycle_prod_eq_one_of_relation c1 hs s0 s1 ((s 1)⁻¹ * v)).trans (a1 ((s 1)⁻¹ * v : G)).symm
      simp only [Fin.prod_univ_succ, c4, MulAction.Quotient.smul_mk, smul_eq_mul] at b
      simpa using mul_right_cancel b
    refine ⟨⟨MonoidHom.mk' (fun u => c ⟨u.1, hUG u.2⟩ 1) fun a b => ?_, ?_⟩, fun k hk => ?_⟩
    · have := c1 ⟨a.1, hUG a.2⟩ ⟨b.1, hUG b.2⟩ 1
      rw [mul_one, ← one_mul (⟨b.1, hUG b.2⟩ : G), c2 _ _ _ b.2, one_mul] at this
      exact this
    · exact (c0 1).comp (continuous_subtype_val.subtype_mk _)
    · let k' : C := ⟨k, List.mem_toFinset.2 hk⟩
      show c ⟨(y k'.1).1, _⟩ 1 = ρ k'.1
      rw [hy, OrbitGraphClosure.cocycle_conj_pow_eq_prod (V := V) c1 c2 _ _ _ (hyV k'), ← a2 k']
      simp only [c5]
      rfl

end FreeProfiniteGroupLemmas
end PadicSections.GrothendieckTeichmullerTheory
end
