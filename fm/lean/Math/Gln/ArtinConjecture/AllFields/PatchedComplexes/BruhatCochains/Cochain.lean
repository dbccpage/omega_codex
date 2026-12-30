import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Euler.KuhnTriangulation
noncomputable section
set_option linter.unusedSectionVars false
open scoped Topology
namespace ArtinAllFields.Cx.BruhatCochains
open ArtinSoluble.Z.K (cob cob_cons cob_map prism)
open Kron.EulerLocalisation Filter
variable {X X' Y R B B' N : Type} [CommRing R] [AddCommGroup B] [AddCommGroup B'] [AddCommGroup N]

theorem ev_cob {l : Filter Y} {c : Y → List X → B} {c' : List X → B} (h : ∀ t, ∀ᶠ y in l, c y t = c' t) (s) :
    ∀ᶠ y in l, cob (c y) s = cob c' s := by
  induction s generalizing c c' with
  | nil => exact .of_forall fun _ => rfl
  | cons x s ih => filter_upwards [h s, ih fun t => h (x :: t)] with y a b; rw [cob_cons, cob_cons, a, b]

theorem ev_prism {l : Filter Y} {c : Y → List X → B} {c' : List X → B} (h : ∀ t, ∀ᶠ y in l, c y t = c' t) (f : X → X) (s) :
    ∀ᶠ y in l, prism id f (c y) s = prism id f c' s := by
  induction s generalizing c c' with
  | nil => exact .of_forall fun _ => rfl
  | cons x s ih => filter_upwards [h (x :: f x :: s.map f), ih fun t => h (x :: t)] with y a b; exact congrArg₂ (· - ·) a b

theorem pull_prism {k : X' → X} {f : X → X} (f' : X' → X') (h : ∀ x, f (k x) = k (f' x)) (c : List X → B) :
    pull k (prism id f c) = prism id f' (pull k c) := by
  ext s
  show prism id f c (s.map k) = prism id f' (fun t => c (t.map k)) s
  induction s generalizing c <;> simp [prism, Function.comp_def, *]

theorem comp_prism (φ : B →+ B') (f : X → X) (c : List X → B) : prism id f (φ ∘ c) = φ ∘ prism id f c := by
  ext s
  induction s generalizing c with
  | nil => exact (map_zero φ).symm
  | cons x s ih => exact (congrArg (_ - ·) (ih fun t => c (x :: t))).trans (map_sub φ _ _).symm

theorem prism_smul (r : R) (f : X → X) (c : List X → R) : prism id f (r • c) = r • prism id f c := comp_prism (.mulLeft r) f c
theorem comp_D (φ : B →+ B') (c : List X → B) : D (φ ∘ c) = φ ∘ D c := by ext s; rw [Function.comp_apply, D_apply c, ArtinSoluble.Z.K.map_cob]; rfl
theorem D_smul (r : R) (c : List X → R) : D (r • c) = r • D c := comp_D (.mulLeft r) c
theorem D_D (c : List X → B) : D (D c) = 0 := funext fun _ => ArtinSoluble.Z.K.cob_cob
theorem pull_smul (r : R) (k : X' → X) (c : List X → R) : pull k (r • c) = r • pull k c := rfl
theorem pull_pull (k : X' → X) (l : Y → X') (c : List X → B) : pull l (pull k c) = pull (fun y => k (l y)) c := by
  ext; simp [pull_apply, Function.comp_def]

theorem comp_ω [AddAction N X] (φ : B →+ B') (v : X) (ts : List N) (c : List X → B) : φ (ω v ts c) = ω v ts (φ ∘ c) := by
  induction ts generalizing c with
  | nil => rfl
  | cons t ts ih => rw [ω_cons, ih, ω_cons]; exact congrArg _ (comp_prism φ _ c).symm

theorem ω_eq_zero [AddAction N X] {U : Set X} {v : X} (hv : v ∈ U) {ts : List N} (st : ∀ t ∈ ts, ∀ x ∈ U, t +ᵥ x ∈ U) {c : List X → R}
    (h : pull (Subtype.val : U → X) c = 0) : ω v ts c = 0 := by
  induction ts generalizing c with
  | nil => exact congrFun h [⟨v, hv⟩]
  | cons t ts ih =>
    rw [List.forall_mem_cons] at st
    refine ih st.2 ((pull_prism (k := Subtype.val) (f := (t +ᵥ ·)) (fun x : U => ⟨_, st.1 x x.2⟩) (fun _ => rfl) c).trans ?_)
    rw [h, ← zero_smul R 0, prism_smul]; simp

variable [TopologicalSpace X] [TopologicalSpace X']

variable (X R) in
def LocallyConstantCochains : Submodule R (List X → R) where
  carrier := {c | ∀ (Y : Type) [TopologicalSpace Y] (y₀ : Y) (s : List C(Y, X)), ∀ᶠ y in 𝓝 y₀, c (s.map (· y)) = c (s.map (· y₀))}
  zero_mem' _ _ _ _ := .of_forall fun _ => rfl
  add_mem' a b Y _ y s := ((a Y y s).and (b Y y s)).mono fun _ h => congrArg₂ (· + ·) h.1 h.2
  smul_mem' r _ a Y _ y s := (a Y y s).mono fun _ h => congrArg (r * ·) h

theorem LocallyConstantCochains.pull {c} (h : c ∈ LocallyConstantCochains X R) {k : X' → X} (hk : Continuous k) : pull k c ∈ LocallyConstantCochains X' R := fun Y _ y s => by
  simpa [pull_apply, Function.comp_def] using h Y y (s.map (ContinuousMap.comp ⟨k, hk⟩))

theorem LocallyConstantCochains.D {c} (h : c ∈ LocallyConstantCochains X R) : D c ∈ LocallyConstantCochains X R := fun Y _ y s => by
  simp only [D_apply, cob_map]; exact ev_cob (h Y y) s

theorem LocallyConstantCochains.prism {c} (h : c ∈ LocallyConstantCochains X R) {k : X → X} (hk : Continuous k) : prism id k c ∈ LocallyConstantCochains X R := fun Y _ y₀ s => by
  have e := fun y => congrFun (pull_prism (k := fun g : C(Y, X) => g y) (f := k) (ContinuousMap.comp ⟨k, hk⟩) (fun _ => rfl) c) s
  exact (ev_prism (h Y y₀) (ContinuousMap.comp ⟨k, hk⟩) s).mono fun y k => (e y).trans (k.trans (e y₀).symm)

section
open Finset
variable {n : ℕ} (a : Fin n → R)

def kos (J : Finset (Fin n)) (k : Fin n) : R := (-1) ^ (J.filter (· < k)).card * a k

theorem kos_insert {J : Finset (Fin n)} {l} (h : l ∉ J) (k) : kos a (insert l J) k = if l < k then -kos a J k else kos a J k := by
  unfold kos
  rw [filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (by simp [h])]; ring
  · rfl

theorem kos_kos (u : Finset (Fin n) → R) (J : Finset (Fin n)) :
    ∑ k ∈ Jᶜ, kos a J k * ∑ l ∈ (insert k J)ᶜ, kos a (insert k J) l * u (insert l (insert k J)) = 0 := by
  let g := fun k l => if k < l then kos a J k * kos a J l * u (insert l (insert k J)) else 0
  have : ∑ k ∈ Jᶜ, ∑ l ∈ Jᶜ, (g l k - g k l) = 0 := by simp only [sum_sub_distrib]; rw [sum_comm, sub_self]
  refine (sum_congr rfl fun k hk => ?_).trans this
  rw [compl_insert, mul_sum, ← sum_erase (f := fun l => g l k - g k l) _ (sub_self (g k k))]
  refine sum_congr rfl fun l hl => ?_
  rw [kos_insert a (mem_compl.1 hk)]
  rcases (ne_of_mem_erase hl).lt_or_gt with h | h <;> simp only [g, h, h.not_gt, if_true, if_false, insert_comm k l] <;> ring

theorem exists_koszul [AddAction N X] (t : Fin n → N) {G : Submodule R (List X → R)} (hG : ∀ c ∈ G, ∀ k, ι (t k) c ∈ G ∧ T (t k) c - c = a k • c)
    {z} (hz : z ∈ G) (cl : D z = 0) (S : Finset (Fin n)) : ∃ (e : Finset (Fin n) → List X → R) (l : List (Fin n)), (∀ J, e J ∈ G) ∧ e S = z ∧
      (∀ J ⊆ S, D (e J) = ∑ k ∈ S \ J, kos a J k • e (insert k J)) ∧ l = S.val ∧ ∀ v us, ω v us (e ∅) = ω v (l.map t ++ us) z := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => z, [], fun _ => hz, rfl, by simp [cl], rfl, fun _ _ => rfl⟩
  | insert m S lt ih =>
    obtain ⟨e, l, mem, top, rel, hl, val⟩ := ih
    have nS : m ∉ S := fun h => (lt m h).false
    refine ⟨fun J => if m ∈ J then e (J.erase m) else (-1 : R) ^ J.card • ι (t m) (e J), l ++ [m], fun J => ?_, by simp [nS, top], fun J sub => ?_,
      ?_, fun v us => by simpa [ω_cons] using val v (t m :: us)⟩
    · dsimp only; split_ifs
      exacts [mem _, G.smul_mem _ (hG _ (mem _) m).1]
    · dsimp only
      by_cases h : m ∈ J
      · rw [if_pos h, rel _ (subset_insert_iff.1 sub)]
        refine sum_congr (by ext; simp; grind) fun k hk => ?_
        have := lt k (by simp at hk; grind)
        rw [if_pos (mem_insert_of_mem h), erase_insert_of_ne this.ne]
        congr 1
        conv_rhs => rw [← insert_erase h, kos_insert a (notMem_erase _ _), if_neg this.not_gt]
      · rw [subset_insert_iff_of_notMem h] at sub
        rw [if_neg h, D_smul, D_ι, (hG _ (mem J) m).2, rel J sub, insert_sdiff_of_notMem _ h, sum_insert (by simp [nS]), smul_sub, sub_eq_add_neg]
        congr 1
        · rw [if_pos (mem_insert_self _ _), erase_insert h, kos, filter_true_of_mem fun k hk => lt k (sub hk), mul_smul]
        rw [map_sum, smul_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun k hk => ?_
        rw [Finset.mem_sdiff] at hk
        rw [if_neg (by simp [h, (lt k hk.1).ne']), card_insert_of_notMem hk.2,
          show ι (t m) (kos a J k • e (insert k J)) = kos a J k • ι (t m) (e (insert k J)) from prism_smul _ _ _]
        module
    · rw [insert_val_of_notMem nS, ← hl]; exact Multiset.coe_eq_coe.2 (List.perm_append_singleton _ _)
end

variable {F : Type} [NormedField F]

def affineMul (γ g : F × Fˣ) : F × Fˣ := (γ.1 + γ.2 * g.1, γ.2 * g.2)

def tor (a : Fˣ) : F × Fˣ := (0, a)

def dil (a : Fˣ) (g : F × Fˣ) : F × Fˣ := (g.1, g.2 * a⁻¹)

theorem dil_amul_comm (a : Fˣ) (γ g) : dil a (affineMul γ g) = affineMul γ (dil a g) := Prod.ext rfl (mul_assoc _ _ _)
theorem continuous_dil (a : Fˣ) : Continuous (dil a) := by unfold dil; fun_prop

variable {θ : Fˣ → R} {z : List (F × Fˣ) → R} {π : Fˣ}

theorem eventually_pull_dilation_eq_zero (hπ : ‖(π : F)‖ < 1) (sm : z ∈ LocallyConstantCochains _ R) (eqv : ∀ γ, pull (affineMul γ) z = θ γ.2 • z) (van : pull tor z = 0) [TopologicalSpace Y] (y₀ : Y)
    (s : List C(Y, F × Fˣ)) : ∃ m, ∀ᶠ y in 𝓝 y₀, ∀ n ≥ m, pull (dil (π ^ n)) z (s.map (· y)) = 0 := by
  have := sm (F × Y) (0, y₀) (s.map fun g => ⟨fun x => (x.1 * (g x.2).1, (g x.2).2), by fun_prop⟩)
  rw [nhds_prod_eq] at this
  obtain ⟨P, hP, Q, hQ, h⟩ := eventually_prod_iff.1 this
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hπ).eventually hP)
  refine ⟨m, hQ.mono fun y hy n hn => ?_⟩
  have h1 := h (hm n hn) hy
  have h2 := congrFun van (s.map fun g => (g y₀).2)
  have h3 := congrFun (eqv (tor (π ^ n)⁻¹)) (s.map fun g => ((π : F) ^ n * (g y).1, (g y).2))
  simp only [pull_apply, List.map_map, Function.comp_def, ContinuousMap.coe_mk, zero_mul, tor, Pi.zero_apply, Pi.smul_apply] at h1 h2 h3 ⊢
  rw [h1, h2, smul_zero] at h3
  exact (congrArg z (List.map_congr_left fun g _ => Prod.ext (by simp [dil, affineMul]) (mul_comm _ _))).trans h3

theorem exists_primitive (hπ : ‖(π : F)‖ < 1) (sm : z ∈ LocallyConstantCochains _ R) (eqv : ∀ γ, pull (affineMul γ) z = θ γ.2 • z) (van : pull tor z = 0) (cl : D z = 0) :
    ∃ b ∈ LocallyConstantCochains (F × Fˣ) R, (∀ γ, pull (affineMul γ) b = θ γ.2 • b) ∧ D b = -z := by
  have p0 : ∀ {X : Type} (f : X → X), prism id f (0 : List X → R) = 0 := fun f => by simpa using prism_smul (0 : R) f 0
  obtain ⟨u, auxiliary_property₂, equ, vau, Du⟩ : ∃ u ∈ LocallyConstantCochains (F × Fˣ) R, (∀ γ, pull (affineMul γ) u = θ γ.2 • u) ∧ pull tor u = 0 ∧ D u = pull (dil π) z - z :=
    ⟨_, LocallyConstantCochains.prism sm (continuous_dil π), fun γ => by rw [pull_prism _ (dil_amul_comm π γ), eqv, prism_smul],
      by rw [pull_prism (k := tor) (f := dil π) (· * π⁻¹) fun _ => rfl, van, p0],
      funext fun s => by rw [D_apply, ArtinSoluble.Z.K.cob_prism, show cob z = 0 from cl, p0]; simp [pull_apply]⟩
  let P := fun m => ∑ n ∈ Finset.range m, pull (dil (π ^ n)) u
  obtain ⟨b, hb⟩ : ∃ b : List (F × Fˣ) → R, ∀ m s, (∀ n ≥ m, pull (dil (π ^ n)) u s = 0) → P m s = b s :=
    ⟨fun s => ∑ᶠ n : ℕ, pull (dil (π ^ n)) u s, fun m s h => (Finset.sum_apply _ _ _).trans
      (finsum_eq_sum_of_support_subset _ fun n hn => Finset.mem_range.2 (not_le.1 (mt (h n) hn))).symm⟩
  have pt : ∀ z ∈ LocallyConstantCochains (F × Fˣ) R, (∀ γ, pull (affineMul γ) z = θ γ.2 • z) → pull tor z = 0 → ∀ s, ∀ᶠ n : ℕ in atTop, pull (dil (π ^ n)) z s = 0 :=
    fun z a b c s => eventually_atTop.2 <| (eventually_pull_dilation_eq_zero hπ a b c () (s.map (.const _))).imp fun m h => by
      simpa [Function.comp_def] using h.self_of_nhds
  have lim : ∀ s, ∀ᶠ m in atTop, P m s = b s := fun s => (eventually_forall_ge_atTop.2 (pt u auxiliary_property₂ equ vau s)).mono (hb · s)
  refine ⟨b, fun Y _ y₀ s => ?_, fun γ => funext fun s => ?_, funext fun s => ?_⟩
  · obtain ⟨m, h⟩ := eventually_pull_dilation_eq_zero hπ auxiliary_property₂ equ vau y₀ s
    filter_upwards [h, (sum_mem fun n _ => LocallyConstantCochains.pull auxiliary_property₂ (continuous_dil _) : P m ∈ LocallyConstantCochains _ R) Y y₀ s] with y h1 h2
    exact (hb m _ h1).symm.trans (h2.trans (hb m _ h.self_of_nhds))
  · obtain ⟨m, h1, h2⟩ := ((lim s).and (lim (s.map (affineMul γ)))).exists
    rw [pull_apply, Pi.smul_apply, ← h1, ← h2]
    refine congrFun (?_ : pull (affineMul γ) (P m) = θ γ.2 • P m) s
    simp only [P, map_sum, Finset.smul_sum, ← pull_smul, ← equ, pull_pull, dil_amul_comm]
  · obtain ⟨m, h1, h2⟩ := ((ev_cob lim s).and (pt z sm eqv van s)).exists
    have : D (P m) = pull (dil (π ^ m)) z - pull (dil (π ^ 0)) z := by
      rw [← Finset.sum_range_sub fun n => pull (dil (π ^ n)) z]
      have : ∀ (n : ℕ) g, dil π (dil (π ^ n) g) = dil (π ^ (n + 1)) g := fun n g => by simp [dil, pow_succ', mul_assoc]
      simp only [P, map_sum, D_pull, Du, map_sub, pull_pull, this]
    rw [D_apply, ← h1, ← D_apply, this, Pi.sub_apply, h2]
    unfold dil; simp [pull_apply]
end ArtinAllFields.Cx.BruhatCochains
