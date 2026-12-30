import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Kron.EulerLocalisation
open ArtinSoluble.Z.K
variable {N V V' B : Type} [AddCommGroup N] [AddAction N V] [AddCommGroup B]

scoped instance (priority := high) coMod : Module ℤ (List V → B) := Pi.Function.module _ _ _

def pull (g : V' → V) : (List V → B) →ₗ[ℤ] List V' → B := LinearMap.funLeft ℤ B (List.map g)
def cone (v : V) : Module.End ℤ (List V → B) := LinearMap.funLeft ℤ B (v :: ·)
def D : Module.End ℤ (List V → B) := cobHom.toIntLinearMap
def T (t : N) : Module.End ℤ (List V → B) := pull (t +ᵥ ·)
def ι (t : N) : Module.End ℤ (List V → B) :=
  (AddMonoidHom.ofMapSub (prism id (t +ᵥ ·)) fun _ _ => funext fun s => prism_sub _ _ s).toIntLinearMap

variable (a b : N) (c : List V → B) (v : V)

theorem pull_apply (g : V' → V) (s) : pull g c s = c (s.map g) := rfl
theorem T_apply (s) : T a c s = c (s.map (a +ᵥ ·)) := rfl
theorem D_apply (s) : D c s = cob c s := rfl
theorem ι_apply (s) : ι a c s = prism id (a +ᵥ ·) c s := rfl
theorem cone_apply (s) : cone v c s = c (v :: s) := rfl

@[simp] theorem T_zero : T (0 : N) c = c := by ext; simp [T_apply]
theorem T_add : T (a + b) c = T b (T a c) := by ext; simp [T_apply, add_vadd, Function.comp_def]
theorem T_comm : T a (T b c) = T b (T a c) := by rw [← T_add, add_comm, T_add]
theorem D_pull (g : V' → V) : D (pull g c) = pull g (D c) := funext fun s => (cob_map g c s).symm
theorem D_T : D (T a c) = T a (D c) := D_pull c _
theorem cone_D : cone v (D c) = c - D (cone v c) := rfl
theorem D_ι : D (ι a c) = T a c - c - ι a (D c) := funext fun s => (cob_prism id (a +ᵥ ·) c s).trans (by rw [List.map_id]; rfl)
theorem cone_ι : cone v (ι a c) = T a (cone (a +ᵥ v) (cone v c)) - ι a (cone v c) := rfl
theorem cone_T : cone v (T a c) = T a (cone (a +ᵥ v) c) := rfl

theorem prism_map {f f' e e' : V' → V} {k : V' → V'} {g : V → V} (h : ∀ x, f (k x) = g (e x)) (h' : ∀ x, f' (k x) = g (e' x)) (s) :
    prism f f' c (List.map k s) = prism e e' (fun t => c (t.map g)) s := by
  induction s generalizing c <;> simp [prism, Function.comp_def, *]

theorem pull_ι {g : V → V} {a b : N} (h : ∀ v, g (b +ᵥ v) = a +ᵥ g v) (c : List V → B) : pull g (ι a c) = ι b (pull g c) :=
  funext fun s => prism_map (f := id) (e := id) (f' := (a +ᵥ ·)) (k := g) (g := g) c (fun _ => rfl) (fun v => (h v).symm) s

theorem pull_T {g : V → V} {a b : N} (h : ∀ v, g (b +ᵥ v) = a +ᵥ g v) (c : List V → B) : pull g (T a c) = T b (pull g c) := by
  ext; simp [T_apply, pull_apply, Function.comp_def, h]

theorem T_ι : T a (ι b c) = ι b (T a c) := pull_ι (fun _ => vadd_comm _ _ _) c

theorem ι_self : ι a (ι a c) = 0 := by
  ext s
  induction s generalizing c with
  | nil => rfl
  | cons v s ih =>
    rw [← cone_apply (ι a _)]
    simp [cone_ι, cone_T, T_ι, ih]

theorem ι_anti : ι a (ι b c) = -ι b (ι a c) := by
  ext s
  induction s generalizing c with
  | nil => exact neg_zero.symm
  | cons v s ih =>
    rw [Pi.neg_apply, ← cone_apply (ι a _), ← cone_apply (ι b _)]
    simp only [cone_ι, cone_T, T_ι, map_sub, Pi.sub_apply, ih, Pi.neg_apply, T_comm a b, vadd_comm a b]
    abel

def ω (v : V) : List N → (List V → B) →ₗ[ℤ] B
  | [] => LinearMap.proj [v]
  | t :: ts => ω v ts ∘ₗ ι t

theorem ω_nil : ω v ([] : List N) c = c [v] := rfl
theorem ω_cons (ts) : ω v (a :: ts) c = ω v ts (ι a c) := rfl

theorem ω_perm {ts us : List N} (h : ts.Perm us) (H : AddSubgroup B) : ω v ts c ∈ H ↔ ω v us c ∈ H := by
  induction h generalizing c with
  | nil => rfl
  | cons x _ ih => exact ih _
  | swap x y l => simp only [ω_cons, ι_anti x y, map_neg, neg_mem_iff]
  | trans _ _ h h' => exact (h c).trans (h' c)

theorem omega_iota_eq_zero_of_mem {a : N} {ts : List N} (h : a ∈ ts) : ω v ts (ι a c) = 0 := by
  classical
  exact (ω_perm (ι a c) v (List.perm_cons_erase h) ⊥).2 (by simp [ω_cons, ι_self])

variable (V B) in
def Z (L : AddSubgroup N) : Submodule ℤ (List V → B) where
  carrier := {c | D c = 0 ∧ ∀ l ∈ L, T l c = c}
  add_mem' h k := ⟨by rw [map_add, h.1, k.1, add_zero], fun l hl => by rw [map_add, h.2 l hl, k.2 l hl]⟩
  zero_mem' := ⟨map_zero _, fun _ _ => map_zero _⟩
  smul_mem' _ _ h := ⟨by rw [map_smul, h.1, smul_zero], fun l hl => by rw [map_smul, h.2 l hl]⟩

variable {L : AddSubgroup N} {a b c} {ts : List N}

theorem T_congr (hc : c ∈ Z V B L) (h : a - b ∈ L) : T a c = T b c := by rw [← sub_add_cancel a b, T_add, hc.2 _ h]

theorem T_mem (hc : c ∈ Z V B L) (a : N) : T a c ∈ Z V B L := ⟨by rw [D_T, hc.1, map_zero], fun l hl => by rw [T_comm, hc.2 l hl]⟩

theorem ι_mem (hc : c ∈ Z V B L) (h : a ∈ L) : ι a c ∈ Z V B L :=
  ⟨by simp [D_ι, hc.1, hc.2 a h], fun l hl => by rw [T_ι, hc.2 l hl]⟩

theorem ι_sub_mem (hc : c ∈ Z V B L) (h : a - b ∈ L) : ι a c - ι b c ∈ Z V B L :=
  ⟨by simp [D_ι, hc.1, T_congr hc h], fun l hl => by simp [T_ι, hc.2 l hl]⟩

theorem ω_base (hc : c ∈ Z V B L) (h : ∀ t ∈ ts, t ∈ L) (w : V) : ω v ts c = ω w ts c := by
  induction ts generalizing c with
  | nil => simpa [ω_nil, D_apply, cob_cons, sub_eq_zero] using congrFun hc.1 [w, v]
  | cons t ts ih => rw [List.forall_mem_cons] at h; exact ih (ι_mem hc h.1) h.2

theorem ω_T' : ω v ts (T a c) = ω (a +ᵥ v) ts c := by
  induction ts generalizing c with
  | nil => rfl
  | cons t ts ih => rw [ω_cons, ← T_ι, ih, ω_cons]

theorem ω_T (hc : c ∈ Z V B L) (h : ∀ t ∈ ts, t ∈ L) (a : N) : ω v ts (T a c) = ω v ts c := by rw [ω_T', ω_base _ hc h v]

theorem ω_add (hc : c ∈ Z V B L) (h : ∀ t ∈ ts, t ∈ L) (a b : N) : ω v ts (ι (a + b) c) = ω v ts (ι a c) + ω v ts (ι b (T a c)) := by
  induction ts generalizing c with
  | nil =>
    have := congrFun hc.1 [v, a +ᵥ v, a +ᵥ b +ᵥ v]
    simp only [D_apply, cob_cons, cob_nil, sub_zero, Pi.zero_apply, sub_eq_zero] at this
    simp [ω_nil, ι_apply, T_apply, prism, add_vadd, this]
  | cons t ts ih =>
    rw [List.forall_mem_cons] at h
    rw [ω_cons, ω_cons, ω_cons, ι_anti t, ι_anti t, ι_anti t, map_neg, map_neg, map_neg, ih (ι_mem hc h.1) h.2, T_ι, neg_add]

theorem ω_zero (hc : c ∈ Z V B L) (h : ∀ t ∈ ts, t ∈ L) : ω v ts (ι (0 : N) c) = 0 := by simpa using ω_add v hc h 0 0

theorem ω_sub (hc : c ∈ Z V B L) (h : ∀ t ∈ ts, t ∈ L) (k : a - b ∈ L) : ω v ts (ι (a - b) c) = ω v ts (ι a c) - ω v ts (ι b c) := by
  have := ω_add v hc h (a - b) b
  rw [sub_add_cancel, hc.2 _ k] at this
  rw [this, add_sub_cancel_right]

theorem ω_transfer (hc : c ∈ Z V B L) (h : ∀ t ∈ ts, t ∈ L) (a : N) (m : ℕ) :
    ω v ts (ι (m • a) c) = ω v ts (ι a (∑ j ∈ Finset.range m, T (j • a) c)) := by
  induction m with
  | zero => simp [ω_zero v hc h]
  | succ m ih => rw [succ_nsmul, ω_add v hc h, ih, Finset.sum_range_succ, map_add, map_add]

def edge (hc : c ∈ Z V B L) (h : ∀ t ∈ ts, t ∈ L) : L →+ B :=
  .mk' (fun a => ω v ts (ι a.1 c)) fun a b => (ω_add v hc h a b).trans (by rw [hc.2 _ a.2])

theorem ω_zsmul (hc : c ∈ Z V B L) (h : ∀ t ∈ ts, t ∈ L) (ha : a ∈ L) (m : ℤ) : ω v ts (ι (m • a) c) = m • ω v ts (ι a c) :=
  map_zsmul (edge v hc h) m ⟨a, ha⟩

theorem exists_edges (hc : c ∈ Z V B L) (h : ∀ t ∈ ts, t ∈ L) (H : AddSubgroup B) :
    ∃ G : AddSubgroup N, ∀ a, a ∈ G ↔ a ∈ L ∧ ω v ts (ι a c) ∈ H :=
  ⟨(H.comap (edge v hc h)).map L.subtype, fun a => ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩, fun k => ⟨⟨a, k.1⟩, k.2, rfl⟩⟩⟩

def Spans (p : ℕ) (L : AddSubgroup N) (us : List N) : Prop :=
  (∀ u ∈ us, u ∈ L) ∧ ∀ G : AddSubgroup N, (∀ u ∈ us, u ∈ G) → (∀ l ∈ L, p • l ∈ G) → L ≤ G

theorem Spans.ω_mem {p : ℕ} {us : List N} (sp : Spans p L us) (hB : ∀ b : B, p • b = 0) (hc : c ∈ Z V B L) (h : ∀ t ∈ ts, t ∈ L)
    (len : ts.length = us.length) {H : AddSubgroup B} (hH : ω v us c ∈ H) : ω v ts c ∈ H := by
  have key : ∀ ws ⊆ us, ws.length = ts.length → ω v ws c ∈ H := fun ws sub e => by
    by_cases nd : ws.Nodup
    · exact (ω_perm c v ((nd.subperm sub).perm_of_length_le (by omega)) H).2 hH
    clear sub e hH hc
    induction ws generalizing c with
    | nil => simp at nd
    | cons w ws ih =>
      by_cases m : w ∈ ws
      · rw [ω_cons, omega_iota_eq_zero_of_mem c v m]; exact zero_mem _
      · exact ih fun k => nd (k.cons m)
  clear len hH
  induction ts generalizing c with
  | nil => exact key [] (by simp) rfl
  | cons t ts ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨G, hG⟩ := exists_edges v hc h.2 H
    refine ((hG t).1 (sp.2 G (fun u hu => (hG u).2 ⟨sp.1 u hu, ?_⟩) (fun l hl => (hG _).2 ⟨nsmul_mem hl p, ?_⟩) h.1)).2
    · exact ih (ι_mem hc (sp.1 u hu)) h.2 fun ws sub e => key (u :: ws) (List.cons_subset.2 ⟨hu, sub⟩) (by simp [e])
    · rw [← natCast_zsmul, ω_zsmul v hc h.2 hl, natCast_zsmul, hB]; exact zero_mem _

structure Rep (L : AddSubgroup N) (A : Module.End ℤ (List V → B)) (k : ℕ) (us : List N) : Prop where
  mem : ∀ u ∈ us, u ∈ L
  maps : ∀ c ∈ Z V B L, A c ∈ Z V B L
  val : ∀ c ∈ Z V B L, ∀ v (ts : List N), (∀ t ∈ ts, t ∈ L) → ω v ts (A c) = k • ω v (us ++ ts) c

variable {A A' : Module.End ℤ (List V → B)} {k k' : ℕ} {us us' : List N}

theorem Rep.one : Rep L (1 : Module.End ℤ (List V → B)) 1 [] := ⟨by simp, fun _ h => h, by simp⟩

theorem Rep.mul (h : Rep L A k us) (h' : Rep L A' k' us') : Rep L (A * A') (k * k') (us' ++ us) :=
  ⟨List.forall_mem_append.2 ⟨h'.mem, h.mem⟩, fun c hc => h.maps _ (h'.maps c hc), fun c hc v ts ht => by
    rw [Module.End.mul_apply, h.val _ (h'.maps c hc) v ts ht, h'.val c hc v _ (List.forall_mem_append.2 ⟨h.mem, ht⟩), mul_smul,
      List.append_assoc]⟩

theorem Rep.nsmul (h : Rep L A k us) (m : ℕ) : Rep L (m • A) (m * k) us :=
  ⟨h.mem, fun c hc => nsmul_mem (h.maps c hc) m, fun c hc v ts ht => by
    rw [LinearMap.smul_apply, map_nsmul, h.val c hc v ts ht, mul_smul]⟩

theorem Rep.sub (h : a - b ∈ L) : Rep L (ι a - ι b : Module.End ℤ (List V → B)) 1 [a - b] :=
  ⟨by simpa, fun _ hc => ι_sub_mem hc h, fun c hc v ts ht => by simp [ω_cons, ω_sub v hc ht h]⟩

def theta (t : ℕ → N) (r : ℕ) : Module.End ℤ (List V → B) :=
  ∑ i ∈ Finset.range (2 * r), ι (t i) * ι (t (i + 1)) + ι (t (2 * r)) * ι (t 0)

theorem theta_comm (t : ℕ → N) (r : ℕ) (a : N) : Commute (theta t r : Module.End ℤ (List V → B)) (ι a) := by
  have : ∀ x y : N, Commute (ι x * ι y : Module.End ℤ (List V → B)) (ι a) := fun x y => LinearMap.ext fun c => by
    simp [ι_anti y a, ι_anti x a]
  exact .add_left (.sum_left _ _ _ fun _ _ => this _ _) (this _ _)

theorem add_pow_of_sq {R : Type} [Ring R] {s w : R} (h : Commute s w) (z : w * w = 0) (n : ℕ) :
    (s + w) ^ (n + 1) = s ^ (n + 1) + (n + 1) • (s ^ n * w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, smul_mul_assoc, mul_assoc, mul_add w, z, add_zero, ← h.eq, ← mul_assoc, mul_add, ← pow_succ, ← pow_succ,
      succ_nsmul' _ (n + 1), add_assoc]

variable (V B) in
theorem theta_pow_pfaffian {t : ℕ → N} (h : ∀ i j, t i - t j ∈ L) (r : ℕ) : (theta t r : Module.End ℤ (List V → B)) ^ (r + 1) = 0 ∧
    (∀ c ∈ Z V B L, theta t r c ∈ Z V B L) ∧ ∃ us : List N, us.length = 2 * r ∧
      Rep L ((theta t r : Module.End ℤ (List V → B)) ^ r) r.factorial us ∧
      ∀ G : AddSubgroup N, (∀ u ∈ us, u ∈ G) → ∀ i ≤ 2 * r, t i - t 0 ∈ G := by
  induction r with
  | zero =>
    have : (theta t 0 : Module.End ℤ (List V → B)) = 0 := LinearMap.ext fun c => by simp [theta, ι_self]
    exact ⟨by simp [this], by simp [this], [], rfl, Rep.one, by simp⟩
  | succ r ih =>
    obtain ⟨nil, maps, us, len, rep, gen⟩ := ih
    have rw := (Rep.sub (V := V) (B := B) (h (2 * r) (2 * r + 1 + 1))).mul (Rep.sub (h (2 * r + 1) 0))
    have sq : ∀ a b x y : N, ((ι a - ι b) * (ι x - ι y) * ((ι a - ι b) * (ι x - ι y)) : Module.End ℤ (List V → B)) = 0 :=
      fun a b x y => LinearMap.ext fun c => by
        simp only [Module.End.mul_apply, LinearMap.sub_apply, map_sub, map_neg, ι_anti x a, ι_anti x b, ι_anti y a, ι_anti y b,
          ι_anti b a, ι_self, map_zero, LinearMap.zero_apply]
        abel
    have e : (theta t (r + 1) : Module.End ℤ (List V → B)) =
        theta t r + (ι (t (2 * r)) - ι (t (2 * r + 1 + 1))) * (ι (t (2 * r + 1)) - ι (t 0)) := LinearMap.ext fun c => by
      rw [theta, show 2 * (r + 1) = 2 * r + 1 + 1 by ring]
      simp only [theta, Finset.sum_range_succ, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, map_sub,
        ι_anti (t (2 * r + 1 + 1)) (t (2 * r + 1))]
      abel
    have cm := theta_comm (V := V) (B := B) t r
    have pw := add_pow_of_sq (((cm _).sub_right (cm _)).mul_right ((cm _).sub_right (cm _)))
      (sq (t (2 * r)) (t (2 * r + 1 + 1)) (t (2 * r + 1)) (t 0))
    rw [e, pw, pw, pow_succ, nil, zero_add]
    refine ⟨by simp, fun c hc => add_mem (maps c hc) (rw.maps c hc), _, by simp [len]; ring, (rep.mul rw).nsmul (r + 1) |>
      fun k => (show (r + 1) * (r.factorial * (1 * 1)) = (r + 1).factorial by simp [Nat.factorial_succ]) ▸ k, fun G hG i hi => ?_⟩
    simp only [List.cons_append, List.nil_append, List.forall_mem_cons] at hG
    obtain hi | rfl | rfl : i ≤ 2 * r ∨ i = 2 * r + 1 ∨ i = 2 * r + 1 + 1 := by omega
    · exact gen G hG.2.2 i hi
    · exact hG.1
    · simpa using sub_mem (gen G hG.2.2 _ le_rfl) hG.2.1
end ArtinAllFields.Kron.EulerLocalisation
