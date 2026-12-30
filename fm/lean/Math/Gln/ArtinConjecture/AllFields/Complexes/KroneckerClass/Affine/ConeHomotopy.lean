import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
namespace ArtinAllFields.Kron.AffineCocycles
open ArtinSoluble.Z.K (cob cob_cons cob_nil cob_add cob_sub cob_mul cob_neg cob_map cob_cob cob_congr cob_apply map_cob cob_zero)
variable {V V' A M M' : Type} [CommRing A] [AddCommGroup M] [AddCommGroup M']

variable (V A) in
abbrev CochainFunctional := (List V → A) →ₗ[A] A

def ev (s : List V) : CochainFunctional V A := .proj s
@[simp] theorem ev_apply (s : List V) (c : List V → A) : ev s c = c s := rfl
def cone (v : V) (z : CochainFunctional V A) : CochainFunctional V A := z ∘ₗ LinearMap.funLeft A A (v :: ·)
@[simp] theorem cone_apply (v : V) (z : CochainFunctional V A) (c) : cone v z c = z fun t => c (v :: t) := rfl
def bind (z : CochainFunctional V A) (f : List V → CochainFunctional V' A) : CochainFunctional V' A := z ∘ₗ .pi f
@[simp] theorem bind_apply (z : CochainFunctional V A) (f : List V → CochainFunctional V' A) (c) : bind z f c = z fun t => f t c := rfl

section
variable {I : Type} (z : (I → A) →ₗ[A] A) (c c' : I → A) (a : A)
@[simp] theorem l_zero : z (fun _ => 0) = 0 := z.map_zero
theorem l_add : z (fun t => c t + c' t) = z c + z c' := z.map_add c c'
theorem l_sub : z (fun t => c t - c' t) = z c - z c' := z.map_sub c c'
theorem l_mul : z (fun t => a * c t) = a * z c := z.map_smul a c
theorem l_cob (f : List V → I → A) (s) : z (fun i => cob (f · i) s) = cob (fun t => z (f t)) s := by
  simp only [← cob_apply, ← map_cob]
theorem cob_app (f : List V → (I → A) →ₗ[A] A) (s) : cob f s c = cob (f · c) s := map_cob (LinearMap.applyₗ (R := A) (M₂ := A) c) f s
end

theorem cob_sign (c : List V → A) (s) : cob (fun t => (-1) ^ t.length * c t) s = -(-1) ^ s.length * cob c s := by
  rw [← cob_mul]; exact cob_congr fun t _ e => by rw [← e]; ring

@[elab_as_elim] theorem face_ind {Q : List V → Prop} (s) (nil : Q [])
    (cons : ∀ a s, (∀ t, t.length + 1 = (a :: s).length → Q t) → Q (a :: s)) : Q s :=
  match s with
  | [] => nil
  | a :: s => cons a s fun t _ => face_ind t nil cons
termination_by s.length
decreasing_by omega

section
variable (x : V → V') (D : List V → CochainFunctional V' A)
def htp : List V → CochainFunctional V' A
  | [] => 0
  | a :: s => cone (x a) (ev ((a :: s).map x) - D (a :: s) - cob (fun t => if t.length < (a :: s).length then htp t else 0) (a :: s))
termination_by s => s.length
decreasing_by assumption

@[simp] theorem cone_homotopy_nil : htp x D [] = 0 := by rw [htp]
theorem cone_homotopy_cons {a t s} (e : a :: t = s) (c) :
    htp x D s c = c (x a :: s.map x) - D s (fun r => c (x a :: r)) - cob (htp x D · fun r => c (x a :: r)) s := by
  subst e
  rw [htp, cob_congr (c' := htp x D) fun t _ e => if_pos (by omega)]; simp [cob_app]

theorem cone_homotopy_cob (h0 : ∀ c, D [] c = c []) (h : ∀ s c, D s (cob c) = cob (D · c) s) (s c) :
    htp x D s (cob c) = c (s.map x) - D s c - cob (htp x D · c) s := by
  induction s using face_ind generalizing c with
  | nil => simp [h0]
  | cons a t ih =>
    generalize e : a :: t = s at *
    simp only [cone_homotopy_cons x D e, cob_cons, l_sub, cob_sub, h, cob_map]
    rw [cob_congr fun t _ e => ih t e _]
    simp only [cob_sub, cob_cob]; ring

theorem coneHomotopy_map (g : V → V) (g' : V' → V') (hx : ∀ v, x (g v) = g' (x v)) (h : ∀ s c, D (List.map g s) c = D s fun r => c (r.map g')) (s c) :
    htp x D (List.map g s) c = htp x D s fun r => c (r.map g') := by
  induction s using face_ind generalizing c with
  | nil => simp
  | cons a t ih =>
    rw [cone_homotopy_cons x D (s := a :: t) rfl, cone_homotopy_cons x D List.map_cons.symm, h, cob_map, cob_congr fun t _ e => ih t e _]
    simp [hx, Function.comp_def]

theorem cone_homotopy_eq_zero_of_forall_mem (Q : V → Prop) (Q' : V' → Prop) (hx : ∀ v, Q v → Q' (x v))
    (h : ∀ s c, (∀ v ∈ s, Q v) → (∀ r, (∀ v ∈ r, Q' v) → c r = 0) → D s c = 0) (s c) (hs : ∀ v ∈ s, Q v) (hc : ∀ r, (∀ v ∈ r, Q' v) → c r = 0) :
    htp x D s c = 0 := by
  induction s using face_ind generalizing c with
  | nil => simp
  | cons a t ih =>
    have k (r) (hr : ∀ v ∈ r, Q' v) : c (x a :: r) = 0 := hc _ (by grind)
    rw [cone_homotopy_cons x D rfl, k _ (by grind), h _ _ hs k, cob_congr fun t ht e => ih t e _ (fun v hv => hs v (ht hv)) k]; simp
end

def Normal (c : List V → A) : Prop := ∀ (s : List V) v t, c (s ++ v :: v :: t) = 0

theorem Normal.cons {c : List V → A} (h : Normal c) (a) : Normal fun t => c (a :: t) := fun s => h (a :: s)
theorem Normal.map {c : List V → A} (h : Normal c) (f : V' → V) : Normal fun t => c (t.map f) := fun s v t => by simpa using h _ _ _

def dif : V → List V → CochainFunctional V A
  | _, [] => ev []
  | v, w :: s => cone w (dif w s) - cone v (dif w s)

def nrm : List V → CochainFunctional V A
  | [] => ev []
  | v :: s => cone v (dif v s)

theorem normal_nrm (c : List V → A) : Normal (nrm · c) := fun s v t => by
  have (s : List V) (w) (c : List V → A) : dif w (s ++ v :: v :: t) c = 0 := by induction s generalizing w c <;> simp [dif, *]
  cases s <;> simp [nrm, dif, this]

theorem nrm_cob (s) (c : List V → A) : nrm s (cob c) = cob (nrm · c) s := by
  have h (s v) (c : List V → A) : dif v s (cob c) = 0 := by induction s generalizing v c <;> simp [dif, cob_cons, l_sub, *]
  have k (s v w) (c : List V → A) : cob (dif v · c) (w :: s) = dif w s c := by
    induction s generalizing v w c <;> rw [cob_cons] <;> simp [dif, cob_sub, *]
  rcases s with _ | ⟨v, s⟩
  · rfl
  rw [cob_cons]
  simp only [nrm.eq_2, cone_apply, cob_cons, l_sub, h]
  cases s <;> simp [k, dif, nrm]

theorem nrm_map (g : V → V) (s) (c : List V → A) : nrm (List.map g s) c = nrm s fun r => c (r.map g) := by
  have (s v) (c : List V → A) : dif (g v) (List.map g s) c = dif v s fun r => c (r.map g) := by induction s generalizing v c <;> simp [dif, *]
  cases s <;> simp [nrm, this]

theorem nrm_eq_zero_of_subset (s) (c : List V → A) (h : ∀ r ⊆ s, r.length = s.length → c r = 0) : nrm s c = 0 := by
  have (s v) (c : List V → A) (h : ∀ r ⊆ v :: s, r.length = s.length → c r = 0) : dif v s c = 0 := by
    induction s generalizing v c with
    | nil => exact h _ (by simp) rfl
    | cons w s ih =>
      simp only [dif, LinearMap.sub_apply, cone_apply]
      rw [ih, ih, sub_zero] <;> exact fun r a b => h _ (by simp [a]) (by simpa)
  cases s
  exacts [h _ (by simp) rfl, this _ _ _ fun r a b => h _ (by simp [a]) (by simpa)]

def aw (K : List V → List V → M) : List V → M
  | [] => 0
  | a :: s => K [a] (a :: s) + aw (fun x => K (a :: x)) s

theorem map_alexanderWhitney₄ {F : Type} [FunLike F M M'] [AddMonoidHomClass F M M'] (f : F) (K : List V → List V → M) (s) :
    f (aw K s) = aw (fun x y => f (K x y)) s := by induction s generalizing K <;> simp [aw, *]
theorem aw_apply (K : List V → List V → CochainFunctional V' A) (s c) : aw K s c = aw (K · · c) s := map_alexanderWhitney₄ (LinearMap.applyₗ (R := A) (M₂ := A) c) K s
theorem alexanderWhitney_sub₂ (K K' : List V → List V → M) (s) : aw (fun x y => K x y - K' x y) s = aw K s - aw K' s := by
  induction s generalizing K K' <;> simp [aw, *]; abel
theorem aw_neg_eq_neg_aw (K : List V → List V → M) (s) : aw (fun x y => -K x y) s = -aw K s := (map_alexanderWhitney₄ (AddEquiv.neg M) K s).symm
theorem alexanderWhitney_map₂ (f : V' → V) (K : List V → List V → M) (s) : aw K (List.map f s) = aw (fun x y => K (x.map f) (y.map f)) s := by
  induction s generalizing K <;> simp [aw, *]
theorem aw_eq_zero_of_sublist {K : List V → List V → M} {s} (h : ∀ x y : List V, x.Sublist s → y.Sublist s → x ≠ [] → K x y = 0) : aw K s = 0 := by
  induction s generalizing K with
  | nil => rfl
  | cons a s ih => rw [aw, h _ _ (by simp) (by simp) (by simp), ih fun x y a b _ => h _ _ (by simpa) (b.cons _) (by simp), add_zero]

theorem coboundary_alexanderWhitney₃ (K : List V → List V → A) (s) :
    cob (aw K) s = aw (fun x y => cob (K · y) x - (-1) ^ x.length * cob (K x) y) s - K [] s + (-1) ^ s.length * K s [] := by
  induction s generalizing K with
  | nil => simp [aw]
  | cons a s ih => simp [aw, cob_cons, cob_add, ih, alexanderWhitney_sub₂, pow_succ, aw_neg_eq_neg_aw, -sub_neg_eq_add]; ring

def ad (a : V) (b : V × Multiset V) : V × Multiset V := (b.1, a ::ₘ b.2)
def both (g : V → V) (b : V × Multiset V) : V × Multiset V := (g b.1, b.2.map g)

def nl : List V → A
  | [] => 1
  | _ :: _ => 0

@[simp] theorem nl_nil_eq_one : (nl ([] : List V) : A) = 1 := rfl
@[simp] theorem nl_cons_eq_zero (a : V) (s) : (nl (a :: s) : A) = 0 := rfl
@[simp] theorem nl_map_eq_nl (g : V → V) (s) : (nl (List.map g s) : A) = nl s := by cases s <;> rfl

def sh : List V → List (V × Multiset V) → CochainFunctional (V × Multiset V) A
  | s, [] => (cob nl s : A) • ev []
  | [], _ :: _ => 0
  | a :: s, b :: r => cone (ad a b) (sh s (b :: r) + (-1 : A) ^ s.length • sh (a :: s) r)

@[simp] theorem nil_sh (r) : (sh [] r : CochainFunctional (V × _) A) = 0 := by cases r <;> simp [sh]

variable (c : List (V × Multiset V) → A)
theorem sh_cob (s r) : sh s r (cob c) = cob (sh · r c) s - (-1) ^ s.length * cob (sh s · c) r := by
  induction s, r using sh.induct generalizing c with
  | case1 s => simp [sh, mul_comm _ (c []), cob_mul]
  | case2 => simp
  | case3 a s b r i j =>
    simp only [sh, cone_apply, cob_cons, l_sub, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, i, j, cob_add, cob_mul, cob_sign, List.length_cons]
    ring

theorem sh_one (a r) : sh [a] r c = c (r.map (ad a)) := by induction r generalizing c <;> simp [sh, cob_cons, *]

theorem sh_map (g : V → V) (G : V × Multiset V → V × Multiset V) (h : ∀ a b, ad (g a) (G b) = G (ad a b)) (s r) :
    sh (List.map g s) (List.map G r) c = sh s r fun t => c (t.map G) := by
  induction s, r using sh.induct generalizing c with
  | case1 s => simp [sh, cob_map]
  | case2 => simp
  | case3 a s b r i j => simp only [List.map_cons] at i j; simp [sh, i, j, h]

theorem sh_eq_zero_of_forall_mem (Q : V × Multiset V → Prop) (s r) (h : ∀ a ∈ s, ∀ b ∈ r, Q (ad a b)) (hc : ∀ t, (∀ v ∈ t, Q v) → c t = 0) : sh s r c = 0 := by
  induction s, r using sh.induct generalizing c with
  | case1 s => simp [sh, hc [] (by simp)]
  | case2 => simp
  | case3 a s b r i j =>
    have k (t) (ht : ∀ v ∈ t, Q v) : c (ad a b :: t) = 0 := hc _ (List.forall_mem_cons.2 ⟨h _ (by simp) _ (by simp), ht⟩)
    simp [sh, i _ (fun _ x => h _ (.tail _ x)) k, j _ (fun _ x _ y => h _ x _ (.tail _ y)) k]

def drift : ℕ → List V → CochainFunctional (V × Multiset V) A
  | 0, s => ev (s.map (·, 0))
  | m + 1, s => aw (fun x y => bind (drift m y) (sh x)) s + (nl s : A) • ev []

theorem drift_succ (m s) : drift (m + 1) s c = aw (fun x y => drift m y (sh x · c)) s + c [] * nl s := by simp [drift, aw_apply, mul_comm]
@[simp] theorem drift_nil (m) : drift m [] c = c [] := by cases m <;> simp [drift, aw]

theorem drift_cob (m s) : drift m s (cob c) = cob (drift m · c) s := by
  induction m generalizing s c with
  | zero => exact cob_map _ _ _
  | succ m ih =>
    simp only [drift_succ, sh_cob, l_sub, l_mul, ih, l_cob, cob_add, coboundary_alexanderWhitney₃, cob_mul]
    generalize aw (M := A) _ s = z
    rcases s with _ | ⟨a, _ | ⟨b, s⟩⟩ <;> simp [sh, cob_cons]

theorem drift_map (g : V → V) (m s) : drift m (List.map g s) c = drift m s fun r => c (r.map (both g)) := by
  induction m generalizing s c with
  | zero => simp [drift, both, Function.comp_def]
  | succ m ih => simp [drift_succ, alexanderWhitney_map₂, ih, sh_map _ g (both g) (by simp [ad, both])]

theorem drift_eq_zero_of_forall_mem (Q : V → Prop) (m s) (hs : ∀ v ∈ s, Q v) (hc : ∀ r, (∀ v ∈ r, Q v.1 ∧ v.2.card = m ∧ ∀ w ∈ v.2, Q w) → c r = 0) :
    drift m s c = 0 := by
  induction m generalizing s c with
  | zero => exact hc _ (List.forall_mem_map.2 (by simpa))
  | succ m ih =>
    rw [drift_succ, hc [] (by simp), zero_mul, add_zero]
    exact aw_eq_zero_of_sublist fun x y hx hy _ => ih _ _ (fun v h => hs v (hy.subset h)) fun r hr =>
      sh_eq_zero_of_forall_mem _ _ _ _ (fun a ha b hb => by simpa [ad, hs a (hx.subset ha)] using hr b hb) hc

theorem drift_period (q k : ℕ) (π : A →+ M) (hq : ∀ a : M, q • a = 0) (inv : ∀ a r, c (List.map (ad a) r) = c r) (s : List V) (hs : s.length ≤ k) (m) :
    π (drift (m + q ^ k) s c) = π (drift m s c) := by
  induction k generalizing s c m with
  | zero => simp_all
  | succ k ih =>
    rcases s with _ | ⟨a, s⟩
    · simp
    obtain ⟨f, hf⟩ : ∃ f : ℕ → M, ∀ m, f m = π (drift m (a :: s) c) := ⟨_, fun _ => rfl⟩
    have e (m) : f (m + 1) - f m = aw (fun x y => π (drift m y (sh (a :: x) · c))) s := by simp [hf, drift_succ, aw, sh_one, inv, map_alexanderWhitney₄]
    have h (m) : f (m + q ^ k + 1) - f (m + q ^ k) = f (m + 1) - f m := by
      rw [e, e, ← sub_eq_zero, ← alexanderWhitney_sub₂]
      refine aw_eq_zero_of_sublist fun x y _ hy _ => sub_eq_zero.2 (ih _ (fun b r => ?_) _ (hy.length_le.trans (by simpa using hs)) _)
      simpa [inv] using sh_map c id (ad b) (fun _ _ => by simp [ad, Multiset.cons_swap]) (a :: x) r
    have g (m) : f (m + q ^ k) = f m + (f (q ^ k) - f 0) := by
      induction m with
      | zero => simp
      | succ m i => rw [add_right_comm, eq_add_of_sub_eq (h m), i]; abel
    have j (j : ℕ) : f (m + q ^ k * j) = f m + j • (f (q ^ k) - f 0) := by
      induction j with
      | zero => simp
      | succ j i => rw [Nat.mul_succ, ← add_assoc, g, i, succ_nsmul, add_assoc]
    rw [← hf, ← hf, pow_succ, j, hq, add_zero]

end ArtinAllFields.Kron.AffineCocycles
