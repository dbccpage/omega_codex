import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.Staircase
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.KuhnCube
noncomputable section
open scoped Classical
open Function ArtinSoluble.Z.K
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient
open Kron
variable {p n n₀ m : ℕ} {V Z M ι : Type} [AddCommGroup M]

def Face (s : List (Finset ι)) : Prop := s = [] ∨ ∃ (a : ι) (b : Prop), ∀ T ∈ s, a ∈ T ↔ b

theorem kuhn_cob_rel {h : List (Finset (Fin n)) → M} (rel : ∀ s, Face s → h s = 0) : kuhn (cob h) id = 0 := by
  cases n with
  | zero => simp [kuhn_point, cob_cons, rel [] (.inl rfl)]
  | succ n =>
    rw [kuhn_cob]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [kuhn_eq_zero fun s _ e => rel s (.inr ⟨i, True, fun T m => by obtain ⟨_, rfl⟩ := e T m; simp⟩),
      kuhn_eq_zero fun s _ e => rel s (.inr ⟨i, False, fun T m => by obtain ⟨_, rfl⟩ := e T m; simp⟩)]
    simp

theorem cube_exact (c : List (Finset (Fin n)) → M) (rel : ∀ s, Face s → c s = 0) (cl : ∀ s, cob c s = 0) (z : kuhn c id = 0) :
    ∃ h : _ → M, (∀ s, Face s → h s = 0) ∧ ∀ s, cob h s = c s := by
  induction n with
  | zero =>
    refine ⟨fun s => c (∅ :: s), ?_, fun s => (sub_eq_zero.1 (cob_cons.symm.trans (cl _))).symm⟩
    rintro s (rfl | ⟨a, -⟩); exacts [by rwa [kuhn_point] at z, a.elim0]
  | succ n ih =>
    let lo (T : Finset (Fin n)) := T.image Fin.succ
    let hi (T : Finset (Fin n)) := insert 0 (T.image Fin.succ)
    let dn (T : Finset (Fin (n + 1))) : Finset (Fin n) := {j | j.succ ∈ T}
    have dh : dn ∘ hi = id := by ext; simp [dn, hi]
    obtain ⟨h, hr, hc⟩ := ih (prism lo hi c)
      (by
        rintro s (rfl | ⟨a, b, e⟩); rfl
        refine prism_null fun t k _ => rel t (.inr ⟨a.succ, b, fun T m => ?_⟩)
        obtain ⟨x, l, rfl | rfl⟩ := k T m <;> simpa [lo, hi] using e x l)
      (fun s => by
        rw [cob_prism, rel _ (.inr ⟨0, True, by simp [hi]⟩), rel _ (.inr ⟨0, False, by simp [lo]⟩), prism_null fun t _ _ => cl t]; simp)
      ((kuhn_succ (v := id) c lo hi id (fun _ => rfl) fun _ => rfl).symm.trans z)
    refine ⟨fun s => prism (lo ∘ dn) id c s - cob (fun t => if ∀ T ∈ t, 0 ∈ T then h (t.map dn) else 0) s, ?_, fun s => ?_⟩
    · rintro s (rfl | ⟨a, b, e⟩); simp [prism]
      beta_reduce
      by_cases o : a = 0 ∧ b
      · obtain ⟨t, rfl⟩ : ∃ t, List.map hi t = s := ⟨s.map dn, by
          rw [List.map_map]; refine (List.map_congr_left fun T m => ?_).trans s.map_id
          ext j; cases j using Fin.cases <;> simp [hi, dn, o.1 ▸ (e T m).2 o.2]⟩
        rw [prism_pre, comp_assoc, cob_map]; simp only [List.map_map, dh]; simp [hi, hc]
      rw [prism_null fun t k _ => rel t (.inr ⟨a, b, fun T m => ?_⟩), cob_congr (c' := fun _ => 0) fun t l _ => ite_eq_right_iff.2 fun k => hr _ ?_]
      · simp
      all_goals first
        | obtain ⟨x, l, q | q⟩ := k T m
          · have := e x l
            cases a using Fin.cases <;> simp_all [lo, dn]
          · exact q ▸ e x l
        | cases a using Fin.cases with
          | zero => exact .inl (List.map_eq_nil_iff.2 (List.eq_nil_iff_forall_not_mem.2 fun T m => o ⟨rfl, (e T (l m)).1 (k T m)⟩))
          | succ a => exact .inr ⟨a, b, by simpa [dn] using fun T m => e T (l m)⟩
    · rw [cob_sub, cob_prism, prism_null fun t _ _ => cl t, rel (s.map (lo ∘ dn)) (.inr ⟨0, False, by simp [lo]⟩)]; simp

variable [Fact p.Prime] {ς : Equiv.Perm (Fin n)} {π : Fin n → Fin n₀} {ε : ℤˣ}

structure IsOrbits (p : ℕ) (ς : Equiv.Perm (Fin n)) (π : Fin n → Fin n₀) : Prop where
  odd : Odd p
  pow : ς ^ p = 1
  surj : Surjective π
  orb : ∀ a b, π a = π b ↔ ∃ j, (ς ^ (j : ℕ)) a = b

theorem list_iterate (f : V → V) (j : ℕ) : (List.map f)^[j] = List.map f^[j] := by induction j <;> simp [*]

theorem image_iterate (j : ℕ) : (Finset.image ς)^[j] = Finset.image ⇑(ς ^ j) := by
  induction j with
  | zero => ext1; simp
  | succ j ih => ext1; simp only [iterate_succ, ih, pow_succ, comp_apply, Finset.image_image, Equiv.Perm.coe_mul]

theorem IsOrbits.zero (o : IsOrbits p ς π) (ch : ∀ a : M, p • a = 0) (x : List (Finset (Fin n)) → Unit → M) (rel : ∀ s, Face s → x s = 0)
    (cl : tot p (Finset.image ς) id m ε x = 0) (z : kuhn x (fun T => ({j | π j ∈ T} : Finset _)) = 0) : kuhn x id = 0 := by
  let up (T : Finset (Fin n₀)) : Finset (Fin n) := {j | π j ∈ T}
  have fx (T : Finset (Fin n)) : T.image ς = T ↔ T ∈ Set.range up := by
    refine ⟨fun e => ⟨T.image π, ?_⟩, ?_⟩
    · ext b; simp only [up, Finset.mem_filter_univ, Finset.mem_image]
      refine ⟨fun ⟨a, l, k⟩ => ?_, fun l => ⟨b, l, rfl⟩⟩
      obtain ⟨j, rfl⟩ := (o.orb _ _).1 k
      rw [← iterate_fixed e j, image_iterate]; exact Finset.mem_image_of_mem _ l
    · rintro ⟨T, rfl⟩; ext b; obtain ⟨a, rfl⟩ := ς.surjective b; simp [up, (o.orb a (ς a)).2 ⟨1, rfl⟩]
  have fl (s : List (Finset (Fin n))) : s.map (Finset.image ς) = s ↔ ∀ T ∈ s, T ∈ Set.range up := by
    nth_rw 2 [← s.map_id]; simp only [List.map_inj_left, id, fx]
  have onf (y : List (Finset (Fin n)) → Unit → M) (m ε s) : tot p (Finset.image ς) id m ε y (List.map up s) = cob (fun t => y (t.map up)) s := by
    ext U; simp [tot_apply, comp_def, fun T => iterate_fixed ((fx _).2 ⟨T, rfl⟩), alt_const (ch _), cob_map, cob_apply]
  have du : Finset.image π ∘ up = id := by ext T a; obtain ⟨b, rfl⟩ := o.surj a; simp [up]; grind
  let 𝒦 : AddSubgroup (List (Finset (Fin n)) → Unit → M) := .pi {s | Face s} fun _ => ⊥
  have c : IsClass (p := p) (Finset.image ς) id 𝒦 :=
    ⟨by rw [image_iterate, o.pow]; ext1; simp, iterate_id _,
      fun y h s e => cob_mem (S := (⊥ : AddSubgroup (Unit → M))) fun t l _ => h t (Or.imp (by rintro rfl; simpa using l) (fun ⟨a, b, e⟩ => ⟨a, b, fun T m => e T (l m)⟩) e),
      fun y h s e => h _ (Or.imp (by simp) (fun ⟨a, b, e⟩ => ⟨ς a, b, by simpa⟩) e), fun y h s => h _ s⟩
  obtain ⟨h₀, hr, hc⟩ := cube_exact (fun t => x (t.map up))
    (fun s e => rel _ (e.imp (by simp) fun ⟨a, b, e⟩ => by obtain ⟨a, rfl⟩ := o.surj a; exact ⟨a, b, by simpa [up]⟩))
    (fun s => by rw [← onf x m ε, cl]; rfl) (by rwa [kuhn_map])
  let h (s : List (Finset (Fin n))) := if ∀ T ∈ s, T ∈ Set.range up then h₀ (s.map (Finset.image π)) else 0
  have rg {s : List (Finset (Fin n))} (k : ∀ T ∈ s, T ∈ Set.range up) : s ∈ Set.range (List.map up) := by rwa [Set.range_list_map]
  have hm : h ∈ 𝒦 := fun s e => ite_eq_right_iff.2 fun k => hr _ (by
    obtain ⟨t, rfl⟩ := rg k
    rw [List.map_map, du]; exact Or.imp (by simp) (fun ⟨a, b, e⟩ => ⟨π a, b, by simpa [up] using e⟩) e)
  obtain ⟨k, km, -, -, ke⟩ := c.kill (ℓ := n + 2) (n := m) (ε := ε) (sub_mem (show x ∈ 𝒦 from rel) (c.tot_mem (n := m + 1) (ε := -ε) hm)) id
    (F := List.map (Finset.image ς)) (by rw [list_iterate, c.hf]; simp) (fun _ => rfl) (fun y h s => h _ s)
    (fun s t l e => (fl t).2 fun T m => (fl s).1 e T (l m)) fun s _ => ⟨by rw [map_sub, cl, tot_tot c.hf c.hg]; simp, fun e => by
      obtain ⟨t, rfl⟩ := rg ((fl s).1 e)
      simp [onf, h, du, hc]⟩
  have sg : ς.sign = 1 := by
    have := congrArg Equiv.Perm.sign o.pow
    rwa [map_pow, Int.units_pow_eq_pow_mod_two, Nat.odd_iff.1 o.odd, pow_one, map_one] at this
  have km := add_mem km hm
  rw [kuhn_congr (c' := tot p (Finset.image ς) id (m + 1) (-ε) (k + h)) fun s l _ => by simp [ke s (by omega)]]
  generalize k + h = k at km
  ext U
  let K : (List (Finset (Fin n)) → M) →+ M := .mk' (kuhn · id) fun _ _ => kuhn_add ..
  have a (j) : K (fun s => k (s.map (Finset.image ς)^[j]) U) = K (k · U) := by
    rw [image_iterate]; exact (kuhn_map id _ (k · U)).trans ((kuhn_perm _ id _).trans (by rw [map_pow, sg]; simp [K]))
  rw [kuhn_apply, kuhn_congr (c' := cob (k · U) + (-ε : ℤ) • alt p (n + 1 + (m + 1)) fun j s => k (s.map (Finset.image ς)^[j]) U)
    fun s l _ => by simp [tot_apply, l, alt_apply, Units.smul_def]]
  change K _ = 0
  simp only [map_add, map_zsmul, map_alt, a, alt_const (ch _), smul_zero, add_zero]
  exact kuhn_cob_rel fun s e => congrFun (km s e) U

theorem IsOrbits.cube (o : IsOrbits p ς π) (ch : ∀ a : M, p • a = 0) {f : V → V} {g : Z → Z} {x : List V → Z → M} (cl : tot p f g m ε x = 0)
    {v : Finset (Fin n) → V} (hv : Semiconj v (Finset.image ς) f) (U : ι → Z) (hU : ∀ a, g (U a) = U a) (rel : ∀ s a, Face s → x (s.map v) (U a) = 0) :
    ∃ κ : ℤ, ∀ a, κ • kuhn (x · (U a)) (fun T => v {j | π j ∈ T}) = kuhn (x · (U a)) v := by
  let y (s : List (Finset (Fin n))) (a : ι) := x (s.map v) (U a)
  let q := QuotientAddGroup.mk' (.zmultiples (kuhn y fun T => ({j | π j ∈ T} : Finset _)))
  have := o.zero (m := m) (ε := ε) (x := fun s _ => q (y s))
    (by rintro ⟨a⟩; exact (map_nsmul q p a).symm.trans (by rw [show p • a = 0 from funext fun _ => ch _, map_zero]))
    (fun s e => by rw [show y s = 0 from funext (rel s · e)]; rfl)
    (by
      ext s _
      rw [tot_apply, ← map_alt, ← map_cob, Units.smul_def, ← map_zsmul, ← map_add]
      refine (congrArg q (funext fun a => ?_)).trans q.map_zero
      simpa [tot_apply, iterate_fixed (hU a), cob_apply, alt_apply, Units.smul_def, y] using congrFun ((tot_map hv x s).trans (congrFun cl _)) (U a))
    (by ext; rw [kuhn_apply, ← map_kuhn]; simp [q])
  replace := congrFun this ()
  rw [kuhn_apply, ← map_kuhn] at this
  obtain ⟨κ, e⟩ := (QuotientAddGroup.eq_zero_iff _).1 this
  exact ⟨κ, fun a => by simpa only [Pi.smul_apply, kuhn_apply, y, kuhn_map _ v (x · (U a)), id] using congrFun e a⟩

end ArtinAllFields.SphereSpectrum.BrauerQuotient
