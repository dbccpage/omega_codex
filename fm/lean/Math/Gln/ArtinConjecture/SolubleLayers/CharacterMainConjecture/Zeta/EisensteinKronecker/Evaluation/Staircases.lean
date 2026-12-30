import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.KoszulStaircases
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.CauchyFantappieSymbol

namespace ArtinSoluble.C.Zeta.EisensteinKronecker.Evaluation₆
open Z.K
open scoped List
variable {ι I V A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem exists_hom {F : Type} [Field F] [CharZero F] (r : A → F → Prop) (zero : ∀ b, r 0 b ↔ b = 0)
    (sub : ∀ {a b a' b'}, r a b → r a' b' → r (a - a') (b - b')) : ∃ f : A →+ F, ∀ a b, r a b → f a = b := by
  let G : AddSubgroup (A × F) := .ofSub {x | r x.1 x.2} ⟨0, (zero _).2 rfl⟩ fun x h y k => by rw [← sub_eq_add_neg]; exact sub h k
  obtain ⟨f, e⟩ := (Module.Baer.of_divisible F).extension_property_addMonoidHom ((AddMonoidHom.fst _ _).comp G.subtype)
    ((injective_iff_map_eq_zero _).2 fun x (h : x.1.1 = 0) => Subtype.ext (Prod.ext h ((zero _).1 (h ▸ x.2))))
    ((AddMonoidHom.snd _ _).comp G.subtype)
  exact ⟨f, fun a b h => DFunLike.congr_fun e ⟨(a, b), h⟩⟩

def alt (F : ι → List ι → A) : List ι → A
  | [] => 0
  | i :: J => F i J - alt (fun j t => F j (i :: t)) J

section
variable {F F' : ι → List ι → A} {J : List ι}

theorem kos_eq (T : ι → A → A) (c : List ι → A) : kos T c J = alt (fun i t => T i (c t)) J := by
  induction J generalizing c <;> simp [kos, alt, *]

theorem map_alt (f : A →+ B) : f (alt F J) = alt (fun i t => f (F i t)) J := by induction J generalizing F <;> simp [alt, *]

theorem alt_sub : alt (fun i t => F i t - F' i t) J = alt F J - alt F' J := by
  induction J generalizing F F' <;> simp [alt, *, sub_sub_sub_comm]

theorem alt_mem {S : AddSubgroup A} (h : ∀ i t, t <+ J → t.length + 1 = J.length → F i t ∈ S) : alt F J ∈ S := by
  induction J generalizing F with
  | nil => exact zero_mem _
  | cons i J ih => exact sub_mem (h _ _ (by simp) rfl) (ih fun j t a b => h _ _ (by simpa) (by simpa))

theorem alt_congr (h : ∀ i t, t <+ J → t.length + 1 = J.length → F i t = F' i t) : alt F J = alt F' J := by
  rw [← sub_eq_zero, ← alt_sub]; exact alt_mem (S := ⊥) fun i t a b => sub_eq_zero.2 (h i t a b)

theorem alt_alt {F : ι → ι → List ι → A} (h : ∀ i j t, F i j t = F j i t) : alt (fun i => alt fun j t => F i j t) J = 0 := by
  induction J generalizing F with
  | nil => rfl
  | cons i J ih => simp only [alt, alt_sub, ih fun a b t => h a b (i :: t), h i, sub_zero, sub_self]

theorem cob_alt (F : ι → List ι → List I → A) (s) : cob (fun s => alt (fun i t => F i t s) J) s = alt (fun i t => cob (F i t) s) J := by
  induction J generalizing F <;> simp [alt, cob_sub, *]

theorem alt_ofFn {n : ℕ} (v : Fin (n + 1) → ι) :
    alt F (.ofFn v) = ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1 • F (v i) (.ofFn fun j => v (i.succAbove j)) := by
  induction n generalizing F with
  | zero => simp [alt]
  | succ n ih => rw [List.ofFn_succ, alt, ih, Fin.sum_univ_succ (n := n + 1)]; simp [pow_succ, sub_eq_add_neg]

theorem ofFn_sublist {n : ℕ} (v : Fin (n + 1) → ι) (i : Fin (n + 1)) : (List.ofFn fun j => v (i.succAbove j)) <+ .ofFn v := by
  induction n with
  | zero => simp
  | succ n ih => cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using ih (v ·.succ) i
end

section Bary
variable {K : Type} [CommRing K] {d : ℕ} (ρ : V → Fin d → K) (u : V → Fin d → I)

def bary (c : List I → K) : List V → K
  | [] => c []
  | x :: s => ∑ j, ρ x j * bary (fun t => c (u x j :: t)) s

variable {ρ u} {c c' : List I → K} {s : List V}

theorem bary_sub : bary ρ u (fun t => c t - c' t) s = bary ρ u c s - bary ρ u c' s := by
  induction s generalizing c c' <;> simp [bary, *, mul_sub]

theorem bary_alt (F : ι → List ι → List I → K) (J) :
    bary ρ u (fun s => alt (fun i t => F i t s) J) s = alt (fun i t => bary ρ u (F i t) s) J := by
  induction J generalizing F with
  | nil => simpa [alt] using bary_sub (ρ := ρ) (u := u) (c := 0) (c' := 0) (s := s)
  | cons => simp [alt, bary_sub, *]

theorem cob_bary (h : ∀ x, ∑ j, ρ x j = 1) : cob (bary ρ u c) s = bary ρ u (cob c) s := by
  induction s generalizing c <;> simp [bary, cob_cons, cob_sum, cob_mul, bary_sub, mul_sub, ← Finset.sum_mul, *]

theorem bary_map (τ : K →+* K) (a : K) {γ : V → V} {γ' : I → I} (h : ∀ x j, τ (ρ (γ x) j) = ρ x j) (k : ∀ x j, u (γ x) j = γ' (u x j)) :
    bary ρ u (fun t => a * τ (c (t.map γ'))) s = a * τ (bary ρ u c (s.map γ)) := by
  induction s generalizing c with
  | nil => rfl
  | cons x s ih => simp [bary, h, k, Finset.mul_sum, mul_left_comm a, ← ih]

theorem bary_mem {S : AddSubgroup K}
    (h : ∀ l : List (V × Fin d), l.map Prod.fst = s → (l.map fun x => ρ x.1 x.2).prod * c (l.map fun x => u x.1 x.2) ∈ S) :
    bary ρ u c s ∈ S := by
  induction s generalizing c S with
  | nil => simpa [bary] using h [] rfl
  | cons x s ih =>
    exact sum_mem fun j _ => ih (S := S.comap (.mulLeft (ρ x j))) fun l e => by simpa [mul_assoc] using h ((x, j) :: l) (by simpa)

theorem bary_congr (h : ∀ t : List I, t.length = s.length → (∀ y ∈ t, ∃ x ∈ s, ∃ j, u x j = y) → c t = c' t) :
    bary ρ u c s = bary ρ u c' s := by
  rw [← sub_eq_zero, ← bary_sub]
  refine bary_mem (S := ⊥) ?_
  rintro l rfl
  rw [h _ (by simp) (List.forall_mem_map.2 fun x m => ⟨_, List.mem_map_of_mem m, _, rfl⟩)]; simp

theorem bary_multi {M : Type} [AddCommGroup M] [Module K M] {n : ℕ} (μ : MultilinearMap K (fun _ : Fin n => M) K) (t : I → M)
    (h : ∀ U, c (.ofFn U) = μ (t ∘ U)) (x : Fin n → V) : bary ρ u c (.ofFn x) = μ fun i => ∑ j, ρ (x i) j • t (u (x i) j) := by
  induction n generalizing c with
  | zero => exact (h ![]).trans (congrArg μ (Subsingleton.elim _ _))
  | succ n ih =>
    have (y : I) := ih (c := fun s => c (y :: s)) (μ.curryLeft (t y)) fun U => by simpa [Fin.comp_cons] using h (Fin.cons y U)
    rw [List.ofFn_succ, ← Fin.cons_self_tail fun i => ∑ j, ρ (x i) j • t (u (x i) j), ← μ.curryLeft_apply]
    simp [bary, this, Fin.tail_def]

end Bary

section Lift
variable {Γ : Type} (γ : ι → Γ → Γ) (o : Γ)

def words : ℕ → Set Γ
  | 0 => {o}
  | k + 1 => words k ∪ ⋃ i, γ i '' words k

theorem words_mono : Monotone (words γ o) := monotone_nat_of_le_succ fun _ => Set.subset_union_left

theorem words_finite [Finite ι] : ∀ k, (words γ o k).Finite
  | 0 => Set.finite_singleton _
  | k + 1 => (words_finite k).union (Set.finite_iUnion fun _ => (words_finite k).image _)

theorem exists_fixed (hγ : ∀ i j x, γ i (γ j x) = γ j (γ i x)) (T : ι → A →+ A) (hT : ∀ i j a, T i (T j a) = T j (T i a))
    (G : List I → AddSubgroup A) (mono : ∀ ⦃s t⦄, s ⊆ t → G s ≤ G t) (st : ∀ i s, ∀ a ∈ G s, T i a ∈ G s) (u : List ι)
    (e : List ι → List (Γ × I) → A)
    (H : ∀ J, J <+ u → ∀ s : List (Γ × I), (∀ x ∈ s, x.1 ∈ words γ o u.length) →
      e J s ∈ G (s.map Prod.snd) ∧ cob (e J) s = alt (fun i t => T i (e t (s.map (Prod.map (γ i) id))) - e t s) J) :
    ∃ f : List ι → List I → A, f u [] = e u [] ∧ (∀ s, f [] s = e [] (s.map (o, ·))) ∧
      ∀ J, J <+ u → ∀ s, f J s ∈ G s ∧ cob (f J) s = alt (fun i t => T i (f t s) - f t s) J := by
  let π : Option Γ × I → Γ × I := Prod.map (·.getD o) id
  let inc : Γ × I → Option Γ × I := Prod.map some id
  let g (i) : Option Γ × I → Option Γ × I := Prod.map (Option.map (γ i)) id
  let Z (f : List ι → List (Option Γ × I) → A) (J) (s : List _) := alt (fun i t => T i (f t (s.map (g i))) - f t s) J
  obtain ⟨f, f0, f1⟩ : ∃ f : ℕ → List ι → List (Option Γ × I) → A, (∀ J, f 0 J = fun s => e J (s.map π)) ∧ ∀ n J, f (n + 1) J =
      fun s => e J (s.map π) + (prism (inc ∘ π) id (Z (f n) J) s - prism (inc ∘ π) id (Z (f n) J) (s.map (inc ∘ π))) :=
    ⟨Nat.rec (fun J s => e J (s.map π)) fun _ f J s => e J (s.map π) +
      (prism (inc ∘ π) id (Z f J) s - prism (inc ∘ π) id (Z f J) (s.map (inc ∘ π))), fun _ => rfl, fun _ _ => rfl⟩
  have old (n J) (s : List _) : f n J (s.map inc) = e J s := by
    cases n <;> simp [f0, f1, show π ∘ inc = id from rfl, Function.comp_assoc]
  have key (n) : ∀ J, J <+ u → J.length = n → ∀ k, n + k ≤ u.length → ∀ s : List _, (∀ x ∈ s, (π x).1 ∈ words γ o k) →
      f n J s ∈ G (s.map Prod.snd) ∧ cob (f n J) s = Z (f (n - 1)) J s := by
    induction' n with n ih <;> intro J hJ l k hk s hs <;>
      obtain ⟨a, b⟩ := H J hJ (s.map π) (List.forall_mem_map.2 fun x m => words_mono γ o (by omega) (hs x m)) <;> rw [List.map_map] at a
    · obtain rfl := List.length_eq_zero_iff.1 l
      rw [f0, ← cob_map]; exact ⟨a, b⟩
    have i1 (t) (h : t <+ J) (l' : t.length + 1 = J.length) (s : List _) (hs : ∀ x ∈ s, (π x).1 ∈ words γ o k) :=
      ih t (h.trans hJ) (by omega) k (by omega) s hs
    have i2 (i t) (h : t <+ J) (l' : t.length + 1 = J.length) (s : List _) (hs : ∀ x ∈ s, (π x).1 ∈ words γ o k) :=
      ih t (h.trans hJ) (by omega) (k + 1) (by omega) (s.map (g i)) (List.forall_mem_map.2 (by
        rintro ⟨_ | x, _⟩ m
        exacts [.inl (hs _ m), .inr (Set.mem_iUnion.2 ⟨i, x, hs _ m, rfl⟩)]))
    have lv {s t : List _} (hs : ∀ x ∈ s, (π x).1 ∈ words γ o k) (h : ∀ y ∈ t, ∃ x ∈ s, y = (inc ∘ π) x ∨ y = id x) (y) (m : y ∈ t) :
        (π y).1 ∈ words γ o k := by obtain ⟨x, m, q | q⟩ := h y m <;> rw [q] <;> exact hs x m
    have pm (s : List _) (hs : ∀ x ∈ s, (π x).1 ∈ words γ o k) : prism (inc ∘ π) id (Z (f n) J) s ∈ G (s.map Prod.snd) := by
      refine prism_mem fun r h _ => mono (s := r.map Prod.snd) (List.forall_mem_map.2 fun y m => ?_)
        (alt_mem fun i t p q => sub_mem (st _ _ _ ?_) (i1 t p q r (lv hs h)).1)
      · obtain ⟨x, m, q | q⟩ := h y m <;> rw [q] <;> exact List.mem_map.2 ⟨x, m, rfl⟩
      · have := (i2 i t p q r (lv hs h)).1
        rwa [List.map_map] at this
    have pc (s : List _) (hs : ∀ x ∈ s, (π x).1 ∈ words γ o k) : prism (inc ∘ π) id (cob (Z (f n) J)) s = 0 := by
      refine prism_mem (S := (⊥ : AddSubgroup A)) fun r h _ => (cob_alt _ _).trans <| (alt_congr fun i t p q => ?_).trans <|
        alt_alt (F := fun i j t => T i (T j (f (n - 1) t ((r.map (g i)).map (g j))) - f (n - 1) t (r.map (g i))) -
          (T j (f (n - 1) t (r.map (g j))) - f (n - 1) t r)) fun i j t => ?_
      · rw [cob_sub, ← map_cob, ← cob_map, (i1 t p q r (lv hs h)).2, (i2 i t p q r (lv hs h)).2, alt_sub, ← map_alt]
      · simp only [List.map_map, map_sub]
        rw [hT, show g j ∘ g i = g i ∘ g j by funext ⟨x, _⟩; cases x <;> simp [g, hγ i j]]; abel
    have hs' : ∀ x ∈ s.map (inc ∘ π), (π x).1 ∈ words γ o k := List.forall_mem_map.2 hs
    rw [f1]
    refine ⟨add_mem a (sub_mem (pm s hs) (by have := pm _ hs'; rwa [List.map_map] at this)), ?_⟩
    have : cob (e J) (s.map π) = Z (f n) J (s.map (inc ∘ π)) := b.trans (alt_congr fun i t _ _ => by
      simp only [← old n, List.map_map]; rfl)
    rw [cob_add, cob_sub, ← cob_map, ← cob_map, cob_prism, cob_prism, pc _ hs, pc _ hs', this]
    simp [show (inc ∘ π) ∘ inc ∘ π = inc ∘ π from rfl]
  refine ⟨fun J s => f J.length J (s.map (none, ·)), old _ u [], fun s => by simp [f0]; rfl, fun J h s => ?_⟩
  obtain ⟨a, b⟩ := key _ J h rfl 0 h.length_le (s.map (none, ·)) (List.forall_mem_map.2 fun _ _ => rfl)
  refine ⟨by simpa [Function.comp_def] using a, (cob_map _ _ _).symm.trans (b.trans (alt_congr fun i t _ l => ?_))⟩
  rw [← l, List.map_map]; rfl

end Lift
end ArtinSoluble.C.Zeta.EisensteinKronecker.Evaluation₆
