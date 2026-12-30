import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
open Z.K
variable {I A : Type} [AddCommGroup A] {S T : Set I} {G G' : List I → AddSubgroup A} {r i j d C : ℕ} {c c' b : List I → A}
  {s t : List I} {x : I}

def IsListOfLengthIn (S : Set I) (r : ℕ) (s : List I) : Prop := s.length = r ∧ ∀ x ∈ s, x ∈ S

def Cyc (S : Set I) (r : ℕ) (c : List I → A) : Prop := ∀ s, IsListOfLengthIn S (r + 1) s → cob c s = 0

def Bd (S : Set I) (G : List I → AddSubgroup A) (r : ℕ) (c : List I → A) : Prop :=
  ∃ b : List I → A, (∀ s, b s ∈ G s) ∧ ∀ s, IsListOfLengthIn S r s → c s = cob b s

def Exact (S : Set I) (G : List I → AddSubgroup A) (r : ℕ) : Prop := ∀ c : List I → A, (∀ s, c s ∈ G s) → Cyc S r c → Bd S G r c

theorem IsListOfLengthIn.mono (h : IsListOfLengthIn T r s) (le : T ⊆ S) : IsListOfLengthIn S r s := ⟨h.1, fun x hx => le (h.2 x hx)⟩
theorem IsListOfLengthIn.face (h : IsListOfLengthIn S (r + 1) s) (ht : t ⊆ s) (e : t.length + 1 = s.length) : IsListOfLengthIn S r t :=
  ⟨by have := h.1; omega, fun x hx => h.2 x (ht hx)⟩
theorem IsListOfLengthIn.cons (h : IsListOfLengthIn S r s) (hx : x ∈ S) : IsListOfLengthIn S (r + 1) (x :: s) := ⟨by simp [h.1], by simpa [hx] using h.2⟩
@[simp] theorem in_zero : IsListOfLengthIn S 0 s ↔ s = [] := by simp +contextual [IsListOfLengthIn]
theorem IsListOfLengthIn.exists (h : IsListOfLengthIn S (r + 1) s) : ∃ x ∈ s, x ∈ S := (List.exists_mem_of_length_eq_add_one h.1).imp fun x e => ⟨e, h.2 x e⟩
theorem finite_in (h : T.Finite) (r : ℕ) : {s | IsListOfLengthIn T r s}.Finite := by
  have := h.to_subtype
  refine ((List.finite_length_eq T r).image (List.map Subtype.val)).subset fun s ⟨h1, h2⟩ => ?_
  lift s to List T using h2
  exact ⟨s, by simpa using h1, rfl⟩

theorem Cyc.mono (h : Cyc S r c) (le : T ⊆ S) : Cyc T r c := fun s hs => h s (hs.mono le)
theorem Cyc.congr (h : Cyc S r c) (e : ∀ s, IsListOfLengthIn S r s → c' s = c s) : Cyc S r c' :=
  fun s hs => (cob_congr fun t a b => e t (hs.face a b)).trans (h s hs)
theorem Cyc.cone (h : Cyc S r c) (hx : x ∈ S) (s) (hs : IsListOfLengthIn S r s) : c s = cob (fun t => c (x :: t)) s :=
  sub_eq_zero.1 (h _ (hs.cons hx))

theorem exists_trunc (G : List I → AddSubgroup A) (c : List I → A) : ∃ b : List I → A, (∀ s, b s ∈ G s) ∧ ∀ s, c s ∈ G s → b s = c s := by
  classical
  exact ⟨fun s => if c s ∈ G s then c s else 0, fun s => by dsimp only; split_ifs <;> simp [*], fun s h => if_pos h⟩

theorem Bd.of (h1 : ∀ s, s.length + 1 = r → (∀ x ∈ s, x ∈ S) → b s ∈ G s) (h2 : ∀ s, IsListOfLengthIn S r s → c s = cob b s) : Bd S G r c :=
  let ⟨b', m, e⟩ := exists_trunc G b
  ⟨b', m, fun s hs => (h2 s hs).trans (cob_congr fun t a l => (e t (h1 t (l.trans hs.1) fun x hx => hs.2 x (a hx))).symm)⟩

theorem Bd.congr (h : Bd S G r c) (e : ∀ s, IsListOfLengthIn S r s → c s = c' s) : Bd S G r c' :=
  h.imp fun _ h => ⟨h.1, fun s hs => e s hs ▸ h.2 s hs⟩
theorem Bd.mono (h : Bd S G r c) (le : ∀ s, (∀ x ∈ s, x ∈ S) → G s ≤ G' s) : Bd S G' r c :=
  h.elim fun _ h => .of (fun s _ hs => le s hs (h.1 s)) h.2
theorem Bd.zero : Bd S G r 0 := ⟨fun _ => 0, fun _ => zero_mem _, by simp⟩
theorem Bd.map (h : Bd S G r c) (f : A →+ A) (hf : ∀ s, ∀ a ∈ G s, f a ∈ G s) : Bd S G r fun s => f (c s) :=
  h.elim fun b h => ⟨fun s => f (b s), fun s => hf _ _ (h.1 s), fun s hs => by rw [← map_cob, ← h.2 s hs]⟩

theorem Exact.bd (h : Exact S G r) (hc : ∀ s, IsListOfLengthIn S r s → c s ∈ G s) (z : Cyc S r c) : Bd S G r c :=
  let ⟨b, m, e⟩ := exists_trunc G c
  (h b m (z.congr fun s hs => e s (hc s hs))).congr fun s hs => e s (hc s hs)

def Split (S T : Set I) (G : List I → AddSubgroup A) (i j : ℕ) (c : List I → List I → A) : Prop :=
  ∃ a b : List I → List I → A, (∀ s t, a s t ∈ G (s ++ t)) ∧ (∀ s t, b s t ∈ G (s ++ t)) ∧
    ∀ s t, IsListOfLengthIn S i s → IsListOfLengthIn T j t → c s t = cob (fun s => a s t) s + cob (b s) t

theorem bd_choose {K : Type} {P : K → Prop} {G : K → List I → AddSubgroup A} {c : K → List I → A} (h : ∀ k, P k → Bd S (G k) r (c k)) :
    ∃ b : K → List I → A, (∀ k s, b k s ∈ G k s) ∧ ∀ k, P k → ∀ s, IsListOfLengthIn S r s → c k s = cob (b k) s := by
  have (k : K) : ∃ b : List I → A, (∀ s, b s ∈ G k s) ∧ (P k → ∀ s, IsListOfLengthIn S r s → c k s = cob b s) := by
    by_cases e : P k
    exacts [(h k e).imp fun _ h => ⟨h.1, fun _ => h.2⟩, ⟨0, by simp [e]⟩]
  choose b h1 h2 using this
  exact ⟨b, h1, h2⟩

theorem Split.bd {c : List I → List I → A} (h : Split S T G i 0 c) : Bd S G i (c · []) :=
  let ⟨a, _, m, _, e⟩ := h; ⟨(a · []), fun s => by simpa using m s [], fun s hs => by simpa using e s [] hs⟩

theorem cob_append' (c : List I → A) (t s : List I) :
    cob c (t ++ s) = cob (fun t => c (t ++ s)) t + (-1 : ℤ) ^ t.length • cob (fun s => c (t ++ s)) s := by
  induction t generalizing c with
  | nil => simp
  | cons x t ih => simp [cob_cons, ih, pow_succ]; abel

variable (hG : ∀ ⦃s t⦄, s ⊆ t → G s ≤ G t)
include hG

theorem Split.zero {c : List I → List I → A} (h : Bd T G j (c [])) : Split S T G 0 j c :=
  let ⟨b, m, e⟩ := h; ⟨0, fun _ => b, by simp, fun s t => hG (by simp) (m t), fun s t hs ht => by simp [in_zero.1 hs, e t ht]⟩

theorem Split.step {c e : List I → List I → A} (h : Split S T G i (j + 1) e) (hc : ∀ s t, c s t ∈ G (s ++ t))
    (eq : ∀ t, IsListOfLengthIn T (j + 1) t → ∀ s, IsListOfLengthIn S (i + 1) s → cob (c s) t = cob (fun s => e s t) s)
    (row : ∀ s, IsListOfLengthIn S (i + 1) s → Exact T (fun t => G (s ++ t)) j) : Split S T G (i + 1) j c := by
  obtain ⟨a, b, -, m, h⟩ := h
  obtain ⟨b', m', h'⟩ := bd_choose fun s hs => row s hs (fun t => c s t - cob (fun s => b s t) s)
    (fun t => sub_mem (hc s t) (cob_mem fun u hu _ => hG (by grind) (m u t))) fun t ht => by
      rw [cob_sub, eq t ht s hs, cob_congr fun u hu l => h u t (hs.face hu l) ht, cob_add, cob_cob, cob_comm]; simp
  exact ⟨b, b', m, m', fun s t hs ht => by rw [← h' s hs t ht]; simp⟩

theorem Bd.extend (le : T ⊆ S) (row : ∀ i s, IsListOfLengthIn S (i + 1) s → ∀ j < r, Exact T (fun t => G (s ++ t)) j)
    (hc : ∀ s, c s ∈ G s) (z : Cyc S r c) (h : Bd T G r c) : Bd S G r c := by
  suffices ∀ i j, i + j = r → ∀ m : ℤ, Split S T G i j fun s t => m • c (t ++ s) by simpa using (this r 0 rfl 1).bd
  intro i
  induction i with
  | zero => rintro j rfl m; exact .zero hG (by simpa using h.map (zsmulAddGroupHom m) fun _ _ h => zsmul_mem h _)
  | succ i ih =>
    refine fun j e m => (ih (j + 1) (by omega) (m * (-1) ^ j)).step hG (fun s t => zsmul_mem (hG (by simp) (hc _)) _)
      (fun t ht s hs => ?_) fun s hs => row i s hs j (by omega)
    have := z (t ++ s) ⟨by simp [ht.1, hs.1]; omega, List.forall_mem_append.2 ⟨(ht.mono le).2, hs.2⟩⟩
    rw [cob_append', ht.1, add_eq_zero_iff_eq_neg] at this
    rw [cob_smul, cob_smul, this]; module

theorem split (acy : ∀ c : List I → A, (∀ s, c s ∈ G s) → Cyc T r c → Bd T G r (C • c))
    (row : ∀ i s, IsListOfLengthIn S (i + 1) s → ∀ j, Exact T (fun t => G (s ++ t)) j)
    (col : ∀ j t, IsListOfLengthIn T (j + 1) t → ∀ i < d, Exact S (fun s => G (t ++ s)) i) (hi : i ≤ d) (e : i + j = r)
    (c : List I → List I → A) (hc : ∀ s t, c s t ∈ G (s ++ t))
    (h : ∀ t, IsListOfLengthIn T (j + 1) t → Bd S (fun s => G (t ++ s)) i fun s => cob (c s) t) : Split S T G i j fun s t => C • c s t := by
  induction i generalizing j c with
  | zero =>
    obtain rfl : j = r := by omega
    exact .zero hG (acy _ (hc []) fun t ht => (h t ht).elim fun _ h => h.2 [] (by simp))
  | succ i ih =>
    obtain ⟨b, m, hb⟩ := bd_choose h
    refine (ih (j := j + 1) (by omega) (by omega) (fun s t => b t s) (fun s t => hG (by simp) (m t s)) fun t ht => ?_).step hG
      (fun s t => nsmul_mem (hc s t) _) (fun t ht s hs => by rw [cob_smul, cob_smul, hb t ht s hs]) fun s hs => row i s hs j
    refine col _ t ht i hi _ (fun s => cob_mem fun u hu _ => hG (by grind) (m u s)) fun s hs => ?_
    rw [cob_comm, ← cob_congr fun u hu l => hb u (ht.face hu l) s hs, cob_cob]

end ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
