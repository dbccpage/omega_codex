import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.LocalCohomology.DiagramChase
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
open Z.K
variable {I A : Type} [AddCommGroup A] {P S T : Set I} {G G' : List I → AddSubgroup A} {r i j d C : ℕ} {c : List I → A} {s t : List I}

def Mono (P : Set I) (G : List I → AddSubgroup A) : Prop := ∀ ⦃s t⦄, (∀ x ∈ t, x ∈ P) → s ⊆ t → G s ≤ G t

theorem all_append (hs : ∀ x ∈ s, x ∈ P) (ht : ∀ x ∈ t, x ∈ P) : ∀ x ∈ s ++ t, x ∈ P := List.forall_mem_append.2 ⟨hs, ht⟩

theorem Mono.exists (h : Mono P G) : ∃ G' : List I → AddSubgroup A, (∀ ⦃s t⦄, s ⊆ t → G' s ≤ G' t) ∧ ∀ s, (∀ x ∈ s, x ∈ P) → G s = G' s := by
  classical
  exact ⟨fun s => G (s.filter (· ∈ P)), fun s t le => h (by simp) (List.filter_subset _ le),
    fun s hs => congrArg G (List.filter_eq_self.2 (by simpa)).symm⟩

theorem Exact.congr (h : Exact S G r) (e : ∀ s, (∀ x ∈ s, x ∈ S) → G s = G' s) : Exact S G' r :=
  fun _ m z => (h.bd (fun s hs => (e s hs.2).ge (m s)) z).mono fun s hs => (e s hs).le

theorem Bd.extend' (hG : Mono S G) (le : T ⊆ S) (row : ∀ i s, IsListOfLengthIn S (i + 1) s → ∀ j < r, Exact T (fun t => G (s ++ t)) j)
    (hc : ∀ s, IsListOfLengthIn S r s → c s ∈ G s) (z : Cyc S r c) (h : Bd T G r c) : Bd S G r c := by
  obtain ⟨G', mo, e⟩ := hG.exists
  obtain ⟨b, m, eb⟩ := exists_trunc G' c
  replace eb (s) (hs : IsListOfLengthIn S r s) := eb s ((e s hs.2).le (hc s hs))
  exact ((Bd.extend mo le (fun i s hs j hj => (row i s hs j hj).congr fun t ht => e _ (all_append hs.2 fun x h => le (ht x h)))
    m (z.congr eb) ((h.congr fun s hs => (eb s (hs.mono le)).symm).mono fun s hs => (e s fun x h => le (hs x h)).le)).congr eb).mono
    fun s hs => (e s hs).ge

structure Setup (P S T : Set I) (G : List I → AddSubgroup A) (d C : ℕ) : Prop where
  mono : Mono P G
  S_le : S ⊆ P
  T_le : T ⊆ P
  acy : ∀ r (c : List I → A), (∀ s, IsListOfLengthIn T r s → c s ∈ G s) → Cyc T r c → Bd T G r (C • c)
  row : ∀ i s, IsListOfLengthIn P (i + 1) s → ∀ j, Exact T (fun t => G (s ++ t)) j
  col : ∀ j t, IsListOfLengthIn P (j + 1) t → ∀ i < d, Exact S (fun s => G (t ++ s)) i

theorem Setup.split (h : Setup P S T G d C) (hi : i ≤ d) (c : List I → List I → A) (hc : ∀ s t, IsListOfLengthIn S i s → IsListOfLengthIn T j t → c s t ∈ G (s ++ t))
    (z : ∀ t, IsListOfLengthIn T (j + 1) t → Bd S (fun s => G (t ++ s)) i fun s => cob (c s) t) : Split S T G i j fun s t => C • c s t := by
  obtain ⟨G', mo, e⟩ := h.mono.exists
  have hS {s : List I} (hs : ∀ x ∈ s, x ∈ S) (x) (m : x ∈ s) := h.S_le (hs x m)
  have hT {s : List I} (hs : ∀ x ∈ s, x ∈ T) (x) (m : x ∈ s) := h.T_le (hs x m)
  choose c' m ec using fun s => exists_trunc (fun t => G' (s ++ t)) (c s)
  replace ec (s t) (hs : IsListOfLengthIn S i s) (ht : IsListOfLengthIn T j t) := ec s t ((e _ (all_append (hS hs.2) (hT ht.2))).le (hc s t hs ht))
  obtain ⟨a, b, ha, hb, eq⟩ := CechLocalCohomology.split mo (S := S)
    (fun c m z => (h.acy _ c (fun s hs => (e s (hT hs.2)).ge (m s)) z).mono fun s hs => (e s (hT hs)).le)
    (fun i s hs j => (h.row i s (hs.mono h.S_le) j).congr fun t ht => e _ (all_append (hS hs.2) (hT ht)))
    (fun j t ht i hi => (h.col j t (ht.mono h.T_le) i hi).congr fun s hs => e _ (all_append (hT ht.2) (hS hs))) hi rfl c' m
    fun t ht => ((z t ht).mono fun s hs => (e _ (all_append (hT ht.2) (hS hs))).le).congr fun s hs =>
      cob_congr fun u a b => (ec s u hs (ht.face a b)).symm
  choose a' a1 a2 using fun s => exists_trunc (fun t => G (s ++ t)) (a s)
  choose b' b1 b2 using fun s => exists_trunc (fun t => G (s ++ t)) (b s)
  refine ⟨a', b', a1, b1, fun s t hs ht => ((congrArg _ (ec s t hs ht).symm).trans (eq s t hs ht)).trans (congrArg₂ _ ?_ ?_)⟩
  · exact cob_congr fun u le _ => (a2 u t ((e _ (all_append (fun x m => hS hs.2 x (le m)) (hT ht.2))).ge (ha u t))).symm
  · exact cob_congr fun u le _ => (b2 s u ((e _ (all_append (hS hs.2) fun x m => hT ht.2 x (le m))).ge (hb s u))).symm

theorem Setup.bd (h : Setup P S T G d C) (hi : i ≤ d) (hc : ∀ s, IsListOfLengthIn S i s → c s ∈ G s) (z : ∀ x ∈ P, Bd S (fun s => G (x :: s)) i c) :
    Bd S G i (C • c) :=
  (h.split (j := 0) hi (fun s _ => c s) (fun s t hs ht => by simpa [in_zero.1 ht] using hc s hs) fun t ht => by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 ht.1
    simpa [cob_cons] using z x (h.T_le (ht.2 x (by simp)))).bd

theorem Setup.exists_cyc (h : Setup P S T G d C) {x : I} (hx : x ∈ T) (le : T ⊆ insert x S) (hc : ∀ s, IsListOfLengthIn S d s → c s ∈ G (x :: s))
    (z : Cyc S d c) : ∃ b : List I → A, (∀ s, b s ∈ G s) ∧ Cyc S d b ∧ Bd S (fun s => G (s ++ [x])) d (b - C • c) := by
  classical
  obtain ⟨a, b, ha, hb, e⟩ := h.split (j := 1) le_rfl (fun s t => if t = [x] then c s else 0)
    (fun s t hs ht => by
      split_ifs with e
      exacts [h.mono (all_append (hs.mono h.S_le).2 (ht.mono h.T_le).2) (by simp [e]) (hc s hs), zero_mem _])
    fun t ht => by
      have key (u) (hu : u ∈ t) (ne : u ≠ x) (hx : x ∈ t) : Bd S (fun s => G (t ++ s)) d c :=
        have m := (le (ht.2 u hu)).resolve_left ne
        .of (fun s l hs => h.mono (all_append (ht.mono h.T_le).2 fun x m => h.S_le (hs x m)) (by simp [hu, hx])
          (hc (u :: s) (l ▸ IsListOfLengthIn.cons ⟨rfl, hs⟩ m))) (z.cone m)
      obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 ht.1
      by_cases hu : u = x <;> by_cases hv : v = x
      · exact Bd.zero.congr (by simp [cob_cons, hu, hv])
      · exact ((key v (by simp) hv (by simp [hu])).map negAddMonoidHom fun _ _ => neg_mem).congr (by simp [cob_cons, hu, hv])
      · exact (key u (by simp) hu (by simp [hv])).congr (by simp [cob_cons, hu, hv])
      · exact Bd.zero.congr (by simp [cob_cons, hu, hv])
  replace e (s) (hs : IsListOfLengthIn S d s) : b s [] = C • c s - cob (a · [x]) s :=
    eq_sub_of_add_eq' (by simpa [cob_cons] using (e s [x] hs ⟨rfl, by simpa⟩).symm)
  exact ⟨(b · []), fun s => by simpa using hb s [], .congr (fun s hs => by simp [cob_sub, cob_smul, z s hs]) e,
    (-a · [x]), fun s => neg_mem (ha _ _), fun s hs => by simp [e s hs, cob_neg]⟩

end ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
