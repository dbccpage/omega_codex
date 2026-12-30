import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.Statement

namespace PadicSections
namespace G
namespace BackAndForthProof

open Classical

noncomputable section

structure D (X X' : Type) where
  cl : Finset X → Set X
  cl' : Finset X' → Set X'
  hcl : ∀ s, (cl s).Countable
  countableClosureRight : ∀ s, (cl' s).Countable
  R : List X → List X' → Prop
  h0 : R [] []
  fo : ∀ z z', R z z' → z.Nodup → z'.Nodup → ∀ x, x ∉ z → ∃ x', x' ∉ z' ∧ R (z ++ [x]) (z' ++ [x'])
  ba : ∀ z z', R z z' → z.Nodup → z'.Nodup → ∀ x', x' ∉ z' → ∃ x, x ∉ z ∧ R (z ++ [x]) (z' ++ [x'])

variable {X X' : Type}

structure BackAndForthStage (d : D X X') where
  l : List X
  l' : List X'
  hR : d.R l l'
  hn : l.Nodup
  hn' : l'.Nodup

def newPt {Y : Type} [Infinite Y] (l : List Y) : Y := (Infinite.exists_notMem_finset l.toFinset).choose

lemma newPt_not_mem {Y : Type} [Infinite Y] (l : List Y) : newPt l ∉ l := by
  have := (Infinite.exists_notMem_finset l.toFinset).choose_spec
  simpa [newPt] using this

def pick {Y : Type} [Infinite Y] (l : List Y) (o : Option Y) : Y :=
  match o with
  | some x => if x ∈ l then newPt l else x
  | none => newPt l

lemma pick_not_mem {Y : Type} [Infinite Y] (l : List Y) (o : Option Y) : pick l o ∉ l := by
  cases o with
  | none => exact newPt_not_mem l
  | some x =>
    show (if x ∈ l then newPt l else x) ∉ l
    split_ifs with h
    · exact newPt_not_mem l
    · exact h

lemma pick_some {Y : Type} [Infinite Y] (l : List Y) (x : Y) (h : x ∉ l) : pick l (some x) = x := by
  simp [pick, h]

def closureEnumeration {Y : Type} (cl : Finset Y → Set Y) (hcl : ∀ s, (cl s).Countable) (t : Finset Y) (c : ℕ) :
    Option Y :=
  (@Encodable.decode (cl t) (hcl t).toEncodable c).map Subtype.val

lemma exists_closureEnumeration_eq_some {Y : Type} (cl : Finset Y → Set Y) (hcl : ∀ s, (cl s).Countable) (t : Finset Y)
    (y : Y) (hy : y ∈ cl t) : ∃ c, closureEnumeration cl hcl t c = some y := by
  let _ := (hcl t).toEncodable
  refine ⟨Encodable.encode (⟨y, hy⟩ : cl t), ?_⟩
  simp [closureEnumeration, Encodable.encodek]

lemma nodup_snoc {Y : Type} {l : List Y} {x : Y} (h : l.Nodup) (hx : x ∉ l) : (l ++ [x]).Nodup :=
  List.nodup_append_comm.2 (by simpa using List.Nodup.cons hx h)

def forthStep (d : D X X') (s : BackAndForthStage d) (x : X) (hx : x ∉ s.l) : BackAndForthStage d :=
  have h := d.fo s.l s.l' s.hR s.hn s.hn' x hx
  { l := s.l ++ [x], l' := s.l' ++ [h.choose], hR := h.choose_spec.2,
    hn := nodup_snoc s.hn hx, hn' := nodup_snoc s.hn' h.choose_spec.1 }

def backStep (d : D X X') (s : BackAndForthStage d) (x' : X') (hx : x' ∉ s.l') : BackAndForthStage d :=
  have h := d.ba s.l s.l' s.hR s.hn s.hn' x' hx
  { l := s.l ++ [h.choose], l' := s.l' ++ [x'], hR := h.choose_spec.2,
    hn := nodup_snoc s.hn h.choose_spec.1, hn' := nodup_snoc s.hn' hx }

variable [Infinite X] [Infinite X']

def stage (d : D X X') (k : ℕ) (s : BackAndForthStage d) : BackAndForthStage d :=
  if k % 2 = 0 then
    forthStep d s (pick s.l (closureEnumeration d.cl d.hcl (s.l.take (k / 2).unpair.1).toFinset (k / 2).unpair.2))
      (pick_not_mem _ _)
  else
    backStep d s (pick s.l' (closureEnumeration d.cl' d.countableClosureRight (s.l'.take (k / 2).unpair.1).toFinset (k / 2).unpair.2))
      (pick_not_mem _ _)

def st (d : D X X') : ℕ → BackAndForthStage d
  | 0 => ⟨[], [], d.h0, List.nodup_nil, List.nodup_nil⟩
  | k + 1 => stage d k (st d k)

lemma stage_l (d : D X X') (k : ℕ) (s : BackAndForthStage d) : ∃ x, (stage d k s).l = s.l ++ [x] := by
  unfold stage; split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

lemma stage_l' (d : D X X') (k : ℕ) (s : BackAndForthStage d) : ∃ x, (stage d k s).l' = s.l' ++ [x] := by
  unfold stage; split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

lemma len (d : D X X') (k : ℕ) : (st d k).l.length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x, hx⟩ := stage_l d k (st d k)
    show (stage d k (st d k)).l.length = _
    rw [hx]; simp [ih]

lemma len' (d : D X X') (k : ℕ) : (st d k).l'.length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x, hx⟩ := stage_l' d k (st d k)
    show (stage d k (st d k)).l'.length = _
    rw [hx]; simp [ih]

lemma pfx (d : D X X') {k m : ℕ} (h : k ≤ m) : (st d k).l <+: (st d m).l := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    obtain ⟨x, hx⟩ := stage_l d m (st d m)
    show _ <+: (stage d m (st d m)).l
    rw [hx]; exact ih.trans (List.prefix_append _ _)

lemma stage_right_prefix_of_le (d : D X X') {k m : ℕ} (h : k ≤ m) : (st d k).l' <+: (st d m).l' := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    obtain ⟨x, hx⟩ := stage_l' d m (st d m)
    show _ <+: (stage d m (st d m)).l'
    rw [hx]; exact ih.trans (List.prefix_append _ _)

end

end BackAndForthProof
end G
end PadicSections
