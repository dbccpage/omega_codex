namespace HC3Audit

abbrev Assoc (W : Type) := Bool → Bool → Bool → W

def TriangleXor {W : Type} (i : W) (a : Assoc W) : Prop :=
  ∀ x z : Bool, a x false z = i

-- Use only requirements of part 1.  The identity is isoOfBit false.
structure Codec (W : Type) where
  isoOfBit : Bool → W
  bitOfIso : W → Bool
  read_iso : ∀ b, bitOfIso (isoOfBit b) = b
  iso_read : ∀ k, isoOfBit (bitOfIso k) = k

abbrev Normal {W : Type} (s : Codec W) :=
  {a : Assoc W // TriangleXor (s.isoOfBit false) a}

structure Four where
  ff : Bool
  ft : Bool
  tf : Bool
  tt : Bool
  deriving DecidableEq

def fourAt (q : Four) : Bool → Bool → Bool
  | false, false => q.ff
  | false, true  => q.ft
  | true,  false => q.tf
  | true,  true  => q.tt

def pack {W : Type} (s : Codec W) (n : Normal s) : Four :=
  ⟨s.bitOfIso (n.val false true false), s.bitOfIso (n.val false true true),
   s.bitOfIso (n.val true true false), s.bitOfIso (n.val true true true)⟩

def unpack {W : Type} (s : Codec W) (q : Four) : Normal s :=
  ⟨fun x y z => if y then s.isoOfBit (fourAt q x z) else s.isoOfBit false,
   by intro x z; rfl⟩

theorem pack_unpack {W : Type} (s : Codec W) (q : Four) :
    pack s (unpack s q) = q := by
  cases q
  simp [pack, unpack, fourAt, s.read_iso]

theorem unpack_pack {W : Type} (s : Codec W) (n : Normal s) :
    unpack s (pack s n) = n := by
  apply Subtype.ext
  funext x y z
  cases y with
  | false => exact (n.property x z).symm
  | true => cases x <;> cases z <;> exact s.iso_read _

def allFour : List Four := do
  let a ← [false, true]
  let b ← [false, true]
  let c ← [false, true]
  let d ← [false, true]
  pure (Four.mk a b c d)

private theorem four_complete (q : Four) : q ∈ allFour := by
  cases q with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem map_distinct {A B : Type} (f : A → B) (g : B → A)
    (h : ∀ a, g (f a) = a) (xs : List A) (d : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    cases d with
    | cons hn ht =>
      apply List.Pairwise.cons
      · intro b hb he
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
        have hau : a = u := by
          simpa only [h] using congrArg g he
        exact hn u hu hau
      · exact ih ht

def normalList {W : Type} (s : Codec W) : List (Normal s) :=
  allFour.map (unpack s)

theorem triangle_census {W : Type} (s : Codec W) :
    (∀ n : Normal s, n ∈ normalList s) ∧
    (normalList s).Nodup ∧
    (normalList s).length = 16 ∧ (normalList s).length ≠ 64 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact List.mem_map.mpr ⟨pack s n, four_complete _, unpack_pack s n⟩
  · exact map_distinct (unpack s) (pack s) (pack_unpack s) allFour (by decide)
  · have h : allFour.length = 16 ∧ allFour.length ≠ 64 := by decide
    simpa only [normalList, List.length_map] using h

def table (a b c d e f g h : Bool) : Assoc Bool
  | false, false, false => a
  | false, false, true  => b
  | false, true,  false => c
  | false, true,  true  => d
  | true,  false, false => e
  | true,  false, true  => f
  | true,  true,  false => g
  | true,  true,  true  => h

abbrev PentagonBit (t : Assoc Bool) : Prop :=
  ∀ w x y z : Bool,
    (t (w ^^ x) y z ^^ t w x (y ^^ z)) =
    (t x y z ^^ (t w (x ^^ y) z ^^ t w x y))

private instance allBoolDec (p : Bool → Prop) [d : DecidablePred p] :
    Decidable (∀ x, p x) :=
  match d false, d true with
  | .isTrue hf, .isTrue ht => .isTrue (fun x => by
      cases x with
      | false => exact hf
      | true => exact ht)
  | .isFalse hf, _ => .isFalse (fun h => hf (h false))
  | _, .isFalse ht => .isFalse (fun h => ht (h true))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pentagon_shape :
    ∀ a b c d e f g h : Bool,
      PentagonBit (table a b c d e f g h) ↔
        a = false ∧ c = false ∧ d = b ∧ g = e ∧ f = (b ^^ e) := by
  decide

end HC3Audit

#check HC3Audit.pack_unpack
#print axioms HC3Audit.pack_unpack
#check HC3Audit.unpack_pack
#print axioms HC3Audit.unpack_pack
#check HC3Audit.triangle_census
#print axioms HC3Audit.triangle_census
#check HC3Audit.pentagon_shape
#print axioms HC3Audit.pentagon_shape
