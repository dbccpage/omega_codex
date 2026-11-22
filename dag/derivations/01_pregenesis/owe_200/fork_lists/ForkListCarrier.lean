import FiniteListCodes

namespace Owe200.ForkSets.Lists

open ConLeche ConLeche.SetTheory ConLeche.SetModel
universe u
variable {V : Type u} [SetTheory V]
noncomputable section

def elements (A : Value V) (xs : List (Value V)) : Prop := ∀ x ∈ xs, Member x A

def represent (xs : List (Value V)) : Value V :=
  ⟨encode (xs.map Value.left),encode (xs.map Value.right),encode (xs.map Quotients.pack)⟩

theorem represent_injective {xs ys : List (Value V)} (h : represent xs = represent ys) : xs = ys := by
  suffices injective : ∀ as bs : List (Value V), as.map Quotients.pack = bs.map Quotients.pack → as = bs from
    injective xs ys (encode_injective (congrArg Value.witness h))
  intro as
  induction as with
  | nil => intro bs same; cases bs <;> simp_all
  | cons a as ih =>
    intro bs same
    cases bs with
    | nil => cases same
    | cons b bs =>
      have both := List.cons.inj same
      rw [Quotients.pack_inj both.1,ih bs both.2]

def common (A : Value V) (l r : V) : V :=
  sep (words (Quotients.roots A)) fun w => ∃ xs, elements A xs ∧ represent xs = ⟨l,r,w⟩

private theorem word_of_map {D : Type u} {A : V} (p : D → V) (xs : List D) (all : ∀ x ∈ xs, p x ∈ˢ A) :
    encode (xs.map p) ∈ˢ words A := by
  refine mem_words.mpr ⟨_,?_,rfl⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact all x hx

theorem common_mem {A : Value V} {l r w : V} :
    w ∈ˢ common A l r ↔ ∃ xs, elements A xs ∧ represent xs = ⟨l,r,w⟩ := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · rintro ⟨xs,all,h⟩
    refine mem_sep.mpr ⟨?_,xs,all,h⟩
    have eq : encode (xs.map Quotients.pack) = w := congrArg Value.witness h
    exact eq ▸ word_of_map Quotients.pack xs (fun x hx => Quotients.pack_mem (all x hx))

theorem common_small {n : Nat} {A : Value V} (small : Member A (sort (n+1))) (l r : V) :
    common A l r ∈ˢ univ (n+1) := by
  have c := tg_isTGUniverse (V := V) (Nat.succ_ne_zero n)
  have bound := words_small (Quotients.roots_small (Nat.succ_ne_zero n) small)
  refine mem_univ_of_tg_strict (c.mem_of_subset_mem (mem_tg_of_mem_univ bound) sep_subset) (strict_of_kpairs ?_)
  intro w hw
  obtain ⟨xs,_,same⟩ := common_mem.mp hw
  have eq : encode (xs.map Quotients.pack) = w := congrArg Value.witness same
  rw [← eq]
  cases xs <;> exact ⟨_,_,rfl⟩

def carrier (A : Value V) : Value V :=
  ⟨words A.left,words A.right,pairLam (words A.left) (words A.right) (common A)⟩

theorem carrier_small {n : Nat} {A : Value V} (small : Member A (sort (n+1))) :
    Member (carrier A) (sort (n+1)) := by
  have l := words_small (mem_tg_of_mem_univ small.left)
  have r := words_small (mem_tg_of_mem_univ small.right)
  refine ⟨l,r,?_⟩
  dsimp only [carrier]; rw [fibre_sort l r]
  exact pair_intro (fun a _ b _ => common_small small a b) (fun _ _ _ _ => IsTy_univ _)

theorem represented {A : Value V} {xs : List (Value V)} (all : elements A xs) : Member (represent xs) (carrier A) := by
  have l := word_of_map Value.left xs (fun x hx => (all x hx).left)
  have r := word_of_map Value.right xs (fun x hx => (all x hx).right)
  refine ⟨l,r,?_⟩
  change _ ∈ˢ pairApp (pairLam _ _ (common A)) (encode (xs.map Value.left)) (encode (xs.map Value.right))
  rw [pair_beta l r]
  exact common_mem.mpr ⟨xs,all,rfl⟩

theorem has_list {A q : Value V} (hq : Member q (carrier A)) : ∃ xs, elements A xs ∧ represent xs = q := by
  have w := hq.witness
  have l : q.left ∈ˢ words A.left := hq.left
  have r : q.right ∈ˢ words A.right := hq.right
  change _ ∈ˢ pairApp (pairLam _ _ (common A)) q.left q.right at w
  rw [pair_beta l r] at w
  exact common_mem.mp w

def nilValue : Value V := represent []
def consValue (x t : Value V) : Value V := ⟨prepend x.left t.left,prepend x.right t.right,prepend (Quotients.pack x) t.witness⟩

theorem represent_cons (x : Value V) (xs : List (Value V)) :
    represent (x::xs) = consValue x (represent xs) := rfl

theorem nil_mem (A : Value V) : Member nilValue (carrier A) := represented (by simp [elements])
theorem cons_mem {A x t : Value V} (hx : Member x A) (ht : Member t (carrier A)) : Member (consValue x t) (carrier A) := by
  obtain ⟨xs,all,rfl⟩ := has_list ht
  rw [← represent_cons]
  exact represented (by simpa [elements] using And.intro hx all)

theorem leaf_nil_mem (A : V) : emptyCode ∈ˢ words A := mem_words.mpr ⟨[],by simp [AllIn],rfl⟩
theorem leaf_cons_mem {A x t : V} (hx : x ∈ˢ A) (ht : t ∈ˢ words A) : prepend x t ∈ˢ words A := by
  obtain ⟨xs,all,rfl⟩ := mem_words.mp ht
  exact mem_words.mpr ⟨x::xs,all_cons.mpr ⟨hx,all⟩,rfl⟩

#print axioms represent_injective
#print axioms carrier_small
#print axioms has_list
#print axioms cons_mem

end
end Owe200.ForkSets.Lists
