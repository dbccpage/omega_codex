import ForkQuotientClasses

namespace Owe200.ForkSets.Quotients

open ConLeche ConLeche.SetTheory ConLeche.SetModel
universe u
variable {V : Type u} [SetTheory V]
noncomputable section

/-- The bound for witnesses of classes is small. At sort zero its only
    possible member is the proof point. -/
def bound (n : Nat) (A : Value V) : V :=
  if n = 0 then unitSet else image (kpair empty) (power (roots A))

theorem token_mem (n : Nat) (A R a : Value V) : token n A R a ∈ˢ bound n A := by
  by_cases zero : n = 0
  · simpa only [token, bound, if_pos zero] using (pt_mem_unitSet (V := V))
  · simp only [token, bound, if_neg zero]
    exact mem_image.mpr ⟨rootClass A R a, mem_power_iff_subset.mpr sep_subset, rfl⟩

/-- Separate only classes represented by a common root section over
    these two leaf classes. A class appearing at each leaf alone need
    not have a root representative. -/
def common (n : Nat) (A R : Value V) (l r : V) : V :=
  sep (bound n A) fun w => ∃ a, Member a A ∧ make n A R a = ⟨l,r,w⟩

theorem common_mem {n : Nat} {A R : Value V} {l r w : V} :
    w ∈ˢ common n A R l r ↔ ∃ a, Member a A ∧ make n A R a = ⟨l,r,w⟩ := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · rintro ⟨a,ha,same⟩
    refine mem_sep.mpr ⟨?_,a,ha,same⟩
    have eq : token n A R a = w := congrArg Value.witness same
    exact eq ▸ token_mem n A R a

theorem common_small {n : Nat} {A R : Value V} (small : Member A (sort n)) (l r : V) :
    common n A R l r ∈ˢ univ n := by
  by_cases zero : n = 0
  · subst n
    rw [univ_zero]
    apply mem_univZero.mpr
    exact (sep_subset : common 0 A R l r ⊆ˢ bound 0 A)
  · have closed := tg_isTGUniverse (V := V) zero
    have rootBound := roots_small zero small
    have b : bound n A ∈ˢ tg n := by
      simp only [bound, if_neg zero]
      exact closed.image_mem (closed.power_mem rootBound) fun x hx =>
        closed.kpair_mem rootBound (closed.empty_mem rootBound) (closed.transitive (closed.power_mem rootBound) hx)
    refine mem_univ_of_tg_strict (closed.mem_of_subset_mem b sep_subset) (strict_of_kpairs ?_)
    intro z hz
    have hz' : z ∈ˢ bound n A := sep_subset _ hz
    simp only [bound, if_neg zero] at hz'
    obtain ⟨x,_,hx⟩ := mem_image.mp hz'
    exact ⟨_,_,hx⟩

def carrier (n : Nat) (A R : Value V) : Value V :=
  let L := quotSet n A.left R.left
  let S := quotSet n A.right R.right
  ⟨L, S, pairLam L S (common n A R)⟩

theorem carrier_small {n : Nat} {A R : Value V} (small : Member A (sort n)) :
    Member (carrier n A R) (sort n) := by
  have l := quotSet_mem_univ (R := R.left) small.left
  have r := quotSet_mem_univ (R := R.right) small.right
  refine ⟨l,r,?_⟩
  dsimp only [carrier]
  rw [fibre_sort l r]
  exact pair_intro (fun a _ b _ => common_small small a b) (fun _ _ _ _ => IsTy_univ n)

theorem make_mem {n : Nat} {A R a : Value V} (ha : Member a A) : Member (make n A R a) (carrier n A R) := by
  have l := quotClass_mem (u := n) (R := R.left) ha.left
  have r := quotClass_mem (u := n) (R := R.right) ha.right
  refine ⟨l,r,?_⟩
  change _ ∈ˢ pairApp (pairLam _ _ (common n A R)) _ _
  dsimp only [make]
  rw [pair_beta l r]
  exact common_mem.mpr ⟨a,ha,rfl⟩

theorem make_surj {n : Nat} {A R q : Value V} (hq : Member q (carrier n A R)) :
    ∃ a, Member a A ∧ make n A R a = q := by
  have w := hq.witness
  change _ ∈ˢ pairApp (pairLam _ _ (common n A R)) _ _ at w
  have l : q.left ∈ˢ quotSet n A.left R.left := hq.left
  have r : q.right ∈ˢ quotSet n A.right R.right := hq.right
  rw [pair_beta l r] at w
  exact common_mem.mp w

#print axioms carrier_small
#print axioms make_mem
#print axioms make_surj

end
end Owe200.ForkSets.Quotients
