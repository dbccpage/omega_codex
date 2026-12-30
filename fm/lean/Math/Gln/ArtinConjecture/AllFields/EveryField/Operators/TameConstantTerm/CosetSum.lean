import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cube
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.EF.Op.Tm
variable {G G' M M' R ι : Type} [AddCommGroup G] [AddCommGroup G'] [AddCommGroup M] [AddCommGroup M'] [CommRing R] {H H' : AddSubgroup G} {f g : G → M} {m m' : M}

def HasCosetSum (H : AddSubgroup G) (f : G → M) (m : M) : Prop := ∃ F : G ⧸ H →₀ M, (∀ x, f x = F x) ∧ (F.sum fun _ c => c) = m

namespace HasCosetSum

theorem eq (h : HasCosetSum H f m) {Δ} (e : .closure Δ = H) : cosetSum Δ f = m := by
  obtain ⟨F, h, rfl⟩ := h
  subst e
  simp only [cosetSum, h, QuotientAddGroup.out_eq']
  exact finsum_eq_sum_of_support_subset _ (by simp)

theorem unique (h : HasCosetSum H f m) (h' : HasCosetSum H f m') : m = m' := (h.eq H.closure_eq).symm.trans (h'.eq H.closure_eq)

theorem zero : HasCosetSum H (fun _ => (0 : M)) 0 := ⟨0, fun _ => rfl, rfl⟩

theorem add : HasCosetSum H f m → HasCosetSum H g m' → HasCosetSum H (fun x => f x + g x) (m + m') := fun ⟨F, a, b⟩ ⟨F', a', b'⟩ =>
  ⟨F + F', by simp [a, a'], b ▸ b' ▸ Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl⟩

theorem sum (t : Finset ι) {f : ι → G → M} {m : ι → M} (h : ∀ i, HasCosetSum H (f i) (m i)) : HasCosetSum H (fun x => ∑ i ∈ t, f i x) (∑ i ∈ t, m i) := by
  induction t using Finset.cons_induction with
  | empty => exact zero
  | cons i t _ ih => simpa only [Finset.sum_cons] using (h i).add ih

theorem one (y : G) (h : ∀ x, (x - y ∈ H → f x = m) ∧ (x - y ∉ H → f x = 0)) : HasCosetSum H f m :=
  ⟨.single y m, fun x => by
    simp only [Finsupp.single_apply, eq_comm (a := (y : G ⧸ H)), QuotientAddGroup.eq_iff_sub_mem]
    split_ifs with k; exacts [(h x).1 k, (h x).2 k], by simp⟩

theorem rep (h : HasCosetSum H f m) : ∃ (I : Type) (_ : Fintype I) (y : I → G) (c : I → M), (f = fun x => ∑ i, if x - y i ∈ H then c i else 0) ∧ m = ∑ i, c i := by
  obtain ⟨F, h, rfl⟩ := h
  refine ⟨F.support, inferInstance, (·.1.out), (F ·), funext fun x => ?_, (Finset.sum_coe_sort ..).symm⟩
  rw [Finset.sum_coe_sort F.support fun y => if x - y.out ∈ H then F y else 0]
  simp [← QuotientAddGroup.eq_iff_sub_mem, h]

theorem mk (per : ∀ a ∈ H, Periodic f a) {T : Finset (G ⧸ H)} (su : ∀ x, f x ≠ 0 → ↑x ∈ T) : HasCosetSum H f (∑ y ∈ T, f y.out) :=
  ⟨.onFinset T (f ·.out) fun _ h => by simpa using su _ h, fun x => by
    obtain ⟨a, e⟩ := QuotientAddGroup.mk_out_eq_mul H x
    simp [e, per _ a.2 x], Finsupp.onFinset_sum _ fun _ => rfl⟩

theorem map (h : HasCosetSum H f m) (φ : M →+ M') : HasCosetSum H (fun x => φ (f x)) (φ m) := by
  obtain ⟨I, _, y, c, rfl, rfl⟩ := h.rep
  simp only [map_sum]
  exact sum _ fun i => one (y i) (by simp +contextual)

theorem shift (h : HasCosetSum H f m) (a : G) : HasCosetSum H (fun x => f (x + a)) m := by
  obtain ⟨I, _, y, c, rfl, rfl⟩ := h.rep
  exact sum _ fun i => one (y i - a) (by simp +contextual [sub_sub_eq_add_sub])

theorem comap (h : HasCosetSum H f m) (φ : G' →+ G) (de : ∀ y, ∃ x, φ x - y ∈ H) : HasCosetSum (H.comap φ) (fun x => f (φ x)) m := by
  obtain ⟨I, _, y, c, rfl, rfl⟩ := h.rep
  refine sum _ fun i => (de (y i)).elim fun x e => one x ?_
  simp +contextual [← QuotientAddGroup.eq_iff_sub_mem (N := H), QuotientAddGroup.eq_iff_sub_mem.2 e]

theorem mul {f g : G → R} {m m'} (h : HasCosetSum H f m) (h' : HasCosetSum H' g m') (de : ∀ y, ∃ x ∈ H, x - y ∈ H') : HasCosetSum (H ⊓ H') (fun x => f x * g x) (m * m') := by
  obtain ⟨I, _, y, c, rfl, rfl⟩ := h.rep
  obtain ⟨I', _, y', c', rfl, rfl⟩ := h'.rep
  simp only [Finset.sum_mul_sum]
  refine sum _ fun i => sum _ fun j => ?_
  obtain ⟨z, a, b⟩ := de (y' j - y i)
  refine one (y i + z) fun x => ?_
  have : x - (y i + z) ∈ H ⊓ H' ↔ x - y i ∈ H ∧ x - y' j ∈ H' := by
    rw [AddSubgroup.mem_inf, ← H.add_mem_cancel_right a, ← H'.add_mem_cancel_right b]; abel_nf
  rw [this, ite_zero_mul_ite_zero]
  exact ⟨fun h => if_pos h, fun h => if_neg h⟩

theorem pi [Fintype ι] {G : ι → Type} [∀ v, AddCommGroup (G v)] {H : ∀ v, AddSubgroup (G v)} {f : ∀ v, G v → R} {m : ι → R} (h : ∀ v, HasCosetSum (H v) (f v) (m v)) :
    HasCosetSum (.pi .univ H) (fun x => ∏ v, f v (x v)) (∏ v, m v) := by
  choose I _ y c a b using fun v => (h v).rep
  simp only [a, b, Fintype.prod_sum, Fintype.prod_ite_zero]
  exact sum _ fun i => one (fun v => y v (i v)) fun x => ⟨fun h => if_pos (h · trivial), fun h => if_neg fun k => h fun v _ => k v⟩

theorem refine (h : HasCosetSum H f m) (le : H' ≤ H) (fin : H'.relIndex H ≠ 0) : HasCosetSum H' f (H'.relIndex H • m) := by
  obtain ⟨I, _, y, c, rfl, rfl⟩ := h.rep
  have : Fintype (H ⧸ H'.addSubgroupOf H) := AddSubgroup.fintypeOfIndexNeZero fin
  have (c : M) : HasCosetSum H' (fun x => if x ∈ H then c else 0) (H'.relIndex H • c) := by
    convert sum .univ fun z : H ⧸ H'.addSubgroupOf H => one (H := H') (m := c) (f := fun x => if x - z.out ∈ H' then c else 0) z.out (by simp +contextual) using 1
    · ext x; split_ifs with k
      · have (z : H ⧸ H'.addSubgroupOf H) : x - z.out ∈ H' ↔ (⟨x, k⟩ : H) = z := by
          conv_rhs => rw [← QuotientAddGroup.out_eq' z, QuotientAddGroup.eq_iff_sub_mem]
          rfl
        simp [this]
      · exact (Finset.sum_eq_zero fun z _ => if_neg fun h => k (by simpa using H.add_mem (le h) z.out.2)).symm
    · simp [AddSubgroup.relIndex, AddSubgroup.index]
  simp only [Finset.smul_sum, sub_eq_add_neg]
  exact sum _ fun i => (this _).shift _

end ArtinAllFields.EF.Op.Tm.HasCosetSum
