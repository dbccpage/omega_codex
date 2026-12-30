import Gln.Functoriality.SmallRank.Statements.SatoTate.SatakeClasses
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open CyclicBaseChange AutomorphicBasedRingConstruction
theorem ring : Ring := by
  intro hB ι q X n α π hq _ hπ
  obtain ⟨R, B, inst, D, cl, p0, clinj, hDπ, hp0, ho', hd, hprod⟩ :=
    AutomorphicBasedRingConstruction.build (β X) (P X) θ (dd X) (X.one, 0) (π, 1) (hiC X hB hq) (hP X) (ho X) (hθ X) (dual_dual_int_graded X hB hq)
      (fun x y => by convert htr X hB hq x y)
  let L : Loc D n ι :=
    { π := p0, deg := fun ρ => (cl ρ).2, rk := fun ρ => X.rk (cl ρ).1, α := α, ψ := fun p ρ => X.sa (cl ρ).1 p
      hπ := hDπ
      unit := fun p i => (X.card π p).2 _ (by rw [hπ]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
      card := fun p ρ => (X.card _ p).1
      pos := fun ρ => X.pos _
      one := fun p => by show X.sa (cl D.o).1 p = {1}; rw [ho']; exact X.one_sa p
      mul := fun p a c => by
        obtain ⟨S, hS, hr⟩ := hprod a c
        rw [hr]
        refine Eq.trans ?_ (cnt_sum S (fun e => X.sa (cl e).1 p)).symm
        rw [← X.tensor_satake, show (S.map fun e => X.sa (cl e).1 p) = (S.map cl).map (fun y => X.sa y.1 p) by
          rw [Multiset.map_map]; rfl, hS]
        simp only [P, Multiset.map_map]
        rfl
      ψπ := fun p => by show X.sa (cl p0).1 p = _; rw [hp0]; exact hπ p
      dual := fun p a => by show X.sa (cl (D.d a)).1 p = _; rw [hd]; exact X.dual_sa _ p
      degπ := by show (cl p0).2 = 1; rw [hp0]
      degOne₂ := by show (cl D.o).2 = 0; rw [ho']
      degDual := fun a => by show (cl (D.d a)).2 = -(cl a).2; rw [hd]; rfl
      degm := fun a c e h => by
        obtain ⟨S, hS, hr⟩ := hprod a c
        rw [hr, cnt_apply] at h
        have : cl e ∈ P X (cl a) (cl c) := hS ▸ Multiset.mem_map_of_mem cl (Multiset.count_ne_zero.1 (by exact_mod_cast h))
        obtain ⟨E, -, hE⟩ := Multiset.mem_map.1 this
        show (cl e).2 = (cl a).2 + (cl c).2
        rw [← hE] }
  refine ⟨R, B, inst, D, L, fun ρ => (cl ρ).1, rfl, fun p ρ => rfl, fun ρ => rfl, fun ρ h0 => ?_⟩
  have h1 := X.orth (cl ρ).1 X.one
  simp only [X.one_sa, Multiset.sum_singleton, map_one, mul_one] at h1
  have e : (ρ = D.o) ↔ (cl ρ).1 = X.one := by
    constructor
    · intro h; rw [h, ho']
    · intro h; exact clinj (by rw [ho']; exact Prod.ext h h0)
  simp only [e]
  exact h1
end SchurFunctorLifts
