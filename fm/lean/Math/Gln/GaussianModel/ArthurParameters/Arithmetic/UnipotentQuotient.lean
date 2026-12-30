import Gln.GaussianModel.ArthurParameters.Arithmetic.Adeles

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Chevalley
open NumberField Matrix GaussianFoundations.Ideles
open scoped AdeleRing
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable (E : Type) [Field E] [NumberField E] (ν : ι → ℤ)

theorem coord_x_mul {α β : C.Root} (p : 0 < α.wt ⬝ᵥ ν) (l : β.wt ⬝ᵥ ν ≤ α.wt ⬝ᵥ ν) {u} (m : u ∈ G.U R ν) (d : R) :
    G.coord β (G.x α d * u).1 = G.coord β u.1 + if α = β then d else 0 := by
  obtain ⟨q, r⟩ := G.prod_sub_prod ν (l := [α]) (c := fun _ => d) (d := 0) (k := α.wt ⬝ᵥ ν) (by simpa) (by simp)
  have m := ((G.mem_U ν).1 m).2
  have := G.coord_eq_zero β fun a b e => ((r.mul m.of_sub le_rfl).add (q.mul m)) a b (by rw [e]; omega)
  simp [sub_mul, mul_sub, coord_E] at this
  rw [Units.val_mul]
  linear_combination this

@[fun_prop] theorem continuous_prod [TopologicalSpace R] [IsTopologicalRing R] (l) : Continuous (G.prod (R := R) l) :=
  continuous_list_prod _ fun _ _ => by fun_prop

theorem cocompact_U : ∃ Z : Set (Matrix n n 𝔸[E]), IsCompact Z ∧
    ∀ u ∈ G.U 𝔸[E] ν, ∃ γ ∈ G.U E ν, (GeneralLinearGroup.map (algebraMap E 𝔸[E]) γ * u).1 ∈ Z := by
  obtain ⟨r, pos, sub⟩ := exists_domain_subset E
  have (m : ℕ) : ∃ F : (C.Root → 𝔸[E]) → C.Root → 𝔸[E], Continuous F ∧ ∀ X, F (G.coord · X) = G.coords (C.roots ν) X m := by
    induction m with
    | zero => exact ⟨0, continuous_const, fun _ => rfl⟩
    | succ m ih =>
      obtain ⟨F, c, e⟩ := ih
      have (α : C.Root) : Continuous (G.coord (R := 𝔸[E]) α) := IsModuleTopology.continuous_of_linearMap (A := n → n → 𝔸[E]) (G.coord α)
      exact ⟨fun y α => F y α + (y α - G.coord α (G.prod (C.roots ν) (F y)).1), continuous_pi fun α => by have := this α; fun_prop, by simp [e, coords]⟩
  obtain ⟨m, l⟩ := Finite.exists_le fun α : C.Root => (α.wt ⬝ᵥ ν).toNat
  obtain ⟨F, c, e⟩ := this m
  refine ⟨_, (isCompact_pi_infinite fun _ => isCompact_cube (r := r)).image (Units.continuous_val.comp ((G.continuous_prod (C.roots ν)).comp c)), fun u hu => ?_⟩
  have (s : Finset C.Root) : ∃ γ ∈ G.U E ν, ∀ α ∈ s, G.coord α (GeneralLinearGroup.map (algebraMap E 𝔸[E]) γ * u).1 ∈ cube E r := by
    refine Finset.induction_on_max_value (·.wt ⬝ᵥ ν) s ⟨1, one_mem _, by simp⟩ fun α s no le ⟨γ, hγ, ih⟩ => ?_
    have k := mul_mem (G.map_mem_U ν (algebraMap E _) hγ) hu
    by_cases p : 0 < α.wt ⬝ᵥ ν
    · obtain ⟨d, h, -⟩ := existsUnique_add_mem_domain (G.coord α (GeneralLinearGroup.map (algebraMap E 𝔸[E]) γ * u).1)
      refine ⟨_, mul_mem (G.x_mem_U α ν p d) hγ, Finset.forall_mem_insert .. |>.2 ⟨?_, fun β b => ?_⟩⟩ <;> rw [map_mul, map_x, mul_assoc]
      · rw [G.coord_x_mul ν p le_rfl k]; simpa using sub h
      · rw [G.coord_x_mul ν p (le β b) k]; simpa [show α ≠ β by grind] using ih β b
    · refine ⟨γ, hγ, Finset.forall_mem_insert .. |>.2 ⟨?_, ih⟩⟩
      rw [G.coord_eq_zero α fun a b e => (sub_eq_zero.1 (k.2 a b (e ▸ p))).trans (one_apply_ne fun o => α.wt_ne_zero (by simp [← e, o]))]
      exact mem_of_mem_nhds (cube_mem_nhds pos)
  obtain ⟨γ, hγ, h⟩ := this .univ
  refine ⟨γ, hγ, _, fun α => h α (by simp), ?_⟩
  obtain ⟨c, f⟩ := G.exists_prod ν (C.nodup_roots ν) (C.mem_roots ν) (mul_mem (G.map_mem_U ν (algebraMap E _) hγ) hu)
  simp only [Function.comp, e, ← f]
  rw [G.prod_congr fun α k => G.coords_prod ν (C.nodup_roots ν) (fun α => (C.mem_roots ν α).1) m α k (Int.toNat_le.1 (l α))]

end ArthurParameters.Chevalley
