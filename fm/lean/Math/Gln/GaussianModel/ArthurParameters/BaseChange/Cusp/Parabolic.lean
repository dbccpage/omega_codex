import Gln.GaussianModel.ArthurParameters.BaseChange.Defs
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.GlobalParabolic
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.LatticeIndependence

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Cusp
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan Arithmetic
open _root_.ArthurParameters.Spectrum.Induce hiding cut cell act dot conv sum
open GaussianFoundations.Ideles (Place arch cube Idele)
open scoped AdeleRing Pointwise MatrixGroups ENNReal
variable {ι ι' n R S E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field E]
  [NumberField E] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
variable (σ : C'.Embedding C) (ν : ι → ℤ) (f : R →+* S) {k : Type} [Field k]

variable (R) in
def par : Subgroup (G.points R) := (G.P R ν).subgroupOf _

variable (R) in
def rad : Subgroup (G.points R) := (G.U R ν).subgroupOf _

def root (α : C.Root) (c : R) : G.points R := ⟨_, G.x_mem α c⟩
def weyl (w : C.Weyl) : G.points R := ⟨_, G.lift_mem w⟩

theorem coe_root (α) (c : R) : (root G α c).1 = G.x α c := rfl
theorem coe_weyl (w) : (weyl G w : G.points R).1 = G.lift w := rfl
theorem coe_toral (z : ι → Rˣ) : (toral G z).1 = G.torus z := rfl
theorem rad_le : rad R G ν ≤ par R G ν := fun _ m => G.U_le_P ν m
theorem toral_mem (z) : toral G z ∈ par R G ν := G.torus_mem_P ν z
theorem map_toral (z) : G.mapPoints f (toral G z) = toral G fun i => Units.map f (z i) := Subtype.ext (G.map_torus f z)
theorem mem_par {g} : g ∈ par R G ν ↔ G.Above ν 0 g.1.1 := (G.mem_P_iff ν).trans (and_iff_right (G.points_le_scheme g.2))
theorem horo_le : horo R G σ ≤ par R G (face σ) := fun _ m => (mem_par G _).2 m.1
theorem rad_le_horo : rad R G (face σ) ≤ horo R G σ := fun _ m => mem_horo_of_U (U_face_le G σ m)
theorem U_le_face : G.U R C.reg ≤ G.P R (face σ) := fun u m => (G.mem_P_iff _).2 ⟨m.1, (mem_horo_of_U (G := G) (σ := σ) (u := ⟨u, G.U_le_points _ m⟩) m).1⟩

theorem borel_le_face : G.P R C.reg ≤ G.P R (face σ) := fun _ m => by
  obtain ⟨u, h, z, rfl⟩ := (G.mem_P _ C.isRegular_reg).1 m
  exact mul_mem (U_le_face G σ h) (G.torus_mem_P _ _)

theorem mem_rational' {g} : g ∈ G.rational E ↔ ∃ γ, G.mapPoints (algebraMap E 𝔸[E]) γ = g :=
  ⟨fun ⟨γ, m, e⟩ => ⟨⟨γ, m⟩, Subtype.ext e⟩, fun ⟨γ, e⟩ => ⟨γ, γ.2, congrArg Subtype.val e⟩⟩

theorem map_mem_rational (γ) : G.mapPoints (algebraMap E 𝔸[E]) γ ∈ G.rational E := ⟨γ, γ.2, rfl⟩

theorem torus_conj_levi (z) {h} (m : h ∈ (G.levi σ).points R) : G.torus z * h * (G.torus z)⁻¹ ∈ (G.levi σ).points R := by
  refine (G.levi σ).points_le (H := ((G.levi σ).points R).comap (MulAut.conj (G.torus z)).toMonoidHom) (fun j c => ?_) m
  simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, levi_x, torus_mul_x, mul_inv_cancel_right]
  rw [← (levi_x G σ j _).1, ← (levi_x G σ j _).2]; exact ⟨x_mem _ _ _, x_mem _ _ _⟩

theorem toral_conj_horo (z) {ρ} (m : ρ ∈ horo k G σ) : toral G z * ρ * (toral G z)⁻¹ ∈ horo k G σ := by
  obtain ⟨u, hu, e : ρ.1 = _⟩ := exists_radical ⟨ρ, m⟩
  have p := G.conj_mem_U _ (G.torus_mem_P _ z) hu
  convert mul_mem (rad_le_horo G σ (x := ⟨_, G.U_le_points _ p⟩) p) (ofLevi G σ ⟨_, torus_conj_levi G σ z (toLevi k G σ ⟨ρ, m⟩).2⟩).2 using 1
  exact Subtype.ext (by simp [coe_toral, coe_ofLevi, e, mul_assoc])

theorem co_eq_of_mem {w} (m : G.lift w ∈ G.P k ν) : w.co ν = ν := by
  refine (sub_eq_zero.1 (G.eq_zero_of_nonneg fun a => ?_)).symm
  obtain ⟨b, ne⟩ : ∃ b, (G.lift w : GL n k) a b ≠ 0 := by
    by_contra! h
    exact one_ne_zero ((G.det_points (G.lift_mem w)).symm.trans (det_eq_zero_of_row_eq_zero a h))
  have := not_lt.1 (mt (((G.mem_P_iff ν).1 m).2 a b) ne)
  rwa [sub_dotProduct, ← w.wt_co (G.wt b), ← G.wt_lift w a b ne, ← dotProduct_sub] at this

theorem exists_horo_toral {p} (m : p ∈ par k G (face σ)) : ∃ ρ ∈ horo k G σ, ∃ z, ρ * toral G z = p := by
  let Q := horo k G σ ⊔ (toral G).range
  suffices p ∈ Q by
    obtain ⟨ρ, m, _, ⟨z, rfl⟩, e⟩ := exists_mul_of_conj (Set.forall_mem_range.2 fun z _ => toral_conj_horo G σ z) this
    exact ⟨ρ, m, z, e⟩
  let H := Q.map (Subgroup.subtype _)
  have t (z) : G.torus z ∈ H := ⟨toral G z, Subgroup.mem_sup_right ⟨z, rfl⟩, rfl⟩
  have U {u} (m : u ∈ G.U k C.reg) : u ∈ H := ⟨⟨u, G.U_le_points _ m⟩, Subgroup.mem_sup_left (mem_horo_of_U m), rfl⟩
  have key (w : C.Weyl) : w.co (face σ) = face σ → G.lift w ∈ H := by
    induction w using Weyl.pos_induction with
    | one => obtain ⟨z, e⟩ := G.lift_one (R := k); exact fun _ => e ▸ t z
    | step w i pos ih =>
      intro e
      rw [Weyl.mul_co, Root.refl_co, map_sub, map_smul, ← Root.smul_co, simple_wt] at e
      obtain ⟨j, rfl⟩ | lt := face_cases σ i
      · obtain ⟨z, h⟩ := G.lift_mul_N (R := k) w (σ j)
        exact (H.mul_mem_cancel_right (t z)).1 (h ▸ mul_mem (ih (by simpa using e))
          ⟨_, Subgroup.mem_sup_left (ofLevi G σ ⟨_, (G.levi σ).N_mem j⟩).2, rfl⟩)
      refine ((w • C.simple i).co_ne_zero (le_antisymm (fun l => ?_) (Root.pos_iff_co.1 pos))).elim
      have := (face_dominant σ).co_le w l
      have e := congrFun e l
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e ⊢
      nlinarith
  obtain ⟨u, hu, w, z, u', hu', e⟩ := G.bruhat C.isRegular_reg C.isRegular_reg p.2
  refine (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).1 (show p.1 ∈ H from e ▸ mul_mem (mul_mem (mul_mem (U hu) (key w ?_)) (t z)) (U hu'))
  refine co_eq_of_mem G (k := k) _ ?_
  rwa [par, Subgroup.mem_subgroupOf, e, mul_mem_cancel_right (U_le_face G σ hu'), mul_mem_cancel_right (G.torus_mem_P _ _),
    mul_mem_cancel_left (U_le_face G σ hu)] at m

variable {G σ}

theorem commutator_mem [IsReduced R] {p q} (hp : p ∈ par R G (face σ)) (hq : q ∈ par R G (face σ)) : p * q * p⁻¹ * q⁻¹ ∈ horo R G σ := by
  refine ⟨(mem_par G _).1 (mul_mem (mul_mem (mul_mem hp hq) (inv_mem hp)) (inv_mem hq)), fun Q m =>
    (nilpotent_iff_mem_prime.2 fun P _ => Ideal.algebraMap_residueField_eq_zero.1 ?_).eq_zero⟩
  let f := algebraMap R P.ResidueField
  suffices G.mapPoints f (p * q * p⁻¹ * q⁻¹) ∈ horo _ G σ by rw [map_ev, map_block]; exact this.2 Q m
  obtain ⟨ρ, a, y, e⟩ := exists_horo_toral G σ (p := G.mapPoints f p) (G.map_mem_P _ f hp)
  obtain ⟨ρ', b, z, e'⟩ := exists_horo_toral G σ (p := G.mapPoints f q) (G.map_mem_P _ f hq)
  convert mul_mem (mul_mem (mul_mem a (toral_conj_horo G σ y b)) (toral_conj_horo G σ z (inv_mem a))) (inv_mem b) using 1
  simp [← e, ← e', mul_assoc, ((Commute.all y z).map (toral G)).inv_left.left_comm]

theorem conj_mem_horo [IsReduced R] {p ρ} (hp : p ∈ par R G (face σ)) (m : ρ ∈ horo R G σ) : p * ρ * p⁻¹ ∈ horo R G σ :=
  (mul_mem_cancel_right (inv_mem m)).1 (commutator_mem hp (horo_le G σ m))

theorem toLevi_eq_one [(G.levi σ).Generates R] {ρ} : toLevi R G σ ρ = 1 ↔ ρ.1 ∈ rad R G (face σ) := by
  refine ⟨fun e => ?_, fun m => Subtype.ext (Units.ext (Matrix.ext fun a b => ?_))⟩
  · obtain ⟨u, m, h⟩ := exists_radical ρ
    simpa [rad, Subgroup.mem_subgroupOf, h, e]
  rw [coe_toLevi, block_apply]
  split_ifs with h
  · exact sub_eq_zero.1 (((G.mem_U _).1 m).2 a b (by omega))
  · exact (one_apply_ne fun e => h (by simp [e])).symm

end ArthurParameters.Change.Cusp
