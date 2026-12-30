import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Filtration
import Gln.GaussianModel.AbcAndZeta.Foundations.Place.GenericFibre

open ValuedModule RankModule MetricLattice Matrix

variable {O K R : Type} [CommRing O] [Field K] [Algebra O K] [CommRing R] [Algebra O R]
  {ι κ : Type} [Fintype ι] [Fintype κ]

namespace PlaceModule

variable (O) in
structure IntegralStructure (P : PlaceModule R) (M : RankModule K) extends
  M.Reduction (algebraMap O R) P.genericFibre

namespace IntegralStructure

variable {P : PlaceModule R} {M : RankModule K} (L : P.IntegralStructure O M) {m n : ℕ}

def lattice (S : M.Sub ι) : ℕ → P.Sub ι := (L.app S).1

theorem isRay (S : M.Sub ι) : IsRay (L.lattice S) := (L.app S).2

theorem val_lattice (S : M.Sub ι) (n : ℕ) : val (L.lattice S n) = n * (dim S - Fintype.card ι) :=
  L.dim_app S ▸ val_ray (L.app S) n

theorem isLax_lattice (n : ℕ) : IsLax (algebraMap O K) (algebraMap O R) (L.lattice · n) :=
  ⟨fun t _ _ maps => mem_hom_ray_iff.1 (L.isLax.mem_hom t maps) n⟩

variable {L} in
theorem lattice_app {G : Type} [Monoid G] {a : M.Action G} {b : P.Action G}
    (equivariant : L.IsEquivariant a b.genericFibre) (g : G) (S : M.Sub ι) (n : ℕ) :
    L.lattice ((a g).app S) n = (b.hom g).app (L.lattice S n) := congr(($(equivariant g S)).1 n)

theorem lattice_sup_ball (S : M.Sub ι) (le : m ≤ n) : L.lattice S n ⊔ P.ball m ι = L.lattice S m :=
  (L.isRay S).sup_ball le

theorem lattice_bot (n : ℕ) : L.lattice (⊥ : M.Sub ι) n = P.ball n ι := congr(($L.app_bot).1 n)

theorem mem_hom_lattice {t : Matrix κ ι O} {S : M.Sub ι} {T : M.Sub κ}
    (le : S.map (t.mapAlgebraMap K) ≤ T) (n : ℕ) :
    t.mapAlgebraMap R ∈ (L.lattice S n).hom (L.lattice T n) :=
  (L.isLax_lattice n).mem_hom t (Sub.map_le_iff_forall_onTuples_mem.1 le)

section Index

variable (t : Matrix κ ι O) (S : M.Sub ι)

noncomputable def truncatedIndex (n : ℕ) : ℝ :=
  val (L.lattice (S.map (t.mapAlgebraMap K)) n) - val
    ((L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ))

noncomputable def index : ℝ := ⨆ n, L.truncatedIndex t S n

theorem truncatedIndex_eq_val_infComap_sub (n : ℕ) : L.truncatedIndex t S n =
    val ((L.lattice S n).infComap (t.mapAlgebraMap R) (P.ball n κ)) -
      val (L.lattice (S.infKer (t.mapAlgebraMap K)) n) := by
  rw [truncatedIndex, eq_sub_of_add_eq' (val_mapSup_add_val_infComap (L.lattice S n) ..)]
  simp only [val_lattice, val_ball, ← dim_map_add_dim_infKer (t.mapAlgebraMap K) S]
  ring

theorem truncatedIndex_eq_relVal (n : ℕ) : L.truncatedIndex t S n =
    relVal (L.lattice (S.map (t.mapAlgebraMap K)) n)
      ((L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ)) :=
  (relVal_of_ge (Sub.mapSup_le_iff.2 ⟨L.mem_hom_lattice le_rfl n, ((L.isRay _).mem_Icc n).1⟩)).symm

theorem truncatedIndex_nonneg (n : ℕ) : 0 ≤ L.truncatedIndex t S n :=
  (relVal_nonneg ..).trans_eq (L.truncatedIndex_eq_relVal ..).symm

theorem truncatedIndex_mono : Monotone (L.truncatedIndex t S) := fun m n le => by
  have image := (L.isRay S).mapSup_sup_ball (t.mapAlgebraMap R) isRay_ball le
  simp only [truncatedIndex_eq_relVal] at image ⊢
  grw [← L.lattice_sup_ball _ le, ← image, relVal_sup_sup_le]

end Index

end IntegralStructure

class IsValuedBy (P : PlaceModule R) (ord : outParam (O → ℤ)) : Prop where
  nonneg (P) : ∀ a, (0 : ℝ) ≤ ord a
  smul_mem : ∀ a, algebraMap O R a • 1 ∈ (P.ball 0 Unit).hom (P.ball (ord a) Unit)

variable {P : PlaceModule R} {ord : O → ℤ} [P.IsValuedBy ord]

theorem smul_mem_ball_hom (a : O) (t : Matrix κ ι R) (s : ℝ) :
    algebraMap O R a • t ∈ (P.ball s ι).hom (P.ball (s + ord a) κ) := by
  have scalar : algebraMap O R a • 1 ∈ (P.ball s Unit).hom (P.ball (s + ord a) Unit) := by
    have twisted :
        algebraMap O R a • 1 ∈ (twist s (P.ball 0 Unit)).hom (twist s (P.ball (ord a) Unit)) :=
      (P.twistHom s).isLax.mem_hom _ (IsValuedBy.smul_mem a)
    simpa only [twist_ball, add_zero] using twisted
  intro x hx
  have image : t.onTuples _ x ∈ P.ball s κ := mem_ball_hom_ball t s x hx
  rw [ball_eq_box (ι := κ), Sub.mem_box] at image ⊢
  intro k
  simpa [onTuples_smul, -algebraMap_smul] using! scalar _ (image k)

end PlaceModule
