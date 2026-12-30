import Gln.GaussianModel.AllRanks.Variety.StructureModule

noncomputable section
namespace Grand.Variety
open GaussianFoundations.Laurent QuaternionForms Set Filter MulOpposite

def Scalars : Type := Germ (late : Filter ℕ) ℚ

instance : Field Scalars := inferInstanceAs (Field (Germ _ _))

instance : Uncountable Scalars := uncountable_iff_forall_not_surjective.2 fun (f : ℕ → Germ (late : Filter ℕ) ℚ) onto => by
  choose g e using fun i => Quotient.exists_rep (f i)
  choose x new using fun n => Infinite.exists_notMem_finset ((Finset.range n).image (g · n))
  obtain ⟨i, h⟩ := onto (Germ.ofFun x)
  obtain ⟨n, a, b⟩ := ((Germ.coe_eq.1 ((e i).trans h)).and (Nat.hyperfilter_le_atTop (eventually_gt_atTop i))).exists
  exact new n (Finset.mem_image.2 ⟨i, Finset.mem_range.2 b, a⟩)

variable {K I E : Type} [OpField K] [Algebra ℚ K] [Countable I] {U : Ultrafilter I}

abbrev scalarAlgebra {f : I → ℕ} (h : Tendsto f U late) : Algebra Scalars (UltraPower K U) :=
  RingHom.toAlgebra'
    { toFun a := Germ.liftOn a (fun a => UltraPower.mk U fun i => algebraMap ℚ K (a (f i))) fun _ _ e =>
        UltraPower.mk_congr U ((h.eventually e).mono fun _ => congrArg _)
      map_one' := (congrArg (UltraPower.mk U) (funext fun _ => map_one (algebraMap ℚ K))).trans (map_one _)
      map_zero' := (congrArg (UltraPower.mk U) (funext fun _ => map_zero (algebraMap ℚ K))).trans (map_zero _)
      map_mul' a b := Germ.inductionOn₂ a b fun _ _ => (congrArg (UltraPower.mk U) (funext fun _ => map_mul (algebraMap ℚ K) _ _)).trans (map_mul ..)
      map_add' a b := Germ.inductionOn₂ a b fun _ _ => (congrArg (UltraPower.mk U) (funext fun _ => map_add (algebraMap ℚ K) _ _)).trans (map_add ..) }
    fun a => Germ.inductionOn a fun _ => (UltraPower.mk_surjective U).forall.2 fun _ =>
      Commute.map (funext fun _ => Algebra.commutes ..) (UltraPower.mk U)

instance : Algebra Scalars (UltraPower K late) := scalarAlgebra tendsto_id

instance : Algebra Scalars (Values K) := scalarAlgebra tendsto_fst_pairFilter

variable [AddCommGroup E] [Module ℚ E] (X : Pads K E)

theorem Pads.scalar_mem (a : Scalars) : algebraMap Scalars X.Lim a ∈ X.𝒜 0 :=
  Germ.inductionOn a fun a => mem_of_eq_of_mem (s := X.𝒜 0) (emb_mk (F := X.F) (U := late) fun n => algebraMap ℚ K (a n)).symm (X.const_mem _)

theorem Pads.scalar_smul (a : Scalars) (ξ : X.Amb) : algebraMap Scalars X.Lim a • ξ = op (algebraMap Scalars (Values K) a) • ξ := by
  obtain ⟨z, rfl⟩ := Ambient.mk_surjective K _ _ ξ
  refine Germ.inductionOn a fun a => ?_
  refine (X.mk_smul (fun n => algebraMap ℚ X.F (a n)) z).trans (.trans ?_ (Ambient.op_smul (fun q : ℕ × ℕ => algebraMap ℚ K (a q.1)) z).symm)
  simp only [RingHom.map_rat_algebraMap, Algebra.commutes]; rfl

end Grand.Variety
