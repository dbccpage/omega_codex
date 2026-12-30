import Gln.GaussianModel.Arakelov.IntegralModels.MultihomogeneousForms
import Gln.GaussianModel.Arakelov.IntegralModels.MorphismFormula

noncomputable section
namespace Arakelov.Statement.Model
open MvPolynomial GaussianVarieties RamanujanBound RamanujanBound.Variety
variable {X : Factor} (𝒳 : Model X) (A : Type) [CommRing A]

instance : DecidableEq 𝒳.ι := fun _ _ => Classical.propDecidable _

instance : Nonempty 𝒳.ι := 𝒳.embeds.nonempty

abbrev Poly := MvPolynomial 𝒳.Var A

protected abbrev forms (a : 𝒳.ι → ℤ) : Submodule A (𝒳.Poly A) := forms Sigma.fst A a

protected abbrev space : Variety A := spaces A (Sigma.fst : 𝒳.Var → 𝒳.ι)

def idealOver : Ideal (𝒳.Poly A) := 𝒳.ideal.map (MvPolynomial.map (Int.castRingHom A))

variable {𝒳} in
theorem mem_ideal {f} : f ∈ 𝒳.ideal ↔ ∀ x (t : 𝒳.ι → Qbar), aeval (fun s : 𝒳.Var => t s.1 * (𝒳.map s.1 x).1.rep s.2) f = 0 := by
  simp only [ideal, Ideal.mem_iInf, RingHom.mem_ker]

theorem span_forms : .span {f | f ∈ 𝒳.ideal ∧ ∃ a, f ∈ 𝒳.forms ℤ a} = 𝒳.ideal := by
  refine le_antisymm (Ideal.span_le.2 fun _ => And.left) fun f m => ?_
  rw [← sum_weightedHomogeneousComponent (hyper ·.1) f, finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f)]
  exact sum_mem fun a _ => Ideal.subset_span ⟨mem_ideal.2 fun x t => aeval_component (fun u => by simpa only [mul_assoc] using mem_ideal.1 m x fun i => u i * t i) a,
    a, weightedHomogeneousComponent_mem ..⟩

instance homog : (𝒳.space A).Homog (𝒳.idealOver A) := by
  rw [idealOver, ← span_forms, Ideal.map_span]
  exact (𝒳.space A).homog_span (Set.forall_mem_image.2 fun _ ⟨_, a, m⟩ => ⟨a, forms.map_mem m _⟩)

@[instance_reducible] def var : Variety A := (𝒳.space A).cut (𝒳.idealOver A)

def reduce : 𝒳.Poly A →ₐ[A] (𝒳.var A).A := Ideal.Quotient.mkₐ A (𝒳.idealOver A)

instance [IsNoetherianRing A] : (𝒳.var A).Projective := inferInstanceAs ((𝒳.space A).cut _).Projective

theorem reduce_surjective : Function.Surjective (𝒳.reduce A) := Ideal.Quotient.mk_surjective

variable {𝒳 A} in
theorem reduce_eq_zero {f} : 𝒳.reduce A f = 0 ↔ f ∈ 𝒳.idealOver A := Ideal.Quotient.eq_zero_iff_mem

theorem deg_eq (a : 𝒳.ι → ℤ) : (𝒳.var A).deg a = (𝒳.forms A a).map (𝒳.reduce A).toLinearMap := rfl

def system (i : 𝒳.ι) : (𝒳.var A).System (𝒳.target i).Var where
  deg := (Pi.single i 1 : 𝒳.ι → ℤ)
  val j := 𝒳.reduce A (.X ⟨i, j⟩)
  mem j := ⟨_, isWeightedHomogeneous_X A _ (⟨i, j⟩ : 𝒳.Var), rfl⟩
  irr_le := Ideal.map_le_iff_le_comap.2 <| (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))).trans <| Ideal.span_le.2 <| by
    rintro _ ⟨⟨_, j⟩, rfl, rfl⟩; exact Ideal.le_radical (Ideal.subset_span ⟨j, rfl⟩)

theorem polarises {a : 𝒳.ι → ℤ} (h : ∀ i, 0 < a i) : (𝒳.var A).Polarises a := (polarises_spaces A _ h).cut _

@[irreducible] def formula (i : 𝒳.ι) : Formula (𝒳.map i) := Classical.arbitrary _

def twist {N : Type} [AddCommMonoid N] : (𝒳.ι → N) →+ N where
  toFun a := ∑ i, (𝒳.formula i).deg • a i
  map_zero' := by simp
  map_add' := by simp [Finset.sum_add_distrib]

def subst : 𝒳.Poly A →ₐ[A] MvPolynomial X.Var A := aeval fun s => MvPolynomial.map (Int.castRingHom A) ((𝒳.formula s.1).val s.2)

variable {A} in
def toRing (V : Variety A) {m} [e : Embedded V (X.blocks m)] : 𝒳.Poly A →ₐ[A] V.A := (aeval (e.system ()).val).comp (𝒳.subst A)

def mark (a : 𝒳.ι → ℝ) : X.Mark :=
  Finset.univ.toList.map fun i => (.range fun j => MvPolynomial.map (Int.castRingHom Qbar) ((𝒳.formula i).val j), a i)

def problem (F : Type) [One F] (a : 𝒳.ι → ℝ) : Problem X.blocks F Unit := {(fun _ => 𝒳.mark a, 1)}

def Over {K : Type} [Field K] (v : 𝒳.Var → K) (x : X.Var → K) : Prop := v ∈ 𝒳.points K ∧ x ≠ 0 ∧
  ∀ p : MvPolynomial (𝒳.Var ⊕ X.Var) ℤ, (∀ (y : X.points Qbar) (t : 𝒳.ι → Qbar) (c : Qbar),
    aeval (Sum.elim (fun s : 𝒳.Var => t s.1 * (𝒳.map s.1 y).1.rep s.2) (c • y.1.rep)) p = 0) → aeval (Sum.elim v x) p = 0

end Arakelov.Statement.Model
