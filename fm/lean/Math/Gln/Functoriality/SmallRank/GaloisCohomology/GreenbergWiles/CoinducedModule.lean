import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.ArithmeticModules
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.GroupRingModules
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Chevalley
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
variable {Γ H : Type} [Group Γ] [Group H]

def CoinducedFunctionModule₂ (Γ M : Type) : Type := Γ → M
section
variable {M : Type} [AddCommGroup M]
instance : AddCommGroup (CoinducedFunctionModule₂ Γ M) := inferInstanceAs (AddCommGroup (Γ → M))
def CoinducedFunctionModule₂.rep (Γ M : Type) [Group Γ] [AddCommGroup M] : Γ →* Module.End ℤ (Γ → M) where
  toFun g := LinearMap.funLeft ℤ M (· * g)
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp [mul_assoc]
instance : Module (IntegralGroupRing₂ Γ) (CoinducedFunctionModule₂ Γ M) :=
  Module.compHom (Γ → M) (MonoidAlgebra.lift ℤ (Module.End ℤ (Γ → M)) Γ (CoinducedFunctionModule₂.rep Γ M)).toRingHom
theorem CoinducedFunctionModule₂.smul (g : Γ) (F : CoinducedFunctionModule₂ Γ M) (γ : Γ) : (o g • F) γ = F (γ * g) := by
  change (MonoidAlgebra.lift ℤ (Module.End ℤ (Γ → M)) Γ (CoinducedFunctionModule₂.rep Γ M) (MonoidAlgebra.of ℤ Γ g) F) γ = _
  rw [MonoidAlgebra.lift_of]; rfl
theorem CoinducedFunctionModule₂.add (F F' : CoinducedFunctionModule₂ Γ M) (γ : Γ) : (F + F') γ = F γ + F' γ := rfl
def CoinducedFunctionModule₂.of {A : Type} [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] (f : A →+ M) : A →ₗ[IntegralGroupRing₂ Γ] CoinducedFunctionModule₂ Γ M :=
  mkLin (AddMonoidHom.mk' (fun a γ => f (o γ • a)) fun a b => funext fun γ => by
    change _ = f _ + f _
    rw [smul_add, map_add]) fun g a => funext fun γ =>
      (congrArg f (by rw [map_mul, mul_smul])).trans (CoinducedFunctionModule₂.smul g (fun γ => f (o γ • a)) γ).symm
def CoinducedFunctionModule₂.ev : CoinducedFunctionModule₂ Γ M →+ M := AddMonoidHom.mk' (fun F => F 1) fun _ _ => rfl
end
theorem o_smul_smul {A : Type} [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] (g h : Γ) (a : A) :
    o g • o h • a = o (g * h) • a := by rw [map_mul, mul_smul]
theorem o_one_smul {A : Type} [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] (a : A) : o (1 : Γ) • a = a := by
  rw [map_one, one_smul]
theorem IntegralGroupRing₂.ind {q : IntegralGroupRing₂ Γ → Prop} (x : IntegralGroupRing₂ Γ) (h1 : ∀ g, q (o g)) (h2 : ∀ a b, q a → q b → q (a + b))
    (h3 : ∀ (n : ℤ) a, q a → q (n • a)) : q x := MonoidAlgebra.induction_on x h1 h2 h3

section
variable {J I M : Type} [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J] [AddCommGroup M] {p : H →* Γ}
  {D : I → Subgroup H} {ρ : I → H → J}
theorem universalCocycle_mul (i : I) (g h : D i) : dd p D ρ i (g * h) = dd p D ρ i g + o (p g) • dd p D ρ i h := by
  unfold dd
  rw [← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine Submodule.subset_span (Or.inl ⟨i, g, h, ?_⟩)
  simp [sub_sub]
theorem dd_eq_inJ_of_mem_ker (i : I) (n : D i) (h : p n = 1) : dd p D ρ i n = inJ p D ρ (ρ i n) := by
  symm
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inr ⟨i, n, h, ?_⟩))
  simp
theorem universalCocycle_one₃ (i : I) : dd p D ρ i 1 = 0 := by
  have := universalCocycle_mul (p := p) (ρ := ρ) i (1 : D i) 1
  simpa using this
theorem universalCocycle_inv (i : I) (g : D i) : dd p D ρ i g⁻¹ = -(o (p g)⁻¹ • dd p D ρ i g) := by
  have := universalCocycle_mul (p := p) (ρ := ρ) i g⁻¹ g
  rw [inv_mul_cancel, universalCocycle_one₃] at this
  rw [eq_neg_iff_add_eq_zero, this]; simp
section
variable [Module (IntegralGroupRing₂ Γ) M] (f : J →ₗ[IntegralGroupRing₂ Γ] M) (x : ∀ i, D i → M)
  (hx : ∀ i g h, x i (g * h) = x i g + o (p g) • x i h) (hn : ∀ i (n : D i), p n = 1 → x i n = f (ρ i n))
def Sp.lift : Sp p D ρ →ₗ[IntegralGroupRing₂ Γ] M :=
  (SpR p D ρ).liftQ (f.coprod (Finsupp.linearCombination (IntegralGroupRing₂ Γ) fun s : Σ i, D i => x s.1 s.2))
    (Submodule.span_le.2 (by
      rintro _ (⟨i, g, h, rfl⟩ | ⟨i, n, h, rfl⟩)
      · simp [hx]
      · simp [hn i n h]))
theorem Sp.lift_inJ (a) : Sp.lift f x hx hn (inJ p D ρ a) = f a :=
  (Submodule.liftQ_apply _ _ _).trans (by simp)
theorem Sp.lift_universalCocycle (i g) : Sp.lift f x hx hn (dd p D ρ i g) = x i g :=
  (Submodule.liftQ_apply _ _ _).trans (by simp)
end
theorem Sp.top (V : Submodule (IntegralGroupRing₂ Γ) (Sp p D ρ)) (h1 : ∀ a, inJ p D ρ a ∈ V) (h2 : ∀ i g, dd p D ρ i g ∈ V)
    (z) : z ∈ V := by
  obtain ⟨⟨a, u⟩, rfl⟩ := (SpR p D ρ).mkQ_surjective z
  rw [show (a, u) = (a, 0) + (0, u) by simp, map_add]
  refine V.add_mem (h1 a) ?_
  induction u using Finsupp.induction_linear with
  | zero => exact V.zero_mem
  | add u v hu hv => rw [show ((0 : J), u + v) = (0, u) + (0, v) by simp, map_add]; exact V.add_mem hu hv
  | single s c =>
    rw [show ((0 : J), Finsupp.single s c) = c • (0, Finsupp.single s 1) by simp, map_smul]
    exact V.smul_mem c (h2 s.1 s.2)
theorem Sp.topA (V : AddSubgroup (Sp p D ρ)) (h1 : ∀ a, inJ p D ρ a ∈ V)
    (h2 : ∀ (γ : Γ) i g, o γ • dd p D ρ i g ∈ V) (z) : z ∈ V := by
  let V' : Submodule (IntegralGroupRing₂ Γ) (Sp p D ρ) := mkSub (⨅ γ : Γ, V.comap (DistribSMul.toAddMonoidHom _ (o γ)))
    fun g a ha => AddSubgroup.mem_iInf.2 fun γ => by
      have := AddSubgroup.mem_iInf.1 ha (γ * g)
      change o γ • o g • a ∈ V
      rwa [o_smul_smul]
  have : z ∈ V' := Sp.top V' (fun a => AddSubgroup.mem_iInf.2 fun γ => by
    change o γ • _ ∈ V
    rw [← map_smul]; exact h1 _) (fun i g => AddSubgroup.mem_iInf.2 fun γ => h2 γ i g) z
  have := AddSubgroup.mem_iInf.1 this 1
  change o (1 : Γ) • z ∈ V at this
  rwa [o_one_smul] at this
theorem Sp.ext [Module (IntegralGroupRing₂ Γ) M] {f g : Sp p D ρ →ₗ[IntegralGroupRing₂ Γ] M} (h1 : ∀ a, f (inJ p D ρ a) = g (inJ p D ρ a))
    (h2 : ∀ i s, f (dd p D ρ i s) = g (dd p D ρ i s)) : f = g :=
  LinearMap.ext fun z => Sp.top (LinearMap.eqLocus f g) h1 h2 z
theorem Sp.extA {f g : Sp p D ρ →+ M} (h1 : ∀ a, f (inJ p D ρ a) = g (inJ p D ρ a))
    (h2 : ∀ (γ : Γ) i s, f (o γ • dd p D ρ i s) = g (o γ • dd p D ρ i s)) (z) : f z = g z :=
  Sp.topA (f.eqLocus g) h1 h2 z
theorem Sp.exists_addMonoidHom_from_Sp (f : J →+ M) (x : Γ → ∀ i, D i → M)
    (hx : ∀ γ i g h, x γ i (g * h) = x γ i g + x (γ * p g) i h)
    (hn : ∀ γ i (n : D i), p n = 1 → x γ i n = f (o γ • ρ i n)) :
    ∃ F : Sp p D ρ →+ M, (∀ a, F (inJ p D ρ a) = f a) ∧ ∀ γ i g, F (o γ • dd p D ρ i g) = x γ i g := by
  let X : ∀ i, D i → CoinducedFunctionModule₂ Γ M := fun i g γ => x γ i g
  have h1 : ∀ i g h, X i (g * h) = X i g + o (p g) • X i h := fun i g h => funext fun γ => by
    rw [CoinducedFunctionModule₂.add, CoinducedFunctionModule₂.smul]; exact hx γ i g h
  have h2 : ∀ i (n : D i), p n = 1 → X i n = CoinducedFunctionModule₂.of (Γ := Γ) f (ρ i n) := fun i n h =>
    funext fun γ => hn γ i n h
  refine ⟨CoinducedFunctionModule₂.ev.comp (Sp.lift (CoinducedFunctionModule₂.of f) X h1 h2).toAddMonoidHom, fun a => ?_, fun γ i g => ?_⟩
  · rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Sp.lift_inJ]
    exact congrArg f (o_one_smul a)
  · rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul, Sp.lift_universalCocycle]
    exact (CoinducedFunctionModule₂.smul γ (X i g) 1).trans (by rw [one_mul])
theorem mem_SpU {U : Submodule (IntegralGroupRing₂ Γ) J} {z} : z ∈ SpU p D ρ U ↔
    z ∈ U.map (inJ p D ρ) ⊔ Submodule.span (IntegralGroupRing₂ Γ) {w | ∃ i g, w = dd p D ρ i g} := by
  constructor
  · rintro ⟨⟨a, u⟩, ⟨ha, -⟩, rfl⟩
    rw [show (a, u) = (a, 0) + (0, u) by simp, map_add]
    refine Submodule.add_mem_sup ⟨a, ha, rfl⟩ ?_
    clear ha
    induction u using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add u v hu hv =>
      rw [show ((0 : J), u + v) = (0, u) + (0, v) by simp, map_add]; exact Submodule.add_mem _ hu hv
    | single s c =>
      rw [show ((0 : J), Finsupp.single s c) = c • (0, Finsupp.single s 1) by simp, map_smul]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨s.1, s.2, rfl⟩)
  · refine fun h => (sup_le ?_ (Submodule.span_le.2 ?_) : _ ≤ SpU p D ρ U) h
    · rintro _ ⟨a, ha, rfl⟩; exact ⟨(a, 0), ⟨ha, trivial⟩, rfl⟩
    · rintro _ ⟨i, g, rfl⟩; exact ⟨(0, _), ⟨U.zero_mem, trivial⟩, rfl⟩
end

section
variable {X R T M : Type} [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M]
  {p : H →* Γ} {r : H → X} {c : R → H} [Fintype T] [Fintype R]
theorem globalCocycle_mul (g h : H) : dG p r (g * h) = dG p r g + o (p g) • dG p r h :=
  universalCocycle_mul (D := fun _ : Unit => ⊤) () ⟨g, trivial⟩ ⟨h, trivial⟩
theorem bd_mul (g h : H) : bd p r c T (g * h) = bd p r c T g + o (p g) • bd p r c T h := by
  unfold bd
  rw [← map_smul, ← map_add, globalCocycle_mul]; simp
theorem bd_ker (n : H) (h : p n = 1) : bd p r c T n = bX p r c T (r n) :=
  congrArg (fun z => (FramingRelationSubmodule p r c T).mkQ (z, 0)) (dd_eq_inJ_of_mem_ker (D := fun _ : Unit => ⊤) () ⟨n, trivial⟩ h)
theorem bd_c (j : R) : bd p r c T (c j) = (o (p (c j)) - 1) • bb p r c T (Sum.inr j) := by
  unfold bd bb
  rw [← map_smul]
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨j, ?_⟩)
  simp [← Pi.single_smul]
section
variable (f : X →ₗ[IntegralGroupRing₂ Γ] M) (x : H → M) (α : T ⊕ R → M) (hx : ∀ g h, x (g * h) = x g + o (p g) • x h)
  (hn : ∀ n, p n = 1 → x n = f (r n)) (hc : ∀ j, x (c j) = (o (p (c j)) - 1) • α (Sum.inr j))
def BB.lift : BB p r c T →ₗ[IntegralGroupRing₂ Γ] M :=
  (FramingRelationSubmodule p r c T).liftQ ((Sp.lift f (fun _ g => x g) (fun _ g h => hx g h) fun _ n h => hn n h).coprod
    (Fintype.linearCombination (IntegralGroupRing₂ Γ) α)) (Submodule.span_le.2 (by
      rintro _ ⟨j, rfl⟩
      simp [dG, Sp.lift_universalCocycle, hc]))
theorem BB.lift_apply_moduleInclusion (a) : BB.lift f x α hx hn hc (bX p r c T a) = f a :=
  (Submodule.liftQ_apply _ _ _).trans (by simp [Sp.lift_inJ])
theorem BB.lift_bd (g) : BB.lift f x α hx hn hc (bd p r c T g) = x g :=
  (Submodule.liftQ_apply _ _ _).trans (by simp [dG, Sp.lift_universalCocycle])
theorem BB.lift_apply_framingGenerator (s) : BB.lift f x α hx hn hc (bb p r c T s) = α s :=
  (Submodule.liftQ_apply _ _ _).trans (by simp)
end
theorem BB.top (V : Submodule (IntegralGroupRing₂ Γ) (BB p r c T)) (h0 : ∀ a, bX p r c T a ∈ V) (h1 : ∀ g, bd p r c T g ∈ V)
    (h2 : ∀ s, bb p r c T s ∈ V) (z) : z ∈ V := by
  obtain ⟨⟨a, u⟩, rfl⟩ := (FramingRelationSubmodule p r c T).mkQ_surjective z
  rw [show (a, u) = (a, 0) + (0, u) by simp, map_add]
  refine V.add_mem (Sp.top (V.comap ((FramingRelationSubmodule p r c T).mkQ ∘ₗ LinearMap.inl _ _ _)) h0 (fun _ g => h1 g) a) ?_
  rw [show ((0 : SpG p r), u) = ∑ s, u s • (0, Pi.single s 1) by
    ext1
    · simp [Prod.fst_sum]
    · rw [Prod.snd_sum]
      simp only [Prod.smul_snd, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single], map_sum]
  exact V.sum_mem fun s _ => by rw [map_smul]; exact V.smul_mem _ (h2 s)
theorem BB.ext {f g : BB p r c T →ₗ[IntegralGroupRing₂ Γ] M} (h0 : ∀ a, f (bX p r c T a) = g (bX p r c T a))
    (h1 : ∀ s, f (bd p r c T s) = g (bd p r c T s)) (h2 : ∀ s, f (bb p r c T s) = g (bb p r c T s)) :
    f = g := LinearMap.ext fun z => BB.top (LinearMap.eqLocus f g) h0 h1 h2 z
end
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
section
variable {Γ H : Type} [Group Γ] [Group H] {X R : Type} [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [Fintype R]
def FramingRelations (γ : R → Γ) (T : Type) : Submodule (IntegralGroupRing₂ Γ) (IntegralGroupRing₂ Γ × (T ⊕ R → IntegralGroupRing₂ Γ)) := Submodule.span _
  {x | ∃ j, x = (o (γ j) - 1, -Pi.single (Sum.inr j) (o (γ j) - 1))}
abbrev W0 (γ : R → Γ) (T : Type) : Type := (IntegralGroupRing₂ Γ × (T ⊕ R → IntegralGroupRing₂ Γ)) ⧸ FramingRelations γ T
def vp (p : H →* Γ) (r : H → X) (c : R → H) (T : Type) [Fintype T] (γ : R → Γ) (h : ∀ j, p (c j) = γ j) :
    BB p r c T →ₗ[IntegralGroupRing₂ Γ] W0 γ T :=
  BB.lift 0 (fun g => (FramingRelations γ T).mkQ (o (p g) - 1, 0)) (fun s => (FramingRelations γ T).mkQ (0, Pi.single s 1))
    (fun a b => by rw [← map_smul, ← map_add]; simp [mul_sub])
    (fun n hn => by rw [hn, map_one, sub_self]; exact map_zero _)
    fun j => by
      rw [← map_smul, h]
      refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨j, ?_⟩)
      simp [← Pi.single_smul]
end

namespace T
def SplittingQuotientExistence : Prop := ∀ (Γ H : Type) [Group Γ] [Group H] [Fintype Γ] (X R T : Type) [AddCommGroup X]
  [Module (IntegralGroupRing₂ Γ) X] [Fintype R] [Fintype T] (p : H →* Γ) (r : H → X) (c : R → H) (γ : R → Γ)
  (h : ∀ j, p (c j) = γ j), Function.Surjective p → Eqv p ⊤ r → (∀ j, c j * c j = 1) →
  (∀ j, γ j ≠ 1) → Function.Injective (bX p r c T) ∧ Function.Exact (bX p r c T) (vp p r c T γ h)
def FinHom : Prop := ∀ (K : Fld) (B : Finset ℕ) (A : Type) [AddCommGroup A] [Finite A],
  FiniteDimensional ℚ K → {f : Gal K → A | (∀ g h, f (g * h) = f g + f h) ∧
    (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal K, (g : G) ∈ Gal N → f g = 0) ∧
    ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g : Gal K, (g : G) ∈ Ine P → f g = 0}.Finite
def RecipNeg : Prop := ∀ (F : Fld) [NumberField F] (c : InfinitePlace F → Gal F) (A : Type)
  [AddCommGroup A] (f : Gal F → A), TR F → (∀ v, IsConjAt F v (c v)) → (∀ a : A, 2 • a = 0) →
  (∀ g h, f (g * h) = f g + f h) →
  (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal F, (g : G) ∈ Gal N → f g = 0) →
  (∀ P : Ideal Zb, P.IsMaximal → (∀ g : Gal F, (g : G) ∈ Dec P → f g = 0) ∨
    (∀ g : Gal F, (g : G) ∈ Ine P → f g = 0) ∨ AutomorphyLiftingStatement.loc F P ≤ Gal (cyc 4)) → ∑ v, f (c v) = 0
end T
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace AugmentationSequences
variable {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {X : Type} [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  {p : H →* Γ} {r : H → X}

def sec (hp : Function.Surjective p) (γ : Γ) : H := (hp γ).choose
theorem p_sec (hp : Function.Surjective p) (γ : Γ) : p (sec hp γ) = γ := (hp γ).choose_spec

def aug : SpG p r →ₗ[IntegralGroupRing₂ Γ] IntegralGroupRing₂ Γ :=
  Sp.lift 0 (fun _ g => o (p g) - 1)
    (fun _ g h => by simp only [Subgroup.coe_mul, map_mul, smul_eq_mul, mul_sub, mul_one]; abel)
    (fun _ n h => by simp [h])
theorem aug_inJ (a : X) : aug (p := p) (r := r) (inJ p _ _ a) = 0 := Sp.lift_inJ _ _ _ _ a
theorem aug_globalCocycle (g : H) : aug (dG p r g) = o (p g) - 1 := by unfold dG; exact Sp.lift_universalCocycle _ _ _ _ _ _

def mu (hp : Function.Surjective p) : IntegralGroupRing₂ Γ →+ SpG p r :=
  AddMonoidHom.mk' (fun l => ∑ γ : Γ, l.coeff γ • dG p r (sec hp γ)) fun a b => by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
theorem mu_o (hp : Function.Surjective p) (γ : Γ) : mu (r := r) hp (o γ) = dG p r (sec hp γ) := by
  simp [mu, o, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem smul_dG_eq_sec (hp : Function.Surjective p) (γ : Γ) (g : H) :
    o γ • dG p r g = dG p r (sec hp (γ * p g)) - dG p r (sec hp γ) +
      inJ p _ _ (o (γ * p g) • r ((sec hp (γ * p g))⁻¹ * sec hp γ * g)) := by
  have hn : p ((sec hp (γ * p g))⁻¹ * sec hp γ * g) = 1 := by simp [p_sec]
  have h1 := globalCocycle_mul (p := p) (r := r) (sec hp γ) g
  have h2 := globalCocycle_mul (p := p) (r := r) (sec hp (γ * p g)) ((sec hp (γ * p g))⁻¹ * sec hp γ * g)
  have h3 : dG p r ((sec hp (γ * p g))⁻¹ * sec hp γ * g) = inJ p _ _ (r ((sec hp (γ * p g))⁻¹ * sec hp γ * g)) :=
    dd_eq_inJ_of_mem_ker (D := fun _ : Unit => ⊤) () ⟨_, trivial⟩ hn
  have e : sec hp (γ * p g) * ((sec hp (γ * p g))⁻¹ * sec hp γ * g) = sec hp γ * g := by group
  rw [e, p_sec] at h2
  rw [p_sec] at h1
  rw [map_smul, ← h3]
  rw [h1] at h2
  rw [← sub_eq_zero]; rw [← sub_eq_zero] at h2; rw [← h2]; abel

theorem sub_mu (hp : Function.Surjective p) (hr : Eqv p ⊤ r) (s : SpG p r) :
    s - mu hp (aug s) ∈ LinearMap.range (inJ p (fun _ : Unit => ⊤) fun _ => r) := by
  let V : AddSubgroup (SpG p r) := (LinearMap.range (inJ p (fun _ : Unit => ⊤) fun _ => r)).toAddSubgroup.comap
    (AddMonoidHom.id (SpG p r) - (mu hp).comp (aug (p := p) (r := r)).toAddMonoidHom)
  refine Sp.topA V (fun a => ?_) (fun γ i g => ?_) s
  · simp only [V, AddSubgroup.mem_comap, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Submodule.mem_toAddSubgroup]
    rw [aug_inJ, map_zero, sub_zero]; exact ⟨a, rfl⟩
  · simp only [V, AddSubgroup.mem_comap, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Submodule.mem_toAddSubgroup]
    have : aug (o γ • dd p (fun _ : Unit => ⊤) (fun _ => r) i g) = o (γ * p g) - o γ := by
      rw [map_smul]; change o γ • aug (dG p r g) = _; rw [aug_globalCocycle, smul_eq_mul, mul_sub, mul_one, map_mul]
    rw [this, map_sub, mu_o, mu_o]
    change o γ • dG p r g - _ ∈ _
    rw [smul_dG_eq_sec hp γ g]
    simp only [add_sub_cancel_left]
    exact ⟨_, rfl⟩

section
variable {R T : Type} [Fintype R] [Fintype T] {c : R → H} {γ : R → Γ}

theorem framingProjection_mk (h : ∀ j, p (c j) = γ j) (s : SpG p r) (u : T ⊕ R → IntegralGroupRing₂ Γ) :
    vp p r c T γ h ((FramingRelationSubmodule p r c T).mkQ (s, u)) = (FramingRelations γ T).mkQ (aug s, u) := by
  have e : vp p r c T γ h ∘ₗ (FramingRelationSubmodule p r c T).mkQ = (FramingRelations γ T).mkQ ∘ₗ aug.prodMap LinearMap.id := by
    refine LinearMap.prod_ext ?_ ?_
    · refine Sp.ext (fun a => ?_) (fun i g => ?_)
      · change vp p r c T γ h (bX p r c T a) = (FramingRelations γ T).mkQ (aug (inJ p (fun _ : Unit => ⊤) (fun _ => r) a), 0)
        simp only [vp, BB.lift_apply_moduleInclusion, aug_inJ, LinearMap.zero_apply]
        rw [Prod.mk_zero_zero, map_zero]
      · change vp p r c T γ h (bd p r c T g.1) = (FramingRelations γ T).mkQ (aug (dG p r g.1), 0)
        simp only [vp, BB.lift_bd, aug_globalCocycle]
    · refine LinearMap.pi_ext' fun s => LinearMap.ext_ring ?_
      have hb : bb p r c T s = (FramingRelationSubmodule p r c T).mkQ (0, Pi.single s 1) := rfl
      simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.coe_single, LinearMap.prodMap_apply,
        map_zero, LinearMap.id_apply, ← hb, vp, BB.lift_apply_framingGenerator]
  exact LinearMap.congr_fun e (s, u)

def th (hp : Function.Surjective p) : IntegralGroupRing₂ Γ × (T ⊕ R → IntegralGroupRing₂ Γ) →+ BB p r c T :=
  (FramingRelationSubmodule p r c T).mkQ.toAddMonoidHom.comp ((mu hp).prodMap (AddMonoidHom.id _))

theorem theta_on_relations (hp : Function.Surjective p) (h : ∀ j, p (c j) = γ j) :
    ∀ w ∈ FramingRelations γ T, th (r := r) (c := c) hp w ∈ LinearMap.range (bX p r c T) := by
  let K : Submodule (IntegralGroupRing₂ Γ) (IntegralGroupRing₂ Γ × (T ⊕ R → IntegralGroupRing₂ Γ)) :=
    { carrier := {w | ∀ b : IntegralGroupRing₂ Γ, th (r := r) (c := c) hp (b • w) ∈ LinearMap.range (bX p r c T)}
      add_mem' := fun {w w'} hw hw' b => by
        rw [smul_add, map_add]; exact Submodule.add_mem _ (hw b) (hw' b)
      zero_mem' := fun b => by rw [smul_zero, map_zero]; exact Submodule.zero_mem _
      smul_mem' := fun a w hw b => by
        change th hp (b • a • w) ∈ _
        rw [smul_smul]; exact hw (b * a) }
  have hK : FramingRelations γ T ≤ K := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩ b
    induction b using IntegralGroupRing₂.ind with
    | h1 δ =>
      have hg : (FramingRelationSubmodule p r c T).mkQ (dG p r (c j), -Pi.single (Sum.inr j) (o (p (c j)) - 1)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨j, rfl⟩)
      have e1 : mu hp (o δ * (o (γ j) - 1)) = o δ • dG p r (c j) -
          inJ p _ _ (o (δ * p (c j)) • r ((sec hp (δ * p (c j)))⁻¹ * sec hp δ * c j)) := by
        rw [smul_dG_eq_sec hp δ (c j), h j, mul_sub, mul_one, ← map_mul, map_sub, mu_o, mu_o]; abel
      change (FramingRelationSubmodule p r c T).mkQ (mu hp (o δ * (o (γ j) - 1)), o δ • -Pi.single (Sum.inr j) (o (γ j) - 1)) ∈ _
      rw [e1, show ((o δ • dG p r (c j) - inJ p _ _ (o (δ * p (c j)) •
          r ((sec hp (δ * p (c j)))⁻¹ * sec hp δ * c j)), o δ • -Pi.single (Sum.inr j) (o (γ j) - 1)) :
          SpG p r × (T ⊕ R → IntegralGroupRing₂ Γ)) = o δ • (dG p r (c j), -Pi.single (Sum.inr j) (o (p (c j)) - 1)) -
          (inJ p _ _ (o (δ * p (c j)) • r ((sec hp (δ * p (c j)))⁻¹ * sec hp δ * c j)), 0) from
          Prod.ext (by simp) (by simp [h j]), map_sub, map_smul, hg, smul_zero, zero_sub]
      exact Submodule.neg_mem _ ⟨_, rfl⟩
    | h2 a b ha hb => rw [add_smul, map_add]; exact Submodule.add_mem _ ha hb
    | h3 n a ha => rw [smul_assoc, map_zsmul]; exact Submodule.smul_of_tower_mem _ n ha
  intro w hw
  have := hK hw 1
  rwa [one_smul] at this

def xc (hp : Function.Surjective p) (r : H → X) (g : H) : CoinducedFunctionModule₂ Γ X := fun δ => r (sec hp δ * g * (sec hp (δ * p g))⁻¹)

def bt (hp : Function.Surjective p) (r : H → X) (c : R → H) (γ : R → Γ) (j : R) : CoinducedFunctionModule₂ Γ X := fun δ =>
  if Fintype.equivFin Γ δ < Fintype.equivFin Γ (δ * γ j) then 0 else xc hp r (c j) (δ * γ j)

theorem xc_eq_sub_one_smul_bt (hp : Function.Surjective p) (hr : Eqv p ⊤ r) (h : ∀ j, p (c j) = γ j)
    (hc : ∀ j, c j * c j = 1) (hγ : ∀ j, γ j ≠ 1) (j : R) :
    xc hp r (c j) = (o (p (c j)) - 1) • bt hp r c γ j := by
  have r1 : r 1 = 0 := by
    have := hr.1 1 trivial 1 trivial (map_one p) (map_one p)
    rw [mul_one] at this; exact left_eq_add.1 this
  have hb2 : γ j * γ j = 1 := by rw [← h j, ← map_mul, hc j, map_one]
  have anti : ∀ δ, xc hp r (c j) δ + xc hp r (c j) (δ * γ j) = 0 := fun δ => by
    simp only [xc, h j]
    rw [mul_assoc δ, hb2, mul_one, ← hr.1 _ trivial _ trivial (by simp [p_sec, h j]) (by simp only [map_mul, map_inv, p_sec, h j]; rw [mul_assoc δ (γ j) (γ j), hb2, mul_one, mul_inv_cancel])]
    rw [show sec hp δ * c j * (sec hp (δ * γ j))⁻¹ * (sec hp (δ * γ j) * c j * (sec hp δ)⁻¹) =
      sec hp δ * (c j * c j) * (sec hp δ)⁻¹ by group, hc j, mul_one, mul_inv_cancel, r1]
  funext δ
  rw [sub_smul, one_smul]
  change _ = (o (p (c j)) • bt hp r c γ j) δ - bt hp r c γ j δ
  rw [CoinducedFunctionModule₂.smul, h j]
  have hne : Fintype.equivFin Γ δ ≠ Fintype.equivFin Γ (δ * γ j) := fun e =>
    hγ j (mul_eq_left.1 ((Fintype.equivFin Γ).injective e).symm)
  have hδ : δ * γ j * γ j = δ := by rw [mul_assoc, hb2, mul_one]
  by_cases hl : Fintype.equivFin Γ δ < Fintype.equivFin Γ (δ * γ j)
  · have : ¬ Fintype.equivFin Γ (δ * γ j) < Fintype.equivFin Γ δ := not_lt.2 hl.le
    simp only [bt, if_pos hl, hδ, if_neg this, sub_zero]
  · have : Fintype.equivFin Γ (δ * γ j) < Fintype.equivFin Γ δ := lt_of_le_of_ne (not_lt.1 hl) hne.symm
    simp only [bt, hδ, if_pos this, if_neg hl, zero_sub]
    exact eq_neg_of_add_eq_zero_left (anti δ)

theorem bX_injective (hp : Function.Surjective p) (hr : Eqv p ⊤ r) (h : ∀ j, p (c j) = γ j)
    (hc : ∀ j, c j * c j = 1) (hγ : ∀ j, γ j ≠ 1) : Function.Injective (bX p r c T) := by
  have hx : ∀ g g', xc hp r (g * g') = xc hp r g + o (p g) • xc hp r g' := fun g g' => funext fun δ => by
    rw [CoinducedFunctionModule₂.add, CoinducedFunctionModule₂.smul]
    simp only [xc]
    rw [← hr.1 _ trivial _ trivial (by simp [p_sec]) (by simp [p_sec, mul_assoc])]
    congr 1
    rw [map_mul, ← mul_assoc]; group
  have hn : ∀ n, p n = 1 → xc hp r n = CoinducedFunctionModule₂.of (Γ := Γ) (AddMonoidHom.id X) (r n) := fun n hn => funext fun δ => by
    change r _ = o δ • r n
    rw [hn, mul_one, hr.2 _ trivial n trivial hn, p_sec]
  let F := BB.lift (T := T) (CoinducedFunctionModule₂.of (Γ := Γ) (AddMonoidHom.id X)) (xc hp r)
    (Sum.elim (fun _ => 0) (bt hp r c γ)) hx hn (xc_eq_sub_one_smul_bt hp hr h hc hγ)
  intro a b e
  have e2 := congrArg (fun z => F z 1) e
  have ha : F (bX p r c T a) = CoinducedFunctionModule₂.of (Γ := Γ) (AddMonoidHom.id X) a := BB.lift_apply_moduleInclusion _ _ _ _ _ _ a
  have hb' : F (bX p r c T b) = CoinducedFunctionModule₂.of (Γ := Γ) (AddMonoidHom.id X) b := BB.lift_apply_moduleInclusion _ _ _ _ _ _ b
  rw [ha, hb'] at e2
  change o (1 : Γ) • a = o (1 : Γ) • b at e2
  rwa [o_one_smul, o_one_smul] at e2

theorem mem_range_bX_of_vp_eq_zero (hp : Function.Surjective p) (hr : Eqv p ⊤ r) (h : ∀ j, p (c j) = γ j) (z : BB p r c T)
    (hz : vp p r c T γ h z = 0) : z ∈ LinearMap.range (bX p r c T) := by
  obtain ⟨⟨s, u⟩, rfl⟩ := (FramingRelationSubmodule p r c T).mkQ_surjective z
  rw [framingProjection_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
  have h1 := theta_on_relations (r := r) hp h _ hz
  obtain ⟨a, ha⟩ := sub_mu hp hr s
  have : (FramingRelationSubmodule p r c T).mkQ (s, u) = th hp (aug s, u) + bX p r c T a := by
    change _ = (FramingRelationSubmodule p r c T).mkQ (mu hp (aug s), u) + (FramingRelationSubmodule p r c T).mkQ (inJ p _ _ a, 0)
    rw [← map_add, Prod.mk_add_mk, ha, add_zero, add_sub_cancel]
  rw [this]
  exact Submodule.add_mem _ h1 ⟨a, rfl⟩
end
end AugmentationSequences

theorem existsBoundaryModule_holds₂ : T.SplittingQuotientExistence := fun Γ H _ _ _ X R T _ _ _ _ p r c γ h hp hr hc hγ =>
  ⟨AugmentationSequences.bX_injective hp hr h hc hγ, fun z => ⟨fun hz => AugmentationSequences.mem_range_bX_of_vp_eq_zero hp hr h z hz, by
    rintro ⟨a, rfl⟩
    simp only [vp, BB.lift_apply_moduleInclusion, LinearMap.zero_apply]⟩⟩
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace AugmentationSequences
variable {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {J I : Type} [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J]
  {p : H →* Γ} {D : I → Subgroup H} {ρ : I → H → J}

def sI (p : H →* Γ) (D : I → Subgroup H) (i : I) (γ : Γ) : Γ := (QuotientGroup.mk γ : Γ ⧸ (D i).map p).out
theorem inv_sI_mul_mem_map (i : I) (γ : Γ) : (sI p D i γ)⁻¹ * γ ∈ (D i).map p :=
  QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk γ : Γ ⧸ (D i).map p))
theorem cosetRepresentative_mul (i : I) (γ : Γ) {g : H} (hg : g ∈ D i) : sI p D i (γ * p g) = sI p D i γ := by
  unfold sI
  congr 1
  refine QuotientGroup.eq.2 ?_
  rw [show (γ * p g)⁻¹ * γ = (p g)⁻¹ by group]
  exact Subgroup.inv_mem _ (Subgroup.mem_map_of_mem p hg)
def tD (p : H →* Γ) (D : I → Subgroup H) (i : I) (γ : Γ) : D i :=
  ⟨(Subgroup.mem_map.1 (inv_sI_mul_mem_map (p := p) (D := D) i γ)).choose,
    (Subgroup.mem_map.1 (inv_sI_mul_mem_map (p := p) (D := D) i γ)).choose_spec.1⟩
theorem map_cosetCorrection (i : I) (γ : Γ) : p (tD p D i γ) = (sI p D i γ)⁻¹ * γ :=
  (Subgroup.mem_map.1 (inv_sI_mul_mem_map (p := p) (D := D) i γ)).choose_spec.2
theorem sI_mul_p_tD (i : I) (γ : Γ) : sI p D i γ * p (tD p D i γ) = γ := by rw [map_cosetCorrection]; group

theorem smul_universalCocycle_eq (i : I) (γ : Γ) (g : D i) :
    o γ • dd p D ρ i g = o (sI p D i γ) • (dd p D ρ i (tD p D i (γ * p g)) - dd p D ρ i (tD p D i γ)) +
      inJ p D ρ (o (sI p D i γ * p (tD p D i (γ * p g))) •
        ρ i ((tD p D i (γ * p g))⁻¹ * tD p D i γ * g : D i)) := by
  have hs := cosetRepresentative_mul (p := p) (D := D) i γ g.2
  have hn : p ((tD p D i (γ * p g))⁻¹ * tD p D i γ * g : D i) = 1 := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, map_cosetCorrection, hs]; group
  have h1 := universalCocycle_mul (p := p) (ρ := ρ) i (tD p D i γ) g
  have h2 := universalCocycle_mul (p := p) (ρ := ρ) i (tD p D i (γ * p g)) ((tD p D i (γ * p g))⁻¹ * tD p D i γ * g)
  have h3 := dd_eq_inJ_of_mem_ker (p := p) (ρ := ρ) i _ hn
  have e : tD p D i (γ * p g) * ((tD p D i (γ * p g))⁻¹ * tD p D i γ * g) = tD p D i γ * g := by group
  rw [e, h1, h3] at h2
  have e2 : o γ • dd p D ρ i g = o (sI p D i γ) • (o (p (tD p D i γ)) • dd p D ρ i g) := by
    rw [smul_smul, ← map_mul, sI_mul_p_tD]
  rw [e2, eq_sub_of_add_eq' h2]
  simp only [map_smul, map_mul, mul_smul, smul_add, smul_sub]; abel

theorem ret (hρ : ∀ i, Eqv p (D i) (ρ i)) : ∃ F : Sp p D ρ →+ J, ∀ a, F (inJ p D ρ a) = a := by
  obtain ⟨F, hF, -⟩ := Sp.exists_addMonoidHom_from_Sp (p := p) (D := D) (ρ := ρ) (AddMonoidHom.id J)
    (fun γ i g => o (sI p D i γ) • ρ i (tD p D i γ * g * (tD p D i (γ * p g))⁻¹ : D i))
    (fun γ i g h => by
      have hg := cosetRepresentative_mul (p := p) (D := D) i γ g.2
      have e : γ * p ↑(g * h) = γ * p g * p h := by simp [mul_assoc]
      have hh := cosetRepresentative_mul (p := p) (D := D) i (γ * p g) h.2
      have q1 : p ↑(tD p D i γ * g * (tD p D i (γ * p g))⁻¹) = 1 := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, map_cosetCorrection, hg]; group
      have q2 : p ↑(tD p D i (γ * p g) * h * (tD p D i (γ * p g * p h))⁻¹) = 1 := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, map_cosetCorrection, hh]; group
      rw [e, hg, ← smul_add, ← (hρ i).1 _ (SetLike.coe_mem _) _ (SetLike.coe_mem _) q1 q2, ← Subgroup.coe_mul]
      congr 3; group)
    (fun γ i n hn => by
      simp only [AddMonoidHom.id_apply]
      rw [hn, mul_one, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, (hρ i).2 _ (tD p D i γ).2 _ n.2 hn,
        smul_smul, ← map_mul, sI_mul_p_tD])
  exact ⟨F, hF⟩

section
variable [Fintype I]
def eps (p : H →* Γ) (D : I → Subgroup H) (ρ : I → H → J) (i : I) : Sp p D ρ →ₗ[IntegralGroupRing₂ Γ] IntegralGroupRing₂ Γ :=
  Sp.lift 0 (fun i' g => if i' = i then o (p g) - 1 else 0)
    (fun i' g h => by
      split_ifs
      · simp only [Subgroup.coe_mul, map_mul, smul_eq_mul, mul_sub, mul_one]; abel
      · simp)
    (fun i' n h => by simp [h])
theorem eps_inJ (i : I) (a : J) : eps p D ρ i (inJ p D ρ a) = 0 := Sp.lift_inJ _ _ _ _ a
theorem localAugmentation_universalCocycle (i i' : I) (g : D i') : eps p D ρ i (dd p D ρ i' g) = if i' = i then o (p g) - 1 else 0 :=
  Sp.lift_universalCocycle _ _ _ _ i' g

def muI (p : H →* Γ) (D : I → Subgroup H) (ρ : I → H → J) (i : I) : IntegralGroupRing₂ Γ →+ Sp p D ρ :=
  AddMonoidHom.mk' (fun l => ∑ γ : Γ, l.coeff γ • (o (sI p D i γ) • dd p D ρ i (tD p D i γ))) fun a b => by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
theorem muI_o (i : I) (γ : Γ) : muI p D ρ i (o γ) = o (sI p D i γ) • dd p D ρ i (tD p D i γ) := by
  simp [muI, o, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem sub_sum_muI_mem_range_inJ (z : Sp p D ρ) :
    z - ∑ i, muI p D ρ i (eps p D ρ i z) ∈ LinearMap.range (inJ p D ρ) := by
  let V : AddSubgroup (Sp p D ρ) := (LinearMap.range (inJ p D ρ)).toAddSubgroup.comap
    (AddMonoidHom.id (Sp p D ρ) - ∑ i, (muI p D ρ i).comp (eps p D ρ i).toAddMonoidHom)
  have hV : ∀ z, z ∈ V ↔ z - ∑ i, muI p D ρ i (eps p D ρ i z) ∈ LinearMap.range (inJ p D ρ) := fun z => by
    simp only [V, AddSubgroup.mem_comap, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      Submodule.mem_toAddSubgroup]
  refine (hV z).1 (Sp.topA V (fun a => (hV _).2 ?_) (fun γ i g => (hV _).2 ?_) z)
  · simp only [eps_inJ, map_zero, Finset.sum_const_zero, sub_zero]; exact ⟨a, rfl⟩
  · have hs := cosetRepresentative_mul (p := p) (D := D) i γ g.2
    rw [Finset.sum_eq_single i (fun i' _ hi' => by rw [map_smul, localAugmentation_universalCocycle, if_neg (Ne.symm hi'), smul_zero, map_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
    rw [map_smul, localAugmentation_universalCocycle, if_pos rfl, smul_eq_mul, mul_sub, mul_one, ← map_mul, map_sub, muI_o, muI_o, hs,
      ← smul_sub, smul_universalCocycle_eq i γ g, add_sub_cancel_left]
    exact ⟨_, rfl⟩

theorem mem_range_inJ_of_eps_eq_zero {z : Sp p D ρ} (h : ∀ i, eps p D ρ i z = 0) : z ∈ LinearMap.range (inJ p D ρ) := by
  have := sub_sum_muI_mem_range_inJ z
  simpa [h] using this
end
end AugmentationSequences
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace AugmentationSequences
variable {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
  [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
  [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntegralGroupRing₂ Γ] X} {κ : Kx →ₗ[IntegralGroupRing₂ Γ] J}
  {pr : Y → J →+ J} {U : Submodule (IntegralGroupRing₂ Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}

theorem inJ_injective (F : Form l p r Φ κ pr U D y ρ c) : Function.Injective (inJ p D ρ) := by
  obtain ⟨G, hG⟩ := ret (p := p) (D := D) (ρ := ρ) F.ρ_eqv
  exact fun a b e => by rw [← hG a, ← hG b, e]

theorem ρ_mem (F : Form l p r Φ κ pr U D y ρ c) (i : T) (n : D i) (hn : p n = 1) : ρ i n ∈ U := by
  have h1 := (F.ρ_range i (ρ i n)).2 ⟨n, n.2, hn, rfl⟩
  have h2 := F.full i 1 (ρ i n)
  rwa [one_smul, h1] at h2

def qU (F : Form l p r Φ κ pr U D y ρ c) : Sp p D ρ →ₗ[IntegralGroupRing₂ Γ] J ⧸ U :=
  Sp.lift U.mkQ (fun _ _ => 0) (fun _ _ _ => by simp) fun i n hn => by
    rw [eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ρ_mem F i n hn

theorem SpU_le_ker_qU (F : Form l p r Φ κ pr U D y ρ c) : SpU p D ρ U ≤ LinearMap.ker (qU F) := by
  intro z hz
  rw [mem_SpU] at hz
  refine (sup_le ?_ (Submodule.span_le.2 ?_) : _ ≤ LinearMap.ker (qU F)) hz
  · rintro _ ⟨a, ha, rfl⟩
    rw [LinearMap.mem_ker, qU, Sp.lift_inJ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ha
  · rintro _ ⟨i, g, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, qU, Sp.lift_universalCocycle]

theorem inJ_mem_SpU_iff (F : Form l p r Φ κ pr U D y ρ c) (a : J) : inJ p D ρ a ∈ SpU p D ρ U ↔ a ∈ U := by
  refine ⟨fun h => ?_, fun h => Submodule.mem_map.2 ⟨(a, 0), ⟨h, trivial⟩, rfl⟩⟩
  have := SpU_le_ker_qU F h
  rwa [LinearMap.mem_ker, qU, Sp.lift_inJ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this

theorem dd_mem_SpU (i : T) (g : D i) : dd p D ρ i g ∈ SpU p D ρ U :=
  Submodule.mem_map.2 ⟨(0, _), ⟨U.zero_mem, trivial⟩, rfl⟩

theorem decomp (z : Sp p D ρ) : ∃ a, z - inJ p D ρ a ∈ SpU p D ρ U := by
  have : z ∈ LinearMap.range (inJ p D ρ) ⊔ SpU p D ρ U :=
    Sp.top _ (fun a => Submodule.mem_sup_left (LinearMap.mem_range_self _ a)) (fun i g => Submodule.mem_sup_right (dd_mem_SpU i g)) z
  obtain ⟨_, ⟨a, rfl⟩, w, hw, e⟩ := Submodule.mem_sup.1 this
  exact ⟨a, by rw [← e, add_sub_cancel_left]; exact hw⟩

theorem tfC (F : Form l p r Φ κ pr U D y ρ c) (z : Sp p D ρ) (h : l • z ∈ SpU p D ρ U) : z ∈ SpU p D ρ U := by
  obtain ⟨a, ha⟩ := decomp (U := U) z
  have h2 : l • inJ p D ρ a ∈ SpU p D ρ U := by
    have := Submodule.sub_mem _ h (Submodule.smul_of_tower_mem _ l ha)
    rwa [smul_sub, sub_sub_cancel] at this
  rw [← map_nsmul, inJ_mem_SpU_iff F] at h2
  have := (inJ_mem_SpU_iff F a).2 (F.tfU a h2)
  simpa using Submodule.add_mem _ ha this

def piB (i : T) : BB p r c T →ₗ[IntegralGroupRing₂ Γ] IntegralGroupRing₂ Γ :=
  BB.lift 0 (fun _ => 0) (fun s => if s = Sum.inl i then 1 else 0) (fun _ _ => by simp) (fun _ _ => by simp)
    fun j => by simp

theorem piB_apply_eq_neg_eps (d : Sp p D ρ →ₗ[IntegralGroupRing₂ Γ] BB p r c T) (hd1 : ∀ a, d (inJ p D ρ a) = bX p r c T (Φ a))
    (hd2 : ∀ i g, d (dd p D ρ i g) = bd p r c T g - (o (p g) - 1) • bb p r c T (Sum.inl i)) (i : T) (z : Sp p D ρ) :
    piB i (d z) = -eps p D ρ i z := by
  have : piB (p := p) (r := r) (c := c) i ∘ₗ d = -eps p D ρ i := Sp.ext (fun a => by
    simp only [LinearMap.comp_apply, hd1, piB, BB.lift_apply_moduleInclusion, LinearMap.neg_apply, eps_inJ, neg_zero,
      LinearMap.zero_apply]) fun i' g => by
    simp only [LinearMap.comp_apply, hd2, piB, map_sub, map_smul, BB.lift_bd, BB.lift_apply_framingGenerator, LinearMap.neg_apply, localAugmentation_universalCocycle,
      Sum.inl.injEq]
    split_ifs <;> simp
  exact LinearMap.congr_fun this z

theorem ker_d (F : Form l p r Φ κ pr U D y ρ c) (d : Sp p D ρ →ₗ[IntegralGroupRing₂ Γ] BB p r c T)
    (hd1 : ∀ a, d (inJ p D ρ a) = bX p r c T (Φ a))
    (hd2 : ∀ i g, d (dd p D ρ i g) = bd p r c T g - (o (p g) - 1) • bb p r c T (Sum.inl i)) (z : Sp p D ρ)
    (hz : d z = 0) : ∃ a, Φ a = 0 ∧ z = inJ p D ρ a := by
  obtain ⟨a, rfl⟩ := mem_range_inJ_of_eps_eq_zero (p := p) (D := D) (ρ := ρ) (z := z) fun i => by
    have := piB_apply_eq_neg_eps d hd1 hd2 i z
    rwa [hz, map_zero, eq_comm, neg_eq_zero] at this
  refine ⟨a, ?_, rfl⟩
  rw [hd1] at hz
  exact bX_injective (γ := fun j => p (c j)) F.surj F.eqv (fun _ => rfl) F.c_sq F.c_ne (by rw [hz, map_zero])
end AugmentationSequences
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace AugmentationSequences
section
variable {Γ : Type} [Group Γ] [Fintype Γ]
def red (S : Subgroup Γ) : IntegralGroupRing₂ Γ →+ IntegralGroupRing₂ Γ :=
  AddMonoidHom.mk' (fun x => ∑ γ : Γ, x.coeff γ • o (QuotientGroup.mk γ : Γ ⧸ S).out) fun a b => by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
theorem red_o (S : Subgroup Γ) (γ : Γ) : red S (o γ) = o (QuotientGroup.mk γ : Γ ⧸ S).out := by
  simp only [red, AddMonoidHom.mk'_apply]
  rw [Finset.sum_eq_single γ (fun b _ hb => by
    rw [show (o γ).coeff b = 0 by simp [o, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Ne.symm hb], zero_smul]) (by simp)]
  rw [show (o γ).coeff γ = 1 by simp [o, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single], one_smul]

abbrev SubgroupAugmentationIdeal₂ (S : Subgroup Γ) : Submodule (IntegralGroupRing₂ Γ) (IntegralGroupRing₂ Γ) := Submodule.span (IntegralGroupRing₂ Γ) {x : IntegralGroupRing₂ Γ | ∃ γ ∈ S, x = o γ - 1}

theorem sub_red (S : Subgroup Γ) (x : IntegralGroupRing₂ Γ) : x - red S x ∈ SubgroupAugmentationIdeal₂ S := by
  induction x using IntegralGroupRing₂.ind with
  | h1 γ =>
    rw [red_o]
    have h : ((QuotientGroup.mk γ : Γ ⧸ S).out)⁻¹ * γ ∈ S := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    rw [show o γ - o (QuotientGroup.mk γ : Γ ⧸ S).out = o (QuotientGroup.mk γ : Γ ⧸ S).out *
      (o (((QuotientGroup.mk γ : Γ ⧸ S).out)⁻¹ * γ) - 1) by rw [mul_sub, ← map_mul, mul_inv_cancel_left, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h, rfl⟩)
  | h2 a b ha hb => rw [map_add, add_sub_add_comm]; exact Submodule.add_mem _ ha hb
  | h3 n a ha => rw [map_zsmul, ← smul_sub]; exact Submodule.smul_of_tower_mem _ n ha

theorem red_IS (S : Subgroup Γ) {x : IntegralGroupRing₂ Γ} (hx : x ∈ SubgroupAugmentationIdeal₂ S) : red S x = 0 := by
  let K : Submodule (IntegralGroupRing₂ Γ) (IntegralGroupRing₂ Γ) :=
    { carrier := {x | ∀ a : IntegralGroupRing₂ Γ, red S (a * x) = 0}
      add_mem' := fun {x x'} hx hx' a => by rw [mul_add, map_add, hx a, hx' a, add_zero]
      zero_mem' := fun a => by rw [mul_zero, map_zero]
      smul_mem' := fun b x hx a => by
        change red S (a * (b * x)) = 0
        rw [← mul_assoc]; exact hx (a * b) }
  have : SubgroupAugmentationIdeal₂ S ≤ K := Submodule.span_le.2 (by
    rintro _ ⟨γ, hγ, rfl⟩ a
    induction a using IntegralGroupRing₂.ind with
    | h1 δ =>
      rw [mul_sub, mul_one, ← map_mul, map_sub, red_o, red_o,
        show (QuotientGroup.mk (δ * γ) : Γ ⧸ S) = QuotientGroup.mk δ from QuotientGroup.eq.2 (by simpa using hγ),
        sub_self]
    | h2 a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
    | h3 n a ha => rw [smul_mul_assoc, map_zsmul, ha, smul_zero])
  simpa using this hx 1

theorem mem_IS (S : Subgroup Γ) (x : IntegralGroupRing₂ Γ) : x ∈ SubgroupAugmentationIdeal₂ S ↔ red S x = 0 := by
  refine ⟨red_IS S, fun h => ?_⟩
  simpa [h] using sub_red S x

theorem permutationModule_eq_zero_of_nsmul_eq_zero₂ {l : ℕ} (hl : l ≠ 0) (S : Subgroup Γ) (x : PermutationModule₂ S) (h : l • x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have h1 := (mem_IS S _).1 h
  rw [map_nsmul] at h1
  exact (mem_IS S x).2 (TateCohomologyHigman.groupRing_eq_zero_of_nsmul_eq_zero hl _ h1)
end

theorem zp2 {A : Type} [Group A] {γ x : A} (h : γ * γ = 1) (hx : x ∈ Subgroup.zpowers γ) : x = 1 ∨ x = γ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  have h2 : γ ^ (2 : ℤ) = 1 := by rw [zpow_two, h]
  rw [← Int.mul_ediv_add_emod k 2, zpow_add, zpow_mul, h2, one_zpow, one_mul]
  rcases Int.emod_two_eq_zero_or_one k with e | e <;> rw [e] <;> simp

section
variable {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {X : Type} [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  {p : H →* Γ} {r : H → X} {R T : Type} [Fintype R] [Fintype T] {c : R → H} {D : T → Subgroup H}

def FramingSubgroups (p : H →* Γ) (D : T → Subgroup H) (c : R → H) : T ⊕ R → Subgroup Γ :=
  Sum.elim (fun i => (D i).map p) fun j => Subgroup.zpowers (p (c j))
abbrev GroupRingProdPermutationModules (p : H →* Γ) (D : T → Subgroup H) (c : R → H) : Type := IntegralGroupRing₂ Γ × ∀ s : T ⊕ R, PermutationModule₂ (FramingSubgroups p D c s)

theorem kill (s : T ⊕ R) {δ : Γ} (hδ : δ ∈ FramingSubgroups p D c s) :
    (o δ - 1) • (Pi.single s (Submodule.Quotient.mk 1) : ∀ s, PermutationModule₂ (FramingSubgroups p D c s)) = 0 := by
  have : (o δ - 1) • (Submodule.Quotient.mk 1 : PermutationModule₂ (FramingSubgroups p D c s)) = 0 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨_, hδ, rfl⟩
  funext s'
  by_cases h : s' = s
  · subst h; simp only [Pi.smul_apply, Pi.single_eq_same, this, Pi.zero_apply]
  · simp only [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, Pi.zero_apply]

def om (D : T → Subgroup H) : BB p r c T →ₗ[IntegralGroupRing₂ Γ] GroupRingProdPermutationModules p D c :=
  BB.lift 0 (fun g => (o (p g) - 1, 0)) (fun s => (1, -Pi.single s (Submodule.Quotient.mk 1)))
    (fun g h => by
      refine Prod.ext ?_ ?_
      · simp only [map_mul, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_sub, mul_one]; abel
      · simp)
    (fun n hn => by simp [hn])
    (fun j => by
      refine Prod.ext (by simp) ?_
      change (0 : ∀ s, PermutationModule₂ (FramingSubgroups p D c s)) = (o (p (c j)) - 1) • -Pi.single (Sum.inr j) (Submodule.Quotient.mk 1)
      rw [smul_neg, kill (Sum.inr j) (Subgroup.mem_zpowers _), neg_zero])
end
end AugmentationSequences
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace AugmentationSequences
section
variable {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {X : Type} [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  {p : H →* Γ} {r : H → X} {R T : Type} [Fintype R] [Fintype T] {c : R → H} {D : T → Subgroup H}

theorem mk_split (z : SpG p r) (u : T ⊕ R → IntegralGroupRing₂ Γ) :
    (FramingRelationSubmodule p r c T).mkQ (z, u) = (FramingRelationSubmodule p r c T).mkQ (z, 0) + ∑ s, u s • bb p r c T s := by
  have : ((z, u) : SpG p r × (T ⊕ R → IntegralGroupRing₂ Γ)) =
      (z, 0) + ∑ s, u s • ((0 : SpG p r), (Pi.single s 1 : T ⊕ R → IntegralGroupRing₂ Γ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · rw [Prod.snd_add, Prod.snd_sum]
      simp only [Prod.smul_snd, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single, zero_add]
  rw [this, map_add, map_sum]
  simp only [map_smul]; rfl

theorem omega_splittingElement (z : SpG p r) : om (c := c) (T := T) D ((FramingRelationSubmodule p r c T).mkQ (z, 0)) = (aug z, 0) := by
  have : om (c := c) (T := T) D ∘ₗ (FramingRelationSubmodule p r c T).mkQ ∘ₗ LinearMap.inl _ _ _ = LinearMap.inl _ _ _ ∘ₗ aug :=
    Sp.ext (fun a => by
      change om D (bX p r c T a) = (aug (inJ p (fun _ : Unit => ⊤) (fun _ => r) a), 0)
      simp only [om, BB.lift_apply_moduleInclusion, aug_inJ, LinearMap.zero_apply, Prod.mk_zero_zero]) fun i g => by
      change om D (bd p r c T g.1) = (aug (dG p r g.1), 0)
      simp only [om, BB.lift_bd, aug_globalCocycle]
  exact LinearMap.congr_fun this z

theorem omega_basisElement (s : T ⊕ R) : om (r := r) (c := c) D (bb p r c T s) = (1, -Pi.single s (Submodule.Quotient.mk 1)) :=
  BB.lift_apply_framingGenerator _ _ _ _ _ _ s

theorem permutationMap_cocycle (g : H) : om (r := r) (c := c) (T := T) D (bd p r c T g) = (o (p g) - 1, 0) :=
  BB.lift_bd _ _ _ _ _ _ g

theorem omega_fst (z : SpG p r) (u : T ⊕ R → IntegralGroupRing₂ Γ) :
    (om (c := c) D ((FramingRelationSubmodule p r c T).mkQ (z, u))).1 = aug z + ∑ s, u s := by
  rw [mk_split, map_add, omega_splittingElement, map_sum]
  simp [omega_basisElement, Prod.fst_sum]

theorem omega_snd (z : SpG p r) (u : T ⊕ R → IntegralGroupRing₂ Γ) (s : T ⊕ R) :
    (om (c := c) D ((FramingRelationSubmodule p r c T).mkQ (z, u))).2 s = -Submodule.Quotient.mk (u s) := by
  rw [mk_split, map_add, omega_splittingElement, map_sum]
  simp only [map_smul, omega_basisElement, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.add_apply,
    Pi.zero_apply, zero_add, Pi.smul_apply, Pi.neg_apply, smul_neg]
  rw [Finset.sum_eq_single s (fun b _ hb => by rw [Pi.single_eq_of_ne (Ne.symm hb), smul_zero, neg_zero])
    (by simp), Pi.single_eq_same, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

theorem th_o (hp : Function.Surjective p) (γ : Γ) (g : H) :
    th (r := r) (c := c) (T := T) hp (o γ * (o (p g) - 1), 0) = o γ • bd p r c T g -
      bX p r c T (o (γ * p g) • r ((sec hp (γ * p g))⁻¹ * sec hp γ * g)) := by
  change (FramingRelationSubmodule p r c T).mkQ (mu hp (o γ * (o (p g) - 1)), 0) = _
  rw [mul_sub, mul_one, ← map_mul, map_sub, mu_o, mu_o,
    show dG p r (sec hp (γ * p g)) - dG p r (sec hp γ) = o γ • dG p r g -
      inJ p _ _ (o (γ * p g) • r ((sec hp (γ * p g))⁻¹ * sec hp γ * g)) by rw [smul_dG_eq_sec hp γ g]; abel,
    show ((o γ • dG p r g - inJ p _ _ (o (γ * p g) • r ((sec hp (γ * p g))⁻¹ * sec hp γ * g)),
      (0 : T ⊕ R → IntegralGroupRing₂ Γ)) : SpG p r × (T ⊕ R → IntegralGroupRing₂ Γ)) = o γ • (dG p r g, 0) -
      (inJ p _ _ (o (γ * p g) • r ((sec hp (γ * p g))⁻¹ * sec hp γ * g)), 0) from Prod.ext (by simp) (by simp),
    map_sub, map_smul]
  rfl
end

section
variable {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
  [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
  [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntegralGroupRing₂ Γ] X} {κ : Kx →ₗ[IntegralGroupRing₂ Γ] J}
  {pr : Y → J →+ J} {U : Submodule (IntegralGroupRing₂ Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}
  (F : Form l p r Φ κ pr U D y ρ c) {d : Sp p D ρ →ₗ[IntegralGroupRing₂ Γ] BB p r c T}
  (hd1 : ∀ a, d (inJ p D ρ a) = bX p r c T (Φ a))
  (hd2 : ∀ i g, d (dd p D ρ i g) = bd p r c T g - (o (p g) - 1) • bb p r c T (Sum.inl i))
include F hd1 hd2

theorem bX_mem_range (x : X) : bX p r c T x ∈ LinearMap.range d := by
  obtain ⟨a, rfl⟩ := F.Φ_surj x; exact ⟨inJ p D ρ a, hd1 a⟩

theorem rel_s (s : T ⊕ R) {δ : Γ} (hδ : δ ∈ FramingSubgroups p D c s) :
    ∃ g, p g = δ ∧ bd p r c T g - (o δ - 1) • bb p r c T s ∈ LinearMap.range d := by
  rcases s with i | j
  · change δ ∈ (D i).map p at hδ
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hδ
    exact ⟨g, rfl, ⟨dd p D ρ i ⟨g, hg⟩, hd2 i ⟨g, hg⟩⟩⟩
  · change δ ∈ Subgroup.zpowers (p (c j)) at hδ
    have h2 : p (c j) * p (c j) = 1 := by rw [← map_mul, F.c_sq j, map_one]
    rcases zp2 h2 hδ with rfl | rfl
    · refine ⟨1, map_one p, ?_⟩
      have : bd p r c T 1 = 0 := by have := bd_mul (p := p) (r := r) (c := c) (T := T) 1 1; simpa using this
      rw [this, map_one, sub_self, zero_smul, sub_zero]; exact Submodule.zero_mem _
    · exact ⟨c j, rfl, by rw [bd_c, sub_self]; exact Submodule.zero_mem _⟩

theorem genK (s : T ⊕ R) (x : IntegralGroupRing₂ Γ) (hx : x ∈ SubgroupAugmentationIdeal₂ (FramingSubgroups p D c s)) :
    x • bb p r c T s - th (c := c) (T := T) F.surj (x, 0) ∈ LinearMap.range d := by
  have hadd : ∀ x x' : IntegralGroupRing₂ Γ, th (r := r) (c := c) (T := T) F.surj (x, 0) + th F.surj (x', 0) = th F.surj (x + x', 0) :=
    fun x x' => by rw [← map_add, Prod.mk_add_mk, add_zero]
  let K : Submodule (IntegralGroupRing₂ Γ) (IntegralGroupRing₂ Γ) :=
    { carrier := {x | ∀ a : IntegralGroupRing₂ Γ, (a * x) • bb p r c T s - th (r := r) (c := c) (T := T) F.surj (a * x, 0) ∈
        LinearMap.range d}
      add_mem' := fun {x x'} hx hx' a => by
        rw [mul_add, add_smul, ← hadd]
        convert Submodule.add_mem _ (hx a) (hx' a) using 1; abel
      zero_mem' := fun a => by
        rw [mul_zero, zero_smul, Prod.mk_zero_zero, map_zero, sub_zero]; exact Submodule.zero_mem _
      smul_mem' := fun b x hx a => by
        change ((a * (b * x)) • _ - th _ (a * (b * x), 0)) ∈ _
        rw [← mul_assoc]; exact hx (a * b) }
  have hK : SubgroupAugmentationIdeal₂ (FramingSubgroups p D c s) ≤ K := Submodule.span_le.2 (by
    rintro _ ⟨δ, hδ, rfl⟩ a
    induction a using IntegralGroupRing₂.ind with
    | h1 γ =>
      obtain ⟨g, rfl, hrel⟩ := rel_s F hd1 hd2 s hδ
      rw [th_o, show (o γ * (o (p g) - 1)) • bb p r c T s - (o γ • bd p r c T g -
          bX p r c T (o (γ * p g) • r ((sec F.surj (γ * p g))⁻¹ * sec F.surj γ * g))) =
          -(o γ • (bd p r c T g - (o (p g) - 1) • bb p r c T s)) +
          bX p r c T (o (γ * p g) • r ((sec F.surj (γ * p g))⁻¹ * sec F.surj γ * g)) by rw [mul_smul, smul_sub]; abel]
      exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ hrel)) (bX_mem_range F hd1 hd2 _)
    | h2 a b ha hb =>
      rw [add_mul, add_smul, ← hadd]
      convert Submodule.add_mem _ ha hb using 1; abel
    | h3 n a ha =>
      rw [smul_mul_assoc, smul_assoc, show ((n • (a * (o δ - 1)), (0 : T ⊕ R → IntegralGroupRing₂ Γ)) : IntegralGroupRing₂ Γ × (T ⊕ R → IntegralGroupRing₂ Γ)) =
        n • (a * (o δ - 1), 0) from Prod.ext rfl (by simp), map_zsmul, ← smul_sub]
      exact Submodule.smul_of_tower_mem _ n ha)
  simpa using hK hx 1

theorem permutationMap_differential : om (r := r) (c := c) D ∘ₗ d = 0 := Sp.ext (fun a => by
    simp only [LinearMap.comp_apply, hd1, om, BB.lift_apply_moduleInclusion, LinearMap.zero_apply]) fun i g => by
  simp only [LinearMap.comp_apply, hd2, map_sub, map_smul, omega_basisElement, permutationMap_cocycle, LinearMap.zero_apply]
  refine Prod.ext ?_ ?_
  · simp
  · change (0 : ∀ s, PermutationModule₂ (FramingSubgroups p D c s)) - (o (p g) - 1) •
      -(Pi.single (Sum.inl i) (Submodule.Quotient.mk 1) : ∀ s, PermutationModule₂ (FramingSubgroups p D c s)) = 0
    rw [smul_neg, kill (Sum.inl i) (Subgroup.mem_map_of_mem p g.2), neg_zero, sub_zero]

theorem mem_range_of_om_eq_zero (b : BB p r c T) (hb : om D b = 0) : b ∈ LinearMap.range d := by
  obtain ⟨⟨z, u⟩, rfl⟩ := (FramingRelationSubmodule p r c T).mkQ_surjective b
  have h1 : aug z + ∑ s, u s = 0 := by rw [← omega_fst (D := D), hb]; rfl
  have h2 : ∀ s, u s ∈ SubgroupAugmentationIdeal₂ (FramingSubgroups p D c s) := fun s => by
    have := omega_snd (c := c) (D := D) z u s
    rw [hb, Prod.snd_zero, Pi.zero_apply, eq_comm, neg_eq_zero, Submodule.Quotient.mk_eq_zero] at this
    exact this
  obtain ⟨a, ha⟩ := sub_mu F.surj F.eqv z
  have e0 : (FramingRelationSubmodule p r c T).mkQ (z, 0) = bX p r c T a + th (c := c) (T := T) F.surj (aug z, 0) := by
    change _ = (FramingRelationSubmodule p r c T).mkQ (inJ p _ _ a, 0) + (FramingRelationSubmodule p r c T).mkQ (mu F.surj (aug z), 0)
    rw [← map_add, Prod.mk_add_mk, add_zero, ha, sub_add_cancel]
  have e1 : ∑ s, th (r := r) (c := c) (T := T) F.surj (u s, 0) = th F.surj (∑ s, u s, 0) := by
    rw [← map_sum]; congr 1; exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  have e2 : ∑ s, u s = -aug z := eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact h1)
  have e : (FramingRelationSubmodule p r c T).mkQ (z, u) = bX p r c T a +
      ∑ s, (u s • bb p r c T s - th (r := r) (c := c) (T := T) F.surj (u s, 0)) := by
    rw [mk_split, Finset.sum_sub_distrib, e1, e2, e0,
      show ((-aug z, (0 : T ⊕ R → IntegralGroupRing₂ Γ)) : IntegralGroupRing₂ Γ × (T ⊕ R → IntegralGroupRing₂ Γ)) = -(aug z, 0) from Prod.ext rfl (by simp),
      map_neg]
    abel
  rw [e]
  exact Submodule.add_mem _ (bX_mem_range F hd1 hd2 a) (Submodule.sum_mem _ fun s _ => genK F hd1 hd2 s _ (h2 s))

theorem tfB (b : BB p r c T) (h : l • b ∈ LinearMap.range d) : b ∈ LinearMap.range d := by
  obtain ⟨z, hz⟩ := h
  have hl : l ≠ 0 := F.prime.ne_zero
  have h0 : l • om (r := r) (c := c) D b = 0 := by
    rw [← map_nsmul, ← hz, ← LinearMap.comp_apply, permutationMap_differential F hd1 hd2, LinearMap.zero_apply]
  refine mem_range_of_om_eq_zero F hd1 hd2 b (Prod.ext (TateCohomologyHigman.groupRing_eq_zero_of_nsmul_eq_zero hl _ (by simpa using congrArg Prod.fst h0)) (funext fun s =>
    permutationModule_eq_zero_of_nsmul_eq_zero₂ hl _ _ ?_))
  have := congrArg (fun w => w.2 s) h0
  simpa using this
end
end AugmentationSequences
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace AugmentationSequences
section
variable {Γ : Type} [Group Γ] {σ : Type} [Fintype σ]
  {M : σ → Type} [∀ s, AddCommGroup (M s)] [∀ s, Module (IntegralGroupRing₂ Γ) (M s)]

def prF (M : σ → Type) [∀ s, AddCommGroup (M s)] [∀ s, Module (IntegralGroupRing₂ Γ) (M s)] (F : Finset σ) :
    (∀ s, M s) →ₗ[IntegralGroupRing₂ Γ] (∀ s, M s) :=
  LinearMap.pi fun s => if s ∈ F then LinearMap.proj s else 0
theorem prF_apply (F : Finset σ) (v : ∀ s, M s) (s : σ) : prF (Γ := Γ) M F v s = if s ∈ F then v s else 0 := by
  simp only [prF, LinearMap.pi_apply]; split_ifs <;> simp
theorem mem_range_prF (F : Finset σ) (v : ∀ s, M s) : v ∈ LinearMap.range (prF (Γ := Γ) M F) ↔ ∀ s ∉ F, v s = 0 := by
  constructor
  · rintro ⟨w, rfl⟩ s hs; rw [prF_apply, if_neg hs]
  · intro h; refine ⟨v, funext fun s => ?_⟩
    rw [prF_apply]; split_ifs with hs
    · rfl
    · exact (h s hs).symm

theorem hpi [∀ s, Module.Finite (IntegralGroupRing₂ Γ) (M s)] {h : ModuleCat.{0} (IntegralGroupRing₂ Γ) → ℤ} (hh : Add h) :
    h (ModuleCat.of _ (∀ s, M s)) = ∑ s, h (ModuleCat.of _ (M s)) := by
  have key : ∀ F : Finset σ, h (ModuleCat.of _ (LinearMap.range (prF (Γ := Γ) M F))) =
      ∑ s ∈ F, h (ModuleCat.of _ (M s)) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have : Subsingleton (LinearMap.range (prF (Γ := Γ) M ∅)) := ⟨fun a b => Subtype.ext (by
        have ha := (mem_range_prF _ _).1 a.2; have hb := (mem_range_prF _ _).1 b.2
        funext s; rw [ha s (Finset.notMem_empty s), hb s (Finset.notMem_empty s)])⟩
      rw [Finset.sum_empty]; exact hh.2 _ inferInstance
    | insert a F ha ih =>
      have hle : LinearMap.range (prF (Γ := Γ) M F) ≤ LinearMap.range (prF M (insert a F)) := fun v hv =>
        (mem_range_prF _ _).2 fun s hs => (mem_range_prF _ _).1 hv s fun h' => hs (Finset.mem_insert_of_mem h')
      rw [Finset.sum_insert ha, ← ih, add_comm]
      refine hh.1 (ModuleCat.of _ (LinearMap.range (prF (Γ := Γ) M F)))
        (ModuleCat.of _ (LinearMap.range (prF (Γ := Γ) M (insert a F)))) (ModuleCat.of _ (M a))
        (Submodule.inclusion hle) ((LinearMap.proj a).comp (Submodule.subtype _)) inferInstance
        (Submodule.inclusion_injective hle) (fun v => ?_) (fun m => ?_)
      · constructor
        · intro hv
          refine ⟨⟨v.1, (mem_range_prF _ _).2 fun s hs => ?_⟩, rfl⟩
          by_cases e : s = a
          · subst e; exact hv
          · exact (mem_range_prF _ _).1 v.2 s fun h' => hs ((Finset.mem_insert.1 h').resolve_left e)
        · rintro ⟨w, rfl⟩
          exact (mem_range_prF _ _).1 w.2 a ha
      · refine ⟨⟨Pi.single a m, (mem_range_prF _ _).2 fun s hs => ?_⟩, ?_⟩
        · rw [Pi.single_eq_of_ne fun e => hs (by subst e; exact Finset.mem_insert_self _ _)]
        · simp
  have htop : LinearMap.range (prF (Γ := Γ) M Finset.univ) = ⊤ :=
    eq_top_iff.2 fun v _ => (mem_range_prF _ _).2 fun s hs => absurd (Finset.mem_univ s) hs
  rw [← key]
  exact (AbstractTraceModEll.add_iso hh ((LinearEquiv.ofEq _ _ htop).trans (LinearEquiv.ofTop ⊤ rfl))).symm
end
end AugmentationSequences
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace AugmentationSequences
section
variable {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
  [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
  [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntegralGroupRing₂ Γ] X} {κ : Kx →ₗ[IntegralGroupRing₂ Γ] J}
  {pr : Y → J →+ J} {U : Submodule (IntegralGroupRing₂ Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}
  (F : Form l p r Φ κ pr U D y ρ c) {d : Sp p D ρ →ₗ[IntegralGroupRing₂ Γ] BB p r c T}
  (hd1 : ∀ a, d (inJ p D ρ a) = bX p r c T (Φ a))
  (hd2 : ∀ i g, d (dd p D ρ i g) = bd p r c T g - (o (p g) - 1) • bb p r c T (Sum.inl i))
include F hd1 hd2

theorem bXΦ_mem (u : J) (hu : u ∈ U) : bX p r c T (Φ u) ∈ (SpU p D ρ U).map d :=
  hd1 u ▸ Submodule.mem_map_of_mem ((inJ_mem_SpU_iff F u).2 hu)

theorem fgQ : Module.Finite (IntegralGroupRing₂ Γ) (BB p r c T ⧸ (SpU p D ρ U).map d) := by
  have := F.fin
  let N := (SpU p D ρ U).map d
  let rep : X ⧸ U.map Φ → X := fun q => (Submodule.mkQ_surjective _ q).choose
  have hrep : ∀ q, Submodule.Quotient.mk (rep q) = q := fun q => (Submodule.mkQ_surjective _ q).choose_spec
  let f : (X ⧸ U.map Φ) ⊕ (T ⊕ R) ⊕ Γ → BB p r c T ⧸ N :=
    Sum.elim (fun q => N.mkQ (bX p r c T (rep q)))
      (Sum.elim (fun s => N.mkQ (bb p r c T s)) fun γ => N.mkQ (bd p r c T (sec F.surj γ)))
  let V := (Submodule.span (IntegralGroupRing₂ Γ) (Set.range f)).comap N.mkQ
  have hX : ∀ a, bX p r c T a ∈ V := fun a => by
    have e : N.mkQ (bX p r c T a) = f (Sum.inl (Submodule.Quotient.mk a)) := by
      refine (Submodule.Quotient.eq N).2 ?_
      obtain ⟨u, hu, hΦ⟩ := Submodule.mem_map.1 ((Submodule.Quotient.eq _).1 (hrep (Submodule.Quotient.mk a)))
      rw [← map_sub, ← neg_sub, ← hΦ, map_neg]
      exact Submodule.neg_mem _ (bXΦ_mem F hd1 hd2 u hu)
    show N.mkQ (bX p r c T a) ∈ Submodule.span (IntegralGroupRing₂ Γ) (Set.range f)
    rw [e]; exact Submodule.subset_span ⟨_, rfl⟩
  have hV : ∀ b, b ∈ V := BB.top V hX (fun g => by
      have e : bd p r c T g = bd p r c T (sec F.surj (p g)) + o (p g) • bX p r c T (r ((sec F.surj (p g))⁻¹ * g)) := by
        have e1 := bd_mul (p := p) (r := r) (c := c) (T := T) (sec F.surj (p g)) ((sec F.surj (p g))⁻¹ * g)
        rw [mul_inv_cancel_left, p_sec, bd_ker ((sec F.surj (p g))⁻¹ * g) (by simp [p_sec])] at e1
        exact e1
      rw [e]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hX _))
      exact Submodule.subset_span ⟨Sum.inr (Sum.inr (p g)), rfl⟩)
    fun s => Submodule.subset_span ⟨Sum.inr (Sum.inl s), rfl⟩
  refine Module.finite_def.2 (Submodule.fg_def.2 ⟨Set.range f, Set.finite_range f, eq_top_iff.2 fun x _ => ?_⟩)
  obtain ⟨b, rfl⟩ := N.mkQ_surjective x
  exact hV b

theorem eu1 {h : ModuleCat.{0} (IntegralGroupRing₂ Γ) → ℤ} (hh : Add h) :
    h (ModuleCat.of _ (BB p r c T ⧸ (SpU p D ρ U).map d)) = h (ModuleCat.of _ (BB p r c T ⧸ LinearMap.range d)) := by
  have := F.fin
  have := fgQ F hd1 hd2
  let N := (SpU p D ρ U).map d
  let S' : Submodule (IntegralGroupRing₂ Γ) (BB p r c T ⧸ N) := (LinearMap.range d).map N.mkQ
  let ψ : (X ⧸ U.map Φ) →ₗ[IntegralGroupRing₂ Γ] BB p r c T ⧸ N := (U.map Φ).liftQ (N.mkQ ∘ₗ bX p r c T) (by
    rintro _ ⟨u, hu, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact bXΦ_mem F hd1 hd2 u hu)
  have hsub : (S' : Set (BB p r c T ⧸ N)) ⊆ Set.range ψ := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    obtain ⟨a, ha⟩ := decomp (U := U) z
    refine ⟨Submodule.Quotient.mk (Φ a), ?_⟩
    rw [Submodule.liftQ_apply, LinearMap.comp_apply, ← hd1, Submodule.mkQ_apply, Submodule.mkQ_apply]
    refine (Submodule.Quotient.eq N).2 ?_
    rw [← map_sub, ← neg_sub, map_neg]
    exact N.neg_mem (Submodule.mem_map_of_mem ha)
  have : Finite S' := (Set.Finite.subset (Set.finite_range ψ) hsub).to_subtype
  have e1 := hh.1 (ModuleCat.of _ S') (ModuleCat.of _ (BB p r c T ⧸ N)) (ModuleCat.of _ ((BB p r c T ⧸ N) ⧸ S'))
    S'.subtype S'.mkQ inferInstance S'.injective_subtype (LinearMap.exact_subtype_mkQ S') S'.mkQ_surjective
  rw [e1, hh.2 (ModuleCat.of _ S') inferInstance, zero_add]
  exact (AbstractTraceModEll.add_iso hh (Submodule.quotientQuotientEquivQuotient N (LinearMap.range d)
    (LinearMap.map_le_range)).symm).symm
end

section
variable {Γ : Type} [Group Γ] [Fintype Γ]
def toTop (S : Subgroup Γ) : PermutationModule₂ S →ₗ[IntegralGroupRing₂ Γ] PermutationModule₂ (⊤ : Subgroup Γ) :=
  (SubgroupAugmentationIdeal₂ S).liftQ (SubgroupAugmentationIdeal₂ (⊤ : Subgroup Γ)).mkQ (by
    rw [Submodule.ker_mkQ]
    exact Submodule.span_mono (fun y (hy : ∃ γ ∈ S, y = o γ - 1) => (⟨hy.choose, trivial, hy.choose_spec.2⟩ :
      ∃ γ ∈ (⊤ : Subgroup Γ), y = o γ - 1)))
theorem toTop_mk (S : Subgroup Γ) (x : IntegralGroupRing₂ Γ) :
    toTop S (Submodule.Quotient.mk x) = (Submodule.Quotient.mk x : PermutationModule₂ (⊤ : Subgroup Γ)) := rfl
end
end AugmentationSequences
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace AugmentationSequences
section
variable {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {X : Type} [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  {p : H →* Γ} {r : H → X} {R T : Type} [Fintype R] [Fintype T] {c : R → H} {D : T → Subgroup H}

def epT (p : H →* Γ) (D : T → Subgroup H) (c : R → H) : GroupRingProdPermutationModules p D c →ₗ[IntegralGroupRing₂ Γ] PermutationModule₂ (⊤ : Subgroup Γ) :=
  (SubgroupAugmentationIdeal₂ (⊤ : Subgroup Γ)).mkQ ∘ₗ LinearMap.fst _ _ _ +
    ∑ s, toTop (FramingSubgroups p D c s) ∘ₗ LinearMap.proj s ∘ₗ LinearMap.snd _ _ _
theorem epT_apply (w : GroupRingProdPermutationModules p D c) :
    epT p D c w = Submodule.Quotient.mk w.1 + ∑ s, toTop (FramingSubgroups p D c s) (w.2 s) := by
  simp [epT, LinearMap.sum_apply]

theorem totalAugmentation_permutationMap₂ (b : BB p r c T) : epT p D c (om D b) = 0 := by
  have : epT p D c ∘ₗ om (r := r) (c := c) (T := T) D = 0 := BB.ext (fun a => by
      simp [om, BB.lift_apply_moduleInclusion]) (fun g => by
      rw [LinearMap.comp_apply, permutationMap_cocycle, epT_apply, LinearMap.zero_apply]
      simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero]
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨p g, trivial, rfl⟩)) fun s => by
    rw [LinearMap.comp_apply, omega_basisElement, epT_apply, LinearMap.zero_apply]
    dsimp only
    rw [Finset.sum_eq_single s (fun b _ hb => by rw [Pi.neg_apply, Pi.single_eq_of_ne hb, neg_zero, map_zero])
      (by simp), Pi.neg_apply, Pi.single_eq_same, map_neg, toTop_mk, add_neg_cancel]
  exact LinearMap.congr_fun this b

theorem mk_zero_mem_range_om (hp : Function.Surjective p) (κ : IntegralGroupRing₂ Γ) (hκ : κ ∈ SubgroupAugmentationIdeal₂ (⊤ : Subgroup Γ)) :
    ((κ, 0) : GroupRingProdPermutationModules p D c) ∈ LinearMap.range (om (r := r) (c := c) (T := T) D) := by
  have : SubgroupAugmentationIdeal₂ (⊤ : Subgroup Γ) ≤ (LinearMap.range (om (r := r) (c := c) (T := T) D)).comap
      (LinearMap.inl (IntegralGroupRing₂ Γ) (IntegralGroupRing₂ Γ) (∀ s, PermutationModule₂ (FramingSubgroups p D c s))) := Submodule.span_le.2 (by
    rintro _ ⟨γ, -, rfl⟩
    exact ⟨bd p r c T (sec hp γ), by rw [permutationMap_cocycle, p_sec]; rfl⟩)
  exact this hκ

theorem mem_range_om_of_epT_eq_zero (hp : Function.Surjective p) (w : GroupRingProdPermutationModules p D c) (hw : epT p D c w = 0) :
    w ∈ LinearMap.range (om (r := r) (c := c) (T := T) D) := by
  obtain ⟨v0, v⟩ := w
  let μ : T ⊕ R → IntegralGroupRing₂ Γ := fun s => (Submodule.mkQ_surjective _ (v s)).choose
  have hμ : ∀ s, (Submodule.Quotient.mk (μ s) : PermutationModule₂ (FramingSubgroups p D c s)) = v s := fun s =>
    (Submodule.mkQ_surjective _ (v s)).choose_spec
  have h1 : om (r := r) (c := c) (T := T) D ((FramingRelationSubmodule p r c T).mkQ (0, fun s => -μ s)) = (-∑ s, μ s, v) := by
    refine Prod.ext ?_ (funext fun s => ?_)
    · rw [omega_fst, map_zero, zero_add, Finset.sum_neg_distrib]
    · rw [omega_snd, Submodule.Quotient.mk_neg, neg_neg, hμ]
  have hκ : v0 + ∑ s, μ s ∈ SubgroupAugmentationIdeal₂ (⊤ : Subgroup Γ) := by
    rw [epT_apply] at hw
    simp only [← hμ, toTop_mk] at hw
    have e : (Submodule.Quotient.mk (v0 + ∑ s, μ s) : PermutationModule₂ (⊤ : Subgroup Γ)) = 0 := by
      rw [Submodule.Quotient.mk_add, ← hw]; congr 1; exact map_sum (SubgroupAugmentationIdeal₂ (⊤ : Subgroup Γ)).mkQ μ Finset.univ
    exact (Submodule.Quotient.mk_eq_zero _).1 e
  obtain ⟨b, hb⟩ := mk_zero_mem_range_om (r := r) (c := c) (T := T) (D := D) hp _ hκ
  refine ⟨(FramingRelationSubmodule p r c T).mkQ (0, fun s => -μ s) + b, ?_⟩
  rw [map_add, h1, hb]
  exact Prod.ext (by simp only [Prod.fst_add]; abel) (by simp only [Prod.snd_add, add_zero])
end

section
variable {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
  [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
  [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntegralGroupRing₂ Γ] X} {κ : Kx →ₗ[IntegralGroupRing₂ Γ] J}
  {pr : Y → J →+ J} {U : Submodule (IntegralGroupRing₂ Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}
  (F : Form l p r Φ κ pr U D y ρ c) {d : Sp p D ρ →ₗ[IntegralGroupRing₂ Γ] BB p r c T}
  (hd1 : ∀ a, d (inJ p D ρ a) = bX p r c T (Φ a))
  (hd2 : ∀ i g, d (dd p D ρ i g) = bd p r c T g - (o (p g) - 1) • bb p r c T (Sum.inl i))
include F hd1 hd2

theorem eu2 {h : ModuleCat.{0} (IntegralGroupRing₂ Γ) → ℤ} (hh : Add h) :
    h (ModuleCat.of _ (GroupRingProdPermutationModules p D c)) = h (ModuleCat.of _ (BB p r c T ⧸ LinearMap.range d)) +
      h (ModuleCat.of _ (PermutationModule₂ (⊤ : Subgroup Γ))) := by
  let omQ : (BB p r c T ⧸ LinearMap.range d) →ₗ[IntegralGroupRing₂ Γ] GroupRingProdPermutationModules p D c := (LinearMap.range d).liftQ (om D) (by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, permutationMap_differential F hd1 hd2, LinearMap.zero_apply])
  have hq : ∀ b, omQ (Submodule.Quotient.mk b) = om D b := fun b => rfl
  refine hh.1 (ModuleCat.of _ (BB p r c T ⧸ LinearMap.range d)) (ModuleCat.of _ (GroupRingProdPermutationModules p D c))
    (ModuleCat.of _ (PermutationModule₂ (⊤ : Subgroup Γ))) omQ (epT p D c) inferInstance (fun x y e => ?_) (fun w => ?_) (fun z => ?_)
  · obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨b', rfl⟩ := Submodule.mkQ_surjective _ y
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, hq, hq] at e
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact mem_range_of_om_eq_zero F hd1 hd2 _ (by rw [map_sub, e, sub_self])
  · constructor
    · intro hw
      obtain ⟨b, hb⟩ := mem_range_om_of_epT_eq_zero (r := r) F.surj w hw
      exact ⟨(Submodule.Quotient.mk b : BB p r c T ⧸ LinearMap.range d), (hq b).trans hb⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
      exact totalAugmentation_permutationMap₂ b
  · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
    refine ⟨(v, 0), ?_⟩
    rw [epT_apply]
    simp

theorem eu3 {h : ModuleCat.{0} (IntegralGroupRing₂ Γ) → ℤ} (hh : Add h) :
    h (ModuleCat.of _ (GroupRingProdPermutationModules p D c)) = h (ModuleCat.of _ (IntegralGroupRing₂ Γ)) +
      (∑ i, h (ModuleCat.of _ (PermutationModule₂ ((D i).map p))) + ∑ j, h (ModuleCat.of _ (PermutationModule₂ (Subgroup.zpowers (p (c j)))))) := by
  have := hh.1 (ModuleCat.of _ (IntegralGroupRing₂ Γ)) (ModuleCat.of _ (GroupRingProdPermutationModules p D c)) (ModuleCat.of _ (∀ s, PermutationModule₂ (FramingSubgroups p D c s)))
    (LinearMap.inl _ _ _) (LinearMap.snd _ _ _) inferInstance LinearMap.inl_injective Function.Exact.inl_snd
    LinearMap.snd_surjective
  rw [this, hpi hh, Fintype.sum_sum_type]
  rfl

theorem eulerB {h : ModuleCat.{0} (IntegralGroupRing₂ Γ) → ℤ} (hh : Add h) :
    h (ModuleCat.of _ (BB p r c T ⧸ (SpU p D ρ U).map d)) =
      h (ModuleCat.of _ ((SpU p D ρ U).comap (inJ p D ρ ∘ₗ κ))) + h (ModuleCat.of _ (IntegralGroupRing₂ Γ)) := by
  have := F.fgE
  have heq : (SpU p D ρ U).comap (inJ p D ρ ∘ₗ κ) = U.comap κ := by
    ext x; rw [Submodule.mem_comap, Submodule.mem_comap, LinearMap.comp_apply, inJ_mem_SpU_iff F]
  rw [AbstractTraceModEll.add_iso hh (LinearEquiv.ofEq _ _ heq), eu1 F hd1 hd2 hh]
  have e2 := eu2 F hd1 hd2 hh
  have e3 := eu3 F hd1 hd2 hh
  have e4 := F.euler h hh
  linarith
end
end AugmentationSequences
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F NumberField
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.T
def DualCocyclesOfKummerGenerators : Prop := ∀ (l : ℕ) (E : Dat l) (k M M' : Type) [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup M'] [Module k M'] (a : G → M ≃ₗ[k] M) (a' : G → M' ≃ₗ[k] M')
  (B : M →ₗ[k] M' →ₗ[k] k) (Q : Finset (Ideal Zb)) (e : Ideal Zb → M) (w : Ideal Zb → ClassFieldsTheory.Pl E.K),
  Setup l E.F k M M' a a' B E.T → (∀ g ∈ Gal E.K, a g = 1) →
  (∀ P ∈ Q, P.IsMaximal ∧ Out E.F E.T P ∧ P.under (𝓞 E.K) = (w P).asIdeal) →
  (∀ P ∈ Q, AutomorphyLiftingStatement.loc E.F P ≤ Gal (cyc l)) → (∀ P ∈ Q, ∀ g ∈ AutomorphyLiftingStatement.loc E.F P, a g (e P) = e P) →
  (∀ P ∈ Q, ∀ g ∈ AutomorphyLiftingStatement.loc E.F P, ∃ n : ℕ, ¬ l ∣ n ∧ g ^ n ∈ Gal E.K) →
  ∃ Θ : (Gal E.F → M →+ Additive Qbˣ) → Gal E.F → M',
    let S := {φ : Gal E.F → M →+ Additive Qbˣ |
      (∀ g h m, ((φ (g * h) m).toMul : Qb) = (φ g m).toMul * (g : G) ((φ h ((a g)⁻¹ m)).toMul : Qbˣ)) ∧
      (∀ g m, l • φ g m = 0) ∧ ∀ m, ∃ (α : Qbˣ) (b : E.Kˣ), (α : Qb) ^ l = ((b : E.K) : Qb) ∧
        (∀ g : Gal E.F, (g : G) ∈ Gal E.K → ((φ g m).toMul : Qb) * α = (g : G) α) ∧
        (∀ v : ClassFieldsTheory.Pl E.K, (∀ P (γ : E.Γ), γ • E.y P ≠ v) → (l : ℤ) ∣ od (evI v (principalIdele₄ E.K b))) ∧
        ∀ P ∈ Q, (∃ t : k, m = t • e P) → ∃ z, evI (w P) (principalIdele₄ E.K b) = z ^ l}
    Set.InjOn Θ S ∧ Set.MapsTo Θ S (DualSelmerCocycles₃ E.F a' E.T Q fun P => B (e P))
def EquivariantHomEqDualInvariants : Prop := ∀ (l : ℕ) (F : Fld) (k M M' : Type) [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup M'] [Module k M'] (a : G → M ≃ₗ[k] M) (a' : G → M' ≃ₗ[k] M')
  (B : M →ₗ[k] M' →ₗ[k] k) (T : Finset (Ideal Zb)), Setup l F k M M' a a' B T →
  ∃ Θ : (M →+ Additive Qbˣ) → M', Function.Injective Θ ∧ ∀ μ : M →+ Additive Qbˣ,
    (∀ g ∈ Gal F, ∀ m, ((μ (a g m)).toMul : Qb) = g ((μ m).toMul : Qbˣ)) → Θ μ ∈ H0 F a'
def CohomologicallyTrivialModule : Prop := ∀ (l : ℕ) (Γ H : Type) [Group Γ] [Group H] [Fintype Γ] (p : H →* Γ)
  (X J Kx Y T R : Type) [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J]
  [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx] [MulAction Γ Y] [Fintype T] [Fintype R] (r : H → X)
  (Φ : J →ₗ[IntegralGroupRing₂ Γ] X) (κ : Kx →ₗ[IntegralGroupRing₂ Γ] J) (pr : Y → J →+ J) (U : Submodule (IntegralGroupRing₂ Γ) J)
  (D : T → Subgroup H) (y : T → Y) (ρ : T → H → J) (c : R → H), Form l p r Φ κ pr U D y ρ c →
  ∀ P : Sylow l Γ, TateCohomologyVanishes₂ (P : Subgroup Γ) (BB p r c T)
end PolarisedDeformation.GreenbergWilesCohomology.T
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.GroupRingAuxiliaryCharacter

variable {l : ℕ} [Fact l.Prime] (ζ : Qbˣ) (hζ : IsPrimitiveRoot ζ l)

def chi : ZMod l →+ Additive Qbˣ :=
  ZMod.lift l ⟨zmultiplesHom _ (Additive.ofMul ζ), by
    change ((l : ℤ)) • Additive.ofMul ζ = 0
    rw [← ofMul_zpow, zpow_natCast, hζ.pow_eq_one]; rfl⟩

theorem chi_int (x : ℤ) : chi ζ hζ (x : ZMod l) = Additive.ofMul (ζ ^ x) := by
  simp [chi, ZMod.lift_coe, ofMul_zpow]

theorem chi_nat (n : ℕ) : chi ζ hζ (n : ZMod l) = Additive.ofMul (ζ ^ n) := by
  have := chi_int ζ hζ n
  rwa [Int.cast_natCast, zpow_natCast] at this

theorem chi_inj : Function.Injective (chi ζ hζ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  rw [← ZMod.natCast_zmod_val x, chi_nat] at hx
  have h1 : ζ ^ x.val = 1 := by
    have := congrArg Additive.toMul hx; simpa using this
  rw [← ZMod.natCast_zmod_val x]
  exact (ZMod.natCast_eq_zero_iff _ _).2 ((hζ.pow_eq_one_iff_dvd _).1 h1)

theorem chi_range (y : Additive Qbˣ) (hy : l • y = 0) : y ∈ (chi ζ hζ).range := by
  have h1 : (Additive.toMul y) ^ l = 1 := by
    have := congrArg Additive.toMul hy; simpa using this
  have h2 : ((Additive.toMul y : Qbˣ) : Qb) ^ l = 1 := by
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  obtain ⟨i, -, hi⟩ := (IsPrimitiveRoot.coe_units_iff.2 hζ).eq_pow_of_pow_eq_one h2
  refine ⟨i, ?_⟩
  rw [chi_nat]
  exact congrArg Additive.ofMul (Units.ext (by rw [Units.val_pow_eq_pow_val, hi]; rfl))

def rest {M : Type} [AddCommGroup M] (hM : ∀ m : M, l • m = 0) (μ : M →+ Additive Qbˣ) :
    M →+ ZMod l :=
  (AddMonoidHom.ofInjective (chi_inj ζ hζ)).symm.toAddMonoidHom.comp
    (μ.codRestrict _ fun m => chi_range ζ hζ _ (by rw [← map_nsmul, hM, map_zero]))

theorem rest_inj {M : Type} [AddCommGroup M] (hM : ∀ m : M, l • m = 0) :
    Function.Injective (rest ζ hζ hM) := by
  intro μ ν h
  refine AddMonoidHom.ext fun m => ?_
  have h2 := congrArg (fun f : M →+ ZMod l => chi ζ hζ (f m)) h
  simpa [rest] using h2

include hζ in
theorem card_le {M : Type} [AddCommGroup M] [Finite M] (hM : ∀ m : M, l • m = 0) :
    Finite (M →+ Additive Qbˣ) ∧ Nat.card (M →+ Additive Qbˣ) ≤ Nat.card M := by
  have : Finite (M →+ ZMod l) := AbstractTraceModEll.finHom
  refine ⟨Finite.of_injective _ (rest_inj ζ hζ hM), ?_⟩
  rw [← AbstractTraceModEll.card_dual hM]
  exact Nat.card_le_card_of_injective _ (rest_inj ζ hζ hM)

end PolarisedDeformation.GreenbergWilesCohomology.GroupRingAuxiliaryCharacter
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.GroupRingAuxiliaryCharacter

variable {l : ℕ} [Fact l.Prime] (ζ : Qbˣ) (hζ : IsPrimitiveRoot ζ l)

include hζ in
theorem galPow (g : G) : ∃ n : ℕ, ∀ x : Qb, x ^ l = 1 → g x = x ^ n := by
  have hz := IsPrimitiveRoot.coe_units_iff.2 hζ
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  obtain ⟨n, -, hn⟩ := hz.eq_pow_of_pow_eq_one (ξ := g (ζ : Qb))
    (by rw [← map_pow, hz.pow_eq_one, map_one])
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨j, -, rfl⟩ := hz.eq_pow_of_pow_eq_one hx
  rw [map_pow, ← hn, ← pow_mul, ← pow_mul, mul_comm]

section
variable {k M M' : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']

def psi (lam : k →+ ZMod l) (B : M →ₗ[k] M' →ₗ[k] k) (m' : M') : M →+ Additive Qbˣ :=
  (chi ζ hζ).comp (lam.comp (B.flip m').toAddMonoidHom)

theorem psi_apply (lam : k →+ ZMod l) (B : M →ₗ[k] M' →ₗ[k] k) (m' : M') (m : M) :
    psi ζ hζ lam B m' m = chi ζ hζ (lam (B m m')) := rfl

theorem psi_inj (lam : k →+ ZMod l) (B : M →ₗ[k] M' →ₗ[k] k) (hlam : lam 1 ≠ 0)
    (hr : ∀ m', (∀ m, B m m' = 0) → m' = 0) : Function.Injective (psi ζ hζ lam B) := by
  intro x y h
  have h1 : ∀ m, lam (B m (x - y)) = 0 := by
    intro m
    have h0 := DFunLike.congr_fun h m
    rw [psi_apply, psi_apply] at h0
    rw [map_sub, map_sub, chi_inj ζ hζ h0, sub_self]
  have h2 : ∀ m, B m (x - y) = 0 := by
    intro m
    by_contra hne
    apply hlam
    have := h1 ((B m (x - y))⁻¹ • m)
    rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne] at this
  exact sub_eq_zero.1 (hr _ h2)
end

end PolarisedDeformation.GreenbergWilesCohomology.GroupRingAuxiliaryCharacter

namespace PolarisedDeformation.GreenbergWilesCohomology
open GroupRingAuxiliaryCharacter

theorem equivariantHomEqDualInvariants_holds : T.EquivariantHomEqDualInvariants := by
  intro l F k M M' _ _ _ _ _ a a' B T hS
  have := Fact.mk hS.prime
  have := hS.fin
  have := hS.fd
  have := hS.fd'
  have : Finite M := Module.finite_of_finite k
  have : Finite M' := Module.finite_of_finite k
  have hk : ∀ x : k, l • x = 0 := fun x => by rw [nsmul_eq_mul, hS.char, zero_mul]
  have hM : ∀ m : M, l • m = 0 := fun m => by
    rw [← Nat.cast_smul_eq_nsmul k, hS.char, zero_smul]
  have hM' : ∀ m : M', l • m = 0 := fun m => by
    rw [← Nat.cast_smul_eq_nsmul k, hS.char, zero_smul]
  obtain ⟨lam, hlam⟩ : ∃ lam : k →+ ZMod l, lam 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (AbstractTraceModEll.sep hk 1 h)
  have : NeZero (l : ℚ) := ⟨Nat.cast_ne_zero.2 hS.prime.ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  set ζ : Qbˣ := (hz.isUnit hS.prime.ne_zero).unit with hζd
  have hζ : IsPrimitiveRoot ζ l := IsPrimitiveRoot.coe_units_iff.1 (by simpa [ζ] using hz)
  have i1 := psi_inj ζ hζ lam B hlam hS.right
  have i2 := psi_inj ζ hζ lam B.flip hlam (fun m h => hS.left m (by simpa using h))
  obtain ⟨hfin, hc⟩ := card_le ζ hζ hM
  obtain ⟨hfin', hc'⟩ := card_le ζ hζ hM'
  have hb : Function.Bijective (psi ζ hζ lam B) := by
    have := hfin
    have := hfin'
    exact i1.bijective_of_nat_card_le (hc.trans ((Nat.card_le_card_of_injective _ i2).trans hc'))
  let e := Equiv.ofBijective _ hb
  refine ⟨e.symm, e.symm.injective, fun μ hμ => ?_⟩
  intro g hg
  obtain ⟨n, hn⟩ := galPow ζ hζ g
  have hm' : psi ζ hζ lam B (e.symm μ) = μ := e.apply_symm_apply μ
  have pw : ∀ m, ((Additive.toMul (μ m) : Qbˣ) : Qb) ^ l = 1 := fun m => by
    rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, ← map_nsmul, hM, map_zero]; rfl
  apply i1
  refine AddMonoidHom.ext fun m => ?_
  obtain ⟨m₀, rfl⟩ := (a g).surjective m
  rw [psi_apply, hS.tw g hg n hn, hm', ← nsmul_eq_mul, map_nsmul, map_nsmul, ← psi_apply, hm']
  apply Additive.toMul.injective
  apply Units.ext
  rw [hμ g hg m₀, hn _ (pw m₀), toMul_nsmul, Units.val_pow_eq_pow_val]

end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory IsDedekindDomain
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.GroupRingAuxiliaryCharacter

theorem inertia_fixes_root_of_dvd_ord₃ {k : Fld} [NumberField k] {P : Ideal Zb} [hP : P.IsMaximal] {r : ℕ}
    (hr : (r : Zb) ∉ P) (u : kˣ) (hd : (r : ℤ) ∣ ord (placeUnderMaximalIdeal₃ k P) u) {y : Qb}
    (hy : y ^ r = ((u : k) : Qb)) {g : G} (hg : g ∈ Gal k) (hI : g ∈ Ine P) : g y = y := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  set v := placeUnderMaximalIdeal₃ k P
  obtain ⟨j, hj⟩ := hd
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  set c : k := π ^ j with hcd
  have hc0 : c ≠ 0 := zpow_ne_zero _ hπ0
  have hu1 : v.valuation k (u : k) = WithZero.exp (-((r : ℤ) * j)) := by
    have h0 : v.valuation k (u : k) ≠ 0 := by simp
    rw [← hj]; simp [ord, WithZero.exp_log h0]
  have hc1 : v.valuation k (c ^ r) = WithZero.exp (r • j • (-1 : ℤ)) := by
    rw [map_pow, hcd, map_zpow₀, hπ, WithZero.exp_nsmul, WithZero.exp_zsmul]
  have hx : v.valuation k ((u : k) / c ^ r) = 1 := by
    rw [map_div₀, hu1, hc1, ← WithZero.exp_sub, ← WithZero.exp_zero]
    congr 1
    rw [smul_eq_mul, nsmul_eq_mul]; ring
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (K := k) _ hx.le
  have hdv : (d : 𝓞 k) ∉ v.asIdeal := d.2
  have hnv : n ∉ v.asIdeal := by
    rw [← v.valuation_eq_one_iff_notMem (K := k)]
    have h1 := (v.valuation_eq_one_iff_notMem (K := k)).2 hdv
    have h2 := congrArg (v.valuation k) hnd
    rw [map_mul, hx, one_mul] at h2
    change v.valuation k (algebraMap (𝓞 k) k n) = 1
    rw [← h2]; exact h1
  set D := algebraMap (𝓞 k) Zb d
  set N := algebraMap (𝓞 k) Zb n
  have hD : D ∉ P := hdv
  have hN : N ∉ P := hnv
  have hq : ((u : k) : Qb) / (c : Qb) ^ r * (D : Qb) = (N : Qb) := by
    have := congrArg (fun z : k => (z : Qb)) hnd
    push_cast at this
    exact this
  have hc0' : (c : Qb) ≠ 0 := by exact_mod_cast hc0
  have hY : ((D : Qb) * y / c) ^ r = ((D ^ (r - 1) * N : Zb) : Qb) := by
    have e0 : ((D ^ (r - 1) * N : Zb) : Qb) = (D : Qb) ^ (r - 1) * (N : Qb) := rfl
    rw [e0, ← hq]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    rw [div_pow, mul_pow, hy]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    field_simp
    ring
  have hint : IsIntegral ℤ ((D : Qb) * y / c) :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hr0) (hY ▸ (D ^ (r - 1) * N).2)
  let Y : Zb := ⟨_, hint⟩
  have hY' : Y ^ r = D ^ (r - 1) * N := NumberField.RingOfIntegers.ext hY
  have hgD : g • D = D := smul_alg hg _
  have hgN : g • N = N := smul_alg hg _
  have key : g • Y = Y := by
    refine kummer_eq hr (fun hYP => ?_) ?_ (hI Y)
    · have h1 := P.pow_mem_of_mem hYP r (Nat.pos_of_ne_zero hr0)
      rw [hY'] at h1
      rcases hP.isPrime.mem_or_mem h1 with h | h
      · exact hD (hP.isPrime.mem_of_pow_mem _ h)
      · exact hN h
    · rw [← smul_pow', hY', smul_mul', smul_pow', hgD, hgN]
  have key' : g ((D : Qb) * y / c) = (D : Qb) * y / c := congrArg (fun x : Zb => (x : Qb)) key
  have hD0 : (D : Qb) ≠ 0 := fun h => hD (by
    have : D = 0 := NumberField.RingOfIntegers.ext h
    rw [this]; exact P.zero_mem)
  have e1 : g (D : Qb) = D := congrArg (fun x : Zb => (x : Qb)) hgD
  rw [map_div₀, map_mul, e1, mem_Gal.1 hg c c.2] at key'
  field_simp at key'
  exact key'

end PolarisedDeformation.GreenbergWilesCohomology.GroupRingAuxiliaryCharacter
end
end
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.GroupRingAuxiliaryCharacter

variable {l : ℕ} [Fact l.Prime] (ζ : Qbˣ) (hζ : IsPrimitiveRoot ζ l)
variable {k M M' : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']

theorem psi_add (lam : k →+ ZMod l) (B : M →ₗ[k] M' →ₗ[k] k) (x y : M') :
    psi ζ hζ lam B (x + y) = psi ζ hζ lam B x + psi ζ hζ lam B y := by
  refine AddMonoidHom.ext fun m => ?_
  simp only [AddMonoidHom.add_apply, psi_apply, map_add]

theorem chi_pow (z : ZMod l) : ((Additive.toMul (chi ζ hζ z) : Qbˣ) : Qb) ^ l = 1 := by
  have h : l • chi ζ hζ z = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero]
  rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, h]; rfl

theorem B_zero (lam : k →+ ZMod l) (B : M →ₗ[k] M' →ₗ[k] k) (hlam : lam 1 ≠ 0) (x : M') (m : M)
    (h : ∀ t : k, psi ζ hζ lam B x (t • m) = 0) : B m x = 0 := by
  by_contra hne
  apply hlam
  have h0 := h (B m x)⁻¹
  rw [psi_apply, ← map_zero (chi ζ hζ)] at h0
  have h1 := chi_inj ζ hζ h0
  rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne] at h1

theorem exists_psi {F : Fld} {a : G → M ≃ₗ[k] M} {a' : G → M' ≃ₗ[k] M'} {B : M →ₗ[k] M' →ₗ[k] k}
    {T : Finset (Ideal Zb)} (hS : Setup l F k M M' a a' B T) :
    ∃ (ζ : Qbˣ) (hζ : IsPrimitiveRoot ζ l) (lam : k →+ ZMod l), lam 1 ≠ 0 ∧
      Function.Bijective (psi ζ hζ lam B) := by
  have := hS.fin
  have := hS.fd
  have := hS.fd'
  have : Finite M := Module.finite_of_finite k
  have : Finite M' := Module.finite_of_finite k
  have hk : ∀ x : k, l • x = 0 := fun x => by rw [nsmul_eq_mul, hS.char, zero_mul]
  have hM : ∀ m : M, l • m = 0 := fun m => by
    rw [← Nat.cast_smul_eq_nsmul k, hS.char, zero_smul]
  have hM' : ∀ m : M', l • m = 0 := fun m => by
    rw [← Nat.cast_smul_eq_nsmul k, hS.char, zero_smul]
  obtain ⟨lam, hlam⟩ : ∃ lam : k →+ ZMod l, lam 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (AbstractTraceModEll.sep hk 1 h)
  have : NeZero (l : ℚ) := ⟨Nat.cast_ne_zero.2 hS.prime.ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  set ζ : Qbˣ := (hz.isUnit hS.prime.ne_zero).unit with hζd
  have hζ : IsPrimitiveRoot ζ l := IsPrimitiveRoot.coe_units_iff.1 (by simpa [ζ] using hz)
  have i1 := psi_inj ζ hζ lam B hlam hS.right
  have i2 := psi_inj ζ hζ lam B.flip hlam (fun m h => hS.left m (by simpa using h))
  obtain ⟨hfin, hc⟩ := card_le ζ hζ hM
  obtain ⟨hfin', hc'⟩ := card_le ζ hζ hM'
  have := hfin
  have := hfin'
  exact ⟨ζ, hζ, lam, hlam,
    i1.bijective_of_nat_card_le (hc.trans ((Nat.card_le_card_of_injective _ i2).trans hc'))⟩

theorem psi_tw {F : Fld} {a : G → M ≃ₗ[k] M} {a' : G → M' ≃ₗ[k] M'} {B : M →ₗ[k] M' →ₗ[k] k}
    {T : Finset (Ideal Zb)} (hS : Setup l F k M M' a a' B T) (lam : k →+ ZMod l) {g : G}
    (hg : g ∈ Gal F) (x : M') (m : M) :
    ((Additive.toMul (psi ζ hζ lam B (a' g x) m) : Qbˣ) : Qb) =
      g ((Additive.toMul (psi ζ hζ lam B x ((a g)⁻¹ m)) : Qbˣ) : Qb) := by
  obtain ⟨n, hn⟩ := galPow ζ hζ g
  set m₀ := (a g)⁻¹ m
  have hm : m = a g m₀ := ((a g).apply_symm_apply m).symm
  rw [hm, psi_apply, hS.tw g hg n hn, ← nsmul_eq_mul, map_nsmul, map_nsmul, ← psi_apply,
    toMul_nsmul, Units.val_pow_eq_pow_val, psi_apply, hn _ (chi_pow ζ hζ _)]

end PolarisedDeformation.GreenbergWilesCohomology.GroupRingAuxiliaryCharacter
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.U
variable {Γ Γ₁ Γ₂ V : Type} [Group Γ] [Group Γ₁] [Group Γ₂] [AddCommGroup V] [Module (IntegralGroupRing₂ Γ) V]

structure Ext (σ : Γ →* Γ₁) (π : Γ₂ →* Γ₁) (ι : V → Γ₂) : Prop where
  surj : Function.Surjective π
  inj : Function.Injective ι
  add : ∀ v w, ι (v + w) = ι v * ι w
  ker : ∀ x, π x = 1 ↔ x ∈ Set.range ι
  conj : ∀ γ x, π x = σ γ → ∀ v, x * ι v * x⁻¹ = ι (o γ • v)
abbrev GroupFibreProduct (σ : Γ →* Γ₁) (π : Γ₂ →* Γ₁) : Type :=
  (σ.comp (MonoidHom.fst Γ Γ₂)).eqLocus (π.comp (MonoidHom.snd Γ Γ₂))
def pt (σ : Γ →* Γ₁) (π : Γ₂ →* Γ₁) : GroupFibreProduct σ π →* Γ := (MonoidHom.fst Γ Γ₂).comp (Subgroup.subtype _)
def rt (σ : Γ →* Γ₁) (π : Γ₂ →* Γ₁) (ι : V → Γ₂) (y : GroupFibreProduct σ π) : V := Function.invFun ι y.1.2
variable {σ : Γ →* Γ₁} {π : Γ₂ →* Γ₁} {ι : V → Γ₂}
def mkG (γ : Γ) (x : Γ₂) (h : π x = σ γ) : GroupFibreProduct σ π := ⟨(γ, x), h.symm⟩
theorem GroupFibreProduct.eq (y : GroupFibreProduct σ π) : π y.1.2 = σ (pt σ π y) := y.2.symm
namespace Ext
variable (e : Ext σ π ι)
include e
theorem zero : ι 0 = 1 := by simpa using e.add 0 0
theorem neg (v : V) : ι (-v) = (ι v)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← e.add, neg_add_cancel, e.zero]
theorem pi (v : V) : π (ι v) = σ 1 := by rw [map_one]; exact (e.ker _).2 ⟨v, rfl⟩
theorem apply_rt_eq_snd {y : GroupFibreProduct σ π} (h : pt σ π y = 1) : ι (rt σ π ι y) = y.1.2 :=
  Function.invFun_eq ((e.ker _).1 (by rw [y.eq, h, map_one]))
theorem rt_mkG_one (v : V) : rt σ π ι (mkG 1 (ι v) (e.pi v)) = v := Function.leftInverse_invFun e.inj v
theorem pt_surj : Function.Surjective (pt σ π) := fun γ =>
  let ⟨x, hx⟩ := e.surj (σ γ); ⟨mkG γ x hx, rfl⟩
theorem eqv : Eqv (pt σ π) ⊤ (rt σ π ι) := by
  refine ⟨fun n _ n' _ h h' => e.inj ?_, fun g _ n _ h => e.inj ?_⟩
  · rw [e.add, e.apply_rt_eq_snd h, e.apply_rt_eq_snd h', e.apply_rt_eq_snd (by rw [map_mul, h, h', mul_one])]; rfl
  · rw [← e.conj _ _ g.eq, e.apply_rt_eq_snd h, e.apply_rt_eq_snd (by simp [h])]; rfl
theorem invol {l : ℕ} (hl : Odd l) (hV : ∀ v : V, l • v = 0) (γ : Γ) (h : γ * γ = 1) :
    ∃ y : GroupFibreProduct σ π, pt σ π y = γ ∧ y * y = 1 := by
  obtain ⟨x, hx⟩ := e.surj (σ γ)
  obtain ⟨w, hw⟩ := (e.ker (x * x)).1 (by rw [map_mul, hx, ← map_mul, h, map_one])
  obtain ⟨m, rfl⟩ := hl
  have h1 : o γ • w = w := e.inj (by rw [← e.conj _ _ hx, hw]; group)
  refine ⟨mkG γ (ι (m • w) * x) (by rw [map_mul, e.pi, hx, map_one, one_mul]), rfl,
    Subtype.ext (Prod.ext h ?_)⟩
  change ι (m • w) * x * (ι (m • w) * x) = 1
  rw [show ι (m • w) * x * (ι (m • w) * x) = ι (m • w) * (x * ι (m • w) * x⁻¹) * (x * x) by group,
    e.conj _ _ hx, ← hw, ← e.add, ← e.add, smul_comm, h1, ← e.zero, ← hV w]
  congr 1; module
variable {R T : Type} [Fintype R] [Fintype T] {c : R → GroupFibreProduct σ π}
theorem bd_ι (v : V) (y : GroupFibreProduct σ π) : bd (pt σ π) (rt σ π ι) c T (mkG 1 (ι v) (e.pi v) * y) =
    bX (pt σ π) (rt σ π ι) c T v + bd (pt σ π) (rt σ π ι) c T y := by
  rw [bd_mul, bd_ker _ rfl, e.rt_mkG_one]
  exact congrArg _ (o_one_smul _)
theorem split {y y' : GroupFibreProduct σ π} (h : pt σ π y = pt σ π y') : ∃ v, y = mkG 1 (ι v) (e.pi v) * y' := by
  have : pt σ π (y * y'⁻¹) = 1 := by simp [h]
  refine ⟨rt σ π ι (y * y'⁻¹), Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact h.trans (one_mul _).symm
  · change _ = ι _ * y'.1.2
    rw [e.apply_rt_eq_snd this]; simp
end Ext

section
variable {H : Type} [Group H] [Fintype Γ] {l : ℕ} {p : H →* Γ} {X J Kx Y T R : Type} [AddCommGroup X]
  [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx] [MulAction Γ Y]
  [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntegralGroupRing₂ Γ] X} {κ : Kx →ₗ[IntegralGroupRing₂ Γ] J} {pr : Y → J →+ J}
  {U : Submodule (IntegralGroupRing₂ Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}
theorem ex_f (hF : Form l p r Φ κ pr U D y ρ c) (t : T → H → V) (ht : ∀ i, Eqv p (D i) (t i))
    (h0 : ∀ i, ∀ n ∈ D i, p n = 1 → ρ i n = 0 → t i n = 0) :
    ∃ f : J →ₗ[IntegralGroupRing₂ Γ] V, (∀ i, ∀ n ∈ D i, p n = 1 → f (ρ i n) = t i n) ∧
      ∀ a, (∀ i (γ : Γ), pr (γ • y i) a = 0) → f a = 0 := by
  have wd : ∀ i, ∀ n ∈ D i, ∀ n' ∈ D i, p n = 1 → p n' = 1 → ρ i n = ρ i n' → t i n = t i n' := by
    intro i n hn n' hn' e e' h
    have m := mul_mem hn (inv_mem hn')
    have e2 : p (n * n'⁻¹) = 1 := by simp [e, e']
    have a := (hF.ρ_eqv i).1 _ m _ hn' e2 e'
    have b := (ht i).1 _ m _ hn' e2 e'
    rw [inv_mul_cancel_right] at a b
    rw [b, h0 i _ m e2 (by simpa [h] using a.symm), zero_add]
  choose N hN using fun i a => (hF.ρ_range i (pr (y i) a)).1 (hF.pr_idem _ a)
  let f₀ : T → J →+ V := fun i => AddMonoidHom.mk' (fun a => t i (N i a)) fun a b => by
    rw [← (ht i).1 _ (hN i a).1 _ (hN i b).1 (hN i a).2.1 (hN i b).2.1]
    refine wd i _ (hN i _).1 _ (mul_mem (hN i a).1 (hN i b).1) (hN i _).2.1 (by simp [(hN i _).2.1]) ?_
    rw [(hF.ρ_eqv i).1 _ (hN i a).1 _ (hN i b).1 (hN i a).2.1 (hN i b).2.1, (hN i _).2.2, (hN i _).2.2,
      (hN i _).2.2, map_add]
  have s0 : ∀ i, ∀ n ∈ D i, ∀ a, p n = 1 → ρ i n = pr (y i) a → f₀ i a = t i n := fun i n hn a e h =>
    wd i _ (hN i a).1 _ hn (hN i a).2.1 e ((hN i a).2.2.trans h.symm)
  have z0 : ∀ i a, pr (y i) a = 0 → f₀ i a = 0 := fun i a h =>
    h0 i _ (hN i a).1 (hN i a).2.1 ((hN i a).2.2.trans h)
  have eq0 : ∀ i (δ : Γ) a, δ • y i = y i → f₀ i (o δ • a) = o δ • f₀ i a := by
    intro i δ a h
    obtain ⟨g, hg, rfl⟩ : δ ∈ (D i).map p := hF.stab i ▸ h
    rw [s0 i (g * N i a * g⁻¹) (mul_mem (mul_mem hg (hN i a).1) (inv_mem hg)) _ (by simp [(hN i a).2.1])
      (by rw [(hF.ρ_eqv i).2 g hg _ (hN i a).1 (hN i a).2.1, (hN i a).2.2, hF.projectionSmul₂, h])]
    exact (ht i).2 g hg _ (hN i a).1 (hN i a).2.1
  let F : T × Γ → J → V := fun s a => o s.2 • f₀ s.1 (o s.2⁻¹ • a)
  have ind : ∀ s s' : T × Γ, s.2 • y s.1 = s'.2 • y s'.1 → F s = F s' := by
    rintro ⟨i, γ⟩ ⟨i', γ'⟩ h
    have h' : (γ'⁻¹ * γ) • y i = y i' := by rw [mul_smul, h, inv_smul_smul]
    obtain rfl := hF.y_inj _ _ _ h'
    funext a
    have := eq0 i _ (o γ⁻¹ • a) h'
    simp only [F]
    rw [o_smul_smul, mul_inv_cancel_right] at this
    rw [this, o_smul_smul, mul_inv_cancel_left]
  let pl : T × Γ → Y := fun s => s.2 • y s.1
  let O : Finset Y := Finset.univ.image pl
  let Fw : Y → J → V := fun w => if h : ∃ s, pl s = w then F h.choose else 0
  have hFw : ∀ s, Fw (pl s) = F s := fun s => by
    have h : ∃ s', pl s' = pl s := ⟨s, rfl⟩
    simp only [Fw, dif_pos h]; exact ind _ _ h.choose_spec
  have memO : ∀ w, w ∈ O ↔ ∃ s, pl s = w := fun w => by simp [O]
  have Fz : ∀ s a, pr (pl s) a = 0 → F s a = 0 := fun s a h => by
    simp only [F]
    rw [z0 _ _ (by rw [← inv_smul_smul s.2 (y s.1), ← hF.projectionSmul₂, h, smul_zero]), smul_zero]
  refine ⟨mkLin (AddMonoidHom.mk' (fun a => ∑ w ∈ O, Fw w a) fun a b => ?_) fun g a => ?_, ?_, ?_⟩
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨s, rfl⟩ := (memO w).1 hw
    simp only [hFw, F, smul_add, map_add]
  · change ∑ w ∈ O, Fw w (o g • a) = o g • ∑ w ∈ O, Fw w a
    rw [Finset.smul_sum]
    symm
    refine Finset.sum_bijective (g • ·) (MulAction.bijective g) (fun w => ?_) fun w hw => ?_
    · rw [memO, memO]
      exact ⟨fun ⟨s, h⟩ => ⟨(s.1, g * s.2), by rw [← h]; exact mul_smul _ _ _⟩,
        fun ⟨s, h⟩ => ⟨(s.1, g⁻¹ * s.2), by simp only [pl] at h ⊢; rw [mul_smul, h, inv_smul_smul]⟩⟩
    · obtain ⟨s, rfl⟩ := (memO w).1 hw
      rw [show g • pl s = pl (s.1, g * s.2) from (mul_smul _ _ _).symm, hFw, hFw]
      simp only [F, o_smul_smul, mul_inv_rev, inv_mul_cancel_right]
  · intro i n hn e
    change ∑ w ∈ O, Fw w (ρ i n) = _
    have hp : pr (y i) (ρ i n) = ρ i n := (hF.ρ_range i _).2 ⟨n, hn, e, rfl⟩
    have e1 : pl (i, 1) = y i := one_smul _ _
    rw [Finset.sum_eq_single_of_mem (pl (i, 1)) ((memO _).2 ⟨_, rfl⟩) fun w hw ne => ?_, hFw]
    · simp only [F, inv_one, o_one_smul]; exact s0 i n hn _ e hp.symm
    · obtain ⟨s, rfl⟩ := (memO w).1 hw
      rw [hFw]; exact Fz s _ (by rw [← hp]; exact hF.projectionOrthogonal₂ _ _ _ (e1 ▸ ne))
  · intro a h
    refine Finset.sum_eq_zero fun w hw => ?_
    obtain ⟨s, rfl⟩ := (memO w).1 hw
    rw [hFw]; exact Fz s a (h _ _)
end
end PolarisedDeformation.GreenbergWilesCohomology.U
end
end
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace ContinuousAuxiliaryCharacter

lemma van {K : Fld} (hK : FiniteDimensional ℚ K) (B : Finset ℕ) {A : Type} [AddCommGroup A]
    [Finite A] {NB : Fld}
    (hNB : ∀ Ω : Fld, FiniteDimensional ℚ Ω → K ≤ Ω → K.relfinrank Ω ≤ Nat.card A →
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal K ≤ Gal Ω) → Ω ≤ NB)
    (f : Gal K → A) (hf : ∀ g h, f (g * h) = f g + f h)
    (hN : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal K, (g : G) ∈ Gal N → f g = 0)
    (hI : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g : Gal K, (g : G) ∈ Ine P → f g = 0) :
    ∀ g : Gal K, (g : G) ∈ Gal NB → f g = 0 := by
  obtain ⟨N, fN, hN⟩ := hN
  let σ : G → Multiplicative A := fun g =>
    if h : g ∈ Gal K then Multiplicative.ofAdd (f ⟨g, h⟩) else 1
  have hσ : ∀ g : Gal K, σ g = Multiplicative.ofAdd (f g) := fun g => by simp [σ]
  have hom : IsHom (Gal K) σ := fun a ha b hb => by
    rw [hσ ⟨a * b, mul_mem ha hb⟩, hσ ⟨a, ha⟩, hσ ⟨b, hb⟩, ← ofAdd_add]
    exact congrArg _ (hf ⟨a, ha⟩ ⟨b, hb⟩)
  have fd : FiniteDimensional ℚ ((N ⊔ K : Fld)) := inferInstance
  obtain ⟨Ω, fΩ, hle, hr, hΩ⟩ := LarsenPink.gal_cut fd hom fun g hg => by
    rw [Gal_sup] at hg
    have hg := Subgroup.mem_inf.1 hg
    refine ⟨hg.2, ?_⟩
    rw [hσ ⟨g, hg.2⟩, hN ⟨g, hg.2⟩ hg.1]; rfl
  have hle' := hNB Ω fΩ hle (by rwa [Nat.card_congr (Multiplicative.toAdd (α := A))] at hr) fun P hP hB g hg => by
    refine (hΩ g hg.2).2 ?_
    rw [hσ ⟨g, hg.2⟩, hI P hP hB ⟨g, hg.2⟩ hg.1]; rfl
  intro g hg
  have h1 := (hΩ g g.2).1 (Gal_anti hle' hg)
  rw [hσ g] at h1
  exact h1

end ContinuousAuxiliaryCharacter

theorem finHom : T.FinHom := by
  intro K B A _ _ hK
  obtain ⟨NB, fNB, hNB⟩ := WeilDeligneTheory.hermite K B (Nat.card A) hK
  let M : Fld := NB ⊔ K
  have fM : FiniteDimensional ℚ M := inferInstance
  have hKM : K ≤ M := le_sup_right
  obtain ⟨hn, hn0⟩ := relfinrank_eq hKM
  let Q := Gal K ⧸ (Gal M).subgroupOf (Gal K)
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hn] at hn0; exact hn0)
  let Φ : (Gal K → A) → (Q → A) := fun f q => f q.out
  refine Set.Finite.of_finite_image (f := Φ) (Set.toFinite _) ?_
  rintro f₁ ⟨h₁, n₁, i₁⟩ f₂ ⟨h₂, n₂, i₂⟩ e
  have v₁ := ContinuousAuxiliaryCharacter.van hK B hNB f₁ h₁ n₁ i₁
  have v₂ := ContinuousAuxiliaryCharacter.van hK B hNB f₂ h₂ n₂ i₂
  funext g
  have hq : (QuotientGroup.mk g : Q).out⁻¹ * g ∈ (Gal M).subgroupOf (Gal K) :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have hq' : ((((QuotientGroup.mk g : Q).out⁻¹ * g : Gal K)) : G) ∈ Gal NB := by
    exact Gal_anti (le_sup_left : NB ≤ M) (Subgroup.mem_subgroupOf.1 hq)
  have e' := congrFun e (QuotientGroup.mk g)
  have k₁ := h₁ (QuotientGroup.mk g : Q).out ((QuotientGroup.mk g : Q).out⁻¹ * g)
  have k₂ := h₂ (QuotientGroup.mk g : Q).out ((QuotientGroup.mk g : Q).out⁻¹ * g)
  rw [mul_inv_cancel_left] at k₁ k₂
  rw [k₁, k₂, v₁ _ hq', v₂ _ hq']
  exact congrArg (· + 0) e'

end PolarisedDeformation.GreenbergWilesCohomology
end
end
