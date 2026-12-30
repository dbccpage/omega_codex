import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.FixedVectors

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

variable {H V W V' W' : Type} [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] {ρ : Representation ℂ H V}

abbrev quotRep (S : Subrepresentation ρ) : Representation ℂ H (V ⧸ S.toSubmodule) := ρ.quotient S.toSubmodule fun g _ h => S.apply_mem_toSubmodule g h
theorem irreducible_sub {S : Subrepresentation ρ} (h : IsAtom S) : S.toRepresentation.IsIrreducible := by
  refine isIrreducible_iff_comb.2 ⟨Submodule.nontrivial_iff_ne_bot.2 fun c => h.1 (Subrepresentation.toSubmodule_injective c), fun x hx y => ?_⟩
  have : generated ρ {x.1} = S := (h.le_iff.1 (generated_le.2 fun _ (e : _ ∈ ({x.1} : Set V)) => e.out ▸ x.2)).resolve_left (sub_ne_bot.2 ⟨x, mem_generated (Set.mem_singleton _), fun c => hx (Subtype.ext c)⟩)
  obtain ⟨ν, e⟩ := mem_generated_singleton.1 (show y.1 ∈ (generated ρ {x.1}).toSubmodule by rw [this]; exact y.2)
  exact ⟨ν, Subtype.ext ((map_comb (ρ := S.toRepresentation) S.toSubmodule.subtype (fun _ _ => rfl) ν x).trans e)⟩
theorem irreducible_quot {S : Subrepresentation ρ} (h : IsCoatom S) : (quotRep S).IsIrreducible := by
  refine isIrreducible_iff.2 ⟨Submodule.Quotient.nontrivial_iff.2 fun c => h.1 (Subrepresentation.toSubmodule_injective c), fun T hT => ?_⟩
  obtain ⟨y, a, b⟩ := sub_ne_bot.1 hT
  obtain ⟨x, rfl⟩ := S.toSubmodule.mkQ_surjective y
  let T' : Subrepresentation ρ := ⟨T.toSubmodule.comap S.toSubmodule.mkQ, fun g _ h => T.apply_mem_toSubmodule g h⟩
  have : T' = ⊤ := h.2 T' (lt_of_le_not_ge (Submodule.le_comap_mkQ _ _) fun c => b ((Submodule.Quotient.mk_eq_zero _).2 (c a)))
  exact sub_eq_top.2 (S.toSubmodule.mkQ_surjective.forall.2 (sub_eq_top.1 this))
theorem exists_coatom [Nontrivial V] {s : Set V} (hs : s.Finite) (h : generated ρ s = ⊤) : ∃ S : Subrepresentation ρ, IsCoatom S := by
  have : Module.Finite (MonoidAlgebra ℂ H) ρ.asModule := ⟨Submodule.fg_def.2 ⟨s, hs, Submodule.eq_top_iff'.2 fun x =>
    (generated_le (S := .ofSubmodule' (Submodule.span (MonoidAlgebra ℂ H) (M := ρ.asModule) s))).2 (fun _ a => Submodule.subset_span (R := MonoidAlgebra ℂ H) (M := ρ.asModule) a) (sub_eq_top.1 h x)⟩⟩
  have := (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).isCoatomic_iff.2 inferInstance
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  exact ((eq_top_or_exists_le_coatom (⊥ : Subrepresentation ρ)).resolve_left ((sub_ne_bot (S := ⊤)).2 ⟨x, trivial, hx⟩).symm).imp fun _ a => a.1
theorem generated_self (s : Set V) : generated (generated ρ s).toRepresentation (Subtype.val ⁻¹' s) = ⊤ := sub_eq_top.2 fun ⟨x, hx⟩ => by
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨g, y, a, rfl⟩ := h; exact Submodule.subset_span ⟨g, ⟨y, mem_generated a⟩, a, rfl⟩
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | smul c _ _ a => exact Submodule.smul_mem _ c a
theorem density_of_schur (h : ρ.IsIrreducible) (hs : ∀ f : Module.End ℂ V, (∀ g x, f (ρ g x) = ρ g (f x)) → ∃ c : ℂ, ∀ x, f x = c • x) (f : Module.End ℂ V) (S : Finset V) :
    ∃ ν, ∀ x ∈ S, comb ρ ν x = f x := by
  let F : Module.End (Module.End (MonoidAlgebra ℂ H) ρ.asModule) ρ.asModule := ⟨⟨f, f.map_add⟩, fun φ x => by
    obtain ⟨c, hc⟩ := hs _ ((Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ).symm φ).isIntertwining
    exact (congrArg f (hc x)).trans ((f.map_smul c x).trans (hc (f x)).symm)⟩
  obtain ⟨r, hr⟩ := jacobson_density F S
  exact ⟨r.coeff, fun x hx => ((hr x hx).trans (LinearMap.congr_fun (MonoidAlgebra.lift_apply ρ r) x)).symm⟩
theorem exists_factor (f : V →ₗ[ℂ] W) (l : V →ₗ[ℂ] W') (h : ∀ x, f x = 0 → l x = 0) : ∃ l' : W →ₗ[ℂ] W', ∀ x, l' (f x) = l x := by
  obtain ⟨l', e⟩ := (((LinearMap.ker f).liftQ l h) ∘ₗ f.quotKerEquivRange.symm.toLinearMap).exists_extend
  exact ⟨l', fun x => (LinearMap.congr_fun e ⟨f x, x, rfl⟩).trans (congrArg _ (f.quotKerEquivRange_symm_apply_image x _))⟩

def contractRight (l : Module.Dual ℂ W) : V ⊗[ℂ] W →ₗ[ℂ] V := (TensorProduct.rid ℂ V).toLinearMap ∘ₗ l.lTensor V
def contractLeft (l : Module.Dual ℂ V) : V ⊗[ℂ] W →ₗ[ℂ] W := (TensorProduct.lid ℂ W).toLinearMap ∘ₗ l.rTensor W
@[simp] theorem contractRight_tmul (l : Module.Dual ℂ W) (x : V) (y : W) : contractRight l (x ⊗ₜ y) = l y • x := by simp [contractRight]
@[simp] theorem contractLeft_tmul (l : Module.Dual ℂ V) (x : V) (y : W) : contractLeft l (x ⊗ₜ y) = l x • y := by simp [contractLeft]
theorem contractRight_map (l : Module.Dual ℂ W') (f : V →ₗ[ℂ] V') (g : W →ₗ[ℂ] W') (y : V ⊗[ℂ] W) : contractRight l (TensorProduct.map f g y) = f (contractRight (l ∘ₗ g) y) := by
  induction y <;> simp_all
theorem contractLeft_map (l : Module.Dual ℂ V') (f : V →ₗ[ℂ] V') (g : W →ₗ[ℂ] W') (y : V ⊗[ℂ] W) : contractLeft l (TensorProduct.map f g y) = g (contractLeft (l ∘ₗ f) y) := by
  induction y <;> simp_all
theorem contract_comm (l : Module.Dual ℂ V) (l' : Module.Dual ℂ W) (y : V ⊗[ℂ] W) : l (contractRight l' y) = l' (contractLeft l y) := by induction y <;> simp_all [mul_comm]
theorem map_smulRight (l : Module.Dual ℂ V) (l' : Module.Dual ℂ W) (x : V') (x' : W') (y : V ⊗[ℂ] W) : TensorProduct.map (l.smulRight x) (l'.smulRight x') y = l (contractRight l' y) • x ⊗ₜ x' := by
  induction y <;> simp_all [add_smul, TensorProduct.smul_tmul', smul_smul]
theorem exists_contractRight {y : V ⊗[ℂ] W} (h : y ≠ 0) : ∃ l : Module.Dual ℂ W, contractRight l y ≠ 0 := by
  let b := Module.Basis.ofVectorSpace ℂ W
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 ((TensorProduct.equivFinsuppOfBasisRight b).map_ne_zero_iff.2 h)
  have (y : V ⊗[ℂ] W) : contractRight (b.coord i) y = TensorProduct.equivFinsuppOfBasisRight b y i := by induction y <;> simp_all
  exact ⟨b.coord i, this y ▸ hi⟩
theorem exists_dual_tensor {y : V ⊗[ℂ] W} (h : y ≠ 0) : ∃ (l : Module.Dual ℂ V) (l' : Module.Dual ℂ W), l (contractRight l' y) = 1 :=
  have ⟨l', a⟩ := exists_contractRight h; have ⟨l, b⟩ := Module.Projective.exists_dual_eq_one ℂ a; ⟨l, l', b⟩
theorem exists_contractLeft {y : V ⊗[ℂ] W} (h : y ≠ 0) : ∃ l : Module.Dual ℂ V, contractLeft l y ≠ 0 :=
  have ⟨l, _, a⟩ := exists_dual_tensor h; ⟨l, fun c => by simp [contract_comm, c] at a⟩
theorem exists_tmul_ne {f : V ⊗[ℂ] W →ₗ[ℂ] V'} (h : f ≠ 0) : ∃ x y, f (x ⊗ₜ y) ≠ 0 := by_contra fun c => h (TensorProduct.ext' (by simpa using c))
theorem tmul_ne_zero {x : V} {y : W} (hx : x ≠ 0) (hy : y ≠ 0) : x ⊗ₜ[ℂ] y ≠ 0 := fun c =>
  have ⟨l, a⟩ := Module.Projective.exists_dual_eq_one ℂ hy; hx (by simpa [a] using congrArg (contractRight l) c)

end GeneralLinearForms.LocalBijection
