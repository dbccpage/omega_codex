import Gln.AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.ArtinHasseSeries
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory.ClassSums
variable {Om : Type} [Field Om] {G : Type} [Group G] [Fintype G]
theorem rep (y : G → Om) (h : ∀ d (τ : G →* GL (Fin d) Om), ∑ g, y g * (τ g).val.trace = 0)
    (V : Type) [AddCommGroup V] [Module Om V] [FiniteDimensional Om V] (σ : G →* Module.End Om V) :
    ∑ g, y g * LinearMap.trace Om V (σ g) = 0 := by
  let b := Module.finBasis Om V
  have := h _ (((LinearMap.toMatrixAlgEquiv b).toMulEquiv.toMonoidHom.comp σ).toHomUnits)
  rw [← this]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [LinearMap.trace_eq_matrix_trace Om b]
  rfl
theorem nil [CharZero Om] [IsAlgClosed Om] (f : G → Om) (h : ∀ d (τ : G →* GL (Fin d) Om), ∑ g, f g * (τ g).val.trace = 0)
    (V : Type) [AddCommGroup V] [Module Om V] [FiniteDimensional Om V] (σ : G →* Module.End Om V)
    (hc : ∀ a, Commute (∑ g, f g • σ g) (σ a)) : IsNilpotent (∑ g, f g • σ g) := by
  set T := ∑ g, f g • σ g with hT
  have key : ∀ μ, T.HasEigenvalue μ → μ = 0 := by
    intro μ hμ
    have hs : ∀ g, T.eigenspace μ ≤ (T.eigenspace μ).comap (σ g) := fun g v hv => by
      rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff] at *
      rw [← Module.End.mul_apply, (hc g).eq, Module.End.mul_apply, hv, map_smul]
    have h1 := rep f h _ (Representation.subrepresentation σ _ hs)
    have h2 : ∑ g, f g • Representation.subrepresentation σ _ hs g = μ • LinearMap.id := by
      ext v
      have := Module.End.mem_eigenspace_iff.1 v.2
      simpa [hT, LinearMap.sum_apply] using this
    have h3 := congrArg (LinearMap.trace Om _) h2
    simp only [map_sum, map_smul, smul_eq_mul, h1, LinearMap.trace_id] at h3
    have h4 : Module.finrank Om (T.eigenspace μ) ≠ 0 := fun e => hμ (Submodule.finrank_eq_zero.1 e)
    exact (mul_eq_zero.1 h3.symm).resolve_right (Nat.cast_ne_zero.2 h4)
  have hs := (IsAlgClosed.splits T.charpoly).eq_prod_roots_of_monic T.charpoly_monic
  have hr : T.charpoly.roots = Multiset.replicate T.charpoly.roots.card 0 :=
    Multiset.eq_replicate_card.2 fun b hb => key b
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly T b).2 (isRoot_of_mem_roots hb))
  rw [hr] at hs
  refine ⟨T.charpoly.roots.card, ?_⟩
  have := T.aeval_self_charpoly
  rw [hs] at this
  simpa using this
def reg (Om G : Type) [Field Om] [Group G] : G →* Module.End Om (G → Om) where
  toFun g := LinearMap.funLeft Om Om (· * g)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]
theorem reg_tr (g : G) : LinearMap.trace Om _ (reg Om G g) = if g = 1 then (Fintype.card G : Om) else 0 := by
  rw [LinearMap.trace_eq_matrix_trace Om (Pi.basisFun Om G)]
  by_cases h : g = 1 <;> simp [Matrix.trace, reg, h]
theorem cls [CharZero Om] [IsAlgClosed Om] (f : G → Om) (h : ∀ d (τ : G →* GL (Fin d) Om), ∑ g, f g * (τ g).val.trace = 0)
    (hf : ∀ a g, f (a * g * a⁻¹) = f g) (a : G) : f a = 0 := by
  have hc : ∀ a, Commute (∑ g, f g • reg Om G g) (reg Om G a) := fun a => by
    show _ * _ = _ * _
    rw [Finset.sum_mul, Finset.mul_sum, ← (MulAut.conj a).toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul]
    simp [hf]
  have h1 := (LinearMap.isNilpotent_trace_of_isNilpotent ((hc a⁻¹).isNilpotent_mul_right (nil f h _ _ hc))).eq_zero
  rw [Finset.sum_mul, map_sum] at h1
  simp only [smul_mul_assoc, ← map_mul, map_smul, reg_tr, mul_inv_eq_one] at h1
  simpa using h1
theorem sums [CharZero Om] [IsAlgClosed Om] (y : G → Om) (h : ∀ d (τ : G →* GL (Fin d) Om), ∑ g, y g * (τ g).val.trace = 0)
    (c : ConjClasses G) : ∑ g with ConjClasses.mk g = c, y g = 0 := by
  let n : ConjClasses G → ℕ := fun c => (Finset.univ.filter fun g => ConjClasses.mk g = c).card
  have hn : ∀ c, (n c : Om) ≠ 0 := fun c => by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    exact Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨g, by simp⟩)
  let F : ConjClasses G → Om := fun c => (∑ g with ConjClasses.mk g = c, y g) / n c
  obtain ⟨a, rfl⟩ := ConjClasses.exists_rep c
  have := cls (fun g => F (ConjClasses.mk g)) (fun d τ => ?_) (fun a g => congrArg F ?_) a
  · exact (div_eq_zero_iff.1 this).resolve_right (hn _)
  · rw [← h d τ, ← Finset.sum_fiberwise _ ConjClasses.mk, ← Finset.sum_fiberwise _ ConjClasses.mk (fun g => y g * _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨a, rfl⟩ := ConjClasses.exists_rep c
    have e : ∀ g ∈ Finset.univ.filter fun g => ConjClasses.mk g = ConjClasses.mk a, (τ g).val.trace = (τ a).val.trace := by
      intro g hg
      obtain ⟨b, rfl⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (Finset.mem_filter.1 hg).2)
      rw [map_mul, Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul, ← map_mul]
      simp
    rw [Finset.sum_congr rfl (fun g hg => by rw [e g hg, (Finset.mem_filter.1 hg).2]),
      Finset.sum_congr rfl (fun g hg => show y g * _ = _ by rw [e g hg]), ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact mul_div_cancel₀ _ (hn _)
  · exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨a, rfl⟩).symm
end PadicSections.G.FunctionFieldLanglands.DworkTheory.ClassSums
