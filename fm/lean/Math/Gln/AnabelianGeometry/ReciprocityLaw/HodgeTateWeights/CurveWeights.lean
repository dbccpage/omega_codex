import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FormsDefs
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Embeddings
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GlobalStatements
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Composition

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
open NumberField Filter Topology Matrix DeRham

def ConstituentsAreHodgeTate : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (L : Type) [Field L] [NumberField L] (n d : ℕ) (t : AbelianCuspForms.Rep L ℓ n)
    (A : AbelianCuspForms.Pair L (PadicAlgCl ℓ)), AbelianCuspForms.Constituent A.A A.φ d t →
    ∀ e, ∃ h, HasWeights (dual t) e h ∧ ∀ a ∈ h, a = 0 ∨ a = 1

theorem constituentsAreHodgeTate_of
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ P : DeRhamRing ℓ, ConstituentsAreDeRham P) :
    ConstituentsAreHodgeTate :=
  fun ℓ _ L _ _ n d t A ht => ((h ℓ).choose_spec L n d t A ht).2

namespace CurveWeights
variable {L : Type} [Field L] {ℓ N n : ℕ} [Fact ℓ.Prime]

theorem eventually_apply_eq (x : AlgebraicClosure L) : ∀ᶠ σ : GaloisGroup L in 𝓝 1, σ x = x :=
  (Embedding.isLocallyConstant_apply x).eventually_eq 1

theorem eventually_of_restriction (e : AlgebraicClosure L →+* PadicAlgCl ℓ)
    {Q : LocalGroup ℓ → Prop} (h : ∀ᶠ g in 𝓝 1, Q g) :
    ∀ᶠ σ : GaloisGroup L in 𝓝 1, ∀ g : LocalGroup ℓ, (∀ x, e (σ x) = g (e x)) → Q g := by
  refine (isCompact_univ.eventually_forall_of_forall_eventually fun g _ => ?_).mono
    fun σ hσ g => hσ g trivial
  by_cases hg : ∀ x, e x = g (e x)
  · obtain rfl : 1 = g := Embedding.algEquiv_ext e hg
    exact (h.prod_inr_nhds 1).mono fun _ hz _ => hz
  · exact ((Embedding.isClosed_compatible e).isOpen_compl.eventually_mem (x := (1, g)) hg).mono
      fun _ hz hz' => (hz hz').elim

variable [NumberField L] {ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[ℓ]} {t : AbelianCuspForms.Rep L ℓ n}
  {e : AlgebraicClosure L →+* PadicAlgCl ℓ} {J : Matrix (Fin n) (Fin N) (PadicAlgCl ℓ)}

theorem vecMul_mem_hodgeTateForms (hJ : ∀ σ, J * matrixOver ρ (PadicAlgCl ℓ) σ = (t σ).val * J)
    {x : Fin n → ℂ_[ℓ]} {w : ℕ}
    (hx : ∀ᶠ g : LocalGroup ℓ in 𝓝 1, ∃ σ : GaloisGroup L, (∀ y, e (σ y) = g (e y)) ∧
      (dual t σ).map (algebraMap _ ℂ_[ℓ]) *ᵥ (act g ∘ x) =
        (algebraMap ℚ_[ℓ] ℂ_[ℓ] (cyclotomic g))⁻¹ ^ (w : ℤ) • x) :
    x ᵥ* J.map (algebraMap _ _) ∈ hodgeTateForms ρ ((algebraMap _ _).comp e) w := by
  have fixed : ∀ᶠ g : LocalGroup ℓ in 𝓝 1, ∀ i j, g (J i j) = J i j :=
    eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_apply_eq _
  refine Submodule.subset_span ((eventually_of_restriction e (fixed.and hx)).mono ?_)
  intro σ hσ σ' hc hι
  obtain ⟨g, hg⟩ := Embedding.exists_restriction_of_continuous hc
  have res (y) : e (σ y) = g (e y) :=
    UniformSpace.Completion.coe_injective _ ((hι y).symm.trans (hg _))
  obtain ⟨fixed, σ₁, res₁, hx⟩ := hσ g res
  obtain rfl : σ = σ₁ := AlgEquiv.ext fun y => e.injective ((res y).trans (res₁ y).symm)
  have hσ' : ⇑σ' = act g :=
    UniformSpace.Completion.ext hc (continuous_act g) fun y => by rw [hg, act_coe]
  have eigen : x ᵥ* (t σ).val.map (algebraMap _ _) =
      algebraMap ℚ_[ℓ] ℂ_[ℓ] (cyclotomic g) ^ w • (act g ∘ x) := by
    rw [← inv_smul_eq_iff₀ (by simp), ← smul_vecMul, ← inv_pow, ← zpow_natCast, ← hx, dual,
      transpose_map, mulVec_transpose, vecMul_vecMul, ← Matrix.map_mul, map_inv, Units.inv_mul]
    simp
  have tower : matrixOver ρ ℂ_[ℓ] σ = (matrixOver ρ (PadicAlgCl ℓ) σ).map (algebraMap _ _) := rfl
  rw [vecMul_vecMul, tower, ← Matrix.map_mul, hJ, Matrix.map_mul, ← vecMul_vecMul, eigen, smul_vecMul,
    hσ', Embedding.cyclotomicCharacter_eq e (σ := σ.toRingEquiv) (s := g.toRingEquiv) res]
  refine congrArg _ (funext fun j => ?_)
  simp [vecMul, dotProduct, ← PadicComplex.coe_eq, fixed]

theorem vecMul_mem_sup (hJ : ∀ σ, J * matrixOver ρ (PadicAlgCl ℓ) σ = (t σ).val * J)
    (ht : ∃ h, HasWeights (dual t) e h ∧ ∀ a ∈ h, a = 0 ∨ a = 1) (x : Fin n → ℂ_[ℓ]) :
    x ᵥ* J.map (algebraMap _ _) ∈ hodgeTateForms ρ ((algebraMap _ _).comp e) 0 ⊔
      hodgeTateForms ρ ((algebraMap _ _).comp e) 1 := by
  obtain ⟨_, ⟨b, a, rfl, hb⟩, ha⟩ := ht
  rw [← b.sum_repr x, sum_vecMul]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_vecMul]
  refine Submodule.smul_mem _ _ ?_
  have mem (w : ℕ) (hw : a i = w) := vecMul_mem_hodgeTateForms (e := e) (x := b i) (w := w) hJ
    (hb.mono fun g ⟨σ, res, h⟩ => ⟨σ, res, hw ▸ h i⟩)
  rcases ha _ (Multiset.mem_map_of_mem a (Finset.mem_univ i)) with h | h
  exacts [Submodule.mem_sup_left (mem 0 h), Submodule.mem_sup_right (mem 1 h)]

theorem sup_eq_top_of_isSum (weights : ConstituentsAreHodgeTate) {r : ℕ}
    {A : Fin r → AbelianCuspForms.Pair L (PadicAlgCl ℓ)} (h : AbelianCuspForms.IsSum (Galois.extend ρ) A)
    (ι : AlgebraicClosure L →+* ℂ_[ℓ]) : hodgeTateForms ρ ι 0 ⊔ hodgeTateForms ρ ι 1 = ⊤ := by
  obtain ⟨e, rfl⟩ := Embedding.exists_factorization ι
  obtain ⟨n, d, s, j, hs, hj⟩ := h
  let J i := LinearMap.toMatrix' (LinearMap.proj i ∘ₗ j.toLinearMap)
  let I (i : Fin r) := LinearMap.toMatrix'
    (j.symm.toLinearMap ∘ₗ LinearMap.single _ (fun i => Fin (n i) → PadicAlgCl ℓ) i)
  have hJ (i σ) : J i * matrixOver ρ (PadicAlgCl ℓ) σ = (s i σ).val * J i :=
    ext_iff_mulVec.2 fun x => by simpa [J, ← mulVec_mulVec] using hj σ x i
  have one : ∑ i, I i * J i = 1 := ext_iff_mulVec.2 fun x => by
    simp [I, J, sum_mulVec, ← mulVec_mulVec, ← map_sum, Finset.univ_sum_single]
  refine Submodule.eq_top_iff'.2 fun x => ?_
  rw [← vecMul_one x, ← map_one (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).mapMatrix, ← one, map_sum,
    vecMul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_mul, ← vecMul_vecMul]
  exact vecMul_mem_sup (hJ i) (weights ℓ L _ _ _ _ (hs i) e) _

end CurveWeights

theorem formsOfCurve_of (sum : HomologyIsSum) (weights : ConstituentsAreHodgeTate) :
    FormsOfCurve := by
  intro K _ _ X hX M ℓ _ Y V
  obtain ⟨M⟩ := (M.nonempty_of_isAlgebraic Y.L).elim (Y.nonempty_model hX)
  obtain ⟨r, A, hA⟩ :=
    sum Y.L ℓ V.N V.ρ ⟨M.C, M.θ, M.θ_algebraMap, Reduction.isHomology_of_model V M⟩
  exact CurveWeights.sup_eq_top_of_isSum weights hA

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
