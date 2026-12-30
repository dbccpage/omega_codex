import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.UnitEquation.ZetaHypotheses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.UnitEquation.Branches
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.UnitEquation.BlochKatoMultivector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.WedgeDagger
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))}

theorem Places.exists_root (hK : Ground B K) (hW : ∀ v, Big (P.F v) W) (sm : Small B W) {u : Bool → WeightSign B} (h : ∀ t, P.HasForms W z t (u t)) (t : Bool) :
    ∃ U, IsLevel K.toSubgroup U ∧ ∀ T, Wide (halfSystemType B t) K T → U ⊆ T → ∀ d (Δ : P.Form W T), P.IsDets d → P.IsStrictGaloisForm 1 Δ →
      ∃ (a b : ∀ v, P.G v) (N : ℕ) (F : P.Form W T), (∀ v, IsFar B (P.loc v (a v))) ∧ (∀ v, IsFar B (P.loc v (b v))) ∧ P.IsForm F ∧
        P.Values z t (u t) 1 d F (P.den W T a b ^ N) ∧ ∃ μ : Polynomial _, μ.Monic ∧ IsUnit (μ.coeff 0) ∧
          P.Van z t d ![F, fun g => P.den W T a b ^ N * Δ g] (μ.homogenize μ.natDegree) := by
  obtain ⟨fr, e, hf⟩ := P.exists_frame t hK
  obtain ⟨_, U, I, wide, H⟩ := BlochKatoMultivector.exists_imports hf hK hW sm (h t)
  obtain ⟨_, _, _, I'⟩ : ∃ (fr : Frame (halfSystemType B t).bar K) (u U : _), Mix.Imports W fr z u U := by
    obtain ⟨fr, e, hf⟩ := P.exists_frame (!t) hK
    obtain ⟨_, _, I, -⟩ := BlochKatoMultivector.exists_imports hf hK hW sm (h _)
    rw [typ_bar_eq_typ_not]; exact ⟨_, _, _, I⟩
  refine ⟨U, wide.level, fun T wT k d Δ hd hΔ => ?_⟩
  have hT := wT.level
  have := System.zpFinite hT
  choose a far using P.exists_far hK
  obtain ⟨N, -, hF⟩ := h t a a
  obtain ⟨F, form, val⟩ := hF 1 T isBranch_one wT (fun _ _ _ _ => rfl) d hd
  obtain ⟨δ, hδ, H⟩ := H T hT d hd
  have reg : P.den W T a a ∈ nonZeroDivisors _ := prod_mem fun v _ => by
    obtain ⟨χ, hχ⟩ := exists_crit t hK hT
    obtain ⟨f, hf⟩ := PointsOnArcs.descend hχ.toIsPt
    have r := fun c : W => (Iwasawa.isPrimitive_aeval (g := toCl _ T (P.loc v (a v))) (fun o => (far v).inf _ _ _ _ hχ (hf _ ▸ f.toMonoidHom.isOfFinOrder o))
      ((Polynomial.monic_X_sub_C c).map _).ne_zero).mem_nonZeroDivisors
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at r
    exact mul_mem (by simpa only [map_one] using r 1) (r _)
  obtain ⟨μ, mo, un, root⟩ := Mix.UnitEquationBranches.all_branches hT
    (Mix.UnitEquationBranches.unitEq I I' wide hT k hδ (hf.isForm_iff.2 form) (H F _ form val) (hf.isXi_iff.2 hΔ) (pow_mem reg N))
  obtain ⟨r, hr, gen⟩ := eventually_all.2 (BlochKatoMultivector.general P t W ((half B t).indicator 1) hK hT)
  refine ⟨a, a, N, F, far, far, form, val, μ, mo, un, r, hr, fun χ c cr hc n =>
    .trans (congrArg (MvPolynomial.eval₂ _ · _) ?_) (root _ χ _ cr.1 (BlochKatoMultivector.bk hf hK hd cr (fun v => gen χ cr.1 n v cr) hc))⟩
  have : ∀ F : P.Form W T, Gal.app (Mix.ev T W χ ∘ F) (P.glue c) = Mix.val (fr := fr) (fun g => F (g ∘ e)) χ (P.glue c ∘ e.symm) := fun F =>
    .symm ((WedgeDagger.app_reindex (Mix.ev T W χ ∘ F) e _).trans (by rw [Function.comp_assoc, e.symm_comp_self]; rfl))
  exact funext (Fin.forall_fin_two.2 ⟨this _, this _⟩)

end ArtinSoluble.L.CharacterCase
