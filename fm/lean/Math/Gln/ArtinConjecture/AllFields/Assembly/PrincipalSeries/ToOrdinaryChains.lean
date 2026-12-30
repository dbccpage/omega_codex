import Gln.ArtinConjecture.AllFields.Assembly.Induction.CoefficientModules
import Gln.ArtinConjecture.AllFields.Assembly.PrincipalSeries.ModelComparison
import Gln.ArtinConjecture.AllFields.Chains.BarComparison
noncomputable section
open scoped Classical
namespace ArtinAllFields.Top
open Cx Ch
variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K)

theorem isConst_ord {S : Finset (Pl K)} (hS : wild p K ⊆ S) (δ : Fin N → (Af K)ˣ →* Rˣ) (W : Type) [AddCommGroup W] [Module R W] :
    Bar.IsConst (X.ord S δ Set.univ W) (((charsOf X δ).on S fun _ => ⊤).rep W).ρ
      (LinearMap.funLeft R W (PrincipalSeries₂.modelCoordinateChange X) ∘ₗ Submodule.subtype _) Vx.g where
  act_one := one_smul _
  act_mul := mul_smul
  fr_act _ _ := rfl
  lin _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  ρ_one f := funext fun a => congrArg f (by simp)
  ρ_mul _ _ f := funext fun a => congrArg f (by simp [mul_assoc])
  inj := (Function.Involutive.surjective (PrincipalSeries₂.adelic_swap_swap X)).injective_comp_right.comp Subtype.val_injective
  sub _ f := ⟨fun m => ⟨⟨_, PrincipalSeries₂.mem_ind hS m⟩, funext fun a => congrArg f (PrincipalSeries₂.adelic_swap_swap X a)⟩, fun ⟨F, e⟩ => e ▸ PrincipalSeries₂.mem_ps hS F.2⟩
  null _ _ m := funext fun a => m a fun _ _ => .inr (.inr trivial)
  eqv γ F := funext fun a => congrArg F.1 (by rw [PrincipalSeries₂.swap_mul_eq_nat_mul_swap, map_inv, Side.emb, MonoidHom.comp_apply, PrincipalSeries₂.nat_nat]; rfl)

theorem exists_bridge {S : Finset (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ} (hδ : IsChar p (S : Set (Pl K)) δ) :
    ∃ a : MvPolynomial (Pl K × Fin N) R →ₐ[R] Module.End R (X.ord S δ Set.univ R).Ch,
      (∀ v ∉ S, ∀ i : Fin N, a (.X (v, i)) = Sys.map _ _ id (heckeT v (i + 1))) ∧
      ∀ T (k : ℕ), Null (((charsOf X δ).on S fun _ => ⊤).op R T) k →
        ∃ h : Module.End R (X.ord S δ Set.univ R).Ch, Deg 1 h ∧ ∀ x ∈ DifferentialGrading.X (k : ℤ), a T x = d (h x) + h (d x) := by
  have h := isConst_ord X hδ.lev.wild δ R
  obtain ⟨a, e⟩ : ∃ a : _ →ₐ[R] _, ((charsOf X δ).on S fun _ => ⊤).op R = a := ⟨_, Chr.op_eq _ R⟩
  refine ⟨h.act.comp a, fun v hv i => h.act_eq fun F => ?_, fun T k n => h.exists_null default (φ := a T) (e ▸ n)⟩
  have k := Chr.op_X ((charsOf X δ).on S fun _ => ⊤) R hv i F
  rw [e] at k
  exact (congrArg (LinearMap.funLeft R R (PrincipalSeries₂.modelCoordinateChange X)) k).trans (PrincipalSeries₂.hecke_swap hδ.lev.wild F.2 hv i)
end ArtinAllFields.Top
