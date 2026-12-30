import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.UniformPolarisation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.Pullback
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.ConvexMinimiser

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Close Filter Topology NumberField MeasureTheory
open Grand (HasField Fld frank fdeg Arith thetaCode)
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (Pair IsGauss)
open GaussianFoundations (Lin World Flow)
open GaussianFoundations.Ideles (Place DegOne)

theorem exists_section {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] (V : Submodule ℝ (A × B)) {x} (m : x ∈ V) (ne : x.2 ≠ 0) :
    ∃ τ : B →ₗ[ℝ] A, τ x.2 = x.1 ∧ ∀ y ∈ V, (τ y.2, y.2) ∈ V := by
  let p := LinearMap.snd ℝ A B ∘ₗ V.subtype
  obtain ⟨r, inv⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  obtain ⟨⟨τ, eq⟩, l, one⟩ := And.intro (LinearMap.exists_extend (LinearMap.fst ℝ A B ∘ₗ V.subtype ∘ₗ r)) (Module.Projective.exists_dual_eq_one ℝ ne)
  have key (y) (m : y ∈ V) : (τ y.2, y.2) ∈ V := Set.mem_of_eq_of_mem (y := (r (p.rangeRestrict ⟨y, m⟩)).1)
    (Prod.ext (LinearMap.congr_fun eq (p.rangeRestrict ⟨y, m⟩)) (congrArg Subtype.val (LinearMap.congr_fun inv (p.rangeRestrict ⟨y, m⟩))).symm) (r _).2
  exact ⟨τ + l.smulRight (x.1 - τ x.2), by simp [one], fun y k => Set.mem_of_eq_of_mem (by ext <;> simp) (add_mem (key y k) (V.smul_mem (l y.2) (sub_mem m (key x m))))⟩

variable {L : Lin} [World L] [Arith L] {n N d : ℕ} [HasField n] [NeZero n] [NeZero N] [NeZero d] [IsPrincipalIdealRing (𝓞 (Fld n))]
  [IsGauss (Fld n)] {Z : Flow} {W : GaussianFoundations.Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : DegOne (Fld n) → flow Λ} {S : Finset (Place (Fld n))}
  {P Q : Type} [Divisors P] [Divisors Q] {pr : P → Pair n} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {h : Recurrence (Fld n)} {y : ℝ} {ψ : flow Λ → ℝ}

namespace TowerBands
variable (B : TowerBands Fr S pr)

@[simps C] abbrev pull {σ : Q → P} (pulls : Exact.Pulls σ) (unit : ∀ u ∈ units P, u ∘ σ ∈ units Q) : TowerBands Fr S (pr <| σ ·) :=
  ⟨B.C, fun j => (B.X j).pull pulls unit, B.legs, B.real, fun e => (B.lift e).mono fun _ => .imp fun _ k => ⟨k.1, k.2.1, fun t p => k.2.2 t (σ p)⟩⟩

structure IsProfile (y : ℝ) (ψ : flow Λ → ℝ) : Prop where
  level : ∃ (i : ℕ) (χ : _ → ℝ), Continuous χ ∧ HasCompactSupport χ ∧ ψ = χ ∘ (B.C i).q
  nonneg : 0 ≤ ψ
  total : ∫ z, ψ z = 1
  near (z) : ψ z ≠ 0 → |(flow Λ).pos z| ≤ y

def profiles (y : ℝ) : Products.Profiles := ⟨{ψ // B.IsProfile y ψ}, fun ψ _ p χ => 0 ≤ p ∧ ∑ i, p i = 1 ∧ ψ.1 = ∑ i, p i • (χ i).1, (·.1), (·.2.1)⟩

variable {B}

theorem IsProfile.compact (k : B.IsProfile y ψ) : Continuous ψ ∧ HasCompactSupport ψ := let ⟨i, _, c, s, e⟩ := k.level; e ▸ ⟨c.comp (B.C i).q.2, compact_comp (B.C i).onto s⟩

theorem exists_linear {J : Type} {K : FactorListData P n} {x : J → _} (mem : ∀ j, x j ∈ B.gives N d φ h K) {o} (ne : (x o).2 ≠ 0)
    (spans : ∀ {ψ}, B.IsProfile y ψ → ∃ c : J →₀ ℝ, ∀ g, h.Holds Fr g → (c.sum fun j a => a * ∫ z, (x j).2 z * g z) = ∫ z, ψ z * g z) :
    ∃ c : (flow Λ → ℝ) →ₗ[ℝ] J →₀ ℝ, c (x o).2 = .single o 1 ∧ ∀ {ψ}, B.IsProfile y ψ → ((c ψ).linearCombination ℝ (x · |>.1), ψ) ∈ B.gives N d φ h K ∧
      ∀ g, h.Holds Fr g → (∀ z, |(flow Λ).pos z| ≤ y → |g z| ≤ 1) → |(c ψ).sum fun j a => a * ∫ z, (x j).2 z * g z| ≤ 1 := by
  let V : Submodule ℝ ((J →₀ ℝ) × (flow Λ → ℝ)) :=
    { carrier := {v | (Continuous v.2 ∧ HasCompactSupport v.2) ∧ ∀ g, h.Holds Fr g → v.1.linearCombination ℝ (fun j => ∫ z, (x j).2 z * g z) = ∫ z, v.2 z * g z}
      zero_mem' := ⟨⟨continuous_const, .zero⟩, by simp⟩
      add_mem' a b := ⟨⟨a.1.1.add b.1.1, a.1.2.add b.1.2⟩, fun g s => by
        simpa [a.2 g s, b.2 g s, add_mul] using (integral_add ((a.1.1.mul s.1).integrable_of_hasCompactSupport (μ := volume) a.1.2.mul_right)
          ((b.1.1.mul s.1).integrable_of_hasCompactSupport b.1.2.mul_right)).symm⟩
      smul_mem' c _ a := ⟨⟨a.1.1.const_smul c, compact_smul a.1.2 c⟩, fun g s => by simp [a.2 g s, mul_assoc, integral_const_mul]⟩ }
  obtain ⟨c, first, all⟩ := exists_section V (x := (.single o 1, (x o).2)) ⟨(mem o).1, by simp⟩ ne
  refine ⟨c, first, fun {ψ} k => ?_⟩
  obtain ⟨a, e⟩ := spans k
  replace all := (all (a, ψ) ⟨k.compact, e⟩).2
  refine ⟨?_, fun g s le => (congrArg abs (all g s)).trans_le ((abs_moment_le k.compact.1 k.compact.2 k.near le).trans_eq (by simp [abs_of_nonneg (k.nonneg _), k.total]))⟩
  have := gives_congr (Submodule.sum_mem _ (t := (c ψ).support) fun j _ => Submodule.smul_mem _ (c ψ j) (mem j)) k.compact.1 k.compact.2 fun g s => .trans (by
    simp only [Prod.snd_sum, Finset.sum_apply, Finset.sum_mul, Finsupp.linearCombination_apply, smul_eq_mul, ← integral_const_mul, ← mul_assoc]
    exact integral_finsetSum _ fun j _ => (((mem j).1.1.const_mul _).mul s.1).integrable_of_hasCompactSupport (mem j).1.2.mul_left.mul_right) (all g s)
  rwa [Prod.fst_sum] at this

end TowerBands
end FormsAsCovers.Summit.Fibres
