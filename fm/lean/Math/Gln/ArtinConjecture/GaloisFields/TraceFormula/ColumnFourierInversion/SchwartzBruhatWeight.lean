import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnFourierInversion.ChangeOfVariables
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5x_four
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF SymplecticTransfer LocalHarmonicAnalysis.WeilRepresentationPresentation AdelicSymplecticBasics

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QS G)

def h0 {r : ℕ} (η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ) (M₁ A₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (ζ₁ ζ₂ : Fin r → Q.x.K) (p : (Fin r → Q.x.K) × (Fin r → Q.x.K)) : ℂ :=
  η (p.1 ᵥ* M₁, p.2 ᵥ* A₂) * (Q.D.ψ (-(p.1 ⬝ᵥ ζ₁) + p.2 ⬝ᵥ ζ₂) : ℂ)

def g0 {a b r : ℕ} (h : a + b = r) (η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ) (M₁ A₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (ζ₁ ζ₂ β : Fin r → Q.x.K) (q : (Fin a → Q.x.K) × ((Fin r → Q.x.K) × (Fin b → Q.x.K))) : ℂ :=
  h0 Q η M₁ A₂ ζ₁ ζ₂ (q.2.1, fun i => q.2.1 i + β i + 2 * Q.dv * spl Q h (q.1, q.2.2) i)

theorem spl_cont {a b r : ℕ} (h : a + b = r) : Continuous (spl Q h) := by
  refine continuous_pi fun i => ?_
  unfold spl
  by_cases hi : i.val < a
  · simp only [hi, dite_true]; exact (continuous_apply _).comp continuous_fst
  · simp only [hi, dite_false]; exact (continuous_apply _).comp continuous_snd

theorem h0_lc {c0 : ℤ} (hC : Cond (v := Q.w) Q.D.ψ c0) {r : ℕ} {η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ}
    (hη : IsLocallyConstant η) (M₁ A₂ : Matrix (Fin r) (Fin r) Q.x.K) (ζ₁ ζ₂ : Fin r → Q.x.K) :
    IsLocallyConstant (h0 Q η M₁ A₂ ζ₁ ζ₂) := by
  refine (hη.comp_continuous ?_).mul (hC.lc.comp_continuous ?_)
  · exact ((continuous_fst.matrix_vecMul continuous_const)).prodMk (continuous_snd.matrix_vecMul continuous_const)
  · exact (continuous_fst.dotProduct continuous_const).neg.add (continuous_snd.dotProduct continuous_const)

theorem h0_cs {r : ℕ} {η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ} (hη : HasCompactSupport η)
    (M₁ A₂ : GL (Fin r) Q.x.K) (ζ₁ ζ₂ : Fin r → Q.x.K) : HasCompactSupport (h0 Q η M₁.val A₂.val ζ₁ ζ₂) :=
  (hη.comp_homeomorph ((vecMulH M₁).prodCongr (vecMulH A₂))).mul_right

theorem g0_lc {c0 : ℤ} (hC : Cond (v := Q.w) Q.D.ψ c0) {a b r : ℕ} (h : a + b = r)
    {η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ} (hη : IsLocallyConstant η) (M₁ A₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (ζ₁ ζ₂ β : Fin r → Q.x.K) : IsLocallyConstant (g0 Q h η M₁ A₂ ζ₁ ζ₂ β) := by
  refine (h0_lc Q hC hη M₁ A₂ ζ₁ ζ₂).comp_continuous ?_
  have hs : Continuous (fun q : (Fin a → Q.x.K) × ((Fin r → Q.x.K) × (Fin b → Q.x.K)) => spl Q h (q.1, q.2.2)) :=
    (spl_cont Q h).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  refine (continuous_fst.comp continuous_snd).prodMk (continuous_pi fun i => ?_)
  exact (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).add continuous_const).add
    (continuous_const.mul ((continuous_apply i).comp hs))

theorem g0_cs {a b r : ℕ} (h : a + b = r) {η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ} (hη : HasCompactSupport η)
    (M₁ A₂ : GL (Fin r) Q.x.K) (ζ₁ ζ₂ β : Fin r → Q.x.K) : HasCompactSupport (g0 Q h η M₁.val A₂.val ζ₁ ζ₂ β) := by
  have t0 : (2 : Q.x.K) * Q.dv ≠ 0 := ArtinGaloisProofs.a5x_xs2.tw_ne Q
  have d0 : Q.dv ≠ 0 := by intro e; apply t0; rw [e, mul_zero]
  let u : (Fin r → Q.x.K) × (Fin r → Q.x.K) → Fin r → Q.x.K := fun p i => (2 * Q.dv)⁻¹ * (p.2 i - p.1 i - β i)
  let inv : (Fin r → Q.x.K) × (Fin r → Q.x.K) → (Fin a → Q.x.K) × ((Fin r → Q.x.K) × (Fin b → Q.x.K)) := fun p =>
    (fun i => u p ⟨i.val, by omega⟩, (p.1, fun i => u p ⟨a + i.val, by omega⟩))
  have hu : Continuous u := continuous_pi fun i => continuous_const.mul
    ((((continuous_apply i).comp continuous_snd).sub ((continuous_apply i).comp continuous_fst)).sub continuous_const)
  have hinv : Continuous inv := (continuous_pi fun i => (continuous_apply _).comp hu).prodMk
    (continuous_fst.prodMk (continuous_pi fun i => (continuous_apply _).comp hu))
  have hK := (h0_cs Q hη M₁ A₂ ζ₁ ζ₂).isCompact.image hinv
  refine HasCompactSupport.intro' hK hK.isClosed fun q hq => ?_
  by_contra ne
  refine hq ⟨_, subset_tsupport _ ne, ?_⟩
  obtain ⟨s, z, w⟩ := q
  have e : ∀ i, u (z, fun i => z i + β i + 2 * Q.dv * spl Q h (s, w) i) i = spl Q h (s, w) i := fun i => by
    simp only [u]; field_simp; ring
  simp only [inv, e]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · funext i; simp [spl, i.2]
  · funext i; simp [spl]

end ArtinGaloisProofs.a5x_four
