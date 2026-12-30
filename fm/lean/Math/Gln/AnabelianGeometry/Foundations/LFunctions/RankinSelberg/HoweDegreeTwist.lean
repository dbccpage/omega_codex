import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.InverseTwist
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

section
variable (g0 : G0) {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
  (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ)
include g0 fr

theorem isDeg_dg {g : Fam ka K k} (hg : IsAdelicFamily g) : IsDeg g (dg g) :=
  epsilon_spec ((g0 ka K Om gen K0 om ψ k fr).1 g g hg hg).2.1.exists

theorem degree_eq_of_isDegree {g : Fam ka K k} (hg : IsAdelicFamily g) {d : ℤ} (hd : IsDeg g d) : dg g = d :=
  ((g0 ka K Om gen K0 om ψ k fr).1 g g hg hg).2.1.unique (isDeg_dg g0 fr hg) hd

theorem isFiniteOrderCuspForm_degree_twist {c : Om} (hc : ∃ M : ℕ, 1 ≤ M ∧ c ^ M = 1) {N : B.HDiv ka K} {φ : Fam ka K k → Om} (h : IsFiniteOrderCuspForm N φ) :
    IsFiniteOrderCuspForm N fun g => c ^ dg g * φ g :=
  isCuspForm_twist_degree h hc (g0 ka K Om gen K0 om ψ k fr).1 (g0 ka K Om gen K0 om ψ k fr).2.1

theorem itg_mul_zpow_dg (N : B.HDiv ka K) (φ φ' : Fam ka K k → Om) (c : Om) (d : ℤ) :
    DegreeClassIntegral N d (φ * fun g => c ^ dg g * φ' g) = c ^ d * DegreeClassIntegral N d (φ * φ') :=
  itg_eq_mul_itg_of_eq_mul_on_deg fun g hg hd => by simp only [Pi.mul_apply, degree_eq_of_isDegree g0 fr hg hd]; ring

theorem degree_mul_of_isDegree {g z : Fam ka K k} (hg : IsAdelicFamily g) (hz : IsAdelicFamily z) {e : ℤ} (dz : IsDeg z e) : dg (g * z) = dg g + e :=
  degree_eq_of_isDegree g0 fr (adelic_mul hg hz) (isDeg_mul_add₂ (isDeg_dg g0 fr hg) dz)
end

theorem howe_vector_unramified_twist {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ} {S : Finset (P ka K)} {m : ℕ}
    {φ : Fam ka K (k + 1) → Om} (h : HoweAt om ψ pi S m φ) (c : Om) : HoweAt om ψ pi S m fun g => c ^ dg g * φ g := by
  intro z hz g hg x hx
  have e : IsDeg (g * Pi.mulSingle z x) = IsDeg g := isDeg_mul_of_mem_Kx g fun V => by
    by_cases hV : V = z
    · subst hV; simpa using hx.1
    · rw [Pi.mulSingle_eq_of_ne hV]; exact one_mem _
  simp only [dg, e]
  rw [h z hz g hg x hx]
  ring
end PadicSections.G.FunctionFieldLanglands.B2
