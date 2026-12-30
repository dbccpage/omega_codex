import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.PrimeDegreeStep
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.IntermediateCuspidal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.StrongMultiplicityOne

set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InvariantCyclicDescent
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob qN)
open ArtinGalois.Fam
open ArtinGaloisProofs.CyclicTowerPrimeRefinement (IsIsobaricBaseChange isIsobaricBaseChange_trans one_le_r_of_isIsobaricBaseChange r_eq_of_isIsobaricBaseChange isIsobaricBaseChange_of_baseChange sat_unit)

variable {L L₁ K' : Fld} [NumberField L] [NumberField L₁] [NumberField K'] {n : ℕ}

def HasIso (L K' : Fld) [NumberField L] [NumberField K'] : Prop :=
  ∀ (n : ℕ) (φ : RamanujanSelberg.G L n → ℂ), 0 < n → IsAlmostSphericalCuspForm φ → ∃ S : RamanujanSelberg.RealIsobaricSum K', IsIsobaricBaseChange φ S

theorem hasIso_step (le : L ≤ L₁) (le₁ : L₁ ≤ K')
    (h1 : ∀ (n : ℕ) (φ : RamanujanSelberg.G L n → ℂ), 0 < n → IsAlmostSphericalCuspForm φ → ∃ S : RamanujanSelberg.RealIsobaricSum L₁, IsIsobaricBaseChange φ S) (h2 : HasIso L₁ K') :
    HasIso L K' := by
  intro n φ hn c
  obtain ⟨S, hS⟩ := h1 n φ hn c
  choose T hT using fun i => h2 _ (S.f i).φ (S.f i).pos ⟨(S.f i).cusp, hS.2.2.1 i⟩
  obtain ⟨U, hU, -⟩ := isIsobaricBaseChange_trans le le₁ hS T hT
  exact ⟨U, hU⟩

theorem mid [CanP] (hI : AutomorphicInputs) (le : L ≤ L₁) (le₁ : L₁ ≤ K')
    (h1 : ∀ (n : ℕ) (φ : RamanujanSelberg.G L n → ℂ), 0 < n → IsAlmostSphericalCuspForm φ → ∃ S : RamanujanSelberg.RealIsobaricSum L₁, IsIsobaricBaseChange φ S) (h2 : HasIso L₁ K')
    (hn : 0 < n) {φ : RamanujanSelberg.G L n → ℂ} {φ' : RamanujanSelberg.G K' n → ℂ} (c : IsAlmostSphericalCuspForm φ) (c' : IsAlmostSphericalCuspForm φ') (b : HasBaseChangeParameters φ φ') :
    ∃ θ : RamanujanSelberg.G L₁ n → ℂ, IsAlmostSphericalCuspForm θ ∧ HasBaseChangeParameters φ θ ∧ HasBaseChangeParameters θ φ' := by
  have hb : IsCuspidalBaseChange₃ φ φ' := baseChange_of_bb c c' b
  obtain ⟨S, hS⟩ := h1 n φ hn c
  choose T hT using fun i => h2 _ (S.f i).φ (S.f i).pos ⟨(S.f i).cusp, hS.2.2.1 i⟩
  obtain ⟨U, hU, hUr⟩ := isIsobaricBaseChange_trans le le₁ hS T hT
  have hU1 : U.r = 1 := r_eq_of_isIsobaricBaseChange hI.smo ArtinGalois.BEnd.strongMultiplicityOne_holds hI.llc (le.trans le₁) c hU (isIsobaricBaseChange_of_baseChange hn hb)
  have hr : S.r = 1 := by
    have hle : ∑ _i : Fin S.r, 1 ≤ ∑ i, (T i).r := Finset.sum_le_sum fun i _ => one_le_r_of_isIsobaricBaseChange (S.f i).pos (hT i)
    have := one_le_r_of_isIsobaricBaseChange hn hS
    simp at hle
    omega
  obtain ⟨r, g, x⟩ := S
  subst hr
  obtain ⟨hu, hrk, hsp, hae⟩ := hS
  obtain ⟨m, hm, ψ, hψ⟩ : ∃ (m : ℕ) (hm : m = (g 0).n) (ψ : RamanujanSelberg.G L₁ m → ℂ), HEq ψ (g 0).φ := ⟨_, rfl, _, HEq.rfl⟩
  obtain rfl : m = n := by simpa [RamanujanSelberg.RealIsobaricSum.rank, hm] using hrk
  subst hm
  obtain rfl := eq_of_heq hψ
  have cθ : IsAlmostSphericalCuspForm (g 0).φ := ⟨(g 0).cusp, hsp 0⟩
  have bθ : HasBaseChangeParameters φ (g 0).φ := by
    filter_upwards [hae, eventually_forall_liesOver le (eventually_satake_pr c)] with u h1 h2 v f ho
    obtain ⟨z, hz, ez⟩ := (sat_unit hu).1 (h1 v f _ ho (h2 v ho.1))
    simp at ez
    exact satakeParameter_eq cθ (ez ▸ hz 0)
  refine ⟨(g 0).φ, cθ, bθ, ?_⟩
  filter_upwards [b, eventually_forall_liesOver le₁ bθ] with w' h1 h2 u f ho
  obtain ⟨v, f₁, hv⟩ := exists_place_under_degree le u
  obtain ⟨P, hP, e1, e2⟩ := ho.1
  letI := ArtinGaloisProofs.F8B_loc.alg le
  have e : v = u.under (𝓞 L) := HeightOneSpectrum.ext (ArtinGaloisProofs.F8B_loc.under_of_liesOver le hv.1).symm
  have l2 : Lies P v := e ▸ ArtinGaloisProofs.F8_pol.under_lies le ⟨hP, e2⟩
  have hd : LiesOverWithResidueDegree w' v (f₁ * f) := ⟨⟨P, hP, e1, l2.2⟩, by rw [ho.2, hv.2, ← pow_mul]⟩
  rw [h1 v _ hd, h2 u ho.1 v f₁ hv, Multiset.map_map]
  simp only [Function.comp_def, pow_mul]

end ArtinGaloisProofs.InvariantCyclicDescent
