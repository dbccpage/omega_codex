import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.InertiaTimesSU2
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Additivity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.SteinbergGL2
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.ParameterProperties
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.InverseRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.UnconditionalFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

namespace LocalBijectionSurjective
open GeneralLinearForms.Cuspidal GeneralLinearForms.Cuspidal.UnitaryCharacterTheory BoundedParameterInverseRoots
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {n m m' : ℕ} [AdeleTopologyProperties K] {L : Place v} {R : Family} {par : Map v t}

theorem of_global {π : Irr v n} {γ} (h : π.Global γ) : IsWeaklyAutomorphic γ := by
  obtain ⟨φ, hφ, i, c, rfl⟩ := h
  have := π.irr
  obtain ⟨x, hx⟩ : ∃ x : π.V, x ≠ 0 := by
    by_contra! z
    exact bot_ne_top (α := Subrepresentation π.ρ) (Subrepresentation.toSubmodule_injective (Submodule.ext fun x => by simp [z x]))
  exact LocalInverseRoots.wa (Descent.unr K) (Y := ⟨1, fun _ => _, 0⟩) ⟨fun _ => rfl, (Proofs₂.LocalGammaNonvanishing.eig (c.cl x hx)).mono fun u h => ⟨fun _ => _, fun _ => FunctorialLifts₂.HasSatakeParameterAt.sat h, by simp⟩⟩

theorem exists_global {f : Form K} (h : Eigen f) : ∃ π : Irr v f.n, π.Global (FunctorialLifts₂.sat f) :=
  have C := (GodementJacquetLocalFactors.free K).1
  have ⟨φ, c⟩ := C.ne f h
  have ⟨V, _, π, c⟩ := C.ex f v φ c
  ⟨⟨⟨V, π, (C.adm f v V π _ c).1⟩, f.pos, c.irr⟩, f.φ, f.cusp, _, c, rfl⟩

theorem irreducible [Footing] (H : Setting t L R) (hpar : ByLimits L R par) {δ : CompletionLanglandsSubgroup t → ℂ} (i : Irred δ) : Reached par δ := by
  obtain ⟨μ, _⟩ := exists_haar (t := t)
  have r := s_rules H
  obtain ⟨d, hd⟩ := i.1
  obtain ⟨_, ⟨γ, w, rfl⟩, e⟩ := exists_integral_ne μ (S := {f | ∃ γ, IsWeaklyAutomorphic γ ∧ f = fun g : CompletionLanglandsSubgroup t => R t γ g}) (δ := δ)
    (by rintro _ ⟨γ, w, rfl⟩; exact (LocalInverseRoots.has w).elim fun Y h => (H.recAt.char p t Y γ h).continuous)
    ⟨_, (r.norm 0).1, funext fun g => by rw [(r.norm 0).2]; simp [nu_zero]⟩
    (by rintro _ ⟨γ, w, rfl⟩ _ ⟨γ', w', rfl⟩; exact ⟨_, (H.recAt.mul γ γ' w w').1, funext fun g => ((H.recAt.mul γ γ' w w').2 p t g g.2).symm⟩)
    (by rintro _ ⟨γ, w, rfl⟩; exact ⟨_, (r.bar γ w).1, funext fun g => ((r.bar γ w).2 g).symm⟩)
    (fun g z g1 => by
      by_cases e : g.1.1 = 1
      · obtain ⟨_, ⟨n, π, h, rfl⟩, u⟩ := s_steinberg H hpar g e g1
        obtain ⟨π', γ, a, -, b⟩ := hpar.dense H π h _ univ_mem
        exact ⟨_, ⟨γ, of_global a, hpar.global H a⟩, by rwa [b z, b deg_one]⟩
      · exact (zeta_separates H.recAt g e).elim fun γ h => ⟨_, ⟨γ, h.1, rfl⟩, h.2⟩)
    hd.continuous (by rw [hd.map_one]; exact_mod_cast Nat.pos_of_ne_zero fun z => ne_zero i (eq_zero_of_isChar (z ▸ hd)))
  obtain ⟨Y, h⟩ := LocalInverseRoots.has w
  choose π a using fun j => exists_global (v := v) (LocalInverseRoots.eigen h j)
  have b j := H.global_tempered (a j)
  simp only [r.sum Y γ _ h, Finset.sum_mul, fun j g => (congrFun (hpar.global H (a j)) g).symm] at e
  rw [integral_finsetSum _ fun j _ => by exact ((hpar.isChar (b j)).continuous.mul hd.continuous.star).continuousOn.integrableOn_compact isCompact_degreeZero] at e
  obtain ⟨j, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  obtain ⟨y, u⟩ := (s_roots H.place).clifford _ δ μ (hpar.eff (b j)) i e
  obtain ⟨σ, -, c, e'⟩ := hpar.exists_twist H (b j) y
  exact (s_sum H hpar _ σ c).2.2 δ i (by rwa [← e'] at u)
end LocalBijectionSurjective

theorem s_onto [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} (H : Setting t L R) {par : Map v t} (hpar : ByLimits L R par) : St_onto par := by
  intro φ h z
  obtain ⟨s, i, rfl⟩ := Cuspidal.UnitaryCharacterTheory.split h
  induction s using Multiset.induction_on with
  | empty => simp at z
  | cons δ s ih =>
    obtain ⟨m, τ, a, e⟩ := LocalBijectionSurjective.irreducible H hpar (i δ (by simp))
    have i' := fun ψ m => i ψ (Multiset.mem_cons_of_mem m)
    by_cases z' : s.sum = 0
    · exact ⟨m, τ, a, by simp [z', e]⟩
    obtain ⟨m', τ', b, e'⟩ := ih i' (Cuspidal.eff_sum fun ψ m => (i' ψ m).1) z'
    obtain ⟨⟨π, em⟩, k⟩ := (s_tempered H).2 _ m m' rfl τ τ' a b
    exact ⟨_, π, (k π em).1, by rw [Multiset.sum_cons, ← e, ← e']; exact (s_sum H hpar _ π (k π em).1).1 m m' rfl τ τ' em a b⟩

end GeneralLinearForms.LocalBijection
