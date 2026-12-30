import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.LinearCombination
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.ClassFunctionLemmas
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.Defs
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.InducedFunctions.ConjugatorSpan

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Filter Topology

theorem quotTop {G : Type} [Group G] : Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
  ⟨fun a b => Quotient.inductionOn₂' a b fun _ _ => QuotientGroup.eq.2 (Subgroup.mem_top _)⟩

theorem ncond_sub {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (k : ℕ) :
    HeckeConductorPlaces M (ch ^ k) ⊆ HeckeConductorPlaces M ch := by
  intro v hv
  simp only [HeckeConductorPlaces, Finset.mem_filter] at hv ⊢
  obtain ⟨hvM, x, hx, hne⟩ := hv
  refine ⟨hvM, x, hx, fun h => hne ?_⟩
  rw [MonoidHom.pow_apply, h, one_pow]

theorem classFunctionTraceLimitOfRoots_of (hFin : FunctionFieldDivisorFiniteness) : ClassFunctionTraceLimitOfRoots := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv M x0 ch hx0 hd hH hT e he hArt
  intro k N _ _ hNo hNi hNp φ hφc hφ1
  have hF : DivisorPlaceFiniteness ka K := hFin ka K hEnv.1
  have he0 : 0 < e := he
  have hSS := ncond_sub M ch (l ^ k)
  obtain ⟨n0, hn0⟩ := eventually_tS_eq_tS_of_excluded_places hF pi (HeckeConductorPlaces M ch) (HeckeConductorPlaces M (ch ^ (l ^ k))) hSS N hNp φ hφ1
    (ch ^ (l ^ k)) he0
  have hspan := span_holds (HE.GK K ⧸ N) (PadicAlgCl l) φ (fun a b => hφc a b)
  obtain ⟨nn, cf, gf, hsum⟩ := Submodule.mem_span_set'.1 hspan
  choose Cs hcyc dC ηs hη using fun i => (gf i).2
  have hφe : ∀ a, φ a = ∑ i, cf i * indFun (Cs i) (ηs i) a := by
    intro a
    rw [← hsum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, hη i]
  choose Bp Bm hB using fun i => hArt k N hNo hNi hNp (Cs i) (hcyc i) (ηs i)
  have hsub := quotTop (G := HE.GK K)
  let _ : Fintype (HE.GK K ⧸ (⊤ : Subgroup (HE.GK K))) := Fintype.ofSubsingleton 1
  obtain ⟨Bp0, Bm0, hB0⟩ := hArt k ⊤ (by simp) (fun _ _ _ _ => Subgroup.mem_top _)
    (IsPGroup.of_subsingleton l _) ⊤ inferInstance 1
  obtain ⟨-, -, -, hr0, hg0⟩ := hB0
  rw [Subgroup.index_top] at hr0
  have hsumi : ∑ i, cf i * ((Cs i).index : PadicAlgCl l) = 0 := by
    rw [← hφ1, hφe]
    exact Finset.sum_congr rfl fun i _ => by rw [indFun_one]
  have hlim := lcAlg padicLogLimitConverges_holds padicLogLimitAdditive_holds padicLogLimitRootOfUnity_holds l cf (fun i => (Cs i).index) Bp Bm
    (epC g K0 om ψ pi M (ch ^ (l ^ k))) e (fun i => (hB i).2.2.2.2) (fun i => (hB i).2.2.2.1)
    Bp0 Bm0 hg0 hr0 hsumi (cC g M (ch ^ (l ^ k))) (fun i => (hB i).2.2.1)
  refine hlim.congr' (Filter.eventually_atTop.2 ⟨n0, fun n hn => ?_⟩)
  have hm : 0 < e * l ^ n := Nat.mul_pos he0 (pow_pos (Fact.out : l.Prime).pos n)
  beta_reduce
  rw [hn0 n hn]
  have hfun : (fun t : HE.GK K => φ (QuotientGroup.mk t)) =
      fun t => ∑ i, cf i * indFun (Cs i) (ηs i) (QuotientGroup.mk t) := funext fun t => hφe _
  have hfs := tS_finset_sum_mul hF pi (HeckeConductorPlaces M (ch ^ (l ^ k))) Finset.univ cf
    (fun i t => indFun (Cs i) (ηs i) (QuotientGroup.mk t)) (ch ^ (l ^ k)) hm
  beta_reduce at hfs
  rw [hfun, hfs]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  convert ((hB i).1 _ hm).symm using 3
  congr

end FunctionFieldLFunctionRoots
end G
end PadicSections
