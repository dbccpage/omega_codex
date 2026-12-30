import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.OneDimensionalAlgebra
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace Ai
def Zs {x : Pt} (a : Cl x) : Multiset ℂ := Classical.epsilon fun Z : Multiset ℂ => supp a = Z.map fun z => ch (nu x z)
theorem supp_eq_map_Zs {x : Pt} {a : Cl x} (hZ : ∃ Z : Multiset ℂ, supp a = Z.map fun z => ch (nu x z)) :
    supp a = (Zs a).map fun z => ch (nu x z) := Classical.epsilon_spec hZ
theorem GP_ch_of_continuous {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {χ : Chr x} (k : Continuous χ) : IsGenericClass ψ (ch χ) := by
  haveI := LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems
  exact (generic_class_iff_generic (good_chr k)).2 (LocalCoefficients.PrincipalSeriesSegments.gen_seg G (LocalCoefficients.PrincipalSeriesSegments.seg_chr k Lc.RIso.refl))
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k')
def InductionLocalDatum (η : Hecke k) (d : ℕ) (b : CF k') (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k') : Multiset (Cl (ptV k v)) :=
  if SplitIn h v then
    if (b.f.loc w).Sph then (Zs (localComponentClass b.f w)).map fun z => ch (nu _ z)
    else if hx : ∃ e, IsSplitCompletionIso (incl h) v w e then {pull hx.choose.toRingHom (localComponentClass b.f w)} else 0
  else if (b.f.loc w).Sph then
    (Zs (localComponentClass b.f w)).bind fun z => (Finset.range d).val.map fun j => ch (nu _ z * lch η v ^ j)
  else 0
def Dat (η : Hecke k) (d : ℕ) (b : CF k') (v : AutomorphicTensorProduct.Pl k) : Multiset (Cl (ptV k v)) := ∑ w ∈ ov h v, InductionLocalDatum h η d b v w
end Ai
end BaseChangeAndInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace Ai
section typ
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
theorem simpleSupercuspidal_In_of_RIso {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {ρ ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} {l : ℂ} (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (h : t.In ρ l) :
    t.In ρ' l := by
  obtain ⟨E, hE⟩ := e
  obtain ⟨y, hy, hJ, hg⟩ := h
  refine ⟨E y, by simpa using hy, fun a ha => ?_, ?_⟩
  · rw [← hE, hJ a ha, map_smul]
  · rw [← hE, hg, map_smul]
theorem in_tw {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} {l : ℂ} (h : t.In ρ l) (z : ℂ) :
    t.In (ρ.tw z) ((‖t.g.val.det‖ : ℂ) ^ z * l) := by
  obtain ⟨y, hy, hJ, hg⟩ := h
  refine ⟨y, hy, fun a ha => ?_, ?_⟩
  · show (‖a.val.det‖ : ℂ) ^ z • ρ.π a y = _
    rw [SymplecticTransfer.norm_det_integralGLSubgroup (t.le ha), hJ a ha]; simp; rfl
  · show (‖t.g.val.det‖ : ℂ) ^ z • ρ.π t.g y = _
    rw [hg, smul_smul]; rfl
end typ
section pairs
variable {α : Type*} [DecidableEq α]
theorem pick_pairs (c : α → α) (hc : ∀ v, c (c v) = v) (X : Finset α) (hX : ∀ v ∈ X, c v ≠ v) :
    ∃ Y : Finset α, Y ⊆ X ∧ (∀ y ∈ Y, c y ∉ Y) ∧ ∀ v ∈ X, v ∈ Y ∨ c v ∈ Y := by
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert a X ha ih =>
    obtain ⟨Y, hYX, hY1, hY2⟩ := ih fun v hv => hX v (Finset.mem_insert_of_mem hv)
    by_cases hA : a ∈ Y ∨ c a ∈ Y
    · refine ⟨Y, hYX.trans (Finset.subset_insert _ _), hY1, fun v hv => ?_⟩
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hA
      · exact hY2 v hv
    · simp only [not_or] at hA
      refine ⟨insert a Y, Finset.insert_subset_insert _ hYX, fun y hy => ?_, fun v hv => ?_⟩
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · rw [Finset.mem_insert, not_or]; exact ⟨hX y (Finset.mem_insert_self _ _), hA.2⟩
        · rw [Finset.mem_insert, not_or]
          exact ⟨fun e => hA.2 (by rw [← e, hc]; exact hy), hY1 y hy⟩
      · rcases Finset.mem_insert.1 hv with rfl | hv
        · exact Or.inl (Finset.mem_insert_self _ _)
        · rcases hY2 v hv with h | h
          · exact Or.inl (Finset.mem_insert_of_mem h)
          · exact Or.inr (Finset.mem_insert_of_mem h)
end pairs
section lift
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : _} {σ : k' ≃+* k'} {η : Hecke k}
theorem type_mem_of_localComponentClass_twist {N : ℕ} {u : AutomorphicTensorProduct.Pl k} (t : SimpleTraceFormula.SimpleSupercuspidalType u N) {ρ₀ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) u)} (g₀ : ρ₀.Good) {l₀ : ℂ}
    (hin : t.In ρ₀ l₀) (τ : Cusp k (Fin N)) (z : ℂ) (hz : localComponentClass τ u = tw (nu _ z) (cl (x := ptV k u) ρ₀)) :
    ∃ l, t.In (τ.loc u) l := by
  have g1 : (ρ₀.tw z).Good := AutomorphicRepresentationsGL.Lc.good_tw (x := ptV k u) g₀ z
  have e : cl (x := ptV k u) (ρ₀.tw z) = localComponentClass τ u := by rw [hz]; exact (tw_nu (x := ptV k u) z ρ₀).symm
  exact ⟨_, simpleSupercuspidal_In_of_RIso (LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ g1 (LocalCoefficients.locF_holds k N τ u).1.1 e) (in_tw hin z)⟩
theorem lift_ex (i1 : I1c) (C : CycExt k k' d s σ η) (hd : d.Prime) [IsCMField k] {N : ℕ} (hN : Odd N) (hN0 : 0 < N)
    {u : AutomorphicTensorProduct.Pl k} (hu : SplitIn C.le u) (t : SimpleTraceFormula.SimpleSupercuspidalType u N) {ρ₀ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) u)} (g₀ : ρ₀.Good) {l₀ : ℂ}
    (hin : t.In ρ₀ l₀) (τ : Cusp k (Fin N)) (hτ : τ.Unitary) (z : ℂ)
    (hz : localComponentClass τ u = tw (nu _ z) (cl (x := ptV k u) ρ₀)) :
    ∃ T : Cusp k' (Fin N), T.Unitary ∧ WBC C.le {cf τ hN0} {cf T hN0} ∧ IsExactAtSplitPlaces C.le {cf τ hN0} {cf T hN0} := by
  obtain ⟨l, hl⟩ := type_mem_of_localComponentClass_twist t g₀ hin τ z hz
  exact i1 k k' d s σ η C hd inferInstance N hN0 τ u t l hN hτ hu hl
end lift
end Ai
end BaseChangeAndInduction
end
end
