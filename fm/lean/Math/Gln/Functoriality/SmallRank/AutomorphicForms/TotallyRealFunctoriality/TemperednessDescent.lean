import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.BiquadraticEulerPolynomials
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.TemperednessDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open BaseChangeAndInduction.SplitPlaceTransport (residueDegree_eq_one_of_localIso)
section pull
variable {x y : Pt} {c : y.K ≃+* x.K}
theorem ex_pull (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) {a : Cl x} (ha : 0 < dm a) {t : ℝ} (h : Ex a t) : Ex (pull c.toRingHom a) t := fun u => by
  rw [cc_pull tp ha, rank_pull_class tp]
  have e := h (Units.map c.toRingHom.toMonoidHom u)
  have n : ‖((Units.map c.toRingHom.toMonoidHom u : x.Kˣ) : x.K)‖ = ‖(u : y.K)‖ := tp.nrm _
  rw [n] at e
  exact e
theorem str_pull (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) (p : Cl x × ℕ) :
    (str p).map (pull c.toRingHom) = str (pull c.toRingHom p.1, p.2) := by
  simp only [str, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun i _ => ?_
  rw [tw_pull, nu_pull tp]
end pull
section main
variable {F K : Fld} [NumberField F] [NumberField K]
theorem exists_supI_eq_bind_str_of_tempered (gl : BaseChangeAndInduction.Glob) (SA : GenericClassSegments) {A' : Isob K} {x : AutomorphicTensorProduct.Pl K} (hT : ∀ σ ∈ A', TensorProductLocalParameters.TpF σ x) :
    ∃ M : Multiset (Cl (ptV K x) × ℕ), (∀ p ∈ M, Cu p.1 ∧ Ex p.1 0) ∧ isobaricSupport A' x = M.bind str := by
  choose! M hM using hT
  refine ⟨A'.bind M, fun p hp => ?_, ?_⟩
  · obtain ⟨σ, hσ, m⟩ := Multiset.mem_bind.1 hp
    obtain ⟨-, -, g, d, gp, -⟩ := gl K _ σ.f x σ.2
    have s := (SA _ _ _ g (by rw [d]; exact σ.2) gp).2.1 _ (hM σ hσ).1
    exact ⟨s.2.1 p m, (hM σ hσ).2 p m⟩
  · rw [Multiset.bind_assoc]
    refine Multiset.bind_congr fun σ hσ => ?_
    obtain ⟨-, -, g, d, gp, -⟩ := gl K _ σ.f x σ.2
    exact ((SA _ _ _ g (by rw [d]; exact σ.2) gp).2.1 _ (hM σ hσ).1).1
theorem tempered_of_exactBaseChange (gl : BaseChangeAndInduction.Glob) (SA : GenericClassSegments) {h : F ≤ K} {v : AutomorphicTensorProduct.Pl F} {x : AutomorphicTensorProduct.Pl K} {e} (he : IsSplitCompletionIso (incl h) v x e)
    (π : CF F) {A' : Isob K} (hx : IsExactAtSplitPlaces h {π} A') (hT : ∀ σ ∈ A', TensorProductLocalParameters.TpF σ x) : TensorProductLocalParameters.TpF π v := by
  have tp := splE_incl he (residueDegree_eq_one_of_localIso he)
  obtain ⟨M, hM, hs⟩ := exists_supI_eq_bind_str_of_tempered gl SA hT
  have e1 := hx v x e he
  have s0 : isobaricSupport {π} v = supp (localComponentClass π.f v) := by simp [isobaricSupport]
  rw [s0, hs] at e1
  have e2 : supp (localComponentClass π.f v) = (M.bind str).map (pull e.toRingHom) := by
    rw [e1, Multiset.map_map]
    simp only [Function.comp_def, pull_symm']
    simp
  refine ⟨M.map fun p => (pull e.toRingHom p.1, p.2), ?_, ?_⟩
  · obtain ⟨-, -, g, d, gp, -⟩ := gl F _ π.f v π.2
    refine (SA _ _ _ g (by rw [d]; exact π.2) gp).2.2.1 _ (fun p m => ?_) ?_
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 m
      exact ⟨cuspidal_pull_class tp (hM q hq).1, 0, ex_pull tp (hM q hq).1.pos (hM q hq).2, by norm_num⟩
    · rw [e2, Multiset.map_bind, Multiset.bind_map]
      exact Multiset.bind_congr fun p _ => str_pull tp p
  · intro p m
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 m
    exact ex_pull tp (hM q hq).1.pos (hM q hq).2
theorem ex_up {h : F ≤ K} {v : AutomorphicTensorProduct.Pl F} {x : AutomorphicTensorProduct.Pl K} {e} (he : IsSplitCompletionIso (incl h) v x e)
    (π : CF F) {A' : Isob K} (hx : IsExactAtSplitPlaces h {π} A') (hs : ∀ c ∈ supp (localComponentClass π.f v), Ex c 0) (gl : BaseChangeAndInduction.Glob) (σ : CF K) (hσ : σ ∈ A') :
    ∀ c ∈ supp (localComponentClass σ.f x), Ex c 0 := fun c hc => by
  have tp := splE_incl he (residueDegree_eq_one_of_localIso he)
  have e1 := hx v x e he
  have m : c ∈ isobaricSupport A' x := Multiset.mem_bind.2 ⟨σ, hσ, hc⟩
  rw [e1] at m
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 m
  have s0 : isobaricSupport {π} v = supp (localComponentClass π.f v) := by simp [isobaricSupport]
  rw [s0] at hb
  obtain ⟨-, -, -, d, -⟩ := gl F _ π.f v π.2
  exact ex_pull tp.symm (LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (by rw [d]; exact π.2) b hb).pos (hs b hb)
theorem satake_norm_one_of_weakBaseChange (I : In) {h : F ≤ K} (π : CF F) {A' : Isob K} (W : WBC h {π} A') (T : ∀ᶠ v in cofinite, TensorProductLocalParameters.TpS π v) (σ : CF K)
    (hσ : σ ∈ A') : ∀ᶠ x in cofinite, TensorProductLocalParameters.TpS σ x := by
  filter_upwards [W, BaseChangeAndInduction.eventually_placeUnder (h := h) T, AutomorphicTensorProduct.sph_ev I A'] with x a b c
  refine ⟨fun τ hτ => ?_, fun α hα => ?_⟩
  · rw [Multiset.mem_singleton.1 hτ]; exact c σ hσ
  · have m : α ∈ satI A' x := by
      obtain ⟨τ, hτ, m⟩ := Multiset.mem_bind.1 hα
      rw [Multiset.mem_singleton.1 hτ] at m
      exact Multiset.mem_bind.2 ⟨σ, hσ, m⟩
    rw [a] at m
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 m
    rw [norm_pow, b.2 β hβ, one_pow]
end main
end TotallyRealFunctoriality.TemperednessDescent
