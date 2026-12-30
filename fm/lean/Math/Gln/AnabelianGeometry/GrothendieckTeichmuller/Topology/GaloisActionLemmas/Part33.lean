import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisActionLemmas.Part34

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem galoisTopologyImplication_holds : galoisTopologyImplication := by
  intro hL1 hR2 hRTC hDIS K _ _ ι σ τ t E hτ hT g hmon hsep
  obtain ⟨S0, hS0f, hS0⟩ := hDIS K g hmon hsep
  let U : Set K := S0 ∪ {0, 1}
  have hUf : U.Finite := hS0f.union (Set.toFinite _)
  have : Finite U := hUf.to_subtype
  let S : U ↪ K := Function.Embedding.subtype _
  have key : ∀ (κ : K →+* ℂ) (z : ℂ), z ∉ Set.range (cf κ S).1 →
      (g.map (eval₂RingHom κ z)).Separable := by
    intro κ z hz
    apply hS0 κ z
    rintro ⟨c, hc, rfl⟩
    exact hz ⟨⟨c, Or.inl hc⟩, rfl⟩
  refine ⟨U, inferInstance, S, ⟨⟨0, by simp [U]⟩, rfl⟩, ⟨⟨1, by simp [U]⟩, rfl⟩,
    fun z => key ι z.1 z.2, fun z => key σ z.1 z.2, ?_⟩
  intro u v r s x y x' y' hx1 hx2 hy1 hy2 hx1' hx2' hy1' hy2' pp hpp
  have hAf : (Set.range (cf ι S).1).Finite := Set.finite_range _
  have hAA : Set.range (cf σ S).1 = τ '' Set.range (cf ι S).1 := by
    show Set.range (σ ∘ S) = τ '' Set.range (ι ∘ S)
    rw [← Set.range_comp]
    congr 1
    funext i
    exact (hτ _).symm
  obtain ⟨tt, EL0, hEL⟩ := (hL1 τ).1 _ _ hAf hAA
  have hCj := ((hL1 τ).2.1 _ _ tt EL0 hEL).1
  have hsep' : ∀ (κ : K →+* ℂ) (z : ℂ), z ∉ Set.range (cf κ S).1 →
      ((g.map (mapRingHom κ)).map (evalRingHom z)).Separable := by
    intro κ z hz
    rw [← map_eval2RingHom_eq_map_map]
    exact key κ z hz
  let pι : C(PlaneCurveOverLine ι S g, Lf (Set.range (cf ι S).1)) :=
    ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩
  have hFι : IsFiniteCovering pι := hRTC (Set.range (cf ι S).1) (g.map (mapRingHom ι)) hAf (hmon.map _)
    (hsep' ι) pι (fun w => rfl)
  obtain ⟨Z, _, pZ, ψ, hC⟩ := hR2 (Lf (Set.range (cf ι S).1)) (PlaneCurveOverLine ι S g)
    (Lf (Set.range (cf σ S).1)) τ tt (LineFunctionAlgebra _) (LineFunctionAlgebra _) pι hCj hFι
  let fι : C(PlaneCurveOverLine ι S g, ℂ) := ⟨fun w => w.1.2, continuous_snd.comp continuous_subtype_val⟩
  have hfI : fι ∈ IntegralFunctions (LineFunctionAlgebra (Set.range (cf ι S).1)) pι :=
    mem_integralFunctions_of_monic _ (g.map (mapRingHom ι)) (hmon.map _) pι fι (fun w => w.2)
  obtain ⟨f', -, hf'⟩ := hC.tw.1 fι hfI
  have hσ : σ = (τ : ℂ →+* ℂ).comp ι := RingHom.ext fun c => (hτ c).symm
  have e1 : g.map (mapRingHom σ) = (g.map (mapRingHom ι)).map (mapRingHom (τ : ℂ →+* ℂ)) := by
    rw [hσ, Polynomial.map_map, Polynomial.mapRingHom_comp]
  have hq : ∀ zz : Z, (g.map (mapRingHom σ)).evalEval (pZ zz).1 (f' zz) = 0 := by
    intro zz
    obtain ⟨w, rfl⟩ := ψ.surjective zz
    have e2 : f' (ψ w) = τ w.1.2 := hf' w
    have e3 : (pZ (ψ w)).1 = τ w.1.1.1 := by rw [hC.projComm w]; exact hEL.2.1 _
    rw [e2, e3, e1]
    have k := Polynomial.map_mapRingHom_evalEval (τ : ℂ →+* ℂ) (g.map (mapRingHom ι))
      w.1.1.1 w.1.2
    simp only [RingEquiv.coe_toRingHom] at k
    rw [k, w.2, map_zero]
  let q : C(Z, PlaneCurveOverLine σ S g) := ⟨fun zz => ⟨(pZ zz, f' zz), hq zz⟩,
    (pZ.continuous.prodMk f'.continuous).subtype_mk _⟩
  have hqx : ∀ (w : PlaneCurveOverLine ι S g) (w' : PlaneCurveOverLine σ S g) (a b : K), w.1.1.1 = ι a → w.1.2 = ι b →
      w'.1.1.1 = σ a → w'.1.2 = σ b → q (ψ w) = w' := by
    intro w w' a b h1 h2 h3 h4
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      show (pZ (ψ w)).1 = w'.1.1.1
      rw [hC.projComm w, hEL.2.1, h3, ← hτ]
      exact congrArg τ h1
    · show f' (ψ w) = w'.1.2
      rw [hf' w, h4, ← hτ]
      exact congrArg τ h2
  have hγ : profinitePathMap pι pp ∈ P (pι x) (pι y) := P.map pι hpp
  obtain ⟨π, hπ, hπe⟩ := (hEL.2.2 (pι x) (pι y) (profinitePathMap pι pp) hγ).2 (PlaneCurveOverLine ι S g) Z pι pZ ψ hC x y
    rfl rfl ⟨pp, hpp, rfl⟩
  refine ⟨profinitePathMap q π, ?_, ?_⟩
  · have hm := P.map q hπ
    rwa [hqx x x' u r hx1 hx2 hx1' hx2', hqx y y' v s hy1 hy2 hy1' hy2'] at hm
  · let hh : Option U → ℂ[X] := fun o => o.elim X (fun i => C (ι (S i)))
    have hRep : Rep (inc (cf ι S)) (fun z j => (hh j).eval z.1) := fun z =>
      ⟨lineToConf (cf ι S) z, by funext o; cases o <;> simp [hh, lineToConf, cf] <;> rfl, rfl⟩
    have hRep' : Rep (inc (cf σ S)) (fun z j => ((hh j).map (τ : ℂ →+* ℂ)).eval z.1) :=
      fun z => ⟨lineToConf (cf σ S) z, by funext o; cases o <;> simp [hh, lineToConf, cf, hτ] <;> rfl, rfl⟩
    have h1 : rp ι S g = (inc (cf ι S)).comp pι := rfl
    have h2 : (rp σ S g).comp q = (inc (cf σ S)).comp pZ := rfl
    rw [← profinitePathMap_comp, h2, profinitePathMap_comp, hπe, h1, profinitePathMap_comp]
    exact (hT.2.2.2 (Option U) (Set.range (cf ι S).1) (Set.range (cf σ S).1) tt EL0 hh
      (inc (cf ι S)) (inc (cf σ S)) hEL hRep hRep' (profinitePathMap pι pp)).symm

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
