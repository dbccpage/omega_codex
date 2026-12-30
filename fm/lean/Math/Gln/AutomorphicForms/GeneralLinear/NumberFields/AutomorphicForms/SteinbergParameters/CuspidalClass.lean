import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.SatakeParameterComparison
import Gln.GaussianModel.Ramanujan.Main

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.AdelicCuspForms RamanujanBound.Statement GeneralLinearForms.Main.SatakeParameterComparison GeneralLinearForms.Main.Top RamanujanBound.Cusp

theorem isCusp {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {φ : G k n → ℂ} (hc' : Continuous φ) (hb : ∃ C, ∀ g, ‖φ g‖ ≤ C) (h : IsCuspidalFunction₂ φ) :
    Grand.Cusp.IsCusp φ := by
  have inv (γ : GL (Fin n) k) (g : G k n) : φ (rat γ * g) = φ g := h.1 γ g fun a _ ha => absurd a.2 ha.not_gt
  refine ⟨hc', hb, inv, (isCuspidal_iff hc' inv).1 ?_⟩
  intro _ _ μ _ i hi hin g
  obtain ⟨C, hC⟩ := hb
  let π := QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 k) k)
  have z (a : k) : π (algebraMap k _ a) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨a, rfl⟩
  have : CompactSpace (AdeleClass k) := by
    obtain ⟨h1, -, ⟨R, hR⟩, -⟩ := adelic_analysis_strong_approximation k
    refine ⟨((adelic_analysis_box_statement k R).image (f := π) QuotientAddGroup.continuous_mk).of_isClosed_subset isClosed_univ fun y _ => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    obtain ⟨a, ha, -⟩ := h1 x
    exact ⟨_, hR ha, by rw [map_add, z, zero_add]⟩
  let F : (Fin n → Fin n → AdeleClass k) → ℂ := fun x => φ (unipotent i (fun a b => (x a b).out) * g)
  have e (x : Fin n → Fin n → Ad k) : F (fun a b => π (x a b)) = φ (uni (fun p : Blk n i => x p.1.1 p.1.2) * g) := by
    have (y : Ad k) : ∃ a : k, (π y).out = algebraMap k _ a + y :=
      let ⟨⟨_, a, rfl⟩, h⟩ := QuotientAddGroup.mk_out_eq_add (AdeleRing.principalSubgroup (𝓞 k) k) y; ⟨a, h.trans (add_comm ..)⟩
    choose c hc using this
    rw [← inv (uni fun p : Blk n i => c (x p.1.1 p.1.2)), ← mul_assoc]
    refine congrArg (fun u => φ (u * g)) ?_
    rw [unipotent_eq]
    refine Eq.trans ?_ ((uni_add _ _).trans (congrArg (· * _) (uni_rat _)))
    exact congrArg _ (funext fun p => hc _)
  have cb : Continuous fun y : Blk n i → Ad k => blk y := continuous_matrix fun a b => by
    simp only [blk, of_apply]; split_ifs <;> fun_prop
  have cuni : Continuous fun y : Blk n i → Ad k => uni y := Units.continuous_iff.2 ⟨continuous_const.add cb, continuous_const.sub cb⟩
  have hF : Continuous F := by
    have q := IsOpenQuotientMap.piMap fun _ : Fin n => IsOpenQuotientMap.piMap fun _ : Fin n =>
      QuotientAddGroup.isOpenQuotientMap_mk (N := AdeleRing.principalSubgroup (𝓞 k) k)
    refine q.continuous_comp_iff.1 ((hc'.comp ((cuni.comp (f := fun (x : Fin n → Fin n → Ad k) (p : Blk n i) => x p.1.1 p.1.2) (by fun_prop)).mul continuous_const)).congr fun x => (e x).symm)
  refine integral_eq_zero (adelicAnalysis_average_holds k (Blk n i)) μ hF (fun _ => hC _) (p := fun y a b => π (blk y a b))
    (continuous_pi fun a => continuous_pi fun b => QuotientAddGroup.continuous_mk.comp (cb.matrix_elem a b)) fun x => ?_
  refine Eq.trans (congrArg _ (funext fun y => ?_)) (h.2 i hi hin (uni (fun p : Blk n i => (x p.1.1 p.1.2).out) * g))
  rw [← mul_assoc, ← uni_add]
  refine Eq.trans (congrArg F ?_) ((e fun a b => blk y a b + (x a b).out).trans (congrArg (fun u => φ (uni u * g)) ?_))
  · funext a b
    exact ((map_add π _ _).trans (congrArg _ (x a b).out_eq)).symm
  · funext p
    exact congrArg (· + _) (dite_eq_left p.2)

theorem s_cls (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_cls k where
  cusp _ _ := isCusp
  near _ _ hU := let ⟨m, hm, h⟩ := Spectrum.exists_principal_subset hU; ⟨m, hm, fun _ hκ => ⟨h hκ, (Spectrum.mem_principal.1 hκ).1⟩⟩
  far n m hm := by
    have f : {v : Pl k | ¬‖(m : v.adicCompletion k)‖ = 1}.Finite := GaussianFoundations.Ideles.eventually_norm_nat k hm
    refine ⟨f.toFinset, fun κ h1 hT hK => Spectrum.mem_principal.2 ⟨h1, fun v => ?_⟩⟩
    by_cases hv : ‖(m : v.adicCompletion k)‖ = 1
    · simpa only [comp_matrixAt] using (Spectrum.mem_principal.1 (Spectrum.matrixAt_mem_of_norm hv (h := comp v κ) (hK v))).2 v
    · rw [show comp v κ = 1 from hT v (f.mem_toFinset.2 hv), inv_one]
      exact ⟨Spectrum.near_one, Spectrum.near_one⟩
  ram n α φ := fun ⟨⟨S, hc, hs⟩, _⟩ h0 => S.eventually_cofinite_notMem.mono fun v hv =>
    RamanujanBound.Main.ramanujan n k v φ (α v) (Grand.Cusp.isCuspForm_iff.2 ⟨h0, hc⟩) (hs v hv)

end GeneralLinearForms.JacquetLanglandsSteinberg
