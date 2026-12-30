import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.LeadingFormRealization.AbstractGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.DegreeBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.GaloisStability

namespace AbsoluteGrothendieck.DepthThreeToAllJets.LeadingFormRealization₂
open AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
open AbsoluteGrothendieck.SenOperatorOnFunctions (Pol xt)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient)
noncomputable section

theorem leadingFormRealization_holds (p : ℕ) [Fact p.Prime] : LeadingFormRealization p := by
  intro B c V hV g α β hG n τ hn hτ
  classical
  have hNn : (ClosedNormalSubgroupData.N : Subgroup c.F).Normal := ClosedNormalSubgroupData.nrm
  let N : Subgroup V := (ClosedNormalSubgroupData.N : Subgroup c.F).subgroupOf V
  let b : Fin g × Bool → V := fun r => if r.2 then β r.1 else α r.1
  have hb : ∀ r, (b r : c.F) = gn α β r := fun r => by
    rcases r with ⟨i, _ | _⟩ <;> rfl
  have hpf : ∀ i : ℕ, pf α β i ∈ V := fun i => list_prod_mem fun z hz => by
    obtain ⟨i', rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hz)
    exact V.mul_mem (V.mul_mem (V.mul_mem (α i').2 (β i').2) (V.inv_mem (α i').2)) (V.inv_mem (β i').2)
  let P : Fin g → V := fun i => ⟨pf α β i, hpf i⟩
  have hx : ∀ (h : V → ℂ_[p]) (v : V), xt p V 1 h v = h v := fun h v => by
    have hv : (v : c.F) * 1⁻¹ ∈ V := by simp
    simp only [xt]
    rw [dif_pos hv]
    congr 1
    ext
    simp
  have hx0 : ∀ (h : V → ℂ_[p]) (y : c.F), y ∉ V → xt p V 1 h y = 0 := fun h y hy => by
    simp only [xt]
    rw [dif_neg (by simpa using hy)]
  have hkil : ∀ h : V → ℂ_[p], continuousRightInvariant N h → FactorsThroughCuspQuotient (xt p V 1 h) := fun h hh y r hr => by
    by_cases hy : y ∈ V
    · exact (hx h (⟨y, hy⟩ * ⟨r, hV.2.2 hr⟩)).trans ((hh.2 _ _ hr).trans (hx h ⟨y, hy⟩).symm)
    · rw [hx0 h y hy, hx0 h _ fun h1 => hy ((V.mul_mem_cancel_right (hV.2.2 hr)).1 h1)]
  refine Exists.elim (exists_function_with_leading_form (K := ℂ_[p]) (N := N) (b := b) (P := P) (fun C hC hC1 hCb hCn v => ?_)
    (fun i hi => Subtype.ext ?_) (fun i => ?_) (fun m hm hfx => ?_) n τ hn hτ) fun f ⟨hf, hQ, h1, hl⟩ => ?_
  rotate_right
  · refine ⟨xt p V 1 f, ⟨continuous_extendByZero p V hV.2.1 1 hf.1, fun l hlV hlen y => ?_⟩, hkil f hf,
      fun h => (hx f 1).trans (h1 h), fun u hu => ?_⟩
    · obtain ⟨l', rfl⟩ := poly_lift V l hlV
      refine (ClosedSurfaceGroupGalois.ModuleJets.dif_comp_map V.subtype l' _).symm.trans ?_
      by_cases hy : y ∈ V
      · refine Eq.trans ?_ (hQ l' (by simpa using hlen) ⟨y, hy⟩)
        exact congrArg _ (funext fun z => hx f (z * (⟨y, hy⟩ : V)))
      · refine Eq.trans ?_ (iteratedDifference_zero₂ l')
        exact congrArg _ (funext fun z => hx0 f _ fun h2 => hy ((V.mul_mem_cancel_left z.2).1 h2))
    · rw [← hl u hu, show u.map (gn α β) = (u.map b).map V.subtype by
        rw [List.map_map]; exact List.map_congr_left fun r _ => (hb r).symm, ← ClosedSurfaceGroupGalois.ModuleJets.dif_comp_map]
      exact congrArg _ (funext fun z => hx f z)
  · have hcl : IsClosed (Subtype.val '' C : Set c.F) :=
      (V.isClosed_of_isOpen hV.2.1).isClosedEmbedding_subtypeVal.isClosedMap C hC
    obtain ⟨w, hw, e⟩ := hG.den _ hcl ⟨1, hC1, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩ r; exact ⟨_, hCb w hw r, by rw [← hb]; rfl⟩)
      (by rintro _ ⟨w, hw, rfl⟩ r hr; exact ⟨_, hCn w hw ⟨r, hV.2.2 hr⟩ hr, rfl⟩) v v.2
    rwa [← Subtype.ext e]
  · show pf α β i = 1
    rw [hi]
    rfl
  · obtain ⟨φ, ⟨hφ, hk⟩, hv⟩ := hG.surface₃.exC (fun _ => 1) fun _ => 0
    exact ⟨φ, ⟨hφ.1, fun w r hr => by rw [hφ.2, hk r hr, add_zero]⟩, hφ.2, (hv i).1⟩
  · obtain ⟨f, hc, h1, hk, hd, -⟩ := hG.cr (fun r => xt p V 1 (m r))
      (fun r => (continuous_extendByZero p V hV.2.1 1 (hm r).1).continuousOn) (fun r w _ z hz => hkil _ (hm r) w z hz)
      fun w hw => by
        rw [← hfx ⟨w, hw⟩, foxRelatorSum, foxRelatorSum₂]
        simp only [← hx (m _)]
        rfl
    refine ⟨fun v => f v, ⟨hc.comp continuous_subtype_val, fun w r hr => hk w r hr⟩, h1, fun r w => ?_⟩
    rw [← hx (m r) w, ← hd r w w.2, ← hb]
    rfl
end
end AbsoluteGrothendieck.DepthThreeToAllJets.LeadingFormRealization₂
