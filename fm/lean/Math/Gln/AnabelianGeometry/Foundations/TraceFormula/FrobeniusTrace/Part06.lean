import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.CocycleSurjectivity
import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.RemovingPlaces
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01 CocycleSurjectivity RemovingPlaces
theorem towerTraceImplicationOfTrace_holds : TowerTraceImplicationOfTrace := by
  intro _ h6 h1 hC l p _ ka K _ _ _ hB H H₁ Z d f F n hT hP ⟨V, v1, v2⟩ Z' hZ hZ' hL
  have hT' := isUnramifiedNormalTower_mono hT hZ hZ'
  have hR := hT.2.2.2.2.2.1
  have hF := hT.2.2.2.2.2.2.1
  have hl := hT.2.1
  obtain ⟨m, o, hi, ho'⟩ := (finite_geometric_places_above h1 hB hT.1 (hZ'.subset (Set.diff_subset (t := Z)))).fin_param
  have ho : ∀ x, x ∈ Set.range o ↔ x.out ≠ ⊤ ∧ below x.out ∈ Z' \ Z := Set.ext_iff.1 ho'
  have oZ : ∀ i, IsPlaceOff Z (o i).out := fun i => ⟨((ho _).1 ⟨i, rfl⟩).1, ((ho _).1 ⟨i, rfl⟩).2.2⟩
  have cov : ∀ s, IsPlaceOff Z s → below s ∈ Z' → ∃ j, ∃ b ∈ GeometricGaloisSubgroup₇ p H₁, act b (o j).out = s := fun s a b => by
    obtain ⟨g, -, e⟩ := (mk_eq (s := s) (mk (GeometricGaloisSubgroup₇ p H₁) s)).1 rfl
    obtain ⟨j, hj⟩ := (ho (mk _ s)).2 (e ▸ ⟨act_ne g a.1, by rw [below_act]; exact ⟨b, a.2⟩⟩)
    exact ⟨j, (mk_eq' _).1 hj.symm⟩
  obtain ⟨τ, t1, t2⟩ := hC l p ka K hB H₁ Z' (Z' \ Z) (GeometricGaloisSubgroup₇ p H₁) m (fun i => (o i).out) hT.1 hZ' Set.diff_subset ⟨V, ⟨hZ v1, fun k => k.2 v1⟩, v2⟩
    (fun _ => mem_ge) fun i => ⟨(oZ i).1, ((ho _).1 ⟨i, rfl⟩).2, fun j g hg e => hi ((o i).out_eq.symm.trans ((mk_eq _).2 ⟨g, hg, e⟩))⟩
  have hR₁ : IsEllAdicRepUnramifiedOff H₁ Z' f := let ⟨r1, r2, ⟨E, r3, r3'⟩, r4⟩ := hT'.2.2.2.2.2.1
    ⟨⟨r1.1, fun a ha b hb => r1.2 a (hl ha) b (hl hb)⟩, r2.mono hl, ⟨E, r3, fun g hg => r3' g (hl hg)⟩, fun g hg => r4 g (hl hg)⟩
  choose w w1 w2 using onto hT.1 hR₁ (fun g hg i j => (hP g (hl hg) i j).1) (fun g hg i j => (hP g (hl hg.1) i j).2 hg.1) τ
    fun P _ _ a f₀ Q _ _ π y b c e k => (t2 P a f₀ Q π y b c e k).2
  have lc := fun i z (hz : z ∈ GeometricCocycles₂ p H₁ Z' f) => RemovingPlaces.loc h1 h6 hB hT (oZ i) (hl (τ i).2.1) (t1 i) hz
  have van := fun i z hz => (lc i z hz).1 fun k => ⟨w i k, w1 i k, by simp [w2]⟩
  have d1 : ∀ i, du f (τ i) = 1 := fun i => dualRep_eq_one_of_inertiaOff hR (hl (τ i).2.1) ⟨_, oZ i, t1 i⟩
  let e : GeometricCocycles₂ p H₁ Z' f →ₗ[PadicAlgClosure₃ l] Fin m → Fin d → PadicAlgClosure₃ l := LinearMap.funLeft _ _ (fun i => (τ i).1) ∘ₗ Submodule.subtype _
  obtain ⟨σ, hσ⟩ := e.exists_rightInverse_of_surjective (eq_top_iff.2 fun a _ => by
    rw [← Finset.univ_sum_single a]
    refine sum_mem fun i _ => ?_
    have : (Pi.single i (a i) : Fin m → Fin d → PadicAlgClosure₃ l) = ∑ k, a i k • Pi.single i (Pi.single k 1) := by
      ext j k; by_cases q : j = i <;> simp [q, Pi.single_apply]
    rw [this]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ ⟨⟨_, w1 i k⟩, funext (w2 i k)⟩)
  have le : GeometricCocycles₂ p H₁ Z f ≤ GeometricCocycles₂ p H₁ Z' f := fun z hz => let ⟨a, b, c, k⟩ := mem_geometricCocycles.1 hz; mem_geometricCocycles.2 ⟨a, b, fun g hg => c g (iz_subset_iz_of_subset hZ hg), k⟩
  have := hL.1
  have hf := Module.Finite.of_injective _ (Submodule.inclusion_injective le)
  refine ⟨hf, fun T hTT => ?_⟩
  obtain ⟨T', hT2⟩ := ex_tt hT'
  have key := trace_eq_trace_add_sub_removing_places (Submodule.inclusion le) e σ (Submodule.inclusion_injective le) hσ (fun z hz => by
    obtain ⟨a, b, c, k⟩ := mem_geometricCocycles.1 z.2
    refine ⟨⟨z.1, mem_geometricCocycles.2 ⟨a, b, fun g ⟨s, hs, hg⟩ => ?_, k⟩⟩, rfl⟩
    by_cases q : g ∈ GeometricGaloisSubgroup₇ p H₁
    swap; · exact b g q
    by_cases q' : below s ∈ Z'
    swap; · exact c g ⟨s, ⟨hs.1, q'⟩, hg⟩
    obtain ⟨j, u, hu, rfl⟩ := cov s hs q'
    rw [← geometricCocycle_conj_of_dual_eq_one hR.1 hl z.2 hu q (dualRep_eq_one_of_inertiaOff hR (hl q.1) ⟨_, hs, hg⟩), van j _ z.2 (congrFun hz j) _ (hl (mul_mem (mul_mem (inv_mem hu) q) hu).1)
      (by simpa [act_inv] using inert_conj u⁻¹ hg), mulVec_zero]) T T' (LinearMap.ext fun z => Subtype.ext (funext fun g => (hT2 _ g).trans (hTT z g).symm))
  have e0 : e ∘ₗ Submodule.inclusion le = 0 := LinearMap.ext fun z => funext fun i => (mem_geometricCocycles.1 z.2).2.2.1 _ ⟨_, oZ i, t1 i⟩
  rw [← LinearMap.comp_assoc _ (Submodule.inclusion le) e, e0, LinearMap.zero_comp, map_zero, sub_zero, trace_pi_eq_sum_trace_diagonal] at key
  rw [fsu h1 hB hT hZ o hi ho, hL.2 T' hT2, key, ← sub_sub, mul_sub, Finset.mul_sum, sub_add, ← Finset.sum_sub_distrib, Finset.sum_eq_zero, sub_zero]
  intro i _
  have ev : ∀ v j, (σ (Pi.single i v)).1 (τ j) = (Pi.single i v : Fin m → Fin d → PadicAlgClosure₃ l) j := fun v j => congrFun (congrArg (· (Pi.single i v)) hσ) j
  have tw : ∀ z, ∀ g ∈ GeometricGaloisSubgroup₇ p H₁, (T' z).1 (τ i) = du f (g * F) *ᵥ z.1 ((g * F)⁻¹ * τ i * (g * F)) := fun z g hg => by
    rw [← geometricCocycle_conj_of_dual_eq_one hR.1 hl (T' z).2 hg (τ i).2 (d1 i), hT2, dualRep_mulVec_dualRep_mulVec hR.1 (hl hg.1) hF]
    simp [mul_assoc]
  rw [sub_eq_zero, ← smul_eq_mul, ← map_smul]
  split_ifs with q
  · have k := epsilon_spec q
    have k' := kf_fr hB hT (oZ i).1 k
    rw [← trace_toLin'_eq]
    refine congrArg _ (LinearMap.ext fun v => ?_)
    show (p : PadicAlgClosure₃ l) ^ n • (T' (σ (Pi.single i v))).1 (τ i) = _ *ᵥ v
    rw [tw _ _ k.1, ← mulVec_smul, ← (lc i _ (σ _).2).2 _ k'.1 k'.2, ev, Pi.single_eq_same]
  · obtain ⟨j, u, hu, k⟩ := cov _ (of_act F⁻¹ (oZ i)) (by rw [below_act]; exact ((ho _).1 ⟨i, rfl⟩).2.1)
    have hu' := conj_mem_geometricSubgroup_of_mem (a := F) hu (hT.2.2.1 F hF u hu.1)
    have k' : act (F * u * F⁻¹ * F) (o j).out = (o i).out := by rw [inv_mul_cancel_right, act_mul, k, ← act_mul, mul_inv_cancel, act_one]
    have ne : j ≠ i := fun c => q ⟨_, hu', by subst c; exact k'⟩
    have mm := H.mul_mem (hl hu'.1) hF
    refine (congrArg _ (LinearMap.ext fun v => ?_)).trans (map_zero _)
    show (p : PadicAlgClosure₃ l) ^ n • (T' (σ (Pi.single i v))).1 (τ i) = 0
    rw [tw _ _ hu', van j _ (σ _).2 (by rw [ev, Pi.single_eq_of_ne ne]) _ (mul_mem (mul_mem (inv_mem mm) (hl (τ i).2.1)) mm) (by
      have := inert_conj (F * u * F⁻¹ * F)⁻¹ (t1 i)
      rwa [inv_inv, ← k', act_inv] at this), mulVec_zero, smul_zero]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
