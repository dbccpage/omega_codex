import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.Towers
import Gln.AutomorphicForms.GeneralLinear.InducedSystems.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductionsInTowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.WeakTransferTowers GeneralLinearForms.TowerSystems

theorem scale (f : ℕ) (hf : 0 < f) (z t : ℂ) :
    (Polynomial.nthRoots f z).map (· * t) = Polynomial.nthRoots f (z * t ^ f) := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq z hf
  have hζ := Complex.isPrimitiveRoot_exp f hf.ne'
  rw [hζ.nthRoots_eq hα, hζ.nthRoots_eq (α := α * t) (by rw [mul_pow, hα]), Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp [mul_assoc]

theorem bind_sum {ι : Type} (s : Finset ι) (m : ι → Multiset ℂ) (g : ℂ → Multiset ℂ) :
    (∑ i ∈ s, m i).bind g = ∑ i ∈ s, (m i).bind g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.add_bind, ih]

theorem map_sum {ι : Type} (s : Finset ι) (m : ι → Multiset ℂ) (g : ℂ → ℂ) :
    (∑ i ∈ s, m i).map g = ∑ i ∈ s, (m i).map g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

theorem swap {W : Type} (T : Finset W) (r : ℕ) (c : Fin r → W → Multiset ℂ) (d : W → ℕ) (hd : ∀ w ∈ T, 0 < d w)
    (t : Fin r → ℂ) (t' : Fin r → W → ℂ) (ht : ∀ j, ∀ w ∈ T, t' j w = t j ^ d w) :
    ∑ j, (∑ w ∈ T, (c j w).bind (Polynomial.nthRoots (d w))).map (· * t j)
      = ∑ w ∈ T, (∑ j, (c j w).map (· * t' j w)).bind (Polynomial.nthRoots (d w)) := by
  simp_rw [map_sum, bind_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun j _ => ?_
  rw [Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun z _ => ?_
  rw [scale _ (hd w hw), ht j w hw]

theorem main : NumberFieldPlaces.St_up → SatakeUniqueness.SatakeParametersUnique₂ → St_flat → WeakInductionsCompose := by
  intro hup hsat hflat F E K _ _ _ _ _ _ _ _ _ _ hFE hEK e he
  obtain ⟨Y, b, hb, hY⟩ := hEK e he
  have hE : ∀ i, Eigen (Y.f i) := fun i => hY.mono fun w ⟨b', h, _⟩ => ⟨b' i, h i⟩
  choose Z c hc hZ using fun i => hFE (Y.f i) (hE i)
  obtain ⟨W, hW⟩ := hflat F Y.r Z Y.x
  refine ⟨W, b, hb, ?_⟩
  have hg : ∀ᶠ w in cofinite, ind E b w = ∑ i, (c i w).map fun z : ℂ => z * (q w ^ (-Y.x i) : ℝ) := by
    filter_upwards [hY, eventually_all.2 hc] with w h1 h2
    obtain ⟨b', h3, h4⟩ := h1
    rw [show ind E b w = _ from h4]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsat E _ w _ _ (h3 i) (h2 i)]
  have hg' : ∀ᶠ v in cofinite, ∀ w : Pl E, w.under (𝓞 F) = v →
      ind E b w = ∑ i, (c i w).map fun z : ℂ => z * (q w ^ (-Y.x i) : ℝ) := by
    rw [Filter.eventually_cofinite] at hg ⊢
    refine (hg.image (fun w : Pl E => w.under (𝓞 F))).subset ?_
    intro v hv
    simp only [Set.mem_ofPred_eq, not_forall] at hv
    obtain ⟨w, rfl, hw⟩ := hv
    exact ⟨w, hw, rfl⟩
  filter_upwards [hg', eventually_all.2 hZ] with v h1 h2
  have h3 := hW v (fun j => ind F (c j) v) h2
  obtain ⟨T, hT, -, -, hind⟩ := GeneralLinearForms.InducedSystems.s_TowerSystems_St_fib F E v
  change W.HasIsobaricSatakeParameters v (ind F b v)
  rw [← (GeneralLinearForms.InducedSystems.towerTransitivity_holds F E K).2.2 b, hind]
  simp only [hind] at h3
  rw [swap T Y.r c (fun w => fd F w) (fun w _ => ((hup F E).2.2 w).1) (fun j => ((q v ^ (-Y.x j) : ℝ) : ℂ))
    (fun j w => ((q w ^ (-Y.x j) : ℝ) : ℂ)) ?_] at h3
  · convert h3 using 1
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [h1 w ((hT w).1 hw)]
  · intro j w hw
    have hq : (0 : ℝ) ≤ q v := Nat.cast_nonneg _
    rw [((hup F E).2.2 w).2, (hT w).1 hw, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hq, ← Real.rpow_mul hq, mul_comm]

end GeneralLinearForms.Proofs₂.InductionsInTowers
