import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.OrbitIntegrability
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.FourierInversion
import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralFubini.LocallyConstantFamily
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitStepZero
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

section fs
variable {α : Type} [AddCommGroup α] [TopologicalSpace α] [IsTopologicalAddGroup α]

theorem unif (η : α → ℂ) (hlc : IsLocallyConstant η) (hcs : HasCompactSupport η) :
    ∃ U ∈ 𝓝 (0 : α), ∀ x a, a ∈ U → -a ∈ U → η (x + a) = η x := by
  have hV : ∀ y : α, ∃ V ∈ 𝓝 (0 : α), ∀ a ∈ V, ∀ b ∈ V, η (y + a + b) = η y := fun y => by
    have hc : Continuous fun p : α × α => y + p.1 + p.2 := by fun_prop
    have h0 : {p : α × α | η (y + p.1 + p.2) = η y} ∈ 𝓝 ((0 : α), (0 : α)) :=
      hc.continuousAt.preimage_mem_nhds ((hlc.isOpen_fiber (η y)).mem_nhds (by simp))
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 h0
    refine ⟨u ∩ v, inter_mem hu hv, fun a ha b hb => ?_⟩
    have h3 := huv (Set.mk_mem_prod ha.1 hb.2)
    exact h3
  choose V hV0 hVη using hV
  obtain ⟨t, -, ht⟩ := hcs.isCompact.elim_nhds_subcover (fun y => {x | x - y ∈ V y}) fun y _ =>
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using hV0 y)
  refine ⟨⋂ y ∈ t, V y, (Filter.biInter_finset_mem t).2 fun y _ => hV0 y, fun x a ha hna => ?_⟩
  have hm : ∀ y ∈ t, a ∈ V y := fun y hy => Set.mem_iInter₂.1 ha y hy
  have hnm : ∀ y ∈ t, -a ∈ V y := fun y hy => Set.mem_iInter₂.1 hna y hy
  by_cases hx : x ∈ tsupport η
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
    have e1 := hVη y _ hxy a (hm y hy)
    have e2 := hVη y _ hxy 0 (mem_of_mem_nhds (hV0 y))
    rw [show y + (x - y) + a = x + a by abel] at e1
    rw [show y + (x - y) + 0 = x by abel] at e2
    rw [e1, e2]
  · by_cases hxa : x + a ∈ tsupport η
    · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hxa)
      have e1 := hVη y _ hxy (-a) (hnm y hy)
      have e2 := hVη y _ hxy 0 (mem_of_mem_nhds (hV0 y))
      rw [show y + (x + a - y) + -a = x by abel] at e1
      rw [show y + (x + a - y) + 0 = x + a by abel] at e2
      rw [e1, e2]
    · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hxa]

theorem fs [MeasurableSpace α] [OpensMeasurableSpace α] [NonarchimedeanAddGroup α] (μ : Measure α)
    [IsFiniteMeasureOnCompacts μ] (η : α → ℂ) (hlc : IsLocallyConstant η) (hcs : HasCompactSupport η)
    (W : Set α) (hW : W ∈ 𝓝 (0 : α)) :
    ∃ L : OpenAddSubgroup α, (L : Set α) ⊆ W ∧ ∃ (S : Finset (α ⧸ (L : AddSubgroup α))) (w : α ⧸ (L : AddSubgroup α) → ℂ),
      ∀ f : α → ℂ, (∀ x, ∀ l ∈ L, f (x + l) = f x) → ∫ x, η x * f x ∂μ = ∑ c ∈ S, w c * f c.out := by
  obtain ⟨U, hU, hUη⟩ := unif η hlc hcs
  obtain ⟨L, hL⟩ := NonarchimedeanAddGroup.is_nonarchimedean _ (inter_mem hU hW)
  refine ⟨L, fun x hx => (hL hx).2, ?_⟩
  have hLη : ∀ x, ∀ l ∈ L, η (x + l) = η x := fun x l hl =>
    hUη x l (hL hl).1 (hL (L.neg_mem hl)).1
  have hT : IsLocallyConstant (QuotientAddGroup.mk : α → α ⧸ (L : AddSubgroup α)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    have h0 : (L : Set α) ∈ 𝓝 (0 : α) := L.isOpen.mem_nhds L.zero_mem
    filter_upwards [(continuous_id.sub continuous_const : Continuous fun y : α => y - x).continuousAt.preimage_mem_nhds
      (by simpa using h0)] with y hy
    refine QuotientAddGroup.eq.2 ?_
    have h1 : y - x ∈ L := hy
    have h2 := L.neg_mem h1
    rwa [neg_sub, sub_eq_neg_add] at h2
  obtain ⟨S, c, -, hS⟩ := ArtinGaloisProofs.OrbitColumnExchange.split μ hcs.isCompact (isClosed_tsupport η).measurableSet hT
    (φ := fun _ => (1 : ℂ)) continuous_const (fun _ => le_of_eq norm_one)
  refine ⟨S, fun q => c q * η q.out, fun f hf => ?_⟩
  have key : ∀ x, η x * f x = η (QuotientAddGroup.mk x : α ⧸ (L : AddSubgroup α)).out *
      f (QuotientAddGroup.mk x : α ⧸ (L : AddSubgroup α)).out := fun x => by
    have h1 := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (QuotientAddGroup.mk x : α ⧸ (L : AddSubgroup α)))
    have hl := L.neg_mem h1
    rw [show (QuotientAddGroup.mk x : α ⧸ (L : AddSubgroup α)).out = x + -(-(QuotientAddGroup.mk x : α ⧸ (L : AddSubgroup α)).out + x) by abel,
      hLη x _ hl, hf x _ hl]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport η)
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])]
  have := hS (fun q => η q.out * f q.out)
  simp only [one_mul] at this
  rw [setIntegral_congr_fun (isClosed_tsupport η).measurableSet (fun x _ => key x), this]
  exact Finset.sum_congr rfl fun q _ => by ring

end fs

section hat
variable {x : LocalCorrespondence.LF} {r : ℕ}

theorem eta_int (D : LocalCorrespondence.Ms x) {η : (Fin r → x.K) → ℂ} (h1 : IsLocallyConstant η) (h2 : HasCompactSupport η) :
    Integrable η (Measure.pi fun _ => D.dx) := by
  have : D.dx.IsAddHaarMeasure := D.haar
  exact h1.continuous.integrable_of_hasCompactSupport h2

theorem hat_cont (D : LocalCorrespondence.Ms x) {η : (Fin r → x.K) → ℂ} (h1 : IsLocallyConstant η) (h2 : HasCompactSupport η) :
    Continuous fun z : Fin r → x.K => ∫ v, η v * (D.ψ (-(∑ i, v i * z i)) : ℂ) ∂Measure.pi fun _ => D.dx := by
  have : D.dx.IsAddHaarMeasure := D.haar
  have hψ : Continuous fun t : x.K => (D.ψ t : ℂ) := continuous_subtype_val.comp D.cont
  refine continuous_of_dominated (bound := fun v => ‖η v‖) (fun z => ?_) (fun z => ?_) (eta_int D h1 h2).norm ?_
  · exact (h1.continuous.mul (hψ.comp (by fun_prop))).aestronglyMeasurable
  · exact Eventually.of_forall fun v => by rw [norm_mul, Circle.norm_coe, mul_one]
  · exact Eventually.of_forall fun v => continuous_const.mul (hψ.comp (by fun_prop))

theorem hat_bdd (D : LocalCorrespondence.Ms x) {η : (Fin r → x.K) → ℂ} (z : Fin r → x.K) :
    ‖∫ v, η v * (D.ψ (-(∑ i, v i * z i)) : ℂ) ∂Measure.pi fun _ => D.dx‖ ≤ ∫ v, ‖η v‖ ∂Measure.pi fun _ => D.dx := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun v => ?_)))
  simp only [norm_mul, Circle.norm_coe, mul_one]

end hat

section tri
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r : ℕ}

theorem tri_empty {j0 : ℕ} (hj : j0 + r ≤ n) : IsEmpty (Tri (j0 + r - n + 1)) := ⟨fun p => by
  have h1 := p.2
  have h2 := p.1.2.2
  rw [Fin.lt_def] at h1
  omega⟩

theorem pU_eq_one_of_add_le {j0 : ℕ} (hj : j0 + r ≤ n) (U : Tri (j0 + r - n + 1) → Q.y.K) : Q.unipotentQuotientRepresentative U = 1 := by
  have hE := tri_empty (n := n) (r := r) hj
  refine Matrix.ext fun i c => ?_
  simp only [QL.unipotentQuotientRepresentative, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : i = c
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1, dif_neg (fun h2 => hE.false ⟨(i, c), h2⟩)]

theorem psiU_eq_one_of_add_le {j0 : ℕ} (hj : j0 + r ≤ n) (U : Tri (j0 + r - n + 1) → Q.y.K) : Q.inertBaseUnipotentCharacter U = 1 := by
  have := tri_empty (n := n) (r := r) hj
  simp only [QL.inertBaseUnipotentCharacter, Finset.univ_eq_empty, Finset.sum_empty, AddChar.map_zero_eq_one, Circle.coe_one]

theorem upperLeftEmbed_one (l : ℕ) : Q.upperLeftEmbed l r 1 = 1 := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.upperLeftEmbed, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp_all [Fin.ext_iff]

theorem Oj2_eq_integral_muJ (j0 : ℕ) (hj : j0 + r ≤ n) (Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a : Matrix (Fin r) (Fin r) Q.x.K) :
    Q.IteratedOrbitalIntegralOnSection n r j0 Ψ a = ∫ p, Ψ (Q.act (Q.sX n r (Q.eJ n r j0)) (Q.uP n r j0 p * Q.ul n a)) *
      conj (Q.inertSuperdiagonalCharacter (Q.uP n r j0 p)) ∂Q.muJ n r j0 := by
  have := tri_empty (n := n) (r := r) hj
  unfold QL.IteratedOrbitalIntegralOnSection
  simp only [pU_eq_one_of_add_le Q hj, psiU_eq_one_of_add_le Q hj, upperLeftEmbed_one Q, Matrix.one_mul, map_one, mul_one]
  rw [integral_const, measureReal_def, Measure.pi_univ]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.toReal_one, one_smul]
  rfl

end tri
end ArtinGaloisProofs.InertOrbitStepZero
