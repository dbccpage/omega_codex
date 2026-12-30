import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralSupport.BiInvariantFunctions
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSesquilinearForm
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem t2G : T2Space (RamanujanSelberg.G k r) := by
  have i2a : T2Space (InfiniteAdeleRing k) := inferInstanceAs (T2Space ((v : InfinitePlace k) → v.Completion))
  have i2 : T2Space (RamanujanSelberg.Ad k) := inferInstanceAs (T2Space (InfiniteAdeleRing k × AutomorphicRepresentationsGL.FiniteAdeles₄ k))
  infer_instance

theorem hasCompactSupport_finset_sum₂ {ι : Type} (s : Finset ι) (f : ι → RamanujanSelberg.G k r → ℂ) (hs : ∀ i, HasCompactSupport (f i)) :
    HasCompactSupport (fun g => ∑ i ∈ s, f i g) := by
  have := t2G (k := k) (r := r)
  exact HasCompactSupport.intro (s.isCompact_biUnion fun i _ => hs i) fun g hg =>
    Finset.sum_eq_zero fun i hi => image_eq_zero_of_notMem_tsupport fun hm => hg (Set.mem_biUnion hi hm)

theorem hecke_cc {f : RamanujanSelberg.G k r → ℂ} (hc : Continuous f) (hs : HasCompactSupport f) (v : RamanujanSelberg.Pl k)
    (y : GL (Fin r) (v.adicCompletion k)) : Continuous (RamanujanSelberg.hecke v y f) ∧ HasCompactSupport (RamanujanSelberg.hecke v y f) := by
  have e1 : RamanujanSelberg.hecke v y f = fun g => ∑ c ∈ (orbit_fin v y).toFinset, f (g * RamanujanSelberg.finitePlaceEmbedding v c.out) :=
    funext (hecke_sum v y f)
  rw [e1]
  have h2 := hasCompactSupport_finset_sum₂ (orbit_fin v y).toFinset (fun c g => f (g * RamanujanSelberg.finitePlaceEmbedding v c.out))
    fun c => hs.comp_homeomorph (Homeomorph.mulRight (RamanujanSelberg.finitePlaceEmbedding v c.out))
  exact ⟨continuous_finsetSum _ fun c _ => hc.comp (continuous_mul_const (RamanujanSelberg.finitePlaceEmbedding v c.out)), h2⟩

theorem hecke_add (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) {ι : Type} (s : Finset ι) (f : ι → RamanujanSelberg.G k r → ℂ) :
    RamanujanSelberg.hecke v y (fun g => ∑ i ∈ s, f i g) = fun g => ∑ i ∈ s, RamanujanSelberg.hecke v y (f i) g := by
  funext g
  rw [hecke_sum]
  simp_rw [hecke_sum]
  exact Finset.sum_comm

theorem phi_cont {h : RamanujanSelberg.G k r → ℂ} (hc : Continuous h) (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) :
    Continuous (phi v h y) := by
  have hS : IsClopen {g : RamanujanSelberg.G k r | cpt v g ∈ RamanujanSelberg.KO v r} :=
    ⟨(Subgroup.isClosed_of_isOpen _ (isOpen_localIntegralGL v)).preimage (cpt_cont v), (isOpen_localIntegralGL v).preimage (cpt_cont v)⟩
  have hf : Continuous fun g : RamanujanSelberg.G k r => h (strip v g * RamanujanSelberg.finitePlaceEmbedding v y) := by
    show Continuous fun g : RamanujanSelberg.G k r => h (g * RamanujanSelberg.finitePlaceEmbedding v (cpt v g)⁻¹ * RamanujanSelberg.finitePlaceEmbedding v y)
    exact hc.comp ((continuous_id.mul (RamanujanSelberg.GlobalConverseIntegrability.jc.comp (cpt_cont v).inv)).mul continuous_const)
  unfold phi
  exact Continuous.if (fun a ha => by rw [hS.frontier_eq] at ha; exact absurd ha (Set.notMem_empty a)) hf continuous_const

theorem phi_supp {h : RamanujanSelberg.G k r → ℂ} (hs : HasCompactSupport h) (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) :
    HasCompactSupport (phi v h y) := by
  have := t2G (k := k) (r := r)
  have hC : IsCompact ((fun p : RamanujanSelberg.G k r × GL (Fin r) (v.adicCompletion k) => p.1 * RamanujanSelberg.finitePlaceEmbedding v p.2) ''
      (tsupport h ×ˢ ((fun x => y⁻¹ * x) '' (RamanujanSelberg.KO v r : Set (GL (Fin r) (v.adicCompletion k)))))) :=
    (hs.prod ((isCompact_localIntegralGL v).image (continuous_const_mul _))).image (continuous_fst.mul (RamanujanSelberg.GlobalConverseIntegrability.jc.comp continuous_snd))
  refine HasCompactSupport.intro hC fun g hg => ?_
  unfold phi
  split_ifs with h1
  · by_contra h2
    apply hg
    refine ⟨(strip v g * RamanujanSelberg.finitePlaceEmbedding v y, y⁻¹ * cpt v g), ⟨subset_tsupport _ h2, ⟨cpt v g, h1, rfl⟩⟩, ?_⟩
    show strip v g * RamanujanSelberg.finitePlaceEmbedding v y * RamanujanSelberg.finitePlaceEmbedding v (y⁻¹ * cpt v g) = g
    rw [mul_assoc, ← map_mul, mul_inv_cancel_left, strip_mul]
  · rfl

theorem phi_mul_finiteEmbedding {h : RamanujanSelberg.G k r → ℂ} (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) (x : GL (Fin r) (v.adicCompletion k))
    (hx : x ∈ RamanujanSelberg.KO v r) (g : RamanujanSelberg.G k r) : phi v h y (g * RamanujanSelberg.finitePlaceEmbedding v x) = phi v h y g := by
  simp only [phi, map_mul, localComponent_finiteEmbedding_self, strip_mul_finiteEmbedding, Subgroup.mul_mem_cancel_right _ hx]

theorem phi_finiteEmbedding_mul {h : RamanujanSelberg.G k r → ℂ} (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) (x : GL (Fin r) (v.adicCompletion k))
    (hx : x ∈ RamanujanSelberg.KO v r) (g : RamanujanSelberg.G k r) : phi v h y (RamanujanSelberg.finitePlaceEmbedding v x * g) = phi v h y g := by
  simp only [phi, map_mul, localComponent_finiteEmbedding_self, strip_finiteEmbedding_mul, Subgroup.mul_mem_cancel_left _ hx]

theorem phi_rw {h : RamanujanSelberg.G k r → ℂ} {v w : RamanujanSelberg.Pl k} (hw : w ≠ v) (y : GL (Fin r) (v.adicCompletion k))
    (x : GL (Fin r) (w.adicCompletion k)) (hR : ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding w x) = h g) (g : RamanujanSelberg.G k r) :
    phi v h y (g * RamanujanSelberg.finitePlaceEmbedding w x) = phi v h y g := by
  simp only [phi, map_mul, localComponent_finiteEmbedding_of_ne (Ne.symm hw), mul_one, strip_rw hw]
  rw [mul_assoc, ArtinGaloisProofs.SpectralSesquilinearForm.jFin_comm hw, ← mul_assoc, hR]

theorem phi_finiteEmbedding_mul_of_ne {h : RamanujanSelberg.G k r → ℂ} {v w : RamanujanSelberg.Pl k} (hw : w ≠ v) (y : GL (Fin r) (v.adicCompletion k))
    (x : GL (Fin r) (w.adicCompletion k)) (hL : ∀ g, h (RamanujanSelberg.finitePlaceEmbedding w x * g) = h g) (g : RamanujanSelberg.G k r) :
    phi v h y (RamanujanSelberg.finitePlaceEmbedding w x * g) = phi v h y g := by
  simp only [phi, map_mul, localComponent_finiteEmbedding_of_ne (Ne.symm hw), one_mul, strip_finiteEmbedding_mul_of_ne hw]
  rw [mul_assoc, hL]

theorem localComponent_mem_integralGL_of_phi_ne_zero {h : RamanujanSelberg.G k r → ℂ} (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) (g : RamanujanSelberg.G k r)
    (hg : phi v h y g ≠ 0) : cpt v g ∈ RamanujanSelberg.KO v r := by
  unfold phi at hg; split_ifs at hg with h1
  · exact h1
  · exact absurd rfl hg

theorem localComponent_mem_integralGL_of_ne_of_phi_ne_zero {h : RamanujanSelberg.G k r → ℂ} {v w : RamanujanSelberg.Pl k} (hw : w ≠ v) (y : GL (Fin r) (v.adicCompletion k))
    (hu : ∀ g, h g ≠ 0 → cpt w g ∈ RamanujanSelberg.KO w r) (g : RamanujanSelberg.G k r) (hg : phi v h y g ≠ 0) : cpt w g ∈ RamanujanSelberg.KO w r := by
  unfold phi at hg; split_ifs at hg with h1
  · have := hu _ hg
    rwa [strip, map_mul, map_mul, localComponent_finiteEmbedding_of_ne hw, localComponent_finiteEmbedding_of_ne hw, mul_one, mul_one] at this
  · exact absurd rfl hg

def doubleCosetSetoid₂ (v : RamanujanSelberg.Pl k) (r : ℕ) : Setoid (GL (Fin r) (v.adicCompletion k)) where
  r := SameDoubleCoset v r
  iseqv := ⟨fun y => ⟨1, (RamanujanSelberg.KO v r).one_mem, 1, (RamanujanSelberg.KO v r).one_mem, by simp⟩,
    fun {y z} ⟨a, ha, b, hb, e⟩ => ⟨a⁻¹, (RamanujanSelberg.KO v r).inv_mem ha, b⁻¹, (RamanujanSelberg.KO v r).inv_mem hb, by rw [e]; group⟩,
    fun {y z w} ⟨a, ha, b, hb, e⟩ ⟨c, hc, d, hd, e'⟩ =>
      ⟨c * a, (RamanujanSelberg.KO v r).mul_mem hc ha, b * d, (RamanujanSelberg.KO v r).mul_mem hb hd, by rw [e', e]; group⟩⟩

theorem isOpen_sameDoubleCoset (v : RamanujanSelberg.Pl k) (z : GL (Fin r) (v.adicCompletion k)) : IsOpen {x | SameDoubleCoset v r z x} := by
  refine isOpen_iff_forall_mem_open.2 fun x hx => ⟨(fun t => x⁻¹ * t) ⁻¹' (RamanujanSelberg.KO v r : Set _), fun t ht => ?_,
    (isOpen_localIntegralGL v).preimage (continuous_const_mul _), by simp [(RamanujanSelberg.KO v r).one_mem]⟩
  obtain ⟨a, ha, b, hb, e⟩ := hx
  exact ⟨a, ha, b * (x⁻¹ * t), (RamanujanSelberg.KO v r).mul_mem hb ht, by rw [← mul_assoc, ← mul_assoc, ← e]; group⟩

theorem decomp {h : RamanujanSelberg.G k r → ℂ} (hs : HasCompactSupport h) (v : RamanujanSelberg.Pl k)
    (hR : ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding v x) = h g) (hL : ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, h (RamanujanSelberg.finitePlaceEmbedding v x * g) = h g) :
    ∃ Q : Finset (GL (Fin r) (v.adicCompletion k)), h = fun g => ∑ y ∈ Q, RamanujanSelberg.hecke v y⁻¹ (phi v h y) g := by
  have hC : IsCompact (cpt v '' tsupport h) := hs.image (cpt_cont v)
  obtain ⟨b, -, hbf, hcov⟩ := hC.elim_finite_subcover_image (b := cpt v '' tsupport h) (c := fun z => {x | SameDoubleCoset v r z x})
    (fun z _ => isOpen_sameDoubleCoset v z) (fun z hz => Set.mem_biUnion hz ((doubleCosetSetoid₂ v r).refl z))
  let Qq : Finset (Quotient (doubleCosetSetoid₂ v r)) := hbf.toFinset.image (Quotient.mk (doubleCosetSetoid₂ v r))
  refine ⟨Qq.image Quotient.out, funext fun g => ?_⟩
  simp_rw [hecke_phi hR hL]
  rw [Finset.sum_image (fun q1 _ q2 _ e => by rw [← Quotient.out_eq q1, ← Quotient.out_eq q2, e])]
  have e2 : ∀ q ∈ Qq, (if SameDoubleCoset v r q.out (cpt v g) then h g else 0) = if q = Quotient.mk (doubleCosetSetoid₂ v r) (cpt v g) then h g else 0 := by
    intro q _
    congr 1
    apply propext
    conv_rhs => rw [← Quotient.out_eq q]
    exact (Quotient.eq (r := doubleCosetSetoid₂ v r)).symm
  rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq']
  split_ifs with hq
  · rfl
  · by_contra hne
    apply hq
    obtain ⟨z, hz, hzx⟩ := Set.mem_iUnion₂.1 (hcov ⟨g, subset_tsupport _ hne, rfl⟩)
    exact Finset.mem_image.2 ⟨z, hbf.mem_toFinset.2 hz, (Quotient.eq (r := doubleCosetSetoid₂ v r)).2 hzx⟩

end ArtinGaloisProofs.SpectralSesquilinearForm
