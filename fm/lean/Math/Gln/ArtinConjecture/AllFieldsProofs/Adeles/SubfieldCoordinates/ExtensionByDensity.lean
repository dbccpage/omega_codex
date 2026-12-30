import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.SubfieldCoordinates
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open ArtinSoluble.Z.K (padicEmb idem Induces)
open ArtinSoluble.Z.K.Ad
open ArtinSoluble.X.Katz ArtinSoluble.X.Katz.MatrixCoordinates₂
open scoped Classical
namespace ArtinAllFieldsLemmas.FourierVariablePoint

theorem ext_exists {A X Y : Type} [AddCommGroup A] [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T2Space Y] [WeaklyLocallyCompactSpace Y]
    (i : A →+ X) (d : DenseRange i) (f : A →+ Y) (h : Tendsto f (comap i (𝓝 0)) (𝓝 0)) :
    ∃ g : X →+ Y, Continuous g ∧ ∀ a, g (i a) = f a := by
  let _ : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  let _ : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace Y
  have : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace Y := CompatibilityTheory.IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace
  let _ : UniformSpace A := UniformSpace.comap i ‹_›
  have : IsUniformAddGroup A := IsUniformAddGroup.comap i
  have u : IsUniformInducing i := ⟨rfl⟩
  have c : UniformContinuous f := uniformContinuous_of_continuousAt_zero f (by
    rw [ContinuousAt, map_zero, u.isInducing.nhds_eq_comap, map_zero]
    exact h)
  have de := u.isDenseInducing d
  let g := de.extend f
  have gc : Continuous g := (uniformContinuous_uniformly_extend u d c).continuous
  have ge : ∀ a, g (i a) = f a := uniformly_extend_of_ind u d c
  refine ⟨AddMonoidHom.mk' g fun x y => ?_, gc, ge⟩
  refine d.induction_on₂ (p := fun x y => g (x + y) = g x + g y) ?_ (fun a b => ?_) x y
  · exact isClosed_eq (gc.comp continuous_add) ((gc.comp continuous_fst).add (gc.comp continuous_snd))
  · rw [← map_add, ge, ge, ge, map_add]

section
variable (K : Type) [Field K] [NumberField K]

instance instWeaklyLocallyCompactSpaceAf : WeaklyLocallyCompactSpace (ArtinGalois.Z.FiniteAdeles₈ K) :=
  have : LocallyCompactSpace (ArtinGalois.Z.FiniteAdeles₈ K) := (isCompact_integral_finiteAdeles (k := K)).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((isOpen_integral_finiteAdeles₂ (k := K)).mem_nhds (zero_mem _))
  inferInstance

theorem exists_natCast_mul_ints_mem_of_mem_nhds {U : Set (ArtinGalois.Z.FiniteAdeles₈ K)} (h : U ∈ 𝓝 0) : ∃ m : ℕ, m ≠ 0 ∧ ∀ s ∈ integralFiniteAdeles₈ K, (m : ArtinGalois.Z.FiniteAdeles₈ K) * s ∈ U := by
  have : ∀ᶠ a in 𝓝 (0 : ArtinGalois.Z.FiniteAdeles₈ K), ∀ s ∈ integralFiniteAdeles₈ K, a * s ∈ U :=
    (isCompact_integral_finiteAdeles (k := K)).eventually_forall_of_forall_eventually fun s _ =>
      continuous_mul.tendsto' ((0 : ArtinGalois.Z.FiniteAdeles₈ K), s) 0 (zero_mul _) h
  exact (tendsto_factorial.eventually this).exists.elim fun j h => ⟨_, j.factorial_ne_zero, h⟩

theorem mem_nhds_scaled (c : K) : {L : ArtinGalois.Z.FiniteAdeles₈ K | algebraMap K _ c * L ∈ integralFiniteAdeles₈ K} ∈ 𝓝 0 :=
  (isOpen_integral_finiteAdeles₂.preimage (continuous_const_mul (algebraMap K (ArtinGalois.Z.FiniteAdeles₈ K) c))).mem_nhds (by simp)

theorem padicEmb_algebraMap {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (σ : K →+* ℂ) (x : K) :
    padicEmb ι σ (algebraMap K _ x) = ι (σ x) := by
  obtain ⟨w, h, -⟩ := existsUnique_induces ι σ
  obtain ⟨e, -, he, -, hp⟩ := padicEmb_spec h
  rw [hp]
  exact he x

end

variable (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem up_exists : ∃ f : ArtinGalois.Z.FiniteAdeles₈ k →+ ArtinGalois.Z.FiniteAdeles₈ K, Continuous f ∧
    ∀ x : k, f (algebraMap k _ x) = algebraMap K _ (algebraMap k K x) := by
  refine ext_exists (algebraMap k (ArtinGalois.Z.FiniteAdeles₈ k)).toAddMonoidHom denseRange_algebraMap
    ((algebraMap K (ArtinGalois.Z.FiniteAdeles₈ K)).comp (algebraMap k K)).toAddMonoidHom ?_
  intro U hU
  obtain ⟨m, m0, hm⟩ := exists_natCast_mul_ints_mem_of_mem_nhds K hU
  refine mem_map.2 (mem_comap.2 ⟨_, mem_nhds_scaled k ((m : k)⁻¹), fun x hx => ?_⟩)
  simp only [mem_preimage, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, mem_ofPred_eq, ← map_mul] at hx
  obtain ⟨a, ha⟩ := of_alg_mem hx
  have e : x = (m : k) * a := by rw [ha, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 m0), one_mul]
  have := hm _ (alg_mem (k := K) (algebraMap (𝓞 k) (𝓞 K) a))
  rw [show ((algebraMap (𝓞 k) (𝓞 K) a : 𝓞 K) : K) = algebraMap k K a from rfl] at this
  simpa [e] using this

theorem up_spec : Continuous (up k K) ∧ ∀ x : k, up k K (algebraMap k _ x) = algebraMap K _ (algebraMap k K x) :=
  Classical.epsilon_spec (up_exists k K)

theorem continuous_up : Continuous (up k K) := (up_spec k K).1

theorem up_alg (x : k) : up k K (algebraMap k _ x) = algebraMap K _ (algebraMap k K x) := (up_spec k K).2 x

theorem up_mul (x y : ArtinGalois.Z.FiniteAdeles₈ k) : up k K (x * y) = up k K x * up k K y := by
  refine denseRange_algebraMap.induction_on₂ (p := fun x y => up k K (x * y) = up k K x * up k K y) ?_ (fun a b => ?_) x y
  · exact isClosed_eq ((continuous_up k K).comp continuous_mul)
      (((continuous_up k K).comp continuous_fst).mul ((continuous_up k K).comp continuous_snd))
  · simp only [← map_mul, up_alg]

theorem padicEmb_up {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (σ : K →+* ℂ) (x : ArtinGalois.Z.FiniteAdeles₈ k) :
    padicEmb ι σ (up k K x) = padicEmb ι (σ.comp (algebraMap k K)) x := by
  refine denseRange_algebraMap.induction_on x ?_ fun a => ?_
  · exact isClosed_eq ((continuous_padicEmb ι σ).comp (continuous_up k K)) (continuous_padicEmb ι _)
  · rw [up_alg, padicEmb_algebraMap, padicEmb_algebraMap]
    rfl

variable {k K}

theorem valuation_lt_one {w : RamanujanSelberg.Pl K} {x : k} (h : (w.under (𝓞 k)).valuation k x < 1) :
    w.valuation K (algebraMap k K x) < 1 := by
  obtain ⟨a, d, e⟩ := (w.under (𝓞 k)).exists_primeCompl_mul_eq_of_integer x h.le
  have e' : x * (d.1 : k) = (a : k) := e
  have ha : a ∈ (w.under (𝓞 k)).asIdeal := ((w.under (𝓞 k)).valuation_lt_one_iff_mem (K := k) a).1 (by
    refine lt_of_eq_of_lt ((congrArg _ e.symm).trans (map_mul _ _ _)) ?_
    exact (mul_le_of_le_one_right' ((w.under (𝓞 k)).valuation_le_one _)).trans_lt h)
  have hd : w.valuation K ((algebraMap (𝓞 k) (𝓞 K) d.1 : 𝓞 K) : K) = 1 :=
    le_antisymm (w.valuation_le_one _) (not_lt.1 fun l => d.2 ((w.valuation_lt_one_iff_mem (K := K) _).1 l))
  have hA : w.valuation K ((algebraMap (𝓞 k) (𝓞 K) a : 𝓞 K) : K) < 1 := (w.valuation_lt_one_iff_mem (K := K) _).2 ha
  rw [show ((algebraMap (𝓞 k) (𝓞 K) a : 𝓞 K) : K) = algebraMap k K x * ((algebraMap (𝓞 k) (𝓞 K) d.1 : 𝓞 K) : K) from ?_,
    map_mul, hd, mul_one] at hA
  · exact hA
  · show algebraMap k K a = algebraMap k K x * algebraMap k K d.1
    rw [← e', map_mul]

theorem isOpen_small (w : RamanujanSelberg.Pl k) (c : ArtinGalois.Z.FiniteAdeles₈ k) : IsOpen {z : ArtinGalois.Z.FiniteAdeles₈ k | val w (z - c) < 1} := by
  have : {z : ArtinGalois.Z.FiniteAdeles₈ k | val w (z - c) < 1} = (fun z => ev w (z - c)) ⁻¹' Metric.ball 0 1 := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, mem_ball_zero_iff, val_eq]
    exact Valued.toNormedField.norm_lt_one_iff.symm
  rw [this]
  exact Metric.isOpen_ball.preimage ((continuous_ev w).comp (continuous_id.sub continuous_const))

theorem up_idem (P : Set (RamanujanSelberg.Pl k)) : up k K (idem P) = idem (above K P) := by
  refine ev_ext fun w => ?_
  set c : k := if w.under (𝓞 k) ∈ P then 1 else 0 with hc
  obtain ⟨x, h1, h2⟩ := denseRange_algebraMap.exists_mem_open ((isOpen_small (w.under (𝓞 k)) (idem P)).inter
    ((isOpen_small w (up k K (idem P))).preimage (continuous_up k K))) ⟨idem P, by simp, by simp⟩
  have e0 : ev (w.under (𝓞 k)) (idem P) = algebraMap k _ c := by rw [ev_idem, hc]; split_ifs <;> simp
  have a1 : (w.under (𝓞 k)).valuation k (x - c) < 1 := by
    simp only [mem_ofPred_eq, val_eq, map_sub, e0] at h1
    rw [← v_alg, map_sub]
    exact h1
  have a2 : val w (algebraMap K _ (algebraMap k K (x - c))) < 1 := (val_alg _).trans_lt (valuation_lt_one a1)
  have a3 : val w (up k K (idem P) - algebraMap K _ (algebraMap k K c)) < 1 := by
    simp only [mem_ofPred_eq, mem_preimage, up_alg] at h2
    rw [Valuation.map_sub_swap] at h2
    refine lt_of_le_of_lt ?_ (max_lt h2 a2)
    refine le_of_eq_of_le (congrArg _ ?_) ((val w).map_add _ _)
    simp only [map_sub]
    ring
  have idm : idem P * idem P = idem P := ev_ext fun v => by rw [map_mul, ev_idem]; split_ifs <;> simp
  have sq : ev w (up k K (idem P)) * ev w (up k K (idem P)) = ev w (up k K (idem P)) := by rw [← map_mul, ← up_mul, idm]
  rw [val_eq, map_sub] at a3
  have ec : ev w (algebraMap K _ (algebraMap k K c)) = if w ∈ above K P then 1 else 0 := by
    rw [hc, show (w ∈ above K P) = (w.under (𝓞 k) ∈ P) from rfl]; split_ifs <;> simp
  rw [ec] at a3
  rw [ev_idem]
  rcases eq_or_ne (ev w (up k K (idem P))) 0 with h | h
  · rw [h] at a3 ⊢; split_ifs at a3 ⊢ <;> simp_all
  · have h' := mul_right_cancel₀ h (sq.trans (one_mul _).symm)
    rw [h'] at a3 ⊢; split_ifs at a3 ⊢ <;> simp_all

end ArtinAllFieldsLemmas.FourierVariablePoint
