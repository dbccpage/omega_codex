import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasureDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation
noncomputable section
namespace ArtinAllFields.Kron.RestrictionOfScalars
open NumberField Filter Topology IsDedekindDomain
open ArtinSoluble.Z.K (Af Pl idem)
open ArtinSoluble.Z.K.Ad

theorem extend_hom {A G H : Type} [AddCommGroup A] [AddCommGroup G] [AddCommGroup H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalAddGroup G] [IsTopologicalAddGroup H] [T2Space H] [LocallyCompactSpace H] (i : A →+ G) (d : DenseRange i) (f : A →+ H)
    (h : Tendsto f ((𝓝 0).comap i) (𝓝 0)) : ∃ F : G →+ H, Continuous F ∧ ∀ a, F (i a) = f a := by
  let _ := IsTopologicalAddGroup.rightUniformSpace G
  let _ := IsTopologicalAddGroup.rightUniformSpace H
  have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup H := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace H := CompatibilityTheory.IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace
  let _ : UniformSpace A := .comap i inferInstance
  have u : IsUniformInducing i := ⟨rfl⟩
  have : IsUniformAddGroup A := u.isUniformAddGroup i
  have hf : UniformContinuous f := uniformContinuous_of_tendsto_zero (by rwa [u.isInducing.nhds_eq_comap, map_zero])
  obtain ⟨F, c, e⟩ : ∃ F : G → H, Continuous F ∧ ∀ a, F (i a) = f a :=
    ⟨_, (uniformContinuous_uniformly_extend u d hf).continuous, uniformly_extend_of_ind u d hf⟩
  refine ⟨.mk' F fun x y => ?_, c, e⟩
  exact d.induction_on₂ (p := fun x y => F (x + y) = F x + F y) (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a b => by rw [← map_add, e, e, e, map_add]) x y

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]

theorem exists_ex (f : K →+ E) : ∃ F : Af K →+ Af E, Continuous F ∧ ∀ a, F (algebraMap K _ a) = algebraMap E _ (f a) := by
  have : LocallyCompactSpace (Af E) :=
    isCompact_integral_finiteAdeles.locallyCompactSpace_of_mem_nhds_of_addGroup (isOpen_integral_finiteAdeles₂.mem_nhds (integralFiniteAdeles₈ E).zero_mem)
  have ab : ∀ {S U : Set (Af E)}, IsCompact S → U ∈ 𝓝 0 → ∃ m : ℕ, m ≠ 0 ∧ ∀ s ∈ S, m • s ∈ U := fun {S U} c h => by
    obtain ⟨m, m0, H⟩ := absorb (n := Unit) (U := (· ()) ⁻¹' U) (isCompact_univ_pi fun _ => c) ((continuous_apply ()).continuousAt h)
    exact ⟨m, m0, fun s hs => H (fun _ => s) fun _ _ => hs⟩
  refine extend_hom (algebraMap K (Af K)).toAddMonoidHom denseRange_algebraMap ((algebraMap E (Af E)).toAddMonoidHom.comp f) ?_
  generalize (algebraMap E (Af E)).toAddMonoidHom.comp f = g
  intro U hU
  obtain ⟨m, m0, hm⟩ := ab isCompact_integral_finiteAdeles hU
  let g' : 𝓞 K →+ Af E := g.comp (algebraMap (𝓞 K) K).toAddMonoidHom
  obtain ⟨r, r0, hr⟩ := ab (Set.finite_range fun i => g' (RingOfIntegers.basis K i)).isCompact (isOpen_integral_finiteAdeles₂.mem_nhds (integralFiniteAdeles₈ E).zero_mem)
  have h1 : ∀ a, r • g' a ∈ integralFiniteAdeles₈ E := fun a => by
    rw [← (RingOfIntegers.basis K).sum_repr a, map_sum, Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [map_zsmul, smul_comm]; exact zsmul_mem (hr _ ⟨i, rfl⟩) _
  refine ⟨(algebraMap K (Af K) (m * r : K)⁻¹ * ·) ⁻¹' integralFiniteAdeles₈ K, (isOpen_integral_finiteAdeles₂.preimage (continuous_const_mul _)).mem_nhds (by simp), fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := of_alg_mem (x := (m * r : K)⁻¹ * x) (by rw [map_mul]; exact hx)
  have : x = m • r • (a : K) := by rw [ha, nsmul_eq_mul, nsmul_eq_mul]; field_simp
  rw [Set.mem_preimage, this, map_nsmul, map_nsmul]
  exact hm _ (h1 a)

def ex (f : K →+ E) : Af K →+ Af E := (exists_ex f).choose
@[fun_prop] theorem continuous_ex (f : K →+ E) : Continuous (ex f) := (exists_ex f).choose_spec.1
@[simp] theorem ex_alg (f : K →+ E) (a) : ex f (algebraMap K _ a) = algebraMap E _ (f a) := (exists_ex f).choose_spec.2 a

theorem eq_of_alg {f g : Af K → Af E} (h : ∀ a, f (algebraMap K _ a) = g (algebraMap K _ a)) (hf : Continuous f := by fun_prop)
    (hg : Continuous g := by fun_prop) : ∀ y, f y = g y :=
  congrFun (denseRange_algebraMap.equalizer hf hg (funext h))

theorem idem_compl (P : Set (Pl K)) : idem Pᶜ = 1 - idem P := ev_ext fun w => by
  by_cases h : w ∈ P <;> simp [ev_idem, h]
theorem idem_sq (P : Set (Pl K)) : idem P * idem P = idem P := ev_ext fun w => by
  by_cases h : w ∈ P <;> simp [ev_idem, h]

variable [Algebra E K]

variable (K) in
def up : Af E →+* Af K where
  toFun := ex (algebraMap E K).toAddMonoidHom
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by simpa using ex_alg (algebraMap E K).toAddMonoidHom 1
  map_mul' x := by
    have k := continuous_ex (algebraMap E K).toAddMonoidHom
    refine eq_of_alg (fun a => ?_) (k.comp (continuous_const_mul _)) (k.const_mul _)
    revert x
    refine eq_of_alg (fun c => ?_) (k.comp (continuous_mul_const _)) (k.mul_const _)
    rw [← map_mul, ex_alg]; simp
@[fun_prop] theorem continuous_up : Continuous (up (E := E) K) := continuous_ex _
@[simp] theorem up_alg (a : E) : up K (algebraMap E (Af E) a) = algebraMap K _ (algebraMap E K a) := ex_alg _ a

def adelicExtension (f : K →ₗ[E] E) : Af K →+ Af E := ex f.toAddMonoidHom
@[fun_prop] theorem continuous_adelicExtension (f : K →ₗ[E] E) : Continuous (adelicExtension f) := continuous_ex _
@[simp] theorem adelicExtension_algebraMap (f : K →ₗ[E] E) (a) : adelicExtension f (algebraMap K _ a) = algebraMap E _ (f a) := ex_alg _ a

theorem adelicExtension_mul (f : K →ₗ[E] E) (x : Af E) : ∀ y, adelicExtension f (up K x * y) = x * adelicExtension f y := by
  have k := continuous_adelicExtension f
  refine eq_of_alg (fun a => ?_) (k.comp (continuous_const_mul _)) (k.const_mul _)
  revert x
  refine eq_of_alg (fun c => ?_) (k.comp (continuous_up.mul_const _)) (continuous_mul_const _)
  rw [up_alg, ← map_mul, adelicExtension_algebraMap, adelicExtension_algebraMap, ← Algebra.smul_def, map_smul, smul_eq_mul, map_mul]

theorem up_idem (T : Set (Pl E)) : up K (idem T) = idem (above K T) := ev_ext fun w => by
  let v : Pl E := w.under (𝓞 E)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hw : w ∈ above K T ↔ v ∈ T := ⟨fun ⟨u, h, e⟩ => (HeightOneSpectrum.ext e : v = u) ▸ h, fun h => ⟨v, h, rfl⟩⟩
  have key : ∀ T : Set (Pl E), v ∉ T → ev w (up K (idem T)) = 0 := fun T hT => by
    obtain ⟨m, hm, m0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have m1 : (m : E) ≠ 0 := by simpa using m0
    have h := of_dense denseRange_algebraMap ((isClopen_v v m1).2.preimage (continuous_ev v))
      ((isClopen_v w ((map_ne_zero (algebraMap E K)).2 m1)).1.preimage ((continuous_ev w).comp continuous_up)) (fun a ha => by
        change val v _ ≤ _ at ha
        change val w (up K _) ≤ _
        rw [val_alg] at ha
        rw [up_alg, val_alg, ← HeightOneSpectrum.valuation_liesOver K v w, ← HeightOneSpectrum.valuation_liesOver K v w]
        gcongr) (a := idem T) (by simp [ev_idem, hT])
    have i : IsIdempotentElem (ev w (up K (idem T))) := (IsIdempotentElem.map (idem_sq T) _).map _
    refine (IsIdempotentElem.iff_eq_zero_or_one.1 i).resolve_right fun e => ?_
    have lt : w.valuation K (algebraMap E K m) < 1 := (w.valuation_lt_one_iff_mem (K := K) (algebraMap (𝓞 E) (𝓞 K) m)).2 hm
    exact lt.not_ge (by simpa [e] using h)
  by_cases h : v ∈ T
  · have := key Tᶜ (not_not.2 h)
    simp only [idem_compl, map_sub, map_one, sub_eq_zero] at this
    simp [← this, ev_idem, hw, h]
  · simp [key T h, ev_idem, hw, h]

theorem up_idem_compl (T : Set (Pl E)) : up K (idem Tᶜ) = idem (above K T)ᶜ := by simp [idem_compl, up_idem]

theorem eq_zero_of_trace {y : Af K} (h : ∀ a : K, adelicExtension (Algebra.trace E K) (algebraMap K _ a * y) = 0) : y = 0 := by
  let b := Module.finBasis E K
  have : ∀ y : Af K, y = ∑ i, up K (adelicExtension (Algebra.trace E K) (algebraMap K _ (b i) * y)) * algebraMap K _ (b.traceDual i) := by
    refine eq_of_alg (fun a => ?_) continuous_id (continuous_finset_sum _ fun i _ =>
      (continuous_up.comp' ((continuous_adelicExtension _).comp' (continuous_const_mul _))).mul_const _)
    simp only [← map_mul, adelicExtension_algebraMap, up_alg, ← map_sum]
    congr 1
    simpa [Algebra.smul_def, mul_comm a] using (b.traceDual.sum_repr a).symm
  simpa [h] using this y

end ArtinAllFields.Kron.RestrictionOfScalars
