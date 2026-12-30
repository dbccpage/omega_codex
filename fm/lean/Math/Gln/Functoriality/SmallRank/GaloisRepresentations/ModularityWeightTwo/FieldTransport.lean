import Gln.Functoriality.SmallRank.Statements.SerreConjecture.Ordinary
import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.OrdinaryWeightTwo
open NumberField IsDedekindDomain Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.OpenLevelForms
section
variable {F L L' : Type} [Field F] [Field L] [Field L'] [Algebra F L] [Algebra F L'] (g : L ≃ₐ[F] L')

abbrev cg : Gal(L/F) ≃* Gal(L'/F) := AlgEquiv.autCongr g

theorem cg_apply (σ : Gal(L/F)) (x : L') : cg g σ x = g (σ (g.symm x)) := rfl

theorem cg_symm (σ : Gal(L/F)) : cg g.symm (cg g σ) = σ := by
  ext x; simp

theorem cg_symm' (σ : Gal(L'/F)) : cg g (cg g.symm σ) = σ := by
  ext x; simp

theorem cg_cont : Continuous (cg g) := by
  refine continuous_of_continuousAt_one (cg g) ?_
  intro U hU
  have hU' : U ∈ 𝓝 (1 : Gal(L'/F)) := (map_one (cg g)) ▸ hU
  obtain ⟨M, fin, hM⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU'
  have fE : FiniteDimensional F (M.map g.symm.toAlgHom) :=
    (IntermediateField.intermediateFieldMap g.symm M).toLinearEquiv.finiteDimensional
  refine Filter.mem_map.2 ((krullTopology_mem_nhds_one_iff _ _ _).2 ⟨M.map g.symm.toAlgHom, fE, fun σ hσ => ?_⟩)
  apply hM
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  rw [cg_apply, hσ (g.symm x) ⟨x, hx, rfl⟩]
  simp

abbrev RingOfIntegersEquiv₂ : 𝓞 L ≃+* 𝓞 L' := RingOfIntegers.mapRingEquiv (g : L ≃+* L')

theorem OI_galois_smul (σ : Gal(L/F)) (x : 𝓞 L) : RingOfIntegersEquiv₂ g (σ • x) = cg g σ • RingOfIntegersEquiv₂ g x := by
  apply RingOfIntegers.ext
  show g (σ (x : L)) = g (σ (g.symm (g (x : L))))
  simp

theorem OI_algebraMap [NumberField F] (x : 𝓞 F) : RingOfIntegersEquiv₂ g (algebraMap (𝓞 F) (𝓞 L) x) = algebraMap (𝓞 F) (𝓞 L') x := by
  apply RingOfIntegers.ext
  show g (algebraMap F L x) = algebraMap F L' x
  simp

abbrev tI (P : Ideal (𝓞 L)) : Ideal (𝓞 L') := P.comap (RingOfIntegersEquiv₂ g.symm)

theorem cg_smul_tI (γ : Gal(L/F)) (P : Ideal (𝓞 L)) : cg g γ • tI g P = tI g (γ • P) := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap, Ideal.mem_comap, OI_galois_smul,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, map_inv, cg_symm]

theorem tI_injective : Function.Injective (tI (F := F) g) :=
  Ideal.comap_injective_of_surjective _ (RingOfIntegersEquiv₂ g.symm).surjective

theorem cg_smul_sub_mem_tI {γ : Gal(L/F)} {P : Ideal (𝓞 L)} (h : ∀ x : 𝓞 L, γ • x - x ∈ P) (y : 𝓞 L') :
    cg g γ • y - y ∈ tI g P := by
  rw [Ideal.mem_comap, map_sub, OI_galois_smul, cg_symm]
  exact h _

theorem tI_liesOver [NumberField F] {P : Ideal (𝓞 L)} {p : Ideal (𝓞 F)} (h : P.LiesOver p) : (tI g P).LiesOver p := by
  refine ⟨Ideal.ext fun x => ?_⟩
  rw [h.over]
  show algebraMap (𝓞 F) (𝓞 L) x ∈ P ↔ RingOfIntegersEquiv₂ g.symm (algebraMap (𝓞 F) (𝓞 L') x) ∈ P
  rw [OI_algebraMap]

def frT [NumberField F] {v : HeightOneSpectrum (𝓞 F)} (Φ : ArtinSatoTate.FrobAt L v) : ArtinSatoTate.FrobAt L' v where
  P := tI g Φ.P
  prime := by have := Φ.prime; exact Ideal.comap_isPrime _ _
  lies := tI_liesOver g Φ.lies
  σ := ⟨cg g Φ.σ, by
    have : (Φ.σ : Gal(L/F)) • Φ.P = Φ.P := Φ.σ.2
    rw [MulAction.mem_stabilizer_iff, cg_smul_tI, this]⟩
  frob x := by
    rw [Ideal.mem_comap, map_sub, map_pow]
    show RingOfIntegersEquiv₂ g.symm (cg g Φ.σ • x) - _ ∈ _
    rw [OI_galois_smul, cg_symm]
    exact Φ.frob _

theorem frT_sigma_eq_cg [NumberField F] {v : HeightOneSpectrum (𝓞 F)} (Φ : ArtinSatoTate.FrobAt L v) :
    ((frT g Φ).σ : Gal(L'/F)) = cg g Φ.σ := rfl

def stT {P : Ideal (𝓞 L)} {γ : Gal(L/F)} (h : γ • P = P) : MulAction.stabilizer Gal(L'/F) (tI g P) :=
  ⟨cg g γ, by rw [MulAction.mem_stabilizer_iff, cg_smul_tI, h]⟩

theorem stT_mem_inertia {P : Ideal (𝓞 L)} {γ : Gal(L/F)} (h : ∀ x : 𝓞 L, γ • x - x ∈ P) :
    γ • P = P ∧ ∀ hs : γ • P = P, stT g hs ∈ (tI g P).inertia (MulAction.stabilizer Gal(L'/F) (tI g P)) := by
  have a : γ ∈ P.inertia Gal(L/F) := h
  exact ⟨Ideal.inertia_le_stabilizer P a, fun hs y => cg_smul_sub_mem_tI g h y⟩

abbrev pb {R : Type} [Monoid R] (ρ : Gal(L'/F) →* R) : Gal(L/F) →* R := ρ.comp (cg g).toMonoidHom

theorem pb_symm_cg_apply {R : Type} [Monoid R] (ρ : Gal(L/F) →* R) (σ : Gal(L/F)) : pb g.symm ρ (cg g σ) = ρ σ := by
  show ρ (cg g.symm (cg g σ)) = _
  rw [cg_symm]

theorem isOpen_ker_pb {R : Type} [Group R] {ρ : Gal(L'/F) →* R} (h : IsOpen (ρ.ker : Set Gal(L'/F))) :
    IsOpen ((pb g ρ).ker : Set Gal(L/F)) :=
  h.preimage (cg_cont g)

theorem mem_range_pb_of_mem_range {R : Type} [Group R] (ρ : Gal(L'/F) →* R) {s : R} (h : s ∈ ρ.range) : s ∈ (pb g ρ).range := by
  obtain ⟨γ, rfl⟩ := h
  exact ⟨cg g.symm γ, by show ρ (cg g (cg g.symm γ)) = _; rw [cg_symm']⟩

theorem apply_eq_pow_det_pb_of_cycloDet {p : ℕ} {r : Gal(L'/F) →* GL (Fin 2) (ZMod p)} (h : SerreModularityOrdinary.CycloDet r) (σ : Gal(L/F)) (ζ : L)
    (hz : ζ ^ p = 1) : σ ζ = ζ ^ (pb g r σ).val.det.val := by
  have := h (cg g σ) (g ζ) (by rw [← map_pow, hz, map_one])
  rw [cg_apply, AlgEquiv.symm_apply_apply, ← map_pow] at this
  exact g.injective this
end

section
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

theorem ord_of (g : AlgebraicClosure F ≃ₐ[F] L) {A : Type} [Field A] {p : ℕ} {ρ : Gal(L/F) →* GL (Fin 2) A}
    {far : A → Prop} (h : ∀ (P : Ideal (𝓞 L)) [P.IsPrime], (p : 𝓞 L) ∈ P →
      ∃ μ : MulAction.stabilizer Gal(L/F) P →* Aˣ, SerreModularityOrdinary.OrdinaryAt ρ P μ ∧ ∃ σ, far (((μ σ) ^ 2 : Aˣ) : A)) :
    Ordinary p (pb g ρ) far := by
  intro P hm hp
  have := hm.isPrime
  have : (tI g P).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨μ, ⟨m1, X, hX⟩, σ, hσ⟩ := h (tI g P) (by rw [Ideal.mem_comap, map_natCast]; exact hp)
  refine ⟨X, fun τ hτ => (hX (stT g hτ)).1, fun τ hτ => ?_, cg g.symm σ.1, ?_, ?_⟩
  · obtain ⟨a, b⟩ := stT_mem_inertia g hτ
    show (X * ρ (stT g a).1 * X⁻¹).val 1 1 = 1
    rw [(hX (stT g a)).2, m1 _ (b a), Units.val_one]
  · apply tI_injective g
    rw [← cg_smul_tI, cg_symm']
    exact σ.2
  · show far ((X * ρ (cg g (cg g.symm σ.1)) * X⁻¹).val 1 1 ^ 2)
    rw [cg_symm', (hX σ).2]
    simpa using hσ

theorem unr_of (g : AlgebraicClosure F ≃ₐ[F] L) {A : Type} [CommRing A] {ρ : Gal(L/F) →* GL (Fin 2) A}
    {v : HeightOneSpectrum (𝓞 F)} (h : SerreModularityOrdinary.RepUnramifiedAt (L := L) ρ v) (P : Ideal (𝓞 (AlgebraicClosure F)))
    (hP : P.IsPrime) (hl : P.LiesOver v.asIdeal) (σ : Γ F) (hσ : ∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ∈ P) :
    pb g ρ σ = 1 := by
  have : (tI g P).IsPrime := Ideal.comap_isPrime _ _
  have : (tI g P).LiesOver v.asIdeal := tI_liesOver g hl
  obtain ⟨a, b⟩ := stT_mem_inertia g hσ
  exact h (tI g P) (stT g a) (b a)
end
end TotallyRealModularity.OpenLevelForms
