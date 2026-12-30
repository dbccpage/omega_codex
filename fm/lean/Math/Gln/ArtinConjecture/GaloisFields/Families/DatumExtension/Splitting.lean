import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.Frobenius
import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.Statements
set_option autoImplicit false
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob)
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum Ground CycExt LieOverSamePlace)
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.SplitUltrafilterReindexing

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9}

theorem fd_of_le {E F : Fld} (h : E ≤ F) [FiniteDimensional ℚ F] : FiniteDimensional ℚ E :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).toRingHom.injective

theorem fdF (d11 : ReflectionTowerDatum d10) : FiniteDimensional ℚ d9.F := by
  have h := d11.fin 0
  have := h.1
  exact fd_of_le h.2.1

theorem ground_props {F Ω F' : Fld} (hFΩ : F ≤ Ω) (hfd : FiniteDimensional ℚ F) (h : Ground F Ω F') :
    F ≤ F' ∧ F' ≤ Ω ∧ FiniteDimensional ℚ F' := by
  obtain ⟨m, t, h0, hm, hstep⟩ := h
  have key : ∀ i ≤ m, F ≤ t i ∧ t i ≤ Ω ∧ FiniteDimensional ℚ (t i) := by
    intro i
    induction i with
    | zero => intro _; rw [h0]; exact ⟨le_rfl, hFΩ, hfd⟩
    | succ i ih =>
      intro hi
      obtain ⟨a, -, -⟩ := ih (by omega)
      obtain ⟨hle, e, hc⟩ := hstep i (by omega)
      exact ⟨a.trans hc.1, hle, hc.2.1⟩
  exact hm ▸ key m le_rfl

theorem bad_finite (d11 : ReflectionTowerDatum d10) {g : AbsGaloisRat} (hg : g ∈ d11.gs) (r : ℕ) (hr : r ≠ 0) :
    {n | (r : Zb) ∈ d11.q g n}.Finite := by
  have := fdF d11
  have := ArtinSoluble.FrobeniusInertiaGalois₂.nf d9.F
  let I : Ideal (NumberField.RingOfIntegers d9.F) := Ideal.span {(r : NumberField.RingOfIntegers d9.F)}
  have hI : I ≠ ⊥ := by
    simp only [I, ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast hr
  have : Finite (NumberField.RingOfIntegers d9.F ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI
  have : Finite (Ideal (NumberField.RingOfIntegers d9.F ⧸ I)) :=
    Finite.of_injective (fun J : Ideal (NumberField.RingOfIntegers d9.F ⧸ I) => (J : Set (NumberField.RingOfIntegers d9.F ⧸ I)))
      SetLike.coe_injective
  let f : ℕ → Ideal (NumberField.RingOfIntegers d9.F ⧸ I) :=
    fun n => ((d11.q g n).under (NumberField.RingOfIntegers d9.F)).map (Ideal.Quotient.mk I)
  refine Set.Finite.of_finite_image (f := f) (Set.toFinite _) ?_
  have key : ∀ n, (r : Zb) ∈ d11.q g n →
      Ideal.comap (Ideal.Quotient.mk I) (f n) = (d11.q g n).under (NumberField.RingOfIntegers d9.F) := by
    intro n hn
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    refine sup_eq_left.2 ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    exact (ArtinSoluble.FrobeniusInertiaGalois₂.nat_mem_under d9.F _ r).2 hn
  intro a ha b hb hab
  have e : LieOverSamePlace d9.F (d11.q g a) (d11.q g b) := by
    unfold LieOverSamePlace
    rw [← key a ha, ← key b hb]
    exact congrArg _ hab
  exact (d11.dist g hg g hg a b e).2

theorem fix_eventually (d11 : ReflectionTowerDatum d10) {g : AbsGaloisRat} (hg : g ∈ d11.gs) (T : Set Qb) (hT : T.Finite)
    (hTΩ : ∀ t ∈ T, t ∈ d10.Ω) :
    ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ∀ h ∈ DecompositionGroupAt (d11.q g n) ⊓ Gal d9.F, ∀ t ∈ T, h t = t := by
  have := fdF d11
  have := ArtinSoluble.FrobeniusInertiaGalois₂.nf d9.F
  have : Finite T := hT.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let N : Fld := d9.F ⊔ IntermediateField.adjoin ℚ T
  have : FiniteDimensional ℚ N := inferInstance
  have hNΩ : N ≤ d10.Ω := sup_le d10.hΩ.1 (IntermediateField.adjoin_le_iff.2 hTΩ)
  obtain ⟨r, hr0, hr⟩ := ArtinSoluble.FrobeniusInertiaGalois₂.ram_finite N
  have ev1 : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, (r : Zb) ∉ d11.q g n :=
    Filter.hyperfilter_le_cofinite (Filter.eventually_cofinite.2 (by simpa using bad_finite d11 hg r hr0))
  have ev2 : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ∀ t ∈ T, t ∈ d11.Fn n := by
    have h : ∀ᶠ n in Filter.atTop, ∀ t ∈ T, t ∈ d11.Fn n := (Filter.eventually_all_finite hT).2 fun t _ => by
      obtain ⟨m, hm⟩ := d11.exh t
      exact Filter.eventually_atTop.2 ⟨m, fun n hn => d11.mono hn hm⟩
    rw [← Nat.cofinite_eq_atTop] at h
    exact Filter.hyperfilter_le_cofinite h
  filter_upwards [ev1, ev2] with n h1 h2
  intro h hh t ht
  obtain ⟨hmax, -, hfr⟩ := d11.frob g hg n
  have := hmax
  obtain ⟨φ, hφ⟩ := ArtinSoluble.FrobeniusInertiaGalois₂.exists_frob d9.F (d11.q g n)
  obtain ⟨j, i, hi, m, hm, rfl⟩ :=
    ArtinSoluble.FrobeniusInertiaGalois₂.cyc N le_sup_left hφ (Subgroup.mem_inf.1 hh).2 (Subgroup.mem_inf.1 hh).1
  have tN : t ∈ N := (le_sup_right : IntermediateField.adjoin ℚ T ≤ N) (IntermediateField.subset_adjoin ℚ T ht)
  have hrefl := (d11.refl g hg).1
  have gfix : ∀ x ∈ N, g x = x := fun x hx =>
    (ArtinSoluble.FrobeniusInertiaGalois₂.mem_Gal.1 hrefl.2.1) x ((le_sup_right : d10.Ω ≤ d9.K ⊔ d10.Ω) (hNΩ hx))
  have NFn : N ≤ d11.Fn n := sup_le (d11.fin n).2.1 (IntermediateField.adjoin_le_iff.2 h2)
  have φfix : ∀ x ∈ N, φ x = x := fun x hx => by
    have e := (hfr φ hφ x (NFn hx)).trans (gfix x hx)
    calc φ x = φ (φ⁻¹ x) := by rw [e]
      _ = x := by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  have pow_degree_mem_gal_of_step : ∀ k : ℕ, ∀ x ∈ N, (φ ^ k) x = x := by
    intro k
    induction k with
    | zero => intro x _; rfl
    | succ k ih => intro x hx; rw [pow_succ, AlgEquiv.mul_apply, φfix x hx, ih x hx]
  have ifix : i t = t := ArtinSoluble.FrobeniusInertiaGalois₂.mem_Gal.1 (hr _ h1 (Subgroup.mem_inf.1 hi).1) t tN
  have mfix : m t = t := ArtinSoluble.FrobeniusInertiaGalois₂.mem_Gal.1 hm t tN
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mfix, ifix, pow_degree_mem_gal_of_step j t tN]

theorem fix_of_gens {h : AbsGaloisRat} {F' : Fld} {S : Set Qb} (hS : IntermediateField.adjoin ℚ S = F')
    (hfix : ∀ s ∈ S, h s = s) : h ∈ Gal F' := by
  have hle : IntermediateField.adjoin ℚ S ≤ IntermediateField.fixedField (Subgroup.zpowers h) :=
    IntermediateField.adjoin_le_iff.2 fun s hs => (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
      have hm : h ∈ MulAction.stabilizer AbsGaloisRat s := MulAction.mem_stabilizer_iff.2 (hfix s hs)
      exact MulAction.mem_stabilizer_iff.1 (zpow_mem hm k)
  refine (IntermediateField.mem_fixingSubgroup_iff F' h).2 fun x hx => ?_
  rw [← hS] at hx
  exact ((IntermediateField.mem_fixedField_iff _ _).1 (hle hx)) h (Subgroup.mem_zpowers h)

theorem split : ArtinGaloisProofs.rks_one.Split := by
  unfold ArtinGaloisProofs.rks_one.Split
  intro B Δ D₀ A₀ hGr hF F' hG
  obtain ⟨hD, -, -⟩ := hGr
  obtain ⟨-, -, -, -, -, -, -, -, gg, hgg, hev⟩ := hD
  have hFd : FiniteDimensional ℚ Δ.d9.F := fdF Δ.d11
  obtain ⟨-, hF'Ω, hF'd⟩ := ground_props Δ.d10.hΩ.1 hFd hG
  obtain ⟨S, hS⟩ : F'.FG := IntermediateField.essFiniteType_iff.1 inferInstance
  let T : Set Qb := {y | ∃ σ ∈ Gal Δ.d9.F, ∃ s ∈ (S : Set Qb), y = σ s}
  have hT : T.Finite := by
    refine (Set.Finite.biUnion S.finite_toSet fun s _ => (minpoly ℚ s).rootSet_finite Qb).subset ?_
    rintro _ ⟨σ, -, s, hs, rfl⟩
    refine Set.mem_biUnion hs ?_
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral s), ?_⟩
    rw [show σ s = (σ : Qb →ₐ[ℚ] Qb) s from rfl, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hTΩ : ∀ t ∈ T, t ∈ Δ.d10.Ω := by
    rintro _ ⟨σ, hσ, s, hs, rfl⟩
    have : s ∈ F' := hS ▸ IntermediateField.subset_adjoin ℚ _ hs
    exact Δ.d10.hΩ.2.1 σ hσ s (hF'Ω this)
  have hall : ∀ i, ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ∀ h ∈ DecompositionGroupAt (Δ.d11.q (gg i) n) ⊓ Gal Δ.d9.F, ∀ t ∈ T, h t = t :=
    fun i => fix_eventually Δ.d11 (hgg i) T hT hTΩ
  filter_upwards [hev, Filter.eventually_all.2 hall] with n hn hn2
  intro i P hP h hh
  obtain ⟨σ, hσ, rfl⟩ := hn.1 i P hP
  rw [hF] at hh
  obtain ⟨hD1, hG1⟩ := Subgroup.mem_inf.1 hh
  have hh' : σ⁻¹ * h * σ ∈ DecompositionGroupAt (Δ.d11.q (gg i) n) ⊓ Gal Δ.d9.F := by
    refine Subgroup.mem_inf.2 ⟨?_, mul_mem (mul_mem (inv_mem hσ) hG1) hσ⟩
    have e : h • σ • Δ.d11.q (gg i) n = σ • Δ.d11.q (gg i) n := hD1
    show (σ⁻¹ * h * σ) • Δ.d11.q (gg i) n = Δ.d11.q (gg i) n
    rw [mul_smul, mul_smul, e, inv_smul_smul]
  refine fix_of_gens hS fun s hs => ?_
  have hmem : σ⁻¹ s ∈ T := ⟨σ⁻¹, inv_mem hσ, s, hs, rfl⟩
  have e := hn2 i _ hh' _ hmem
  have e1 : σ (σ⁻¹ s) = s := by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e1] at e
  calc h s = σ (σ⁻¹ (h s)) := by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
    _ = σ (σ⁻¹ s) := by rw [e]
    _ = s := e1

end ArtinGaloisProofs.SplitUltrafilterReindexing
