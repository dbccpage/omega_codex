import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.PlacesAbove
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.QuadraticSteps
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.DescentQuadraticField
open ArtinGalois.Fam ArtinGalois.Fam.HeckePolysInterpolate
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob)

variable {B : Base} {D : Datum B} (A : F0 D)

theorem mem_gal_F_of_mem_gal_K₂ (D : Datum B) {g : AbsGaloisRat} (h : g ∈ Gal D.K) : g ∈ Gal D.F :=
  IntermediateField.fixingSubgroup_antitone D.hFK h

theorem omega_one : A.ω 1 = 1 := by
  have h := A.ωmul 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  rcases A.ωpm 1 with e | e
  · exact e
  · rw [e] at h; norm_num at h

theorem omega_inv {g : AbsGaloisRat} (hg : g ∈ Gal D.F) : A.ω g⁻¹ = A.ω g := by
  have h := A.ωmul g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, omega_one] at h
  rcases A.ωpm g with e | e <;> rcases A.ωpm g⁻¹ with e' | e' <;> rw [e, e'] at h ⊢ <;> norm_num at h

theorem omega_sq {g : AbsGaloisRat} (hg : g ∈ Gal D.F) : A.ω (g * g) = 1 := by
  rw [A.ωmul g hg g hg]
  rcases A.ωpm g with e | e <;> rw [e] <;> norm_num

include A in
theorem conj_mem_gal_K₂ {g h : AbsGaloisRat} (hg : g ∈ Gal D.F) (hh : h ∈ Gal D.K) : g * h * g⁻¹ ∈ Gal D.K := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  show g (h (g⁻¹ x)) = x
  rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ (A.gal _ (inv_mem hg) x hx)]
  exact g.apply_symm_apply x

def GaloisInterKerOmega : Subgroup AbsGaloisRat where
  carrier := {g | g ∈ Gal D.K ∧ A.ω g = 1}
  one_mem' := ⟨one_mem _, omega_one A⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by rw [A.ωmul a (mem_gal_F_of_mem_gal_K₂ D ha.1) b (mem_gal_F_of_mem_gal_K₂ D hb.1), ha.2, hb.2, mul_one]⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by rw [omega_inv A (mem_gal_F_of_mem_gal_K₂ D ha.1), ha.2]⟩

def K2 : Fld := IntermediateField.fixedField (GaloisInterKerOmega A)

theorem gal_Kt_le : Gal A.TildeCompositumField ≤ GaloisInterKerOmega A := fun g hg => by
  have h : g ∈ Gal D.K ⊓ Gal A.Mt := by
    rw [F0.TildeCompositumField] at hg
    exact ⟨IntermediateField.fixingSubgroup_antitone le_sup_left hg, IntermediateField.fixingSubgroup_antitone le_sup_right hg⟩
  exact ⟨h.1, ((A.hMt g).1 h.2).2.2⟩

theorem finiteDimensional_Kt : FiniteDimensional ℚ A.TildeCompositumField := by
  haveI := A.finiteDimensional_Mt
  unfold F0.TildeCompositumField
  infer_instance

theorem gal_K2 (g : AbsGaloisRat) : g ∈ Gal (K2 A) ↔ g ∈ Gal D.K ∧ A.ω g = 1 := by
  haveI := finiteDimensional_Kt A
  have ho : IsOpen ((GaloisInterKerOmega A : Subgroup AbsGaloisRat) : Set AbsGaloisRat) :=
    Subgroup.isOpen_mono (gal_Kt_le A) (IntermediateField.fixingSubgroup_isOpen A.TildeCompositumField)
  have h : (K2 A).fixingSubgroup = GaloisInterKerOmega A :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨GaloisInterKerOmega A, Subgroup.isClosed_of_isOpen _ ho⟩
  show g ∈ (K2 A).fixingSubgroup ↔ _
  rw [h]
  rfl

theorem K_le : D.K ≤ K2 A := fun x hx => by
  rintro ⟨g, hg⟩
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg.1 x hx

theorem K2_le : K2 A ≤ A.TildeCompositumField := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup A.TildeCompositumField]
  exact fun x hx g => hx ⟨g.1, gal_Kt_le A g.2⟩

theorem nf_K2 : NumberField (K2 A) := by
  haveI := finiteDimensional_Kt A
  exact { to_charZero := inferInstance,
          to_finiteDimensional := Module.Finite.of_injective (IntermediateField.inclusion (K2_le A)).toLinearMap
            (IntermediateField.inclusion_injective (K2_le A)) }

theorem kF_le_K_of_datum : D.kF ≤ D.K := kF_le D

theorem mid_K : A.Mid D.K := by
  obtain ⟨g, hg, h1, h2⟩ := A.onto 1 1 (Or.inl rfl)
  exact ⟨⟨kF_le D, g, hg, h1, h2⟩, by unfold F0.TildeCompositumField; exact le_sup_left⟩

theorem mid_K2 : A.Mid (K2 A) := by
  obtain ⟨g, hg, h1, h2⟩ := A.onto 1 1 (Or.inl rfl)
  exact ⟨⟨(kF_le D).trans (K_le A), g, (gal_K2 A g).2 ⟨hg, h2⟩, h1, h2⟩, K2_le A⟩

theorem gal_stable {g : AbsGaloisRat} (hg : g ∈ Gal D.F) : ∀ x ∈ K2 A, g x ∈ K2 A := fun x hx => by
  rintro ⟨h, hh⟩
  have hc : g⁻¹ * h * g ∈ GaloisInterKerOmega A := by
    refine ⟨by simpa using conj_mem_gal_K₂ A (inv_mem hg) hh.1, ?_⟩
    rw [A.ωmul _ (mul_mem (inv_mem hg) (mem_gal_F_of_mem_gal_K₂ D hh.1)) _ hg, A.ωmul _ (inv_mem hg) _ (mem_gal_F_of_mem_gal_K₂ D hh.1),
      omega_inv A hg, hh.2, mul_one, ← A.ωmul _ hg _ hg, omega_sq A hg]
  have h1 : g⁻¹ (h (g x)) = x := hx ⟨_, hc⟩
  show h (g x) = g x
  conv_rhs => rw [← h1]
  exact (g.apply_symm_apply _).symm

theorem cyc_K2 : ArtinGalois.Data.CycExt 2 D.K (K2 A) := by
  haveI := nf_K2 A
  obtain ⟨τ, hτ, -, hω⟩ := A.onto 0 (-1) (Or.inr rfl)
  refine ⟨K_le A, inferInstance, ?_, fun g hg => gal_stable A (mem_gal_F_of_mem_gal_K₂ D hg), τ, hτ, fun g hg => ?_⟩
  · have h3 : IntermediateField.relfinrank D.K (K2 A) = (Gal (K2 A)).relIndex (Gal D.K) := TotallyRealFunctoriality.QuadraticStepLifting.rf (K_le A)
    have h4 : (Gal (K2 A)).relIndex (Gal D.K) = 2 := by
      refine Subgroup.index_eq_two_iff.2 ⟨⟨τ, hτ⟩, fun b => ?_⟩
      simp only [Subgroup.mem_subgroupOf, gal_K2]
      have hm : A.ω ((b : AbsGaloisRat) * τ) = - A.ω b := by
        rw [A.ωmul _ (mem_gal_F_of_mem_gal_K₂ D b.2) _ (mem_gal_F_of_mem_gal_K₂ D hτ), hω]; ring
      rcases A.ωpm b with e | e <;> simp [hm, e, mul_mem b.2 hτ, b.2]
    rw [← IntermediateField.finrank_bot_mul_relfinrank (K_le A), h3, h4, mul_comm]
  · rcases A.ωpm g with e | e
    · refine ⟨0, fun x hx => ?_⟩
      rw [pow_zero]
      exact hx ⟨g, hg, e⟩
    · refine ⟨1, fun x hx => ?_⟩
      rw [pow_one]
      have hc : τ⁻¹ * g ∈ GaloisInterKerOmega A := ⟨mul_mem (inv_mem hτ) hg, by
        rw [A.ωmul _ (inv_mem (mem_gal_F_of_mem_gal_K₂ D hτ)) _ (mem_gal_F_of_mem_gal_K₂ D hg), omega_inv A (mem_gal_F_of_mem_gal_K₂ D hτ), hω, e]; norm_num⟩
      have h1 : τ⁻¹ (g x) = x := hx ⟨_, hc⟩
      conv_rhs => rw [← h1]
      exact (τ.apply_symm_apply _).symm

theorem frob_K2 [NumberField (K2 A)] (w : RamanujanSelberg.Pl D.K) (P : Ideal Zb) (f : AbsGaloisRat) (hl : Lies P w) (hf : IsFrob D.K P f) :
    ∃ w' : RamanujanSelberg.Pl (K2 A), Lies P w' ∧ ((B.p : 𝓞 D.K) ∉ w.asIdeal → (B.p : 𝓞 (K2 A)) ∉ w'.asIdeal) ∧
      (A.ω f = 1 → IsFrob (K2 A) P f ∧ LiesOverWithResidueDegree w' w 1) ∧ (A.ω f = -1 → IsFrob (K2 A) P (f ^ 2) ∧ LiesOverWithResidueDegree w' w 2) := by
  obtain ⟨hP, hw⟩ := hl
  let w' : RamanujanSelberg.Pl (K2 A) := TotallyRealModularity.pl (K2 A) P hP
  have hw' : P.under (𝓞 (K2 A)) = w'.asIdeal := rfl
  have hu : ArtinGaloisProofs.b1_b91.IsUnramifiedExtensionAt D.K (K2 A) P := fun g hg => by
    refine (gal_K2 A g).2 ⟨hg.2, ?_⟩
    have h := A.unr P hP ⟨hg.1, mem_gal_F_of_mem_gal_K₂ D hg.2⟩
    exact (gal_Kt_le A h).2
  have hpow : ∀ g ∈ Gal D.K, g ^ 2 ∈ Gal (K2 A) := fun g hg =>
    (gal_K2 A _).2 ⟨pow_mem hg 2, by rw [pow_two]; exact omega_sq A (mem_gal_F_of_mem_gal_K₂ D hg)⟩
  have key := ArtinGaloisProofs.b1_b91.frob_up Nat.prime_two (cyc_K2 A) hpow hP hu hf
  have hn : ∀ e, GaloisComparison.qq (K2 A) P = GaloisComparison.qq D.K P ^ e → LiesOverWithResidueDegree w' w e := fun e he => by
    refine ⟨⟨P, hP, hw', hw⟩, ?_⟩
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply, ← hw, ← hw']
    exact he
  refine ⟨w', ⟨hP, hw'⟩, fun hp hp' => hp ?_, fun h => ?_, fun h => ?_⟩
  · rw [← hw, Ideal.under_def, Ideal.mem_comap, map_natCast]
    rw [← hw', Ideal.under_def, Ideal.mem_comap, map_natCast] at hp'
    exact hp'
  · have hd : ArtinGaloisProofs.b1_b91.dg (K2 A) 2 f = 1 := if_pos ((gal_K2 A f).2 ⟨hf.1, h⟩)
    rw [hd] at key
    refine ⟨?_, hn 1 key.1⟩
    have := key.2
    rwa [pow_one] at this
  · have hd : ArtinGaloisProofs.b1_b91.dg (K2 A) 2 f = 2 := if_neg fun hh => by
      rw [((gal_K2 A f).1 hh).2] at h; norm_num at h
    rw [hd] at key
    exact ⟨key.2, hn 2 key.1⟩

theorem eq_of_over_self {F : Fld} {v v' : RamanujanSelberg.Pl F} (h : PlaceLiesAbove v' v) : v' = v := by
  obtain ⟨P, -, h1, h2⟩ := h
  exact HeightOneSpectrum.ext (h1.symm.trans h2)

theorem over_refl {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F) : PlaceLiesAbove v v := by
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over F v
  exact ⟨P, hP, e, e⟩

theorem completion_extension_over_id {F : Fld} [NumberField F] (h : F ≤ F) {v v' : RamanujanSelberg.Pl F} (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf v'))
    (he : EOv h e) : v' = v ∧ ∀ (hv : v' = v) (b : (LocalCorrespondence.lf v').K), e.nm b = hv ▸ b := by
  have hf : ∀ a : F, e.f (algebraMap F (v.adicCompletion F) a) = algebraMap F (v'.adicCompletion F) a := fun a => he a
  have hvv : v' = v := by
    refine (HeightOneSpectrum.ext (v.isMaximal.eq_of_le v'.isPrime.ne_top fun a ha => ?_)).symm
    have h1 : Valued.v (algebraMap F (v.adicCompletion F) (a : F)) < 1 := by
      rw [WeilDeligneTheory.F.val_alg v]
      exact (v.valuation_lt_one_iff_mem (K := F) a).2 ha
    have h2 := (e.cont.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (Valued.toNormedField.norm_lt_one_iff.2 h1))
    rw [map_zero] at h2
    have h3 : Tendsto (fun n => (algebraMap F (v'.adicCompletion F) (a : F)) ^ n) atTop (𝓝 0) :=
      h2.congr fun n => by
        show e.f (_ ^ n) = _
        exact (map_pow e.f _ n).trans (congrArg (· ^ n) (hf a))
    have h4 := Valued.toNormedField.norm_lt_one_iff.1 (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 h3)
    rw [WeilDeligneTheory.F.val_alg v'] at h4
    exact (v'.valuation_lt_one_iff_mem (K := F) a).1 h4
  refine ⟨hvv, fun hv b => ?_⟩
  subst hv
  have hid : e.f = RingHom.id _ := RingHom.ext fun y => congrFun (ArtinGaloisProofs.e_deg.eq_on (f := fun y => e.f y) (g := fun y => y) e.cont continuous_id hf) y
  show @Algebra.norm (LocalCorrespondence.lf v').K (LocalCorrespondence.lf v').K _ _ e.f.toAlgebra b = b
  have halg : (e.f.toAlgebra : Algebra (LocalCorrespondence.lf v').K (LocalCorrespondence.lf v').K) = Algebra.id _ := by
    rw [hid]; exact Algebra.algebra_ext _ _ fun _ => rfl
  rw [halg]
  rw [Algebra.norm_self]
  rfl

def lies (D : Datum B) (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h2 : D.kF ≤ K2)
    (hr : Reach K1 K2) : DatumLiesOver (D.noR K1 h1) (D.noR K2 h2) where
  hF := le_refl D.F
  reach := hr
  hP v' := ⟨fun h => ⟨v', h, over_refl (F := D.F) v'⟩, fun ⟨v, hv, ho⟩ => (eq_of_over_self (F := D.F) ho).symm ▸ hv⟩
  ρ i := i.elim0
  hR := Filter.Eventually.of_forall fun n =>
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  ν := MonoidHom.id (WeightGroup (D.noR K1 h1) × Dg (D.noR K1 h1))
  cont := continuous_id
  νW := fun ⟨v', hv'⟩ ⟨v, hv⟩ e he x' x hx => by
    obtain ⟨hvv, hnm⟩ := completion_extension_over_id (F := D.F) _ e he
    subst hvv
    rw [hnm rfl] at hx
    have : x' = x := Units.ext (Subtype.ext hx)
    subst this
    rfl
  νD z := Prod.ext rfl (Subsingleton.elim (α := Dg (D.noR K1 h1)) _ _)

theorem lies_sm_apply (D : Datum B) (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h2 : D.kF ≤ K2)
    (hr : Reach K1 K2) (c : Coef B) (s : WeightDiamondIwasawaAlgebra (D.noR K2 h2) c) : (lies D K1 K2 h1 h2 hr).sm c s = s := by
  show iwasawaAlgebraMap (RingHom.id c.O) (MonoidHom.id (WeightGroup (D.noR K2 h2) × Dg (D.noR K2 h2))) continuous_id s = s
  unfold iwasawaAlgebraMap
  simp only [RingHom.coe_comp, Function.comp_apply, ArtinSoluble.Iwasawa.mapCoeff_id]
  exact ArtinSoluble.Iwasawa.push_id s

end ArtinGaloisProofs.DescentQuadraticField
