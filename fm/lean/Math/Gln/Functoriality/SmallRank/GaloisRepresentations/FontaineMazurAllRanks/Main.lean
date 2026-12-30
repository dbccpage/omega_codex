import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.CyclotomicTower
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclicAutomorphicInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.InductionCuspidality.TensorReducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.FrobeniusAndRoots
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.HalfIntegralExponentCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.BrauerData
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.MatchingFunction
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.AttachedRepresentationMatching
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.BrauerDataLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.MackeyFormula
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.MatchingUnderInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.TwistByHeckeCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.CyclotomicHypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicTower
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.ActionOnRootsOfUnity
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.OddRank
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.GaussSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.ChoiceOfFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.StickelbergerCount
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.PolarisationForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Main
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.AutomorphicInductionAllRanks
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.da IsobaricFrobeniusEigenvalues₂

theorem aiX (S : PolarisedDeformation.da.Sp) (hD : BaseChangeAndInduction.Desc) : AutomorphicInductionAlongTower := by
  intro l m _ K M _ _ ι e θ σ χ W m0 fK t N hmem hcos hθ hχc hχa hW hWr reg
  have h : K ≤ M := hu.le_of_fieldTower₂ t
  have uχ := hχc.1
  obtain ⟨T, J⟩ := exists_isAI_of_tower S t h N {cf χ one_pos} (unit_one uχ)
  have R := reps_inv hmem hcos
  have bc := J.wbc N R
  have card : Multiset.card T = 1 := by
    refine AutomorphyLifting.CuspidalInductionTower.card_one S hD (cf χ one_pos) (unit_one uχ) t h N (fun φ => ?_) T J.u J.ai
    obtain ⟨_, -⟩ := fd_cm M (ke.fieldTower_isUnramifiedCMField_and_le t fK).1
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
    have e1 : rsC K Φ = φ := RingHom.ext hΦ
    rw [← e1, sum_emb h hmem hcos]
    have e2 : ∀ j, BaseChangeAndInduction.isobaricInfinitesimalCharacter {cf χ one_pos} (rsC M (Φ.comp (σ j : Qb →+* Qb))) =
        χ.inf (rsC M (Φ.comp (σ j : Qb →+* Qb))) := fun j => Multiset.singleton_bind _ _
    simp_rw [e2]
    exact reg Φ
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 card
  have rk : b.rk = m := by
    have := ((S.wops K M h {b} {b} _ 0).2 bc).2.1
    have e1 : AutomorphicTensorProduct.rank ({b} : Isob K) = b.rk := by simp [AutomorphicTensorProduct.rank]
    rw [← e1, ← this, AutomorphicTensorProduct.rank, multiset_map_finset_sum₂₃, Multiset.sum_sum]
    simp [cjI]
  obtain ⟨⟨m', π⟩, hm⟩ := b
  change m' = m at rk
  subst rk
  have uπ : π.Unitary := J.u _ (Multiset.mem_singleton_self _)
  have a1 : AutomorphyLifting.E.IsAttachedHalfExponent π ι e W := by
    have f := frE S N hmem hcos hW hWr hχa J.ai bc
    have eT : scaledIsobaricFrobeniusEigenvalues {cf π hm} e = AutomorphyLifting.E.HalfExponentBaseChange.tF π e := funext fun P => by
      by_cases hP : P.IsMaximal
      · rw [scaledIsobaricFrobeniusEigenvalues, AutomorphyLifting.E.HalfExponentBaseChange.tF, dif_pos hP, dif_pos hP, ka.satake_isobaric_singleton]
      · rw [scaledIsobaricFrobeniusEigenvalues, AutomorphyLifting.E.HalfExponentBaseChange.tF, dif_neg hP, dif_neg hP]
    exact AutomorphyLifting.E.HalfExponentBaseChange.isAttachedHalfExponent_iff.2 ⟨hWr, ka.sph_AE π, eT ▸ f⟩
  refine ⟨π, uπ, ?_, a1, fun φ => ?_, fun P hP hI H => ⟨hP, J.sph P hP hI (fun g hg Q hQ e' π' m => ?_) _ (Multiset.mem_singleton_self _)⟩⟩
  · obtain ⟨_, -⟩ := fd_cm K fK
    obtain ⟨-, _, hκ⟩ := hχc
    obtain ⟨c, hc⟩ := ke.conj_ex
    obtain ⟨-, -, d, -, cj⟩ := (S.wops K M h _ 0 _ 0).1 J.ai
    have := cj (IsCMField.complexConj K).toRingEquiv (IsCMField.complexConj M).toRingEquiv fun x => Subtype.ext
      ((AutomorphicRepresentationsGL.La.cc_eq hc _).trans (AutomorphicRepresentationsGL.La.cc_eq hc x).symm)
    have e' : cjI (IsCMField.complexConj M).toRingEquiv {cf χ one_pos} = AutomorphicTensorProduct.dualI {cf χ one_pos} :=
      congrArg (fun x => ({cf x one_pos} : Isob M)) hκ
    exact ⟨uπ, inferInstance, cusp_eq_of_isobaric_singleton_eq (hn := hm) (isWeakInduction_unique₂ S (unitary_isobaricConj _ (unit_one (hn := hm) uπ))
      (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual (unit_one (hn := hm) uπ)) (e' ▸ this) d)⟩
  · have := J.inf (rsC K φ)
    rw [sum_emb h hmem hcos] at this
    exact ((Multiset.singleton_bind _ _).symm.trans this).trans (Finset.sum_congr rfl fun j _ => Multiset.singleton_bind _ _)
  · subst e'
    rw [Multiset.mem_singleton.1 m]
    exact (H g hg).2

end DworkFamily.AutomorphicInductionAllRanks

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.AutomorphicInductionAllRanks
open PolarisedDeformation DworkFamily DworkFamily.CyclotomicCyclicStep DworkFamily.F.RootOfUnityExponent
set_option linter.unusedSectionVars false
variable {l N n u : ℕ} [Fact l.Prime] {K : Fld}

theorem cyclotomic_pow_mul_twist_mul_conj_eq_one {jl : Qb →+* Ql l} (J : Jac l jl) (par : IsDworkParameterAnyRank N n u) (hN : 1 < N) (hlN : ¬ l ∣ N)
    (hK0 : K0 N n u ≤ K) (fM : Fd (K ⊔ cyc N)) {t : Qb} (htK : t ∈ kp K) (t0 : t ≠ 0)
    {θ χ : G → (Ol l)ˣ} {b e : ZMod N} (hb : MemPowersMod N n u (-b)) (hθ : IsRep (Gal (K ⊔ cyc N)) (c1 θ))
    (hform : ∀ γ : Qb, γ ^ N = t → ∀ g ∈ Gal (K ⊔ cyc N), ((θ g : Ol l) : Ql l) =
        ((J.th N N (fun i => lab N n u (i.val : ZMod N) + b) g : Ol l) : Ql l) * jl (g γ / γ) ^ e.val)
    (hχd : ∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K,
      ((χ g : Ol l) : Ql l) * ((χ (s * g * s⁻¹) : Ol l) : Ql l) = eps l g ^ (N - n - 1)) :
    ∀ s ∈ Gal (kp (K ⊔ cyc N)), s ∉ Gal (K ⊔ cyc N) → ∀ g ∈ Gal (K ⊔ cyc N),
      eps l g ^ AutomorphyLifting.E.hf n * ((((θ g * χ g : (Ol l)ˣ) : Ol l) : Ql l) *
        (((θ (s * g * s⁻¹) * χ (s * g * s⁻¹) : (Ol l)ˣ) : Ol l) : Ql l)) = 1 := by
  intro s hs hsM g hg
  set a : Fin N → ZMod N := fun i => lab N n u (i.val : ZMod N) + b with ha
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  have hθh := hi.c1_hom hθ
  obtain ⟨c, hc⟩ := hu.conj_ex
  have hcM : c ∉ Gal (K ⊔ cyc N) := fM.1.cx c hc
  have hcp : c ∈ Gal (kp (K ⊔ cyc N)) := hu.conj_mem hc
  have hm : s * c ∈ Gal (K ⊔ cyc N) := fM.1.two s hs c hcp hsM hcM
  have ci : c⁻¹ = c := hf.conj_inv hc
  have hy : c * g * c⁻¹ ∈ Gal (K ⊔ cyc N) := by
    have := hf.inv_conj_mem_gal_of_fd fM (inv_mem hcp) hg
    simpa using this
  have e1 : s * g * s⁻¹ = (s * c) * (c * g * c⁻¹) * (s * c)⁻¹ := by
    have : c * c = 1 := hf.conj_sq hc
    rw [ci]
    simp only [mul_inv_rev, ci, mul_assoc]
    rw [← mul_assoc c c, this, one_mul, ← mul_assoc c c, this, one_mul]
  have hgc : g ∈ Gal (cyc N) := Gal_sup_le_right hg
  have hgK : g ∈ Gal K := Gal_sup_le_left hg
  have tK : t ∈ K := (inf_le_left : kp K ≤ K) htK
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq t (zero_lt_one.trans hN)
  obtain ⟨k1, hz⟩ := kummerCocycle_conj_eq_inv (zero_lt_one.trans hN) hc (hf.mem_maximalRealSubfield_iff₂.1 htK).2 t0 hγ (mem_Gal.1 hgK t tK) hgc
  have hsK : s ∉ Gal K := fun h => hsM (DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.key_fd par hN hK0 hs h)
  have hχ := hχd s (Gal_anti (hu.totally_real_subfield_mono le_sup_left) hs) hsK g hgK
  have h2 : 2 ≤ N := hN
  have d := J.dual N N a (zero_lt_one.trans hN) hlN h2 (fun i => DworkFamily.DeterminantClassAllRanks.GeneratorDeterminant.a_ne par hb _) (DworkFamily.DeterminantClassAllRanks.GeneratorDeterminant.a_sum par b) g hgc
  have cj := J.conj N N a (zero_lt_one.trans hN) hlN h2 (fun i => DworkFamily.DeterminantClassAllRanks.GeneratorDeterminant.a_ne par hb _) (DworkFamily.DeterminantClassAllRanks.GeneratorDeterminant.a_sum par b) c hc g hgc
  rw [cj] at d
  have hsθ : θ (s * g * s⁻¹) = θ (c * g * c⁻¹) := by rw [e1]; exact hom_conj hθh hm hy
  have f1 := hform γ hγ g hg
  have f2 := hform γ hγ _ hy
  rw [k1] at f2
  have z0 : jl (g γ / γ) ≠ 0 := by
    intro e0
    have := congrArg jl hz
    rw [map_pow, e0, zero_pow (zero_lt_one.trans hN).ne', map_one] at this
    exact zero_ne_one this
  have hnN : n + 1 ≤ N := DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.n_lt par
  rw [show AutomorphyLifting.E.hf n = ((n - 1 : ℕ) : ℤ) from rfl, zpow_natCast, hsθ]
  have n0 := par.np.pos
  have e3 : N - 2 = (n - 1) + (N - n - 1) := by omega
  rw [e3, pow_add] at d
  have hk : (jl (g γ / γ)) ^ e.val * (jl (g γ / γ)⁻¹) ^ e.val = 1 := by
    rw [map_inv₀, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ z0)]
  simp only [Units.val_mul, MulMemClass.coe_mul] at *
  rw [f1, f2]
  generalize ((J.th N N a g : Ol l) : Ql l) = T at d ⊢
  generalize ((J.th N N a (c * g * c⁻¹) : Ol l) : Ql l) = T' at d ⊢
  generalize jl (g γ / γ) ^ e.val = A at hk ⊢
  generalize jl (g γ / γ)⁻¹ ^ e.val = B at hk ⊢
  generalize ((χ g : Ol l) : Ql l) = X at hχ ⊢
  generalize ((χ (s * g * s⁻¹) : Ol l) : Ql l) = Y at hχ ⊢
  generalize eps l g ^ (n - 1) = E1 at d ⊢
  generalize eps l g ^ (N - n - 1) = E2 at d hχ
  linear_combination (E1 * T * T' * A * B) * hχ + (E1 * T * T' * E2) * hk + d


end DworkFamily.AutomorphicInductionAllRanks
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.AutomorphicInductionAllRanks
open PolarisedDeformation DworkFamily DworkFamily.ClearedFamilyPolarisation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace InducedWeightRegularity
lemma apX (n : ℕ) (hn : 0 < n) :
    (Finset.univ.val.map fun i : Fin n => ((AutomorphyLifting.E.hf n : ℤ) : ℂ) / 2 - (((i : ℕ) : ℤ) : ℂ)) = apM n 1 := by
  rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map, apM, ← PolarisedDeformation.mh1.fin_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  have := j.2
  simp only [Function.comp, Fin.revPerm_apply, Fin.val_rev]
  push_cast [AutomorphyLifting.E.hf, Nat.cast_sub (show j.val + 1 ≤ n by omega), Nat.cast_sub (show 1 ≤ n by omega)]
  ring

lemma nodupX (n : ℕ) (c : ℂ) : (Finset.univ.val.map fun i : Fin n => c - (((i : ℕ) : ℤ) : ℂ)).Nodup :=
  Multiset.Nodup.map (fun a b h => Fin.ext (by exact_mod_cast (sub_right_injective h))) Finset.univ.nodup
end InducedWeightRegularity
open InducedWeightRegularity

theorem seedX_of' (twr : CyclotomicPrimeCyclicTower) (che : ChE) (aix : AutomorphicInductionAlongTower) (hAtE : AutomorphyLifting.E.At)
    (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) : DworkFamily.FontaineMazurAllRanks.SeedX := by
  intro N n u l _ jl ιl Jl Fl K _ c χ σ par hlN fd hK0 hc hc0 hχ hχd hloc hσ hσ0' hram hae irr
  have n0 : 0 < n := par.np.pos
  have hσ0 : σ ⟨0, n0⟩ = 1 := hσ0' _ rfl
  have hN : 1 < N := DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.one_lt par
  have hcK : c ∈ K := (show kp K ≤ K from inf_le_left) hc
  have fdK : FiniteDimensional ℚ K := inferInstance
  have hσK : ∀ i, σ i ∈ Gal K := fun i => (hσ i).1
  obtain ⟨θ, b, e, hb, -, hθ, hform, hind⟩ := Fl.fer K c fdK hK0 hcK hc0
  obtain ⟨W0, hI, X, hX⟩ := hind σ hσ
  have fM : Fd (K ⊔ cyc N) := DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.fd_M par hN fd hK0
  have : NumberField (K ⊔ cyc N : Fld) := hu.nf fM
  have fdM : FiniteDimensional ℚ (K ⊔ cyc N : Fld) := inferInstance
  have hMK : Gal (K ⊔ cyc N) ≤ Gal K := Gal_sup_le_left
  have hcn : Gal (K ⊔ cyc N) ≤ Gal (cyc N) := Gal_sup_le_right
  set ϕ : G → (Ol l)ˣ := fun g => θ g * χ g with hϕd
  have hϕ : IsRep (Gal (K ⊔ cyc N)) (c1 ϕ) := CyclotomicCyclicStep.rep_mul hMK hθ hχ
  have hϕh := hi.c1_hom hϕ
  have hχh := hi.c1_hom hχ
  have cos := DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.cos_M par hN hK0 hσ
  obtain ⟨W₁, I1, hW₁⟩ := hi.ind_ex hσK cos hϕ
  have iso : Iso (Gal K) W₁ (TensorProductLifting.tw (Fl.R c 0) χ) := CyclotomicCyclicStep.iso_tw hχh hMK hσK hI I1 hX
  obtain ⟨tw, nor⟩ := twr N n u K par fd hK0 hram
  have hinj : ∀ i j : Fin n, (σ i)⁻¹ * σ j ∈ Gal (cyc N) → i = j := fun i j h =>
    DworkFamily.F.RootOfUnityExponent.sig_inj hN par.ord (fun i => (hσ i).2) h
  have hdiag : ∀ g ∈ Gal (K ⊔ cyc N), W₁ g = TensorProductLifting.dg (CyclotomicCyclicStep.tch σ ϕ) g := fun g hg =>
    CyclotomicCyclicStep.W_diag hMK hcn hσK nor hinj I1 hg
  obtain ⟨w, hw1, hw2⟩ := CyclotomicCyclicStep.ht_data (hL l) (hT l) fdK fdM hMK n0 hσK hσ0 nor hϕ iso hdiag hloc
  obtain ⟨κ, κc, κa, κi, κl⟩ := che l (K ⊔ cyc N) ιl (AutomorphyLifting.E.hf n) ϕ w fM hϕ
    (cyclotomic_pow_mul_twist_mul_conj_eq_one Jl par hN hlN hK0 fM hc hc0 hb hθ hform hχd) fun P hP hl => (hw1 P hP hl).2
  have hκi : ∀ φ : Qb →+* ℂ, κ.inf (rsC (K ⊔ cyc N) φ) =
      {((AutomorphyLifting.E.hf n : ℤ) : ℂ) / 2 - (w (ιl.symm.toRingHom.comp φ) : ℂ)} :=
    fun φ => by have := κi (ιl.symm.toRingHom.comp φ); rwa [hi.ring_symm] at this
  have key : ∀ φ : Qb →+* ℂ, ∑ j, κ.inf (rsC (K ⊔ cyc N) (φ.comp (σ j : Qb →+* Qb))) =
      Finset.univ.val.map fun i : Fin n => ((AutomorphyLifting.E.hf n : ℤ) : ℂ) / 2 - (((i : ℕ) : ℤ) : ℂ) := fun φ => by
    simp_rw [hκi]
    rw [hi.sum_single']
    have h2 := hw2 (ιl.symm.toRingHom.comp φ)
    have h3 := congrArg (Multiset.map fun x : ℤ => ((AutomorphyLifting.E.hf n : ℤ) : ℂ) / 2 - (x : ℂ)) h2
    simp only [Multiset.map_map, Function.comp_def] at h3
    refine Eq.trans ?_ h3
    refine Multiset.map_congr rfl fun i _ => ?_
    rw [RingHom.comp_assoc]
  have hr : IsRep (Gal K) (TensorProductLifting.tw (Fl.R c 0) χ) :=
    AutomorphicRepresentationsGL.rep_tw (Fl.rep K c 0 fdK hK0 hcK (zero_mem _) hc0 (by rw [zero_pow (by omega)]; exact hc0.symm)) (TensorProductLifting.isRep_diagonalCharacters_iff.1 hχ 0)
  have hW₁ : IsRep (Gal K) W₁ := hW₁
  obtain ⟨π, pu, pc, pa, pinf, psph⟩ := aix l n K (K ⊔ cyc N) ιl (AutomorphyLifting.E.hf n) ϕ σ κ W₁ n0 fd tw nor hσK cos hϕh
    κc κa I1 hW₁ fun φ => (key φ).symm ▸ nodupX n _
  have att : AutomorphyLifting.E.IsAttachedHalfExponent π ιl (AutomorphyLifting.E.hf n) (TensorProductLifting.tw (Fl.R c 0) χ) :=
    ((hAtE l n K ιl π (AutomorphyLifting.E.hf n) W₁).2 n0 pu pa).2.2.2.2.1 _ hr (iso_gen iso)
  refine ⟨π, ⟨pc, ?_⟩, att, fun P hP hl => psph P hP (fun g hg => mem_Gal_sup.2 ⟨hg.2,
    DworkFamily.F.RootOfUnityExponent.inertia_le_gal_cyclotomic hP hN (DworkFamily.F.RootOfUnityExponent.nat_notin hP hl hlN) hg.1⟩) fun g hg => ?_⟩
  · refine (kb.weight_zero_iff_arith_progression_one π).2 fun ψ => ?_
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb ψ
    have e1 : rsC K Φ = ψ := RingHom.ext hΦ
    rw [← e1, pinf Φ, key Φ, apX n n0]
  · have hQ : (g • P).IsMaximal := WeilDeligneTheory.max_smul g hP
    have hl' : (l : Zb) ∈ g • P := (hi.nat_smul_mem g l).2 hl
    exact κl _ hQ hl' (hw1 _ hQ hl').1

end DworkFamily.AutomorphicInductionAllRanks
end
end
section

noncomputable section
namespace DworkFamily.AutomorphicInductionAllRanks

theorem seedX_of (S : PolarisedDeformation.da.Sp) (hD : BaseChangeAndInduction.Desc) (hAtE : AutomorphyLifting.E.At)
    (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) : DworkFamily.FontaineMazurAllRanks.SeedX :=
  seedX_of' cyclotomicPrimeCyclicTower_holds chE (aiX S hD) hAtE hL hT

end DworkFamily.AutomorphicInductionAllRanks
end
end
section

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
open AutomorphicRepresentationsGL hiding WBC
open LocalLiftingRing (HodgeTateWeightFamily)
open DworkFamily.X PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open DworkFamily.BrauerGaloisStep

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} {μ : HodgeTateWeightFamily l}

namespace BrauerDataAnyRank
variable (b : BrauerDataAnyRank l n L Lp ι r μ)

def Φ (i : b.I) : G → ℂ := th ι (AutomorphyLifting.E.hf n) r * subgroupExtendByZero₃ fun g : Gal (b.E i) => ((b.c i g : ℂˣ) : ℂ)
def Ψ (i : b.I) : G → ℂ := induceCharacter (Gal L) (Gal (b.E i)) (restrictConjCharacter (Gal (b.E i)) 1 (b.Φ i))

lemma Gal_le (i : b.I) : Gal (b.E i) ≤ Gal L := Gal_anti (b.le i)

lemma res_cls (rep : IsRep (Gal L) r) (i : b.I) :
    ∀ u ∈ Gal (b.E i), ∀ g, restrictConjCharacter (Gal (b.E i)) 1 (b.Φ i) (u⁻¹ * g * u) = restrictConjCharacter (Gal (b.E i)) 1 (b.Φ i) g := fun u hu g => by
  by_cases hg : g ∈ Gal (b.E i)
  · have h2 : u⁻¹ * g * u ∈ Gal (b.E i) := mul_mem (mul_mem (inv_mem hu) hg) hu
    rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem h2]
    simp only [inv_one, one_mul, mul_one, Φ, Pi.mul_apply]
    rw [subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ h2, th_conj rep _ (b.Gal_le i hu) (b.Gal_le i hg)]
    congr 2
    have e : (⟨u⁻¹ * g * u, h2⟩ : Gal (b.E i)) = ((⟨u, hu⟩ : Gal (b.E i))⁻¹ * ⟨g, hg⟩) * ⟨u, hu⟩ := rfl
    rw [e, map_mul, map_mul, map_inv, mul_comm (b.c i ⟨u, hu⟩)⁻¹, inv_mul_cancel_right]
  · have h2 : u⁻¹ * g * u ∉ Gal (b.E i) := fun e => hg (by
      have := mul_mem (mul_mem hu e) (inv_mem hu)
      simpa [mul_assoc] using this)
    rw [restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem h2]

lemma term (rep : IsRep (Gal L) r) (i : b.I) (g x : Gal L) :
    restrictConjCharacter (Gal (b.E i)) 1 (b.Φ i) ((x⁻¹ * g * x : Gal L) : G) =
      th ι (AutomorphyLifting.E.hf n) r g * DworkFamily.BrauerGaloisStep.tt (b.H i) (b.χ i) (b.q g) (b.q x) := by
  have eq : b.q (x⁻¹ * g * x) = (b.q x)⁻¹ * b.q g * b.q x := by simp
  by_cases m : ((x⁻¹ * g * x : Gal L) : G) ∈ Gal (b.E i)
  · have m' := (b.sub i _).1 m
    rw [eq] at m'
    rw [restrictConjCharacter_of_mem m, DworkFamily.BrauerGaloisStep.tt, dif_pos m']
    simp only [inv_one, one_mul, mul_one, Φ, Pi.mul_apply]
    rw [subgroupExtendByZero_of_mem₂ _ m, b.cc i ⟨_, m⟩ (x⁻¹ * g * x) ⟨_, m'⟩ rfl eq]
    congr 1
    exact th_conj rep _ x.2 g.2
  · have m' : (b.q x)⁻¹ * b.q g * b.q x ∉ b.H i := fun a => m ((b.sub i _).2 (eq ▸ a))
    rw [restrictConjCharacter_of_not_mem m, DworkFamily.BrauerGaloisStep.tt, dif_neg m', mul_zero]

lemma psi_eq (rep : IsRep (Gal L) r) (i : b.I) (g : Gal L) :
    b.Ψ i g = th ι (AutomorphyLifting.E.hf n) r g * SymmetricPowerDeduction.indChar (b.H i) (b.χ i) (b.q g) := by
  have := fin_q (q := b.q) (H := b.H i) (E := b.E i) (b.sub i)
  rw [Ψ, induceCharacter, subgroupExtendByZero_of_mem₂ _ g.2, ← sum_tt b.sur (b.sub i), mul_finsum]
  exact finsum_congr fun x => b.term rep i g x.out

lemma brauerData_char_finiteLevel [NumberField (Lp ⊔ L : Fld)] (i : b.I) : HasFiniteLevel₅ (b.c i) := by
  refine ⟨Lp ⊔ L, inferInstance, fun g hg => ?_⟩
  have hL : (g : G) ∈ Gal L := b.Gal_le i g.2
  have e : b.q ⟨g, hL⟩ = 1 := (b.ker _).2 hg
  have : ((1 : b.H i) : b.Γ) = b.q ⟨g, hL⟩ := e.symm
  rw [b.cc i g ⟨g, hL⟩ 1 rfl this.symm, map_one]

lemma brauerData_term_matches [NumberField (Lp ⊔ L : Fld)] (hA : MtA) (hI : MtI) (rep : IsRep (Gal L) r) (i : b.I) : MatchesAlmostEverywhere₂ (b.A i) (b.Ψ i) := by
  have u : (b.f i).Unitary := (b.au i).conjSelfDual₂.1
  have m1 := match_of_attached b.pos u (b.au i).att
  obtain ⟨-, -, -, -, -, -, -, -, tw, -⟩ := hA (b.E i) {cf (b.f i) b.pos} 0 (th ι (AutomorphyLifting.E.hf n) r) 0 m1
  have m2 := (tw (b.c i) (b.η i) (b.brauerData_char_finiteLevel i) (b.art i)).2.2
  have e : twI (b.η i) {cf (b.f i) b.pos} = {cf ((b.f i).tw (b.η i)) b.pos} := by simp [twI]
  rw [e] at m2
  exact hI _ _ (b.le i) (b.A i) _ (b.Φ i) (b.res_cls rep i) m2 (b.un i) (b.wai i)

def θ₁ : G → ℂ := ∑ i, (b.m i).toNat • b.Ψ i
def θ₂ : G → ℂ := ∑ i, (-b.m i).toNat • b.Ψ i

lemma m_sub (i : b.I) : ((b.m i).toNat : ℂ) - ((-b.m i).toNat : ℂ) = (b.m i : ℂ) := by
  have := Int.toNat_sub_toNat_neg (b.m i)
  exact_mod_cast this

lemma th_diff (rep : IsRep (Gal L) r) (g : G) (hg : g ∈ Gal L) : th ι (AutomorphyLifting.E.hf n) r g = b.θ₁ g - b.θ₂ g := by
  have e : b.θ₁ g - b.θ₂ g = ∑ i, (b.m i : ℂ) * b.Ψ i g := by
    simp only [θ₁, θ₂, Finset.sum_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, ← Finset.sum_sub_distrib, ← sub_mul, m_sub]
  rw [e]
  have e2 : ∀ i, (b.m i : ℂ) * b.Ψ i g = th ι (AutomorphyLifting.E.hf n) r g * ((b.m i : ℂ) * SymmetricPowerDeduction.indChar (b.H i) (b.χ i) (b.q ⟨g, hg⟩)) := fun i => by
    have := b.psi_eq rep i ⟨g, hg⟩
    simp only at this
    rw [this]; ring
  simp only [e2, ← Finset.mul_sum, b.bra, mul_one]

lemma sum_mult_mul_innerProduct_eq_one : ∑ i, ∑ j, (b.m i : ℂ) * b.m j * b.ip i j = 1 := by
  have := Fintype.ofFinite b.Γ
  have c0 : (Fintype.card b.Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have key : ∀ γ : b.Γ, (∑ i, (b.m i : ℂ) * SymmetricPowerDeduction.indChar (b.H i) (b.χ i) γ) *
      (∑ j, (b.m j : ℂ) * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) γ⁻¹) = 1 := fun γ => by rw [b.bra, b.bra, one_mul]
  have e : ∀ i j, (b.m i : ℂ) * b.m j * b.ip i j = (Fintype.card b.Γ : ℂ)⁻¹ * ∑ γ : b.Γ,
      ((b.m i : ℂ) * SymmetricPowerDeduction.indChar (b.H i) (b.χ i) γ) * ((b.m j : ℂ) * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) γ⁻¹) := fun i j => by
    have t : ∑ γ : b.Γ, ((b.m i : ℂ) * SymmetricPowerDeduction.indChar (b.H i) (b.χ i) γ) * ((b.m j : ℂ) * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) γ⁻¹) =
        (b.m i : ℂ) * b.m j * ∑ γ : b.Γ, SymmetricPowerDeduction.indChar (b.H i) (b.χ i) γ * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) γ⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ => by ring
    rw [ip, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, t]
    ring
  simp only [e, ← Finset.mul_sum]
  have t2 : ∑ i, ∑ j, ∑ γ : b.Γ, ((b.m i : ℂ) * SymmetricPowerDeduction.indChar (b.H i) (b.χ i) γ) *
      ((b.m j : ℂ) * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) γ⁻¹) = Fintype.card b.Γ := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun γ _ => (Finset.sum_mul_sum _ _ _ _).symm]
    simp only [key]
    simp
  rw [t2, inv_mul_cancel₀ c0]

lemma innerProduct_diag_eq_cross_add_one (hp : ∀ i j, (ipI (b.A i) (b.A j) : ℂ) = b.ip i j) :
    ipI b.X b.X + ipI b.Y b.Y + 0 = ipI b.X b.Y + ipI b.Y b.X + 1 := by
  have e : ∀ p q : b.I → ℕ, ((ipI (∑ i, p i • b.A i) (∑ j, q j • b.A j) : ℕ) : ℂ) =
      ∑ i, ∑ j, (p i : ℂ) * q j * b.ip i j := fun p q => by
    rw [isobaricInner_sum_nsmul]
    push_cast
    simp only [hp]
  have c : ((ipI b.X b.X + ipI b.Y b.Y + 0 : ℕ) : ℂ) = ((ipI b.X b.Y + ipI b.Y b.X + 1 : ℕ) : ℂ) := by
    push_cast
    simp only [X, Y, e]
    have x := b.sum_mult_mul_innerProduct_eq_one
    simp only [← b.m_sub] at x
    have y : ∑ i, ∑ j, (((b.m i).toNat : ℂ) - ((-b.m i).toNat : ℂ)) * (((b.m j).toNat : ℂ) - ((-b.m j).toNat : ℂ)) * b.ip i j =
        ∑ i, ∑ j, ((b.m i).toNat : ℂ) * ((b.m j).toNat : ℂ) * b.ip i j + ∑ i, ∑ j, ((-b.m i).toNat : ℂ) * ((-b.m j).toNat : ℂ) * b.ip i j -
        ∑ i, ∑ j, ((b.m i).toNat : ℂ) * ((-b.m j).toNat : ℂ) * b.ip i j - ∑ i, ∑ j, ((-b.m i).toNat : ℂ) * ((b.m j).toNat : ℂ) * b.ip i j := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [y] at x
    linear_combination x
  exact_mod_cast c

end BrauerDataAnyRank
end DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
end
end
section

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
open AutomorphicRepresentationsGL hiding WBC
open LocalLiftingRing (HodgeTateWeightFamily)
open DworkFamily.X PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open DworkFamily.BrauerGaloisStep

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] [NumberField (Lp ⊔ L : Fld)] {ι : Ql l ≃+* ℂ}
  {r : Rep n (Ol l)} {μ : HodgeTateWeightFamily l} {π' : Cusp (Lp ⊔ L : Fld) (Fin n)}

lemma th_pol (h : DescentHypotheses₂ l n L Lp ι r μ π') {c g : G} (hc : GreenbergWilesCohomology.Conj c) (P : Ideal Zb) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (hg : g ∈ WW L P) : th ι (AutomorphyLifting.E.hf n) r g⁻¹ = th ι (AutomorphyLifting.E.hf n) r (c * g * c⁻¹) :=
  th_inv_eq_th_conj_on_weilGroup P hP hl hg (h.pol c (conj_mem hc) (h.fd.1.cx c hc) g (SolubleTowers.InductionMatching.W_le P hP hg))

lemma conjSelfDual_of_matches (hA : MtA) (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K)
    (h : DescentHypotheses₂ l n L Lp ι r μ π') {π : Cusp L (Fin n)} (hn : 0 < n) (u : π.Unitary) (m : MatchesAlmostEverywhere₂ {cf π hn} (th ι (AutomorphyLifting.E.hf n) r)) : IsUnitaryConjSelfDual π := by
  obtain ⟨cm, -⟩ := fc L h.fd
  refine ⟨u, cm, ?_⟩
  obtain ⟨c, hc⟩ := ex_conj
  set σ := (IsCMField.complexConj L).toRingEquiv with hσ
  obtain ⟨-, -, -, -, -, du, -, -, -, cj, -⟩ := hA L {cf π hn} 0 (th ι (AutomorphyLifting.E.hf n) r) 0 m
  have mc := cj c σ fun a => cc_eq hc a
  have md : MatchesAlmostEverywhere₂ (dualI {cf π hn}) fun g => th ι (AutomorphyLifting.E.hf n) r (c * g * c⁻¹) :=
    match_congr_on_weilGroup du {l} fun P hP o g hg =>
      (th_pol h hc P hP (o l (Finset.mem_singleton_self _) Fact.out) hg).symm
  obtain ⟨-, -, uq, -⟩ := hA L _ _ _ 0 mc
  have e := uq md
  simp only [BaseChangeAndInduction.cjI, dualI, Multiset.map_singleton, Multiset.singleton_inj] at e
  have := congrArg (fun x : CF L => x.1) e
  simpa [cf] using this

lemma ex_pi (hA : MtA) (hI : MtI) (pr : MackeyPoleCountAllRanks) (h : DescentHypotheses₂ l n L Lp ι r μ π') (b : BrauerDataAnyRank l n L Lp ι r μ) :
    ∃ π : Cusp L (Fin n), b.X = b.Y + {cf π b.pos} := by
  have rep := h.rep
  have mX : MatchesAlmostEverywhere₂ b.X b.θ₁ := matches_sum_nsmul (b.brauerData_term_matches hA hI rep) _
  have mY : MatchesAlmostEverywhere₂ b.Y b.θ₂ := matches_sum_nsmul (b.brauerData_term_matches hA hI rep) _
  have rX := (hA L b.X 0 b.θ₁ 0 mX).2.1
  have rY := (hA L b.Y 0 b.θ₂ 0 mY).2.1
  have t : th ι (AutomorphyLifting.E.hf n) r 1 = n := by
    simp [th, gen_one' rep, LocalLiftingRing.B.eps_one]
  have d := b.th_diff rep 1 (one_mem _)
  have c : (rank b.X : ℂ) - rank b.Y = n := by rw [rX, rY, ← d, t]
  obtain ⟨ρ, e | e⟩ := CMBaseChange.exists_eq_add_singleton_of_innerProduct b.X b.Y 0 1 (b.innerProduct_diag_eq_cross_add_one (pr l n L Lp ι r μ π' h b)) (by norm_num)
  · have e' : rank b.X = rank b.Y + ρ.rk := by rw [e, rank_add]; simp [rank]
    have hr : ρ.rk = n := by
      rw [e'] at c
      push_cast at c
      have : (ρ.rk : ℂ) = n := by linear_combination c
      exact_mod_cast this
    rcases ρ with ⟨⟨m, f⟩, hm⟩
    have hr' : m = n := hr
    subst hr'
    exact ⟨f, e⟩
  · exfalso
    have e' : rank b.Y = rank b.X + ρ.rk := by rw [e, rank_add]; simp [rank]
    rw [e'] at c
    push_cast at c
    have : ((ρ.rk + n : ℕ) : ℂ) = 0 := by push_cast; linear_combination -c
    have h0 : ρ.rk + n = 0 := Nat.cast_eq_zero.1 this
    have h1 := b.pos
    omega

lemma inf_mu {K : Fld} [NumberField K] {π : Cusp K (Fin n)} (a : InfMu ι μ π) (ψ : Qb →+* ℂ) :
    π.inf (rsC K ψ) = (μ (ι.symm.toRingHom.comp ψ)).map fun a : ℤ => ((n : ℂ) - 1) / 2 - (a : ℂ) := by
  have e : ι.toRingHom.comp (ι.symm.toRingHom.comp ψ) = ψ := RingHom.ext fun x => by simp
  have := a (ι.symm.toRingHom.comp ψ)
  rwa [e] at this

lemma ex_psi {K : Fld} [NumberField K] (τ : K →+* ℂ) : ∃ ψ : Qb →+* ℂ, rsC K ψ = τ := by
  obtain ⟨ψ, hψ⟩ := AutomorphicRepresentationsGL.La.ext_emb τ
  exact ⟨ψ, RingHom.ext fun x => by simpa using hψ x⟩

lemma ex_s (ψ ψ' : Qb →+* ℂ) : ∃ s : G, ∀ x, ψ (s x) = ψ' x := by
  have hr : ∀ x, ∃ y, ψ y = ψ' x := fun x => by
    have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    have hs : ((minpoly ℚ x).map (algebraMap ℚ Qb)).Splits := IsAlgClosed.splits _
    have h0 : (minpoly ℚ x).map (algebraMap ℚ Qb) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hx)
    have e : ψ.comp (algebraMap ℚ Qb) = ψ'.comp (algebraMap ℚ Qb) := Subsingleton.elim _ _
    have root : (((minpoly ℚ x).map (algebraMap ℚ Qb)).map ψ).IsRoot (ψ' x) := by
      rw [Polynomial.map_map, e, ← Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map_apply,
        Polynomial.eval_map_algebraMap, minpoly.aeval, map_zero]
    exact hs.mem_range_of_isRoot h0 root
  choose t ht using hr
  let s₀ : Qb →+* Qb :=
    { toFun := t
      map_one' := ψ.injective (by rw [ht]; simp)
      map_mul' := fun a b => ψ.injective (by simp [ht])
      map_zero' := ψ.injective (by rw [ht]; simp)
      map_add' := fun a b => ψ.injective (by simp [ht]) }
  let s₁ : Qb →ₐ[ℚ] Qb := s₀.toRatAlgHom
  exact ⟨AlgEquiv.ofBijective s₁ (Algebra.IsAlgebraic.algHom_bijective s₁), ht⟩

lemma nrm (h : DescentHypotheses₂ l n L Lp ι r μ π') {g x : G} (hg : g ∈ Gal L) (hx : x ∈ Gal (Lp ⊔ L : Fld)) :
    g * x * g⁻¹ ∈ Gal (Lp ⊔ L : Fld) :=
  mem_Gal_sup.2 ⟨h.gal.2 g (Gal_anti inf_le_left hg) x (mem_Gal_sup.1 hx).1,
    mul_mem (mul_mem hg (mem_Gal_sup.1 hx).2) (inv_mem hg)⟩

lemma stab (h : DescentHypotheses₂ l n L Lp ι r μ π') {s : G} (hs : s ∈ Gal L) {a : Qb} (ha : a ∈ (Lp ⊔ L : Fld)) :
    s a ∈ (Lp ⊔ L : Fld) := by
  have e : IntermediateField.fixedField (Gal (Lp ⊔ L : Fld)) = (Lp ⊔ L : Fld) :=
    InfiniteGalois.fixedField_fixingSubgroup _
  rw [← e]
  refine (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => ?_
  have m := mem_Gal.1 (nrm h (inv_mem hs) hf) a ha
  have e2 : ∀ y, s (s⁻¹ y) = y := fun y => by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  rw [inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at m
  have := congrArg s m
  rwa [e2] at this

lemma cusp_conj_eq_self_of_descent (hA : MtA) (h : DescentHypotheses₂ l n L Lp ι r μ π') (pos : 0 < n) {s : G} (hs : s ∈ Gal L)
    (σ : (Lp ⊔ L : Fld) ≃+* (Lp ⊔ L : Fld)) (hσ : ∀ a, (σ a : Qb) = s a) : π'.cj σ = π' := by
  have rep := h.rep
  have m := match_of_attached pos h.au.conjSelfDual₂.1 h.au.att
  obtain ⟨-, -, -, -, -, -, -, -, -, cj, -⟩ := hA _ {cf π' pos} 0 (th ι (AutomorphyLifting.E.hf n) r) 0 m
  have hLL : Gal (Lp ⊔ L : Fld) ≤ Gal L := Gal_anti le_sup_right
  have md : MatchesAlmostEverywhere₂ (BaseChangeAndInduction.cjI σ {cf π' pos}) (th ι (AutomorphyLifting.E.hf n) r) := SolubleTowers.InductionMatching.matchesAlmostEverywhere_congr (cj s σ hσ) fun g hg => by
    have := th_conj rep (AutomorphyLifting.E.hf n) (ι := ι) (inv_mem hs) (hLL hg)
    rw [inv_inv] at this
    exact this.symm
  obtain ⟨-, -, uq, -⟩ := hA _ _ _ _ 0 md
  have e := uq m
  simp only [BaseChangeAndInduction.cjI, Multiset.map_singleton, Multiset.singleton_inj] at e
  have := congrArg (fun x : CF (Lp ⊔ L : Fld) => x.1) e
  simpa [cf] using this

lemma inf_inv (wo : T.WtOps) (hA : MtA) (h : DescentHypotheses₂ l n L Lp ι r μ π') (pos : 0 < n) {ψ ψ' : Qb →+* ℂ}
    (e : rsC L ψ = rsC L ψ') : π'.inf (rsC (Lp ⊔ L : Fld) ψ') = π'.inf (rsC (Lp ⊔ L : Fld) ψ) := by
  obtain ⟨s, hs⟩ := ex_s ψ ψ'
  have sL : s ∈ Gal L := mem_Gal.2 fun a ha => ψ.injective (by
    rw [hs]
    exact (RingHom.congr_fun e ⟨a, ha⟩).symm)
  have e1 : ∀ y, s (s⁻¹ y) = y := fun y => by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  have e2 : ∀ y, s⁻¹ (s y) = y := fun y => by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
  let σ : (Lp ⊔ L : Fld) ≃+* (Lp ⊔ L : Fld) :=
    { toFun := fun a => ⟨s a, stab h sL a.2⟩
      invFun := fun a => ⟨s⁻¹ a, stab h (inv_mem sL) a.2⟩
      left_inv := fun a => Subtype.ext (e2 _)
      right_inv := fun a => Subtype.ext (e1 _)
      map_mul' := fun a b => Subtype.ext (map_mul s _ _)
      map_add' := fun a b => Subtype.ext (map_add s _ _) }
  have c := cusp_conj_eq_self_of_descent hA h pos sL σ fun _ => rfl
  obtain ⟨w, -⟩ := wo (Lp ⊔ L : Fld) n π'
  have w0 := (w (rsC _ ψ)).2.2.2.2.2 σ
  rw [c] at w0
  have e' : (rsC (Lp ⊔ L : Fld) ψ).comp σ.toRingHom = rsC _ ψ' := RingHom.ext fun a => hs a
  rw [e'] at w0
  rw [(w _).1, (w _).1, w0]

lemma inf_of (wo : T.WtOps) (hA : MtA) (tw : FiniteLevelCharacterTwist) (inf : InducedInfinitesimalChar)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K)
    (h : DescentHypotheses₂ l n L Lp ι r μ π') (b : BrauerDataAnyRank l n L Lp ι r μ) {π : Cusp L (Fin n)} (hX : b.X = b.Y + {cf π b.pos})
    (ψ : Qb →+* ℂ) : π.inf (rsC L ψ) = π'.inf (rsC (Lp ⊔ L : Fld) ψ) := by
  obtain ⟨cm, -⟩ := fc L h.fd
  have ai : ∀ i, ∃ d : ℕ, isobaricInfinitesimalCharacter (b.A i) (rsC L ψ) = d • π'.inf (rsC (Lp ⊔ L : Fld) ψ) := fun i => by
    obtain ⟨ci, -⟩ := fc (b.E i) (b.fd i)
    have fu := (b.au i).conjSelfDual₂.1
    have T := tw _ n (b.f i) (b.c i) (b.η i) b.pos fu (b.brauerData_char_finiteLevel i) (b.art i)
    have un : AutomorphicTensorProduct.Unit {cf ((b.f i).tw (b.η i)) b.pos} := fun x m => by
      rw [Multiset.mem_singleton.1 m]; exact T.1
    rw [inf L (b.E i) (b.le i) (b.A i) _ (b.un i) un (b.wai i) (rsC L ψ)]
    refine ⟨_, (Finset.sum_congr rfl fun φ' hφ' => ?_).trans (Finset.sum_const _)⟩
    have : isobaricInfinitesimalCharacter {cf ((b.f i).tw (b.η i)) b.pos} φ' = ((b.f i).tw (b.η i)).inf φ' := by simp [isobaricInfinitesimalCharacter]
    rw [this, T.2.1 φ']
    obtain ⟨ψ', rfl⟩ := ex_psi φ'
    have eL : rsC L ψ = rsC L ψ' := (Finset.mem_filter.1 hφ').2.symm.trans (RingHom.ext fun x => rfl)
    rw [inf_mu (b.au i).inf ψ', ← inf_mu h.au.inf ψ', inf_inv wo hA h b.pos eL]
  choose d hd using ai
  generalize hM : π'.inf (rsC (Lp ⊔ L : Fld) ψ) = M at hd ⊢
  have eX : isobaricInfinitesimalCharacter b.X (rsC L ψ) = (∑ i, (b.m i).toNat * d i) • M := by
    rw [BrauerDataAnyRank.X, inf_comb, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hd, smul_smul]
  have eY : isobaricInfinitesimalCharacter b.Y (rsC L ψ) = (∑ i, (-b.m i).toNat * d i) • M := by
    rw [BrauerDataAnyRank.Y, inf_comb, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hd, smul_smul]
  have e : isobaricInfinitesimalCharacter b.X (rsC L ψ) = isobaricInfinitesimalCharacter b.Y (rsC L ψ) + π.inf (rsC L ψ) := by
    have e1 : isobaricInfinitesimalCharacter b.X (rsC L ψ) = infinityTypeAddHom (rsC L ψ) (b.Y + {cf π b.pos}) := by rw [← hX]; rfl
    rw [e1, map_add]
    have e2 : infinityTypeAddHom (rsC L ψ) {cf π b.pos} = π.inf (rsC L ψ) := by
      show BaseChangeAndInduction.isobaricInfinitesimalCharacter ({cf π b.pos} : Isob L) (rsC L ψ) = _
      simp [isobaricInfinitesimalCharacter]
    rw [e2]; rfl
  rw [eX, eY] at e
  set a := ∑ i, (b.m i).toNat * d i
  set a' := ∑ i, (-b.m i).toNat * d i
  have cS : Multiset.card M = n := by
    obtain ⟨w, -⟩ := wo (Lp ⊔ L : Fld) n π'
    obtain ⟨w1, w2, -⟩ := w (rsC (Lp ⊔ L : Fld) ψ)
    rw [← hM, w1, pz, Multiset.card_map, w2]
  have cT : Multiset.card (π.inf (rsC L ψ)) = n := by
    obtain ⟨w, -⟩ := wo L n π
    obtain ⟨w1, w2, -⟩ := w (rsC L ψ)
    rw [w1, pz, Multiset.card_map, w2]
  have c := congrArg Multiset.card e
  simp only [Multiset.card_add, Multiset.card_nsmul, cS, cT] at c
  have a1 : a = a' + 1 := Nat.eq_of_mul_eq_mul_right b.pos (by rw [c]; ring)
  rw [a1, add_nsmul, one_nsmul] at e
  exact (add_left_cancel e).symm

lemma mem_X {b : BrauerDataAnyRank l n L Lp ι r μ} {a : CF L} (m : a ∈ b.X) : ∃ i, a ∈ b.A i := by
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 m
  exact ⟨i, Multiset.mem_of_mem_nsmul hi⟩

theorem main (wo : T.WtOps) (hA : MtA) (hI : MtI) (pr : MackeyPoleCountAllRanks) (tw : FiniteLevelCharacterTwist) (inf : InducedInfinitesimalChar) (lo : K.Lo)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K)
    (h : DescentHypotheses₂ l n L Lp ι r μ π') (b : BrauerDataAnyRank l n L Lp ι r μ) : ∃ π : Cusp L (Fin n), IsAutomorphicOfWeightAllRanks l n L ι r μ π := by
  have rep := h.rep
  obtain ⟨π, hX⟩ := ex_pi hA hI pr h b
  have mX : MatchesAlmostEverywhere₂ b.X b.θ₁ := matches_sum_nsmul (b.brauerData_term_matches hA hI rep) _
  have mY : MatchesAlmostEverywhere₂ b.Y b.θ₂ := matches_sum_nsmul (b.brauerData_term_matches hA hI rep) _
  have mem : cf π b.pos ∈ b.X := by rw [hX]; simp
  have u : π.Unitary := mX.1 _ mem
  have m3 : MatchesAlmostEverywhere₂ (b.Y + {cf π b.pos}) (b.θ₂ + (b.θ₁ - b.θ₂)) := by
    rw [← hX, add_sub_cancel]; exact mX
  have m4 := SolubleTowers.InductionMatching.matchesAlmostEverywhere_of_add mY m3
  have m5 : MatchesAlmostEverywhere₂ {cf π b.pos} (th ι (AutomorphyLifting.E.hf n) r) := SolubleTowers.InductionMatching.matchesAlmostEverywhere_congr m4 fun g hg => b.th_diff rep g hg
  have conjSelfDual₂ := conjSelfDual_of_matches hA fc h b.pos u m5
  obtain ⟨B₀, hB₀⟩ := h.unr
  have lo1 := fun P => lo n L π P b.pos h.fd u
  obtain ⟨B₁, hB₁⟩ := (lo1 ⊥).2.2.1
  have att : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r := attached_of_match b.pos rep hB₀ hB₁ m5
  have ip := inf_of wo hA tw inf fc h b hX
  have ra : π.IsRegularAlgebraic := (wo L n π).2.2.2.1.2 fun τ => by
    obtain ⟨ψ, rfl⟩ := ex_psi τ
    obtain ⟨M, nd, e⟩ := (wo (Lp ⊔ L : Fld) n π').2.2.2.1.1 h.au.ra (rsC _ ψ)
    exact ⟨M, nd, (ip ψ).trans e⟩
  exact ⟨π, ⟨conjSelfDual₂, ra, fun j => (ip _).trans (h.au.inf j), att⟩⟩

end DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
end
end
section

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
open AutomorphicRepresentationsGL hiding WBC
open LocalLiftingRing (HodgeTateWeightFamily)
open DworkFamily.X PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open DworkFamily.BrauerGaloisStep

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] [NumberField (Lp ⊔ L : Fld)] {ι : Ql l ≃+* ℂ}
  {r : Rep n (Ol l)} {μ : HodgeTateWeightFamily l} {π' : Cusp (Lp ⊔ L : Fld) (Fin n)}

theorem ex_i (nd : NilpotentDescentAllRanks) (ar : SolubleTowers.ArtinReciprocityForCharacters) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM) (tw : FiniteLevelCharacterTwist)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K) (h : DescentHypotheses₂ l n L Lp ι r μ π') (pos : 0 < n)
    {Γ : Type} [Group Γ] (q : Gal L →* Γ) (sur : Function.Surjective q)
    (ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)) (H : Subgroup Γ) (χ : H →* ℂˣ) (nil : Group.IsNilpotent H) :
    ∃ (E : Fld) (_ : NumberField E) (le : L ≤ E) (f : Cusp E (Fin n)) (c : Gal E →* ℂˣ) (η : Hecke E) (A : Isob L),
      (∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H) ∧ Fd E ∧ IsAutomorphicOfWeightAllRanks l n E ι r μ f ∧
      (∀ (g : Gal E) (g' : Gal L) (x : H), (g : G) = g' → q g' = x → c g = χ x) ∧ AutomorphicRepresentationsGL.IsArt c η ∧ AutomorphicTensorProduct.Unit A ∧
      IsWeakAutomorphicInduction le {cf (f.tw η) pos} A := by
  let Hh : Subgroup G := (H.comap q).map (Gal L).subtype
  have memH : ∀ g : Gal L, (g : G) ∈ Hh ↔ q g ∈ H := fun g => by
    constructor
    · rintro ⟨y, hy, e⟩
      have : y = g := Subtype.ext e
      exact this ▸ hy
    · exact fun m => ⟨g, m, rfl⟩
  have hHL : Hh ≤ Gal L := fun g ⟨y, _, e⟩ => e ▸ y.2
  have hLL : Gal (Lp ⊔ L : Fld) ≤ Gal L := Gal_anti le_sup_right
  have hN : Gal (Lp ⊔ L : Fld) ≤ Hh := fun g hg => by
    have e : q ⟨g, hLL hg⟩ = 1 := (ker _).2 hg
    exact (memH ⟨g, hLL hg⟩).2 (e ▸ one_mem _)
  let E : Fld := IntermediateField.fixedField Hh
  have eE : Gal E = Hh := gal_fix hN
  have le : L ≤ E := le_of_Gal (by rw [eE]; exact hHL)
  have le2 : E ≤ Lp ⊔ L := le_of_Gal (by rw [eE]; exact hN)
  have fE : FiniteDimensional ℚ E := fd_le le2
  have nf : NumberField E := { to_finiteDimensional := fE }
  have sub : ∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H := fun g => by rw [eE]; exact memH g
  have hEL : Gal E ≤ Gal L := Gal_anti le
  let φ : Gal E →* H := MonoidHom.mk' (fun g => ⟨q ⟨g, hEL g.2⟩, (sub _).1 g.2⟩) fun a b => by
    apply Subtype.ext
    show q (⟨a, hEL a.2⟩ * ⟨b, hEL b.2⟩) = q _ * q _
    rw [map_mul]
  have hφ : Function.Surjective φ := fun x => by
    obtain ⟨z, hz⟩ := sur x
    exact ⟨⟨z, (sub z).2 (hz ▸ x.2)⟩, Subtype.ext hz⟩
  have hK : (Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E) = φ.ker := by
    ext g
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    constructor
    · exact fun m => Subtype.ext ((ker _).2 m)
    · exact fun m => (ker ⟨g, hEL g.2⟩).1 (congrArg Subtype.val m)
  have cond : ∃ _ : ((Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E)).Normal,
      Group.IsNilpotent (Gal E ⧸ (Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E)) := by
    rw [hK]
    exact ⟨inferInstance, Group.nilpotent_of_surjective
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.toMonoidHom
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.surjective⟩
  obtain ⟨f, au, -⟩ := nd l n L Lp E ι r μ π' h.one h.fd h.tr h.gal h.ram h.rep h.pol h.irr h.unr le le2 cond h.au
  let c : Gal E →* ℂˣ := χ.comp φ
  have fl : SolubleTowers.HasFiniteLevel₅ c := ⟨Lp ⊔ L, inferInstance, fun g hg => by
    have : φ g = 1 := Subtype.ext ((ker _).2 hg)
    show χ (φ g) = 1
    rw [this, map_one]⟩
  obtain ⟨η, art, -⟩ := (ar E).1 c fl
  obtain ⟨cmL, -⟩ := fc L h.fd
  have fdE : Fd E := BrauerDescentConjugateFields.fd_mid h.fd h.tr h.gal le le2
  obtain ⟨cmE, -⟩ := fc E fdE
  have T := tw E n f c η pos au.conjSelfDual₂.1 fl art
  obtain ⟨A, uA, W⟩ := ai L E le (.inr cmL) (.inr cmE) {cf (f.tw η) pos} (fun x m => by
    rw [Multiset.mem_singleton.1 m]; exact T.1)
  refine ⟨E, nf, le, f, c, η, A, sub, fdE, au, fun g g' x e e' => ?_, art, uA, W⟩
  show χ (φ g) = χ x
  congr 1
  apply Subtype.ext
  show q ⟨g, hEL g.2⟩ = x
  rw [← e']
  exact congrArg q (Subtype.ext e)

theorem nonempty_brauerDataAnyRank (nd : NilpotentDescentAllRanks) (ar : SolubleTowers.ArtinReciprocityForCharacters) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM) (tw : FiniteLevelCharacterTwist)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K) (h : DescentHypotheses₂ l n L Lp ι r μ π') :
    Nonempty (BrauerDataAnyRank l n L Lp ι r μ) := by
  have pos : 0 < n := by have := h.one; omega
  let N := (Gal (Lp ⊔ L : Fld)).subgroupOf (Gal L)
  have hN : N.Normal := ⟨fun x hx g => by
    have hx' : (x : G) ∈ Gal (Lp ⊔ L : Fld) := hx
    have hk : (g : G) ∈ Gal (kp L) := Gal_anti inf_le_left g.2
    exact mem_Gal_sup.2 ⟨h.gal.2 _ hk _ (mem_Gal_sup.1 hx').1, ((g * x * g⁻¹ : Gal L)).2⟩⟩
  have fin : Finite (Gal L ⧸ N) := gal_finite (Gal L) (Lp ⊔ L)
  obtain ⟨I, ft, m, H, χ, nil, bra⟩ := CMBaseChange.brauer_induction_nilpotent (Gal L ⧸ N)
  let q : Gal L →* (Gal L ⧸ N) := QuotientGroup.mk' N
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  have ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L) := fun g => by
    rw [show q g = QuotientGroup.mk g from rfl, QuotientGroup.eq_one_iff]; exact Subgroup.mem_subgroupOf
  have ex := fun i => ex_i nd ar ai tw fc h pos q sur ker (H i) (χ i) (nil i)
  choose E nf le f c η A sub fd au cc art un wai using ex
  exact ⟨{ pos := pos, Γ := Gal L ⧸ N, q := q, sur := sur, ker := ker, I := I, m := m, H := H, χ := χ, nil := nil, bra := bra,
           E := E, le := le, sub := sub, fd := fd, f := f, au := au, c := c, cc := cc, η := η, art := art, A := A, un := un, wai := wai }⟩
end DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
end
end
section

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
open AutomorphicRepresentationsGL hiding WBC
open LocalLiftingRing (HodgeTateWeightFamily)
open DworkFamily.X PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open SolubleTowers.InductionMatching DworkFamily.BrauerCharacterPairing
open scoped Topology

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} {μ : HodgeTateWeightFamily l}

theorem twist_one {E Lq : Fld} [NumberField E] [NumberField Lq] (pos : 0 < n) {f : Cusp E (Fin n)}
    (u : f.Unitary) {e : ℤ} (a : AutomorphyLifting.E.IsAttachedHalfExponent f ι e r) (irr : Irr (Gal Lq) (gen r)) (hle : Gal Lq ≤ Gal E) (ψ : Gal E →* ℂˣ)
    (tr : ∀ g : Gal E, (g : G) ∈ Gal Lq → ψ g = 1)
    (m : MatchesAlmostEverywhere₂ {cf f pos} (th ι e r * subgroupExtendByZero₃ fun g : Gal E => ((ψ g : ℂˣ) : ℂ))) : ψ = 1 := by
  have fin : Finite (Gal E ⧸ (Gal Lq).subgroupOf (Gal E)) := by
    have : Finite (G ⧸ Gal Lq) :=
      Subgroup.quotient_finite_of_isOpen _ (IntermediateField.fixingSubgroup_isOpen Lq)
    have : (Gal Lq).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    infer_instance
  have fi : ((Gal Lq).subgroupOf (Gal E)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hk : (Gal Lq).subgroupOf (Gal E) ≤ ψ.ker := fun g hg => tr g hg
  have fk : ψ.ker.FiniteIndex := Subgroup.finiteIndex_of_le hk
  have N0 : ψ.ker.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hN : ∀ g, (ψ g) ^ ψ.ker.index = 1 := fun g => by
    rw [← map_pow]
    exact Subgroup.pow_index_mem ψ.ker g
  obtain ⟨θ, hθ⟩ : ∃ θ : G → (Ol l)ˣ, ∀ g : Gal E, ((θ g : Ol l) : Ql l) = ι.symm (ψ g) := by
    choose w hw using fun g : Gal E => unit_of ι (ψ g) N0 (hN g)
    exact ⟨fun g => if h : g ∈ Gal E then w ⟨g, h⟩ else 1, fun g => by
      dsimp only
      rw [dif_pos g.2]; exact hw g⟩
  have θ1 : ∀ g : Gal E, (g : G) ∈ Gal Lq → θ g = 1 := fun g hg => by
    apply Units.ext
    apply Subtype.ext
    rw [hθ, tr g hg]
    simp
  have θm : ∀ a ∈ Gal E, ∀ b ∈ Gal E, θ (a * b) = θ a * θ b := fun a ha b hb => by
    apply Units.ext
    apply Subtype.ext
    have := hθ (⟨a, ha⟩ * ⟨b, hb⟩)
    rw [map_mul, Units.val_mul, map_mul] at this
    have ea := hθ ⟨a, ha⟩
    have eb := hθ ⟨b, hb⟩
    simp only [Units.val_mul, MulMemClass.coe_mul] at this ⊢
    rw [this, ea, eb]
  obtain ⟨rep, B, hB⟩ := id a
  let R' : Rep n (Ol l) := TensorProductLifting.tw r θ
  have cc : ContinuousOn (fun g : G => (((θ g : Ol l) : Ql l))) (Gal E : Set G) := fun g hg => by
    have hO : IsOpen ((Gal Lq : Subgroup G) : Set G) := IntermediateField.fixingSubgroup_isOpen Lq
    have hU : IsOpen ((fun y => g⁻¹ * y) ⁻¹' ((Gal Lq : Subgroup G) : Set G)) :=
      hO.preimage (continuous_const.mul continuous_id)
    have hg' : g ∈ (fun y => g⁻¹ * y) ⁻¹' ((Gal Lq : Subgroup G) : Set G) := by
      show g⁻¹ * g ∈ Gal Lq
      rw [inv_mul_cancel]; exact one_mem _
    have ev : ∀ᶠ y in 𝓝[(Gal E : Set G)] g, (((θ y : Ol l) : Ql l)) = (((θ g : Ol l) : Ql l)) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hg'), self_mem_nhdsWithin] with y hy hyE
      have e1 : y = g * (g⁻¹ * y) := by group
      have m1 : g⁻¹ * y ∈ Gal E := mul_mem (inv_mem hg) hyE
      have e2 := θm g hg _ m1
      rw [← e1, θ1 ⟨_, m1⟩ hy, mul_one] at e2
      rw [e2]
    exact (continuousWithinAt_const (b := (((θ g : Ol l) : Ql l)))).congr_of_eventuallyEq ev (by rfl)
  have rep' : IsRep (Gal E) R' := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · apply Units.ext
      show (TensorProductLifting.tw r θ (a * b)).val = (TensorProductLifting.tw r θ a).val * (TensorProductLifting.tw r θ b).val
      rw [tw_val', tw_val', tw_val', θm a ha b hb, rep.1 a ha b hb, Units.val_mul, Units.val_mul, smul_mul_smul_comm]
    · have e0 : (fun g => ((gen R' g).val : Matrix (Fin n) (Fin n) (Ql l))) =
          fun g => (((θ g : Ol l) : Ql l)) • (gen r g).val := funext fun g => gen_tw_val r θ g
      rw [e0]
      exact cc.smul rep.2
  obtain ⟨nr, nr0, hnr⟩ := CharactersWithLocalConditions.ram_finite Lq
  have thv : ∀ g ∈ Gal E, th ι e R' g = (th ι e r * subgroupExtendByZero₃ fun g : Gal E => ((ψ g : ℂˣ) : ℂ)) g := fun g hg => by
    rw [Pi.mul_apply, subgroupExtendByZero_of_mem₂ _ hg, th, th, gen_tw_val, Matrix.trace_smul, hθ ⟨g, hg⟩, smul_eq_mul, map_mul,
      RingEquiv.apply_symm_apply]
    ring
  have m' : MatchesAlmostEverywhere₂ {cf f pos} (th ι e R') := matchesAlmostEverywhere_congr m thv
  have a' : AutomorphyLifting.E.IsAttachedHalfExponent f ι e R' := attached_of_match pos rep' (B₀ := B ∪ nr.primeFactors) (B₁ := B)
    (fun P hP o g hg => by
      obtain ⟨-, un, -⟩ := hB P hP fun p m => o p (by simp [m])
      have hI : g ∈ Gal Lq := hnr P (LocalLanglandsCorrespondence.ml.off_ne nr0 hP fun p m => o p (by simp [m])) (Subgroup.mem_inf.1 hg).1
      apply Units.ext
      show (TensorProductLifting.tw r θ g).val = 1
      rw [tw_val', θ1 ⟨g, hle hI⟩ hI, un g hg]
      simp)
    (fun P hP o => (hB P hP o).1) m'
  have irrE : Irr (Gal E) (gen r) := fun V hV => irr V fun h hh => hV h (hle hh)
  obtain ⟨X, hX⟩ := (AutomorphyLifting.E.HalfExponentBaseChange.uniq pos a R' a').2.1 irrE
  have gv : ∀ h ∈ Gal E, (gen R' h).val = X.val * (gen r h).val * (X⁻¹).val := fun h hh => by
    rw [hX h hh]; rfl
  have hXX : X.val * (X⁻¹).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hXX' : (X⁻¹).val * X.val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  obtain ⟨μ, hμ⟩ := schur pos irr X.val fun h hh => by
    have h1 := gv h (hle hh)
    rw [gen_tw_val, θ1 ⟨h, hle hh⟩ hh] at h1
    simp only [Units.val_one, OneMemClass.coe_one, one_smul] at h1
    calc X.val * (gen r h).val = X.val * (gen r h).val * ((X⁻¹).val * X.val) := by rw [hXX', mul_one]
      _ = (X.val * (gen r h).val * (X⁻¹).val) * X.val := by simp only [mul_assoc]
      _ = _ := by rw [← h1]
  ext g
  have h1 := gv g g.2
  have cm : X.val * (gen r g).val = (gen r g).val * X.val := by
    rw [hμ]
    simp [Matrix.smul_mul, Matrix.mul_smul]
  rw [gen_tw_val, cm, mul_assoc, hXX, mul_one] at h1
  have h3 := congrArg (· * ((gen r g)⁻¹).val) h1
  simp only [Matrix.smul_mul] at h3
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one] at h3
  have h4 := congrFun (congrFun h3 ⟨0, pos⟩) ⟨0, pos⟩
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h4
  rw [hθ] at h4
  have h5 := congrArg ι h4
  simpa using h5

variable [NumberField (Lp ⊔ L : Fld)] {π' : Cusp (Lp ⊔ L : Fld) (Fin n)}

theorem ex_E (nd : NilpotentDescentAllRanks) (h : DescentHypotheses₂ l n L Lp ι r μ π') {Γ : Type} [Group Γ] (q : Gal L →* Γ) (sur : Function.Surjective q)
    (ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)) (H : Subgroup Γ) (nil : Group.IsNilpotent H) :
    ∃ (E : Fld) (_ : NumberField E) (le : L ≤ E) (f : Cusp E (Fin n)),
      (∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H) ∧ Gal (Lp ⊔ L : Fld) ≤ Gal E ∧ IsAutomorphicOfWeightAllRanks l n E ι r μ f := by
  let Hh : Subgroup G := (H.comap q).map (Gal L).subtype
  have memH : ∀ g : Gal L, (g : G) ∈ Hh ↔ q g ∈ H := fun g => by
    constructor
    · rintro ⟨y, hy, e⟩
      have : y = g := Subtype.ext e
      exact this ▸ hy
    · exact fun m => ⟨g, m, rfl⟩
  have hHL : Hh ≤ Gal L := fun g ⟨y, _, e⟩ => e ▸ y.2
  have hLL : Gal (Lp ⊔ L : Fld) ≤ Gal L := Gal_anti le_sup_right
  have hN : Gal (Lp ⊔ L : Fld) ≤ Hh := fun g hg => by
    have e : q ⟨g, hLL hg⟩ = 1 := (ker _).2 hg
    exact (memH ⟨g, hLL hg⟩).2 (e ▸ one_mem _)
  let E : Fld := IntermediateField.fixedField Hh
  have eE : Gal E = Hh := gal_fix hN
  have le : L ≤ E := le_of_Gal (by rw [eE]; exact hHL)
  have le2 : E ≤ Lp ⊔ L := le_of_Gal (by rw [eE]; exact hN)
  have fE : FiniteDimensional ℚ E := fd_le le2
  have nf : NumberField E := { to_finiteDimensional := fE }
  have sub : ∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H := fun g => by rw [eE]; exact memH g
  have hEL : Gal E ≤ Gal L := Gal_anti le
  let φ : Gal E →* H := MonoidHom.mk' (fun g => ⟨q ⟨g, hEL g.2⟩, (sub _).1 g.2⟩) fun a b => by
    apply Subtype.ext
    show q (⟨a, hEL a.2⟩ * ⟨b, hEL b.2⟩) = q _ * q _
    rw [map_mul]
  have hφ : Function.Surjective φ := fun x => by
    obtain ⟨z, hz⟩ := sur x
    exact ⟨⟨z, (sub z).2 (hz ▸ x.2)⟩, Subtype.ext hz⟩
  have hK : (Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E) = φ.ker := by
    ext g
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    constructor
    · exact fun m => Subtype.ext ((ker _).2 m)
    · exact fun m => (ker ⟨g, hEL g.2⟩).1 (congrArg Subtype.val m)
  have cond : ∃ _ : ((Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E)).Normal,
      Group.IsNilpotent (Gal E ⧸ (Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E)) := by
    rw [hK]
    exact ⟨inferInstance, Group.nilpotent_of_surjective
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.toMonoidHom
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.surjective⟩
  obtain ⟨f, au, -⟩ := nd l n L Lp E ι r μ π' h.one h.fd h.tr h.gal h.ram h.rep h.pol h.irr h.unr le le2 cond h.au
  exact ⟨E, nf, le, f, sub, by rw [eE]; exact hN, au⟩

theorem pair_x (nd : NilpotentDescentAllRanks) (I : In) (ar : SolubleTowers.ArtinReciprocityForCharacters) (hA : MtA) (h : DescentHypotheses₂ l n L Lp ι r μ π') (pos : 0 < n)
    {Γ : Type} [Group Γ] [Finite Γ] (q : Gal L →* Γ) (sur : Function.Surjective q)
    (ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)) (H : Subgroup Γ) (nil : Group.IsNilpotent H) (ψ : H →* ℂˣ) :
    ∃ p : BaseChangeAndInduction.UnitaryCuspFormPair L, (p.Pole ↔ ψ = 1) ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P → ∃ t : Multiset ℂ, 0 ∉ t ∧
      eulerPolynomial₂ t = p.eul (PolarisedDeformation.pt L P hP).v ∧ ∀ g : Gal L, (g : G) ∈ WW L P →
        th2 ι (AutomorphyLifting.E.hf n) r g * SymmetricPowerDeduction.indChar H ψ (q g) = (t.map (· ^ (-deg L P g))).sum := by
  obtain ⟨E, nf, le, f, sub, hLE, au⟩ := ex_E nd h q sur ker H nil
  have hEL : Gal E ≤ Gal L := Gal_anti le
  obtain ⟨c, η, cc, art, fl, c1⟩ := DworkFamily.BrauerCharacterPairing.ex_c (Lp := Lp) ar q hEL ker sub ψ
  have u : f.Unitary := au.conjSelfDual₂.1
  have m1 := match_of_attached pos u au.att
  obtain ⟨-, -, -, -, -, -, -, -, tw, -⟩ := hA E {cf f pos} 0 (th ι (AutomorphyLifting.E.hf n) r) 0 m1
  have m2 := (tw c η fl art).2.2
  have e1 : twI η {cf f pos} = {cf (f.tw η) pos} := by simp [twI]
  rw [e1] at m2
  have e2 : dualI {cf f pos} = {cf f.dual pos} := by simp [dualI]
  have m3 := matchesAlmostEverywhere_dual I m1
  rw [e2] at m3
  let p : BaseChangeAndInduction.UnitaryCuspFormPair L := ⟨E, le, cf (f.tw η) pos, cf f.dual pos, m2.1 _ (Multiset.mem_singleton_self _),
    m3.1 _ (Multiset.mem_singleton_self _)⟩
  have rep : IsRep (Gal L) r := h.rep
  have τc : ∀ u ∈ Gal L, ∀ g ∈ Gal L, th2 ι (AutomorphyLifting.E.hf n) r (u⁻¹ * g * u) = th2 ι (AutomorphyLifting.E.hf n) r g :=
    fun u hu g hg => th2_conj rep _ hu hg
  refine ⟨p, ⟨fun hp => ?_, fun h1 => ?_⟩, ?_⟩
  ·
    have hp' : dualI {cf (f.tw η) pos} = {cf f.dual pos} := hp
    have m4 := matchesAlmostEverywhere_dual I m2
    rw [hp'] at m4
    have m5 := matchesAlmostEverywhere_dual I m4
    have e3 : dualI {cf f.dual pos} = {cf f pos} := by
      simp only [dualI, Multiset.map_singleton]
      exact congrArg (fun π => ({cf π pos} : Isob E)) f.dual_dual
    rw [e3] at m5
    simp only [inv_inv] at m5
    have one := twist_one pos u au.att h.irr hLE c c1 m5
    ext x
    obtain ⟨z, hz⟩ := sur x
    have := cc ⟨z, (sub z).2 (hz ▸ x.2)⟩ z x rfl hz
    rw [one] at this
    rw [← this]
    rfl
  ·
    have c0 : ∀ g : Gal E, c g = 1 := fun g => by
      have := cc g ⟨g, hEL g.2⟩ ⟨q ⟨g, hEL g.2⟩, (sub _).1 g.2⟩ rfl rfl
      rw [this, h1]
      rfl
    have m4 : MatchesAlmostEverywhere₂ {cf (f.tw η) pos} (th ι (AutomorphyLifting.E.hf n) r) := matchesAlmostEverywhere_congr m2 fun g hg => by
      rw [Pi.mul_apply, subgroupExtendByZero_of_mem₂ _ hg, c0 ⟨g, hg⟩]
      simp
    have e3 : ({cf (f.tw η) pos} : Isob E) = {cf f pos} := eq_of_matchesAlmostEverywhere I m4 m1
    show dualI {cf (f.tw η) pos} = {cf f.dual pos}
    rw [e3, e2]
  · obtain ⟨B, hB⟩ := pair_eulerFactor_induced_match I p (τ := tc (th2 ι (AutomorphyLifting.E.hf n) r) c) m2 m3
      (fun g hg => by
        simp only [tc, th2, Pi.mul_apply]
        ring)
      (res_cls' hEL _ τc c)
    refine ⟨B, fun P hP o => ?_⟩
    obtain ⟨t, t0, te, tg⟩ := hB P hP o
    refine ⟨t, t0, te, fun g hg => ?_⟩
    rw [← tg _ hg]
    exact (ind_fun sur sub ψ c cc _ τc g).symm
end DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
end
end
section

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
open AutomorphicRepresentationsGL hiding WBC
open LocalLiftingRing (HodgeTateWeightFamily)
open DworkFamily.X PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open SolubleTowers.InductionMatching DworkFamily.BrauerCharacterPairing

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} {μ : HodgeTateWeightFamily l}

def Psi (b : BrauerDataAnyRank l n L Lp ι r μ) (i : b.I) : G → ℂ :=
  induceCharacter (Gal L) (Gal (b.E i)) (restrictConjCharacter (Gal (b.E i)) 1 (tc (th ι (AutomorphyLifting.E.hf n) r) (b.c i)))

lemma brauerDataAnyRank_char_finiteLevel [NumberField (Lp ⊔ L : Fld)] (b : BrauerDataAnyRank l n L Lp ι r μ) (i : b.I) : HasFiniteLevel₅ (b.c i) := by
  refine ⟨Lp ⊔ L, inferInstance, fun g hg => ?_⟩
  have hL : (g : G) ∈ Gal L := Gal_anti (b.le i) g.2
  have e : b.q ⟨g, hL⟩ = 1 := (b.ker _).2 hg
  have : ((1 : b.H i) : b.Γ) = b.q ⟨g, hL⟩ := e.symm
  rw [b.cc i g ⟨g, hL⟩ 1 rfl this.symm, map_one]

lemma brauerDataAnyRank_term_matches [NumberField (Lp ⊔ L : Fld)] (b : BrauerDataAnyRank l n L Lp ι r μ) (hA : MtA) (hI : DworkFamily.BrauerGaloisStep.MtI) (rep : IsRep (Gal L) r) (i : b.I) :
    MatchesAlmostEverywhere₂ (b.A i) (Psi b i) := by
  have u : (b.f i).Unitary := (b.au i).conjSelfDual₂.1
  have m1 := match_of_attached b.pos u (b.au i).att
  obtain ⟨-, -, -, -, -, -, -, -, tw, -⟩ := hA (b.E i) {cf (b.f i) b.pos} 0 (th ι (AutomorphyLifting.E.hf n) r) 0 m1
  have m2 := (tw (b.c i) (b.η i) (brauerDataAnyRank_char_finiteLevel b i) (b.art i)).2.2
  have e : twI (b.η i) {cf (b.f i) b.pos} = {cf ((b.f i).tw (b.η i)) b.pos} := by simp [twI]
  rw [e] at m2
  exact hI _ _ (b.le i) (b.A i) _ (tc (th ι (AutomorphyLifting.E.hf n) r) (b.c i))
    (res_cls' (Gal_anti (b.le i)) _ (fun u hu g hg => th_conj rep _ hu hg) _) m2 (b.un i) (b.wai i)

lemma psi_eq (b : BrauerDataAnyRank l n L Lp ι r μ) (rep : IsRep (Gal L) r) (i : b.I) (g : Gal L) :
    Psi b i g = th ι (AutomorphyLifting.E.hf n) r g * SymmetricPowerDeduction.indChar (b.H i) (b.χ i) (b.q g) :=
  ind_fun b.sur (b.sub i) (b.χ i) (b.c i) (b.cc i) _ (fun u hu g hg => th_conj rep _ hu hg) g

theorem pair (nd : NilpotentDescentAllRanks) (px : BaseChangeAndInduction.PoleOrderAtOneComparison) (I : AutomorphicTensorProduct.In) (ar : SolubleTowers.ArtinReciprocityForCharacters) (hA : SolubleTowers.MtA) (hI : DworkFamily.BrauerGaloisStep.MtI) : MackeyPoleCountAllRanks := by
  intro l n _ L Lp _ _ ι r μ π' h b i j
  have : Fintype b.Γ := Fintype.ofFinite _
  have rep : IsRep (Gal L) r := h.rep
  have ex := fun x : b.Γ => pair_x nd I ar hA h b.pos b.q b.sur b.ker (MackeySubgroup (b.H i) (b.H j) x) (nil_x (b.nil i) x)
    (psi (b.χ i) (b.χ j) x)
  choose Q hQ hE using ex
  have uA : AutomorphicTensorProduct.Unit (b.A i) := b.un i
  have uB : AutomorphicTensorProduct.Unit (dualI (b.A j)) := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual (b.un j)
  have mA := brauerDataAnyRank_term_matches b hA hI rep i
  have mB := SolubleTowers.InductionMatching.matchesAlmostEverywhere_dual I (brauerDataAnyRank_term_matches b hA hI rep j)
  have hl : ∀ g : Gal L, Psi b i g * (fun g => Psi b j g⁻¹) (g : G) = th2 ι (AutomorphyLifting.E.hf n) r g *
      (SymmetricPowerDeduction.indChar (b.H i) (b.χ i) (b.q g) * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) (b.q g)⁻¹) := fun g => by
    have e1 := psi_eq b rep i g
    have e2 := psi_eq b rep j g⁻¹
    rw [map_inv] at e2
    show Psi b i g * Psi b j ((g⁻¹ : Gal L) : G) = _
    rw [e1, e2, th2]
    show _ = th ι (AutomorphyLifting.E.hf n) r g * th ι (AutomorphyLifting.E.hf n) r ((g⁻¹ : Gal L) : G) * _
    ring
  have E := eul_eq b.q (b.χ i) (b.χ j) I uA uB mA mB Q (th2 ι (AutomorphyLifting.E.hf n) r) hl hE
  have C := px L _ _ (fun z : ((b.A i).ToType × (dualI (b.A j)).ToType) × Fin (Fintype.card (b.H i) * Fintype.card (b.H j)) =>
    pr0 z.1.1.1 z.1.2.1 (uA _ Multiset.coe_mem) (uB _ Multiset.coe_mem))
    (fun z : (Σ x : b.Γ, Fin (Fintype.card (MackeySubgroup (b.H i) (b.H j) x))) => Q z.1) E
  simp only [pair_pole_iff_eq_dual, hQ] at C
  rw [card_rep (fun u : (b.A i).ToType × (dualI (b.A j)).ToType => u.2.1 = dl u.1.1), card_pairs] at C
  have cr := card_sig (fun x => Fintype.card (MackeySubgroup (b.H i) (b.H j) x)) (fun x => psi (b.χ i) (b.χ j) x = 1)
  replace C : ((b.A i).map fun x => (dualI (b.A j)).count (dl x)).sum * (Fintype.card (b.H i) * Fintype.card (b.H j)) =
      ∑ x : b.Γ, if psi (b.χ i) (b.χ j) x = 1 then Fintype.card (MackeySubgroup (b.H i) (b.H j) x) else 0 := C.trans (by convert cr)
  have e0 : ((b.A i).map fun x => (dualI (b.A j)).count (dl x)).sum = ipI (b.A i) (b.A j) := by
    refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
    exact Multiset.count_map_eq_count' _ _ cuspForm_dual_injective x
  rw [e0] at C
  have M := mackey_inner_indChar_eq_sum_card (b.χ i) (b.χ j)
  have C' := congrArg (Nat.cast : ℕ → ℂ) C
  push_cast at C'
  have N0 : (Fintype.card (b.H i) : ℂ) * Fintype.card (b.H j) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  apply mul_left_cancel₀ N0
  have M' : (Fintype.card (b.H i) : ℂ) * Fintype.card (b.H j) * b.ip i j =
      ∑ x : b.Γ, if psi (b.χ i) (b.χ j) x = 1 then (Fintype.card (MackeySubgroup (b.H i) (b.H j) x) : ℂ) else 0 := by
    rw [BrauerDataAnyRank.ip, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
    exact M
  rw [M', mul_comm, C']
end DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
end
end
section

open NumberField Filter
open scoped Classical Pointwise

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks
open AutomorphicRepresentationsGL hiding WBC
open DworkFamily.X PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers

theorem brauer_descent_anyRank (dt : AutomorphicTowerDescent) (wo : T.WtOps) (I : AutomorphicTensorProduct.In) (hA : MtA) (ar : SolubleTowers.ArtinReciprocityForCharacters) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K) (px : BaseChangeAndInduction.PoleOrderAtOneComparison) (lo : K.Lo)
    (gl : BaseChangeAndInduction.Glob) (LG : BaseChangeAndInduction.GammaComparisonOverExtensions) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (ss : DworkFamily.BrauerDescentLocalParameters.SameRefl) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) : AutomorphyDescentAllRanks := by
  intro l n _ L Lp _ _ ι r μ π' one fd tr gal ram rep pol irr unr au
  have nd : ConjugateSelfDualDescent.NilpotentDescentAllRanks := ConjugateSelfDualDescent.nilpotentDescentAllRanks_of_towerDescent dt
  have hI : DworkFamily.BrauerGaloisStep.MtI := DworkFamily.BrauerGaloisStep.mtI I
  have tw : DworkFamily.BrauerGaloisStep.FiniteLevelCharacterTwist := DworkFamily.BrauerGaloisStep.tw gl ar
  have h : ConjugateSelfDualDescent.DescentHypotheses₂ l n L Lp ι r μ π' := ⟨one, fd, tr, gal, ram, rep, pol, irr, unr, au⟩
  obtain ⟨b⟩ := ConjugateSelfDualDescent.nonempty_brauerDataAnyRank nd ar ai tw fc h
  exact ConjugateSelfDualDescent.main wo hA hI (ConjugateSelfDualDescent.pair nd px I ar hA hI) tw (DworkFamily.inducedInfinitesimalChar_of_functionalEquation LG gl FE ss G MS) lo fc h b
end DworkFamily.FontaineMazurAllRanks

end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.SatakeParameterDescent
open PolarisedDeformation DworkFamily DworkFamily.BrauerFrobeniusData

variable {l n : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}

lemma cpow_pow (q f : ℕ) (s : ℂ) : (((q ^ f : ℕ) : ℂ)) ^ s = ((q : ℂ) ^ s) ^ f := by
  induction f with
  | zero => simp
  | succ f ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

def tv (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] (r : Rep n (Ol l)) (e : ℤ) (v : AutomorphicTensorProduct.Pl F) : Multiset ℂ :=
  (FrobeniusMultisetAtPlace ι F r v).map fun a => (GaloisComparison.qq F (WeilDeligneTheory.ptV F v).P : ℂ) ^ (-((e : ℂ) / 2)) * a

theorem hp_pol {k : Fld} [NumberField k] {P : Ideal Zb} (π : Cusp k (Fin n)) (e : ℤ) (hP : P.IsMaximal) :
    AutomorphyLifting.E.hp π e P hP =
      AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((AutomorphicTensorProduct.sat (π.loc (pt k P hP).v)).map fun α => (GaloisComparison.qq k P : ℂ) ^ ((e : ℂ) / 2) * α) := by
  simp [AutomorphyLifting.E.hp, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map]

theorem unr_down {k : Fld} [NumberField k] (h : F ≤ k) {π : Cusp k (Fin n)} {e : ℤ} (a : AutomorphyLifting.E.IsAttachedHalfExponent π ι e r) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ P : Ideal Zb, P.IsMaximal → (N : Zb) ∉ P → Unram F P r := by
  obtain ⟨B, hB⟩ := a.2
  obtain ⟨N₁, h₁, o₁⟩ := exN B
  obtain ⟨N₂, h₂, o₂⟩ := ram_finite k
  refine ⟨N₁ * N₂, mul_ne_zero h₁ h₂, fun P hP c g hg => ?_⟩
  rw [Nat.cast_mul] at c
  have c₁ : (N₁ : Zb) ∉ P := fun d => c (P.mul_mem_right _ d)
  have c₂ : (N₂ : Zb) ∉ P := fun d => c (P.mul_mem_left _ d)
  exact (hB P hP (o₁ P c₁)).2.1 g ⟨hg.1, o₂ P c₂ hg.1⟩

theorem ae_sat {k : Fld} [NumberField k] (h : F ≤ k) (hr : IsHom (Gal F) (gen r)) {π : Cusp k (Fin n)} {e : ℤ}
    (a : AutomorphyLifting.E.IsAttachedHalfExponent π ι e r) :
    ∀ᶠ x in cofinite, AutomorphicTensorProduct.sat (π.loc x) = (tv ι F r e (AutomorphicTensorProduct.und h x)).map (· ^ AutomorphicTensorProduct.fd h x) := by
  obtain ⟨N, h0, hN⟩ := unr_down (F := F) h a
  obtain ⟨B, hB⟩ := a.2
  obtain ⟨N₁, h₁, o₁⟩ := exN B
  filter_upwards [ae_N k (mul_ne_zero h0 h₁)] with x hx
  obtain ⟨P, hP, ox⟩ := WeilDeligneTheory.exists_over k x
  obtain rfl : (pt k P hP).v = x := IsDedekindDomain.HeightOneSpectrum.ext ox
  have := hP
  have c := hx P ox
  rw [Nat.cast_mul] at c
  have c₀ : (N : Zb) ∉ P := fun d => c (P.mul_mem_right _ d)
  have c₁ : (N₁ : Zb) ∉ P := fun d => c (P.mul_mem_left _ d)
  have eu : AutomorphicTensorProduct.und h (pt k P hP).v = (pt F P hP).v := ke.under_place_point_of_le F k P hP h
  rw [eu]
  set v := (pt F P hP).v with hv
  have ov : P.under (𝓞 F) = v.asIdeal := rfl
  have hu : ∀ P' : Ideal Zb, P'.IsMaximal → P'.under (𝓞 F) = v.asIdeal → Unram F P' r := fun P' hP' o =>
    hN P' hP' (N_same (ov.trans o.symm) c₀)
  have fr := Mv_spec (ι := ι) hr hu hP ov
  have hq := b6b.residueCard_eq_pow_fd h hP
  set f := AutomorphicTensorProduct.fd h (pt k P hP).v with hf
  obtain ⟨φ, hφ⟩ := exists_frob k P
  have e1 := b6b.charpoly_frobenius_extension_eq_pow h hr fr hq hφ
  have e2 := (hB P hP (o₁ P c₁)).2.2 φ hφ
  rw [hp_pol] at e2
  have e3 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj (e2.symm.trans e1)
  have q0 : (GaloisComparison.qq k P : ℂ) ≠ 0 := by
    have := WeilDeligneTheory.one_lt_residueCard₁₃ k P
    exact_mod_cast (by omega : GaloisComparison.qq k P ≠ 0)
  have eq : GaloisComparison.qq F (WeilDeligneTheory.ptV F v).P = GaloisComparison.qq F P := by
    have e0 : (WeilDeligneTheory.ptV F v).P.under (𝓞 F) = P.under (𝓞 F) := (WeilDeligneTheory.ptV F v).ov.trans ov.symm
    unfold GaloisComparison.qq; rw [e0]
  have e4 : AutomorphicTensorProduct.sat (π.loc (pt k P hP).v) =
      (FrobeniusMultisetAtPlace ι F r v).map (fun a => (GaloisComparison.qq k P : ℂ) ^ (-((e : ℂ) / 2)) * a ^ f) := by
    have := congrArg (Multiset.map fun a => (GaloisComparison.qq k P : ℂ) ^ (-((e : ℂ) / 2)) * a) e3
    rw [Multiset.map_map, Multiset.map_map] at this
    have e5 : ∀ α : ℂ, (GaloisComparison.qq k P : ℂ) ^ (-((e : ℂ) / 2)) * ((GaloisComparison.qq k P : ℂ) ^ ((e : ℂ) / 2) * α) = α :=
      fun α => by rw [← mul_assoc, ← Complex.cpow_add _ _ q0]; simp
    simp only [Function.comp_def, e5, Multiset.map_id'] at this
    exact this
  have e6 : tv ι F r e v = (FrobeniusMultisetAtPlace ι F r v).map fun a => (GaloisComparison.qq F (WeilDeligneTheory.ptV F v).P : ℂ) ^ (-((e : ℂ) / 2)) * a := rfl
  rw [e4, e6, Multiset.map_map, eq]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp_apply, mul_pow, hq]
  rw [cpow_pow]
end DworkFamily.FontaineMazurAllRanks.SatakeParameterDescent
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DworkFamily.FontaineMazurAllRanks
open PolarisedDeformation AutomorphicTensorProduct DworkFamily DworkFamily.F DworkFamily.X

namespace SatakeParameterDescent
def CuspidalDescentRelation (l n : ℕ) [Fact l.Prime] {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (μ : HodgeTateWeightFamily l)
    (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (A : Isob Q.k) : Prop :=
  ∃ (π : Cusp Q.k (Fin n)) (hn : 0 < n), A = {cf π hn} ∧ Irr (Gal Q.k) (gen r) ∧ IsAutomorphicOfWeightAllRanks l n Q.k ι r μ π
end SatakeParameterDescent

theorem automorphicCMFieldDescent_of_weakBaseChange (dn : TotallyRealFunctoriality.Down) (ga : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (gl : BaseChangeAndInduction.Glob)
    (ex : BaseChangeAndInduction.LocalExponentBounds) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (pl : AutomorphicTensorProduct.Places) (sf : AutomorphicTensorProduct.SplitF) : AutomorphicCMFieldDescent := by
  intro l n _ F _ _ ι r μ B₀ h1 rep pol fam
  have hn : 0 < n := by omega
  have hr : IsHom (Gal F) (gen r) := hu.hom_gen rep.1
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F := Or.inr inferInstance
  have hyp : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ A, SatakeParameterDescent.CuspidalDescentRelation l n ι r μ Q A ∧
      ∀ᶠ x in cofinite, satI A x = (SatakeParameterDescent.tv ι F r (AutomorphyLifting.E.hf n) (und Q.le x)).map (· ^ fd Q.le x) := by
    intro Q hQ
    obtain ⟨π, c, e⟩ := fam Q hQ
    refine ⟨{cf π hn}, ⟨π, hn, rfl, c, e⟩, ?_⟩
    filter_upwards [SatakeParameterDescent.ae_sat Q.le hr e.att] with x hx
    simpa only [satI, Multiset.singleton_bind] using hx
  obtain ⟨U, hU⟩ := dn F (SatakeParameterDescent.tv ι F r (AutomorphyLifting.E.hf n)) (SatakeParameterDescent.CuspidalDescentRelation l n ι r μ) B₀ tF hyp
  obtain ⟨Q₀, A₀, s₀, ⟨π₀, _, rfl, _, a₀⟩, rk₀, w₀, _, un₀, _⟩ := hU ∅
  have uπ₀ : π₀.Unitary := a₀.conjSelfDual₂.1
  have uU : AutomorphicTensorProduct.Unit U := un₀ (kb2.unitary_isobaric_singleton₂ hn uπ₀)
  obtain ⟨a, rfl⟩ := BrauerFrobeniusData.single bcw wops smo tF (Or.inr inferInstance) Q₀.le uU (π := cf π₀ hn) uπ₀ w₀
  have ra : a.rk = n := by
    rw [DworkFamily.F.FrobeniusDataRankOne.rk1, DworkFamily.F.FrobeniusDataRankOne.rk1] at rk₀
    exact rk₀
  obtain ⟨⟨m, ρ⟩, hm⟩ := a
  obtain rfl : m = n := ra
  have uρ : ρ.Unitary := uU _ (Multiset.mem_singleton_self _)
  have raρ : ρ.IsRegularAlgebraic := BiquadraticInfinitesimalCharacter.regularAlgebraic_of_weakBaseChange_square bcw wops smo ibc Q₀ hn uρ uπ₀ w₀ a₀.ra
  have muρ : InfMu ι μ ρ := BiquadraticInfinitesimalCharacter.mu_sq bcw wops smo ibc Q₀ hn uρ uπ₀ w₀ a₀.inf
  have key : ∀ B : Finset (AutomorphicTensorProduct.Pl F), ∃ (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (π : Cusp Q.k (Fin m)), Q.Spl (B₀ ∪ B) ∧
      Irr (Gal Q.k) (gen r) ∧ IsAutomorphicOfWeightAllRanks l m Q.k ι r μ π ∧ BaseChangeAndInduction.IsExactAtSplitPlaces Q.le {cf ρ hn} {cf π hn} := by
    intro B
    obtain ⟨Q, A, s, ⟨π, _, rfl, b3, b5⟩, -, -, e, -, -⟩ := hU B
    exact ⟨Q, π, s, b3, b5, e⟩
  obtain ⟨P₀, hP₀⟩ := Ideal.exists_maximal Zb
  have hs : ∀ᶠ u in cofinite, (ρ.loc u).Sph := (gl F m ρ (pt F P₀ hP₀).v hn).2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨ρ, ⟨uρ, inferInstance, ?_⟩, raρ, muρ, rep, ?_⟩
  · have u1 : AutomorphicTensorProduct.Unit ({cf (ρ.cj (IsCMField.complexConj F).toRingEquiv) hn} : Isob F) :=
      kb2.unitary_isobaric_singleton₂ hn (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary uρ _)
    have u2 : AutomorphicTensorProduct.Unit ({cf ρ.dual hn} : Isob F) := kb2.unitary_isobaric_singleton₂ hn uρ.dual
    refine kb2.cusp_injective_isobaric_singleton (smo F _ _ u1 u2 ?_)
    have inj : Function.Injective (cv : AutomorphicTensorProduct.Pl F → AutomorphicTensorProduct.Pl F) := fun a b e => by
      rw [← BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField sf a, ← BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField sf b, e]
    filter_upwards [hs, inj.tendsto_cofinite.eventually hs] with u a b
    obtain ⟨Q, π, s, -, aut, e⟩ := key {u, cv u}
    have hsp : Q.Spl {u, cv u} := fun v hv => s v (Finset.mem_union_right _ hv)
    have := BrauerFrobeniusData.satake_complexConj_eq_satake_dual sf gl ex hn uρ a b (BrauerFrobeniusData.sat_inv pl sf gl ex Q hn uρ aut.conjSelfDual₂ e hsp a b)
    simpa only [satI, Multiset.singleton_bind] using this
  · obtain ⟨Nr, nr0, hNr⟩ := SatakeParameterDescent.unr_down (F := F) Q₀.le a₀.att
    obtain ⟨Ns, ns0, hNs⟩ := DworkFamily.F.FrobeniusDataRankOne.exN_ae hs
    have l0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
    have hN0 : Nr * (l * Ns) ≠ 0 := mul_ne_zero nr0 (mul_ne_zero l0 ns0)
    refine ⟨(Nr * (l * Ns)).primeFactors, fun P hP o => ?_⟩
    have c := BrauerFrobeniusData.off_N hN0 hP.isPrime o
    rw [Nat.cast_mul, Nat.cast_mul] at c
    have un : Unram F P r := hNr P hP fun d => c (P.mul_mem_right _ d)
    have nl : (l : Zb) ∉ P := fun d => c (P.mul_mem_left _ (P.mul_mem_right _ d))
    have sph : (ρ.loc (pt F P hP).v).Sph := hNs P hP fun d => c (P.mul_mem_left _ (P.mul_mem_left _ d))
    obtain ⟨Q, π, s, irr, aut, e⟩ := key {(pt F P hP).v}
    have m₀ := s (pt F P hP).v (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have uπ : π.Unitary := aut.conjSelfDual₂.1
    refine ⟨⟨hP, sph⟩, un, fun φ hφ => ?_⟩
    have := hP
    have hx : und Q.le (pt Q.k P hP).v = (pt F P hP).v := ke.under_place_point_of_le F Q.k P hP Q.le
    obtain ⟨b1, b2⟩ := BrauerFrobeniusData.exact pl sf gl ex Q hn uρ uπ e m₀.1 m₀.2.1 sph hx
    obtain ⟨f1, _⟩ := BrauerFrobeniusData.spl_data pl sf Q m₀.1 m₀.2.1 hx
    have hq : GaloisComparison.qq Q.k P = GaloisComparison.qq F P := by
      have := b6b.residueCard_eq_pow_fd Q.le hP
      rwa [f1, pow_one] at this
    have cmp := (ga l m Q.k ι π hn (ke.isUnramifiedCMField_of_base Q.k Q.base) aut.conjSelfDual₂ aut.ra).2 r aut.att (hu.semisimple_of_irreducible₁₀ irr)
    have fr := ((cmp.2 P hP nl).1 ⟨hP, b1⟩)
    obtain ⟨ψ, hψ⟩ := exists_frob Q.k P
    have hψF : IsFrob F P ψ := ⟨Gal_anti Q.le hψ.1, fun z => by
      have := hψ.2 z
      rwa [show Nat.card (𝓞 Q.k ⧸ P.under (𝓞 Q.k)) = Nat.card (𝓞 F ⧸ P.under (𝓞 F)) from hq] at this⟩
    have h3 : φ⁻¹ * ψ ∈ Ine P ⊓ Gal F :=
      Subgroup.mem_inf.2 ⟨ClassFieldsTheory.A.frob_eq hφ hψF, Subgroup.mul_mem _ (Subgroup.inv_mem _ hφ.1) hψF.1⟩
    have h4 : gen r (φ⁻¹ * ψ) = 1 := by
      have := un _ h3
      simp [gen, this]
    have h5 : gen r ψ = gen r φ := by
      have := hr _ (inv_mem hφ.1) _ hψF.1
      rw [h4, hr.inv hφ.1] at this
      exact (inv_mul_eq_one.1 this.symm).symm
    have h6 : gen r φ⁻¹ = gen r ψ⁻¹ := by rw [hr.inv hφ.1, hr.inv hψF.1, h5]
    rw [h6, fr.2 ψ hψ]
    simp only [AutomorphyLifting.E.hp, b2, hq]
end DworkFamily.FontaineMazurAllRanks

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.CyclotomicTowerAnyRank
open PolarisedDeformation PolarisedDeformation.ke DworkFamily DworkFamily.SolubleExtensionTower DworkFamily.Q DworkFamily.Q.CyclotomicTowerComposite

theorem splitCyclotomicTower_aux : SplitCyclotomicTower := by
  intro k N n u fk hp _ hs
  have h1 : 1 < N := by have := hp.three; omega
  have hK := SolubleExtensionTower.K0_le_cyc N n u
  have f1 := fd_cyc (by omega : 0 < N)
  have fK : FiniteDimensional ℚ (K0 N n u) := FiniteDimensional.of_injective
    (IntermediateField.inclusion hK).toLinearMap (IntermediateField.inclusion_injective hK)
  have hfd : ∀ L m : Fld, FieldTower₃ k L → m ≤ K0 N n u → Fd (L ⊔ m) := fun L m tL hm =>
    fd_sup_of_le_cyclotomic (fieldTower_isUnramifiedCMField_and_le tL fk).1 h1 (hm.trans hK) fun P hP hNP =>
      spl_of_tower tL (fieldTower_isUnramifiedCMField_and_le tL fk).1 (hs P hP hNP)
  have ram : ∀ P : Ideal Zb, P.IsMaximal → Spl k P ∨ Ine P ≤ Gal (K0 N n u) := fun P hP => by
    by_cases hNP : (N : Zb) ∈ P
    · exact Or.inl (hs P hP hNP)
    · exact Or.inr fun g hg => Gal_anti hK (F.RootOfUnityExponent.inertia_le_gal_cyclotomic hP h1 hNP hg)
  have nG : (Gal (K0 N n u)).Normal := ⟨fun g hg a => norm_cyc h1 hK a hg⟩
  have sol : SolStep ⊥ (K0 N n u) := ⟨bot_le, fK, inferInstance, Group.isSolvable_of_comm fun a b => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    exact Gal_anti hK (comm_cyc h1 (b : G) (a : G))⟩
  exact SolubleExtensionTower.tower_sup_of_solubleStep fk hfd ram _ ⊥ k rfl sol bot_le Relation.ReflTransGen.refl

end DworkFamily.FontaineMazurAllRanks.CyclotomicTowerAnyRank

namespace DworkFamily.FontaineMazurAllRanks
theorem splitCyclotomicTower_holds : SplitCyclotomicTower := CyclotomicTowerAnyRank.splitCyclotomicTower_aux
end DworkFamily.FontaineMazurAllRanks

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks
open PolarisedDeformation DworkFamily
namespace CyclotomicActionGenerator
open DworkFamily.Q.GaussPeriodGaloisAction

variable {n N : ℕ}

lemma cop_of_order {e u j : ℕ} (n0 : 0 < n) (heN : e ∣ N) (hu : orderOf (u : ZMod N) = n)
    (ho : orderOf ((u : ZMod e) ^ j) = n) : Nat.Coprime n j := by
  have h1 : (u : ZMod e) ^ n = 1 := by
    have := congrArg (ZMod.castHom heN (ZMod e)) (hu ▸ pow_orderOf_eq_one (u : ZMod N))
    rwa [map_pow, map_natCast, map_one] at this
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left n j
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right n j
  have d0 : 0 < Nat.gcd n j := Nat.gcd_pos_of_pos_left _ n0
  have a0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · omega
    · exact h
  have h2 : ((u : ZMod e) ^ j) ^ a = 1 := by
    have : j * a = n * b := by
      apply Nat.eq_of_mul_eq_mul_left d0
      calc Nat.gcd n j * (j * a) = (Nat.gcd n j * a) * j := by ring
        _ = n * (Nat.gcd n j * b) := by rw [← ha, ← hb]
        _ = Nat.gcd n j * (n * b) := by ring
    rw [← pow_mul, this, pow_mul, h1, one_pow]
  have h3 : n ≤ a := Nat.le_of_dvd a0 (ho ▸ orderOf_dvd_of_pow_eq_one h2)
  have h4 : Nat.gcd n j ≤ 1 := by
    by_contra h
    have : 2 * a ≤ Nat.gcd n j * a := Nat.mul_le_mul_right _ (by omega)
    omega
  exact Nat.le_antisymm h4 d0

lemma exists_sig {K : Fld} {P : Ideal Zb} [hP : P.IsPrime] {u e : ℕ} (par : IsDworkParameterAnyRank N n u) (he : e.Prime) (heN : e ∣ N)
    (hK : K0 N n u ≤ K) (heP : (e : Zb) ∉ P) {φ : G} (hφ : IsFrob K P φ)
    (hq : orderOf (GaloisComparison.qq K P : ZMod e) = n) :
    ∃ σ : Fin n → G, ∀ i, σ i ∈ Gal K ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val) := by
  have n0 : 0 < n := par.np.pos
  have N0 : 0 < N := by have := par.three; omega
  have : Fact e.Prime := ⟨he⟩
  have : NeZero e := ⟨he.ne_zero⟩
  obtain ⟨a, j, hj, ea, hact⟩ := act_K0 (u := u) N0 n0 (Gal_anti hK hφ.1)
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb e
  have hξN : ξ ^ N = 1 := by
    obtain ⟨m, rfl⟩ := heN
    rw [pow_mul, hξ.pow_eq_one, one_pow]
  have h1 : ξ ^ a = ξ ^ GaloisComparison.qq K P := by
    rw [← hact ξ hξN, FrobeniusMonomialShape.frob_root heP hφ hξ.pow_eq_one]
  have h2 : (a : ZMod e) = (GaloisComparison.qq K P : ZMod e) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 (hξ.pow_inj (Nat.mod_lt _ he.pos) (Nat.mod_lt _ he.pos)
      (by rw [← pow_eq_pow_mod _ hξ.pow_eq_one, ← pow_eq_pow_mod _ hξ.pow_eq_one, h1]))
  have h3 : (a : ZMod e) = (u : ZMod e) ^ j := by
    have := congrArg (ZMod.castHom heN (ZMod e)) ea
    rwa [map_natCast, map_pow, map_natCast] at this
  have cop : Nat.Coprime n j := cop_of_order n0 heN par.ord (by rw [← h3, h2, hq])
  obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop.symm par.np.one_lt
  have hu : (u : ZMod N) ^ (j * m) = u := by
    rw [← pow_mod_orderOf, par.ord, hm.2, pow_one]
  refine ⟨fun i => φ ^ (m * i.val), fun i => ⟨pow_mem hφ.1 _,
    FrobeniusMonomialShape.actsOnRootsOfUnityByPow_of_natCast (b := a ^ (m * i.val)) ?_ fun z hz => pow_act hact hz _⟩⟩
  rw [Nat.cast_pow, ea, ← pow_mul, ← mul_assoc, pow_mul, hu]

end CyclotomicActionGenerator

theorem bigWeX : DworkBigImageWeight := by
  intro N n u l e _ jl ιl Jl Fl K _ c χ D par he heN hlN hl fd hK0 hc hc0 dv hD hTy hχ hDec
  obtain ⟨P, hPD⟩ := hD
  obtain ⟨tp, tJ, tl, hP, hlP, ϑ, T, tc, hto, tI⟩ := hTy P hPD
  have n0 : 0 < n := par.np.pos
  have N0 : 0 < N := by have := par.three; omega
  have hcK : c ∈ K := (show kp K ≤ K from inf_le_left) hc
  have fdK : FiniteDimensional ℚ K := inferInstance
  have := hP
  have heP : (e : Zb) ∉ P := fun h =>
    he.one_lt.ne' (Nat.Coprime.eq_one_of_dvd tc (ha.prime_dvd_residue_card fdK hP he h))
  obtain ⟨φ, hφ⟩ := exists_frob K P
  obtain ⟨σ, hσ⟩ := CyclotomicActionGenerator.exists_sig par he heN hK0 heP hφ hto
  obtain ⟨θ, b, e', -, -, -, -, hind⟩ := Fl.fer K c fdK hK0 hcK hc0
  obtain ⟨W0, hI, X, hX⟩ := hind σ hσ
  have hinj : ∀ i j : Fin n, (σ i)⁻¹ * σ j ∈ Gal (cyc N) → i = j := fun i j h =>
    DworkFamily.Q.GaussPeriodGaloisAction.sig_inj N0 par.ord (fun i => (hσ i).2) h
  have hcn : Gal (K ⊔ cyc N) ≤ Gal (cyc N) := Gal_sup_le_right
  have hN0 : (0 : Qb) ^ N ≠ c := by rw [zero_pow N0.ne']; exact hc0.symm
  have hr : IsRep (Gal K) (TensorProductLifting.tw (Fl.R c 0) χ) :=
    AutomorphicRepresentationsGL.rep_tw (Fl.rep K c 0 fdK hK0 hcK (zero_mem _) hc0 hN0) (TensorProductLifting.isRep_diagonalCharacters_iff.1 hχ 0)
  have hY : ∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono ((rd X)⁻¹ * red (TensorProductLifting.tw (Fl.R c 0) χ) g * ((rd X)⁻¹)⁻¹) τ :=
    fun g hg => by
      obtain ⟨τ, h⟩ := FrobeniusMonomialShape.perm_col hcn hinj hI hg
      exact ⟨τ, fun i j hij => by rw [FrobeniusMonomialShape.mono_tw hX χ hg, h i j hij]; simp⟩
  have hun : UnramIn l K := fun Q hQ hlQ => (Ine_le_Dec Q).trans (hDec Q hQ hlQ)
  have lN : Nat.Coprime l N := by
    have h1 : Nat.gcd l N = Nat.gcd 1 N := hlN.gcd_eq
    simpa using h1
  have hIl : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∀ g ∈ Ine Q,
      LarsenPink.Mono ((rd X)⁻¹ * red (TensorProductLifting.tw (Fl.R c 0) χ) g * ((rd X)⁻¹)⁻¹) 1 :=
    fun Q hQ hlQ g hg i j hij => by
      have gK : g ∈ Gal K := hun Q hQ hlQ hg
      have gc : g ∈ Gal (cyc N) := TotallyRealModularity.P.T.unram_cyc' N0 lN Q hQ hlQ hg
      rw [FrobeniusMonomialShape.mono_tw hX χ gK, FrobeniusMonomialShape.diag_cyc hcn hinj hI gK gc i j (by simpa using hij)]
      simp
  have ml : n < l := by omega
  obtain ⟨g0, hg0, hg0o⟩ := T.2.2.2
  have irr := ha.residual_irreducible_of_monomial_inertia ha.cycTot fdK hr tp tl.symm (ha.lt_of_primeOrderBound_lt tJ) (by omega) hP hlP T tc hto tI
    hg0 hg0o hφ hun hY hIl
  exact ha.big_of (fun h => by omega) irr (ha.as_of_mono fdK hr ml n0 hY irr)

end DworkFamily.FontaineMazurAllRanks

end
end
section

namespace DworkFamily.FontaineMazurAllRanksInputs
open DworkFamily.F DworkFamily.X DworkFamily.FontaineMazurAllRanks

open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem stageEIn : PrimeSwitchIrreducible ∧ AutomorphyDescentAllRanks ∧ AutomorphicTowerDescent ∧ AutomorphicCMFieldDescent ∧ QuadraticStepKeepsDisjoint ∧ BigImageTwistStable ∧ DworkParameterChoice :=
  have h := LocalLanglandsCorrespondence.Top.coh
  have O : TotallyRealFunctoriality.Open := LocalLanglandsCorrespondence.LocalLanglandsMain.op h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := AutomorphicTensorProduct.TensorProductFromCohomology.lifting_hypotheses_bundle_of h
  have dT : AutomorphicTowerDescent := automorphicTowerDescent_of_DeT0_of_Up AutomorphyLifting.E.towerDescent_holds_everyRank lifting_auxiliary_third_holds
  have dC : AutomorphyDescentAllRanks := brauer_descent_anyRank dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : AutomorphicCMFieldDescent := automorphicCMFieldDescent_of_weakBaseChange O.op4.op1.dn AutomorphyLifting.E.gal0Main SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have seed : SeedX := DworkFamily.AutomorphicInductionAllRanks.seedX_of X.S.sp X.S.desc AutomorphyLifting.E.at' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have sw : PrimeSwitchIrreducible := primeSwitchIrreducible_of_onCyclotomic (primeSwitchIrreducibleOnCyclotomic_of_clifford DworkFamily.ResidualMatchingAllRanks.cliffordCentralExtension_holds AutomorphyLifting.X.liftMMain (AutomorphyLifting.E.automorphy_lifting_split (AutomorphyLifting.E.inp AutomorphyLifting.spec)) AutomorphyLifting.E.gal0Main
    seed (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) AutomorphyLifting.E.at' PolarisedDeformation.K.ch PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p))
  have s0 : DworkParameterChoice := step0x DworkFamily.Z.existsSplitPrime_holds splitCyclotomicTower_holds (twistingCharacterExists_of_cmCharacterExistence DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM
    TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain bigl bigWeX (DworkFamily.DeterminantClassAllRanks.modulus_choice_any_rank (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) residualTwistRationalModel_holds
  ⟨sw, dC, dT, dF, quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain, big_image_twist_stable, s0⟩

end DworkFamily.FontaineMazurAllRanksInputs

namespace DworkFamily
open DworkFamily.F

theorem fontaineMazur_odd_of_picardLefschetz (pl : DworkPicardLefschetzHypothesis) : FontaineMazurOddRankAtLeastThree :=
  have ⟨sw, dC, dT, dF, q, tw, s0⟩ := FontaineMazurAllRanksInputs.stageEIn
  DworkFamily.FontaineMazurAllRanks.fontaineMazur_odd_rank_of pl (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank) (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_odd_of_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds)
    sw dC dT dF q tw s0

theorem fontaineMazur_all_of_picardLefschetz_disc (pl : DworkPicardLefschetzHypothesis) (disc : DiscHyp) : FontaineMazurRankAtLeastThree :=
  have ⟨sw, dC, dT, dF, q, tw, s0⟩ := FontaineMazurAllRanksInputs.stageEIn
  DworkFamily.FontaineMazurAllRanks.fontaineMazurAllReduction_holds pl (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank) (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_of_chebotarev_disc (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank disc)
    sw dC dT dF q tw s0

end DworkFamily

end
