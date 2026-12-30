import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.CrystallineJets
import Gln.ArtinConjecture.GaloisFields.Families.Jets.PowerSeriesEvaluation
import Gln.ArtinConjecture.GaloisFields.Families.Jets.ArtinianQuotients

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.JetRing₂

lemma toCoefficientField_injective {p : ℕ} [Fact p.Prime] (E : Cf p) : Function.Injective (toE E) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : E => (z : Ql p)) h)

lemma isFrac {p : ℕ} [Fact p.Prime] (E : Cf p) : @IsFractionRing (OE E) _ E _ (toE E).toAlgebra := by
  letI := (toE E).toAlgebra
  haveI : FaithfulSMul (OE E) E := (faithfulSMul_iff_algebraMap_injective _ _).2 (toCoefficientField_injective E)
  refine IsFractionRing.of_field _ _ fun z => ?_
  rcases (Ol p).mem_or_inv_mem (z : Ql p) with h | h
  · exact ⟨⟨z, z.2, h⟩, 1, by simp only [RingHom.algebraMap_toAlgebra, map_one, div_one]; rfl⟩
  · rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨0, 1, by simp⟩
    · refine ⟨1, ⟨(z : Ql p)⁻¹, E.inv_mem z.2, h⟩, ?_⟩
      simp only [RingHom.algebraMap_toAlgebra, map_one, one_div]
      apply Subtype.ext
      simp [ArtinGalois.BImp.toE]

theorem hatJets : ArtinGaloisProofs.CompletedRingCrystallineJets.HatJets := by
  intro p _ E B x₀ x₁ hdom ι _ d hd Gm Sr _ sO u hu
  haveI := hdom
  haveI hP : (RingHom.ker x₀).IsPrime := RingHom.ker_isPrime _
  let P : Ideal B.R := RingHom.ker x₀
  let Lo := Localization.AtPrime P
  letI algOE : Algebra (OE E) E := (toE E).toAlgebra
  haveI := isFrac E
  have hx₀ : ∀ o : OE E, x₀ (algebraMap (OE E) B.R o) = o := fun o => x₀.commutes o
  have hunit : ∀ o : nonZeroDivisors (OE E),
      IsUnit (((algebraMap B.R Lo).comp (algebraMap (OE E) B.R)) o) := by
    intro o
    refine IsLocalization.map_units Lo (⟨algebraMap (OE E) B.R o, ?_⟩ : P.primeCompl)
    show algebraMap (OE E) B.R o ∉ RingHom.ker x₀
    rw [RingHom.mem_ker, hx₀]
    exact nonZeroDivisors.coe_ne_zero o
  let eL : E →+* Lo := IsLocalization.lift hunit
  have heL : ∀ o : OE E, eL (toE E o) = algebraMap B.R Lo (algebraMap (OE E) B.R o) :=
    fun o => IsLocalization.lift_eq hunit o
  let M := IsLocalRing.maximalIdeal Lo
  have hB0 : ∀ r : B.R, algebraMap B.R Lo r - eL (toE E (x₀ r)) ∈ M := by
    intro r
    rw [heL, ← map_sub]
    refine (IsLocalization.AtPrime.to_map_mem_maximal_iff Lo P _).2 ?_
    show _ ∈ RingHom.ker x₀
    rw [RingHom.mem_ker, map_sub, hx₀, sub_self]
  have hB1 : ∀ a : Lo, ∃ e : E, a - eL e ∈ M := by
    intro a
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj P.primeCompl a
    have hs : toE E (x₀ s) ≠ 0 := by
      rw [map_ne_zero_iff _ (toCoefficientField_injective E)]
      exact fun h => s.2 h
    refine ⟨toE E (x₀ r) / toE E (x₀ s), ?_⟩
    refine (IsLocalRing.residue_eq_zero_iff _).1 ?_
    have h1 : ∀ t : B.R, IsLocalRing.residue Lo (algebraMap B.R Lo t) = IsLocalRing.residue Lo (eL (toE E (x₀ t))) :=
      fun t => sub_eq_zero.1 (by rw [← map_sub]; exact (IsLocalRing.residue_eq_zero_iff _).2 (hB0 t))
    have h2 := congrArg (IsLocalRing.residue Lo) hrs
    simp only [map_mul, h1] at h2
    rw [map_sub, sub_eq_zero]
    have h3 : IsLocalRing.residue Lo (eL (toE E (x₀ s))) ≠ 0 :=
      (map_ne_zero ((IsLocalRing.residue Lo).comp eL)).2 hs
    have h4 : IsLocalRing.residue Lo (eL (toE E (x₀ r) / toE E (x₀ s))) =
        IsLocalRing.residue Lo (eL (toE E (x₀ r))) / IsLocalRing.residue Lo (eL (toE E (x₀ s))) :=
      map_div₀ ((IsLocalRing.residue Lo).comp eL) _ _
    rw [h4, eq_div_iff h3, h2]
  let A : ℕ → Type := fun n => Lo ⧸ M ^ (n + 1)
  let π : ∀ n, Lo →+* A n := fun n => Ideal.Quotient.mk (M ^ (n + 1))
  have hπs : ∀ n, Function.Surjective (π n) := fun n => Ideal.Quotient.mk_surjective
  have hnt : ∀ n, Nontrivial (A n) := fun n => Ideal.Quotient.nontrivial_iff.2 fun e =>
    (IsLocalRing.maximalIdeal.isMaximal Lo).ne_top (top_le_iff.1 (e ▸ Ideal.pow_le_self n.succ_ne_zero))
  haveI hloc : ∀ n, IsLocalRing (A n) := fun n =>
    haveI := hnt n
    IsLocalRing.of_surjective' (π n) (hπs n)
  letI algA : ∀ n, Algebra E (A n) := fun n => ((π n).comp eL).toAlgebra
  have hMn : ∀ n, (M.map (π n)) ^ (n + 1) = ⊥ := fun n => by
    rw [← Ideal.map_pow]; exact Ideal.map_quotient_self _
  have hMm : ∀ n, M.map (π n) ≤ IsLocalRing.maximalIdeal (A n) := fun n =>
    IsLocalRing.le_maximalIdeal fun e => by
      have := hMn n
      rw [e, Ideal.top_pow] at this
      exact (hnt n).1.elim fun x ⟨y, hxy⟩ => hxy
        (sub_eq_zero.1 (Ideal.mem_bot.1 (this ▸ Submodule.mem_top (x := x - y))))
  let K : Ideal B.R := RingHom.ker x₀ ⊓ RingHom.ker x₁
  let a : ι → B.R := fun i => d i - 1
  have hK : K ≠ ⊤ := fun e => hP.ne_top (top_le_iff.1 (e ▸ inf_le_left))
  have hvalidBase : IsEvaluable (algebraMap (OE E) B.R) a K := isEvaluable_complete B.complete hK hd
  have hKL : ∀ n, K.map ((π n).comp (algebraMap B.R Lo)) ≤ M.map (π n) := fun n => by
    rw [← Ideal.map_map]
    refine Ideal.map_mono (Ideal.map_le_iff_le_comap.2 fun x hx => ?_)
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Lo P _).2 hx.1
  have okA : ∀ n, IsEvaluable ((π n).comp eL) (fun i => π n (algebraMap B.R Lo (a i))) (M.map (π n)) := fun n =>
    IsEvaluable.of_nilp (fun i => hKL n (Ideal.mem_map_of_mem ((π n).comp (algebraMap B.R Lo)) (hd i))) (n + 1) (hMn n)
  let ιB : B.R →+* ∀ n, A n := RingHom.pi fun n => (π n).comp (algebraMap B.R Lo)
  let φ : Gm.O →+* ∀ n, A n := RingHom.pi fun n => (okA n).hom.comp Gm.e.toRingEquiv.toRingHom
  refine ⟨∀ n, A n, inferInstance, ιB, φ, hvalidBase.hom.comp u, ?_, ?_, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro r hr
    have h1 : algebraMap B.R Lo r ∈ ⨅ k : ℕ, M ^ k := by
      refine Ideal.mem_iInf.2 fun k => Ideal.pow_le_pow_right (Nat.le_succ k) ?_
      exact Ideal.Quotient.eq_zero_iff_mem.1 (congrFun hr k)
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing M (IsLocalRing.maximalIdeal.isMaximal Lo).ne_top, Ideal.mem_bot] at h1
    exact IsLocalization.injective Lo P.primeCompl_le_nonZeroDivisors (by rw [h1, map_zero])
  · intro i
    funext n
    show (okA n).hom (Gm.e (Gm.δ i)) = π n (algebraMap B.R Lo (d i))
    rw [Gm.hδ, map_add, map_one, IsEvaluable.hom_X]
    simp [a]
  · intro s
    funext n
    show π n (algebraMap B.R Lo (hvalidBase.hom (u s))) = (okA n).hom (Gm.e (sO s))
    rw [hu]
    exact (hvalidBase.hom_map (okA n) ((π n).comp (algebraMap B.R Lo)) (toE E)
      (fun o => congrArg (π n) (heL o).symm) (fun i => rfl) (hKL n) (u s)).symm
  · intro s
    show toE E (x₁ (hvalidBase.hom (u s))) = MvPowerSeries.constantCoeff (Gm.e (sO s))
    rw [hu, MvPowerSeries.constantCoeff_map]
    congr 1
    have h1 := (hvalidBase.lim (u s)).choose_spec 1
    rw [pow_one] at h1
    have h2 : psum (algebraMap (OE E) B.R) a 1 (u s) - psum (algebraMap (OE E) B.R) a 0 (u s) ∈ K := by
      rw [psum, psum, ← MvPolynomial.eval₂_sub, ← pow_one K]
      refine eval₂_mem _ a K hd 0 _ fun e he => ?_
      rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_trunc', MvPowerSeries.coeff_trunc', if_pos he,
        if_pos (he.trans (box_mono zero_le_one)), sub_self]
    have h3 := RingHom.mem_ker.1 (add_mem h1 h2).2
    rw [sub_add_sub_cancel, map_sub, psum_zero, sub_eq_zero, x₁.commutes] at h3
    exact h3
  · intro b hb
    obtain ⟨n, hn⟩ : ∃ n, b n ≠ 0 := by
      by_contra h
      push Not at h
      exact hb (funext h)
    have hr : ∀ z : A n, ∃ e : E, z - algebraMap E (A n) e ∈ M.map (π n) := fun z => by
      obtain ⟨w, rfl⟩ := hπs n z
      obtain ⟨e, he⟩ := hB1 w
      refine ⟨e, ?_⟩
      show π n w - π n (eL e) ∈ _
      rw [← map_sub]
      exact Ideal.mem_map_of_mem _ he
    refine ⟨A n, inferInstance, hloc n, algA n, Pi.evalRingHom A n, ⟨?_, ?_⟩, hn, ?_, ?_, ?_⟩
    · exact finite_of_nilp (M.map (π n)) (Ideal.FG.map (IsNoetherian.noetherian M) (π n)) (n + 1) (hMn n) hr
    · exact fun z => (hr z).imp fun e he => hMm n he
    · intro e
      show (okA n).hom (Gm.e (algebraMap E Gm.O e)) = π n (eL e)
      rw [AlgEquiv.commutes, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, IsEvaluable.hom_C]
      rfl
    · exact fun o => congrArg (π n) (heL o).symm
    · intro r
      refine hMm n ?_
      show π n (algebraMap B.R Lo r) - π n (eL (toE E (x₀ r))) ∈ _
      rw [← map_sub]
      exact Ideal.mem_map_of_mem _ (hB0 r)

end ArtinGaloisProofs.JetRing₂

theorem ArtinGaloisProofs.CompletedRingCrystallineJets.hatJets_holds : ArtinGaloisProofs.CompletedRingCrystallineJets.HatJets := ArtinGaloisProofs.JetRing₂.hatJets
