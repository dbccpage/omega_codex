import Gln.ArtinConjecture.GaloisFields.LFunctions.BrauerInduction.InducedFamilies
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.CyclotomicFixed
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.brauerCore
open LocalCorrespondence (lf WD)
open ArtinGalois.Par ArtinGalois.Pair ArtinGalois.E ArtinGaloisProofs.FunctionalFamilySums

theorem stable_of_galois {F L : DworkFamily.St.Fld} (h : F ≤ L) (hg : letI := ArtinGalois.alg h; IsGalois F L) :
    ArtinGaloisProofs.B3setup.Stable (DworkFamily.St.Gal F) L := by
  letI := ArtinGalois.alg h
  intro g hgF x hx
  have hn : Normal F L := hg.to_normal
  let y : L := ⟨x, hx⟩
  have hint : IsIntegral F y := hn.isIntegral y
  have hfix : ∀ c : F, g (c : DworkFamily.St.Qb) = c := fun c =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgF c c.2
  have hcomp : (g : DworkFamily.St.Qb →+* DworkFamily.St.Qb).comp (algebraMap F DworkFamily.St.Qb) = algebraMap F DworkFamily.St.Qb := by
    ext c; exact hfix c
  have h0 : Polynomial.eval₂ (algebraMap F DworkFamily.St.Qb) x (minpoly F y) = 0 := by
    have := congrArg (algebraMap L DworkFamily.St.Qb) (minpoly.aeval F y)
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at this
    exact this
  have hroot : (((minpoly F y).map (algebraMap F L)).map (algebraMap L DworkFamily.St.Qb)).IsRoot (g x) := by
    rw [Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map]
    have := congrArg (g : DworkFamily.St.Qb →+* DworkFamily.St.Qb) h0
    rw [map_zero, Polynomial.hom_eval₂, hcomp] at this
    exact this
  obtain ⟨z, hz⟩ := (hn.splits y).mem_range_of_isRoot (Polynomial.map_ne_zero (minpoly.ne_zero hint)) hroot
  rw [← hz]; exact z.2

theorem galOver_of_galois {F L : DworkFamily.St.Fld} (h : F ≤ L) (hg : letI := ArtinGalois.alg h; IsGalois F L) :
    CharactersWithLocalConditions.GalOver F L :=
  ArtinGaloisProofs.B3setup.galOver_of h (stable_of_galois h hg)

theorem split_sum {k : ℕ} (n : Fin k → ℤ) (t : Fin k → ℂ) :
    ∑ i, (((n i).toNat : ℕ) : ℂ) * t i = ∑ i, (n i : ℂ) * t i + ∑ i, (((-n i).toNat : ℕ) : ℂ) * t i := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Int.toNat_sub_toNat_neg (n i)
  have h2 : ((((n i).toNat : ℤ) - ((-n i).toNat : ℤ) : ℤ) : ℂ) = (n i : ℂ) := by rw [this]
  push_cast at h2
  linear_combination (t i) * h2

theorem core (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hO : Ops) (hFG : FunGam) (hE : ParameterEqOfGammaFactorEq) (hFS : ArtinGalois.BaseChangeIntermediate.FunSum)
    (hBD : ArtinGalois.BaseChangeIntermediate.BrauerD) (hIT : ArtinGalois.InducedFamilyCharacter.IndTr) : ArtinGalois.BrauerParameterFamilies.BrauerCore := by
  intro a ε r hL F L _ _ h _ hgal A hA hlay u _ φ hφ X hX μ hμ
  have hW : ArtinGalois.EL.WDa := ArtinGalois.EL.weilRepFirstReduction_holds hM.llc
  have hWb : ArtinGalois.EL.WDb := ArtinGalois.EL.weilRepSecondReduction_holds hM.llc hW
  have hSan : LocalCorrespondence.LocalDataNonempty := LocalCorrespondence.Fin1.san LocalCorrespondence.dic
  obtain ⟨k, n, M, hN, hFM, ξ, hpc, -, hone⟩ := hBD a ε r hL F L h (galOver_of_galois h hgal)
  haveI := hN
  have hcompφ := (hM.comp a ε r hL F A hA.2).2 φ hφ
  have piece : ∀ i, ∃ (SM : RamanujanSelberg.RealIsobaricSum (M i)) (ψ c η φ' ρ : Fam (M i)) (Θ ζ τ : Fam F),
      IsSum SM ∧ (letI := ArtinGalois.alg (hFM i); EqAtAlmostAllPlaces (isobaricSumDatum SM) (res (M i) (isobaricSumDatum A))) ∧ OfSum r SM ψ ∧ OfForm r (ξ i) c ∧
      IsTensorFamily₃ ψ c η ∧ IsTensorFamily₃ φ' c ρ ∧ IsTensorFamily₃ φ ζ τ ∧
      (letI := ArtinGalois.alg (hFM i); Res φ φ' ∧ Ind η Θ ∧ Ind c ζ) := by
    intro i
    letI := ArtinGalois.alg (hFM i)
    obtain ⟨SM, hSM, hae⟩ := hlay (M i) (hFM i) (hpc i).1
    obtain ⟨ψ, hψ⟩ := (hM.comp a ε r hL (M i) SM hSM.2).1
    have hsph : ArtinGalois.Aut.Sph (ξ i).φ := (hpc i).2.1.2.1
    obtain ⟨c, hc⟩ := (hM.comp a ε r hL (M i) (single (ξ i)) (fun _ => hsph)).1
    have hc' : OfForm r (ξ i) c := ((hO.1 a ε r hL (M i) (M i)).2.2.2.2.2 (ξ i) c).1 hc
    obtain ⟨η, hη⟩ := exists_tensor_family₂ hL hO ψ c
    obtain ⟨φ', hφ'⟩ := ((hO.1 a ε r hL F (M i)).1 φ φ).2.2.2.2
    obtain ⟨ρ, hρ⟩ := exists_tensor_family₂ hL hO φ' c
    obtain ⟨Θ, hΘ⟩ := (hO.1 a ε r hL F (M i)).2.1 η
    obtain ⟨ζ, hζ⟩ := (hO.1 a ε r hL F (M i)).2.1 c
    obtain ⟨τ, hτ⟩ := exists_tensor_family₂ hL hO φ ζ
    exact ⟨SM, ψ, c, η, φ', ρ, Θ, ζ, τ, hSM, hae, hψ, hc', hη, hρ, hτ, hφ', hΘ, hζ⟩
  choose SM ψ c η φ' ρ Θ ζ τ hSM hae hψ hc hη hρ hτ hres using piece
  have hrank : ∀ i, (ψ i).n = φ.n := by
    intro i
    letI := ArtinGalois.alg (hFM i)
    obtain ⟨w, hw⟩ : ∃ w : RamanujanSelberg.Pl (M i), w.under (𝓞 F) = u := by
      obtain ⟨P, hP, hPv⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 (M i)) u.asIdeal (by simp)
      exact ⟨⟨P, hP, fun hb => u.ne_bot (by
        rw [← hPv, hb]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _))⟩,
        IsDedekindDomain.HeightOneSpectrum.ext hPv⟩
    obtain ⟨e, he⟩ : ∃ e : LocalCorrespondence.Ext (lf u) (lf w), e.Over := by
      subst hw; exact hSan.2.2 F (M i) w
    have := hX (M i) (hFM i) (hpc i).1 (SM i) (hSM i) (hae i) (ψ i) (hψ i) w e
      (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hw) he 1 1 (fun z => by simp)
    simp only [LocalCorrespondence.WD.tr, map_one, Matrix.trace_one, Fintype.card_fin] at this
    exact_mod_cast this
  have hnear1 : ∀ i, Near (ψ i) (φ' i) := by
    intro i
    letI := ArtinGalois.alg (hFM i)
    have hdψ := ((hM.comp a ε r hL (M i) (SM i) (hSM i).2).2 (ψ i) (hψ i)).2.1
    have hdφ' := ((hO.2.1 a ε r hL F (M i)).2.1 φ (φ' i) (hres i).1).2.2.2 _ hcompφ.2.1
    refine ((hO.2.1 a ε r hL (M i) (M i)).2.2.2.2.2 (ψ i) (φ' i) _ _ hdψ hdφ').2 ⟨?_, hae i⟩
    obtain ⟨hn, -⟩ := (hres i).1
    rw [hrank i, hn]
  have hnear2 : ∀ i, Near (η i) (ρ i) := by
    intro i
    filter_upwards [hnear1 i] with v hv
    rw [trace_tensor_eq_mul₂ ((hη i).1 v), trace_tensor_eq_mul₂ ((hρ i).1 v), hv]
  have hnear3 : ∀ i, Near (Θ i) (τ i) := fun i => by
    letI := ArtinGalois.alg (hFM i)
    exact near_ind hIT (hnear2 i) (hres i).2.1
      ((hO.2.2.1 F (M i)).1 φ (τ i) (φ' i) (c i) (ρ i) (ζ i) (hres i).1 (hρ i) (hres i).2.2 (hτ i))
  have hsum1 : ∀ v g, ∑ i, (n i : ℂ) * ((ζ i).fin v).tr g = 1 := hone c ζ (fun i => ⟨hc i, (hres i).2.2⟩)
  have hnearS : ∀ᶠ v in cofinite, ∀ g, ∑ i, (n i : ℂ) * ((Θ i).fin v).tr g = (φ.fin v).tr g := by
    filter_upwards [eventually_all.2 hnear3] with v hv g
    have hτtr : ∀ i, ((τ i).fin v).tr = (φ.fin v).tr * ((ζ i).fin v).tr := fun i => trace_tensor_eq_mul₂ ((hτ i).1 v)
    simp only [hv, hτtr, Pi.mul_apply]
    rw [show ∑ i, (n i : ℂ) * ((φ.fin v).tr g * ((ζ i).fin v).tr g) =
        (φ.fin v).tr g * ∑ i, (n i : ℂ) * ((ζ i).fin v).tr g by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hsum1 v g, mul_one]
  have hloc : ∀ i g, ((Θ i).fin u).tr g = X.tr g * ((ζ i).fin u).tr g := by
    intro i g
    letI := ArtinGalois.alg (hFM i)
    obtain ⟨T₁, e₁, h₁⟩ := (hIT F (M i) u).2 (η i) (Θ i) g (hres i).2.1
    obtain ⟨T₂, e₂, h₂⟩ := (hIT F (M i) u).2 (c i) (ζ i) g (hres i).2.2
    rw [e₁, e₂, mul_finsum_mem]
    refine finsum_mem_congr rfl fun σ hσ => ?_
    obtain ⟨w, e, hw, he, hd, hiff⟩ := (hIT F (M i) u).1 σ hσ.1
    obtain ⟨g', hg'⟩ := (hiff g).1 hσ.2
    rw [h₁ σ w e g' hσ.1 hd hg', h₂ σ w e g' hσ.1 hd hg', trace_tensor_eq_mul₂ ((hη i).1 w), Pi.mul_apply,
      hX (M i) (hFM i) (hpc i).1 (SM i) (hSM i) (hae i) (ψ i) (hψ i) w e
        (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hw) he g' g hg']
  have hlocS : ∀ g, ∑ i, (n i : ℂ) * ((Θ i).fin u).tr g = X.tr g := fun g => by
    simp only [hloc]
    rw [show ∑ i, (n i : ℂ) * (X.tr g * ((ζ i).fin u).tr g) = X.tr g * ∑ i, (n i : ℂ) * ((ζ i).fin u).tr g by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hsum1 u g, mul_one]
  have hmX := sum_mult_eq_of_trace_eq hW hWb n (fun i => (Θ i).fin u) X hlocS μ hμ
  have hΘprop : ∀ i, HasAutomorphicDeterminant r (Θ i) ∧ Functional ε r (Θ i) ∧ Poly (Θ i) := by
    intro i
    letI := ArtinGalois.alg (hFM i)
    have hsph : ArtinGalois.Aut.Sph (ξ i).φ := (hpc i).2.1.2.1
    have hcS : OfSum r (single (ξ i)) (c i) := ((hO.1 a ε r hL (M i) (M i)).2.2.2.2.2 (ξ i) (c i)).2 (hc i)
    have hcomp1 := (hM.comp a ε r hL (M i) (SM i) (hSM i).2).2 (ψ i) (hψ i)
    have hcomp2 := (hM.comp a ε r hL (M i) (single (ξ i)) (fun _ => hsph)).2 (c i) hcS
    have hK := (hO.2.1 a ε r hL (M i) (M i)).2.2.1 (ψ i) (c i) (η i) (hη i)
    have hI := (hO.2.1 a ε r hL F (M i)).1 (η i) (Θ i) (hres i).2.1
    have hpη : Poly (η i) :=
      poly_tensor_family hL hO (hη i) (poly_sum hL hM hO (hSM i) (hψ i)) (poly_form hL hM hO (hc i))
    refine ⟨hI.2.1 (hK.1 hcomp1.2.2.1 hcomp2.2.2.1), ?_, hI.2.2.1 hpη⟩
    exact ((hFS a ε r hL F (M i) (SM i) (single (ξ i)) (ψ i) (c i) (η i) (hSM i) (isSum_single hsph) (hψ i)
      hcS).2.1 (hη i)).2 (Θ i) (hres i).2.1
  have hdetφ : HasAutomorphicDeterminant r φ := hcompφ.2.2.1
  have hfunφ : Functional ε r φ := fun_sum hL hM hO hA hφ
  have hpolyφ : Poly φ := poly_sum hL hM hO hA hφ
  obtain ⟨P, hPd, hPD⟩ := exists_family_decomposition_option hL hO φ (fun p : (Σ i : Fin k, Fin (n i).toNat) => Θ p.1)
  obtain ⟨Q, hQd, hQD⟩ := exists_family_decomposition_option hL hO φ
    (fun o : Option (Σ i : Fin k, Fin (-n i).toNat) => o.elim φ (fun p => Θ p.1))
  have hPp : ∀ o : Option (Σ i : Fin k, Fin (n i).toNat),
      Functional ε r (o.elim φ (fun p => Θ p.1)) ∧ Poly (o.elim φ (fun p => Θ p.1)) := by
    rintro (_ | p)
    exacts [⟨hfunφ, hpolyφ⟩, ⟨(hΘprop p.1).2.1, (hΘprop p.1).2.2⟩]
  have hQp : ∀ o : Option (Option (Σ i : Fin k, Fin (-n i).toNat)),
      Functional ε r (o.elim φ (fun o' => o'.elim φ (fun p => Θ p.1))) ∧
        Poly (o.elim φ (fun o' => o'.elim φ (fun p => Θ p.1))) := by
    rintro (_ | _ | p)
    exacts [⟨hfunφ, hpolyφ⟩, ⟨hfunφ, hpolyφ⟩, ⟨(hΘprop p.1).2.1, (hΘprop p.1).2.2⟩]
  have hpolyP : Poly P := poly_of_decomposition hPd fun o => (hPp o).2
  have hpolyQ : Poly Q := poly_of_decomposition hQd fun o => (hQp o).2
  have hfunP : Functional ε r P := functional_of_decomposition hL hM hO hpolyP hPd hPp
  have hfunQ : Functional ε r Q := functional_of_decomposition hL hM hO hpolyQ hQd hQp
  have hdetP : HasAutomorphicDeterminant r P := hPD hdetφ fun p => (hΘprop p.1).1
  have hdetQ : HasAutomorphicDeterminant r Q := hQD hdetφ (by rintro (_ | p); exacts [hdetφ, (hΘprop p.1).1])
  have hSmallSpreadSmallDefect : Near P Q := by
    filter_upwards [hnearS] with v hv
    rw [hPd.1 v, hQd.1 v]
    funext g
    simp only [Finset.sum_apply, Fintype.sum_option, Option.elim, Fintype.sum_sigma, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply]
    rw [split_sum n (fun i => ((Θ i).fin v).tr g), hv g]
  have hGam := hFG a ε r hL F P Q hSmallSpreadSmallDefect hfunP hfunQ hpolyP
  have hmPQ := ((hE a ε r hL F P Q hSmallSpreadSmallDefect hdetP hdetQ hGam).1 u).2.1 μ hμ
  have hmP := mult_eq_sum_of_decomposition hW hWb hPd u μ hμ
  have hmQ := mult_eq_sum_of_decomposition hW hWb hQd u μ hμ
  simp only [Fintype.sum_option, Option.elim, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hmP hmQ
  rw [hmP, hmQ] at hmPQ
  have e := congrArg (fun t : ℕ => (t : ℤ)) hmPQ
  push_cast at e
  have hsplit : ∀ i, n i * (mult ((Θ i).fin u) μ : ℤ) =
      ((n i).toNat : ℤ) * mult ((Θ i).fin u) μ - ((-n i).toNat : ℤ) * mult ((Θ i).fin u) μ :=
    fun i => by rw [← sub_mul, Int.toNat_sub_toNat_neg]
  have h1 : (mult (φ.fin u) μ : ℤ) = ∑ i, n i * (mult ((Θ i).fin u) μ : ℤ) := by
    simp only [hsplit, Finset.sum_sub_distrib]
    linarith
  exact_mod_cast h1.trans hmX

end ArtinGaloisProofs.brauerCore
