import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanParameters.FiniteOrderCharacters
import Gln.ArtinConjecture.GaloisFields.LFunctions.BrauerInduction.TwistedMultiplicities
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.InfinitePlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.infGamS
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.E ArtinGaloisProofs.FunctionalFamilySums ArtinGaloisProofs.brauerCore

theorem G_add (P Q : Multiset (ℤ × ℂ)) : G (P + Q) = G P + G Q := Multiset.map_add _ _ _

theorem G_nsmul (m : ℕ) (P : Multiset (ℤ × ℂ)) : G (m • P) = m • G P := Multiset.map_nsmul _ _ _

theorem G_sum {ι : Type} (s : Finset ι) (P : ι → Multiset (ℤ × ℂ)) : G (∑ i ∈ s, P i) = ∑ i ∈ s, G (P i) := by
  induction s using Finset.induction with
  | empty => simp [G]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, G_add, ih]

theorem brauer (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hsmo : ArtinGalois.AutomorphicAnalyticInputs.StrongMultiplicityOne₆) (hE : ArtinGalois.E.ParameterEqOfGammaFactorEq) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {F L : DworkFamily.St.Fld} [NumberField F] [NumberField L] [IsTotallyComplex F] (h : F ≤ L)
    (hgal : letI := ArtinGalois.alg h; IsGalois F L) (A : RamanujanSelberg.RealIsobaricSum F) (hA : IsSum A) (φ : Fam F) (hφ : OfSum r A φ)
    (v : InfinitePlace F) (hv : v.IsComplex) (Y : Multiset ℂ)
    (hlay : ∀ (M : DworkFamily.St.Fld) [NumberField M] (hM : F ≤ M), ArtinGalois.FieldTowers.ALayer F L M →
      ∃ (SM : RamanujanSelberg.RealIsobaricSum M) (ψ : Fam M), IsSum SM ∧ (letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum A))) ∧
        SM.rank = A.rank ∧ OfSum r SM ψ ∧ letI := ArtinGalois.alg hM;
          ∀ (w : InfinitePlace M) (hw : w.IsComplex), w.comap (algebraMap F M) = v → G (ψ.co w hw) = Y) :
    ∃ p q : ℕ, G (φ.co v hv) + p • Y = q • Y := by
  obtain ⟨hP, hB, hO, hFG, hFS, hBD, hIT⟩ := env hM
  obtain ⟨k, n, M, hN, hFM, ξ, hpc, -, hone⟩ := hBD a ε r hL F L h (galOver_of_galois h hgal)
  haveI := hN
  have hcompφ := (hM.comp a ε r hL F A hA.2).2 φ hφ
  have piece : ∀ i, ∃ (SM : RamanujanSelberg.RealIsobaricSum (M i)) (ψ c η φ' ρ : Fam (M i)) (Θ ζ τ : Fam F),
      IsSum SM ∧ (letI := ArtinGalois.alg (hFM i); EqAtAlmostAllPlaces (isobaricSumDatum SM) (res (M i) (isobaricSumDatum A))) ∧ SM.rank = A.rank ∧ OfSum r SM ψ ∧
      (letI := ArtinGalois.alg (hFM i); ∀ (w : InfinitePlace (M i)) (hw : w.IsComplex),
        w.comap (algebraMap F (M i)) = v → G (ψ.co w hw) = Y) ∧ OfForm r (ξ i) c ∧
      IsTensorFamily₃ ψ c η ∧ IsTensorFamily₃ φ' c ρ ∧ IsTensorFamily₃ φ ζ τ ∧
      (letI := ArtinGalois.alg (hFM i); Res φ φ' ∧ Ind η Θ ∧ Ind c ζ) := by
    intro i
    letI := ArtinGalois.alg (hFM i)
    obtain ⟨SM, ψ, hSM, hae, hrk, hψ, hY⟩ := hlay (M i) (hFM i) (hpc i).1
    have hsph : ArtinGalois.Aut.Sph (ξ i).φ := (hpc i).2.1.2.1
    obtain ⟨c, hc⟩ := (hM.comp a ε r hL (M i) (single (ξ i)) (fun _ => hsph)).1
    have hc' : OfForm r (ξ i) c := ((hO.1 a ε r hL (M i) (M i)).2.2.2.2.2 (ξ i) c).1 hc
    obtain ⟨η, hη⟩ := exists_tensor_family₂ hL hO ψ c
    obtain ⟨φ', hφ'⟩ := ((hO.1 a ε r hL F (M i)).1 φ φ).2.2.2.2
    obtain ⟨ρ, hρ⟩ := exists_tensor_family₂ hL hO φ' c
    obtain ⟨Θ, hΘ⟩ := (hO.1 a ε r hL F (M i)).2.1 η
    obtain ⟨ζ, hζ⟩ := (hO.1 a ε r hL F (M i)).2.1 c
    obtain ⟨τ, hτ⟩ := exists_tensor_family₂ hL hO φ ζ
    exact ⟨SM, ψ, c, η, φ', ρ, Θ, ζ, τ, hSM, hae, hrk, hψ, hY, hc', hη, hρ, hτ, hφ', hΘ, hζ⟩
  choose SM ψ c η φ' ρ Θ ζ τ hSM hae hrk hψ hY hc hη hρ hτ hres using piece
  have hnear1 : ∀ i, ArtinGalois.Par.Near (ψ i) (φ' i) := by
    intro i
    letI := ArtinGalois.alg (hFM i)
    have hcψ := (hM.comp a ε r hL (M i) (SM i) (hSM i).2).2 (ψ i) (hψ i)
    have hdφ' := ((hO.2.1 a ε r hL F (M i)).2.1 φ (φ' i) (hres i).1).2.2.2 _ hcompφ.2.1
    refine ((hO.2.1 a ε r hL (M i) (M i)).2.2.2.2.2 (ψ i) (φ' i) _ _ hcψ.2.1 hdφ').2 ⟨?_, hae i⟩
    obtain ⟨hn, -⟩ := (hres i).1
    rw [hcψ.1, hrk i, ← hcompφ.1, hn]
  have hnear3 : ∀ i, ArtinGalois.Par.Near (Θ i) (τ i) := fun i => by
    letI := ArtinGalois.alg (hFM i)
    refine ArtinGaloisProofs.brauerCore.near_ind hIT ?_ (hres i).2.1
      ((hO.2.2.1 F (M i)).1 φ (τ i) (φ' i) (c i) (ρ i) (ζ i) (hres i).1 (hρ i) (hres i).2.2 (hτ i))
    filter_upwards [hnear1 i] with w hw
    rw [trace_tensor_eq_mul₂ ((hη i).1 w), trace_tensor_eq_mul₂ ((hρ i).1 w), hw]
  have hsum1 : ∀ v g, ∑ i, (n i : ℂ) * ((ζ i).fin v).tr g = 1 := hone c ζ (fun i => ⟨hc i, (hres i).2.2⟩)
  have hnearS : ∀ᶠ u in cofinite, ∀ g, ∑ i, (n i : ℂ) * ((Θ i).fin u).tr g = (φ.fin u).tr g := by
    filter_upwards [eventually_all.2 hnear3] with u hu g
    have hτtr : ∀ i, ((τ i).fin u).tr = (φ.fin u).tr * ((ζ i).fin u).tr := fun i => trace_tensor_eq_mul₂ ((hτ i).1 u)
    simp only [hu, hτtr, Pi.mul_apply]
    rw [show ∑ i, (n i : ℂ) * ((φ.fin u).tr g * ((ζ i).fin u).tr g) =
        (φ.fin u).tr g * ∑ i, (n i : ℂ) * ((ζ i).fin u).tr g by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hsum1 u g, mul_one]
  have hηco : ∀ i w hw, (η i).co w hw = (ψ i).co w hw := fun i w hw => by
    rw [(hη i).2.2 w hw, archParam_eq_zero_of_finite_order hM hsmo hL (hpc i).2.1 (hc i) w hw]
    simp only [tensorComplex, Multiset.map_singleton, Int.cast_id, add_zero, Prod.mk.eta]
    rw [Multiset.bind_singleton, Multiset.map_id']
  have hΘprop : ∀ i, HasAutomorphicDeterminant r (Θ i) ∧ Functional ε r (Θ i) ∧ Poly (Θ i) ∧ SmallC ((Θ i).co v hv) := by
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
    have hsη : Small (η i) := ((hO.2.1 a ε r hL (M i) (M i)).2.2.2.2.1 (ψ i) (η i)).2.1
      ⟨ξ i, c i, (hpc i).2.1.1, hc i, hη i⟩ (hM.small a ε r hL (M i) (SM i) (ψ i) (hSM i) (hψ i))
    refine ⟨hI.2.1 (hK.1 hcomp1.2.2.1 hcomp2.2.2.1), ?_, hI.2.2.1 hpη, (hI.1 hsη).2.2 v hv⟩
    exact ((hFS a ε r hL F (M i) (SM i) (single (ξ i)) (ψ i) (c i) (η i) (hSM i) (isSum_single hsph) (hψ i)
      hcS).2.1 (hη i)).2 (Θ i) (hres i).2.1
  have hΘY : ∀ i, ∃ N : ℕ, G ((Θ i).co v hv) = N • Y := by
    intro i
    letI := ArtinGalois.alg (hFM i)
    refine ⟨Fintype.card {w : InfinitePlace (M i) // w.comap (algebraMap F (M i)) = v}, ?_⟩
    rw [(hres i).2.1.2.2 v hv, G_sum]
    rw [← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hw : w.1.IsComplex := (isTotallyComplex_of_algebra₂ (F := F) (E := M i)).isComplex _
    rw [dif_pos hw, G_orient, hηco]
    exact hY i w.1 hw w.2
  choose N hΘY using hΘY
  have hfunφ : Functional ε r φ := fun_sum hL hM hO hA hφ
  have hpolyφ : Poly φ := poly_sum hL hM hO hA hφ
  have hsφ : SmallC (φ.co v hv) := (hM.small a ε r hL F A φ hA hφ).2.2 v hv
  have hdetφ : HasAutomorphicDeterminant r φ := hcompφ.2.2.1
  obtain ⟨P, hPd, hPD⟩ := exists_family_decomposition_option hL hO φ (fun p : (Σ i : Fin k, Fin (n i).toNat) => Θ p.1)
  obtain ⟨Q, hQd, hQD⟩ := exists_family_decomposition_option hL hO φ
    (fun o : Option (Σ i : Fin k, Fin (-n i).toNat) => o.elim φ (fun p => Θ p.1))
  have hPp : ∀ o : Option (Σ i : Fin k, Fin (n i).toNat),
      Functional ε r (o.elim φ (fun p => Θ p.1)) ∧ Poly (o.elim φ (fun p => Θ p.1)) := by
    rintro (_ | p)
    exacts [⟨hfunφ, hpolyφ⟩, ⟨(hΘprop p.1).2.1, (hΘprop p.1).2.2.1⟩]
  have hQp : ∀ o : Option (Option (Σ i : Fin k, Fin (-n i).toNat)),
      Functional ε r (o.elim φ (fun o' => o'.elim φ (fun p => Θ p.1))) ∧
        Poly (o.elim φ (fun o' => o'.elim φ (fun p => Θ p.1))) := by
    rintro (_ | _ | p)
    exacts [⟨hfunφ, hpolyφ⟩, ⟨hfunφ, hpolyφ⟩, ⟨(hΘprop p.1).2.1, (hΘprop p.1).2.2.1⟩]
  have hpolyP : Poly P := poly_of_decomposition hPd fun o => (hPp o).2
  have hfunP : Functional ε r P := functional_of_decomposition hL hM hO hpolyP hPd hPp
  have hfunQ : Functional ε r Q := functional_of_decomposition hL hM hO (poly_of_decomposition hQd fun o => (hQp o).2) hQd hQp
  have hdetP : HasAutomorphicDeterminant r P := hPD hdetφ fun p => (hΘprop p.1).1
  have hdetQ : HasAutomorphicDeterminant r Q := hQD hdetφ (by rintro (_ | p); exacts [hdetφ, (hΘprop p.1).1])
  have hSmallSpreadSmallDefect : ArtinGalois.Par.Near P Q := by
    filter_upwards [hnearS] with u hu
    rw [hPd.1 u, hQd.1 u]
    funext g
    simp only [Finset.sum_apply, Fintype.sum_option, Option.elim, Fintype.sum_sigma, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply]
    rw [split_sum n (fun i => ((Θ i).fin u).tr g), hu g]
  have hco := (hE a ε r hL F P Q hSmallSpreadSmallDefect hdetP hdetQ (hFG a ε r hL F P Q hSmallSpreadSmallDefect hfunP hfunQ hpolyP)).2.2 v hv
  rw [hPd.2.2 v hv, hQd.2.2 v hv] at hco
  have e := congrArg G (hco
    (ArtinGaloisProofs.SmallnessUnderOperations.smallC_sum _ _ fun o _ => by
      rcases o with _ | p
      exacts [hsφ, (hΘprop p.1).2.2.2])
    (ArtinGaloisProofs.SmallnessUnderOperations.smallC_sum _ _ fun o _ => by
      rcases o with _ | _ | p
      exacts [hsφ, hsφ, (hΘprop p.1).2.2.2]))
  simp only [G_sum, G_add, G_nsmul, Fintype.sum_option, Option.elim, Fintype.sum_sigma, hΘY, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_smul, ← Finset.sum_smul] at e
  exact ⟨_, _, (add_left_cancel e).symm⟩

end ArtinGaloisProofs.infGamS
