import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SplitPlaces.LiftedForm
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Main
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.SatakeInductionRestriction
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceBaseChange
open ArtinGalois.Par ArtinGalois.Pair ArtinGalois.Aut

def liftedIsobaricSum {F : Type} [Field F] [NumberField F] {k : CharactersWithLocalConditions.Fld} [NumberField k] (A : RamanujanSelberg.RealIsobaricSum F)
    (π' : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (A.f i).n)) : AutomorphicTensorProduct.Isob k :=
  Finset.univ.val.map fun i => AutomorphicTensorProduct.cf (π' i) (A.f i).pos

section
variable {F : Type} [Field F] [NumberField F] {k : CharactersWithLocalConditions.Fld} [NumberField k] (A : RamanujanSelberg.RealIsobaricSum F)
  (π' : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (A.f i).n))

theorem bind_hat {β : Type} (g : AutomorphicTensorProduct.CF k → Multiset β) :
    (liftedIsobaricSum A π').bind g = ∑ i, g (AutomorphicTensorProduct.cf (π' i) (A.f i).pos) := by
  rw [liftedIsobaricSum, Multiset.bind_map]; rfl

theorem unit_hat (u : ∀ i, (π' i).Unitary) : AutomorphicTensorProduct.Unit (liftedIsobaricSum A π') := fun π hπ => by
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
  exact u i

theorem parameter_liftedIsobaricSum (v : AutomorphicTensorProduct.Pl k) :
    LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k v) (liftedIsobaricSum A π') = ∑ i, AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV k v) (π' i) := bind_hat A π' _

theorem pE_hatA_eq_sum (t : k →+* ℂ) : BaseChangeAndInduction.pE (liftedIsobaricSum A π') t = ∑ i, (π' i).parameterAtEmbedding t := bind_hat A π' _

theorem satake_liftedIsobaricSum (v : AutomorphicTensorProduct.Pl k) : AutomorphicTensorProduct.satI (liftedIsobaricSum A π') v = ∑ i, AutomorphicTensorProduct.sat ((π' i).loc v) := bind_hat A π' _
end

theorem shift_zero {l : SymmetricPowerDeduction.Loc} (φ : l.Par) : SymmetricPowerDeduction.Loc.shift 0 φ = φ := by
  simp [SymmetricPowerDeduction.Loc.shift]

theorem map_zero_add (P : ComplexParameter₅) : P.map (fun c => (c.1, c.2 + ((0 : ℝ) : ℂ))) = P := by
  simp

theorem satake_parameter_eq {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ)
    (h : RamanujanSelberg.Sat v f.φ a) : ArtinGalois.Pair.sat f.φ v = a := by
  have e : ∃ a, RamanujanSelberg.Sat v f.φ a := ⟨a, h⟩
  rw [ArtinGalois.Pair.sat, dif_pos e]
  exact ArtinGaloisProofs.WeakTransferDataEquality.sat_unique f.cusp.ne e.choose_spec h

theorem lift_sum (L2 : ArtinGalois.LocalGlobalInputs.Lent2) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F : Type} [Field F] [NumberField F] (k : CharactersWithLocalConditions.Fld) [NumberField k] (s : k ≃+* F) (A : RamanujanSelberg.RealIsobaricSum F) (hA : IsSum A)
    (φ : Fam F) (hφ : OfSum r A φ) :
    ∃ π' : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (A.f i).n), (∀ i, (π' i).Unitary) ∧
      (∀ v, WeilDeligneDictionary.FinPar s v (φ.fin v) (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE s v)) (liftedIsobaricSum A π'))) ∧
      (∀ w hw, φ.co w hw = BaseChangeAndInduction.pE (liftedIsobaricSum A π') (w.embedding.comp s.toRingHom)) ∧
      (∀ᶠ v in Filter.cofinite, ∀ i, ((π' i).loc (AutomorphicRepresentationsGL.plE s v)).Sph ∧
        AutomorphicTensorProduct.sat ((π' i).loc (AutomorphicRepresentationsGL.plE s v)) = ArtinGalois.Pair.sat (A.f i).φ v) := by
  obtain ⟨θ, hθ, hfin, -, hco⟩ := hφ
  choose π' hπ using fun i => lift_form L2 hL k s (A.f i) (θ i) (hθ i)
  have hx : ∀ i, A.x i = 0 := hA.1
  refine ⟨π', fun i => (hπ i).1, fun v => ?_, fun w hw => ?_, ?_⟩
  · have G := ((L2.auxiliaryHypotheses₃.df.lc k F s v).1 (Fin A.r) _ (fun i => (θ i).fin v) A.x
      (fun i => AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE s v)) (π' i)) φ.n (φ.fin v) (fun i => (hπ i).2.1 v)).2 (hfin v)
    rw [parameter_liftedIsobaricSum]
    simpa only [hx, shift_zero] using G
  · rw [hco w hw, pE_hatA_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx i, map_zero_add, (hπ i).2.2.1 w hw]
  · filter_upwards [Filter.eventually_all.2 fun i => (hπ i).2.2.2] with v hv i
    obtain ⟨a, hS, hSph, hsat⟩ := hv i
    exact ⟨hSph, hsat.trans (satake_parameter_eq (A.f i) v a hS).symm⟩

theorem ps_sum {ι : Type} (s : Finset ι) (a : ι → Multiset ℂ) (m : ℕ) :
    ArtinGalois.Pair.ps (∑ i ∈ s, a i) m = ∑ i ∈ s, ArtinGalois.Pair.ps (a i) m := by
  simp only [ArtinGalois.Pair.ps]
  rw [show (∑ i ∈ s, a i).map (· ^ m) = ∑ i ∈ s, (a i).map (· ^ m) from
    map_sum (Multiset.mapAddMonoidHom (· ^ m)) a s, Multiset.sum_sum]

theorem ps_map_pow (a : Multiset ℂ) (f m : ℕ) : ArtinGalois.Pair.ps (a.map (· ^ f)) m = ArtinGalois.Pair.ps a (f * m) := by
  simp only [ArtinGalois.Pair.ps, Multiset.map_map, Function.comp_def, ← pow_mul]

theorem isobaric_data_eq_power_sum_satake {F : Type} [Field F] [NumberField F] (S : RamanujanSelberg.RealIsobaricSum F) (hS : S.Unitary) (v : RamanujanSelberg.Pl F) (m : ℕ) :
    isobaricSumDatum S v m = ArtinGalois.Pair.ps (∑ i, ArtinGalois.Pair.sat (S.f i).φ v) m := by
  rw [ps_sum]
  simp [isobaricSumDatum, cuspFormDatum, hS _]

theorem eventually_cofinite_of_place_transport {k : Type} [Field k] [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K)
    (p : AdelicSymplecticBasics.Pl k → Prop) (h : ∀ᶠ w : RamanujanSelberg.Pl K in Filter.cofinite, p (AutomorphicRepresentationsGL.plE σ w)) :
    ∀ᶠ u in Filter.cofinite, p u := by
  rw [Filter.eventually_cofinite] at h ⊢
  refine (h.image (AutomorphicRepresentationsGL.plE σ)).subset fun u hu => ?_
  exact ⟨(AutomorphicRepresentationsGL.plE σ).symm u, by simpa using hu, by simp⟩

theorem sat_ne_zero (glob : BaseChangeAndInduction.Glob) {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} (hn : 0 < n) (π : AutomorphicRepresentationsGL.Cusp k (Fin n))
    (u : AutomorphicTensorProduct.Pl k) (hs : (π.loc u).Sph) : (0 : ℂ) ∉ AutomorphicTensorProduct.sat (π.loc u) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hS, -⟩ := glob k n π u hn
  obtain ⟨-, Z, hZ, -⟩ := hS hs
  rw [hZ]
  intro m
  obtain ⟨z, -, hz⟩ := Multiset.mem_map.1 m
  have hq : ((SymplecticTransfer.qv u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ u).ne'
  exact hq ((Complex.cpow_eq_zero_iff _ _).1 hz).1

theorem zero_notMem_multiset_sum {ι : Type} (s : Finset ι) (a : ι → Multiset ℂ) (h : ∀ i ∈ s, (0 : ℂ) ∉ a i) :
    (0 : ℂ) ∉ ∑ i ∈ s, a i := fun m => by
  obtain ⟨i, hi, hm⟩ := Multiset.mem_sum.1 m
  exact h i hi hm

theorem weakBaseChange_of_data_eq (glob : BaseChangeAndInduction.Glob) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {k0 k1 : CharactersWithLocalConditions.Fld} [NumberField k0] [NumberField k1] [Algebra k0 k1] (h : k0 ≤ k1) (s : k0 ≃+* F) (σ : k1 ≃+* K)
    (hc : ∀ x, σ (algebraMap k0 k1 x) = algebraMap F K (s x))
    (hund : ∀ w : AutomorphicTensorProduct.Pl k1, AutomorphicTensorProduct.und h w = w.under (𝓞 k0) ∧ AutomorphicTensorProduct.fd h w = w.asIdeal.inertiaDeg (𝓞 k0))
    (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum K) (hA : IsSum A) (hA' : IsSum A') (hAE : EqAtAlmostAllPlaces (isobaricSumDatum A') (res K (isobaricSumDatum A)))
    (π' : ∀ i, AutomorphicRepresentationsGL.Cusp k0 (Fin (A.f i).n)) (ρ' : ∀ j, AutomorphicRepresentationsGL.Cusp k1 (Fin (A'.f j).n))
    (hπ : ∀ᶠ v in Filter.cofinite, ∀ i, ((π' i).loc (AutomorphicRepresentationsGL.plE s v)).Sph ∧
        AutomorphicTensorProduct.sat ((π' i).loc (AutomorphicRepresentationsGL.plE s v)) = ArtinGalois.Pair.sat (A.f i).φ v)
    (hρ : ∀ᶠ w in Filter.cofinite, ∀ j, ((ρ' j).loc (AutomorphicRepresentationsGL.plE σ w)).Sph ∧
        AutomorphicTensorProduct.sat ((ρ' j).loc (AutomorphicRepresentationsGL.plE σ w)) = ArtinGalois.Pair.sat (A'.f j).φ w) :
    AutomorphicTensorProduct.WBC h (liftedIsobaricSum A π') (liftedIsobaricSum A' ρ') := by
  apply eventually_cofinite_of_place_transport σ
  filter_upwards [hAE, hρ, AutomorphicRepComparison.SatakeInductionRestriction.up_ev (K := K) _ hπ] with w h1 h2 h3
  rw [(hund _).1, AutomorphicRepComparison.SatakeInductionRestriction.plE_under_eq_plE_under s σ hc, (hund _).2, AutomorphicRepComparison.SatakeInductionRestriction.inertiaDeg_plE s σ hc, satake_liftedIsobaricSum, satake_liftedIsobaricSum]
  have e2 : ∑ j, AutomorphicTensorProduct.sat ((ρ' j).loc (AutomorphicRepresentationsGL.plE σ w)) = ∑ j, ArtinGalois.Pair.sat (A'.f j).φ w :=
    Finset.sum_congr rfl fun j _ => (h2 j).2
  have e3 : ∑ i, AutomorphicTensorProduct.sat ((π' i).loc (AutomorphicRepresentationsGL.plE s (w.under (𝓞 F)))) = ∑ i, ArtinGalois.Pair.sat (A.f i).φ (w.under (𝓞 F)) :=
    Finset.sum_congr rfl fun i _ => (h3 i).2
  have z2 : (0 : ℂ) ∉ ∑ j, AutomorphicTensorProduct.sat ((ρ' j).loc (AutomorphicRepresentationsGL.plE σ w)) :=
    zero_notMem_multiset_sum _ _ fun j _ => sat_ne_zero glob (A'.f j).pos _ _ (h2 j).1
  have z3 : (0 : ℂ) ∉ ∑ i, AutomorphicTensorProduct.sat ((π' i).loc (AutomorphicRepresentationsGL.plE s (w.under (𝓞 F)))) :=
    zero_notMem_multiset_sum _ _ fun i _ => sat_ne_zero glob (A.f i).pos _ _ (h3 i).1
  apply ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps z2
  · intro hm
    obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 hm
    have x0 : x = 0 := by
      by_contra hne; exact pow_ne_zero _ hne hx0
    exact z3 (x0 ▸ hx)
  · intro m hm
    rw [ps_map_pow, e2, e3, ← isobaric_data_eq_power_sum_satake A' hA'.1, ← isobaric_data_eq_power_sum_satake A hA.1]
    exact h1 m hm

end ArtinGaloisProofs.SplitPlaceBaseChange
