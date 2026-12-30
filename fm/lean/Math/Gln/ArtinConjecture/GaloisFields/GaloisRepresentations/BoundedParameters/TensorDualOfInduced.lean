import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.TensorDualOfSum
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.SwappedDecomposition
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.e_l1c
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL
open LocalCorrespondence (WD lf)

section aux
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem ind_sum {ι : Type} [Fintype ι] (c : ι → Dat K) (v : RamanujanSelberg.Pl F) (m : ℕ) :
    ind F (∑ i, c i) v m = ∑ i, ind F (c i) v m := by
  have hfin : ({w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v}).Finite :=
    Set.finite_coe_iff.1 (ArtinGaloisProofs.e_e51.finite_over (F := F) (K := K) v)
  simp only [ind]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  simp_rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp [Finset.sum_apply, Finset.mul_sum]

theorem hasDat_sumEq {ι : Type} [Fintype ι] {ρ : Fam K} {θ : ι → Fam K} (h : SumEq (fun _ : Unit => ρ) θ)
    (b : ι → Dat K) (hb : ∀ i, HasDat (θ i) (b i)) : HasDat ρ (∑ i, b i) := by
  refine (Filter.eventually_all.2 hb).mono fun v hv w m h1 h2 => ?_
  have := congrFun (h.1 v) w
  simp only [Finset.univ_unique, Finset.sum_singleton, Finset.sum_apply] at this
  rw [this, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hv i w m h1 h2

theorem tr_one_eq (φ : Fam K) (v : RamanujanSelberg.Pl K) : (φ.fin v).tr 1 = φ.n := by
  simp [WD.tr, Matrix.trace_one]
end aux

theorem add_chain' (hM : Main) (hO : Ops) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hWa : WDa) (hWb : WDb) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction}
    {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) (n : ℕ) (hn : 0 < n)
    (Zs : Fin n → Fam F) (b : Fin n → Dat F)
    (h : ∀ i, Functional ε r (Zs i) ∧ HasAutomorphicDeterminant r (Zs i) ∧ Poly (Zs i) ∧ HasDat (Zs i) (b i) ∧
      ∀ t : ℝ, 0 < t → mult ((Zs i).fin v) (normQuasiCharacter (t : ℂ)) = 0) :
    ∃ Z : Fam F, Functional ε r Z ∧ HasAutomorphicDeterminant r Z ∧ Poly Z ∧ HasDat Z (∑ i, b i) ∧ Z.n = ∑ i, (Zs i).n ∧
      ∀ t : ℝ, 0 < t → mult (Z.fin v) (normQuasiCharacter (t : ℂ)) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact add_chain hM hO hR hWa hWb hL v k Zs b h

theorem z_part (hM : Main) (hB : Base) (hO : Ops) (hMk : MackeyF) (hFS : FunSum) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hWa : WDa)
    (hWb : WDb) (hWc : WDc) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    (σ : RamanujanSelberg.Form K) (ψ : Fam K) (hσ : Sph σ.φ) (hψ : OfForm r σ ψ) (θ : Fam F) (hθ : Ind ψ θ) (v : RamanujanSelberg.Pl F)
    (hBd : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → Bdd (ψ.fin w)) :
    ∃ Z : Fam F, Functional ε r Z ∧ HasAutomorphicDeterminant r Z ∧
      (∀ᶠ u in cofinite, (Z.fin u).tr = fun w => (θ.fin u).tr w * (θ.fin u).tr w⁻¹) ∧
      ∀ t : ℝ, 0 < t → mult (Z.fin v) (normQuasiCharacter (t : ℂ)) = 0 := by
  have hS : LocalCorrespondence.LocalDataNonempty := hM.llc.2.1
  have eKK := hO.1 a ε r hL K K
  have eFF := hO.1 a ε r hL F F
  have eFK := hO.1 a ε r hL F K
  have kFK := hO.2.1 a ε r hL F K
  have kKK := hO.2.1 a ε r hL K K
  have kFF := hO.2.1 a ε r hL F F
  obtain ⟨σd, hσd⟩ := (hB.tw K).2.1 σ hσ
  obtain ⟨ψ', hψ'⟩ := (eKK.1 ψ ψ).2.1
  have hψ'f : OfForm r σd ψ' := (hM.compTw a ε r hL K σ σd ψ ψ' hψ hσd.1).1 hψ' hσd.2.2
  obtain ⟨θ', hθ'⟩ := (eFF.1 θ θ).2.1
  have hI' : Ind ψ' θ' := ((hO.2.2.2.2 a ε r hL F K).2.2.1 θ θ' ψ ψ' hθ' hψ').1 hθ
  obtain ⟨ρ, hρ⟩ := (eFK.1 θ' θ').2.2.2.2
  obtain ⟨d⟩ := (hB.mackey F K K).1
  have hsσ : IsSum (single σ) := ⟨fun _ => rfl, fun _ => hσ⟩
  have sψ : OfSum r (single σ) ψ := (eKK.2.2.2.2.2 σ ψ).2 hψ
  have cψ := (hM.comp a ε r hL K (single σ) hsσ.2).2 ψ sψ
  have exists_opens_agree_mem : ∀ i : Fin d.r, ∃ (θ₁ : @Fam (d.M i) _ (d.nf i)) (θK P : Fam K) (Z : Fam F) (bK : Dat K),
      @Res K (d.M i) _ _ _ (d.nf i) (d.a₁ i) ψ' θ₁ ∧ @Ind K (d.M i) _ _ _ (d.nf i) (d.a₂ i) θ₁ θK ∧
      HasDat θK bK ∧ IsTensorFamily₃ ψ θK P ∧ Ind P Z ∧ Functional ε r Z ∧ HasAutomorphicDeterminant r Z ∧ Poly Z ∧
      HasDat Z (ind F (isobaricSumDatum (single σ) * bK)) ∧ ∀ t : ℝ, 0 < t → mult (Z.fin v) (normQuasiCharacter (t : ℂ)) = 0 := by
    intro i
    letI := d.nf i
    obtain ⟨g₁, θ₁, hr1, hf1⟩ :=
      @piece_a hM hO a ε r hL K (d.M i) _ _ _ _ (d.a₁ i) (dec_finrank₁ d i) σd ψ' hψ'f
    obtain ⟨g₂, θ₂, hr2, hf2⟩ :=
      @piece_a hM hO a ε r hL K (d.M i) _ _ _ _ (d.a₂ i) (dec_finrank₂ d i) σ ψ hψ
    letI iA : Algebra K (d.M i) := d.a₂ i
    letI : Algebra F (d.M i) := ((algebraMap K (d.M i)).comp (algebraMap F K)).toAlgebra
    haveI : IsScalarTower F K (d.M i) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hb : ∀ u : RamanujanSelberg.Pl (d.M i), u.under (𝓞 F) = v → Bdd (θ₂.fin u) ∧ Bdd (θ₁.fin u) := by
      intro u hu
      constructor
      · refine bdd_res_fam hS hr2 u (hBd _ ?_)
        rw [@under_comp F K (d.M i) _ _ _ _ _ _ _ _ (d.a₂ i) rfl u, hu]
      · have hc : (@algebraMap K (d.M i) _ _ (d.a₁ i)).comp (algebraMap F K) = algebraMap F (d.M i) :=
          RingHom.ext fun z => d.comm i z
        refine @bdd_res_fam K (d.M i) _ _ _ _ (d.a₁ i) hS ψ' θ₁ hr1 u (bdd_dual_fam hψ' _ (hBd _ ?_))
        rw [@under_comp F K (d.M i) _ _ _ _ _ _ _ _ (d.a₁ i) hc u, hu]
    obtain ⟨θK, P, Z, bK, h1, h2, h3, h4, h5⟩ := piece_b hM hO hFS hS hWc hL hr2 hf2 hf1 _ cψ.2.1 v hb
    exact ⟨θ₁, θK, P, Z, bK, hr1, h1, h2, h3, h4, h5⟩
  choose θ₁ θK P Z bK hr1 hi1 hdK hP hZ hfZ hdZ hpZ hdatZ hmZ using exists_opens_agree_mem
  have hSE : SumEq (fun _ : Unit => ρ) θK := hMk F K K d ψ' θ' ρ θK hI' hρ (fun i => ⟨θ₁ i, hr1 i, hi1 i⟩)
  obtain ⟨hσn, -⟩ := id hψ
  have hθn : θ.n = Module.finrank F K * ψ.n := hR.1 F K ψ θ hθ
  obtain ⟨hn', hd', -⟩ := id hθ'
  obtain ⟨hnρ, -⟩ := id hρ
  obtain ⟨u₀⟩ : Nonempty (RamanujanSelberg.Pl K) := by haveI := ArtinGaloisProofs.e_e51.infinite_places₄ K; infer_instance
  have hsumn : ρ.n = ∑ i, (θK i).n := by
    have := congrFun (hSE.1 u₀) 1
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.sum_apply, tr_one_eq] at this
    exact_mod_cast this
  have hpos : 0 < ρ.n := by
    rw [← hnρ, ← hn', hθn, ← hσn]
    exact Nat.mul_pos Module.finrank_pos σ.pos
  have hr : 0 < d.r := by
    by_contra h0
    have h0' : d.r = 0 := by omega
    haveI : IsEmpty (Fin d.r) := by rw [h0']; infer_instance
    rw [hsumn, Finset.univ_eq_empty, Finset.sum_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨Zt, hfZt, hdZt, -, hdatZt, hnZt, hmZt⟩ := add_chain' hM hO hR hWa hWb hL v d.r hr Z
    (fun i => ind F (isobaricSumDatum (single σ) * bK i)) (fun i => ⟨hfZ i, hdZ i, hpZ i, hdatZ i, hmZ i⟩)
  obtain ⟨T₀, hT₀⟩ := (eFF.1 θ' θ).1
  obtain ⟨E₀, hE₀⟩ := (eKK.1 ρ ψ).1
  have hE₀T₀ : Ind E₀ T₀ := (hO.2.2.1 F K).1 θ' T₀ ρ ψ E₀ θ hρ hE₀ hθ hT₀
  have dρ := hasDat_sumEq hSE bK hdK
  have dE₀ := (kKK.2.2.1 ρ ψ E₀ hE₀).2.2 _ _ dρ cψ.2.1
  have dT₀ := (kFK.1 E₀ T₀ hE₀T₀).2.2.2 _ dE₀
  have hnT : T₀.n = Zt.n := by
    rw [(hR.2.1 F θ' θ T₀).1 hT₀, hnZt]
    have : ∀ i, (Z i).n = Module.finrank F K * (ψ.n * (θK i).n) := fun i => by
      rw [hR.1 F K (P i) (Z i) (hZ i), (hR.2.1 K ψ (θK i) (P i)).1 (hP i)]
    simp only [this, ← Finset.mul_sum, ← hsumn, ← hnρ, ← hn', hθn]
    ring
  have hSmallSpreadSmallDefect : ArtinGalois.Par.Near T₀ Zt := (kFF.2.2.2.2.2 T₀ Zt _ _ dT₀ hdatZt).2 ⟨hnT, Filter.Eventually.of_forall
    fun u m _ => by
      rw [Finset.sum_mul, ind_sum, Finset.sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]⟩
  refine ⟨Zt, hfZt, hdZt, hSmallSpreadSmallDefect.mono fun u hu => ?_, hmZt⟩
  rw [← hu, hR.2.2.2.1 _ _ _ _ _ _ _ (hT₀.1 u)]
  funext w
  rw [Pi.mul_apply, tr_dual_cast hR hn' (hd' u) w, mul_comm]
end ArtinGaloisProofs.e_l1c
