import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.TaylorWilesLevel
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Main
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.X
section
open scoped TensorProduct Matrix
open _root_.PolarisedDeformation.th1 hiding cls_ex globalLift_cj lev_ex out pts_ex isUnivG_conjRep univ_pair
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing _root_.PolarisedDeformation.ca1 _root_.PolarisedDeformation.ca2 _root_.RankTwoModularityLifting.LI.th1 MvPowerSeries Module
open _root_.PolarisedDeformation hiding Res GaloisPatchingTheorem IsAttachedIntegerExponent hp hf Rg Known Out HarrisFields Fil HasCongruentHeckePolynomials
open TaylorWilesLevelLocalProduct
theorem patching_local_products : PatchingLocalProducts := by
  have hGW := _root_.PolarisedDeformation.GreenbergWilesCohomology.greenberg_wiles_inequality
  have hU := _root_.RankTwoModularityLifting.LI.D.univ
  have hP := _root_.RankTwoModularityLifting.LI.D.pts
  have hW := _root_.RankTwoModularityLifting.LI.D.tWb
  have hF := _root_.RankTwoModularityLifting.LI.D.frm
  have hA := _root_.RankTwoModularityLifting.LI.D.adEx
  have hT := _root_.RankTwoModularityLifting.LI.D.taylorWilesData_exist
  have hG := _root_.RankTwoModularityLifting.LI.D.gen _root_.PolarisedDeformation.D.schur _root_.RankTwoModularityLifting.LI.D.tWb _root_.RankTwoModularityLifting.LI.D.adEx
  intro l a _ E F L T ρb κ _ S d M₀ Rv ρv J h hAd hSys hv hJ
  have fd := h.fd
  have apos : 0 < a := h.pos
  obtain ⟨D⟩ := (hA l a E F L T ρb h).1
  obtain ⟨hset, hrk, h2l, hprj⟩ := (hA l a E F L T ρb h).2 D
  have ht : (if l = 2 then 1 else 0) = 0 ∨ (if l = 2 then 1 else 0) = 1 ∧
      ∃ τ : Matrix (Fin a) (Fin a) D.k →ₗ[D.k] D.k, (∀ g ∈ Gal F, ∀ m, τ (D.ad g m) = τ m) ∧
        ∃ c ∈ Gal F, GreenbergWilesCohomology.Conj c ∧ ∃ m, m + D.ad c m = 0 ∧ τ m ≠ 0 := by
    by_cases hl : l = 2
    · exact .inr ⟨by simp [hl], h2l hl⟩
    · exact .inl (by simp [hl])
  have hρ : ∀ c ∈ Gal F, GreenbergWilesCohomology.Conj c → a * (a - 1) / 2 ≤ GreenbergWilesCohomology.rk D.ad c := fun c hc hc' => hrk c hc hc'
  have g0 := hGW l F D.k _ _ D.ad D.ad' D.B T ∅ (fun _ => 0) _ _ hset ⟨by simp, by simp⟩ (by simp)
    (by simp) (by simp) (by simp) hρ ht
  have e0 : (fun P : Ideal Zb => D.B ((fun _ => (0 : Matrix (Fin a) (Fin a) D.k)) P)) = fun _ => 0 :=
    funext fun _ => map_zero D.B
  rw [e0] at g0
  set z := finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T ∅ fun _ => 0))
  set q := z + finrank ℚ F * (a * (a - 1) / 2) + 1
  set h₀ := a ^ 2 * T.card - 1
  have hT1 : 1 ≤ a ^ 2 * T.card := Nat.mul_pos (pow_pos apos 2) h.ne.card_pos
  have hh₀ : h₀ + 1 = a ^ 2 * T.card := Nat.sub_add_cancel hT1
  obtain ⟨Γ, hΓ⟩ := hF a T h₀ apos hh₀
  obtain ⟨R₀, r₀, h0⟩ := (hU l a E F L T ρb 0 0 (TaylorWilesData₂.nil E) h taylorWiles_nil_ok).1
  have dn0 := (hU l a E F L T ρb 0 0 (TaylorWilesData₂.nil E) h taylorWiles_nil_ok).2 R₀ r₀ h0
  obtain ⟨γ₀, h1, h2'⟩ := hΓ l E F L ρb 0 0 (TaylorWilesData₂.nil E) R₀ r₀ (psC R₀ h₀) (constPowerSeriesAlgHom R₀ h₀) X h taylorWiles_nil_ok h0
    (cop_ps R₀ h₀)
  obtain ⟨f₀, hf₀⟩ := cls_ex hW h (taylorWiles_nil_ok (N := 0)) hv h2'
  choose y₀ hy₀ using fun k x => (pts_ex hW hP h (taylorWiles_nil_ok (N := 0)) h0 (hSys.base k x) (τ := Fin.elim0)
    (c := Fin.elim0) (·.elim0) (·.elim0)).imp fun _ h => h.1
  choose Ψ₀ h3 using fun k => (heckeM (ι := Empty) fd (M₀ k) R₀ r₀ (y₀ k) dn0 (hy₀ k) Empty.elim Empty.elim
    (fun W _ s => by simpa using W.algebraMap_mem s) (·.elim)).imp fun _ h => h.1
  obtain ⟨R, fR, xR, hR⟩ := (C.cop l E T Rv z fd).1
  obtain ⟨ρS, hρS⟩ := ps_map fd (Fin.append (0 : Fin q → PS E h₀) X)
    (Fin.addCases (fun i => by rw [Fin.append_left]; exact zero_mem _)
      (fun j => by rw [Fin.append_right]; exact X_max j))
  have hρ0 : ∀ i, ρS (X (Fin.castAdd h₀ i)) = 0 := fun i => (hρS _).trans (Fin.append_left _ _ _)
  have hρ1 : ∀ j, ρS (X (Fin.natAdd q j)) = X j := fun j => (hρS _).trans (Fin.append_right _ _ _)
  obtain ⟨ιS, hι⟩ := ps_map fd (fun j => (X (Fin.natAdd q j) : PS E (q + h₀))) fun _ => X_max _
  have hρι : ∀ s, ρS (ιS s) = s := by
    have := ps_compl fd (Fin h₀)
    have e := Ultrapatching.ringHom_ext_of_hausdorff (maximalIdeal (PS E h₀)) (f := (ρS.comp ιS : PS E h₀ →+* PS E h₀))
      (g := RingHom.id _) (fun o => by
        simp only [RingHom.coe_coe, RingHom.id_apply, RingHom.congr_fun c_eq_algebraMap,
          AlgHom.commutes]) (fun j => by simp [hι, hρ1]) (fun j => by simp [hι, hρ1]; exact X_max j)
    exact fun s => RingHom.congr_fun e s
  obtain ⟨θ₀, hθ⟩ := _root_.PolarisedDeformation.ca2.ps_ex (psC R₀ h₀) X X_max
  obtain ⟨N₀, hN₀⟩ := hSys.tw
  let B : κ → Set (∀ P, (Rv P).R) := fun k => {j | LocalProductVanishesAtLifts L ρb (S k) ρv j}
  have lev : ∀ N, ∃ (π : R.R →ₐ[OE E] (psC R₀ h₀).R) (φ : PS E (q + h₀) →ₐ[OE E] R.R)
      (ψ : κ → R.R →+* Matrix (Fin d) (Fin d) (PowerSeriesTruncation E (q + h₀) N)),
      Function.Surjective π ∧
      (∀ k s, ψ k (φ s) = Matrix.scalar (Fin d) (Ideal.Quotient.mk _ s)) ∧
      (∀ k r, (ψ k r).map (Ideal.Quotient.factor le_sup_right) =
        (quotientMatrixRingHom ρS ιS (Ψ₀ k) (π r)).map
          (Ideal.Quotient.factor (le_sup_left (b := maximalIdeal (PS E (q + h₀)) ^ N)))) ∧
      (∀ P, π.comp (fR P) = f₀ P) ∧ (∀ i, π (φ (X i)) = θ₀ (ρS (X i))) ∧
      (∀ k P, ∀ b ∈ J k P, ψ k (fR P b) = 0) ∧
      (∀ k, ∀ j ∈ B k, ψ k (∏ P, fR P (j P)) = 0) ∧
      ∀ k k' r i j, Ideal.Quotient.factor (le_sup_right (a := maximalIdealExtension E (PS E (q + h₀)))) (ψ k r i j) =
        Ideal.Quotient.factor le_sup_right (ψ k' r i j) := fun N => by
    have hN : N₀ ≤ max N N₀ := le_max_right _ _
    obtain ⟨Q, e, hQ, hpQ, hdim⟩ := hT l a E F L T ρb D q (max N N₀) h hAd g0.2.1 (by omega)
    obtain ⟨M, τ, m1, m2, m3, m4⟩ := hN₀ (max N N₀) hN q Q hQ
    obtain ⟨hr1, hr2, hr3⟩ := hprj q (max N N₀) Q e hQ hpQ
    obtain ⟨fin1, -, ineq⟩ := hGW l F D.k _ _ D.ad D.ad' D.B T Q.set e _ _ hset hr1
      (fun P hP => (hr3 P hP).1) (fun P hP => (hr3 P hP).2.1) (fun P hP g hg => ((hr3 P hP).2.2 g hg).1)
      (fun P hP g hg => ((hr3 P hP).2.2 g hg).2) hρ ht
    have hle : finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.ad T Q.set e)) ≤ z + a ^ 2 + 1 := by
      rw [hr2] at ineq
      have : (if l = 2 then 1 else 0) ≤ 1 := by split_ifs <;> simp
      omega
    obtain ⟨A, p, Ψ, δ, f, x, hL, hK⟩ := lev_exists₂ hW hU hP hG h hv hJ hQ D hpQ fin1 hle (Γ := Γ)
      (fun A r hr => hΓ l E F L ρb q (max N N₀) Q A r (psC A h₀) (constPowerSeriesAlgHom A h₀) X h hQ hr (cop_ps A h₀))
      h0 h1 hf₀ h3 M τ m1 m2 m3 m4
    exact lev_patching fd hR ρS θ₀ hρ0 hρ1 hθ (fun k => quotientMatrixRingHom ρS ιS (Ψ₀ k)) (fun k => quotientMatrixRingHom_C (Ψ₀ k))
      (fun k => quotientMatrixRingHom_X (Ψ₀ k) hι) (le_max_left N N₀) hL B fun k j hj n => hK k j hj n
  choose π φ ψ hπ hsc hcomp hloc hπφ hkill hkill2 hcong using lev
  obtain ⟨π', φ', ψ', hπ', hsc', hcomp', hlim⟩ := C.patch l E R (psC R₀ h₀) (q + h₀) d κ (RingHom.ker ρS)
    (fun k => quotientMatrixRingHom ρS ιS (Ψ₀ k)) π φ ψ fd hπ hsc (fun N k => ⟨1, fun r => by simpa using hcomp N k r⟩)
  have := (psC R₀ h₀).complete
  have := ps_compl fd (Fin (q + h₀))
  have := noethO fd
  have hloc' : ∀ P, π'.comp (fR P) = f₀ P := fun P => AlgHom.ext fun b =>
    haus_eq (I := maximalIdeal (psC R₀ h₀).R) fun n => by
      obtain ⟨N, hN, l1, -⟩ := hlim n {fR P b} ∅
      have := (l1 _ (Finset.mem_singleton_self _)).1
      rwa [← AlgHom.comp_apply (π N), hloc N P] at this
  have hX : ∀ i, π' (φ' (X i)) = θ₀ (ρS (X i)) := fun i =>
    haus_eq (I := maximalIdeal (psC R₀ h₀).R) fun n => by
      obtain ⟨N, hN, l1, l2⟩ := hlim n {φ' (X i)} {X i}
      have a1 := (l1 _ (Finset.mem_singleton_self _)).1
      have a2 := map_pow_max (π N) (l2 _ (Finset.mem_singleton_self _))
      rw [map_sub, hπφ] at a2
      simpa using add_mem a1 a2
  have hπφ' : ∀ s, π' (φ' s) = θ₀ (ρS s) := fun s => RingHom.congr_fun
    (Ultrapatching.ringHom_ext_of_hausdorff (maximalIdeal (psC R₀ h₀).R)
      (f := ((π'.comp φ' : PS E (q + h₀) →ₐ[OE E] (psC R₀ h₀).R) : PS E (q + h₀) →+* (psC R₀ h₀).R))
      (g := ((θ₀.comp ρS : PS E (q + h₀) →ₐ[OE E] (psC R₀ h₀).R) : PS E (q + h₀) →+* (psC R₀ h₀).R))
      (fun o => by simp only [RingHom.coe_coe, RingHom.congr_fun c_eq_algebraMap, AlgHom.commutes])
      (fun i => hX i) fun i => by
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp [hX, hρ0]
        · simp only [RingHom.coe_coe, AlgHom.comp_apply, hX, hρ1, hθ]; exact X_max j) s
  have O := out fd hP h h0 dn0 hf₀ h2' h3 hρι hθ hρ0 hρ1 fR π' φ' ψ' hπ' hsc' hcomp' hloc' hπφ' hSys.pos
  refine ⟨z, q + h₀, R, fR, xR, φ', ψ', hR, by omega, fun k => ⟨⟨hSys.pos, hsc' k⟩, ?_⟩,
    fun k j hj => ?_, fun k k' r i j => ?_, O.1, O.2⟩
  · refine iSup_le fun P => Ideal.map_le_iff_le_comap.2 fun b hb => ?_
    refine Matrix.ext fun i j => ?_
    refine haus_eq (I := maximalIdeal (PS E (q + h₀))) fun n => ?_
    obtain ⟨N, hN, l1, -⟩ := hlim n {fR P b} ∅
    have := congrFun (congrFun ((l1 _ (Finset.mem_singleton_self _)).2 k) i) j
    simp only [Matrix.map_apply, hkill N k P b hb, Matrix.zero_apply, map_zero] at this
    simpa using Ideal.Quotient.eq_zero_iff_mem.1 this
  · rw [RingHom.mem_ker]
    refine Matrix.ext fun i i' => ?_
    refine haus_eq (I := maximalIdeal (PS E (q + h₀))) fun n => ?_
    obtain ⟨N, hN, l1, -⟩ := hlim n {∏ P, fR P (j P)} ∅
    have := congrFun (congrFun ((l1 _ (Finset.mem_singleton_self _)).2 k) i) i'
    simp only [Matrix.map_apply, hkill2 N k j hj, Matrix.zero_apply, map_zero] at this
    simpa using Ideal.Quotient.eq_zero_iff_mem.1 this
  · refine mem_of_sup fun n => ?_
    obtain ⟨N, hN, l1, -⟩ := hlim n {r} ∅
    have e1 := congrFun (congrFun ((l1 _ (Finset.mem_singleton_self _)).2 k) i) j
    have e2 := congrFun (congrFun ((l1 _ (Finset.mem_singleton_self _)).2 k') i) j
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (ψ N k r i j)
    obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (ψ N k' r i j)
    have e3 := hcong N k k' r i j
    rw [← hs, ← hs', Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at e3
    simp only [Matrix.map_apply, ← hs, ← hs', Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at e1 e2
    have e4 : ψ' k r i j - ψ' k' r i j =
        ((ψ' k r i j - s) - (ψ' k' r i j - s')) + (s - s') := by ring
    rw [e4]
    exact add_mem (Ideal.mem_sup_right (sub_mem e1 e2))
      ((show maximalIdealExtension E (PS E (q + h₀)) ⊔ maximalIdeal (PS E (q + h₀)) ^ N ≤
        maximalIdealExtension E (PS E (q + h₀)) ⊔ maximalIdeal (PS E (q + h₀)) ^ n from
        sup_le_sup_left (Ideal.pow_le_pow_right hN) _) e3)
end
end AutomorphyLifting.X
