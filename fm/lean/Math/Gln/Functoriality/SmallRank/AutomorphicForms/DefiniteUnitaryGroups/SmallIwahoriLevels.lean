import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.Congruence
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.CommonEigenvector
import Gln.Functoriality.SmallRank.PadicGroups.PrincipalSeries.JacquetModuleEigenvalues
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems.A2
noncomputable section
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {T : Finset (Ideal Zb)}

theorem isUnit_natCast_of_not_dvd₂ {N : ℕ} (h : ¬ l ∣ N) : IsUnit ((N : ℕ) : Ol l) := by
  have := (UnitaryFormTowers.card_unit (⊥ : Cf l) h).map (LocalLiftingRing.coefficientRingInclusion₂ (⊥ : Cf l))
  simpa using this

theorem small_U (𝒢 : DefiniteUnitaryGroupDatum l a K T) (hl : a + 1 < l)
    (hK : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K) : Small (Ol l) 𝒢.Δ 𝒢.U := by
  refine ⟨𝒢.cls, fun x => ⟨?_, 𝒢.fin x⟩⟩
  apply isUnit_natCast_of_not_dvd₂
  intro hd
  have := 𝒢.fin x
  obtain ⟨h, hh⟩ := exists_prime_orderOf_dvd_card' l hd
  obtain ⟨δ, hδ, e⟩ := Subgroup.mem_map.1 h.2.2
  have ho : orderOf δ = l := by
    have h1 : orderOf (h : 𝒢.Γ) = l := by rw [Subgroup.orderOf_coe, hh]
    rw [← e] at h1
    rwa [orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective δ] at h1
  have h1 := 𝒢.tors δ hδ l Fact.out ho
  have h2 := relIndex_cyc (l := l) hK
  omega

theorem lev_fin (𝒢 : DefiniteUnitaryGroupDatum l a K T) (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a))
    (hQ : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T w) (hO : ∀ w ∈ Q, IsOpen (J w : Set (Gv w a))) :
    Finite (𝒢.U ⧸ (𝒢.D.levelAtPlaces Q J).subgroupOf 𝒢.U) := by
  haveI : ∀ w : Q, Finite (Kx w.1 a ⧸ (J w.1).subgroupOf (Kx w.1 a)) :=
    fun w => S1.fin_open le_rfl (hO w.1 w.2)
  refine ParahoricHeckeTheory.finite_quot _ (fun u (w : Q) => (QuotientGroup.mk ⟨𝒢.D.p w.1 u,
    𝒢.D.pU w.1 (hQ w.1 w.2) u u.2⟩ : Kx w.1 a ⧸ (J w.1).subgroupOf (Kx w.1 a))) fun u u' e => ?_
  rw [Subgroup.mem_subgroupOf, UnitaryFormTowers.mem_levelAtPlaces]
  refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ u.2) u'.2, fun w hw => ?_⟩
  have := congrFun e ⟨w, hw⟩
  have h2 := QuotientGroup.eq.1 this
  rw [Subgroup.mem_subgroupOf] at h2
  simpa [map_mul, map_inv] using h2

theorem small_lev (𝒢 : DefiniteUnitaryGroupDatum l a K T) (hl : a + 1 < l)
    (hK : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K)
    (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a))
    (hQ : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T w) (hO : ∀ w ∈ Q, IsOpen (J w : Set (Gv w a))) :
    Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) :=
  IntegralTwistedLevel.small_sub (RingHom.id _) inf_le_left (lev_fin 𝒢 Q J hQ hO) (small_U 𝒢 hl hK)

theorem small_level_of_torsionFree (𝒢 : DefiniteUnitaryGroupDatum l a K T) (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a))
    (hQ : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T w) (hO : ∀ w ∈ Q, IsOpen (J w : Set (Gv w a))) {w₀ : Pl K} (hw₀ : w₀ ∈ Q)
    (hJ : ∀ g ∈ J w₀, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1) : Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) := by
  have hs : Small PUnit 𝒢.Δ 𝒢.U := ⟨𝒢.cls, fun x => ⟨isUnit_of_subsingleton _, 𝒢.fin x⟩⟩
  have hs' := IntegralTwistedLevel.small_sub (RingHom.id PUnit) (inf_le_left : 𝒢.D.levelAtPlaces Q J ≤ 𝒢.U) (lev_fin 𝒢 Q J hQ hO) hs
  refine ⟨hs'.1, fun x => ?_⟩
  have hf : Finite ↥(𝒢.D.levelAtPlaces Q J ⊓ 𝒢.Δ.map (MulAut.conj x).toMonoidHom) := (hs'.2 x).2
  refine ⟨?_, hf⟩
  have key : ∀ h : ↥(𝒢.D.levelAtPlaces Q J ⊓ 𝒢.Δ.map (MulAut.conj x).toMonoidHom), h = 1 := fun h => by
    have h0 : 𝒢.D.p w₀ (h : 𝒢.Γ) = 1 := by
      refine hJ _ (((UnitaryFormTowers.mem_levelAtPlaces _ _ _ _).1 h.2.1).2 w₀ hw₀) (orderOf h) (orderOf_pos h) ?_
      rw [← map_pow, ← Subgroup.coe_pow, pow_orderOf_eq_one]
      simp
    obtain ⟨δ, hδ, e⟩ := Subgroup.mem_map.1 h.2.2
    have h1 : 𝒢.D.p w₀ δ = 1 := by
      rw [← e] at h0
      simpa [MulAut.conj_apply, map_mul, map_inv] using h0
    have h2 := 𝒢.emb w₀ (hQ w₀ hw₀) δ hδ h1
    apply Subtype.ext
    simp [← e, h2, MulAut.conj_apply]
  haveI : Subsingleton ↥(𝒢.D.levelAtPlaces Q J ⊓ 𝒢.Δ.map (MulAut.conj x).toMonoidHom) :=
    ⟨fun a b => (key a).trans (key b).symm⟩
  have e : Nat.card ↥(𝒢.D.levelAtPlaces Q J ⊓ 𝒢.Δ.map (MulAut.conj x).toMonoidHom) = 1 := Nat.card_of_subsingleton 1
  rw [e]
  simp

variable {v : HeightOneSpectrum (𝓞 K)}

theorem par_open (b : Fin a → ℕ) : IsOpen (Par v b : Set (Gv v a)) :=
  Subgroup.isOpen_mono (S1.principalCongruenceGL_one_le.trans (UnitaryFormTowers.principalCongruence_le_parahoric le_rfl b)) S1.isOpen_principalCongruenceGL_one

theorem par_compact (b : Fin a → ℕ) : IsCompact (Par v b : Set (Gv v a)) :=
  IsCompact.of_isClosed_subset SymplecticTransfer.integralGLSubgroup_compact (Subgroup.isClosed_of_isOpen _ (par_open b))
    fun x hx => by
      have := UnitaryFormTowers.parahoric_le_integral b hx
      rwa [UnitaryFormTowers.maximalCompact_eq_integralGL₃] at this

theorem iwahoriSubgroup_le_iwahoriSubgroup : IwahoriSubgroup₃ v a ≤ AutomorphicRepresentationsGL.Iw v a :=
  (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure
    ⟨SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => (UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).2 (hg.1 i j).1, fun i j => (UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).2 (hg.1 i j).2⟩,
      fun i j h => (UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂ _).2 (hg.2 i j h)⟩

theorem admissible_iwahori_tameChar {Q : Finset (Pl K)} (hgd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T w)
    (hap : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart (PolarisedDeformation.kp K) w w') (χ : ∀ w : Pl K, Fin a → Fv w → Ql l)
    (hχ : ∀ w ∈ Q, ∀ j, IsTameChar w (χ w j)) :
    IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q (fun w => IwahoriSubgroup₃ w a) (fun w => chB w (fun i => i.val) (χ w)) := by
  refine ⟨fun w hw => ?_, hap⟩
  have h := (ParahoricHeckeTheory.finIdx _ w a (fun i => i.val) (fun i => i.val) 1).2.2 (Ql l) a (χ w) (hχ w hw)
  have h2 := S1.principalCongruence_le_parahoric_and_char_eq_one ParahoricHeckeTheory.finIdx (fun i : Fin a => i.val) (χ w) (hχ w hw)
  exact ⟨hgd w hw, UnitaryFormTowers.parahoric_le_integral _, h.1, h.2.1, 1, h2.1, h2.2⟩
end
end TameTaylorWilesSystems.A2
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.A2
noncomputable section
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {T : Finset (Ideal Zb)}

theorem exists_prime_over_place₂ (w : Pl K) : ∃ P, Ov w P :=
  let ⟨P, a, b⟩ := CharactersWithLocalConditions.exists_over (k := K) w
  ⟨P, a, congrArg HeightOneSpectrum.asIdeal b⟩

theorem exists_G (hU : TameTaylorWilesSystems.T.DefiniteUnitaryDatumExists) (hFl : PolarisedDeformation.K.Fl) (ι : Ql l ≃+* ℂ) {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {D : Set (Ideal Zb)}
    (hr : PolarisedDeformation.Rg π) (hD : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K D) (hne : D.Nonempty) (hsc : ∀ P ∈ D, PolarisedDeformation.IsSupercuspidalAt₂ π P) :
    ∃ T : Finset (Ideal Zb), (∀ P ∈ T, P ∈ D) ∧ (∀ P ∈ D, ¬ PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P) ∧ (∀ P ∈ T, P.IsMaximal) ∧
      ∃ 𝒢 : DefiniteUnitaryGroupDatum l n K T, ∀ wt, IsDominantConjSelfDualWeight wt →
        (wt = 0 ∨ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Spl K P) → Nonempty (UnitaryFormsDatum 𝒢 ι wt π) := by
  obtain ⟨T, h1, h2, h3⟩ := exists_reps hFl (IsStableSplitPrimeSet.isStableSplitPrimeSet_of_dividing hD)
  have hT : T.Nonempty := by
    obtain ⟨P, hP⟩ := hne
    have := h3 P hP
    simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at this
    obtain ⟨P₀, h0, -⟩ := this
    exact ⟨P₀, h0⟩
  exact ⟨T, h2, h3, h1.1, hU l n K ι T π hr.odd hr.one hr.fd h1 hT hr.conjSelfDual₂ fun P hP =>
    ⟨hD.spl P (h2 P hP), hD.ne P (h2 P hP), hsc P (h2 P hP)⟩⟩

theorem iso_ne {w : Pl K} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) w)} {J : Subgroup (Gv w n)} {ψ : Gv w n → ℂ} {y : ρ.Y}
    (h0 : y ≠ 0) (hy : ∀ g ∈ J, ρ.π g y = ψ g • y) : Iso ρ.π J ψ ≠ ⊥ := fun e => by
  have : y ∈ Iso ρ.π J ψ := by
    simp only [Iso, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero]
    exact hy
  rw [e] at this
  exact h0 (by simpa using this)

variable {ι : Ql l ≃+* ℂ} {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {wt : (K →+* ℂ) → Fin n → ℤ}

theorem first_vec (𝒢 : DefiniteUnitaryGroupDatum l n K T) (𝒟 : UnitaryFormsDatum 𝒢 ι wt π) {x : 𝒟.X} (hx : 𝒟.π x = π)
    {D W : Set (Ideal Zb)} {Q : Finset (Pl K)} (hq : PlaceRepresentativeProperties K D W T Q) (J : ∀ w : Pl K, Subgroup (Gv w n))
    (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J (fun _ _ => (1 : Ql l)))
    (hiso : ∀ w ∈ Q, ∃ y : (π.loc w).Y, y ≠ 0 ∧ ∀ g ∈ J w, (π.loc w).π g y = y)
    (hs : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ W → PolarisedDeformation.Sph π P) :
    𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun _ _ => 1) ≠ ⊥ := by
  refine 𝒟.glob x Q J _ hA (fun w hw => ?_) (fun w hg ha => ?_)
  · rw [hx]
    obtain ⟨y, h0, hy⟩ := hiso w hw
    exact iso_ne h0 fun g hg => by simpa using hy g hg
  · rw [hx]
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    obtain ⟨h1, h2⟩ := hq.back w P o hg ha
    obtain ⟨hP, hv⟩ := hs P o.1 h1 h2
    rwa [S1.place_eq_of_over o hP] at hv

theorem out_sph (hS : SphericalHeckeEigenvalues₂.SphOut) (𝒢 : DefiniteUnitaryGroupDatum l n K T) (𝒟 : UnitaryFormsDatum 𝒢 ι wt π) {x : 𝒟.X}
    {D W : Set (Ideal Zb)} {Q : Finset (Pl K)} (hq : PlaceRepresentativeProperties K D W T Q) {J : ∀ w : Pl K, Subgroup (Gv w n)}
    {η : ∀ w : Pl K, Gv w n → Ql l} (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η)
    (hne : 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥) {P : Ideal Zb} (hP : P.IsMaximal)
    (hD : P ∉ D) (hW : P ∉ W) : PolarisedDeformation.Sph (𝒟.π x) P := by
  by_cases hs : PolarisedDeformation.Spl K P
  · obtain ⟨g, ha⟩ := hq.out _ P (UnitaryFormTowers.liesOver_place₂ hP) hD hW hs
    exact hS l n K T ι π 𝒢 wt 𝒟 Q J η x _ P hA hne g ha (UnitaryFormTowers.liesOver_place₂ hP)
  · exact (𝒟.mem x).inert P hP hs

theorem forall_exists_principalSeries_of_over (hLo : PolarisedDeformation.K.Lo) (hfd : PolarisedDeformation.Fd K) (hn : 0 < n) {π₁ : AutomorphicRepresentationsGL.Cusp K (Fin n)} (hc : PolarisedDeformation.IsUnitaryConjSelfDual π₁)
    {D W : Set (Ideal Zb)} {Q : Finset (Pl K)} (hq : PlaceRepresentativeProperties K D W T Q)
    (h : ∀ w ∈ Q, ∀ P, Ov w P → ∃ X, PolarisedDeformation.IsUnlinkedPrincipalSeries π₁ P X) : ∀ P ∈ W, ∃ X, PolarisedDeformation.IsUnlinkedPrincipalSeries π₁ P X := by
  intro P hP
  obtain ⟨w, hw, P', o, g, hg, rfl⟩ := hq.cov P hP
  obtain ⟨X, hX⟩ := h w hw P' o
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11⟩ := hLo n K π₁ P' hn hfd hc.1
  obtain ⟨-, -, -, -, -, h6, -⟩ := h11 g hg hc
  exact h6 X hX

theorem adm_one {F : Fld} {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w n)}
    (hgd : ∀ w ∈ Q, Gd F T w) (hap : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart F w w')
    (hJ : ∀ w ∈ Q, J w ≤ Kx w n) (hm : ∀ w ∈ Q, ∃ m, PrincipalCongruenceSubgroup₅ w n m ≤ J w) :
    IsAdmissibleOpenLevel F T Q J (fun _ _ => (1 : Ql l)) := by
  refine ⟨fun w hw => ?_, hap⟩
  obtain ⟨m, h⟩ := hm w hw
  exact ⟨hgd w hw, hJ w hw, rfl, fun _ _ _ _ => by simp, m, h, fun _ _ => rfl⟩

theorem norm_le_of_close {x : Ql l} (h : ‖x - 1‖ < 1) : ‖x‖ ≤ 1 := by
  have : x = (x - 1) + 1 := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le (by simp))
end
end TameTaylorWilesSystems.A2
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
open A2

theorem iwahoriTamePrincipalCongruence_of (hU : T.DefiniteUnitaryDatumExists) (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo) (hA : SphericalHeckeEigenvalues₂.CongruenceBetweenLevelCharacters) (hS : SphericalHeckeEigenvalues₂.SphOut)
    (hI : SphericalHeckeEigenvalues₂.LocalIsotypicVectorOfOccurrence) (hPs : SphericalHeckeEigenvalues₂.PrincipalSeriesOfIwahoriVector) : PolarisedDeformation.IwahoriTamePrincipalCongruence := by
  intro n u
  refine ⟨n + 1, ?_⟩
  intro l _ K _ ι π D U hr hap hL hD hUd hne hdj hsc hUi hout
  have hfd := hr.fd
  have hn0 : 0 < n := by have := hr.one; omega
  obtain ⟨T, hTD, hTc, hTm, 𝒢, hG⟩ := exists_G hU hFl ι hr hD hne hsc
  have hu := pos_u hr hap
  have hspl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Spl K P :=
    fun P hP hl => inf_le_left.trans (hL.2 P hP hl)
  obtain ⟨𝒟⟩ := hG (wtU K n u) (wtOk_wtU_of_pos_of_odd hu hr.odd) (.inr hspl)
  obtain ⟨x₀, hx₀⟩ := 𝒟.desc π (hasPrescribedLocalTypes_self T hr hap)
  obtain ⟨Q, hq⟩ := exists_placeRepresentatives hfd hFl (IsStableSplitPrimeSet.isStableSplitPrimeSet_of_dividing hD) (IsStableSplitPrimeSet.isStableSplitPrimeSet_of_dividing hUd) hdj hTD hTc
  have hdiv : ∀ w ∈ Q, l ∣ Ideal.absNorm w.asIdeal - 1 := fun w hw => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    have hPU := hq.mem w hw P o
    have h1 : TameTaylorWilesSystems.residueFieldCard₃ K P ≡ 1 [MOD l] := UnitaryFormTowers.q_mod inferInstance o.1 (hUd.ne P hPU) (hUi P hPU).2
    have h2 : TameTaylorWilesSystems.residueFieldCard₃ K P = Ideal.absNorm w.asIdeal := S1.residueCard_eq_absNorm₁₀ o
    rw [h2] at h1
    exact (Nat.modEq_iff_dvd' (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot))).1 h1.symm
  have hchi : ∀ w : Pl K, ∃ χ : Fin n → Fv w → Ql l, w ∈ Q → (∀ j, IsTameChar w (χ j)) ∧
      (∀ j y, Valued.v y = 1 → ‖χ j y - 1‖ < 1) ∧
      ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y := fun w => by
    by_cases hw : w ∈ Q
    · obtain ⟨χ, h⟩ := RootOfUnityCharacter₂.exists_chi (l := l) w n 1 (by have := hL.1; rw [pow_one]; omega)
        (by rw [pow_one]; exact hdiv w hw)
      exact ⟨χ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose χ hχ using hchi
  let J : ∀ w : Pl K, Subgroup (Gv w n) := fun w => IwahoriSubgroup₃ w n
  let η' : ∀ w : Pl K, Gv w n → Ql l := fun w => chB w (fun i : Fin n => i.val) (χ w)
  have hA1 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J (fun _ _ => (1 : Ql l)) := adm_one hq.gd hq.apart
    (fun _ _ => UnitaryFormTowers.parahoric_le_integral _) (fun _ _ => ⟨1, UnitaryFormTowers.principalCongruence_le_parahoric le_rfl _⟩)
  have hA2 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η' := admissible_iwahori_tameChar hq.gd hq.apart χ fun w hw => (hχ w hw).1
  have hsm : Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) :=
    small_lev 𝒢 (by have := hL.1; omega) hL.2 Q J hq.gd fun _ _ => par_open _
  have hv0 := first_vec 𝒢 𝒟 hx₀ hq J hA1 (fun w hw => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    obtain ⟨⟨hP, y, h0, hy⟩, -⟩ := hUi P (hq.mem w hw P o)
    have e := S1.place_eq_of_over o hP
    subst e
    exact ⟨y, h0, fun g hg => hy g (iwahoriSubgroup_le_iwahoriSubgroup hg)⟩) hout
  have hcl : ∀ w ∈ Q, ∀ g ∈ J w, ‖η' w g - 1‖ < 1 := fun w hw g hg =>
    ReductionIsomorphism.norm_blockChar_sub_one_lt_one (hχ w hw).1 (hχ w hw).2.1 hg
  obtain ⟨x', hv', hcg⟩ := hA l n K T ι π 𝒢 _ 𝒟 Q J (fun _ _ => 1) η' hr.odd hfd hTm hA1 hA2 hsm
    (fun w hw g hg => ⟨by simp, norm_le_of_close (hcl w hw g hg), by
      rw [norm_sub_rev]; exact hcl w hw g hg⟩) x₀ hv0
  have hm := 𝒟.mem x'
  rw [hx₀] at hcg
  refine ⟨𝒟.π x', hm.conjSelfDual₂, (ap_iff hu hr.odd).2 hm.wt, hcg, fun P hP => hm.ut P (hD.max P hP) (hTc P hP),
    ?_, fun P hP h1 h2 => out_sph hS 𝒢 𝒟 hq hA2 hv' hP h1 h2⟩
  refine forall_exists_principalSeries_of_over hLo hfd hn0 hm.conjSelfDual₂ hq fun w hw P o => ?_
  obtain ⟨z, h0, hz⟩ := hI l n K T ι π 𝒢 _ 𝒟 Q J η' x' w hA2 hv' hw (par_compact _)
  refine hPs n K (𝒟.π x') w P (fun i y => ι (χ w i y)) hn0 hm.conjSelfDual₂.1 o
    (fun i => S1.tame_map ι ((hχ w hw).1 i)) (fun i j hij => ?_) (iso_ne h0 fun g hg => ?_)
  · obtain ⟨y, h1, h2⟩ := (hχ w hw).2.2 i j hij
    exact ⟨y, h1, fun e => h2 (ι.injective e)⟩
  · rw [hz g hg, S1.map_blockCharacter₂]
end
end TameTaylorWilesSystems
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.A2
noncomputable section
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {T : Finset (Ideal Zb)}
  {v : HeightOneSpectrum (𝓞 K)}

theorem v_le_of_norm {x : Fv v} {m : ℕ} (h : ‖x‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m) :
    Valued.v x ≤ WithZero.exp (-(m : ℤ)) := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v x = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)).symm⟩
  rw [SymplecticTransfer.norm_of_val v hk, inv_pow, ← zpow_natCast, ← zpow_neg] at h
  rw [hk, WithZero.exp_le_exp]
  exact (zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ v)).1 h

theorem principalCongruenceSubgroupGL_le (m : ℕ) : SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) m ≤ PrincipalCongruenceSubgroup₅ v n m := fun g hg => by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 hg
  exact Subgroup.subset_closure ⟨S1.integralGL_le_Kx h1, fun i j => v_le_of_norm (h2 i j)⟩

def pw (w : Pl K) (m : ℕ) : Fv w := ((SymplecticTransfer.unif w ^ m : (Fv w)ˣ) : Fv w)

theorem norm_uniformiserPow (w : Pl K) (m : ℕ) : ‖pw w m‖ = (SymplecticTransfer.qv w)⁻¹ ^ m := by
  simp [pw, SymplecticTransfer.norm_unif]

theorem uniformiserPow_ne_zero (w : Pl K) (m : ℕ) : pw w m ≠ 0 := Units.ne_zero _

theorem norm_uniformiserPow_lt_one (w : Pl K) {m : ℕ} (hm : 0 < m) : ‖pw w m‖ < 1 := by
  rw [norm_uniformiserPow]
  exact pow_lt_one₀ (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)) hm.ne'

theorem near_iff (w : Pl K) {m : ℕ} (hm : 0 < m) (g : Gv w n) :
    TensorProductLifting.W.Near ‖pw w m‖ g ↔ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m := by
  rw [norm_uniformiserPow, SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos hm]
  rfl

theorem w1_all (Q : Finset (Pl K)) {m : ℕ} (hm : 0 < m) (hl : ∀ w ∈ Q, (l : 𝓞 K) ∈ w.asIdeal)
    (hn : ∀ w ∈ Q, n ≤ Ideal.absNorm w.asIdeal) :
    ∃ (ψ : ∀ w : Pl K, AddChar (Fv w) ℂ) (β : ∀ w : Pl K, Fin n → Fv w), ∀ w ∈ Q,
      TensorProductLifting.W.Setup (pw w m) (ψ w) (β w) ∧ ∀ y, ∃ N : ℕ, ψ w y ^ l ^ N = 1 := by
  have : ∀ w : Pl K, ∃ (ψ : AddChar (Fv w) ℂ) (β : Fin n → Fv w), w ∈ Q →
      TensorProductLifting.W.Setup (pw w m) ψ β ∧ ∀ y, ∃ N : ℕ, ψ y ^ l ^ N = 1 := fun w => by
    by_cases hw : w ∈ Q
    · obtain ⟨ψ, β, h⟩ := DefiniteUnitaryGroup.w1_data K w n l (pw w m) (hl w hw) (hn w hw) (uniformiserPow_ne_zero w m) (norm_uniformiserPow_lt_one w hm)
      exact ⟨ψ, β, fun _ => h⟩
    · exact ⟨1, 0, fun h => absurd h hw⟩
  choose ψ β h using this
  exact ⟨ψ, β, h⟩

def ellAdicTransportedChar (ι : Ql l ≃+* ℂ) (ψ : ∀ w : Pl K, AddChar (Fv w) ℂ) (β : ∀ w : Pl K, Fin n → Fv w)
    (w : Pl K) (g : Gv w n) : Ql l := ι.symm (TensorProductLifting.W.chi (ψ w) (β w) g)

theorem eta_close {ι : Ql l ≃+* ℂ} {ψ : ∀ w : Pl K, AddChar (Fv w) ℂ} {β : ∀ w : Pl K, Fin n → Fv w} {w : Pl K}
    (h : ∀ y, ∃ N : ℕ, ψ w y ^ l ^ N = 1) (g : Gv w n) : ‖ellAdicTransportedChar ι ψ β w g - 1‖ < 1 := by
  obtain ⟨N, hN⟩ := h (∑ i, β w i * (g.val i i - 1))
  refine RootOfUnityCharacter₂.close_one (N := N) ?_
  rw [ellAdicTransportedChar, TensorProductLifting.W.chi, ← map_pow, hN, map_one]

theorem adm_w1 {Q : Finset (Pl K)} (hgd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T w)
    (hap : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart (PolarisedDeformation.kp K) w w') {m : ℕ} (hm : 0 < m) {ι : Ql l ≃+* ℂ}
    {ψ : ∀ w : Pl K, AddChar (Fv w) ℂ} {β : ∀ w : Pl K, Fin n → Fv w}
    (hS : ∀ w ∈ Q, TensorProductLifting.W.Setup (pw w m) (ψ w) (β w)) :
    IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q (fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m) (ellAdicTransportedChar ι ψ β) := by
  refine ⟨fun w hw => ⟨hgd w hw, ?_, ?_, fun x hx y hy => ?_, 2 * m, ?_, fun x hx => ?_⟩, hap⟩
  · rw [UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact SymplecticTransfer.principalCongruenceSubgroupGL_le₄ m
  · simp [ellAdicTransportedChar, TensorProductLifting.W.chi_one]
  · rw [ellAdicTransportedChar, (hS w hw).chi_mul ((near_iff w hm x).2 hx) ((near_iff w hm y).2 hy), map_mul]; rfl
  · exact (UnitaryFormTowers.principalCongruence_le_principalCongruenceGL (2 * m)).trans (SymplecticTransfer.principalCongruenceSubgroupGL_anti (by omega))
  · have hx' := (SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 (UnitaryFormTowers.principalCongruence_le_principalCongruenceGL (2 * m) hx)).2
    rw [ellAdicTransportedChar, TensorProductLifting.W.chi, (hS w hw).small _ fun i => ?_, map_one]
    have := hx' i i
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at this
    rw [norm_uniformiserPow, ← pow_add, ← two_mul]
    exact this
end
end TameTaylorWilesSystems.A2
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
open A2

theorem w2 (hU : T.DefiniteUnitaryDatumExists) (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo) (hB : SphericalHeckeEigenvalues₂.CongruenceBetweenCoefficientSystems) (hS : SphericalHeckeEigenvalues₂.SphOut)
    (hI : SphericalHeckeEigenvalues₂.LocalIsotypicVectorOfOccurrence) (hPs : SphericalHeckeEigenvalues₂.PrincipalSeriesOfType) (hT : SphericalHeckeEigenvalues₂.CongruenceSubgroupTorsionFree) : PolarisedDeformation.W2 := by
  intro l n u u' _ K _ ι π D hr hap hu' hD hne hsc hl hout
  have hfd := hr.fd
  have hn0 : 0 < n := by have := hr.one; omega
  obtain ⟨T, hTD, hTc, hTm, 𝒢, hG⟩ := exists_G hU hFl ι hr hD hne hsc
  have hu := pos_u hr hap
  have hspl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Spl K P := fun P hP h => (hl P hP h).1
  obtain ⟨𝒟⟩ := hG (wtU K n u) (wtOk_wtU_of_pos_of_odd hu hr.odd) (.inr hspl)
  obtain ⟨𝒟'⟩ := hG (wtU K n u') (wtOk_wtU_of_pos_of_odd hu' hr.odd) (.inr hspl)
  obtain ⟨x₀, hx₀⟩ := 𝒟.desc π (hasPrescribedLocalTypes_self T hr hap)
  let W : Set (Ideal Zb) := {P | P.IsMaximal ∧ (l : Zb) ∈ P}
  have hW : IsStableSplitPrimeSet K W := ⟨fun P h => h.1, fun P h => hspl P h.1 h.2,
    ⟨{l}, fun P h hO => hO l (by simp) Fact.out h.2⟩,
    fun P h g hg => ⟨WeilDeligneTheory.max_smul g h.1, (UnitaryFormTowers.same_nat ⟨g, hg, rfl⟩ l).1 h.2⟩⟩
  have hdj : Disjoint D W := Set.disjoint_left.2 fun P h h' => hD.ne P h h'.2
  obtain ⟨Q, hq⟩ := exists_placeRepresentatives hfd hFl (IsStableSplitPrimeSet.isStableSplitPrimeSet_of_dividing hD) hW hdj hTD hTc
  obtain ⟨P₀, hP₀, hl₀⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
  obtain ⟨w₀, hw₀, -⟩ := hq.cov P₀ ⟨hP₀, hl₀⟩
  obtain ⟨m₁, h₁⟩ := 𝒟.deep
  obtain ⟨m₂, h₂⟩ := 𝒟'.deep
  obtain ⟨m₃, h₃⟩ := hT K w₀ n
  obtain ⟨m, hmdef⟩ : ∃ m, m = m₁ + m₂ + m₃ + 1 := ⟨_, rfl⟩
  have hm : 0 < m := by omega
  let J : ∀ w : Pl K, Subgroup (Gv w n) := fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m
  have hlw : ∀ w ∈ Q, (l : 𝓞 K) ∈ w.asIdeal := fun w hw => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    rw [← o.2]
    exact (nat_mem_under K P l).2 (hq.mem w hw P o).2
  have hnw : ∀ w ∈ Q, n ≤ Ideal.absNorm w.asIdeal := fun w hw => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    rw [← S1.residueCard_eq_absNorm₁₀ o]
    have h := hq.mem w hw P o
    exact (hl P h.1 h.2).2
  obtain ⟨ψ, β, hψ⟩ := w1_all (l := l) (n := n) Q hm hlw hnw
  have hA1 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J (fun _ _ => (1 : Ql l)) := adm_one hq.gd hq.apart
    (fun _ _ => UnitaryFormTowers.principalCongruenceSubgroupGL_le_Kx m) (fun _ _ => ⟨m, UnitaryFormTowers.principalCongruence_le_principalCongruenceGL m⟩)
  have hA2 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J (ellAdicTransportedChar ι ψ β) := adm_w1 hq.gd hq.apart hm fun w hw => (hψ w hw).1
  have hsm : Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) := small_level_of_torsionFree 𝒢 Q J hq.gd (fun _ _ => SymplecticTransfer.principalCongruenceSubgroupGL_open m) hw₀
    fun g hg k hk e => h₃ g (principalCongruenceSubgroupGL_le m₃ (SymplecticTransfer.principalCongruenceSubgroupGL_anti (by omega) hg)) k hk e
  have hv0 := first_vec 𝒢 𝒟 hx₀ hq J hA1 (fun w hw => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    have hPW := hq.mem w hw P o
    obtain ⟨hP, y, h0, hy⟩ := hout P o.1 fun h => hD.ne P h hPW.2
    have e := S1.place_eq_of_over o hP
    subst e
    exact ⟨y, h0, fun g hg => hy g (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ m hg)⟩) (fun P hP h1 _ => hout P hP h1)
  have hdeep : ∀ u ∈ 𝒢.D.levelAtPlaces Q J, (∀ i j, ‖(𝒟.ξ u - 1) i j‖ < 1) ∧ ∀ i j, ‖(𝒟'.ξ u - 1) i j‖ < 1 := by
    intro u hu''
    obtain ⟨huU, hQu⟩ := (UnitaryFormTowers.mem_levelAtPlaces _ _ _ _).1 hu''
    have key : ∀ m', m' ≤ m → ∀ w : Pl K, (l : 𝓞 K) ∈ w.asIdeal →
        ∃ w', ¬ Apart (PolarisedDeformation.kp K) w w' ∧ 𝒢.D.p w' u ∈ PrincipalCongruenceSubgroup₅ w' n m' := fun m' hm' w hw => by
      obtain ⟨P, o⟩ := exists_prime_over_place₂ w
      have hPW : P ∈ W := ⟨o.1, (nat_mem_under K P l).1 (o.2 ▸ hw)⟩
      obtain ⟨w', hw', P', o', hs⟩ := hq.cov P hPW
      exact ⟨w', fun ha => ha P P' o o' (UnitaryFormTowers.same_symm hs),
        principalCongruenceSubgroupGL_le m' (SymplecticTransfer.principalCongruenceSubgroupGL_anti hm' (hQu w' hw'))⟩
    exact ⟨h₁ u huU (key m₁ (by omega)), h₂ u huU (key m₂ (by omega))⟩
  obtain ⟨x', hv', hcg⟩ := hB l n K T ι π 𝒢 _ _ 𝒟 𝒟' Q J (fun _ _ => 1) (ellAdicTransportedChar ι ψ β) hr.odd hfd hTm
    hA1 hA2 hsm (fun w hw g _ => ⟨by simp, norm_le_of_close (eta_close (hψ w hw).2 g), by simp,
      eta_close (hψ w hw).2 g⟩) hdeep x₀ hv0
  have hm' := 𝒟'.mem x'
  rw [hx₀] at hcg
  refine ⟨𝒟'.π x', hm'.conjSelfDual₂, (ap_iff hu' hr.odd).2 hm'.wt, hcg, fun P hP => hm'.ut P (hD.max P hP) (hTc P hP),
    fun P hP hPD => ⟨fun hlP => out_sph hS 𝒢 𝒟' hq hA2 hv' hP hPD (fun h => hlP h.2), fun hlP =>
      forall_exists_principalSeries_of_over hLo hfd hn0 hm'.conjSelfDual₂ hq (fun w hw P o => ?_) P ⟨hP, hlP⟩⟩⟩
  obtain ⟨z, h0, hz⟩ := hI l n K T ι π 𝒢 _ 𝒟' Q J _ x' w hA2 hv' hw (SymplecticTransfer.principalCongruenceSubgroupGL_compact m)
  refine hPs n K (𝒟'.π x') w P (pw w m) (ψ w) (β w) hn0 hm'.conjSelfDual₂.1 o (hψ w hw).1 ⟨z, h0, fun g hg => ?_⟩
  rw [hz g ((near_iff w hm g).1 hg)]
  simp [ellAdicTransportedChar]
end
end TameTaylorWilesSystems
end
