import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.CuspFormStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.WeilCharacterTransfer
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.LFunctions.Asai.PoleTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TensorProductBaseCase
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicExtensionCharacter
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
section
open NumberField IsDedekindDomain Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
namespace TemperedGLSixSeven
open CuspFormSystem
theorem sd_pow (t : Multiset ℂ) (c : ℂ) (f : ℕ) (h : t.map (fun z => c * z⁻¹) = t) :
    (t.map (· ^ f)).map (fun z => c ^ f * z⁻¹) = t.map (· ^ f) := by
  conv_rhs => rw [← h]
  simp only [Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun z _ => ?_
  rw [mul_pow, inv_pow]
variable {k : Fld} [NumberField k]
theorem rk_le {A : Isob k} {σ : CF k} (m : σ ∈ A) : σ.rk ≤ AutomorphicTensorProduct.rank A :=
  Multiset.le_sum_of_mem (Multiset.mem_map_of_mem CF.rk m)
theorem eq_single {A : Isob k} {σ : CF k} (m : σ ∈ A) (r : AutomorphicTensorProduct.rank A = σ.rk) : A = {σ} := by
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem m
  have e : AutomorphicTensorProduct.rank (σ ::ₘ B) = σ.rk + AutomorphicTensorProduct.rank B := by simp [AutomorphicTensorProduct.rank]
  have z : AutomorphicTensorProduct.rank B = 0 := by omega
  rcases Multiset.empty_or_exists_mem B with h | ⟨ρ, hρ⟩
  · subst h; rfl
  · have := rk_le hρ
    have p : 0 < ρ.rk := ρ.2
    omega
theorem bd_tr {A : Sys} {i : A.P ≃ AutomorphicTensorProduct.Pl k} {a : A.C} {σ : CF k} 
    (hs : ∀ v, A.sa a v = satI {σ} (i v)) (b : Bd A.q (A.sa a) 0) : CyclicBaseChange.ExponentBoundAE {σ} 0 := by
  have e : ∀ᶠ w in cofinite, ∀ x ∈ A.sa a (i.symm w), ‖x‖ ≤ A.q (i.symm w) ^ (0 : ℝ) :=
    i.symm.injective.tendsto_cofinite.eventually b
  filter_upwards [e] with w h x m
  have := h x (by rw [hs, Equiv.apply_symm_apply]; exact m)
  simpa using this
theorem temperedAE_of_bound_zero (I : AutomorphicTensorProduct.In) {π : CF k} (u : π.f.Unitary) (b : CyclicBaseChange.ExponentBoundAE {π} 0) : CMBaseChange.IsTemperedAlmostEverywhere₃ {π} := by
  filter_upwards [b, loc_ev I π u, BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob π] with v hb hl hs
  refine ⟨spherical_singleton_iff₃.2 hs, fun α m => ?_⟩
  obtain ⟨-, h1, h2, -⟩ := hl
  have b1 : ∀ x ∈ satI {π} v, ‖x‖ ≤ 1 := fun x hx => by simpa using hb x hx
  have m' : α⁻¹ ∈ cj (satI {π} v) := by
    rw [h2]; exact Multiset.mem_map_of_mem _ m
  obtain ⟨β, hβ, e⟩ := Multiset.mem_map.1 m'
  have n : ‖α‖⁻¹ ≤ 1 := by
    rw [← norm_inv, ← e, Complex.norm_conj]; exact b1 β hβ
  have p : 0 < ‖α‖ := norm_pos_iff.2 (h1 α m).1
  exact le_antisymm (b1 α m) ((inv_le_one₀ p).1 n)
theorem bd6 [IsCMField k] (s : SysEx) (c : AbstractTemperednessRankSix) {σ : CF k} (u : σ.f.Unitary) (r : σ.rk ≤ 6) : CyclicBaseChange.ExponentBoundAE {σ} 0 := by
  obtain ⟨A, i, a, -, -, ra, ha, -⟩ := s k σ σ u u
  exact bd_tr ha (c A a (ra ▸ r))
theorem ev_sph (I : AutomorphicTensorProduct.In) (B : Isob k) : ∀ᶠ v in cofinite, SphI B v := by
  have : ∀ᶠ v in cofinite, ∀ ρ ∈ B.toFinset, (ρ.f.loc v).Sph :=
    (Filter.eventually_all_finset _).2 fun ρ _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob ρ
  exact this.mono fun v h ρ m => h ρ (Multiset.mem_toFinset.2 m)
theorem one_form (I : AutomorphicTensorProduct.In) {B : Isob k} {c : AutomorphicTensorProduct.Pl k → ℂ} (h : ∀ᶠ w in cofinite, satI B w = {c w}) :
    ∃ β : CF k, B = {β} ∧ β.rk = 1 := by
  have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨w, a, b⟩ := (h.and (ev_sph I B)).exists
  have r : AutomorphicTensorProduct.rank B = 1 := by
    rw [← AutomorphicTensorProduct.card_isobaricSatake_of_spherical I b, a]; rfl
  rcases Multiset.empty_or_exists_mem B with e | ⟨β, m⟩
  · subst e; simp [AutomorphicTensorProduct.rank] at r
  · have l := rk_le m
    have p : 0 < β.rk := β.2
    have e : β.rk = 1 := by omega
    exact ⟨β, eq_single m (r.trans e.symm), e⟩
end TemperedGLSixSeven
end CyclicBaseChange.RamanujanGL6
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.SymSquareTwistedExteriorOrders
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (ofUnitaryCusp)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open CyclicBaseChange.RamanujanGL6 CyclicBaseChange.RamanujanGL6.CuspFormSystem CyclicBaseChange.RamanujanGL6.TemperedGLSixSeven
theorem gt_of (I : AutomorphicTensorProduct.In) {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) (t : SolubleTowers.HasTensorProducts h) : GoodPlacesWithTensor (SolubleTowers.Gd h) where
  sph a := SolubleTowers.Tc.spherical_of_goodPlace h a
  loc a b P hP e := ⟨(a P hP e).1, b _ (SolubleTowers.Tc.inertia_le_and_spherical_of_und_eq h ((SolubleTowers.Tc.placeBelow_primePoint h P hP).trans e) a)⟩
  add a b P hP e := ⟨(a P hP e).1, SolubleTowers.Tc.sph_add.2 ⟨(a P hP e).2, (b P hP e).2⟩⟩
  ev X := SolubleTowers.Tc.eventually_goodPlace₂ I h X
  ten X Z uX uZ := (t X Z uX uZ).imp fun _ hB v a => hB v trivial a
theorem quad (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) (h : CyclicBaseChange.A.AsaiPoleEmbedding.TwistedAsaiOrdersAnyBase) (qe : SolubleTowers.SplitImaginaryQuadraticExists₂) (cmp : SolubleTowers.Cmp) (tw : SolubleTowers.TwF) (ac : SolubleTowers.CyclicInductionAndBaseChange)
    {L : Fld} [NumberField L] (ad : SolubleTowers.Adm L) (S : Finset (AutomorphicTensorProduct.Pl L)) :
    ∃ (η : Hecke L) (p : AutomorphicTensorProduct.Pl L), SymExtSquareOrders η ∧ UH η ∧ p ∉ S ∧ ¬ η.Unr p := by
  obtain ⟨E, _, s, σ, χ, -, C, -, H⟩ := qe L (S.image (und (rationals_le L)))
  obtain ⟨n, p, hp, hr⟩ := H L le_rfl
  obtain ⟨_, -⟩ := tw.2.2.2.2.2.2 L E
  obtain ⟨t, τ, -, C'⟩ := (cmp Q0 E 2 s σ χ C Nat.prime_two L (L ⊔ E : Fld) (rationals_le L) rfl).resolve_left n
  exact ⟨_, p, symExtSquareOrders_of_asai I F h C' (ac L _ 2 t τ _ C' Nat.prime_two ad).2.1, BaseChangeAndInduction.isUnitaryHeckeCharacter_of_cyclic_prime C' Nat.prime_two,
    fun m => hp (Finset.mem_image_of_mem _ m), hr⟩
theorem bd6 {k : Fld} [NumberField k] (s : UnitaryPairLiesInSystem k) (c : AbstractTemperednessRankSix) {σ : CF k} (u : σ.f.Unitary) (r : σ.rk ≤ 6) : CyclicBaseChange.ExponentBoundAE {σ} 0 := by
  obtain ⟨A, i, a, -, -, ra, ha, -⟩ := s σ σ u u
  exact bd_tr ha (c A a (ra ▸ r))
theorem bd7 {K : Fld} [NumberField K] (I : AutomorphicTensorProduct.In) (du : CyclicBaseChange.A.Dua) (s : UnitaryPairLiesInSystem K) (c7 : AbstractTemperednessRankSeven) {σ : CF K}
    (u : σ.f.Unitary) (r : σ.rk = 7) {B : Isob K} (uB : AutomorphicTensorProduct.Unit B) (c : AutomorphicTensorProduct.Pl K → ℂ)
    (hc : ∀ᶠ w in cofinite, satI B w = {c w} ∧ (satI {σ} w).map (fun z => c w * z⁻¹) = satI {σ} w) : CyclicBaseChange.ExponentBoundAE {σ} 0 := by
  obtain ⟨β, rfl, rβ⟩ := one_form I (hc.mono fun _ h => h.1)
  have ub : β.f.Unitary := uB β (Multiset.mem_singleton_self β)
  let bU : UC K := ⟨β.1, β.2, ub⟩
  let sU : UC K := ⟨σ.1, σ.2, u⟩
  obtain ⟨β', rb, eb, -⟩ := (du K).1 bU
  obtain ⟨ψ, uψ, eψ⟩ := (du K).2.2.2.1 β' (rb.trans rβ)
  obtain ⟨ω, -, eω, -⟩ := (du K).2.1 sU
  obtain ⟨ω1, -, e1⟩ := (du K).2.2.2.2 ω ψ uψ
  obtain ⟨ω2, -, e2⟩ := (du K).2.2.2.2 ω1 ψ uψ
  obtain ⟨ω3, -, e3⟩ := (du K).2.2.2.2 ω2 ψ uψ
  have X : ∀ᶠ w in cofinite, (satI {σ} w).map (fun z => c w * z⁻¹) = satI {σ} w ∧
      satI {ofUnitaryCusp ω3} w = {(satI {σ} w).prod / c w ^ 3} := by
    filter_upwards [hc, eψ, e1, e2, e3, BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob β, BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob σ] with w h p q1 q2 q3 sβ sσ
    obtain ⟨h1, h2⟩ := h
    refine ⟨h2, ?_⟩
    have x1 : ArtinSatoTate.sa bU w = {c w} := (satake_singleton₄ β w).symm.trans h1
    have x2 : ArtinSatoTate.sa sU w = satI {σ} w := (satake_singleton₄ σ w).symm
    have x3 : ArtinSatoTate.sa β' w = {(c w)⁻¹} := by
      rw [((eb w).2 sβ), x1]; rfl
    have x4 : CyclicBaseChange.A.cx ψ w = (c w)⁻¹ := by
      rw [x3] at p
      exact (Multiset.singleton_inj.1 p).symm
    have x5 : ArtinSatoTate.sa ω w = {(satI {σ} w).prod} := by
      rw [(eω w sσ).2, x2]
    have x6 : satI {ofUnitaryCusp ω3} w = ArtinSatoTate.sa ω3 w := satake_singleton₄ (ofUnitaryCusp ω3) w
    rw [x6, q3, q2, q1, x5, x4]
    simp only [Multiset.map_singleton]
    congr 1
    ring
  obtain ⟨A, i, a, b, hq, ra, ha, hb⟩ := s σ (ofUnitaryCusp ω3) u ω3.2.2
  refine bd_tr ha (c7 A a b (c ∘ i) (ra.trans r) ?_)
  filter_upwards [i.injective.tendsto_cofinite.eventually X] with v h
  rw [ha, hb]
  exact h
theorem down (I : AutomorphicTensorProduct.In) {K L : Fld} [NumberField K] [NumberField L] (h : K ≤ L) {A : Isob K} {A' : Isob L} (W : WBC h A A')
    (T : ∀ σ ∈ A', CMBaseChange.IsTemperedAlmostEverywhere₃ {σ}) : CMBaseChange.IsTemperedAlmostEverywhere₃ A := by
  have T' : ∀ᶠ w in cofinite, ∀ σ ∈ A'.toFinset, CMBaseChange.Tp {σ} w :=
    (Filter.eventually_all_finset _).2 fun σ m => T σ (Multiset.mem_toFinset.1 m)
  filter_upwards [TensorSquareSelfDual.eventually_forall_places_over h (T'.and W), ev_sph I A] with v a b
  refine ⟨b, fun α m => ?_⟩
  obtain ⟨w, hw⟩ := BaseChangeAndInduction.placesOver_nonempty h v
  obtain ⟨t, e⟩ := a w hw
  rw [BaseChangeAndInduction.mem_placesOver₆.1 hw] at e
  have m' : α ^ fd h w ∈ satI A' w := by rw [e]; exact Multiset.mem_map_of_mem _ m
  obtain ⟨σ, mσ, m2⟩ := Multiset.mem_bind.1 m'
  have := (t σ (Multiset.mem_toFinset.2 mσ)).2 _ (by rw [satake_singleton₄]; exact m2)
  rw [norm_pow] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (BaseChangeAndInduction.fd_pos h w).ne').1 this
def Up (K : Fld) [NumberField K] : Prop := ∃ (L : Fld) (_ : NumberField L) (h : K ≤ L), UnitaryPairLiesInSystem L ∧
  ∀ A : Isob K, AutomorphicTensorProduct.Unit A → ∃ A', AutomorphicTensorProduct.Unit A' ∧ AutomorphicTensorProduct.rank A' = AutomorphicTensorProduct.rank A ∧ WBC h A A'
theorem up (I : AutomorphicTensorProduct.In) (tw : SolubleTowers.TwF) (bc : SolubleTowers.BCt) (tp : SolubleTowers.TensorProductsOverTowers)
    (sy : ∀ (L : Fld) [NumberField L] (g : Isob L → AutomorphicTensorProduct.Pl L → Prop), SolubleTowers.Adm L → GoodPlacesWithTensor g → UnitaryPairLiesInSystem L)
    {K : Fld} [NumberField K] (ad : SolubleTowers.Adm K) : Up K := by
  obtain ⟨F, L, _, tr, h1, h2, st⟩ := id ad
  obtain ⟨n, t⟩ := tw.2.1 F L inferInstance st
  have : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := (tw.1 n F L t).2.1 inferInstance }
  have st' := (tw.2.2.2.1 F L K inferInstance h1 st).1
  rw [sup_eq_left.2 h2] at st'
  obtain ⟨m, t'⟩ := tw.2.1 K L inferInstance st'
  refine ⟨L, this, h2, sy L _ ⟨F, L, inferInstance, tr, h1.trans h2, le_rfl, st⟩
    (gt_of I (h1.trans h2) (tp n F L _ tr t)), fun A u => ?_⟩
  obtain ⟨A', r, a, b⟩ := bc m K L h2 ad t' A
  exact ⟨A', (a u).1, r, (SolubleTowers.Tc.eventually_placeBelow₂ h2 (ev_sph I A)).mono fun w s => (b w s).2⟩
theorem tempered_almost_everywhere (I : AutomorphicTensorProduct.In) (du : CyclicBaseChange.A.Dua) (c : AbstractTemperednessRankSix) (c7 : AbstractTemperednessRankSeven) {K : Fld} [NumberField K] (U : Up K) (π : UC K)
    (H : π.1.1 ≤ 6 ∨ (π.1.1 = 7 ∧ ∃ χ : UC K, χ.1.1 = 1 ∧ ∀ᶠ v in cofinite, ∃ c, satI {ofUnitaryCusp χ} v = {c} ∧
      (satI {ofUnitaryCusp π} v).map (fun z => c * z⁻¹) = satI {ofUnitaryCusp π} v)) : CMBaseChange.IsTemperedAlmostEverywhere₃ {ofUnitaryCusp π} := by
  obtain ⟨L, _, h, s, bc⟩ := U
  have un : ∀ x : UC K, AutomorphicTensorProduct.Unit {ofUnitaryCusp x} := fun x ρ hρ => by rw [Multiset.mem_singleton.1 hρ]; exact x.2.2
  obtain ⟨A', uA, rA, w⟩ := bc _ (un π)
  have rA' : AutomorphicTensorProduct.rank A' = π.1.1 := rA.trans (by simp [AutomorphicTensorProduct.rank]; rfl)
  refine down I h w fun σ m => temperedAE_of_bound_zero I (uA σ m) ?_
  have rl := rk_le m
  rcases Nat.lt_or_ge σ.rk 7 with l | l
  · exact bd6 s c (uA σ m) (by omega)
  obtain ⟨r7, χ, -, sd⟩ := H.resolve_left (by omega)
  have r : σ.rk = 7 := by omega
  have e : A' = {σ} := eq_single m (by omega)
  subst e
  obtain ⟨B, uB, -, wB⟩ := bc _ (un χ)
  refine bd7 I du s c7 (uA σ m) r uB (fun x => (satI {ofUnitaryCusp χ} (und h x)).sum ^ fd h x) ?_
  filter_upwards [wB, w, SolubleTowers.Tc.eventually_placeBelow₂ h sd] with x h1 h2 h3
  obtain ⟨d, e1, e2⟩ := h3
  rw [h1, h2, e1]
  refine ⟨by simp, ?_⟩
  simpa using sd_pow _ d (fd h x) e2
end CyclicBaseChange.SymSquareTwistedExteriorOrders
end
end
