import Gln.Functoriality.Statements.Statements.AdmissibleFields.TemperedInfinitePlace
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.MultisetPairingHall
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.FiniteExponents
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.PoleAtOne
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.WeightZero
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField.ComplexPlaceExponents
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open BaseChangeAndInduction.Ar (wOf)
open CyclicBaseChange (exI Inv Sym th)
open CyclicBaseChange.TemperedFromInfinitePlace (K H K_zero K_q K_q' H_eq)
variable {k : Fld} [NumberField k]
section
variable [IsTotallyComplex k]
theorem exists_sign_infiniteExponents_eq (φ : k →+* ℂ) : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
    ∀ σ : CF k, exI φ σ = (σ.f.parC (wOf φ)).map fun x => x.2.re + c * x.1 / 2 := by
  by_cases h : φ = (wOf φ).1.embedding
  · refine ⟨1, .inl rfl, fun σ => ?_⟩
    rw [exI, BaseChangeAndInduction.Ar.infChar_eq_pPart_param, BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ σ.f φ (wOf φ) rfl, if_pos h, pz, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp
  · refine ⟨-1, .inr rfl, fun σ => ?_⟩
    rw [exI, BaseChangeAndInduction.Ar.infChar_eq_pPart_param, BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ σ.f φ (wOf φ) rfl, if_neg h, BaseChangeAndInduction.Ar.pPart_negWeight, antiholomorphicExponents, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp [sub_eq_add_neg, neg_div]
theorem infiniteExponents_dual₂ (φ : k →+* ℂ) (ρ : CF k) : exI φ (cf ρ.f.dual ρ.2) = (exI φ ρ).map fun e => -e := by
  obtain ⟨c, -, E⟩ := exists_sign_infiniteExponents_eq φ
  rw [E, E, show (cf ρ.f.dual ρ.2).f.parC (wOf φ) = (ρ.f.parC (wOf φ)).map fun a => (-a.1, -a.2) from
    ((LocalCoefficients.locInf k _ ρ.f).2 (wOf φ)).2.1, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp, Complex.neg_re]
  push_cast
  ring
theorem re_complexParameter_eq_add_half_int₂ {φ : k →+* ℂ} {c : ℝ} (hc : c = 1 ∨ c = -1)
    (E : ∀ σ : CF k, exI φ σ = (σ.f.parC (wOf φ)).map fun x => x.2.re + c * x.1 / 2) (σ : CF k) (t : ℝ)
    (h : ∀ e ∈ exI φ σ, ∃ m : ℤ, e = t + m / 2) {x : ℤ × ℂ} (m : x ∈ σ.f.parC (wOf φ)) : ∃ j : ℤ, x.2.re = t + j / 2 := by
  obtain ⟨j, hj⟩ := h (x.2.re + c * x.1 / 2) (by
    rw [E]; exact Multiset.mem_map_of_mem (fun x : ℤ × ℂ => x.2.re + c * x.1 / 2) m)
  rcases hc with rfl | rfl
  · exact ⟨j - x.1, by push_cast; linarith⟩
  · exact ⟨j + x.1, by push_cast; linarith⟩
theorem pairI (hs : Sym) {φ : k →+* ℂ} (iv : Inv (exI (k := k) φ)) {σ : CF k} (hy : |yy σ| ≤ 1 / 4)
    (hU : ∀ x ∈ (U σ).f.parC (wOf φ), |x.2.re| ≤ 1 / 4)
    (h1 : ∀ e ∈ exI φ σ, ∃ m : ℤ, e = 0 + m / 2) (h2 : ∀ e ∈ exI φ (th σ), ∃ m : ℤ, e = 0 + m / 2) :
    H (wOf φ) σ + H (wOf φ) (th σ) ≤ (σ.rk : ℝ) / 4 ∧ (yy σ = 0 → H (wOf φ) σ + H (wOf φ) (th σ) = 0) := by
  obtain ⟨c, hc, E⟩ := exists_sign_infiniteExponents_eq φ
  obtain ⟨eU, eY⟩ := (hs k).1 σ
  have uU : (U σ).f.Unitary := unitaryNormalisation_unitary σ
  have e1 := H_eq (wOf φ) σ
  have e2 : H (wOf φ) (th σ) = K ((U σ).f.parC (wOf φ)) (-yy σ) := by rw [H_eq, eU, eY]
  have s1 : Multiset.card ((U σ).f.parC (wOf φ)) = σ.rk := CMBaseChange.ArchimedeanSeparation.card_complexParameter LocalCoefficients.locInf _ _
  have s2 : (((U σ).f.parC (wOf φ)).map fun x => x.2.re).sum = 0 := CMBaseChange.ArchimedeanSeparation.re_sum LocalCoefficients.locInf _ uU _
  have sm : ∀ x ∈ (U σ).f.parC (wOf φ), |x.2.re| < 1 / 2 := fun x m => lt_of_le_of_lt (hU x m) (by norm_num)
  have A : ∀ e ∈ exI φ (U σ), ∃ m : ℤ, e + yy σ = m / 2 := fun e me => by
    have : e + yy σ ∈ exI φ σ := by rw [iv.sh σ]; exact Multiset.mem_map_of_mem (· + yy σ) me
    obtain ⟨m, hm⟩ := h1 _ this
    exact ⟨m, by linarith⟩
  have B : ∀ e ∈ exI φ (U σ), ∃ m : ℤ, e - yy σ = m / 2 := fun e me => by
    have : e + yy (th σ) ∈ exI φ (th σ) := by
      rw [iv.sh (th σ), eU]; exact Multiset.mem_map_of_mem (· + yy (th σ)) me
    obtain ⟨m, hm⟩ := h2 _ this
    exact ⟨m, by rw [eY] at hm; linarith⟩
  obtain ⟨e0, m0⟩ := Multiset.exists_mem_of_ne_zero (iv.ne (U σ))
  obtain ⟨a, ha⟩ := A e0 m0
  obtain ⟨b, hb⟩ := B e0 m0
  have y4 : yy σ = ((a - b : ℤ) : ℝ) / 4 := by push_cast; linarith
  have r0 : (0 : ℝ) ≤ (σ.rk : ℝ) := Nat.cast_nonneg _
  rw [abs_le, y4] at hy
  have c1 : ((a - b : ℤ) : ℝ) < 2 := by linarith [hy.2]
  have c2 : (-2 : ℝ) < ((a - b : ℤ) : ℝ) := by linarith [hy.1]
  have c1' : a - b < 2 := by exact_mod_cast c1
  have c2' : -2 < a - b := by exact_mod_cast c2
  have cs : a - b = 0 ∨ a - b = 1 ∨ a - b = -1 := by omega
  rcases cs with cs | cs | cs
  · have y0 : yy σ = 0 := by rw [y4, cs]; simp
    have Z : ∀ x ∈ (U σ).f.parC (wOf φ), x.2.re = 0 := fun x m => CyclicBaseChange.ShiftZeroMember.z_of (re_complexParameter_eq_add_half_int₂ hc E (U σ) 0 (fun e me => by
      obtain ⟨j, hj⟩ := A e me
      exact ⟨j, by rw [y0] at hj; linarith⟩) m) (sm x m)
    have f1 : H (wOf φ) σ = 0 := by rw [e1, y0]; exact K_zero Z
    have f2 : H (wOf φ) (th σ) = 0 := by rw [e2, y0, neg_zero]; exact K_zero Z
    exact ⟨by rw [f1, f2]; linarith, fun _ => by rw [f1, f2, add_zero]⟩
  · have y0 : yy σ = 1 / 4 := by rw [y4, cs]; norm_num
    have Q : ∀ x ∈ (U σ).f.parC (wOf φ), x.2.re = 1 / 4 ∨ x.2.re = -1 / 4 := fun x m => CyclicBaseChange.ShiftZeroMember.q_of (re_complexParameter_eq_add_half_int₂ hc E (U σ) (1 / 4) (fun e me => by
      obtain ⟨j, hj⟩ := A e me
      exact ⟨j - 1, by rw [y0] at hj; push_cast; linarith⟩) m) (sm x m)
    have f1 : H (wOf φ) σ = 0 := by rw [e1, y0]; exact K_q' Q
    have f2 : H (wOf φ) (th σ) = (σ.rk : ℝ) / 4 := by rw [e2, y0, K_q Q, s1, s2, sub_zero]
    exact ⟨by rw [f1, f2, zero_add], fun e => by rw [y0] at e; norm_num at e⟩
  · have y0 : yy σ = -(1 / 4) := by rw [y4, cs]; norm_num
    have Q : ∀ x ∈ (U σ).f.parC (wOf φ), x.2.re = 1 / 4 ∨ x.2.re = -1 / 4 := fun x m => CyclicBaseChange.ShiftZeroMember.q_of (re_complexParameter_eq_add_half_int₂ hc E (U σ) (1 / 4) (fun e me => by
      obtain ⟨j, hj⟩ := A e me
      exact ⟨j, by rw [y0] at hj; linarith⟩) m) (sm x m)
    have f1 : H (wOf φ) σ = (σ.rk : ℝ) / 4 := by rw [e1, y0, K_q Q, s1, s2, sub_zero]
    have f2 : H (wOf φ) (th σ) = 0 := by rw [e2, y0, neg_neg]; exact K_q' Q
    exact ⟨by rw [f1, f2, add_zero], fun e => by rw [y0] at e; norm_num at e⟩
end

end AdmissibleField.ComplexPlaceExponents
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.ComplexPlaceExponents
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U xu unitaryNormalisation_unitary f_eq)
open CyclicBaseChange (exI th Bd ExponentBoundAE)
open CyclicBaseChange.SymSquareTwistedExteriorOrders (GoodPlacesWithTensor)
open CyclicBaseChange.FiniteExponentBound (u1 satake_singleton_eq_local₂ y_cases)
theorem tempered_ae_of_half_integral_exponents (Hk : Prerequisites₂) (d : In.LargestExponentGoodPlaces₂) (p : In.ClassPowersGoodPlaces) (i : In.ArchimedeanExponentInvariant) (n : In.NotAllExponentsQuarter)
    {k : Fld} [NumberField k] [IsTotallyComplex k] (ad : SolubleTowers.Adm k) {g : Isob k → AutomorphicTensorProduct.Pl k → Prop} (t : GoodPlacesWithTensor g)
    {π : CF k} (uπ : π.f.Unitary) (φ : k →+* ℂ)
    (hv : ∀ e ∈ exI φ π, ∃ m : ℤ, 2 * e = m) : CMBaseChange.IsTemperedAlmostEverywhere₃ {π} := by
  obtain ⟨E, T⟩ := Hk.sym k
  have iv := i k φ
  obtain ⟨δ, d0, d1, top⟩ := d k g t {π} (u1 uπ) (by simp)
  have bd : ExponentBoundAE {π} δ := (t.ev {π}).mono fun w gw => (top w gw).1
  have bb : ∀ w, g {π} w → Bd {π} w 0 := by
    refine p k g t (fun ρ => ρ.f.Unitary ∧ ∀ e ∈ exI φ ρ, ∃ m : ℤ, 2 * e = m) 0 π le_rfl (fun ρ h => h.1) ⟨uπ, hv⟩ ?_
    intro ρ B cρ W σ m
    have key : ∀ σ' ∈ B, ∀ e ∈ exI φ σ', ∃ M : ℤ, 2 * e = M := by
      intro σ' m' e he
      obtain ⟨a, ha, b, hb, j, rfl⟩ := iv.ten π ρ B uπ cρ.1 W σ' m' e he
      obtain ⟨A, hA⟩ := hv a ha
      obtain ⟨C, hC⟩ := cρ.2 b hb
      exact ⟨A + C + 2 * j, by push_cast; linarith⟩
    have mt : th σ ∈ B := by
      rw [← T {π} {ρ} B (u1 uπ) (u1 cρ.1) W]
      exact Multiset.mem_map_of_mem _ m
    have s1 := iv.sh σ
    have s2 := iv.sh (th σ)
    rw [(E σ).1, (E σ).2] at s2
    have k1 : ∀ e ∈ exI φ (U σ), ∃ M : ℤ, 2 * (e + yy σ) = M := fun e he =>
      key σ m _ (by rw [s1]; exact Multiset.mem_map_of_mem (· + yy σ) he)
    have k2 : ∀ e ∈ exI φ (U σ), ∃ M : ℤ, 2 * (e + -yy σ) = M := fun e he =>
      key (th σ) mt _ (by rw [s2]; exact Multiset.mem_map_of_mem (· + -yy σ) he)
    have hy : |yy σ| ≤ δ := Hk.sh k {π} {ρ} B δ (u1 uπ) (u1 cρ.1) W d0 bd σ m
    obtain ⟨e₀, he₀⟩ := Multiset.exists_mem_of_ne_zero (iv.ne (U σ))
    obtain ⟨A, hA⟩ := k1 e₀ he₀
    obtain ⟨C, hC⟩ := k2 e₀ he₀
    have y4 : 4 * yy σ = ((A - C : ℤ) : ℝ) := by push_cast; linarith
    rcases y_cases (hy.trans_lt d1) y4 with y0 | y1 | y1
    · refine ⟨⟨unitaryNormalisation_unitary σ, fun e he => ?_⟩, by simp [y0]⟩
      obtain ⟨M, hM⟩ := k1 e he
      exact ⟨M, by rw [← hM, y0, add_zero]⟩
    · exfalso
      refine n k ad inferInstance (U σ) φ (unitaryNormalisation_unitary σ) fun e he => ?_
      obtain ⟨M, hM⟩ := k1 e he
      refine ⟨M - 1, ?_⟩
      rw [y1] at hM
      push_cast
      linarith
    · exfalso
      refine n k ad inferInstance (U σ) φ (unitaryNormalisation_unitary σ) fun e he => ?_
      obtain ⟨M, hM⟩ := k1 e he
      refine ⟨M, ?_⟩
      rw [y1] at hM
      linarith
  filter_upwards [t.ev {π}] with w gw
  have sw := t.sph gw
  refine ⟨sw, fun α m => ?_⟩
  have b1 := bb w gw
  rw [satake_singleton_eq_local₂] at m
  have hw : (π.f.loc w).Sph := sw _ (Multiset.mem_singleton_self _)
  have le1 : ∀ β ∈ sat (π.f.loc w), ‖β‖ ≤ 1 := fun β hβ => by
    have := b1 β (by rw [satake_singleton_eq_local₂]; exact hβ)
    simpa using this
  have mi : α⁻¹ ∈ (sat (π.f.loc w)).map (starRingEnd ℂ) := by
    rw [BaseChangeAndInduction.UnitarityOfLifts.sat_conj Hk.I.exp π.f π.2 uπ w hw]
    exact Multiset.mem_map_of_mem (·⁻¹) m
  obtain ⟨β, hβ, e⟩ := Multiset.mem_map.1 mi
  have n1 : ‖α‖⁻¹ ≤ 1 := by
    rw [← norm_inv, ← e, RCLike.norm_conj]
    exact le1 β hβ
  have ne : α ≠ 0 := CMBaseChange.sat_ne Hk.I π hw m
  exact le_antisymm (le1 α m) ((inv_le_one₀ (norm_pos_iff.2 ne)).1 n1)
end AdmissibleField.ComplexPlaceExponents
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary)
open BaseChangeAndInduction.Ar (wOf)
open TotallyRealFunctoriality (ofUnitaryCusp)
open CyclicBaseChange (exI th Cong ExponentBoundAE)
open CyclicBaseChange.TemperedFromInfinitePlace (sum_H sum_th cnt_pairs K_q)
open ComplexPlaceExponents (exists_sign_infiniteExponents_eq infiniteExponents_dual₂ re_complexParameter_eq_add_half_int₂ pairI)
set_option maxHeartbeats 1000000 in
theorem notAllExponentsQuarter_of_dominance (H : Prerequisites₂) (t : In.WeakTensorProductsExist) (c : In.CongruenceClassTemperedness) (G : In.HasGoodPlaces₂) (i : In.ArchimedeanExponentInvariant) (ti : In.ComplexExponentBound) (di : In.ArchimedeanDominanceAdmissible) : In.NotAllExponentsQuarter := by
  intro k _ ad tc ρ φ uρ ty
  let ρ' : CF k := cf ρ.f.dual ρ.2
  have ud : ρ'.f.Unitary := uρ.dual
  have vρ : AutomorphicTensorProduct.Unit {ρ} := fun π e => Multiset.mem_singleton.1 e ▸ uρ
  have vρ' : AutomorphicTensorProduct.Unit {ρ'} := fun π e => Multiset.mem_singleton.1 e ▸ ud
  obtain ⟨B, rB, W⟩ := t k ad {ρ} {ρ'} vρ vρ'
  obtain ⟨g, tg⟩ := G k ad
  have iv := i k φ
  obtain ⟨cc, hc, E⟩ := exists_sign_infiniteExponents_eq φ
  have tyd : ∀ e ∈ exI φ ρ', ∃ m : ℤ, e = 1 / 4 + m / 2 := fun e me => by
    rw [show exI φ ρ' = _ from infiniteExponents_dual₂ φ ρ] at me
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 me
    obtain ⟨j, rfl⟩ := ty a ha
    exact ⟨-j - 1, by push_cast; ring⟩
  have cong : ∀ {σ : CF k}, (∀ e ∈ exI φ σ, ∃ m : ℤ, e = 1 / 4 + m / 2) → Cong (1 / 2) (exI φ σ) := fun h a ma b mb => by
    obtain ⟨m1, rfl⟩ := h a ma
    obtain ⟨m2, rfl⟩ := h b mb
    exact ⟨m1 - m2, by push_cast; ring⟩
  have bd : ExponentBoundAE {ρ} (1 / 4) := (c k g tg _ iv ρ uρ).2 (cong ty)
  have bd' : ExponentBoundAE {ρ'} (1 / 4) := (c k g tg _ iv ρ' ud).2 (cong tyd)
  have sh := H.sh k {ρ} {ρ'} B (1 / 4) vρ vρ' W (by norm_num) bd
  have hB : ∀ σ ∈ B, ∀ e ∈ exI φ σ, ∃ m : ℤ, e = 0 + m / 2 := fun σ m e me => by
    obtain ⟨a, ha, c, hc, j, rfl⟩ := iv.ten ρ ρ' B uρ ud W σ m e me
    obtain ⟨m1, rfl⟩ := ty a ha
    obtain ⟨m2, rfl⟩ := tyd c hc
    exact ⟨m1 + m2 + 1 + 2 * j, by push_cast; ring⟩
  have sy := (H.sym k).2 {ρ} {ρ'} B vρ vρ' W
  have thm : ∀ σ ∈ B, th σ ∈ B := fun σ m => by
    rw [← sy]; exact Multiset.mem_map_of_mem _ m
  have bdU : ∀ σ ∈ B, ExponentBoundAE {U σ} (1 / 4) := fun σ m => by
    refine (c k g tg _ iv (U σ) (unitaryNormalisation_unitary σ)).2 fun a ma b mb => ?_
    have ea : a + yy σ ∈ exI φ σ := by rw [iv.sh σ]; exact Multiset.mem_map_of_mem (· + yy σ) ma
    have eb : b + yy σ ∈ exI φ σ := by rw [iv.sh σ]; exact Multiset.mem_map_of_mem (· + yy σ) mb
    obtain ⟨m1, h1⟩ := hB σ m _ ea
    obtain ⟨m2, h2⟩ := hB σ m _ eb
    exact ⟨m1 - m2, by push_cast; linarith⟩
  have tU : ∀ σ ∈ B, ∀ w, ∀ x ∈ (U σ).f.parC w, |x.2.re| ≤ 1 / 4 := fun σ m w =>
    ti k ad (U σ) (1 / 4) (unitaryNormalisation_unitary σ) (bdU σ m) w
  have P : ∀ σ ∈ B, CyclicBaseChange.TemperedFromInfinitePlace.H (wOf φ) σ + CyclicBaseChange.TemperedFromInfinitePlace.H (wOf φ) (th σ) ≤ (σ.rk : ℝ) / 4 ∧
      (yy σ = 0 → CyclicBaseChange.TemperedFromInfinitePlace.H (wOf φ) σ + CyclicBaseChange.TemperedFromInfinitePlace.H (wOf φ) (th σ) = 0) :=
    fun σ m => pairI H.sym iv (sh σ m) (tU σ m _) (hB σ m) (hB _ (thm σ m))
  obtain ⟨σ₀, m₀, y₀⟩ := CyclicBaseChange.ShiftZeroMember.pole_zero H.I ρ uρ W
  have lt : (B.map fun σ => CyclicBaseChange.TemperedFromInfinitePlace.H (wOf φ) σ + CyclicBaseChange.TemperedFromInfinitePlace.H (wOf φ) (th σ)).sum < (B.map fun σ => (σ.rk : ℝ) / 4).sum := by
    refine Multiset.sum_lt_sum (fun σ m => (P σ m).1) ⟨σ₀, m₀, ?_⟩
    rw [(P σ₀ m₀).2 y₀]
    have : (0 : ℝ) < (σ₀.rk : ℝ) := by exact_mod_cast σ₀.2
    linarith
  rw [Multiset.sum_map_add, ← sum_th sy, CyclicBaseChange.ShiftZeroMember.sum_rk, rB] at lt
  have rr : rank ({ρ} : Isob k) = ρ.rk := by simp [rank]
  have rr' : rank ({ρ'} : Isob k) = ρ.rk := by simp [rank, ρ']
  rw [rr, rr', sum_H] at lt
  have A1 : ∀ w, (∀ x ∈ ρ.f.parC w, |x.2.re| ≤ 1 / 4) ∧ ∀ y ∈ ρ'.f.parC w, |y.2.re| ≤ 1 / 4 := fun w =>
    ⟨ti k ad ρ _ uρ bd w, ti k ad ρ' _ ud bd' w⟩
  have cp := cnt_pairs (ρ.f.parC (wOf φ)) (ρ'.f.parC (wOf φ)) (TotallyRealFunctoriality.coI B (wOf φ)) fun c' hc' =>
    di k ad tc ρ ρ' B (wOf φ) c' uρ ud W bd bd' hc'
  have QX : ∀ x ∈ ρ.f.parC (wOf φ), x.2.re = 1 / 4 ∨ x.2.re = -1 / 4 := fun x m =>
    CyclicBaseChange.ShiftZeroMember.q_of (re_complexParameter_eq_add_half_int₂ hc E ρ (1 / 4) ty m) (lt_of_le_of_lt ((A1 _).1 x m) (by norm_num))
  have QY : ∀ x ∈ ρ'.f.parC (wOf φ), x.2.re = 1 / 4 ∨ x.2.re = -1 / 4 := fun x m =>
    CyclicBaseChange.ShiftZeroMember.q_of (re_complexParameter_eq_add_half_int₂ hc E ρ' (1 / 4) tyd m) (lt_of_le_of_lt ((A1 _).2 x m) (by norm_num))
  have kX := K_q QX
  have kY := K_q QY
  have cY : Multiset.card (ρ'.f.parC (wOf φ)) = ρ.rk := CMBaseChange.ArchimedeanSeparation.card_complexParameter LocalCoefficients.locInf ρ'.f (wOf φ)
  rw [CMBaseChange.ArchimedeanSeparation.card_complexParameter LocalCoefficients.locInf ρ.f (wOf φ), CMBaseChange.ArchimedeanSeparation.re_sum LocalCoefficients.locInf ρ.f uρ (wOf φ), sub_zero] at kX
  rw [cY, CMBaseChange.ArchimedeanSeparation.re_sum LocalCoefficients.locInf ρ'.f ud (wOf φ), sub_zero] at kY
  rw [CyclicBaseChange.TemperedFromInfinitePlace.K] at kX kY
  have cp' : (((ρ.f.parC (wOf φ)).countP (fun x => x.2.re + -(1 / 4) = -1 / 2) : ℝ)) *
      ((ρ'.f.parC (wOf φ)).countP (fun x => x.2.re + -(1 / 4) = -1 / 2) : ℝ) ≤
      ((TotallyRealFunctoriality.coI B (wOf φ)).countP (fun x => x.2.re = -1 / 2) : ℝ) := by exact_mod_cast cp
  have a1 : ((ρ.f.parC (wOf φ)).countP (fun x => x.2.re + -(1 / 4) = -1 / 2) : ℝ) = (ρ.rk : ℝ) / 2 := by linarith
  have a2 : ((ρ'.f.parC (wOf φ)).countP (fun x => x.2.re + -(1 / 4) = -1 / 2) : ℝ) = (ρ.rk : ℝ) / 2 := by linarith
  rw [a1, a2] at cp'
  push_cast at lt
  linarith
theorem onePlace_archimedean_exponent_statement (H : Prerequisites₂) (d : In.LargestExponentGoodPlaces₂) (p : In.ClassPowersGoodPlaces) (G : In.HasGoodPlaces₂) (i : In.ArchimedeanExponentInvariant) (n : In.NotAllExponentsQuarter) : In.TemperedOfHalfIntegralExponents :=
  fun K _ ad π ⟨τ, hτ⟩ => by
  obtain ⟨L, _, _, h, adL, sc⟩ := FinitePlaceExponents.exists_totallyComplex_admissible_extension H ad
  have u1 : AutomorphicTensorProduct.Unit ({ofUnitaryCusp π} : Isob K) := CyclicBaseChange.InfiniteExponentShift.one_unit π.2.2
  obtain ⟨A', uA, -, eI, b⟩ := (H.ew K L h ad sc).2.2 _ u1
  have W : WBC h {ofUnitaryCusp π} A' := (SolubleTowers.Tc.eventually_placeBelow₂ h (CyclicBaseChange.RamanujanGL6.TemperedGLSixSeven.ev_sph H.I _)).mono fun w s => (b w s).2
  obtain ⟨φ', e⟩ := BaseChangeAndInduction.InductionLocalClassLemmas.ext_emb h τ
  have sub : ∀ σ ∈ A', ∀ a ∈ exI φ' σ, a ∈ exI τ (ofUnitaryCusp π) := fun σ hσ a ha => by
    have E := eI φ'
    rw [e] at E
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 ha
    have m : p ∈ BaseChangeAndInduction.isobaricInfinitesimalCharacter A' φ' := Multiset.mem_bind.2 ⟨σ, hσ, hp⟩
    rw [E] at m
    have m' : p ∈ (ofUnitaryCusp π).f.inf τ := by simpa [BaseChangeAndInduction.isobaricInfinitesimalCharacter] using m
    exact Multiset.mem_map_of_mem _ m'
  obtain ⟨g, t⟩ := G L adL
  exact H.t4A K ad π (FinitePlaceExponents.down H.I h W fun σ m =>
    ComplexPlaceExponents.tempered_ae_of_half_integral_exponents H d p i n adL t (uA σ m) φ' fun e he => hτ e (sub σ m e he))
end AdmissibleField
end
end
