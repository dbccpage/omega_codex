import Gln.Functoriality.AdmissibleClasses.ExactLayer.RamanujanSymmetricPowers
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
open NumberField Filter
open scoped Classical
open AdmissibleField
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary)
open CyclicBaseChange (HasQuarterExponents Inv Bd ExponentBoundAE th exF exC)
open CyclicBaseChange.SymSquareTwistedExteriorOrders (GoodPlacesWithTensor)
open CyclicBaseChange.ShiftZeroMember (pair pole_zero posPart_segments_eq_sum sum_th sum_rk)
open CyclicBaseChange.FiniteExponentBound (u1 two_mul_exF_int_of_tempered y_cases satake_singleton_eq_local₂)
open TotallyRealFunctoriality (ofUnitaryCusp)
open AdmissibleField.In
open AdmissibleField.TemperedOfFinitePlace
namespace AdmissibleClasses.P.ExactLifts₂
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
set_option maxHeartbeats 1000000 in
theorem noTypeOneAtFinitePlace_holds₂ (H : _root_.AdmissibleField.Prerequisites₂) (dom : DominanceOverAdmissible) (hd : HgD) (tn : WeakTensorProductsExist₂) (del : In.LargestExponentGoodPlaces₂) (hG : HasGoodPlaces₃) (f : FiniteExponentInvariantAdmissible) : In.NoTypeOneAtFinitePlace := by
  intro k _ ad ρ v uρ ty
  have I := H.I
  let ρ' : CF k := cf ρ.f.dual ρ.2
  have ud : ρ'.f.Unitary := uρ.dual
  have vρ : AutomorphicTensorProduct.Unit {ρ} := u1 uρ
  have vρ' : AutomorphicTensorProduct.Unit {ρ'} := u1 ud
  obtain ⟨B, rB, W⟩ := tn k ad {ρ} {ρ'} vρ vρ'
  obtain ⟨g, tg⟩ := hG k ad
  obtain ⟨δ, δ0, δ1, hδ⟩ := del k g tg {ρ} vρ (Multiset.singleton_ne_zero _)
  have bd : ExponentBoundAE {ρ} δ := (tg.ev {ρ}).mono fun u a => (hδ u a).1
  have sh := H.sh k {ρ} {ρ'} B δ vρ vρ' W δ0 bd
  have iv := f k ad v
  have x := H.exponentDictionary₂
  have hs := H.sym
  have cuS : ∀ c ∈ supp (localComponentClass ρ.f v), Cu c := fun c m => (AutomorphicTensorProduct.mem_sup I (A := {ρ}) (by rw [AutomorphicTensorProduct.support_singleton_eq_local_support]; exact m)).1
  have tyd : HasQuarterExponents v ρ' := fun e me => by
    obtain ⟨c, mc, rfl⟩ := ((x k ρ' v ud).1 e).1 me
    obtain ⟨-, -, -, d, -, hd', -⟩ := I.glob k _ ρ.f v ρ.2
    rw [show localComponentClass ρ'.f v = mirrorClass (localComponentClass ρ.f v) from hd', support_classDual (d.symm ▸ ρ.2)] at mc
    obtain ⟨c', hb, rfl⟩ := Multiset.mem_map.1 mc
    obtain ⟨j, hj⟩ := ty _ (((x k ρ v uρ).1 _).2 ⟨c', hb, rfl⟩)
    rw [nx_thc_eq_neg (cuS c' hb)]
    exact ⟨-j - 1, by push_cast; linarith⟩
  have hB : ∀ σ ∈ B, ∀ e ∈ exF v σ, ∃ m : ℤ, e = 0 + m / 2 := fun σ m e me => by
    obtain ⟨a, ha, c, hc, j, rfl⟩ := iv.ten ρ ρ' B uρ ud W σ m e me
    obtain ⟨m1, rfl⟩ := ty a ha
    obtain ⟨m2, rfl⟩ := tyd c hc
    exact ⟨m1 + m2 + 1 + 2 * j, by push_cast; ring⟩
  have sy := (hs k).2 {ρ} {ρ'} B vρ vρ' W
  have thm : ∀ σ ∈ B, th σ ∈ B := fun σ m => by
    rw [← sy]; exact Multiset.mem_map_of_mem _ m
  have P : ∀ σ ∈ B, CyclicBaseChange.ShiftZeroMember.H v σ + CyclicBaseChange.ShiftZeroMember.H v (th σ) ≤ (σ.rk : ℝ) / 4 ∧ (yy σ = 0 → CyclicBaseChange.ShiftZeroMember.H v σ + CyclicBaseChange.ShiftZeroMember.H v (th σ) = 0) := fun σ m =>
    pair I hs x iv (lt_of_le_of_lt (sh σ m) δ1) (hB σ m) (hB _ (thm σ m))
  obtain ⟨σ₀, m₀, y₀⟩ := pole_zero I ρ uρ W
  have lt : (B.map fun σ => CyclicBaseChange.ShiftZeroMember.H v σ + CyclicBaseChange.ShiftZeroMember.H v (th σ)).sum < (B.map fun σ => (σ.rk : ℝ) / 4).sum := by
    refine Multiset.sum_lt_sum (fun σ m => (P σ m).1) ⟨σ₀, m₀, ?_⟩
    rw [(P σ₀ m₀).2 y₀]
    have : (0 : ℝ) < (σ₀.rk : ℝ) := by exact_mod_cast σ₀.2
    linarith
  rw [Multiset.sum_map_add, ← sum_th sy, sum_rk, rB] at lt
  have maj := dom k ad {ρ} {ρ'} B v vρ vρ' W 0
  rw [← (hd k B B v 0).1, posPart_segments_eq_sum] at maj
  obtain ⟨q1, r1⟩ := cen_q I x hd uρ v ty
  obtain ⟨q2, r2⟩ := cen_q I x hd ud v tyd
  rw [hgP_tensor_of_exponent_quarter q1 q2, r1, r2] at maj
  have rr : rank ({ρ} : Isob k) = ρ.rk := by simp [rank]
  have rr' : rank ({ρ'} : Isob k) = ρ.rk := by simp [rank, ρ']
  rw [rr, rr'] at lt
  have e : 2 * ((ρ.rk : ℝ) / 4) * ((ρ'.rk : ℝ) / 4) = ((ρ.rk * ρ.rk : ℕ) : ℝ) / 8 := by
    show 2 * ((ρ.rk : ℝ) / 4) * ((ρ.rk : ℝ) / 4) = _
    push_cast; ring
  rw [e] at maj
  have r0 : (0 : ℝ) ≤ ((ρ.rk * ρ.rk : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith
theorem temperedOfOneFinitePlace_holds₂ (H : _root_.AdmissibleField.Prerequisites₂) (del : In.LargestExponentGoodPlaces₂) (p : ClassPowersGoodPlaces) (hG : HasGoodPlaces₃) (f : FiniteExponentInvariantAdmissible) (n : In.NoTypeOneAtFinitePlace) : In.TemperedOfOneFinitePlace := by
  intro k _ ad π ⟨v, hv⟩
  have I := H.I
  obtain ⟨E, T⟩ := H.sym k
  have iv := f k ad v
  have uπ : (ofUnitaryCusp π).f.Unitary := π.2.2
  obtain ⟨g, tg⟩ := hG k ad
  have gc := tg.ev {ofUnitaryCusp π}
  obtain ⟨δ, d0, d1, top⟩ := del k g tg {ofUnitaryCusp π} (u1 uπ) (by simp)
  have bd : ExponentBoundAE {ofUnitaryCusp π} δ := gc.mono fun w a => (top w a).1
  have b : ∀ w, g {ofUnitaryCusp π} w → Bd {ofUnitaryCusp π} w 0 := by
    refine p k g tg (fun ρ => ρ.f.Unitary ∧ ∀ e ∈ exF v ρ, ∃ m : ℤ, 2 * e = m) 0 (ofUnitaryCusp π) le_rfl (fun ρ h => h.1)
      ⟨uπ, two_mul_exF_int_of_tempered π v hv⟩ ?_
    intro ρ B cρ W σ m
    have key : ∀ σ' ∈ B, ∀ e ∈ exF v σ', ∃ M : ℤ, 2 * e = M := by
      intro σ' m' e he
      obtain ⟨a, ha, b, hb, j, rfl⟩ := iv.ten (ofUnitaryCusp π) ρ B uπ cρ.1 W σ' m' e he
      obtain ⟨A, hA⟩ := two_mul_exF_int_of_tempered π v hv a ha
      obtain ⟨C, hC⟩ := cρ.2 b hb
      exact ⟨A + C + 2 * j, by push_cast; linarith⟩
    have mt : th σ ∈ B := by
      rw [← T {ofUnitaryCusp π} {ρ} B (u1 uπ) (u1 cρ.1) W]
      exact Multiset.mem_map_of_mem _ m
    have s1 := iv.sh σ
    have s2 := iv.sh (th σ)
    rw [(E σ).1, (E σ).2] at s2
    have k1 : ∀ e ∈ exF v (U σ), ∃ M : ℤ, 2 * (e + yy σ) = M := fun e he =>
      key σ m _ (by rw [s1]; exact Multiset.mem_map_of_mem (· + yy σ) he)
    have k2 : ∀ e ∈ exF v (U σ), ∃ M : ℤ, 2 * (e + -yy σ) = M := fun e he =>
      key (th σ) mt _ (by rw [s2]; exact Multiset.mem_map_of_mem (· + -yy σ) he)
    have hy : |yy σ| ≤ δ := H.sh k {ofUnitaryCusp π} {ρ} B δ (u1 uπ) (u1 cρ.1) W d0 bd σ m
    obtain ⟨e₀, he₀⟩ := Multiset.exists_mem_of_ne_zero (iv.ne (U σ))
    obtain ⟨A, hA⟩ := k1 e₀ he₀
    obtain ⟨C, hC⟩ := k2 e₀ he₀
    have y4 : 4 * yy σ = ((A - C : ℤ) : ℝ) := by push_cast; linarith
    rcases y_cases (hy.trans_lt d1) y4 with y0 | y1 | y1
    · refine ⟨⟨unitaryNormalisation_unitary σ, fun e he => ?_⟩, by simp [y0]⟩
      obtain ⟨M, hM⟩ := k1 e he
      exact ⟨M, by rw [← hM, y0, add_zero]⟩
    · exfalso
      refine n k ad (U σ) v (unitaryNormalisation_unitary σ) fun e he => ?_
      obtain ⟨M, hM⟩ := k1 e he
      refine ⟨M - 1, ?_⟩
      rw [y1] at hM
      push_cast
      linarith
    · exfalso
      refine n k ad (U σ) v (unitaryNormalisation_unitary σ) fun e he => ?_
      obtain ⟨M, hM⟩ := k1 e he
      refine ⟨M, ?_⟩
      rw [y1] at hM
      linarith
  refine ft4 k ad π ?_
  filter_upwards [gc] with w a
  have gs := tg.sph a
  refine ⟨gs, fun α m => ?_⟩
  have b1 := b w a
  rw [satake_singleton_eq_local₂] at m
  have hw : ((ofUnitaryCusp π).f.loc w).Sph := gs _ (Multiset.mem_singleton_self _)
  have le1 : ∀ β ∈ sat ((ofUnitaryCusp π).f.loc w), ‖β‖ ≤ 1 := fun β hβ => by
    have := b1 β (by rw [satake_singleton_eq_local₂]; exact hβ)
    simpa using this
  have mi : α⁻¹ ∈ (sat ((ofUnitaryCusp π).f.loc w)).map (starRingEnd ℂ) := by
    rw [BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp (ofUnitaryCusp π).f (ofUnitaryCusp π).2 uπ w hw]
    exact Multiset.mem_map_of_mem (·⁻¹) m
  obtain ⟨β, hβ, e⟩ := Multiset.mem_map.1 mi
  have n1 : ‖α‖⁻¹ ≤ 1 := by
    rw [← norm_inv, ← e, RCLike.norm_conj]
    exact le1 β hβ
  have ne : α ≠ 0 := BaseChangeAndInduction.UnitarityOfLifts.sat_ne I.glob I.exp (ofUnitaryCusp π).f (ofUnitaryCusp π).2 uπ w hw α m
  exact le_antisymm (le1 α m) ((inv_le_one₀ (norm_pos_iff.2 ne)).1 n1)
end AdmissibleClasses.P.ExactLifts₂
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
open AdmissibleField AdmissibleField.ComplexPlaceExponents
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U xu unitaryNormalisation_unitary f_eq)
open CyclicBaseChange (exI th Bd ExponentBoundAE)
open CyclicBaseChange.SymSquareTwistedExteriorOrders (GoodPlacesWithTensor)
open CyclicBaseChange.FiniteExponentBound (u1 satake_singleton_eq_local₂ y_cases)
namespace AdmissibleClasses.P.ExactLifts₂.ComplexPlaceExponents
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
theorem temperedAlmostEverywhere_of_halfInteger_exponents (Hk : _root_.AdmissibleField.Prerequisites₂) (d : In.LargestExponentGoodPlaces₂) (p : In.ClassPowersGoodPlaces) (i : In.ArchimedeanExponentInvariant) (n : In.NotAllExponentsQuarter)
    {k : Fld} [NumberField k] [IsTotallyComplex k] (ad : SO.Adm k) {g : Isob k → AutomorphicTensorProduct.Pl k → Prop} (t : GoodPlacesWithTensor g)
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
  have ne : α ≠ 0 := BaseChangeAndInduction.UnitarityOfLifts.sat_ne Hk.I.glob Hk.I.exp π.f π.2 uπ w hw α m
  exact le_antisymm (le1 α m) ((inv_le_one₀ (norm_pos_iff.2 ne)).1 n1)
end AdmissibleClasses.P.ExactLifts₂.ComplexPlaceExponents
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
open AdmissibleField
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary)
open BaseChangeAndInduction.Ar (wOf)
open TotallyRealFunctoriality (ofUnitaryCusp)
open CyclicBaseChange (exI th Cong ExponentBoundAE)
open CyclicBaseChange.TemperedFromInfinitePlace (sum_H sum_th cnt_pairs K_q)
open ComplexPlaceExponents (exists_sign_infiniteExponents_eq infiniteExponents_dual₂ re_complexParameter_eq_add_half_int₂ pairI)
namespace AdmissibleClasses.P.ExactLifts₂
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
set_option maxHeartbeats 1000000 in
theorem notAllExponentsQuarter_holds (H : _root_.AdmissibleField.Prerequisites₂) (t : In.WeakTensorProductsExist₂) (c : In.CongruenceClassTemperedness) (G : In.HasGoodPlaces₃) (i : In.ArchimedeanExponentInvariant) (ti : In.ArchimedeanExponentBound) (di : In.ArchimedeanDominanceAdmissible) : In.NotAllExponentsQuarter := by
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
theorem temperedOfOneInfinitePlace_holds (H : _root_.AdmissibleField.Prerequisites₂) (d : In.LargestExponentGoodPlaces₂) (p : In.ClassPowersGoodPlaces) (G : In.HasGoodPlaces₃) (i : In.ArchimedeanExponentInvariant) (n : In.NotAllExponentsQuarter) : In.TemperedOfHalfIntegralExponents₂ :=
  fun K _ ad π ⟨τ, hτ⟩ => by
  obtain ⟨L, _, _, h, adL, sc⟩ := exists_baseChange_totallyComplex H ad
  have u1 : AutomorphicTensorProduct.Unit ({ofUnitaryCusp π} : Isob K) := CyclicBaseChange.InfiniteExponentShift.one_unit π.2.2
  obtain ⟨A', uA, -, eI, b⟩ := sc _ u1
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
  exact ft4 K ad π (FinitePlaceExponents.down H.I h W fun σ m =>
    ComplexPlaceExponents.temperedAlmostEverywhere_of_halfInteger_exponents H d p i n adL t (uA σ m) φ' fun e he => hτ e (sub σ m e he))
end AdmissibleClasses.P.ExactLifts₂
end
