import Gln.Functoriality.Statements.Statements.AdmissibleFields.Temperedness
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.PoleAtOne
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.FinitePlaceExponent
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField
namespace TemperedOfFinitePlace
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary)
open CyclicBaseChange (HasQuarterExponents Inv Bd ExponentBoundAE th exF exC)
open CyclicBaseChange.ShiftZeroMember (wt H)
open AdmissibleField.In
section
variable {x : Pt}
theorem hgP_tensor_eq_sum (θ : ℝ) (φ ψ : WeilDeligneTheory.Par x) :
    hgP θ (tenP φ ψ) = (φ.map fun a => (ψ.map fun b =>
      ((locOf x).dim a.1 : ℝ) * (locOf x).dim b.1 * max (a.2 + b.2 - θ) 0).sum).sum := by
  have L := LocalCoefficients.wlf.laws x
  simp only [hgP, tenP, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => congrArg _ (Multiset.map_congr rfl fun b _ => ?_))
  rw [Multiset.sum_map_mul_right]
  have e := L.dimTensor a.1 b.1
  have e' : (((locOf x).ten a.1 b.1).map fun c => ((locOf x).dim c : ℝ)).sum = (locOf x).dim a.1 * (locOf x).dim b.1 := by
    rw [← Nat.cast_mul, ← e, Nat.cast_multiset_sum, Multiset.map_map]
    rfl
  rw [e']
theorem hg_q {φ : WeilDeligneTheory.Par x} (h : ∀ a ∈ φ, a.2 = 1 / 4 ∨ a.2 = -1 / 4) :
    hgP (-(1 / 4)) φ = (φ.map fun a => ((locOf x).dim a.1 : ℝ) * (a.2 + 1 / 4)).sum := by
  refine congrArg _ (Multiset.map_congr rfl fun a m => ?_)
  rw [max_eq_left, sub_neg_eq_add]
  rcases h a m with e | e <;> rw [e] <;> norm_num
theorem hgP_tensor_of_exponent_quarter {φ ψ : WeilDeligneTheory.Par x} (h : ∀ a ∈ φ, a.2 = 1 / 4 ∨ a.2 = -1 / 4) (h' : ∀ a ∈ ψ, a.2 = 1 / 4 ∨ a.2 = -1 / 4) :
    hgP 0 (tenP φ ψ) = 2 * hgP (-(1 / 4)) φ * hgP (-(1 / 4)) ψ := by
  rw [hgP_tensor_eq_sum, hg_q h, hg_q h', mul_assoc, ← Multiset.sum_map_mul_right, ← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun a m => ?_)
  rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun b m' => ?_)
  have mx : max (a.2 + b.2 - 0) 0 = 2 * (a.2 + 1 / 4) * (b.2 + 1 / 4) := by
    rcases h a m with e | e <;> rcases h' b m' with e' | e' <;> rw [e, e'] <;> norm_num
  rw [mx]; ring
end
section
variable {k : Fld} [NumberField k]
theorem fin1 (σ : CF k) (v : AutomorphicTensorProduct.Pl k) : (isobaricFamily ({σ} : Isob k)).fin v = σ.f.par (ptV k v) := by
  show LocalLanglandsCorrespondence.parI (ptV k v) {σ} = _
  exact Multiset.singleton_bind _ _
theorem cen_q (I : AutomorphicTensorProduct.In) (dx : CyclicBaseChange.ExponentDictionary) (hd : HgD) {σ : CF k} (u : σ.f.Unitary) (v : AutomorphicTensorProduct.Pl k) (ty : HasQuarterExponents v σ) :
    (∀ a ∈ (isobaricFamily ({σ} : Isob k)).fin v, a.2 = 1 / 4 ∨ a.2 = -1 / 4) ∧ hgP (-(1 / 4)) ((isobaricFamily ({σ} : Isob k)).fin v) = (σ.rk : ℝ) / 4 := by
  have Q : ∀ p ∈ sg (localComponentClass σ.f v), nx p.1 = 1 / 4 ∨ nx p.1 = -1 / 4 := fun p m =>
    CyclicBaseChange.ShiftZeroMember.q_of (CyclicBaseChange.ShiftZeroMember.cen I dx u v (1 / 4) ty m) (small_iff_abs_exponent_lt_half.1 (small_segments_localComponentClass I v u) p m).2
  refine ⟨fun a m => ?_, ?_⟩
  · rw [fin1] at m
    have : a.2 ∈ exC v σ := Multiset.mem_map_of_mem _ m
    obtain ⟨p, mp, e⟩ := ((dx k σ v u).2.1 _).1 this
    rw [isobaricSegments_singleton] at mp
    rw [← e]
    exact Q p mp
  · rw [← (hd k {σ} {σ} v (-(1 / 4))).1, isobaricSegments_singleton]
    have s := CyclicBaseChange.ShiftZeroMember.seg_u I u v
    have := CyclicBaseChange.ShiftZeroMember.s_plus' Q s.1 s.2
    rw [← this, CyclicBaseChange.ShiftZeroMember.hg_eq]
    exact congrArg _ (Multiset.map_congr rfl fun p _ => by rw [sub_neg_eq_add])
end
end TemperedOfFinitePlace
end AdmissibleField
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField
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
set_option maxHeartbeats 1000000 in
theorem noTypeOneAtFinitePlace_holds (H : Prerequisites₂) (dom : TensorDominanceAdmissible) (hd : HgD) (tn : WeakTensorProductsExist) (del : In.LargestExponentGoodPlaces₂) (hG : HasGoodPlaces₂) (f : FiniteExponentInvariant) : In.NoTypeOneAtFinitePlace := by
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
theorem temperedOfOneFinitePlace_holds (H : Prerequisites₂) (del : In.LargestExponentGoodPlaces₂) (p : ClassPowersGoodPlaces) (hG : HasGoodPlaces₂) (f : FiniteExponentInvariant) (n : In.NoTypeOneAtFinitePlace) : In.TemperedOfOneFinitePlace := by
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
  refine H.t4A k ad π ?_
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
end AdmissibleField
end
end
