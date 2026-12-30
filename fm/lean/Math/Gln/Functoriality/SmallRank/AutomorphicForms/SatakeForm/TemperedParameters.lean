import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.TensorProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NonunitaryBaseChange
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
section
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace TemperedSatakeParameter
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
def H : Prop := AutomorphicTensorProduct.In ∧ AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists
section
variable {k : Fld} [NumberField k]
theorem tempered_parameter_iff_of_spherical (h : H) (π : UC k) (v : Pl k) (s : sph π v) : SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) ↔ TpV π v := by
  have e : AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp π} v = sat π v := Multiset.singleton_bind _ _
  refine (((TotallyRealFunctoriality.smf h.1 h.2).2 k (TotallyRealFunctoriality.ofUnitaryCusp π) v π.2.2).2.2.2 s).trans ⟨fun h => ⟨s, fun z hz => h.2 z (e ▸ hz)⟩, fun h => ⟨fun ρ m => ?_, fun z hz => h.2 z (e ▸ hz)⟩⟩
  rw [Multiset.mem_singleton.1 m]; exact s
def rz (a : SymmetricPowerDeduction.RI × ℝ) : Multiset ℂ := pz (restrictRealParameterToComplex {a})
theorem pz_resRC_eq_bind_rz (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : pz (restrictRealParameterToComplex φ) = φ.bind rz := by
  unfold restrictRealParameterToComplex pz
  refine (Multiset.map_bind _ _ _).trans (Multiset.bind_congr fun a _ => ?_)
  simp only [rz, pz, restrictRealParameterToComplex, Multiset.singleton_bind]
theorem rz_inl (c : Bool × ℝ) (x : ℝ) : rz (.inl c, x) = {(x : ℂ) + c.2 * I} := by
  simp [rz, pz, restrictRealParameterToComplex]
theorem rz_inr (c : ℕ+ × ℝ) (x : ℝ) : rz (.inr c, x) =
    {(x : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2, (x : ℂ) + c.2 * I - ((c.1 : ℕ) : ℂ) / 2} := by
  simp [rz, pz, restrictRealParameterToComplex, sub_eq_add_neg, neg_div]
theorem bind_rz_D_eq_pair (n : ℕ) (t x : ℝ) : (SymmetricPowerDeduction.RI.D n t).bind (fun c => rz (c, x)) =
    {(x : ℂ) + t * I + (n : ℂ) / 2, (x : ℂ) + t * I - (n : ℂ) / 2} := by
  rcases n with _ | n
  · simp [SymmetricPowerDeduction.Ex.D_zero, rz_inl]
  · have := SymmetricPowerDeduction.Ex.D_pos ⟨n + 1, n.succ_pos⟩ t
    simp only [PNat.mk_coe] at this
    rw [this, Multiset.singleton_bind, rz_inr]; simp
theorem pair {a b c d : ℂ} (h : a = c) (h' : b = d) : ({a, b} : Multiset ℂ) = {c, d} := by rw [h, h']
theorem bp (a b c d : ℂ) : ({a, b} : Multiset ℂ).bind (fun z => ({c, d} : Multiset ℂ).map (z + ·)) =
    {a + c, a + d} + {b + c, b + d} := by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.cons_bind, Multiset.singleton_bind]
theorem q1 {P Q R S A B C D : ℂ} (h1 : P = A) (h2 : Q = D) (h3 : R = C) (h4 : S = B) :
    ({P, Q} + {R, S} : Multiset ℂ) = {A, B} + {C, D} := by
  subst h1 h2 h3 h4
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
theorem q2 {P Q R S A B C D : ℂ} (h1 : P = A) (h2 : Q = D) (h3 : R = B) (h4 : S = C) :
    ({P, Q} + {R, S} : Multiset ℂ) = {A, B} + {C, D} := by
  subst h1 h2 h3 h4
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
theorem bind_rz_tensor (a b : SymmetricPowerDeduction.RI) (x y : ℝ) : (SymmetricPowerDeduction.RI.realWeilTensorDecomposition a b).bind (fun c => rz (c, x + y)) =
    (rz (a, x)).bind fun z => (rz (b, y)).map (z + ·) := by
  rcases a with a | a <;> rcases b with b | b
  · rw [SymmetricPowerDeduction.Ex.ll, Multiset.singleton_bind, rz_inl, rz_inl, rz_inl, Multiset.singleton_bind, Multiset.map_singleton]
    congr 1; push_cast; ring
  · rw [SymmetricPowerDeduction.Ex.lr, Multiset.singleton_bind, rz_inl, rz_inr, rz_inr, Multiset.singleton_bind]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    rw [← Multiset.insert_eq_cons, ← Multiset.insert_eq_cons]
    exact pair (by push_cast; ring) (by push_cast; ring)
  · rw [SymmetricPowerDeduction.Ex.rl, Multiset.singleton_bind, rz_inl, rz_inr, rz_inr]
    simp only [Multiset.insert_eq_cons, Multiset.map_singleton, Multiset.cons_bind, Multiset.singleton_bind, Multiset.singleton_add]
    rw [← Multiset.insert_eq_cons, ← Multiset.insert_eq_cons]
    exact pair (by push_cast; ring) (by push_cast; ring)
  · rw [SymmetricPowerDeduction.Ex.rr, Multiset.add_bind, bind_rz_D_eq_pair, bind_rz_D_eq_pair, rz_inr, rz_inr, bp]
    rcases le_total (a.1 : ℕ) (b.1 : ℕ) with h | h
    · have e : (((((a.1 : ℕ) : ℤ) - (b.1 : ℕ)).natAbs : ℕ) : ℂ) = ((b.1 : ℕ) : ℂ) - (a.1 : ℕ) := by
        have : ((((a.1 : ℕ) : ℤ) - (b.1 : ℕ)).natAbs : ℤ) = ((b.1 : ℕ) : ℤ) - (a.1 : ℕ) := by omega
        have := congrArg (Int.cast : ℤ → ℂ) this
        simpa using this
      apply q1 <;> (try rw [e]) <;> push_cast <;> ring
    · have e : (((((a.1 : ℕ) : ℤ) - (b.1 : ℕ)).natAbs : ℕ) : ℂ) = ((a.1 : ℕ) : ℂ) - (b.1 : ℕ) := by
        have : ((((a.1 : ℕ) : ℤ) - (b.1 : ℕ)).natAbs : ℤ) = ((a.1 : ℕ) : ℤ) - (b.1 : ℕ) := by omega
        have := congrArg (Int.cast : ℤ → ℂ) this
        simpa using this
      apply q2 <;> (try rw [e]) <;> push_cast <;> ring
theorem pz_resRC_tensor (φ ψ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : pz (restrictRealParameterToComplex (SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) φ ψ)) =
    (pz (restrictRealParameterToComplex φ)).bind fun z => (pz (restrictRealParameterToComplex ψ)).map (z + ·) := by
  refine (pz_resRC_eq_bind_rz _).trans ?_
  rw [pz_resRC_eq_bind_rz φ, pz_resRC_eq_bind_rz ψ]
  have e : (SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) φ ψ).bind rz =
      φ.bind fun a => ψ.bind fun b => (SymmetricPowerDeduction.RI.realWeilTensorDecomposition a.1 b.1).bind fun c => rz (c, a.2 + b.2) := by
    change (Multiset.bind φ fun a => Multiset.bind ψ fun b => (SymmetricPowerDeduction.RI.realWeilTensorDecomposition a.1 b.1).map fun c =>
      ((c, a.2 + b.2) : SymmetricPowerDeduction.RI × ℝ)).bind rz = _
    rw [Multiset.bind_assoc]
    refine Multiset.bind_congr fun a _ => ?_
    rw [Multiset.bind_assoc]
    refine Multiset.bind_congr fun b _ => ?_
    rw [Multiset.bind_map]
  refine e.trans ?_
  simp only [Multiset.bind_assoc, Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  rw [Multiset.bind_bind]
  refine Multiset.bind_congr fun b _ => ?_
  exact bind_rz_tensor a.1 b.1 a.2 b.2
end
end TemperedSatakeParameter
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace TemperedSatakeParameter
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
section
variable {k : Fld} [NumberField k]
theorem two_mul_re_int_of_mem_pz_resRC {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} (h : ∀ a ∈ φ, a.2 = 0) : ∀ z ∈ pz (restrictRealParameterToComplex φ), ∃ m : ℤ, 2 * z.re = m := fun z hz => by
  rw [pz_resRC_eq_bind_rz] at hz
  obtain ⟨⟨a, x⟩, ha, hz⟩ := Multiset.mem_bind.1 hz
  obtain rfl : x = 0 := h _ ha
  rcases a with c | c
  · rw [rz_inl, Multiset.mem_singleton] at hz; subst hz; exact ⟨0, by simp⟩
  · rw [rz_inr] at hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨((c.1 : ℕ) : ℤ), by simp; ring⟩
    · exact ⟨-((c.1 : ℕ) : ℤ), by simp; ring⟩
theorem temperedCondition_of_tempered (h : H) (ju : JacquetTemperedCasselmanBound) (π : UC k) (T : TotallyRealAndCMFunctoriality.Tempered π) : TpR π := by
  refine ⟨fun v s => (tempered_parameter_iff_of_spherical h π v s).1 (T.1 v), fun v => ju k π v (T.1 v), fun τ z hz => ?_⟩
  change z ∈ Cusp.inf π.1.2 τ at hz
  unfold Cusp.inf at hz
  split_ifs at hz with a b
  · exact two_mul_re_int_of_mem_pz_resRC (T.2.1 _) z hz
  · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hz
    have := T.2.2 _ c hc
    exact ⟨c.1, by simp [this]; ring⟩
  · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hz
    have := T.2.2 _ c hc
    exact ⟨-c.1, by simp [this]; ring⟩
end
theorem r3' (h : H) (pu : UnramifiedParameterSatakeMatch) (ju : JacquetTemperedCasselmanBound) (F : Fld) [NumberField F] [IsTotallyReal F] (c3 : TotallyRealAndCMFunctoriality.TemperedOfUnitarySupportAtOnePlace) : R3' F := fun π hp => by
  refine temperedCondition_of_tempered h ju π (c3 F π ?_)
  have S := (TotallyRealFunctoriality.smf h.1 h.2).2 F (TotallyRealFunctoriality.ofUnitaryCusp π)
  rcases hp with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨τ, hτ⟩
  · refine .inl ⟨v, ?_⟩
    have t := (tempered_parameter_iff_of_spherical h π v hv.1).2 hv
    rw [(LocalCoefficients.wlf.laws (ptV F v)).sup_unr ((pu F π v).1.1 hv.1)]
    exact t
  · refine .inl ⟨v, ((S v π.2.2).2.2.1).2 fun c hc => ?_⟩
    have cu : LocalHarmonicAnalysis.LinkedSegments.Cu (AutomorphicTensorProduct.localComponentClass π.1.2 v) := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_supercuspidal (x := ptV F v) ⟨⟨0, π.2.1⟩⟩ (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π.1.2 v) hv
    have hc' : c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π.1.2 v) := hc
    rw [cu.supp, Multiset.mem_singleton] at hc'
    rw [hc']
    exact AutomorphicTensorProduct.cc_unit π.2.2 v
  · have hr : (InfinitePlace.mk τ).IsReal := IsTotallyReal.isReal _
    refine .inr ⟨⟨_, hr⟩, fun a ha => ?_⟩
    have hτ' : ∀ z ∈ pz (restrictRealParameterToComplex (π.1.2.parR ⟨_, hr⟩)), z.re = 0 := fun z hz => hτ z (by
      change z ∈ Cusp.inf π.1.2 τ
      rw [Cusp.inf, dif_pos hr]; exact hz)
    rw [pz_resRC_eq_bind_rz] at hτ'
    obtain ⟨c | c, x⟩ := a
    · have := hτ' _ (Multiset.mem_bind.2 ⟨_, ha, by rw [rz_inl]; exact Multiset.mem_singleton_self _⟩)
      exact ⟨rfl, by simpa using this⟩
    · exfalso
      have e1 := hτ' ((x : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2) (Multiset.mem_bind.2 ⟨_, ha, by rw [rz_inr]; simp⟩)
      have e2 := hτ' ((x : ℂ) + c.2 * I - ((c.1 : ℕ) : ℂ) / 2) (Multiset.mem_bind.2 ⟨_, ha, by rw [rz_inr]; simp⟩)
      simp at e1 e2
      have : (0 : ℝ) < (c.1 : ℕ) := by exact_mod_cast c.1.pos
      linarith
theorem b3' (h : H) : B3 := fun pu ju => ⟨fun k _ π T => temperedCondition_of_tempered h ju π T, fun F _ _ c3 => r3' h pu ju F c3⟩
section
variable {k : Fld} [NumberField k]
theorem exU (h : H) (π : AutomorphicTensorProduct.CF k) : ∃ (ρ : UC k) (y : ℝ), ∀ v : Pl k, (π.f.loc v).Sph →
    sph ρ v ∧ AutomorphicTensorProduct.sat (π.f.loc v) = (sat ρ v).map fun z : ℂ => z * (q v ^ (-y) : ℝ) := by
  have : Nonempty (Fin π.rk) := ⟨⟨0, π.2⟩⟩
  obtain ⟨x, hx⟩ := π.f.exists_unitary
  refine ⟨⟨⟨π.rk, π.f.twAbs x⟩, π.2, hx⟩, -x, fun v s => ?_⟩
  have s' : ((π.f.twAbs x).loc v).Sph := AutomorphicTensorProduct.Sl.sph_abs x s
  refine ⟨s', ?_⟩
  have e : AutomorphicTensorProduct.sat ((π.f.twAbs x).loc v) = _ := AutomorphicTensorProduct.sat_twAbs h.1 π.2 (x : ℂ) s s'
  change _ = (AutomorphicTensorProduct.sat ((π.f.twAbs x).loc v)).map _
  rw [e, Multiset.map_map]
  have q0 : 0 < q v := SymplecticTransfer.residueCard_pos₃ v
  have t : ((q v : ℝ) : ℂ) ^ (-(x : ℂ)) * ((q v ^ (- -x) : ℝ) : ℂ) = 1 := by
    rw [show -(x : ℂ) = ((-x : ℝ) : ℂ) by simp, ← Complex.ofReal_cpow q0.le, ← Complex.ofReal_mul, ← Real.rpow_add q0]
    simp
  refine ((Multiset.map_congr rfl fun a _ => ?_).trans (Multiset.map_id _)).symm
  show ((q v : ℝ) : ℂ) ^ (-(x : ℂ)) * a * ((q v ^ (- -x) : ℝ) : ℂ) = a
  linear_combination a * t
end
theorem b2' (h : H) : B2 := fun pu ps su F _ _ c2 t2 π π' => by
  have tp : ∀ ρ : UC F, IsTemperedAlmostEverywhere₄ ρ → TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere ρ := fun ρ t => t.mono fun v hv => (tempered_parameter_iff_of_spherical h ρ v hv.1).2 hv
  by_cases hT : TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π ∨ TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π'
  · obtain ⟨S, -, -, hS⟩ := c2 F π π'
    obtain ⟨un, fin, re⟩ := hS hT
    have P := ps pu F S
    refine ⟨S, fun v s s' => ?_, fun _ => ⟨un, fun τ => ?_⟩⟩
    · have L := LocalCoefficients.wlf.laws (ptV F v)
      have u := (pu F π v).1.1 s
      have u' := (pu F π' v).1.1 s'
      have e := P.1 v (by rw [fin v]; exact L.unramified_tensorParameter u u')
      have q0 : (WeilDeligneTheory.locOf (ptV F v)).q ≠ 0 := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.q_pos (ptV F v)).ne'
      rw [fin v, L.satakeClass_tensorParameter q0 u u', (pu F π v).2 s, (pu F π' v).2 s'] at e
      exact e
    · have hr : (InfinitePlace.mk τ).IsReal := IsTotallyReal.isReal _
      rw [P.2.1 τ hr, re, pz_resRC_tensor]
      change _ = (Cusp.inf π.1.2 τ).bind fun z => (Cusp.inf π'.1.2 τ).map (z + ·)
      rw [Cusp.inf, Cusp.inf, dif_pos hr, dif_pos hr]; rfl
  · obtain ⟨B, -, sp, -⟩ := t2 F _ _ (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π')
    choose ρ y hρ using exU (k := F) h
    refine ⟨B.map fun p => (ρ p, y p), fun v s s' => ?_, fun t => absurd (t.imp (tp π) (tp π')) hT⟩
    have sX : AutomorphicTensorProduct.SphI {TotallyRealFunctoriality.ofUnitaryCusp π} v := fun p m => by rw [Multiset.mem_singleton.1 m]; exact s
    have sZ : AutomorphicTensorProduct.SphI {TotallyRealFunctoriality.ofUnitaryCusp π'} v := fun p m => by rw [Multiset.mem_singleton.1 m]; exact s'
    obtain ⟨sB, e⟩ := sp v trivial sX sZ
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨b, m, rfl⟩ := Multiset.mem_map.1 hp; exact (hρ b v (sB b m)).1
    · have e1 : AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp π} v = sat π v := Multiset.singleton_bind _ _
      have e2 : AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp π'} v = sat π' v := Multiset.singleton_bind _ _
      rw [e1, e2] at e
      refine (e.symm.trans ?_ : _ = _)
      rw [AutomorphicTensorProduct.satI, Multiset.bind_map]
      exact Multiset.bind_congr fun b m => (hρ b v (sB b m)).2
end TemperedSatakeParameter
end RamanujanSelberg
end
end
