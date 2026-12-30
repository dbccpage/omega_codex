import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.TwoPointDivisorStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardTorsion
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOfPowers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.Iterates
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.PlacesFixedByPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.ZerosFinite
import Gln.AnabelianGeometry.Foundations.Ordinarity.Torsion.DegreeZeroClassesTorsion
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem autPow_coe_eq_iterate (r : ConstantPreservingAut₃ k F) (n : ℕ) : ⇑(ConstantPreservingAutPowers.pow r n).σ = (⇑r.σ)^[n] :=
  funext fun x => constantPreservingAut_pow_apply_eq_iterate r n x

theorem constantPreservingAut_pow_algebraMap (r : ConstantPreservingAut₃ k F) (Q : ℕ)
    (hr : ∀ c : k, r.σ (algebraMap k F c) = algebraMap k F c ^ Q) (n : ℕ) (c : k) :
    (ConstantPreservingAutPowers.pow r n).σ (algebraMap k F c) = algebraMap k F c ^ (Q ^ n) := by
  induction n with
  | zero => simp [ConstantPreservingAutPowers.pow_zero_apply]
  | succ n ih =>
    rw [ConstantPreservingAutPowers.pow_succ_apply, ih, ← map_pow, hr, ← map_pow, ← map_pow, ← pow_mul, pow_succ]

theorem finite_orbit_constantPreservingAut_pow (r : ConstantPreservingAut₃ k F)
    (horb : ∀ x : F, {y | ∃ m : ℕ, (⇑r.σ)^[m] x = y}.Finite) (n : ℕ) (x : F) :
    {y | ∃ m : ℕ, (⇑(ConstantPreservingAutPowers.pow r n).σ)^[m] x = y}.Finite := by
  refine (horb x).subset ?_
  rintro y ⟨m, rfl⟩
  exact ⟨n * m, by rw [autPow_coe_eq_iterate, ← Function.iterate_mul]⟩

end

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_frobenius_pow_fixed_of_finite_orbit (p d : ℕ) (hd : 1 ≤ d) (s : ConstantPreservingAut₃ k F)
    (hc : ∀ c : k, s.σ (algebraMap k F c) = algebraMap k F c ^ (p ^ d))
    (horb : ∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) :
    ∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (p ^ n) = x := by
  intro x
  obtain ⟨n, hn, hx⟩ := exists_iterate_eq_self_of_finite_orbit₂ (⇑s.σ) s.σ.injective (algebraMap k F x) (horb _)
  rw [← autPow_coe_eq_iterate, constantPreservingAut_pow_algebraMap s _ hc, ← map_pow] at hx
  refine ⟨d * n, Nat.mul_pos (by omega) hn, ?_⟩
  rw [pow_mul]
  exact (algebraMap k F).injective hx

theorem exists_pow_fixing_finset_of_finite_orbit (s : ConstantPreservingAut₃ k F)
    (horb : ∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) (S : Finset F) :
    ∃ M : ℕ, 0 < M ∧ ∀ x ∈ S, (ConstantPreservingAutPowers.pow s M).σ x = x := by
  classical
  have hper : ∀ x : F, ∃ n : ℕ, 0 < n ∧ (⇑s.σ)^[n] x = x := fun x =>
    exists_iterate_eq_self_of_finite_orbit₂ (⇑s.σ) s.σ.injective x (horb x)
  choose p hp0 hp using hper
  refine ⟨∏ x ∈ S, p x, Finset.prod_pos fun x _ => hp0 x, fun x hx => ?_⟩
  rw [autPow_coe_eq_iterate]
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem p hx
  rw [hr]
  exact (show Function.IsPeriodicPt (⇑s.σ) (p x) x from hp x).mul_const r

end

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem picard_frobenius_step_holds : PadicSections.G.TwoPlaceDivisorOfFrobenius := by
  intro k F _ _ _ hk hF q s hq hc horb w w' hne
  haveI := hk
  obtain ⟨d, hd1, rfl⟩ := hq
  have hp : (ringChar k).Prime := by
    rcases CharP.char_is_prime_or_zero k (ringChar k) with h | h
    · exact h
    · exfalso
      have h0 := hc 0
      rw [h, zero_pow (by omega), pow_zero, map_zero, map_zero] at h0
      exact zero_ne_one h0
  set p := ringChar k with hpdef
  have hfr := exists_frobenius_pow_fixed_of_finite_orbit p d hd1 s hc horb
  obtain ⟨S, hS⟩ := hF.1
  obtain ⟨M, hM, hMS⟩ := exists_pow_fixing_finset_of_finite_orbit s horb S
  have hpic : ∀ c : k, (ConstantPreservingAutPowers.pow s M).σ (algebraMap k F c) = algebraMap k F (c ^ (p ^ (d * M))) := by
    intro c
    rw [map_pow, constantPreservingAut_pow_algebraMap s _ hc, ← pow_mul]
  have hgen : IntermediateField.adjoin k {x : F | (ConstantPreservingAutPowers.pow s M).σ x = x} = ⊤ := by
    rw [eq_top_iff, ← hS]
    exact IntermediateField.adjoin.mono _ _ _ fun x hx => hMS x hx
  have hfix := placeFixedByFrobeniusPow_of_zerosFinite p nonzeroFunctionZerosFinite_holds k F hp hfr hF (d * M) (ConstantPreservingAutPowers.pow s M)
    (Nat.mul_pos (by omega) hM) hpic hgen
  obtain ⟨a, ha, hwa⟩ := hfix w
  obtain ⟨b, hb, hwb⟩ := hfix w'
  have ht1 : HPlace.push (ConstantPreservingAutPowers.pow (ConstantPreservingAutPowers.pow s M) (a * b)) w = w :=
    place_push_pow_mul_eq_self _ a w hwa b
  have ht2 : HPlace.push (ConstantPreservingAutPowers.pow (ConstantPreservingAutPowers.pow s M) (a * b)) w' = w' := by
    rw [Nat.mul_comm]; exact place_push_pow_mul_eq_self _ b w' hwb a
  have hpic' : ∀ c : k, (ConstantPreservingAutPowers.pow s M).σ (algebraMap k F c) = algebraMap k F c ^ (p ^ (d * M)) :=
    fun c => by rw [hpic, map_pow]
  have hct := constantPreservingAut_pow_algebraMap (ConstantPreservingAutPowers.pow s M) _ hpic' (a * b)
  have hot := finite_orbit_constantPreservingAut_pow (ConstantPreservingAutPowers.pow s M) (finite_orbit_constantPreservingAut_pow s horb M) (a * b)
  have hd : PlaceDegreeAutInvariant.{0} := PadicSections.B.placeDegreeAutInvariant_holds
  obtain ⟨hfin, -⟩ := picZero_frobenius_eigenvector_bound k F hk hF hd ((p ^ (d * M)) ^ (a * b))
    (ConstantPreservingAutPowers.pow (ConstantPreservingAutPowers.pow s M) (a * b))
    ⟨d * M * (a * b), Nat.mul_pos (Nat.mul_pos (by omega) hM) (Nat.mul_pos ha hb), by rw [← pow_mul]⟩
    hct hot
  set t := ConstantPreservingAutPowers.pow (ConstantPreservingAutPowers.pow s M) (a * b) with htdef
  have base := PadicSections.V.CBaseT_base k F hF
  let D : HDiv k F := Finsupp.single w 1 - Finsupp.single w' 1
  have hdeg : D ∈ DegreeZeroDivisors k F := by
    show degHom k F D = 0
    have h1 := base.2.2.2.2.2.1
    rw [map_sub]
    show HDiv.deg (Finsupp.single w 1) - HDiv.deg (Finsupp.single w' 1) = 0
    simp [HDiv.deg, h1]
  let x : PicardZero k F := QuotientAddGroup.mk ⟨D, hdeg⟩
  have hxfix : PicardZero.push hd t x = x := by
    simp only [x, PicardZero.push, QuotientAddGroup.map_mk]
    congr 1
    apply Subtype.ext
    show HDiv.push t D = D
    simp only [D, map_sub, HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
      ht1, ht2]
  have hmem : ∀ j : ℕ, j • x ∈ {y : PicardZero k F | PicardZero.push hd t y = y} := by
    intro j
    show PicardZero.push hd t (j • x) = j • x
    rw [map_nsmul, hxfix]
  obtain ⟨i, j, hij, he⟩ := hfin.exists_lt_map_eq_of_forall_mem hmem
  have hn : (j - i) • x = 0 := by
    have h2 : (j - i) • x + i • x = j • x := by rw [← add_nsmul, Nat.sub_add_cancel hij.le]
    rw [← he] at h2
    simpa using h2
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hn
  obtain ⟨f, hf0, hfD⟩ := hn
  refine ⟨f, hf0, ?_, ?_⟩
  · obtain ⟨tw, htw⟩ := base.2.1 w
    rw [hfD w tw htw]
    have e : ((((j - i) • (⟨D, hdeg⟩ : DegreeZeroDivisors k F) : DegreeZeroDivisors k F) : HDiv k F) w) = ((j - i : ℕ) : ℤ) := by
      simp [D, Finsupp.single_apply, hne, Ne.symm hne]
    rw [e, zpow_natCast]
    exact pow_lt_one₀ zero_le' htw.1 (by omega)
  · intro V hV hV'
    obtain ⟨tV, htV⟩ := base.2.1 V
    rw [hfD V tV htV]
    have e : ((((j - i) • (⟨D, hdeg⟩ : DegreeZeroDivisors k F) : DegreeZeroDivisors k F) : HDiv k F) V) = 0 := by
      simp [D, Finsupp.single_apply, hV, hV', Ne.symm hV, Ne.symm hV']
    rw [e, zpow_zero]

end G
end PadicSections
