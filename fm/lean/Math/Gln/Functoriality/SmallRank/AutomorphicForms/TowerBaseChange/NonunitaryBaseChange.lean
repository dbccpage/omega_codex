import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalComponents
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {n : ℕ}
def twF (y : ℝ) (π : CF k) : CF k := cf (π.f.twAbs y) π.2
def twA (y : ℝ) (B : Isob k) : Isob k := B.map (twF y)
theorem rank_absTwist (y : ℝ) (B : Isob k) : rank (twA y B) = rank B := by
  simp [rank, twA, Multiset.map_map, Function.comp_def, twF]
theorem sat_twAbs (I : In) {π : Cusp k (Fin n)} (hn : 0 < n) {v : Pl k} (y : ℂ) (s : (π.loc v).Sph)
    (s' : ((π.twAbs y).loc v).Sph) :
    sat ((π.twAbs y).loc v) = (sat (π.loc v)).map fun a => (SymplecticTransfer.qv v : ℂ) ^ (-y) * a := by
  obtain ⟨-, Z, e1, e2⟩ := (I.glob k _ π v hn).2.2.2.2.2.2.2.2.2.1 s
  obtain ⟨-, Z', e1', e2'⟩ := (I.glob k _ (π.twAbs y) v hn).2.2.2.2.2.2.2.2.2.1 s'
  have p : 0 < dm (localComponentClass π v) := by rw [rank_localComponent]; exact hn
  rw [localComponent_twAbs, supp_tw (nu_cont _) p, e2, Multiset.map_map] at e2'
  have e3 : (Z.map (y + ·)).map (fun z => ch (nu (ptV k v) z)) = Z'.map fun z => ch (nu (ptV k v) z) := by
    rw [← e2', Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    show ch (nu (ptV k v) (y + z)) = tw (nu (ptV k v) y) (ch (nu (ptV k v) z))
    rw [twist_charClass, nu_add]
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
  have e4 := map_qPow_eq_of_map_charClass_eq (x := ptV k v) e3
  have e5 : ∀ z : ℂ, (SymplecticTransfer.qv (ptV k v).v : ℂ) ^ (-z) = (SymplecticTransfer.qv v : ℂ) ^ (-z) := fun z => rfl
  simp only [e5] at e4
  rw [e1', e1, ← e4, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  show (SymplecticTransfer.qv v : ℂ) ^ (-(y + z)) = (SymplecticTransfer.qv v : ℂ) ^ (-y) * (SymplecticTransfer.qv v : ℂ) ^ (-z)
  rw [neg_add, Complex.cpow_add _ _ q0]
theorem cpow_pow {r : ℝ} (h : 0 < r) (f : ℕ) (z : ℂ) : (((r ^ f : ℝ) : ℂ)) ^ z = ((r : ℂ) ^ z) ^ f := by
  have r0 : (r : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have r1 : ((r ^ f : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos h f).ne'
  rw [Complex.cpow_def_of_ne_zero r1, Complex.cpow_def_of_ne_zero r0, ← Complex.exp_nat_mul, ← Complex.ofReal_log (pow_pos h f).le,
    ← Complex.ofReal_log h.le, Real.log_pow]
  push_cast; ring_nf
theorem absTwist_cuspForm_zero (π : CF k) : twF 0 π = π := by
  show cf (π.f.twAbs ((0 : ℝ) : ℂ)) π.2 = π
  rw [Complex.ofReal_zero, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero]; rfl
theorem isobaricSatake_absTwist (I : In) {B : Isob k} {w : Pl k} (y : ℝ) (s : SphI B w) (s' : SphI (twA y B) w) :
    satI (twA y B) w = (satI B w).map fun a => (SymplecticTransfer.qv w : ℂ) ^ (-(y : ℂ)) * a := by
  simp only [satI, twA, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun π m => ?_
  exact sat_twAbs I π.2 y (s π m) (s' _ (Multiset.mem_map_of_mem _ m))
theorem isobaricSatake_bind {ι : Type} (A : Multiset ι) (f : ι → Isob k) (w : Pl k) : satI (A.bind f) w = A.bind fun ρ => satI (f ρ) w := by
  simp [satI, Multiset.bind_assoc]
theorem isobaricSatake_absTwist_of_isWeakBaseChange (I : In) (h : k ≤ k') (ρ₀ : CF k) {B : Isob k'} (y : ℝ) (wB : WBC h {ρ₀} B) :
    ∀ᶠ w in cofinite, satI (twA y B) w = (satI {twF y ρ₀} (und h w)).map (· ^ fd h w) := by
  filter_upwards [wB, sph_ev I B, sph_ev I (twA y B), eventually_placeUnder (h := h) (sph_ev I {ρ₀}), eventually_placeUnder (h := h) (sph_ev I {twF y ρ₀})] with w a b c d e
  rw [isobaricSatake_absTwist I y b c, a, isobaric_satake_singleton, isobaric_satake_singleton]
  have q := sat_twAbs I ρ₀.2 (v := und h w) y (isobaric_spherical_singleton_iff.1 d) (isobaric_spherical_singleton_iff.1 e)
  have e' : sat ((twF y ρ₀).f.loc (und h w)) = _ := q
  rw [e', Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun α _ => ?_
  simp only [Function.comp, mul_pow]
  rw [qv_eq_qv_placeUnder_pow_residueDegree h w, cpow_pow (SymplecticTransfer.residueCard_pos₃ _)]
theorem wten_of_weak_base_change (h : k ≤ k') {X Z A : Isob k} {X' Z' A' : Isob k'} (W : IsWeakTensorProduct₂ X Z A) (wX : WBC h X X') (wZ : WBC h Z Z')
    (wA : WBC h A A') : IsWeakTensorProduct₂ X' Z' A' := by
  filter_upwards [wX, wZ, wA, eventually_placeUnder (h := h) W] with w a b c d
  rw [c, d, a, b]
  simp only [tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp, mul_pow]
theorem exists_weakBaseChange_nonunitary (I : In) (h : k ≤ k') (hb : ∀ A : Isob k, Unit A → ∃ A', Unit A' ∧ WBC h A A') (A : Isob k) (w₀ : Pl k') :
    ∃ A' : Isob k', WBC h A A' ∧ (Unit A' → Unit A) ∧ ∀ d : ℕ, (∀ ρ ∈ A', d ∣ ρ.rk) → ∀ ρ ∈ A, d ∣ ρ.rk := by
  have ex : ∀ ρ : CF k, ∃ (y : ℝ) (ρ₀ : CF k) (B : Isob k'), ρ₀.f.Unitary ∧ ρ = twF y ρ₀ ∧ Unit B ∧ WBC h {ρ₀} B := fun ρ => by
    have : Nonempty (Fin ρ.rk) := ⟨⟨0, ρ.2⟩⟩
    obtain ⟨x, hx⟩ := ρ.f.exists_unitary
    obtain ⟨B, uB, wB⟩ := hb {cf (ρ.f.twAbs x) ρ.2} (unit_one.2 hx)
    refine ⟨-x, cf (ρ.f.twAbs x) ρ.2, B, hx, ?_, uB, wB⟩
    show ρ = cf ((ρ.f.twAbs x).twAbs ((-x : ℝ) : ℂ)) ρ.2
    rw [AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_neg]; rfl
  choose y ρ₀ B u₀ e uB wB using ex
  have rk1 : ∀ ρ, rank (twA (y ρ) (B ρ)) = ρ.rk := fun ρ => by
    rw [rank_absTwist, ((I.wops k k' h {ρ₀ ρ} 0 (B ρ) 0).2 (wB ρ)).2.1, rank_one]
    have := congrArg CF.rk (e ρ)
    exact this.symm
  refine ⟨A.bind fun ρ => twA (y ρ) (B ρ), ?_, fun U ρ m => ?_, fun d hd ρ m => ?_⟩
  · have H : ∀ ρ ∈ A.toFinset, ∀ᶠ w in cofinite, satI (twA (y ρ) (B ρ)) w = (satI {ρ} (und h w)).map (· ^ fd h w) := fun ρ _ => by
      have := isobaricSatake_absTwist_of_isWeakBaseChange I h (ρ₀ ρ) (y ρ) (wB ρ)
      rwa [← e ρ] at this
    filter_upwards [(Filter.eventually_all_finset _).2 H] with w hw
    rw [isobaricSatake_bind, satI, Multiset.map_bind]
    refine Multiset.bind_congr fun ρ m => ?_
    have := hw ρ (Multiset.mem_toFinset.2 m)
    rwa [isobaric_satake_singleton] at this
  · have r := rk1 ρ
    have ne : twA (y ρ) (B ρ) ≠ 0 := fun z => by
      have r0 : rank (0 : Isob k') = 0 := by simp [rank]
      rw [z, r0] at r; exact ρ.2.ne r
    obtain ⟨ρ', m'⟩ := Multiset.exists_mem_of_ne_zero ne
    obtain ⟨ξ, mξ, rfl⟩ := Multiset.mem_map.1 m'
    have u1 := U _ (Multiset.mem_bind.2 ⟨ρ, m, m'⟩)
    have e1 := cc_unit u1 w₀
    have e2 := cc_unit (uB ρ ξ mξ) w₀
    have p : 0 < dm (localComponentClass ξ.f w₀) := by rw [rank_localComponent]; exact ξ.2
    have e3 : Ex (tw (nu _ ((y ρ : ℝ) : ℂ)) (localComponentClass ξ.f w₀)) 0 := by
      have := e1
      rwa [show localComponentClass (twF (y ρ) ξ).f w₀ = _ from localComponent_twAbs ξ.f w₀ _] at this
    have e4 := ex_tw_nu p e2 (y ρ)
    have y0 : y ρ = 0 := by
      have := ex_uniq (by rwa [rank_class_twist (nu_cont _)]) e3 e4
      linarith
    have e5 := e ρ
    rw [y0, absTwist_cuspForm_zero] at e5
    rw [e5]; exact u₀ ρ
  · have : d ∣ rank (twA (y ρ) (B ρ)) := Multiset.dvd_sum fun a ma => by
      obtain ⟨ρ', m', rfl⟩ := Multiset.mem_map.1 ma
      exact hd _ (Multiset.mem_bind.2 ⟨ρ, m, m'⟩)
    rwa [rk1] at this
end
end AutomorphicTensorProduct
