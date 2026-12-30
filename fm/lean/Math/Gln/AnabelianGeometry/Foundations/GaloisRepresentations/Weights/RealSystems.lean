import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.Fibrations
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime]
theorem RA_of_nice_of_trdeg_eq (hP : Pts) (h1 : PushforwardRelDimOne) (hR : Res) (hC : RealC) (hk : WeightZeroRankOne) (hb : Base ka kb l) (d : ℕ) : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ka A],
    Algebra.trdeg ka A = d → ∀ a, Nice ka A a → RealTraceSystemsProperty ka kb l a := by
  induction d with
  | zero =>
    intro A _ _ _ hd a hN L hL
    have := hN.2.1
    have := trdeg_eq_zero_iff.1 (by simpa using hd : Algebra.trdeg ka A = 0)
    have : Finite A := fin_alg hb
    have : IsIntegrallyClosed A := by let _ := (Finite.isField_of_domain A).toField; infer_instance
    refine ⟨a, hN.1, dvd_rfl, fun io _ X hX => ?_⟩
    obtain ⟨m, z₀, la, h0, hz₀, l0, hl⟩ := cen hP hb (hL X hX).1
    have t0 : 0 < ‖io la‖ ^ (m : ℝ)⁻¹ := by have := (_root_.map_ne_zero io).2 l0; positivity
    have ht := Real.rpow_inv_natCast_pow (norm_nonneg (io la)) (show m ≠ 0 by omega)
    refine ⟨_, t0, fun n hn z hz g hg x hx => ?_⟩
    have e : g ^ m = z₀ ^ n := AlgEquiv.ext fun y => by rw [deg_all hb (deg_pow (deg_of_frb hP hb hN hz hg) m), deg_all hb (deg_pow hz₀ n), mul_comm]
    have := Multiset.mem_map_of_mem (· ^ m) hx
    rw [← system_eigenvalues_pow, inv_pow, e, ← inv_pow, system_eigenvalues_pow, Multiset.mem_map] at this
    obtain ⟨y, hy, e⟩ := this
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) (show m ≠ 0 by omega)).1 ?_
    rw [pow_right_comm, ht, ← norm_pow, ← norm_pow, ← map_pow, ← map_pow, ← e, hl y hy]
  | succ d ih =>
    intro A _ _ _ hd a hN L hL
    obtain ⟨a', _, A₀, e, a1, a2, a3, hF⟩ := fib_holds ka kb l A a d hb hN hd
    obtain ⟨r', h'⟩ := exists_isGaloisRestrictionAlong_localization_away (ka := ka) kb a2
    have := (nice_dvd hN a1 a2).2.2
    have hv : IsScalarTower.toAlgHom ka A (Localization.Away a') a ∣ 1 := (_root_.map_dvd _ a1).trans (isUnit_iff_dvd_one.1 (IsLocalization.Away.algebraMap_isUnit a'))
    obtain ⟨r, h, hr⟩ := exists_isGaloisRestrictionAlong kb (IsScalarTower.toAlgHom ka A₀ _) e hF.2.2.2.1 hF.2.2.2.2.2.1
    obtain ⟨S, hS⟩ := exists_system_ker_eq_iInter_ker fun i => pull (L.get i) r' h'.cont
    have j : FibrationFamilyData ka kb 1 e r S (L.map (pull · r' h'.cont)) := ⟨hP, h1, hC, hk, hF, h, hr,
      fun z hz g hg => M_one.2 ((hS g).2 fun i => M_one.1 (unr_dvd (h'.unr (hL _ (L.get_mem i)).2) hv z hz g hg)), List.forall_mem_map.2 fun X hX => ⟨h'.simple (hL X hX).1, by
        obtain ⟨i, rfl⟩ := List.get_of_mem hX; exact fun g e => (hS g).1 e i⟩⟩
    choose c c0 hc using fun i => j.main hR (ih A₀ a3) (List.mem_map_of_mem (L.get_mem i))
    obtain ⟨m, x, hx⟩ := IsLocalization.Away.surj a' (∏ i, (c i).1)
    have x0 : algebraMap A (Localization.Away a') x ≠ 0 := hx ▸ mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ e => c0 i (Subtype.ext e))
      (pow_ne_zero _ (IsLocalization.Away.algebraMap_isUnit a').ne_zero)
    have ev := fun X hX n z hz => h'.ev hP hb hN hF.2.2.1 hv (hL X hX).2 (n := n) (z := z) hz
    refine ⟨a' * x, mul_ne_zero a2 fun e => x0 (by simp [e]), a1.mul_right _, fun io H X hX => ?_⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hX
    obtain ⟨t, t0, ht⟩ := hc i io fun n hn z hz => by
      rw [← H n hn (z.comp (IsScalarTower.toAlgHom ka A _)) ⟨(mem_PQ_of_dvd hv hz).1, fun _ => hz.2 _⟩, ts, ts, List.map_map]
      exact congrArg (fun x => (io (List.sum x)).im) (List.map_congr_left fun X hX => congrArg Multiset.sum (ev X hX n z hz))
    refine ⟨t, t0, fun n hn z hz g hg => ?_⟩
    have hz' : z ∈ RationalPointsOfBasicOpen ka kb (a' * x) n := ⟨hz, rat_of_frb hg⟩
    rw [← ev_eq hP hb hN (hL _ hX).2 (mem_PQ_of_dvd (a1.mul_right _) hz').1 hg]
    obtain ⟨y, hy, rfl⟩ := (loc_bij a' x n).2.2 hz'
    rw [← ev _ hX n y (mem_PQ_of_dvd (one_dvd _) hy)]
    refine ht.ev hn (mem_PQ_of_dvd ?_ hy).1
    rw [one_mul, ← hx]; exact (Finset.dvd_prod_of_mem (fun i => (c i).1) (Finset.mem_univ i)).mul_right _
end PadicSections.G.FunctionFieldLanglands.GenericPurity
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open GenericPurity
theorem real_of (hP : Pts) (h1 : PushforwardRelDimOne) (hR : Res) (hC : RealC) (hk : WeightZeroRankOne) : Real := by
  intro ka kb _ _ _ l _ A _ _ _ a N R hb hN hL
  have := hN.2.1
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0_of_finiteType (R := ka) (S := A))
  obtain ⟨a', a1, a2, H⟩ := RA_of_nice_of_trdeg_eq hP h1 hR hC hk hb d A hd a hN (List.ofFn R) (List.forall_mem_ofFn_iff.2 hL)
  refine ⟨a', a1, a2, fun io h i => ?_⟩
  obtain ⟨s, s0, hs⟩ := H io (fun n hn z hz => by rw [← h n hn z hz.1, ts, List.map_ofFn, List.sum_ofFn]; rfl) (R i) (List.mem_ofFn.2 ⟨i, rfl⟩)
  exact hs.pure hb s0
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
