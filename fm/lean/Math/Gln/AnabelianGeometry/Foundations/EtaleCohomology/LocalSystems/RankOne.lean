import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusPoints.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.RankOne.CharacterLogarithm
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.Main
import Gln.AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.LevelCardinality
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.Rk1A
open GenericPurity FibrationGenerators
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime]
theorem curve (h1 : PushforwardRelDimOne) (hb : Base ka kb l) {A : Type} [CommRing A] [IsDomain A] [Algebra ka A] {a : A} (hN : Nice ka A a) (ht : Algebra.trdeg ka A = 1) (X : LadicGaloisSystem l A)
    (hu : X.Unr kb ka a) (h : ∀ g, (GenericPurity.M X g).trace = X.d) (g) (hg : Geo g) : GenericPurity.M X g = 1 := by
  obtain ⟨io⟩ := padicAlgClEmbedsComplex_holds l inferInstance
  obtain ⟨c, F, c1, -, -, c4⟩ := cu pts_holds h1 hb hN ht
  have e : ∀ g, rt X g = X.d • {1} := fun g => ps_inj (zero_notMem_system_eigenvalues _ _) (fun h => by simpa using Multiset.mem_of_mem_nsmul h) 0 fun n _ => by rw [powerSum_eigenvalues_eq_trace_pow, h, ps_nsmul]; simp
  obtain ⟨T, L, a1, a2, -, a4⟩ := c4 X io 1 one_pos hu fun n _ z _ g _ x hx => by
    rw [e] at hx; simp [Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul hx)]
  obtain ⟨T', L', b1, b2, b3, b4⟩ := c4 _ io 1 one_pos (unr_one a) isPureOfModulus_one
  rw [show (LocalSystemEquidistribution.one l A).cofix (GeometricElements A) = ⊤ from eq_top_iff.2 fun v _ => mem_cofix_iff.2 fun g _ => by rw [M_unit, vecMul_one], finrank_top, Module.finrank_fin_fun] at b1
  change _ = c * 1 at b1
  have := q2 hb
  have hle := (X.cofix (GeometricElements A)).finrank_le
  rw [Module.finrank_fin_fun] at hle
  have := (cntTop (B := T) (C := L) (T := X.d • T') (L := X.d • L') (by positivity) 1 (fun m hm => by
    rw [ps_nsmul, ps_nsmul, ← mul_sub, ← (a4 m hm).2, ← (b4 m hm).2, PointTraceSum, PointTraceSum, mul_finsum_mem]
    refine finsum_mem_congr rfl fun z hz => ?_
    obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ pts_holds hb hN hz
    rw [tr_one' pts_holds hb hN hz, tr_eq pts_holds hb hN hu hz.1 hg, h]; simp) a2 (fun x hx => b2 x (Multiset.mem_of_mem_nsmul hx))
    (fun x hx => b3 x (Multiset.mem_of_mem_nsmul hx)) (by rw [Multiset.card_nsmul, a1, b1]; nlinarith)).1
  rw [this, Multiset.card_nsmul, b1, mul_one, mul_comm] at a1
  have := Submodule.eq_top_of_finrank_eq ((Nat.eq_of_mul_eq_mul_left c1 a1).symm.trans (Module.finrank_fin_fun _).symm)
  exact matrix_ext_vecMul fun v => by rw [vecMul_one]; exact mem_cofix_iff.1 (this ▸ Submodule.mem_top) g hg
theorem all (h1 : PushforwardRelDimOne) (h2 : Res) (hb : Base ka kb l) (d : ℕ) : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A), Nice ka A a → Algebra.trdeg ka A = d → ∀ X : LadicGaloisSystem l A,
    X.Unr kb ka a → (∀ g, (GenericPurity.M X g).trace = X.d) → ∀ g, Geo g → GenericPurity.M X g = 1 := by
  induction d with
  | zero =>
    intro A _ _ _ a hN ht X _ _ g hg
    have := hN.2.1
    have := trdeg_eq_zero_iff.1 (ht.trans Nat.cast_zero)
    have : Finite A := fin_alg hb
    rw [show g = 1 from AlgEquiv.ext fun x => by simpa using deg_all hb (deg0.2 hg) x, map_one]
  | succ d ih =>
    intro A _ _ _ a hN ht X hu h g hg
    obtain ⟨a', _, A₀, e, a1, a2, a3, -, f1, f2, f3, f4, f5, -⟩ := fib_holds ka kb l A a d hb hN ht
    obtain ⟨r0, h0⟩ := exists_isGaloisRestrictionAlong_localization_away (ka := ka) kb a2
    obtain ⟨g, rfl⟩ := h0.surj g
    have hg := (h0.geo g).2 hg
    have hF : PushforwardHypotheses ka kb 1 (pull X r0 h0.cont) e := ⟨hb, f1, f2, f3, f4, f5, unr_dvd (h0.unr hu)
      ((_root_.map_dvd _ a1).trans (isUnit_iff_dvd_one.1 (IsLocalization.Away.algebraMap_isUnit a')))⟩
    have h' : ∀ g, (GenericPurity.M (pull X r0 h0.cont) g).trace = (pull X r0 h0.cont).d := fun g => h (r0 g)
    show GenericPurity.M (pull X r0 h0.cont) g = 1
    generalize pull X r0 h0.cont = Y at *
    obtain ⟨a₀, b1, b2⟩ := h2 ka kb l A₀ _ 1 Y e hF
    obtain ⟨-, -, u, hu0, -⟩ := pt_ex hb b1.1
    obtain ⟨D, _, _, _, f, φ, d1, d2, -, ⟨⟨_, ρ, t1, t2⟩, t0, t3⟩, d3, d4⟩ := b2 u hu0
    change _ = Y.d at t0
    dsimp only at t0
    subst t0
    have t4 : ∀ g, GenericPurity.M ⟨_, ρ, t1, t2⟩ g = GenericPurity.M Y (φ g) := t3
    have := curve h1 hb d1 d2 ⟨_, ρ, t1, t2⟩ (fun z _ g hg => M_one.2 ((t4 g).trans (M_one.1 (hF.2.2.2.2.2.2 _ (by simp) _ (d4 0 z g hg))))) fun g => (congrArg trace (t4 g)).trans (h' _)
    have hc : Y.cofix (ImageFixingElements e) = ⊤ := eq_top_iff.2 fun v _ => mem_cofix_iff.2 fun g hg => by
      obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := d3.ge ⟨g, hg, rfl⟩
      rw [← M_eq, ← e, M_eq, (t4 w).symm.trans (this w hw)]; exact vecMul_one _
    obtain ⟨r, hr, hr'⟩ := exists_isGaloisRestrictionAlong kb (IsScalarTower.toAlgHom ka A₀ _) e f3 f5
    obtain ⟨p⟩ := nonempty_pushforwardCoinvariantData pts_holds h1 hF hr hr'
    have bs := hc ▸ p.bs
    have e1 : ∀ g, (GenericPurity.M p.R0 (r g)).trace = Y.d := fun g => by rw [← bs.tr (p.eq g), traceOnSubmodule_top, h']
    have e2 := p.eq g
    rw [ih A₀ _ p.nice a3 p.R0 p.u0 (hr.surj.forall.2 fun g => by rw [e1, ← e1 1]; simp) _ ((hr.geo g).1 hg)] at e2
    refine matrix_ext_vecMul fun v => ?_
    obtain ⟨y, rfl⟩ := (bs.2 v).1 trivial
    rw [vecMul_vecMul, ← e2]; simp
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.Rk1A
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open GenericPurity FibrationGenerators
theorem weightZeroRankOne_of_pushforward (h1 : PushforwardRelDimOne) (h2 : Res) : WeightZeroRankOne := by
  rintro ka kb _ _ _ l _ A _ _ _ a ⟨_, ρ, c1, c2⟩ hb hN hu (rfl : _ = 1)
  have := hN.2.1
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0_of_finiteType (R := ka) (S := A))
  obtain ⟨la, m, l1, l2, l3, l4⟩ := NrmA.lg (G := FractionFieldGaloisGroup A) ⟨⟨fun g => (ρ g).val 0 0, by simp⟩, fun a b => by simp [mul_apply]⟩ (gm ⟨1, ρ, c1, c2⟩ (0 : Fin 1) (0 : Fin 1))
  have l4 : ∀ g, la g = 0 ↔ (ρ g).val 0 0 ^ m = 1 := l4
  have e : ∀ g, la g = 0 → !![1, la g; 0, 1] = 1 := fun g h => by rw [h, one_fin_two]
  have := Rk1A.all h1 h2 hb d A a hN hd (mk (d := 2) ⟨⟨fun g => !![1, la g; 0, 1], e 1 ((l4 1).2 (by simp))⟩, fun a b => by simp [l3, add_comm]⟩ fun i j => by
    fin_cases i <;> fin_cases j
    exacts [one_mem _, l1, zero_mem _, one_mem _]) (fun z hz g hg => M_one.2 (e g ((l4 g).2 (by simp [show ρ g = 1 from hu z hz g hg]))))
    fun g => show trace !![1, la g; 0, 1] = ((2 : ℕ) : PadicAlgCl l) by simp [one_add_one_eq_two]
  refine Set.Finite.of_finite_image (f := fun x : GL (Fin 1) (PadicAlgCl l) => x.val 0 0) ((Polynomial.nthRoots m (1 : PadicAlgCl l)).toFinset.finite_toSet.subset ?_)
    fun x _ y _ h => Units.ext (Matrix.ext fun i j => by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact h)
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  simpa [Polynomial.mem_nthRoots l2] using (l4 g).1 (congrFun (congrFun (this g hg) (0 : Fin 2)) (1 : Fin 2))
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
