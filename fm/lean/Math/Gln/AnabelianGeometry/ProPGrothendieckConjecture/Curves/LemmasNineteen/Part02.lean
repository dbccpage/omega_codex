import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.ValueGroup

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
  {X : CharPTower p} {A : Subring T.KK} {r : A →+* X.E} {ρ : Y.Q →* X.F} (h : p0B T v D x X A r ρ)
include h
theorem derivation_apply_mem_subring (a : A) : D a ∈ A := (h.mem _).2 ⟨(p0_D h.top0A ((h.mem a).1 a.2).2).1.trans ((h.mem a).1 a.2).1, (p0_D h.top0A ((h.mem a).1 a.2).2).2⟩
theorem condition_comap_openSubgroup (U : OpenSubgroup X.F) : IsTowerFrame T v D x (U.toSubgroup.comap ρ) := h.oy (U.comap ρ h.c) (p0_in h _)

theorem exists_logDeriv_reduction_of_fixed (U : OpenSubgroup X.F) {f : T.KK} (hf : f ∈ fx (Qb p) T.af (U.toSubgroup.comap ρ)) : ∃ (a : A) (g : X.E), X.IsFixedBySubgroup₆ U g ∧ a.1 = D f / f ∧ r a = X.d g / g := by
  by_cases f0 : f = 0
  · exact ⟨0, 0, fun _ _ => smul_zero _, by simp [f0], by simp⟩
  obtain ⟨N, ϖ, -, hA, -, hx⟩ := (condition_comap_openSubgroup h U).1.1.2.1 {⟨f, hf⟩}
  obtain ⟨m, e⟩ := (hx f (hA ⟨f, hf⟩ (by simp))).1 f0
  rw [← norm_zpow] at e
  generalize ϖ ^ m = u at e
  have u0 : u ≠ 0 := norm_pos_iff.1 (e ▸ v.pos f0)
  have g1 : v (u⁻¹ • f) = 1 := by rw [Algebra.smul_def, map_mul, h.vc, e, ← norm_mul, inv_mul_cancel₀ u0, norm_one]
  have gL := IntermediateField.smul_mem _ hf (x := u⁻¹)
  let g : A := ⟨_, p0_A h (p0_in h _) gL g1.le⟩
  obtain ⟨c, c1, c2⟩ := p0_div h ⟨_, derivation_apply_mem_subring h g⟩ (b := g) fun z => ((h.ker g).1 z).ne g1
  refine ⟨c, r g, reduction_fixed_of_mem_fixedField h gL, c1.trans ?_, by rw [c2, h.der g ⟨_, derivation_apply_mem_subring h g⟩ rfl]⟩
  change D (u⁻¹ • f) / (u⁻¹ • f) = _
  rw [D.map_smul, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ (by simpa using u0)]

theorem p0_M1 (a1 : G.A1) (U : OpenSubgroup X.F) (a : A) (y : T.KK) (m : y ^ p ∈ fx (Qb p) T.af (U.toSubgroup.comap ρ)) (e : a.1 = p * D y / y) : r a ∈ X.M U := by
  have z : v a < 1 → r a ∈ X.M U := fun l => by
    rw [(h.ker a).2 l]
    exact ⟨⟨0, fun _ _ => smul_zero _, by simp⟩, fun W s _ => by simp⟩
  by_cases y0 : y = 0
  · exact z (by simp [e, y0])
  rcases fixed_by_inertia_or_reducesToRegularForm h.na h.vc s0_holds kummerNormalForm_holds a1 h.auxiliaryFullCondition h.xm h.dx (U.comap ρ h.c) (condition_comap_openSubgroup h U) y0 m with f | ⟨-, g, g1, g0, R⟩
  · refine z ?_
    rw [e, mul_div_assoc]
    exact abv_mul_lt_of_lt_of_le_one (a5_p h.vc) (by rw [map_div₀, div_le_one (v.pos y0)]; exact (p0_D h.top0A fun d i => f d (p0_in h _ i) i).1)
  obtain ⟨b, f, f1, f2, f3⟩ := exists_logDeriv_reduction_of_fixed h U m
  obtain rfl : a = b := Subtype.ext (by rw [e, f2, logDeriv_pow_prime_eq y0])
  refine ⟨⟨f, f1, f3⟩, fun W s u => ?_⟩
  have l : v (a - p * D (y / g) / (y / g)) < 1 := by
    refine (congrArg v ?_).trans_lt ((kummerBound_le (condition_comap_openSubgroup h U).1.1 g1 g0 p).trans_lt (by rw [h.dx, mul_one]; exact a5_p h.vc))
    rw [e, D.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
    ring
  let ξ : A := ⟨_, p0_A h (p0_in h _) R.1 (et_int h.na l ((h.mem a).1 a.2).1)⟩
  rw [(p0_eq h (b := ξ)).2 l]
  obtain ⟨s, s1, rfl⟩ := p0_K h U (b := s) fun γ _ => u.2.1 γ trivial
  obtain ⟨W', P, k⟩ := p0_up h u.1
  rw [h.der s ⟨_, derivation_apply_mem_subring h s⟩ rfl]
  by_cases n : r ⟨_, derivation_apply_mem_subring h s⟩ = 0
  · simp [n]
  obtain ⟨c, c1, c2⟩ := p0_div h ξ n
  exact c2 ▸ (k c).1 (c1 ▸ R.2 W' s P (uniformizer_of_extendsImageOnConstants h P k (p0_in h _) s1 u).1)

theorem aux_of_isInducedByPadicInertia {n : ℕ} (a : Fin n → A) (i : G.IsIndependentModMaximalIdeal (p := p) v fun i => (a i).1) : LinearIndependent X.k fun i => r (a i) := Fintype.linearIndependent_iff.2 fun c hc j => by
  choose b d b1 b2 using fun i => (h.con _).1 ⟨c i, rfl⟩
  have : r (∑ i, b i * a i) = 0 := by simpa only [map_sum, map_mul, b2, Algebra.smul_def] using hc
  rw [h.ker] at this
  refine (map_eq_zero (algebraMap X.k X.E)).1 (b2 j ▸ (h.ker _).2 ?_)
  rw [b1, h.vc]
  refine (i d j).trans_lt ?_
  simpa only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, b1, Algebra.smul_def] using this

theorem exists_logDeriv_reduction_linearIndependent (a1 : G.A1) (U : OpenSubgroup X.F) (pr : HasGenusManyLogForms T v D (U.toSubgroup.comap ρ)) : ∃ (y : Fin ((U.toSubgroup.comap ρ).index * (Y.g - 1) + 1) → T.KK) (a : _ → A),
    (∀ i, y i ≠ 0 ∧ y i ^ p ∈ fx (Qb p) T.af (U.toSubgroup.comap ρ) ∧ (a i).1 = p * D (y i) / y i ∧ r (a i) ∈ X.M U) ∧ LinearIndependent X.k fun i => r (a i) := by
  classical
  obtain ⟨y, y1, y2⟩ := pr
  have y0 : ∀ i, y i ≠ 0 := fun i z => by
    have := y2 (Pi.single i 1) i
    simp [Pi.single_apply, z] at this
    linarith
  choose a g g1 g2 g3 using fun i => exists_logDeriv_reduction_of_fixed h U (y1 i)
  simp only [logDeriv_pow_prime_eq (y0 _)] at g2
  exact ⟨y, a, fun i => ⟨y0 i, y1 i, g2 i, p0_M1 h a1 U _ _ (y1 i) (g2 i)⟩, aux_of_isInducedByPadicInertia h a (by simpa only [g2] using y2)⟩

theorem p0_cnt (U : OpenSubgroup X.F) : Nat.card {l : U.toSubgroup →* Multiplicative (ZMod p) // IsLocallyConstant l} =
    Nat.card {l : U.toSubgroup.comap ρ →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d : U.toSubgroup.comap ρ, d.1 ∈ AuxiliaryGroupSubset T v → l d = 1} := by
  let t := ρ.subgroupComap U.toSubgroup
  have tc : Continuous t := (h.c.comp continuous_subtype_val).subtype_mk _
  have ts : Function.Surjective t := ρ.subgroupComap_surjective_of_surjective _ h.s
  have : CompactSpace (U.toSubgroup.comap ρ) := isCompact_iff_compactSpace.1 (U.isClosed.preimage h.c).isCompact
  refine Nat.card_eq_of_bijective (fun l => ⟨l.1.comp t, l.2.continuous.comp tc, fun d i => by rw [MonoidHom.comp_apply, show t d = 1 from Subtype.ext (h.k.ge i), map_one]⟩)
    ⟨fun l m e => Subtype.ext (MonoidHom.ext (ts.forall.2 fun d => DFunLike.congr_fun (congrArg Subtype.val e) d)), fun l => ?_⟩
  have k := t.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv ts) ⟨l.1, fun d i => l.2.2 d (h.k.le (congrArg Subtype.val i))⟩
  exact ⟨⟨_, (IsLocallyConstant.iff_continuous _).2 ((tc.isClosedMap.isQuotientMap tc ts).continuous_iff.2 (l.2.1.congr fun s => (k s).symm))⟩, Subtype.ext (MonoidHom.ext k)⟩

theorem standing_conditions_hold (a1 : G.A1) (a5 : G.A5) (d1 : G.D1) : X.IsUnramifiedOrdinary := by
  refine ⟨fun c => ?_, fun U => ?_, h.rs.forall.2 fun a => ?_, coordinate_fixed_top₂ h, ?_, h.s.forall.2 fun d => h.rs.forall.2 fun a => ?_, p0_fd h, p0_st h a1, fun U => ?_⟩
  · by_cases c0 : c = 0
    · exact ⟨1, one_ne_zero, by simp [c0, hp.out.ne_zero]⟩
    obtain ⟨a, d, i, j⟩ := (h.con _).1 ⟨c, rfl⟩
    have l := p0_one h (j ▸ (map_ne_zero (algebraMap X.k X.E)).2 c0)
    obtain ⟨ζ, ⟨⟨n, n1, n2⟩, z⟩, -⟩ := (ForallProSigmaSurfaceQuotients.l1_holds p).2.1 d (by rw [← h.vc, ← i, l])
    rw [← h.vc, map_sub, ← i] at z
    obtain ⟨b, -, b1, -⟩ := p0_cst h (c := ζ) (h.vc ζ ▸ et_int h.na z l.le)
    have e : c ^ n = 1 := (algebraMap X.k X.E).injective (by
      rw [map_pow, ← j, (p0_eq h (b := b)).2 (b1 ▸ z), ← map_pow, show b ^ n = 1 from Subtype.ext (by rw [SubmonoidClass.coe_pow, b1, ← map_pow, n2, map_one]; rfl), map_one, map_one])
    refine ⟨n.totient, (Nat.totient_pos.2 (Nat.pos_of_ne_zero fun o : n = 0 => n1 (o ▸ dvd_zero p))).ne', ?_⟩
    rw [pow_eq_pow_mod _ e, Nat.ModEq.pow_totient (hp.out.coprime_iff_not_dvd.2 n1), ← pow_eq_pow_mod _ e, pow_one]
  · rw [← Subgroup.index_comap_of_surjective _ h.s]
    exact Y.pro (U.comap ρ h.c)
  · refine (h.c.isClosedMap.isQuotientMap h.c h.s).isOpen_preimage.1 (Subgroup.isOpen_mono (H₁ := (p0S T a).toSubgroup) (H₂ := (MulAction.stabilizer _ (r a)).comap ρ) (fun d m => ?_) (p0S T a).isOpen)
    exact (h.eqv d a a (Eq.symm m)).symm
  · rw [← h.xx ⟨x, p0_xA h⟩ rfl, h.der _ 1 h.dx, map_one]
  · rw [← h.eqv d a ⟨_, h.act d _ a.2⟩ rfl, h.der _ ⟨_, derivation_apply_mem_subring h _⟩ rfl, h.der a ⟨_, derivation_apply_mem_subring h _⟩ rfl]
    exact h.eqv d _ _ (derivation_act_comm T D (fun a m => ((p0_top h).1.1.2.2.2.2 a m).1) d a)
  obtain ⟨-, pr, cn⟩ := (a5 p Y T v D x h.auxiliaryFullCondition h.na h.vc h.xm h.dx (p0_top h)).2 (U.comap ρ h.c) (p0_in h _)
  obtain ⟨y, m, m1, m2⟩ := exists_logDeriv_reduction_linearIndependent h a1 U pr
  refine ⟨_, ?_, (p0_cnt h U).trans cn, ⟨_, fun i => (m1 i).2.2.2, m2⟩, fun a j ha => ?_⟩
  · obtain ⟨e, he⟩ := Y.pro (U.comap ρ h.c)
    have := Y.sf.1
    exact Nat.succ_le_succ (Nat.mul_pos (he ▸ pow_pos hp.out.pos e) (by omega))
  choose u u1 u2 using fun i => p0_B2 h U (ha i)
  have x1 := p0_x1 h
  have x0 : x ≠ 0 := fun e => by simp [e] at x1
  let t : A := ⟨x, p0_xA h⟩
  have t1 : r t = X.x := h.xx t rfl
  have t0 : r t ≠ 0 := fun z => ((h.ker t).1 z).ne x1
  choose w w1 w2 using fun i => p0_div h (u i) (b := t ^ j) (by rw [map_pow]; exact pow_ne_zero _ t0)
  obtain ⟨c, i, c1, c2, b, b1, b', b2, l⟩ := (d1 p Y T v D x h.auxiliaryFullCondition h.na h.vc h.xm h.dx (U.comap ρ h.c) (condition_comap_openSubgroup h U).1 _ rfl).2 (fun i => w i) j fun i => by
    rw [w1, show ((t ^ j : A) : T.KK) = x ^ j from rfl, mul_div_cancel₀ _ (pow_ne_zero _ x0)]
    exact u1 i
  choose f e f1 f2 using fun i => p0_cst h (c2 i)
  obtain ⟨s, s1, s2⟩ := p0_div h 1 t0
  rw [map_one, one_div, t1] at s2
  obtain ⟨b, rfl, b3⟩ := p0_B1 h U t b1
  obtain ⟨b', rfl, b4⟩ := p0_B1 h U s (c := b') (by rw [s1, OneMemClass.coe_one, one_div]; exact b2)
  refine ⟨e, fun z => ((h.ker (f i)).1 (by rw [f2, z, Pi.zero_apply, map_zero])).ne (by rw [f1, h.vc, c1]), r b, t1 ▸ b3, r b', s2 ▸ b4, ?_⟩
  have := (p0_eq h (a := ∑ i, f i * w i) (b := b + b')).2 (by
    simpa only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, Subring.coe_add, f1, Algebra.smul_def, sub_sub] using l)
  simp only [map_sum, map_mul, map_add, f2, w2, u2, map_pow, t1, mul_div_cancel_left₀ _ (pow_ne_zero j (t1 ▸ t0)), ← Algebra.smul_def] at this
  exact this.symm

theorem regular_of_fixed_of_reduction_mem (ds : G.ResidueDiscLemma) (pa : ∀ W, IsPlaceTrivialOnConstants X.k W → ∃ s, X.IsParameterAtPlace W s) (U : OpenSubgroup X.F) (ξ : A) (m : ξ.1 ∈ fx (Qb p) T.af (U.toSubgroup.comap ρ)) (k : r ξ ∈ X.M U) :
    ReducesToRegularForm v D (fx (Qb p) T.af (U.toSubgroup.comap ρ)) ξ := ⟨m, fun W' s P u => by
  have gd := (condition_comap_openSubgroup h U).1
  obtain ⟨W, w, e⟩ := p0_dn h P
  obtain ⟨z, hz⟩ := pa W w
  obtain ⟨z, z1, rfl⟩ := p0_K h U (b := z) fun γ _ => hz.2.1 γ trivial
  have u0 := (uniformizer_of_extendsImageOnConstants h P e (p0_in h _) z1 hz).1
  obtain ⟨B, t, φ, c, u', ft, b, -⟩ := (ds p Y T v D x h.auxiliaryFullCondition h.na h.vc h.xm h.dx (U.comap ρ h.c) gd).2 W' P
  have vs := (exists_pow_mul_mem_of_gauss_norm h.na (fun a i j => (gd.2.2 W' P a i j).imp fun b l => ⟨c.ge l.1, l.2⟩) t u'.1 φ ft fun a => (b a).2.1).1
  have vd : ∀ s, IsParameterAt (fx (Qb p) T.af (U.toSubgroup.comap ρ)) W' s → v (D s) = 1 := fun s u => by
    have := residueNotPthPower_of_isParameterAt P u' vs u
    rw [(s0_der h.na h.vc gd.1 s u.1 this.2.1).1 this, h.dx, map_one]
  have q : ∀ s, IsParameterAt (fx (Qb p) T.af (U.toSubgroup.comap ρ)) W' s → W'.valuation (D s) = W'.valuation (D t) := fun s u => by
    have := a1_par P gd h.dx u u' (fun o => by simp [o] at vs) (vd _ u') fun a n => let ⟨a', i, _⟩ := (b ⟨a, c.ge n⟩).2.2.2; ⟨a', (a1_lr P (c.le a'.2)).2, i⟩
    rw [map_div₀] at this
    exact eq_of_div_eq_one this
  obtain ⟨f, f1, f2⟩ := p0_div h ξ (b := ⟨_, derivation_apply_mem_subring h z⟩) fun o => ((h.ker _).1 o).ne (vd _ u0)
  have := (e f).2 (by rw [f2, ← h.der z ⟨_, derivation_apply_mem_subring h z⟩ rfl]; exact k.2 W _ hz)
  rw [f1, ← W'.valuation_le_one_iff, map_div₀] at this
  rw [← W'.valuation_le_one_iff, map_div₀, q s u, ← q _ u0]
  exact this⟩

theorem p0_M2 (ds : G.ResidueDiscLemma) (a1 : G.A1) (d1 : G.D1) (li : G.LogarithmicFormsLemma) (pa : ∀ W, IsPlaceTrivialOnConstants X.k W → ∃ s, X.IsParameterAtPlace W s) (U : OpenSubgroup X.F) (pr : HasGenusManyLogForms T v D (U.toSubgroup.comap ρ)) {m : X.E} (k : m ∈ X.M U) :
    ∃ (a : A) (y : T.KK), y ^ p ∈ fx (Qb p) T.af (U.toSubgroup.comap ρ) ∧ a = p * D y / y ∧ r a = m := by
  obtain ⟨f, f1, f2⟩ := k.1
  by_cases f0 : f = 0
  · exact ⟨0, 1, by simp, by simp, by simp [f2, f0]⟩
  obtain ⟨f, f3, rfl⟩ := p0_K h U f1
  obtain ⟨ξ, e, e'⟩ := p0_div h ⟨_, derivation_apply_mem_subring h f⟩ f0
  rw [← h.der f ⟨_, derivation_apply_mem_subring h f⟩ rfl, ← f2] at e'
  subst e'
  obtain ⟨y, a, y1, y2⟩ := exists_logDeriv_reduction_linearIndependent h a1 U pr
  have sm := (condition_comap_openSubgroup h U).1.1
  let F : Fin (_ + 1) → T.KK := Fin.cons f fun i => y i ^ p
  let Z : Fin (_ + 1) → A := Fin.cons ξ a
  have F1 : ∀ i, F i ∈ fx (Qb p) T.af (U.toSubgroup.comap ρ) := Fin.cases f3 fun i => (y1 i).2.1
  have F2 : ∀ i, D (F i) / F i = Z i := Fin.cases e.symm fun i => (logDeriv_pow_prime_eq (y1 i).1).trans (y1 i).2.2.1.symm
  have F3 : ∀ i, r (Z i) ∈ X.M U := Fin.cases k fun i => (y1 i).2.2.2
  have := mt (li p T.KK v D _ Y.odd h.na h.vc x _ F sm h.dx F1) ((d1 p Y T v D x h.auxiliaryFullCondition h.na h.vc h.xm h.dx (U.comap ρ h.c) (condition_comap_openSubgroup h U).1 _ rfl).1 _ fun i =>
    (F2 i).symm ▸ regular_of_fixed_of_reduction_mem h ds pa U _ (F2 i ▸ div_mem (sm.2.2.2.2 _ (F1 i)).1 (F1 i)) (F3 i))
  push Not at this
  obtain ⟨c, c1, i, c2⟩ := this
  have c3 := (h.ker (∑ i, c i * Z i)).2 (by simpa [F2] using c1)
  simp only [map_sum, map_add, map_mul, map_intCast, Fin.sum_univ_succ (n := (U.toSubgroup.comap ρ).index * (Y.g - 1) + 1), Z, Fin.cons_zero, Fin.cons_succ] at c3
  have : CharP X.E p := charP_of_injective_algebraMap (algebraMap X.k X.E).injective p
  have c0 : ¬ (p : ℤ) ∣ c 0 := fun o => c2 (Fin.cases o (fun i => (CharP.intCast_eq_zero_iff X.k p _).1 (Fintype.linearIndependent_iff.1 y2 (fun i => c i.succ) (by
    rw [(CharP.intCast_eq_zero_iff X.E p _).2 o, zero_mul, zero_add] at c3
    simpa only [Algebra.smul_def, map_intCast] using c3) i)) i)
  obtain ⟨w, u, b⟩ := (Nat.prime_iff_prime_int.1 hp.out).irreducible.coprime_iff_not_dvd.2 c0
  have b : (u : X.E) * c 0 = 1 := by simpa using congrArg (Int.cast : ℤ → X.E) b
  refine ⟨∑ i, (-u * c i.succ : ℤ) * a i, ∏ i, y i ^ (-u * c i.succ), ?_, ?_, ?_⟩
  · rw [← Finset.prod_pow]
    refine prod_mem fun i _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    exact zpow_mem (y1 i).2.1 _
  · rw [mul_div_assoc, a5_log D _ y _ fun i => (y1 i).1, Finset.mul_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subring.coe_mul, (y1 i).2.2.1, Subring.coe_intCast, mul_div_assoc, mul_left_comm]
  · simp only [map_sum, map_mul, map_intCast, Int.cast_mul, Int.cast_neg, map_neg, mul_assoc, ← Finset.mul_sum]
    linear_combination (-u : X.E) * c3 + r ξ * b

omit h hp in
theorem p0_of (ds : G.ResidueDiscLemma) (fr : G.TowerFrameLemma) (a1 : G.A1) (a5 : G.A5) (d1 : G.D1) (li : G.LogarithmicFormsLemma) : P0 := by
  intro p hp Y T v D x auxiliaryFullCondition na vc xm dx oy
  obtain ⟨iso, o, -⟩ := fr p Y T v D x auxiliaryFullCondition na vc xm dx oy
  obtain ⟨X, A, r, ρ, h⟩ := p0_ex ⟨auxiliaryFullCondition, na, vc, xm, dx, iso, fun O i => (o O i).1⟩
  have ok := standing_conditions_hold h a1 a5 d1
  refine ⟨X, A, r, ρ, ok, h.mem, h.ker, h.c, h.s, h.k, h.eqv, h.con, fun U m => ⟨p0_M2 h ds a1 d1 li (fun W w => ((p1_holds p X ⊤ hp.out ok).1 W w).1) U (o (U.comap ρ h.c) (p0_in h _)).2, ?_⟩⟩
  rintro ⟨a, y, i, e, rfl⟩
  exact p0_M1 h a1 U a y i e
end ProPGrothendieck.CurveTowers.S
