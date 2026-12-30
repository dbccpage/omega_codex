import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.OneField
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
section
open NumberField Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SupportCharacterSeparation
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct Polynomial
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalCoefficients.BaseChangeRankOne (heckeCharCompNorm)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (La Xs isLaurentPolynomialIn_eval isLaurentPolynomialIn_const)
variable {k k' : Fld} [NumberField k] [NumberField k'] {v : AutomorphicTensorProduct.Pl k}
abbrev o1 (k : Fld) [NumberField k] : CF k := cf (Hecke.one k).cusp one_pos
theorem o1_u : (o1 k).f.Unitary := (Hecke.unitary_iff _).2 fun _ => norm_one
theorem localComponent_o1_eq_trivial_character : localComponentClass (o1 k).f v = ch 1 := by
  have e : (Hecke.one k).loc v = 1 := MonoidHom.ext fun a => by rw [Hecke.loc_apply]; rfl
  have := LocalCoefficients.BaseChangeRankOne.one_loc (Hecke.one k) v
  rw [e] at this
  exact LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso (this.iso (LocalCoefficients.BaseChangeRankOne.one_chr 1))
theorem tw_o1 (χ : Chr (ptV k v)) : tw χ (localComponentClass (o1 k).f v) = ch χ := by
  rw [localComponent_o1_eq_trivial_character, twist_charClass]; congr 1; exact MonoidHom.ext fun _ => mul_one _
theorem finprod_const_mul_archimedean_gamma_eq (L : GammaComparisonOverExtensions) (gl : Glob) (h : k ≤ k') {J : Type} [Fintype J] (τ : CF k') (π : J → CF k) (u : τ.f.Unitary)
    (u' : ∀ j, (π j).f.Unitary) (W : IsWeakAutomorphicInduction h {τ} (Finset.univ.val.map π)) : ∃ c : AutomorphicTensorProduct.Pl k → ℂ, (∀ v, c v ≠ 0) ∧
    (∀ᶠ v in cofinite, c v = 1) ∧ (∀ v (χ : Chr (ptV k v)), Continuous χ →
      MeromorphicEq (fun s => ∏ w ∈ ov h v, gam (localComponentClass τ.f w) (ch (cN h w χ)) (ψv w) s)
        fun s => c v * ∏ j, gam (localComponentClass (π j).f v) (ch χ) (ψv v) s) ∧
    ∀ (χ : Hecke k) (x y : ℂ → ℂ) (x' y' : J → ℂ → ℂ), UH χ → RankinSelbergTheory.Gam τ.f ((Hecke.one k').cusp.tw (heckeCharCompNorm h χ)) x y →
      (∀ j, RankinSelbergTheory.Gam (π j).f ((Hecke.one k).cusp.tw χ) (x' j) (y' j)) →
      ∀ s, (∏ᶠ v, c v) * x s * ∏ j, y' j s = (∏ j, x' j s) * y s := by
  obtain ⟨c, c0, c1, c2, c3⟩ := L k Unit J (fun _ => @UnitaryCuspFormPair.mk k k' _ h τ (o1 k') u o1_u) (fun j => pr (o1 k) (π j) o1_u (u' j)) (by
    filter_upwards [W, sat_one gl (k := k), (eventually_iff_forall_placesOver (h := h)).1 (sat_one gl (k := k'))] with v e o o'
    have t : ∀ s : Multiset ℂ, tens s {1} = s := tens_one
    rw [Fintype.prod_unique]
    simp only [eul_mu (pr _ _ _ _), inducedTensorSatakeClass_pair, o, t]
    simp only [← mem_placesOver₆, finprod_mem_finset_eq_prod] at e
    refine (Finset.prod_congr rfl fun w hw => ?_).trans (e.symm.trans (Polynomial.funext fun X => ?_))
    · show expand ℂ _ (AutomorphicTensorProduct.eulerPolynomial₂ (tens _ (sat ((Hecke.one k').cusp.loc w)))) = _
      rw [o' w hw, t, satI, Multiset.singleton_bind]
    · simp only [ev_eul, eval_prod, satI, ev_bind, Multiset.map_map]; rfl)
  refine ⟨c, c0, c1, fun v χ cχ => ?_, fun χ x y x' y' uχ H H' s => ?_⟩
  · have := c2 v χ cχ
    simp only [Fintype.prod_unique, gamma_pr_eq_gamma_localComponent, tw_o1] at this
    refine (MeromorphicEq.of_eq fun s => Finset.prod_congr rfl fun w _ => ?_).trans this
    rw [← tw_o1]
  · simpa using c3 χ (fun _ => x) (fun _ => y) x' y' uχ (fun _ => H) (fun j => by
      show RankinSelbergTheory.Gam (π j).f ((Hecke.one k).cusp.tw (heckeCharCompNorm (le_refl k) χ)) _ _
      rw [heckeCharCompNorm_refl]; exact H' j) s
theorem laurent_mono {f} : LocalHarmonicAnalysis.Ja.Mono v f → La v f := fun ⟨c, m, _, e⟩ => ⟨C c * X ^ (m + (-m).toNat).toNat, (-m).toNat, fun s => by
  rw [e, eval_mul, eval_C, eval_pow, eval_X, ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (a := m + _) (by omega),
    zpow_add₀ (LocalHarmonicAnalysis.MirabolicRankinSelberg.residueCardNegPow_ne_zero s), Xs, ← Complex.cpow_int_mul _ m, mul_neg, mul_assoc]⟩
theorem evalQPow_injective {P Q : ℂ[X]} (h : ∀ s, evq v P s = evq v Q s) : P = Q := by
  by_contra e
  obtain ⟨s, hs⟩ := exists_evq_ne_zero (v := v) (sub_ne_zero.2 e)
  exact hs (by rw [evq, eval_sub]; exact sub_eq_zero.2 (h s))
theorem dvd_of {f g : ℂ → ℂ} {P Q : ℂ[X]} (a : La v f) (b : La v g) (e : ∀ s, f s * evq v P s = g s * evq v Q s)
    (z : ∀ s, evq v P s = 0 → g s ≠ 0) (p : P.eval 0 = 1) : P ∣ Q := by
  obtain ⟨A, n, a⟩ := a
  obtain ⟨B, m, b⟩ := b
  have : A * X ^ m * P = B * X ^ n * Q := evalQPow_injective (v := v) fun s => by
    have := e s
    simp only [evq, eval_mul, eval_pow, eval_X] at *
    rw [← show _ = A.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) from a s, ← show _ = B.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) from b s, Xs]
    linear_combination ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ n * ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ m * this
  refine IsCoprime.dvd_of_dvd_mul_left (y := B * X ^ n) ?_ (this ▸ dvd_mul_left _ _)
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun x => or_iff_not_imp_left.2 fun h => ?_
  rw [not_not, coe_aeval_eq_eval] at h
  obtain ⟨s, rfl⟩ := ex_s v (c := x) (by rintro rfl; rw [p] at h; exact one_ne_zero h)
  rw [coe_aeval_eq_eval, eval_mul, eval_pow, eval_X, ← show _ = B.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) from b s]
  exact mul_ne_zero (mul_ne_zero (z s h) (pow_ne_zero _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.residueCardNegPow_ne_zero s))) (pow_ne_zero _ (qPow_ne_zero _ _))
theorem eq_of_dvd {P Q : ℂ[X]} (a : P ∣ Q) (b : Q ∣ P) (p : P.eval 0 = 1) (q : Q.eval 0 = 1) : P = Q := by
  obtain ⟨u, rfl⟩ := associated_of_dvd_dvd a b
  obtain ⟨r, -, e⟩ := Polynomial.isUnit_iff.1 u.isUnit
  rw [← e, eval_mul, p, eval_C, one_mul] at q
  rw [← e, q, C_1, mul_one]
theorem read_off {P Pd Q Qd : ℂ[X]} {ε ε' : ℂ → ℂ} (t : ℝ) (a : La v ε) (a' : La v ε') (n : ∀ s, ε s ≠ 0) (n' : ∀ s, ε' s ≠ 0)
    (c : Continuous ε) (c' : Continuous ε') (p : P.eval 0 = 1) (pd : Pd.eval 0 = 1) (q : Q.eval 0 = 1) (qd : Qd.eval 0 = 1)
    (z : ∀ s : ℂ, t ≤ s.re → evq v P s ≠ 0 ∧ evq v Q s ≠ 0) (z' : ∀ s : ℂ, s.re ≤ t → evq v Pd (1 - s) ≠ 0 ∧ evq v Qd (1 - s) ≠ 0)
    (e : MeromorphicEq (fun s => ε s * evq v P s / evq v Pd (1 - s)) fun s => ε' s * evq v Q s / evq v Qd (1 - s)) :
    P = Q ∧ Pd = Qd ∧ ε = ε' := by
  have r := fun {P : ℂ[X]} (h : P.eval 0 = 1) => (ent_evq_of_eval_zero_eq_one (v := v) h).refl 1
  have l := fun P : ℂ[X] => LocalHarmonicAnalysis.MirabolicRankinSelberg.La.refl (v := v) (isLaurentPolynomialIn_eval P)
  have e1 : ∀ s, ε s * evq v Qd (1 - s) * evq v P s = ε' s * evq v Pd (1 - s) * evq v Q s := congrFun (MeromorphicEq.eq_of_cont (by
      filter_upwards [e, (r pd).mer.ne, (r qd).mer.ne] with s h h1 h2
      linear_combination (div_eq_div_iff h1 h2).1 h)
    ((c.mul (r qd).1.continuous).mul (differentiable_eval_qpow₂ P).continuous) ((c'.mul (r pd).1.continuous).mul (differentiable_eval_qpow₂ Q).continuous))
  obtain rfl : P = Q := eq_of_dvd
    (dvd_of (a.mul (l Qd)) (a'.mul (l Pd)) e1 (fun s h => mul_ne_zero (n' s) (z' s (le_of_not_ge fun k => (z s k).1 h)).1) p)
    (dvd_of (a'.mul (l Pd)) (a.mul (l Qd)) (fun s => (e1 s).symm)
      (fun s h => mul_ne_zero (n s) (z' s (le_of_not_ge fun k => (z s k).2 h)).2) q) p q
  have e2 : ∀ s, ε s * evq v Qd (1 - s) = ε' s * evq v Pd (1 - s) := congrFun ((MeromorphicEq.cancel_right (ent_evq_of_eval_zero_eq_one p).mer
    (MeromorphicEq.of_eq e1)).eq_of_cont (c.mul (r qd).1.continuous) (c'.mul (r pd).1.continuous))
  have e3 : ∀ s, ε (1 - s) * evq v Qd s = ε' (1 - s) * evq v Pd s := fun s => by simpa using e2 (1 - s)
  obtain rfl : Qd = Pd := eq_of_dvd (dvd_of a.refl a'.refl e3 (fun s _ => n' _) qd)
    (dvd_of a'.refl a.refl (fun s => (e3 s).symm) (fun s _ => n _) pd) qd pd
  exact ⟨rfl, rfl, (MeromorphicEq.cancel_right (r qd).mer (MeromorphicEq.of_eq e2)).eq_of_cont c c'⟩
theorem localData_iff_classRankinSelbergData (gl : Glob) {π : CF k} {χ : Chr (ptV k v)} (c : Continuous χ) {P Pd ε} :
    HasPairLAndEpsilonFactors (π.f.loc v) (LocalCoefficients.chr (ptV k v) χ) (ψv v) P Pd ε ↔ G.IsClassRankinSelbergData (ψv v) (localComponentClass π.f v) (ch χ) P Pd ε := by
  obtain ⟨a, b, g, -⟩ := gl _ _ π.f v π.2
  exact ⟨fun L => ⟨_, _, _, _, ⟨π.2, a, b⟩, ⟨one_pos, good_chr c, (generic_class_iff_generic (good_chr c)).1 ((cuspidal_charClass c).gp g)⟩, rfl, rfl, L⟩,
    G.IsClassRankinSelbergData.any a (good_chr c)⟩
theorem zeros (gl : Glob) (ex : LocalExponentBounds) {π : CF k} (u : π.f.Unitary) {ξ : Chr (ptV k v)} (c : Continuous ξ)
    (uξ : ∀ a, ‖(ξ a : ℂ)‖ = 1) {z P Pd ε} (d : G.IsClassRankinSelbergData (ψv v) (localComponentClass π.f v) (ch (ξ * nu _ z)) P Pd ε) (s : ℂ) :
    (1 / 2 - z.re ≤ s.re → evq v P s ≠ 0) ∧ (s.re ≤ 1 / 2 - z.re → evq v Pd (1 - s) ≠ 0) := by
  have := d.tw (χ := 1) (χ' := nu _ (-z)) (z := -z) (MonoidHom.ext fun _ => one_mul _) continuous_const (nu_cont _)
  rw [tw_one, twist_charClass, show nu _ (-z) * (ξ * nu _ z) = ξ from MonoidHom.ext fun a => by
    rw [nu_neg]; exact inv_mul_cancel_comm_assoc _ _] at this
  have k := (ex k _ π.f v π.2 u).2.2 ξ _ _ _ c uξ ((localData_iff_classRankinSelbergData gl c).2 this)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (k (s + z) (by rw [Complex.add_re]; linarith)).1
    replace this := (Ld.evalQPowNeg_shift (v := v) _ _ _).symm.trans_ne this
    rwa [add_neg_cancel_right] at this
  · have := (k (1 - s - z) (by simp only [Complex.sub_re, Complex.one_re]; linarith)).2
    replace this := (Ld.evalQPowNeg_shift (v := v) _ _ _).symm.trans_ne this
    rwa [neg_neg, sub_add_cancel] at this
end BaseChangeAndInduction.SupportCharacterSeparation
end
end
section
open NumberField Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open SupportCharacterSeparation WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct Polynomial
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (La Xs isLaurentPolynomialIn_eval isLaurentPolynomialIn_const)
theorem g1I (L : GammaComparisonOverExtensions) (gl : Glob) : G1I := by
  intro k k' _ _ d s σ η C _ τ A u uA W
  have e : Finset.univ.val.map (fun i : A.ToType => (i : CF k)) = A := Multiset.map_univ_coe A
  have p : ∀ f : CF k → ℂ, (A.map f).prod = ∏ i : A.ToType, f i := fun f => by
    rw [← e, Multiset.map_map, e]; rfl
  obtain ⟨c, c0, c1, c2, c3⟩ := finprod_const_mul_archimedean_gamma_eq L gl C.le τ (fun i : A.ToType => (i : CF k)) u (fun i => uA _ Multiset.coe_mem) (e.symm ▸ W)
  simp only [p]
  exact ⟨c, c0, c1, c2, fun χ x y x' y' uχ H H' => c3 χ x y _ _ uχ H fun i => H' _ Multiset.coe_mem⟩
theorem g1B (L : GammaComparisonOverExtensions) (gl : Glob) (p1 : P1) : G1B := by
  intro k k' _ _ d s σ η C hd a T ua uT W
  have uη := LocalBaseChange₃.isUnitaryHeckeCharacter_of_cyclic C hd.ne_zero
  have up : ∀ j : ℕ, UH (η.pow j) := fun j x => by simp [Hecke.pow, uη x]
  have t := fun v (j : ℕ) => (gl _ _ a.f v a.2).2.2.2.2.2.2.2.1 (η.pow j)
  obtain ⟨w₀⟩ : Nonempty (AutomorphicTensorProduct.Pl k) := ⟨(WeilDeligneTheory.ptP k inferInstance _ (Ideal.exists_maximal Zb).choose_spec).v⟩
  have u1 : AutomorphicTensorProduct.Unit {a} := fun _ h => Multiset.mem_singleton.1 h ▸ ua
  have u2 : AutomorphicTensorProduct.Unit {T} := fun _ h => Multiset.mem_singleton.1 h ▸ uT
  have W' := ((p1 k k' d s σ η C hd {a} {a} {T} {T} u1 u1 u2 u2).1 W).2.2.2.2
  obtain ⟨c, c0, c1, c2, c3⟩ := finprod_const_mul_archimedean_gamma_eq L gl C.le T (fun j : Fin d => cf (a.f.tw (η.pow (j : ℕ))) a.2) uT
    (fun j => (t w₀ j).2 (up j) ua) (by
      convert W' using 1
      rw [twistOrbitSum, Finset.sum_range]
      exact (Multiset.bind_singleton _ _).symm)
  refine ⟨c, c0, c1, fun v χ cχ => (c2 v χ cχ).trans (MeromorphicEq.of_eq fun s => ?_), fun χ x y x' y' uχ H H' s => ?_⟩
  · rw [Finset.prod_range]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    obtain ⟨a1, a2, g⟩ := pos gl a v
    rw [(t v j).1, gam_tw_move g (continuous_heckeChar_localChar _ v) a1 (cuspidal_charClass cχ).pos a2 ((cuspidal_charClass cχ).gp g), twist_charClass, localCharacter_npow]
    congr 2
    exact MonoidHom.ext fun _ => mul_comm _ _
  · rw [Finset.prod_range, Finset.prod_range]
    exact c3 χ x y _ _ uχ H (fun j => H' j j.2) s
theorem g1L (gl : Glob) (ex : LocalExponentBounds) : G1L := by
  intro k k' _ _ d s σ η C _ v w hw τ A c u uA H χ P Pd ε Q Qd ε' cχ L L'
  have e : und C.le w = v := mem_placesOver₆.1 (hw ▸ Finset.mem_singleton_self w)
  have H := H χ cχ
  have D := (localData_iff_classRankinSelbergData gl (continuous_compNorm e cχ)).1 L
  have D' := fun π m => (localData_iff_classRankinSelbergData gl cχ).1 (L' π m)
  have g := (pos gl τ w).2.2
  have m := D.mer g
  obtain ⟨z, ξ, n, n0, cξ, hn, rfl⟩ := fin_char cχ
  have uξ : ∀ a, ‖(ξ a : ℂ)‖ = 1 := fun a => Complex.norm_eq_one_of_pow_eq_one (n := n)
    (by rw [← Units.val_pow_eq_pow_val, hn]; rfl) n0.ne'
  have Z := zeros gl ex u (continuous_compNorm e cξ) (norm_characterCompNorm_eq_one uξ) (z := z) (by rw [← compNorm_absValuePow e, ← compNorm_mul₂]; exact D)
  have Z' := fun π m => zeros gl ex (uA π m) cξ uξ (D' π m)
  have c0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨s, a, b⟩ := ((ev_cod.1 m.ne 0).and (meromorphicEq_iff.1 H 0)).exists
    exact a (b.trans (zero_mul _))
  have x : ∀ R s, evq v (expand ℂ (fd C.le w) R) s = evq w R s := fun R s => by
    subst e; simp only [evq, expand_eval, qv_cpow_eq_qv_placeUnder_cpow_pow C.le w]
  have y : ∀ (R : CF k → ℂ[X]) s, evq v (A.map R).prod s = (A.map fun π => evq v (R π) s).prod := fun R s => by
    simp only [evq, eval_multiset_prod, Multiset.map_map, Function.comp]
  have x0 : ∀ R : ℂ[X], R.eval 0 = 1 → (expand ℂ (fd C.le w) R).eval 0 = 1 := fun R h => by
    rw [expand_eval, zero_pow (fd_pos _ w).ne', h]
  have y0 : ∀ R : CF k → ℂ[X], (∀ π ∈ A, (R π).eval 0 = 1) → (A.map R).prod.eval 0 = 1 := fun R h => by
    rw [eval_multiset_prod, Multiset.map_map]; exact Multiset.prod_eq_one (Multiset.forall_mem_map_iff.2 h)
  have m1 : LocalHarmonicAnalysis.Ja.Mono v ε := by
    obtain ⟨a, f, a0, h⟩ := (G.IsClassRankinSelbergData.mono g D :)
    refine ⟨a, fd C.le w * f, a0, fun s => (h s).trans ?_⟩
    subst e
    refine congrArg _ ((qv_cpow_eq_qv_placeUnder_cpow_pow C.le w _).trans ?_)
    rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
  have m2 : ∀ B : Isob k, (∀ π ∈ B, LocalHarmonicAnalysis.Ja.Mono v (ε' π)) → LocalHarmonicAnalysis.Ja.Mono v fun s => c * (B.map fun π => ε' π s).prod := fun B h => by
    induction B using Multiset.induction_on with
    | empty => exact ⟨c, 0, c0, by simp⟩
    | cons π B ih =>
      obtain ⟨a, f, a0, e⟩ := h π (Multiset.mem_cons_self _ _)
      obtain ⟨b, f', b0, e'⟩ := ih fun π m => h π (Multiset.mem_cons_of_mem m)
      refine ⟨a * b, f + f', mul_ne_zero a0 b0, fun s => ?_⟩
      beta_reduce at e' ⊢
      rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, e', e, Int.cast_add, add_mul, qPow_neg_add]; ring
  have m3 := m2 A fun π m => (G.IsClassRankinSelbergData.mono (pos gl π v).2.2 (D' π m) :)
  obtain ⟨r1, r2, r3⟩ := read_off (v := v) (1 / 2 - z.re) (laurent_mono m1) (laurent_mono m3) m1.ne m3.ne
    (G.mono_diff (x := ptV k v) m1).continuous (G.mono_diff (x := ptV k v) m3).continuous
    (x0 P D.one.1) (x0 Pd D.one.2) (y0 Q fun π m => (D' π m).one.1) (y0 Qd fun π m => (D' π m).one.2)
    (fun s h => ⟨x P s ▸ (Z s).1 h, y Q s ▸ Multiset.prod_ne_zero fun m => by
      obtain ⟨π, m, e⟩ := Multiset.mem_map.1 m; exact (Z' π m s).1 h e⟩)
    (fun s h => ⟨x Pd _ ▸ (Z s).2 h, y Qd _ ▸ Multiset.prod_ne_zero fun m => by
      obtain ⟨π, m, e⟩ := Multiset.mem_map.1 m; exact (Z' π m s).2 h e⟩) (by
      refine (MeromorphicEq.of_eq fun s => ?_).trans (H.trans (MeromorphicEq.of_eq fun s => ?_))
      · rw [x, x]; exact (congrFun (G.IsClassRankinSelbergData.gam g D) s).symm
      · rw [y, y, mul_assoc, mul_div_assoc, ← Multiset.prod_map_mul, ← Multiset.prod_map_div]
        exact congrArg (c * ·.prod) (Multiset.map_congr rfl fun π m => congrFun (G.IsClassRankinSelbergData.gam (pos gl π v).2.2 (D' π m)) s))
  exact ⟨fun s => by rw [← x, r1, y], fun s => by rw [← x, r2, y], congrFun r3⟩
end BaseChangeAndInduction
end
end
