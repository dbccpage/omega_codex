import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.TateFactorOrders
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.PartialSums
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergPoles.SeparationOfVariables
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanTemperednessViaPoles
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl TemperednessPoleOrders
open CMBaseChange (Gd Tp IsTemperedAlmostEverywhere₃ IsTensorAtGoodPlaces)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ}
theorem one_lt {p : CF k} (up : p.f.Unitary) {w : CP k} {ν : ℝ} (e : Ext ν (p.f.parC w)) (h0 : 0 < ν) : 1 < p.rk := by
  by_contra c
  have r : p.rk = 1 := le_antisymm (not_lt.1 c) p.2
  have L := (LocalHarmonicAnalysis.locAll.2.1 k _ p.f).2 w
  have b := RankinSelbergTheory.UnitaryExponents.msC up w ((L.1 _).2 rfl) _ e.1
  rw [r] at b
  simp only [Nat.cast_one, sub_self, zero_div, Complex.neg_re, Complex.ofReal_re, abs_neg] at b
  exact absurd b (not_le.2 (abs_pos.2 h0.ne'))
theorem vanishing_of_rank_lt (I : In) (pg : RankinSelbergTheory.PoleAnalysis.PoleG2) {ρ π : CF k} (uρ : ρ.f.Unitary) (u : π.f.Unitary) (r : 1 < π.rk) (lt : π.rk < ρ.rk) {w : CP k} {x y : ℂ}
    (a : 0 < od x (ρ.f.parC w)) (b : 0 < od y (π.f.parC w)) : Van ρ π (x + y) := by
  obtain ⟨P, Pd, ε, JF⟩ := Ar.exists_jpss_factors I ρ.f π.f ρ.2 π.2
  obtain ⟨f, d, -, lf⟩ := (I.ent k _ _ ρ.f π.f P Pd ε ρ.2 π.2 uρ u JF).1 fun t ⟨h, _⟩ => by omega
  obtain ⟨l, z, i, o⟩ := ind_ex ρ.f
  obtain ⟨l', z', i', o'⟩ := ind_ex π.f
  exact ⟨P, Pd, ε, f, JF, d, lf, pg k _ _ ρ.f π.f _ _ _ _ _ _ _ _ w x y P Pd ε f r lt uρ u i i'
    (by rw [o]; exact_mod_cast a) (by rw [o']; exact_mod_cast b) JF d lf⟩
theorem false_of_complex_exponent_lt_half (C : Core) (it : WeakTensorInfinitesimalCharacter) (pg : RankinSelbergTheory.PoleAnalysis.PoleG2) (nv : UnitaryWhittaker.NonVanS) (B : Base k) {p : CF k} (up : p.f.Unitary) (tp : IsTemperedAlmostEverywhere₃ {p})
    (sp : ∀ v, Split v ∨ SphI {p} v) {w : CP k} {ν : ℝ} (e : Ext ν (p.f.parC w)) (h0 : 0 < ν) (h1 : ν < 1 / 2) : False := by
  have I := C.gl
  have r1 : 1 < p.rk := one_lt up e h0
  have O := own C
  obtain ⟨J, j1, j2⟩ : ∃ J : ℕ, (J + 1) * ν < 1 / 2 ∧ 1 / 2 ≤ (J + 2) * ν := by
    have ex : ∃ J : ℕ, 1 / 2 ≤ (J + 2) * ν := by
      obtain ⟨J, h⟩ := exists_nat_ge (1 / ν)
      exact ⟨J, by rw [div_le_iff₀ h0] at h; linarith⟩
    refine ⟨_, ?_, Nat.find_spec ex⟩
    rcases h : Nat.find ex with _ | j
    · simpa using h1
    · have := Nat.find_min ex (m := j) (by omega)
      push_cast; linarith
  have e' : Ext ν (pE {p} w.1.embedding) := by rwa [embeddingParameter_eq_bind_complexParameter, Multiset.singleton_bind]
  choose P uP rP gP hY using pows C it B up tp e'
  have tG := CMBaseChange.temperedAtGoodPlaces_holds C k B {p} (unit_one.2 up) (Set.infinite_of_finite_compl tp)
  have fn : {v | ¬ SphI {p} v}.Finite := sph_ev I {p}
  obtain ⟨u, su, gu⟩ : ∃ u : AutomorphicTensorProduct.Pl k, Split u ∧ Gd {p} u := by
    obtain ⟨u, a, b⟩ := ((O.fl.split k k k le_rfl le_rfl).2.2.2.2.2.1.sdiff (eventually_godementSections I {p})).nonempty
    exact ⟨u, a, by simpa using b⟩
  obtain ⟨n, _, a1, a2, a3, w2⟩ := w2' C O (p.rk ^ (J + 2)) 0
  have mem : ∀ v, v ∈ insert u fn.toFinset ↔ v = u ∨ ¬ SphI {p} v := fun v => by simp
  obtain ⟨T, t1, t2, t3, -, w2⟩ := w2 k (hull (insert u fn.toFinset)) ∅ u B (split_hull fun v m => by
      rcases (mem v).1 m with rfl | m
      · exact su
      · exact (sp v).resolve_right m)
    (cst_hull _) (mem_hull.2 (.inl ((mem u).2 (.inl rfl)))) (by simp) (by simp [CSt]) (.inl (hilbertNinetyBaseFields_holds C O k B))
  have out : ∀ v ∉ T.S, SphI {p} v := fun v h => by
    by_contra m; exact h (t1 (mem_hull.2 (.inl ((mem v).2 (.inr m)))))
  have out' : ∀ v ∉ T.S, Gd {p} v := fun v h => ⟨out v h, out _ fun m => h (conjPlace_conjPlace₂ v ▸ T.cst _ m)⟩
  have sP := fun j v h => gP j v (out' v h)
  have tP0 : ∀ j v, Gd {p} v → ∀ α ∈ satI (P j) v, ‖α‖ = 1 := fun j v g => by
    rw [(gP j v g).2]; exact norm_eq_one_of_mem_multisetTensorPow (by simpa only [isobaric_satake_singleton] using (tG v g).2) _
  have tP := fun j v h => tP0 j v (out' v h)
  obtain ⟨κ, nv⟩ := nv k B.1 n T (P (J + 1)) a2 a3 (uP _) ((rP _).trans_le a1) fun v h => ⟨(sP _ v h).1.1, tP _ v h⟩
  obtain ⟨l, hl, -⟩ := w2 κ
  obtain ⟨χ, τ, hχ, t, nv⟩ := nv l (fun φ => (hl φ).2) ((J + 2) * ν - 1 / 2) (by linarith) (by linarith)
  have uχ := Ar.unitary_hecke_of_finite_order hχ
  obtain ⟨z, tz⟩ := id t
  obtain ⟨A, hA⟩ := CMBaseChange.t1n I (finalT1 C) k B (P J) {cfT τ}
  have W := weakTensor_of_isTensorAtGoodPlaces I hA
  have uA := O.b7 k B.1 u _ _ (P J) A (cfT τ) (z u) a3 t3 (uP J) tz.1 (tz.2.2.2 u t2)
    (unitarySupport_isobaric_of_satake_norm_one I.glob (gP J u gu).1.1 (tP0 J u gu)) W
  have oS : ∀ᶠ v in cofinite, v ∉ T.S := T.S.eventually_cofinite_notMem
  have pn : p.rk < 2 * n + 1 := by
    have : p.rk ≤ p.rk ^ (J + 2) := Nat.le_self_pow (by omega) _
    omega
  have nA : ∀ a ∈ A, p.rk < a.rk := fun a m => pn.trans_le (Nat.le_of_dvd a.2 (uA.2 a m))
  obtain ⟨Y, sY, eY⟩ := hY J
  obtain ⟨Z, sZ, eZ⟩ := sim_tau tz.2.2.1 (fun φ => (hl φ).1) w.1.embedding
  have o := (eY.tn eZ).pos (by linarith)
  rw [← ((sim_pE_tn_of_WTen it (uP J) (unit_one.2 tz.1) uA.1 W _).trans (sY.tn sZ)).od, embeddingParameter_eq_bind_complexParameter] at o
  obtain ⟨ρ, mρ, o⟩ := exists_od_pos_of_od_bind_pos o
  have V := vanishing_of_rank_lt I pg (ρ := cf (ρ.f.tw χ) ρ.2) (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ uχ (uA.1 ρ mρ)) up r1 (nA ρ mρ)
    (by rwa [← complexParameter_twist_eq_self _ hχ] at o) (e.pos h1)
  have lt : ∀ y ∈ P (J + 1), y.rk < 2 * n + 1 := fun y m => by
    have : y.rk ≤ rank (P (J + 1)) := Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ m)
    rw [rP] at this
    have : p.rk ^ (J + 1 + 1) ≤ n := a1
    omega
  obtain ⟨y', my', H⟩ := transfer I (A := twI χ A) (Y := twI χ (P (J + 1))) (c := cfT τ) (Ar.unit_tw uχ uA.1)
    (Ar.unit_tw uχ (uP _)) up tz.1 (Multiset.forall_mem_map_iff.2 fun y m => (nA y m).ne')
    (Multiset.forall_mem_map_iff.2 fun y m => (lt y m).ne) (by
      filter_upwards [isobaric_satake_twist_eventually_eq I χ A, isobaric_satake_twist_eventually_eq I χ (P (J + 1)), W, oS] with v e1 e2 e3 m
      rw [e1, e2, e3, (sP _ v m).2, (sP _ v m).2, isobaric_satake_singleton, multisetTensorPow.eq_2 _ (J + 1), Sl.tens_map, Sl.tens_map,
        tens_assoc (sat (p.f.loc v)), Sl.tens_comm]) (Multiset.mem_map_of_mem _ mρ) V
  obtain ⟨y, my, rfl⟩ := Multiset.mem_map.1 my'
  have uy := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ uχ (uP _ y my)
  obtain ⟨Q, Qd, ε, JF⟩ := Ar.exists_jpss_factors I (y.f.tw χ) τ y.2 (Nat.succ_pos _)
  obtain ⟨g, d, -, lf⟩ := (I.ent k _ _ _ τ Q Qd ε y.2 (Nat.succ_pos _) uy tz.1 JF).1 fun t ⟨h, _⟩ => (lt y my).ne h
  rcases H Q Qd ε g JF d lf with h | ⟨v, h⟩
  · refine nv y my Q Qd ε g (fun v => Ar.le_symm I y.2 (Nat.succ_pos _) v (JF v)) d lf ?_
    rw [← h]; congr 1; push_cast; ring
  by_cases m : v ∈ T.S
  · refine evq_ne_zero_of_cuspidal_of_rank_lt I y.2 (lt y my) ?_ (JF v) _ h
    rcases Types.mem_S.1 m with a | a
    · exact t.cu a
    · have := ((I.twC k n T l τ z τ z tz tz).2 _ a).2.1
      rwa [conjPlace_conjPlace₂] at this
  · exact nz_sph I y.2 (Nat.succ_pos _) tz.1 uχ ((sP _ v m).1.1 y my)
      (fun α e => tP _ v m α (Multiset.mem_bind.2 ⟨y, my, e⟩)) (JF v)
      (by rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]; linarith) h
end ArchimedeanWhittakerTheory.ArchimedeanTemperednessViaPoles
end
end
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanTemperednessViaPoles
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl TemperednessPoleOrders
open CMBaseChange (Gd Tp IsTemperedAlmostEverywhere₃ IsTensorAtGoodPlaces)
variable {k : Fld} [NumberField k] [IsCMField k]
theorem core1b (C : Core) (it : WeakTensorInfinitesimalCharacter) (pg : RankinSelbergTheory.PoleAnalysis.PoleG2) (nv : UnitaryWhittaker.NonVanS) (B : Base k) {p : CF k} (up : p.f.Unitary) (tp : IsTemperedAlmostEverywhere₃ {p})
    {w : CP k} {ν : ℝ} (e : Ext ν (p.f.parC w)) (h0 : 0 < ν) (h1 : ν < 1 / 2) : False := by
  have I := C.gl
  have fn : {v | ¬ SphI {p} v}.Finite := sph_ev I {p}
  have gk : GalOver k k := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  obtain ⟨k₁, _, _, s, σ, ξ, D, ok, -, hB, -⟩ := fl.quad k k fn.toFinset ∅ B.1 inferInstance gk
  have T0 : Tower ∅ k k₁ := Tower.step k k k₁ 2 s σ ξ D (Tower.refl k) Nat.prime_two ok.1 fun v =>
    (ok.2 v).elim Or.inl fun u => Or.inr (Or.inr ⟨u, Set.disjoint_empty _⟩)
  have B₁ : Base k₁ := (fl.tower _ k k₁ T0).2.2.2.2 B
  have u1 := unit_one.2 up
  obtain ⟨A, uA, W, -⟩ := I.bc k k₁ 2 s σ ξ D Nat.prime_two B.1 ok.1 {p} u1
  have L := ((I.locS k k₁ 2 s σ ξ D Nat.prime_two B.1 ok.1 {p} A u1 uA).2 W).2
  obtain ⟨φ, hφ⟩ := ex_emb D.le w.1.embedding
  have E := I.arch.2 k k₁ 2 s σ ξ D Nat.prime_two ‹_› {p} A u1 uA W φ
  rw [hφ, embeddingParameter_eq_bind_complexParameter, Multiset.singleton_bind] at E
  rw [← E] at e
  obtain ⟨q, mq, m⟩ := Multiset.mem_bind.1 e.1
  refine false_of_complex_exponent_lt_half C it pg nv B₁ (uA q mq) ?_ (fun v => ?_)
    (Ext.par (φ := φ) ⟨m, fun x m => e.2 x (Multiset.mem_bind.2 ⟨q, mq, m⟩)⟩) h0 h1
  · filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := D.le) tp] with v t
    have l := (L v).1 t.1
    refine ⟨isobaric_spherical_singleton_iff.2 (l.1 q mq), fun α a => ?_⟩
    have : α ∈ satI A v := Multiset.mem_bind.2 ⟨q, mq, by rwa [isobaric_satake_singleton] at a⟩
    rw [l.2] at this
    obtain ⟨β, b, rfl⟩ := Multiset.mem_map.1 this
    rw [norm_pow, t.2 β b, one_pow]
  · by_cases m : SphI {p} (und D.le v)
    · exact .inr (isobaric_spherical_singleton_iff.2 (((L v).1 m).1 q mq))
    · exact .inl ((hB _ (fn.mem_toFinset.2 m)).2 v rfl)
theorem core2b (C : Core) (it : WeakTensorInfinitesimalCharacter) (pg : RankinSelbergTheory.PoleAnalysis.PoleG2) (hd : HeckeInfinityTypesDense) (nv : UnitaryWhittaker.NonVanS) (B : Base k) {p : CF k} (up : p.f.Unitary)
    (tp : IsTemperedAlmostEverywhere₃ {p}) {w : CP k} {a : ℤ × ℂ} (m : a ∈ p.f.parC w) (b : ∀ x ∈ p.f.parC w, x.2.re ≤ -a.2.re) (h0 : a.2.re < 0)
    (h1 : -a.2.re < 1 / 2) : False := by
  obtain ⟨χ, u, h⟩ := ex_chi hd w (-a.1) (-a.2.im)
  refine core1b C it pg nv B (p := cf (p.f.tw χ) p.2) (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ u up) (temperedAlmostEverywhere_twist C.gl u tp) (w := w) (ν := -a.2.re) ?_
    (by linarith) h1
  show Ext _ ((p.f.tw χ).parC w)
  rw [complexParameter_twist p.f χ w _ _ h]
  refine ⟨Multiset.mem_map.2 ⟨a, m, Prod.ext (by simp) (Complex.ext (by simp) (by simp))⟩,
    Multiset.forall_mem_map_iff.2 fun x m => by simpa using b x m⟩
end ArchimedeanWhittakerTheory.ArchimedeanTemperednessViaPoles
namespace ArchimedeanWhittakerTheory
open AutomorphicRepresentationsGL hiding WBC ev
open BaseChangeAndInduction AutomorphicTensorProduct TemperednessPoleOrders ArchimedeanTemperednessViaPoles
theorem TemperednessPoleOrders.tempered_at_infinity_of_gamma_factor_poles : AutomorphicTensorProduct.Core → RankinSelbergTheory.ArchimedeanComponentProperty → WeakTensorInfinitesimalCharacter → RankinSelbergTheory.PoleAnalysis.PoleG2 → HeckeInfinityTypesDense → UnitaryWhittaker.NonVanS → TensorProductLocalParameters.T4i := by
  intro C ms it pg hd nv k _ _ B p up tp
  suffices H : ∀ w, ∀ a ∈ p.f.parC w, a.2.re = 0 by
    intro φ a m
    rw [BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ p.f φ (BaseChangeAndInduction.Ar.wOf φ) rfl] at m
    split_ifs at m
    · exact H _ a m
    · obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 m
      exact H _ b mb
  intro w a ma
  by_contra ne
  have L := (LocalHarmonicAnalysis.locAll.2.1 k _ p.f).2 w
  obtain ⟨b, mb, mx⟩ := Finset.exists_max_image (p.f.parC w).toFinset (fun x => |x.2.re|) ⟨a, Multiset.mem_toFinset.2 ma⟩
  simp only [Multiset.mem_toFinset] at mb mx
  have sm := (ms k _ p.f p.2 up).2 w _ ((L.1 _).2 rfl) b mb
  have ps : 0 < |b.2.re| := (abs_pos.2 ne).trans_le (mx a ma)
  rcases lt_or_gt_of_ne (abs_pos.1 ps) with h | h
  · rw [abs_of_neg h] at mx sm
    exact core2b C it pg hd nv B up tp mb (fun x m => (le_abs_self _).trans (mx x m)) h sm
  · rw [abs_of_pos h] at mx sm
    refine core2b C it pg hd nv B (p := cf p.f.dual p.2) up.dual ?_ (w := w) (a := (-b.1, -b.2)) ?_ ?_ (by simpa using h)
      (by simpa using sm)
    · filter_upwards [tp] with v t
      have d := BaseChangeAndInduction.UnitarityOfLifts.sat_dual C.gl.glob C.gl.exp p.f p.2 up v (isobaric_spherical_singleton_iff.1 t.1)
      refine ⟨isobaric_spherical_singleton_iff.2 d.1, fun α m => ?_⟩
      rw [isobaric_satake_singleton] at m
      obtain ⟨β, c, rfl⟩ := Multiset.mem_map.1 (d.2 ▸ m)
      rw [norm_inv, t.2 β (by rwa [isobaric_satake_singleton]), inv_one]
    · show _ ∈ p.f.dual.parC w
      rw [L.2.1]; exact Multiset.mem_map_of_mem _ mb
    · show ∀ x ∈ p.f.dual.parC w, _
      rw [L.2.1]
      exact Multiset.forall_mem_map_iff.2 fun x m => by simpa using (neg_le_abs _).trans (mx x m)
end ArchimedeanWhittakerTheory
end
end
