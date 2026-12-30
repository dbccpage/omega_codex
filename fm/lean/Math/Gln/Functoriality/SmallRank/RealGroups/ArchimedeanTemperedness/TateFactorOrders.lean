import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.Statement
import Gln.Functoriality.SmallRank.Assembly.TensorProducts.RankThreeRamanujan
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.TemperednessPoleOrders
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl DirichletSeriesPositivity
def tn (X Y : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := X.bind fun x => Y.map (x + ·)
def ad (s t : Multiset ℂ) : Multiset ℂ := s.bind fun p => t.map (p + ·)
theorem pz_tn_eq_ad (X Y) : pz (tn X Y) = ad (pz X) (pz Y) := by
  simp only [pz, tn, ad, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]
  refine Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun y _ => ?_
  simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
theorem qz_tn_eq_ad (X Y) : antiholomorphicExponents (tn X Y) = ad (antiholomorphicExponents X) (antiholomorphicExponents Y) := by
  simp only [antiholomorphicExponents, tn, ad, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]
  refine Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun y _ => ?_
  simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
def Sim (X Y : Multiset (ℤ × ℂ)) : Prop := pz X = pz Y ∧ antiholomorphicExponents X = antiholomorphicExponents Y
theorem Sim.rfl {X} : Sim X X := ⟨_root_.rfl, _root_.rfl⟩
theorem Sim.trans {X Y Z} (a : Sim X Y) (b : Sim Y Z) : Sim X Z := ⟨a.1.trans b.1, a.2.trans b.2⟩
theorem Sim.tn {X Y X' Y'} (a : Sim X X') (b : Sim Y Y') : Sim (tn X Y) (tn X' Y') :=
  ⟨by rw [pz_tn_eq_ad, pz_tn_eq_ad, a.1, b.1], by rw [qz_tn_eq_ad, qz_tn_eq_ad, a.2, b.2]⟩
theorem pole_shift (a : ℂ) (l : ℤ) : pole a + pole (1 - a) = pole (a + l) + pole (1 - (a + l)) := by
  by_cases h : ∃ m : ℤ, a = m
  · obtain ⟨m, rfl⟩ := h
    have e1 : (1 - m : ℂ) = (1 - m : ℤ) := by push_cast; ring
    have e2 : (m + l : ℂ) = (m + l : ℤ) := by push_cast; ring
    have e3 : (1 - (m + l : ℤ) : ℂ) = (1 - (m + l) : ℤ) := by push_cast; ring
    rw [e1, e2, e3]
    simp only [pole_int]
    split_ifs <;> omega
  · push Not at h
    have a1 := (pole_non h 0).1
    have a2 := (pole_non h 1).2
    have a3 := (pole_non h l).1
    have a4 := (pole_non h (1 - l)).2
    rw [show ((1 - l : ℤ) : ℂ) - a = 1 - (a + l) by push_cast; ring] at a4
    simp only [Int.cast_zero, add_zero, Int.cast_one] at a1 a2
    rw [a1, a2, a3, a4]
theorem tateFactorOrder_eq_pole_sub_pole (t : ℂ) (x : ℤ × ℂ) : complexGammaRatioOrder t x = pole (t + (x.2 + (x.1 : ℂ) / 2)) - pole (1 - t - (x.2 - (x.1 : ℂ) / 2)) := by
  rcases le_total 0 x.1 with h | h
  · have : (x.1.natAbs : ℂ) = x.1 := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]
    rw [complexGammaRatioOrder, BaseChangeAndInduction.Ar.yv, this]; congr 2; ring
  · have : (x.1.natAbs : ℂ) = -x.1 := by rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h]; simp
    have e := pole_shift (t + (x.2 + -(x.1 : ℂ) / 2)) x.1
    rw [complexGammaRatioOrder, BaseChangeAndInduction.Ar.yv, this]
    rw [show t + (x.2 + -(x.1 : ℂ) / 2) + x.1 = t + (x.2 + (x.1 : ℂ) / 2) by ring,
      show 1 - (t + (x.2 + (x.1 : ℂ) / 2)) = 1 - t - x.2 + -(x.1 : ℂ) / 2 by ring,
      show 1 - (t + (x.2 + -(x.1 : ℂ) / 2)) = 1 - t - (x.2 - (x.1 : ℂ) / 2) by ring] at e
    omega
def od (t : ℂ) (X : Multiset (ℤ × ℂ)) : ℤ := (X.map (complexGammaRatioOrder t)).sum
theorem tateProductOrder_eq_sum_pole_sub_sum_pole (t X) : od t X = ((pz X).map fun p => pole (t + p)).sum - ((antiholomorphicExponents X).map fun q => pole (1 - t - q)).sum := by
  simp only [od, pz, antiholomorphicExponents, Multiset.map_map, Function.comp_def, tateFactorOrder_eq_pole_sub_pole, Multiset.sum_map_sub]
theorem Sim.od {X Y} (h : Sim X Y) (t) : od t X = od t Y := by rw [tateProductOrder_eq_sum_pole_sub_sum_pole, tateProductOrder_eq_sum_pole_sub_sum_pole, h.1, h.2]
theorem tateProductOrder_pos {t : ℂ} {X : Multiset (ℤ × ℂ)} (b : ∀ x ∈ X, t.re + x.2.re < 1) (m : (0, -t) ∈ X) : 0 < od t X := by
  have z : ∀ x ∈ X, complexGammaRatioOrder t x = pole (t + BaseChangeAndInduction.Ar.yv x) := fun x m => by
    rw [complexGammaRatioOrder, pole, pole, if_neg (t := (1 : ℤ)) (c := ∃ n : ℕ, 1 - t - x.2 + (x.1.natAbs : ℂ) / 2 = -n), sub_zero]
    rintro ⟨j, e⟩
    have := congrArg Complex.re e
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.neg_re] at this
    have := b x m
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    have : (0 : ℝ) ≤ x.1.natAbs := Nat.cast_nonneg _
    linarith
  rw [od, Multiset.map_congr _root_.rfl z]
  refine lt_of_lt_of_le ?_ (Multiset.single_le_sum (fun a ha => ?_) _ (Multiset.mem_map_of_mem _ m))
  · simp [BaseChangeAndInduction.Ar.yv, pole]
  · obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 ha
    rw [pole]; split_ifs <;> omega
theorem exists_od_pos_of_od_bind_pos {ι : Type} {A : Multiset ι} {f : ι → Multiset (ℤ × ℂ)} {t} (h : 0 < od t (A.bind f)) :
    ∃ a ∈ A, 0 < od t (f a) := by
  by_contra! c
  refine h.not_ge ?_
  rw [od, Multiset.map_bind, Multiset.sum_bind]
  exact Multiset.sum_induction (fun x : ℤ => x ≤ 0) _ (fun _ _ => add_nonpos) le_rfl fun a m => by
    obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 m
    exact c b mb
def Ext (ν : ℝ) (X : Multiset (ℤ × ℂ)) : Prop := (0, -(ν : ℂ)) ∈ X ∧ ∀ x ∈ X, x.2.re ≤ ν
theorem Ext.tn {a b X Y} (h : Ext a X) (h' : Ext b Y) : Ext (a + b) (tn X Y) := by
  refine ⟨Multiset.mem_bind.2 ⟨_, h.1, Multiset.mem_map.2 ⟨_, h'.1, by simp [add_comm]⟩⟩, fun x m => ?_⟩
  obtain ⟨y, my, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨z, mz, rfl⟩ := Multiset.mem_map.1 m
  exact add_le_add (h.2 y my) (h'.2 z mz)
theorem Ext.pos {a X} (h : Ext a X) (l : a < 1 / 2) : 0 < od a X :=
  tateProductOrder_pos (fun x m => by have := h.2 x m; simp only [Complex.ofReal_re]; linarith) h.1
theorem Ext.extension_negated_multiset {a X} (h : Ext a X) : Ext a (BaseChangeAndInduction.Ar.negateWeights₃ X) :=
  ⟨Multiset.mem_map.2 ⟨_, h.1, by simp⟩, Multiset.forall_mem_map_iff.2 h.2⟩
theorem hasOrder_complexTateFactor (l : ℤ) (z t : ℂ) : HasOrd (gC l z) t (complexGammaRatioOrder t (l, z)) := by
  have := ((hasOrd_zero (f := fun _ => Complex.I ^ l.natAbs) (x := t) analyticAt_const
    (pow_ne_zero _ Complex.I_ne_zero)).mul (BaseChangeAndInduction.Ar.hasOrd_invGammaComplex_add l z t)).div (BaseChangeAndInduction.Ar.hasOrd_invGammaComplex_one_sub l z t)
  rw [zero_add] at this
  exact this
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ}
theorem ind_ex (π : Cusp k (Fin n)) : ∃ l z, RankinSelbergTheory.Ind π 0 0 l z ∧ ∀ w t,
    meromorphicOrderAt (fun s => ∏ i, gC (l w i) (z w i) s) t = od t (π.parC w) := by
  choose A _ hA hM using fun w => (((LocalHarmonicAnalysis.locAll.2.1 k n π).2 w).1 _).2 rfl
  have := empty_case (k := k)
  refine ⟨fun w i => (A w i).1, fun w i => (A w i).2, ⟨fun w => isEmptyElim w, fun w => ⟨_, le_rfl, Loc.isGK_span_prin, hM w⟩⟩,
    fun w t => ?_⟩
  rw [hA, od, Multiset.map_map]
  exact (HasOrd.prod Finset.univ.val _ _ t fun i => hasOrder_complexTateFactor (A w i).1 (A w i).2 t).2
theorem van (I : In) (pg : GammaZerosForceFiniteLZero) {ρ π : CF k} (uρ : ρ.f.Unitary) (u : π.f.Unitary) (lt : π.rk < ρ.rk) {w : CP k} {x y : ℂ}
    (a : 0 < od x (ρ.f.parC w)) (b : 0 < od y (π.f.parC w)) : Van ρ π (x + y) := by
  obtain ⟨P, Pd, ε, JF⟩ := Ar.exists_jpss_factors I ρ.f π.f ρ.2 π.2
  obtain ⟨f, d, -, lf⟩ := (I.ent k _ _ ρ.f π.f P Pd ε ρ.2 π.2 uρ u JF).1 fun t ⟨h, _⟩ => by omega
  obtain ⟨l, z, i, o⟩ := ind_ex ρ.f
  obtain ⟨l', z', i', o'⟩ := ind_ex π.f
  exact ⟨P, Pd, ε, f, JF, d, lf, pg k _ _ ρ.f π.f _ _ _ _ _ _ _ _ w x y P Pd ε f π.2 lt uρ u i i'
    (by rw [o]; exact_mod_cast a) (by rw [o']; exact_mod_cast b) JF d lf⟩
theorem infinitesimalCharacter_conjugate_embedding (A : Isob k) (φ : k →+* ℂ) : isobaricInfinitesimalCharacter A (ComplexEmbedding.conjugate φ) = antiholomorphicExponents (pE A φ) := by
  rw [BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, BaseChangeAndInduction.Ar.isobaricEmbeddingParam_conjugate, BaseChangeAndInduction.Ar.pPart_negWeight]
theorem sim_pE_tn_of_WTen (it : WeakTensorInfinitesimalCharacter) {X Z A : Isob k} (uX : Unit X) (uZ : Unit Z) (uA : Unit A) (W : IsWeakTensorProduct₂ X Z A) (φ) :
    Sim (pE A φ) (tn (pE X φ) (pE Z φ)) :=
  ⟨by rw [pz_tn_eq_ad, ← BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, ← BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, ← BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart]; exact it k X Z A uX uZ uA W _,
    by rw [qz_tn_eq_ad, ← infinitesimalCharacter_conjugate_embedding, ← infinitesimalCharacter_conjugate_embedding, ← infinitesimalCharacter_conjugate_embedding]; exact it k X Z A uX uZ uA W _⟩
theorem sim_tau {τ : Cusp k (Fin (2 * n + 1))} {l : ArithProgressionWeights k} (hw : τ.Wt (l.a n)) (hc : ∀ φ, l.c φ = 0) (φ) :
    ∃ Y, Sim (pE {cfT τ} φ) Y ∧ Ext 0 Y := by
  have val : ∀ φ, isobaricInfinitesimalCharacter {cfT τ} φ =
      Finset.univ.val.map fun i : Fin (2 * n + 1) => ((-(l.st φ * ((n : ℤ) - i)) : ℤ) : ℂ) := fun φ => by
    rw [isobaricInfinitesimalCharacter, Multiset.singleton_bind]
    refine (hw φ).2.trans (Multiset.map_congr rfl fun i _ => ?_)
    simp only [ArithProgressionWeights.a, hc, rhoB]; push_cast; ring
  refine ⟨Finset.univ.val.map fun i : Fin (2 * n + 1) => (2 * -(l.st φ * ((n : ℤ) - i)), 0), ⟨?_, ?_⟩,
    Multiset.mem_map.2 ⟨⟨n, by omega⟩, by simp, by simp⟩, Multiset.forall_mem_map_iff.2 fun i _ => by simp⟩
  · rw [← BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, val, pz, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp]; push_cast; ring
  · rw [← infinitesimalCharacter_conjugate_embedding, val, antiholomorphicExponents, Multiset.map_map, l.st_conj]
    conv_lhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    have r : (n : ℤ) - (Fin.revPerm i : Fin _) = -((n : ℤ) - i) := by
      have := i.2
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    simp only [Function.comp, r]; push_cast; ring
theorem complexParameter_twist (π : Cusp k (Fin n)) (χ : Hecke k) (w : CP k) (l : ℤ) (u : ℂ) (h : ∀ y : ℂˣ, (χ.co w y : ℂ) = chC l u y) :
    (π.tw χ).parC w = (π.parC w).map fun a => (a.1 + l, a.2 + u) :=
  ((LocalHarmonicAnalysis.locAll.2.1 k n π).2 w).2.2.1 χ l u fun y => by rw [hecke_det_complexInclusion, h]
theorem embeddingParameter_eq_bind_complexParameter (A : Isob k) (w : CP k) : pE A w.1.embedding = A.bind fun ρ => ρ.f.parC w := by
  simp only [pE, BaseChangeAndInduction.Ar.embeddingParam_embedding₂]
theorem complexParameter_twist_eq_self (π : Cusp k (Fin n)) {χ : Hecke k} (h : Fin0 χ) (w : CP k) : (π.tw χ).parC w = π.parC w := by
  rw [complexParameter_twist π χ w 0 0 fun y => by
    rw [show χ.co w y = 1 from h.2 _]; simp [chC]]
  simp
end ArchimedeanWhittakerTheory.TemperednessPoleOrders
end
end
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.TemperednessPoleOrders
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl
open CMBaseChange (Gd Tp IsTemperedAlmostEverywhere₃ IsTensorAtGoodPlaces)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] [IsCMField k]
theorem eventually_godementSections (I : In) (X : Isob k) : ∀ᶠ v in cofinite, Gd X v := by
  have fn : {v | ¬ SphI X v}.Finite := sph_ev I X
  filter_upwards [(hull fn.toFinset).eventually_cofinite_notMem] with v h
  rw [mem_hull, not_or] at h
  exact ⟨by simpa using h.1, by simpa using h.2⟩
theorem weakTensor_of_isTensorAtGoodPlaces (I : In) {X Z B : Isob k} (h : IsTensorAtGoodPlaces X Z B) : IsWeakTensorProduct₂ X Z B := by
  filter_upwards [eventually_godementSections I X, eventually_godementSections I Z] with v a b using (h.2 v a b).2
theorem pows (C : Core) (it : WeakTensorInfinitesimalCharacter) (B : Base k) {p : CF k} (u : p.f.Unitary) (tp : IsTemperedAlmostEverywhere₃ {p}) {φ} {ν : ℝ}
    (e : Ext ν (pE {p} φ)) (j : ℕ) : ∃ Q : Isob k, Unit Q ∧ rank Q = p.rk ^ (j + 1) ∧
      (∀ v, Gd {p} v → Gd Q v ∧ satI Q v = multisetTensorPow (sat (p.f.loc v)) (j + 1)) ∧ ∃ Y, Sim (pE Q φ) Y ∧ Ext ((j + 1) * ν) Y := by
  induction j with
  | zero => exact ⟨{p}, unit_one.2 u, by simp [AutomorphicTensorProduct.rank], fun v g => ⟨g, by rw [multisetTensorPow, multisetTensorPow, AutomorphicTensorProduct.Ar.tens_one, isobaric_satake_singleton]⟩, _, Sim.rfl,
      by simpa using e⟩
  | succ j ih =>
    obtain ⟨Q, uQ, rQ, sQ, Y, sY, eY⟩ := ih
    obtain ⟨A, hA⟩ := CMBaseChange.t1n C.gl (finalT1 C) k B {p} Q
    have W := weakTensor_of_isTensorAtGoodPlaces C.gl hA
    have uA := CMBaseChange.uni C.gl k _ _ _ (unit_one.2 u) uQ tp W
    refine ⟨A, uA, by rw [hA.1, rQ, pow_succ' _ (j + 1)]; simp [AutomorphicTensorProduct.rank], fun v g => ⟨(hA.2 v g (sQ v g).1).1, ?_⟩, _,
      (sim_pE_tn_of_WTen it (unit_one.2 u) uQ uA W φ).trans (Sim.rfl.tn sY), ?_⟩
    · rw [(hA.2 v g (sQ v g).1).2, (sQ v g).2, isobaric_satake_singleton]; rfl
    · convert e.tn eY using 1
      push_cast; ring
theorem core (C : Core) (it : WeakTensorInfinitesimalCharacter) (pg : GammaZerosForceFiniteLZero) (nv : UnitaryWhittaker.NonVanS) (B : Base k) {p : CF k} (up : p.f.Unitary) (tp : IsTemperedAlmostEverywhere₃ {p})
    (sp : ∀ v, Split v ∨ SphI {p} v) {w : CP k} {ν : ℝ} (e : Ext ν (p.f.parC w)) (h0 : 0 < ν) (h1 : ν < 1 / 2) : False := by
  have I := C.gl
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
  have V := van I pg (ρ := cf (ρ.f.tw χ) ρ.2) (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ uχ (uA.1 ρ mρ)) up (nA ρ mρ)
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
end ArchimedeanWhittakerTheory.TemperednessPoleOrders
end
end
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.TemperednessPoleOrders
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl
open CMBaseChange (Gd Tp IsTemperedAlmostEverywhere₃ IsTensorAtGoodPlaces)
variable {k : Fld} [NumberField k] [IsCMField k]
theorem ex_emb {k' : Fld} [NumberField k'] (h : k ≤ k') (φ : k →+* ℂ) : ∃ φ' : k' →+* ℂ, φ'.comp (incl h) = φ := by
  letI := (incl h).toAlgebra
  haveI : IsScalarTower ℚ k k' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  haveI : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  exact ⟨ComplexEmbedding.lift k' φ, ComplexEmbedding.lift_comp_algebraMap k' φ⟩
theorem Ext.par {π : CF k} {φ} {ν} (e : Ext ν (π.f.parameterAtEmbedding φ)) : Ext ν (π.f.parC (BaseChangeAndInduction.Ar.wOf φ)) := by
  rw [BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ π.f φ (BaseChangeAndInduction.Ar.wOf φ) rfl] at e
  split_ifs at e
  · exact e
  · simpa only [BaseChangeAndInduction.Ar.negMultiset_negMultiset] using e.extension_negated_multiset
theorem core1 (C : Core) (it : WeakTensorInfinitesimalCharacter) (pg : GammaZerosForceFiniteLZero) (nv : UnitaryWhittaker.NonVanS) (B : Base k) {p : CF k} (up : p.f.Unitary) (tp : IsTemperedAlmostEverywhere₃ {p})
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
  refine core C it pg nv B₁ (uA q mq) ?_ (fun v => ?_)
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
theorem temperedAlmostEverywhere_twist (I : In) {X : Isob k} {χ : Hecke k} (u : UH χ) (tp : IsTemperedAlmostEverywhere₃ X) : IsTemperedAlmostEverywhere₃ (twI χ X) := by
  filter_upwards [tp, isobaric_satake_twist_eventually_eq I χ X, sph_ev I (twI χ X)] with v t e s
  refine ⟨s, fun α a => ?_⟩
  rw [e] at a
  obtain ⟨β, b, rfl⟩ := Multiset.mem_map.1 a
  have : ‖(χ.loc v (SymplecticTransfer.unif v) : ℂ)‖ = 1 := (congrArg (fun x : ℂˣ => ‖(x : ℂ)‖) (Hecke.loc_apply χ v _)).trans (u _)
  rw [norm_mul, t.2 β b, this, one_mul]
theorem ex_chi (hd : HeckeInfinityTypesDense) (w : CP k) (l : ℤ) (t : ℝ) : ∃ χ : Hecke k, UH χ ∧
    ∀ y : ℂˣ, (χ.co w y : ℂ) = chC l (t * Complex.I) y := by
  obtain ⟨r, χ, u, h⟩ := (hd k 0 (Pi.single w l)).nonempty
  have := empty_case (k := k)
  refine ⟨χ.mul (Hecke.abs k ((t - r.2 w : ℝ) * Complex.I)), fun a => ?_, fun y => ?_⟩
  · show ‖(χ.χ a : ℂ) * (abI a : ℂ) ^ (((t - r.2 w : ℝ) : ℂ) * Complex.I)‖ = 1
    rw [norm_mul, u a, Complex.norm_cpow_eq_rpow_re_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ a)]
    simp
  · have e1 : (χ.co w y : ℂ) = chC l (r.2 w * Complex.I) y := by
      refine (h _).trans ?_
      rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.prod_eq_single w (fun w' _ ne => ?_) (by simp)]
      · simp
      · simp [Pi.mulSingle_eq_of_ne ne, chC]
    have e2 : ((Hecke.abs k ((t - r.2 w : ℝ) * Complex.I)).co w y : ℂ) = chC 0 ((t - r.2 w : ℝ) * Complex.I) y := by
      rw [← hecke_det_complexInclusion]
      refine (abs_det_complexPlace_cpow w _ (GeneralLinearGroup.scalar (Fin 1) y)).trans ?_
      simp
    refine Eq.trans (b := (χ.co w y : ℂ) * ((Hecke.abs k ((t - r.2 w : ℝ) * Complex.I)).co w y : ℂ)) rfl ?_
    rw [e1, e2, Loc.chC_mul _ _ _ _ y.ne_zero, add_zero]
    congr 1; push_cast; ring
theorem core2 (C : Core) (it : WeakTensorInfinitesimalCharacter) (pg : GammaZerosForceFiniteLZero) (hd : HeckeInfinityTypesDense) (nv : UnitaryWhittaker.NonVanS) (B : Base k) {p : CF k} (up : p.f.Unitary)
    (tp : IsTemperedAlmostEverywhere₃ {p}) {w : CP k} {a : ℤ × ℂ} (m : a ∈ p.f.parC w) (b : ∀ x ∈ p.f.parC w, x.2.re ≤ -a.2.re) (h0 : a.2.re < 0)
    (h1 : -a.2.re < 1 / 2) : False := by
  obtain ⟨χ, u, h⟩ := ex_chi hd w (-a.1) (-a.2.im)
  refine core1 C it pg nv B (p := cf (p.f.tw χ) p.2) (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ u up) (temperedAlmostEverywhere_twist C.gl u tp) (w := w) (ν := -a.2.re) ?_
    (by linarith) h1
  show Ext _ ((p.f.tw χ).parC w)
  rw [complexParameter_twist p.f χ w _ _ h]
  refine ⟨Multiset.mem_map.2 ⟨a, m, Prod.ext (by simp) (Complex.ext (by simp) (by simp))⟩,
    Multiset.forall_mem_map_iff.2 fun x m => by simpa using b x m⟩
end ArchimedeanWhittakerTheory.TemperednessPoleOrders
namespace ArchimedeanWhittakerTheory
open AutomorphicRepresentationsGL hiding WBC ev
open BaseChangeAndInduction AutomorphicTensorProduct TemperednessPoleOrders
theorem TemperednessPoleOrders.temperedAtInfinityOfGammaZeros_holds : TemperedAtInfinityOfGammaZeros := by
  intro C _ ms it pg hd _ nv k _ _ B p up tp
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
    exact core2 C it pg hd nv B up tp mb (fun x m => (le_abs_self _).trans (mx x m)) h sm
  · rw [abs_of_pos h] at mx sm
    refine core2 C it pg hd nv B (p := cf p.f.dual p.2) up.dual ?_ (w := w) (a := (-b.1, -b.2)) ?_ ?_ (by simpa using h)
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
