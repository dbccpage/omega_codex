import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.PartialLFunctions
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.Sl
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction Ar
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] {n m : ℕ} {v : Pl k}
theorem evq_ne_zero_of_cuspidal_of_rank_lt (I : In) {π : Cusp k (Fin n)} {τ : Cusp k (Fin m)} (hn : 0 < n) (lt : n < m) (c : Cu (localComponentClass τ v)) {P Pd ε}
    (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (τ.loc v) (ψv v) P Pd ε) (s : ℂ) : evq v P s ≠ 0 := fun z => by
  obtain ⟨g, gn, G, d, -⟩ := I.glob k n π v hn
  obtain ⟨g', gn', -, d', -⟩ := I.glob k m τ v (hn.trans lt)
  refine (BaseChangeAndInduction.lDiv (ptV k v) n m _ _ _ P Pd ε hn (hn.trans lt) G g g' gn gn' L s).1 z (scalarProduct_eq_zero_iff_disjoint.2 fun a ha hb => ?_)
  obtain ⟨a, ma, rfl⟩ := Multiset.mem_map.1 ha
  rw [c.supp, Multiset.map_singleton, Multiset.mem_singleton] at hb
  have e := congrArg dm hb
  rw [rank_class_twist (nu_cont _), rank_classDual, d'] at e
  have : dm a ≤ rk (supp (localComponentClass π v)) := Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ ma)
  rw [rk_supp (hn.trans_eq d.symm), d] at this
  omega
theorem nz_sph (I : In) {π : Cusp k (Fin n)} {τ : Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m) (u : τ.Unitary) {χ : Hecke k}
    (hχ : UH χ) (sp : (π.loc v).Sph) (h1 : ∀ α ∈ sat (π.loc v), ‖α‖ = 1) {P Pd ε}
    (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ((π.tw χ).loc v) (τ.loc v) (ψv v) P Pd ε) {s : ℂ} (hs : 1 / 2 ≤ s.re) : evq v P s ≠ 0 := by
  obtain ⟨g0, gn0, -, d0, -⟩ := I.glob k n π v hn
  obtain ⟨g, gn, G, d, p, -⟩ := I.glob k n (π.tw χ) v hn
  obtain ⟨g', gn', -, d', p', -⟩ := I.glob k m τ v hm
  have c : Continuous (lch χ v) := χ.loc_cont v
  have pos := hn.trans_eq d0.symm
  have pos' := hm.trans_eq d'.symm
  have cu := allCuspidal_support pos
  have i1 := (segment_irreducible_product_holds _ _ _ G (gn_of_cus G cu)).2.2.2.2 n _ hn g0 gn0 sp
  have i2 := (segment_irreducible_product_holds _ _ _ G (gn_of_cus G cu)).2.2.1 i1 _ c
  have e := (segment_irreducible_product_holds _ _ _ G (gn_of_cus G (cu.tw c))).1 i2 (localComponentClass (π.tw χ) v) (localComponentClass τ v) (hn.trans_eq d.symm) p (by
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_twist, supp_tw c pos]
    exact ((Multiset.bind_congr fun a m => ((cu.tw c) a m).supp).trans (by
      rw [Multiset.bind_singleton, Multiset.map_id'])).symm) pos' p'
  rw [← (lp_le (x := ptV k v) G hn hm g g' gn gn' L).1]
  erw [e]
  simp only [LpM, Multiset.map_singleton, Multiset.prod_singleton, evq, Polynomial.eval_multiset_prod, Multiset.map_map]
  refine Multiset.prod_ne_zero fun z => ?_
  obtain ⟨a, ma, z⟩ := Multiset.mem_map.1 z
  obtain ⟨θ, t1, t2, rfl⟩ := unitarySupport_of_satake_norm_one I.glob hn sp h1 a ma
  have c' : Continuous (lch χ v * θ) := c.mul t1
  have k1 := cuspidal_charClass c'
  simp only [Function.comp, twist_charClass] at z
  rw [lp_comm G k1.pos pos' (k1.gp G) p'] at z
  obtain ⟨Qd, e', D⟩ := lp_spec G pos' k1.pos p' (k1.gp G)
  refine ((I.exp k m τ v hm u).2.2 _ _ Qd e' c' (fun a => ?_) (BaseChangeAndInduction.G.IsClassRankinSelbergData.any g' (good_chr c') D) s hs).1 z
  have : ‖(lch χ v a : ℂ)‖ = 1 := (congrArg (fun x : ℂˣ => ‖(x : ℂ)‖) (Hecke.loc_apply χ v a)).trans (hχ _)
  rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, this, t2, one_mul]
theorem ord_member {ι : Type} (A : Multiset ι) {F : ι → ℂ → ℂ} (h : ∀ a ∈ A, IsMeromorphicNowhereLocallyZero (F a)) {x : ℂ}
    (p : 0 < meromorphicOrderAt (fun s => (A.map (F · s)).prod) x) : ∃ a ∈ A, 0 < meromorphicOrderAt (F a) x := by
  by_contra! c
  refine p.not_ge ?_
  clear p
  induction A using Multiset.induction_on with
  | empty => simp [meromorphicOrderAt_const]
  | cons a A ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [(h a (by simp)).order_mul (IsMeromorphicNowhereLocallyZero.mprod A fun b m => h b (by simp [m]))]
    exact add_nonpos (c a (by simp)) (ih (fun b m => h b (by simp [m])) fun b m => c b (by simp [m]))
theorem fin0_one : Fin0 (Hecke.one k) := ⟨by
  have : (Hecke.one k).χ = 1 := MonoidHom.ext fun x => by simp [Hecke.one]
  rw [this]; exact IsOfFinOrder.one, fun x => by simp [Hecke.one]⟩
theorem isobaric_twist_one (A : Isob k) : twI (Hecke.one k) A = A :=
  (Multiset.map_congr rfl fun π _ => by
    rw [Cusp.tw_triv π.f (χ := Hecke.one k) fun x => by simp [Hecke.one]]; rfl).trans (Multiset.map_id' A)
variable [IsCMField k] [Fact CharCusp] {π : Cusp k (Fin 2)} {ν : ℝ}
theorem step (I : In) (u : π.Unitary) (M : RankinSelbergTheory.MaassInf π 0 ν (-ν) ∨ RankinSelbergTheory.MaassInf π 0 (-ν) ν) (h0 : 0 < ν) (h1 : ν < 1 / 2)
    {A B : Isob k} (uA : Unit A) (uB : Unit B) (r : ∀ ρ ∈ A, 3 ≤ ρ.rk)
    (e : ∀ᶠ v in cofinite, satI B v = tens (sat (π.loc v)) (satI A v)) {g g'} (a : IsIsobaricArchimedeanGamma A (oneI k) g)
    (b : IsIsobaricArchimedeanGamma B (oneI k) g') (x : ℂ) :
    meromorphicOrderAt g' x = meromorphicOrderAt g (x + ν) + meromorphicOrderAt g (x + -ν) := by
  have up : Unit {cf π two_pos} := unit_one' u
  obtain ⟨c, S, c0, -, -, C⟩ := I.lemG k B (oneI k) {cf π two_pos} A uB Ar.unit_one up uA
    (e.mono fun v h => by rw [Ar.isobaricSatake_one I, tens_one, AutomorphicTensorProduct.isobaric_satake_singleton]; exact h)
  obtain ⟨h, gh⟩ := exists_isobaricGammaFactor I (twI (Hecke.one k) {cf π two_pos}) A (by rwa [isobaric_twist_one]) uA
  have E := C _ g' h (unitary_hecke_of_finite_order fin0_one) (by rwa [isobaric_twist_one]) gh
  have F : MeromorphicEq h fun s => g (s + ν) * g (s + -ν) := by
    rcases M with M | M
    · exact gammaFactor_twist_rank_two_eq_mul I u M (by simp; rw [abs_lt]; constructor <;> linarith) fin0_one uA r a gh
    · exact (gammaFactor_twist_rank_two_eq_mul I u M (by simp; rw [abs_lt]; constructor <;> linarith) fin0_one uA r a gh).trans
        (MeromorphicEq.of_eq fun s => mul_comm _ _)
  have m := mer_of_gamI a
  have c1 : ∏ v ∈ S, c v ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => c0 v
  have := (E.trans F).order x
  rwa [(isMeromorphicNowhereLocallyZero_const c1).order_mul (mer_of_gamI b), (m.shift _).order_mul (m.shift _), order_shift, order_shift,
    (DirichletSeriesPositivity.hasOrd_zero (f := fun _ => ∏ v ∈ S, c v) analyticAt_const c1).2, WithTop.coe_zero, zero_add] at this
theorem climb {g : ℕ → ℂ → ℂ} {J : ℕ} {ν : ℂ} (st : ∀ j < J, ∀ x, meromorphicOrderAt (g (j + 1)) x =
      meromorphicOrderAt (g j) (x + ν) + meromorphicOrderAt (g j) (x + -ν))
    (b0 : 0 < meromorphicOrderAt (g 0) 0) (b1 : ∀ m : ℕ, 0 < m → m ≤ J → 0 ≤ meromorphicOrderAt (g 0) (2 * m * ν)) :
    ∀ j m : ℕ, j + m ≤ J → 0 ≤ meromorphicOrderAt (g j) ((j + 2 * m) * ν) ∧
      (m = 0 → 0 < meromorphicOrderAt (g j) ((j + 2 * m) * ν))
  | 0, 0, _ => by simpa using ⟨b0.le, b0⟩
  | 0, m + 1, h => ⟨by simpa using b1 (m + 1) m.succ_pos (by omega), by simp⟩
  | j + 1, m, h => by
    have a := climb st b0 b1 j (m + 1) (by omega)
    have b := climb st b0 b1 j m (by omega)
    rw [st j (by omega), show ((j + 1 : ℕ) + 2 * m : ℂ) * ν + ν = (j + 2 * (m + 1 : ℕ)) * ν by push_cast; ring,
      show ((j + 1 : ℕ) + 2 * m : ℂ) * ν + -ν = (j + 2 * m) * ν by push_cast; ring]
    exact ⟨add_nonneg a.1 b.1, fun e => (b.2 e).trans_le (le_add_of_nonneg_left a.1)⟩
theorem vanish (I : In) (u : π.Unitary) (M : RankinSelbergTheory.MaassInf π 0 ν (-ν) ∨ RankinSelbergTheory.MaassInf π 0 (-ν) ν) (h0 : 0 < ν) (h1 : ν < 1 / 2)
    {τ : Cusp k (Fin (2 * n + 1))} {l : ArithProgressionWeights k} (uτ : τ.Unitary) (hw : τ.Wt (l.a n)) (hc : ∀ φ, l.c φ = 0) {χ : Hecke k}
    (hχ : Fin0 χ) {B : ℕ → Isob k} {J : ℕ} (B0 : B 0 = {cfT (τ.tw χ)}) (uB : ∀ j ≤ J, Unit (B j) ∧ ∀ ρ ∈ B j, 3 ≤ ρ.rk)
    (e : ∀ j < J, ∀ᶠ v in cofinite, satI (B (j + 1)) v = tens (sat (π.loc v)) (satI (B j) v)) (J0 : 0 < J)
    (ni : ∀ m : ℕ, 0 < m → m ≤ J → ∀ z : ℤ, 2 * m * ν ≠ z) (big : 1 / 2 < J * ν + 2 * ν) :
    ∃ ρ ∈ B J, Van ρ (cf π two_pos) ((J + 1) * ν : ℝ) := by
  choose! g hg using fun j (h : j ≤ J) => exists_isobaricGammaFactor I (B j) (oneI k) (uB j h).1 Ar.unit_one
  have o0 : ∀ t, meromorphicOrderAt (g 0) t = (∑ w, ((τ.parC w).map (complexGammaRatioOrder t)).sum : ℤ) := fun t => by
    obtain ⟨a, b, H, E⟩ := hg 0 J.zero_le
    rw [B0] at H E
    simp only [oneI, Multiset.map_singleton, Multiset.prod_singleton] at E
    rw [E]
    exact (ord_tau I (Nat.succ_pos _) uτ hχ (H _ (Multiset.mem_singleton_self _) _ (Multiset.mem_singleton_self _)) t).2
  have ne : Nonempty (CP k) := ⟨⟨Classical.arbitrary _, IsTotallyComplex.isComplex _⟩⟩
  have key := (climb (ν := ν) (fun j h x => step I u M h0 h1 (uB j h.le).1 (uB _ h).1 (uB j h.le).2 (e j h) (hg j h.le) (hg _ h) x)
    (by rw [o0]; exact_mod_cast Finset.sum_pos (fun w _ => (sum_oc_parC_pos_and_eq_zero hw hc w).1) Finset.univ_nonempty)
    (fun m a b => by
      rw [o0, Finset.sum_eq_zero fun w _ => (sum_oc_parC_pos_and_eq_zero hw hc w).2 _ fun z e => ni m a b z (by exact_mod_cast e)]; rfl)
    J 0 le_rfl).2 rfl
  obtain ⟨a, b, H, E⟩ := hg J le_rfl
  simp only [oneI, Multiset.map_singleton, Multiset.prod_singleton] at E
  have G := fun ρ m => H ρ m _ (Multiset.mem_singleton_self _)
  rw [E] at key
  obtain ⟨ρ, mρ, o⟩ := ord_member _ (fun ρ m => meromorphic_gammaFactor_ratio (G ρ m)) key
  have r := (uB J le_rfl).2 ρ mρ
  have uρ := (uB J le_rfl).1 ρ mρ
  obtain ⟨P, Pd, ε, JF⟩ := exists_jpss_factors I ρ.f π ρ.2 two_pos
  obtain ⟨f, d, -, lf⟩ := (I.ent k _ _ ρ.f π P Pd ε ρ.2 two_pos uρ u JF).1 fun t ⟨h, _⟩ => by omega
  have J1 : (0 : ℝ) < J := by exact_mod_cast J0
  refine ⟨ρ, mρ, P, Pd, ε, f, JF, d, lf, ?_⟩
  convert I.pole' k _ ρ.f π _ 0 ν _ _ _ P Pd ε f r uρ u unitary_cusp_hecke_one M h0 h1 sgn_one (G ρ mρ) o (by simp; positivity)
    (by simpa using big) JF d lf using 2
  push_cast; ring
end AutomorphicTensorProduct.Sl
end
end
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction Sl
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem Sl.core (I : In) (w2 : W2) (hf : HilbertNinetyBaseFields) (pw : Pow) (rm : RamanujanOverBaseField) (b7 : B7) (tp : ExistsTemperedSplitPlace) (nv : NonVan)
    {k : Fld} [NumberField k] [IsCMField k] {π : Cusp k (Fin 2)} {u₁ u₂ : ℂ} {ν : ℝ} (B : Base k) (M : Maass π u₁ u₂)
    (M' : RankinSelbergTheory.MaassInf π 0 ν (-ν) ∨ RankinSelbergTheory.MaassInf π 0 (-ν) ν) (h0 : 0 < ν) (h1 : ν < 1 / 2) {J : ℕ} (J0 : 0 < J)
    (ni : ∀ m : ℕ, 0 < m → m ≤ J → ∀ z : ℤ, 2 * m * ν ≠ z) (big : 1 / 2 < J * ν + 2 * ν)
    (fin : 1 ≤ (J + 1) * ν ∨ (J + 1) * ν = 1 / 2) : False := by
  let p : CF k := cf π two_pos
  choose P hP using pw k π u₁ u₂ B M
  obtain ⟨u, -, su, s1, s2, tu⟩ := tp k π ∅ M.1
  have fn : {v | ¬ SphI {p} v}.Finite := sph_ev I {p}
  obtain ⟨n, _, a1, a2, a3, w2⟩ := w2 (2 ^ (J + 1)) (2 ^ J)
  have mem : ∀ v, v ∈ insert u fn.toFinset ↔ v = u ∨ ¬ SphI {p} v := fun v => by simp
  obtain ⟨T, t1, t2, t3, -, w2⟩ := w2 k (hull (insert u fn.toFinset)) ∅ u B (split_hull fun v m => by
      rcases (mem v).1 m with rfl | m
      · exact su
      · by_contra h
        exact m (isobaric_spherical_singleton_iff.2 ((M.2.2.2 v).resolve_left h)))
    (cst_hull _) (mem_hull.2 (.inl ((mem u).2 (.inl rfl)))) (by simp) (by simp [CSt]) (.inl (hf k B))
  have out : ∀ v ∉ T.S, (π.loc v).Sph := fun v h => by
    by_contra m; exact h (t1 (mem_hull.2 (.inl ((mem v).2 (.inr fun s => m (isobaric_spherical_singleton_iff.1 s))))))
  have out' : ∀ v ∉ T.S, (π.loc (cv v)).Sph := fun v h => out _ fun m => h (conjPlace_conjPlace₂ v ▸ T.cst _ m)
  have sP := fun j v h => (hP j).2.2 v (out v h) (out' v h)
  have tP : ∀ j, ∀ v ∉ T.S, ∀ α ∈ satI (P j) v, ‖α‖ = 1 := fun j v h => by
    rw [(sP j v h).2]; exact norm_eq_one_of_mem_multisetTensorPow (rm k π u₁ u₂ B M v (out v h) (out' v h)) j
  obtain ⟨κ, nv⟩ := nv k B.1 n T (P (J + 1)) a2 a3 (hP _).1 ((hP _).2.1.trans_le a1) fun v h => ⟨(sP _ v h).1, tP _ v h⟩
  obtain ⟨l, hl, w2⟩ := w2 κ
  obtain ⟨χ, τ, hχ, t, nv⟩ := nv l fun φ => (hl φ).2
  have uχ := Ar.unitary_hecke_of_finite_order hχ
  obtain ⟨z, tz⟩ := id t
  choose! A hA using fun j (h : j ≤ J) => w2 (P j) (hP j).1 (fun e => by
      have := (hP j).2.1
      rw [e] at this
      exact (pow_pos two_pos j).ne this)
    ((hP j).2.1.trans_le (Nat.pow_le_pow_right two_pos h)) (fun v h => (sP j v h).1) τ t
  have uA := fun j (h : j ≤ J) => b7 k B.1 u _ _ (P j) (A j) (cfT τ) (z u) a3 t3 (hP j).1 tz.1 (tz.2.2.2 u t2)
    (unitarySupport_isobaric_of_satake_norm_one I.glob ((hP j).2.2 u s1 s2).1 (by rw [((hP j).2.2 u s1 s2).2]; exact norm_eq_one_of_mem_multisetTensorPow tu j)) (hA j h).2.1
  have oS : ∀ᶠ v in cofinite, v ∉ T.S := T.S.eventually_cofinite_notMem
  have sA : ∀ j ≤ J, ∀ᶠ v in cofinite, satI (A j) v = tens (multisetTensorPow (sat (π.loc v)) j) (sat (τ.loc v)) := fun j h => by
    filter_upwards [(hA j h).2.1, oS] with v e m
    rw [e, (sP j v m).2, isobaric_satake_singleton]
  have A0 : A 0 = {cfT τ} := I.smo k _ _ (uA 0 J.zero_le).1 (unit_one.2 tz.1) ((sA 0 J.zero_le).mono fun v e => by
    rw [e, isobaric_satake_singleton, multisetTensorPow, Sl.tens_comm, Ar.tens_one])
  have uB : ∀ j ≤ J, Unit (twI χ (A j)) ∧ ∀ ρ ∈ twI χ (A j), 3 ≤ ρ.rk := fun j h =>
    ⟨Ar.unit_tw uχ (uA j h).1, Multiset.forall_mem_map_iff.2 fun ρ m =>
      le_trans (by omega) (Nat.le_of_dvd ρ.2 ((uA j h).2 ρ m))⟩
  obtain ⟨ρ, mρ, V⟩ := vanish I M.1 M' h0 h1 tz.1 tz.2.2.1 (fun φ => (hl φ).1) hχ (B := fun j => twI χ (A j))
    (by rw [A0]; exact Multiset.map_singleton _ _) uB (fun j h => by
      filter_upwards [isobaric_satake_twist_eventually_eq I χ (A j), isobaric_satake_twist_eventually_eq I χ (A (j + 1)), sA j h.le, sA (j + 1) h] with v e1 e2 e3 e4
      rw [e1, e2, e3, e4, multisetTensorPow, tens_assoc, Sl.tens_comm _ (Multiset.map _ _), tens_map, Sl.tens_comm]) J0 ni big
  have nA : ∀ a ∈ twI χ (A J), a.rk ≠ p.rk := fun a m => by
    have := (uB J le_rfl).2 a m
    show _ ≠ 2
    omega
  rcases fin with f | f
  · exact not_van I ((uB J le_rfl).1 ρ mρ) M.1 (nA ρ mρ) (by rwa [Complex.ofReal_re]) V
  have lt : ∀ y ∈ P (J + 1), y.rk < 2 * n + 1 := fun y m => by
    have : y.rk ≤ rank (P (J + 1)) := Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ m)
    rw [(hP _).2.1] at this
    omega
  obtain ⟨y', my', H⟩ := transfer I (Y := twI χ (P (J + 1))) (c := cfT τ) (uB J le_rfl).1 (Ar.unit_tw uχ (hP _).1) M.1 tz.1 nA
    (Multiset.forall_mem_map_iff.2 fun y m => (lt y m).ne) (by
      filter_upwards [isobaric_satake_twist_eventually_eq I χ (A J), isobaric_satake_twist_eventually_eq I χ (P (J + 1)), sA J le_rfl, oS] with v e1 e2 e3 m
      rw [e1, e2, e3, (sP _ v m).2, multisetTensorPow, tens_map, tens_map, tens_assoc (sat (π.loc v)), Sl.tens_comm]) mρ V
  obtain ⟨y, my, rfl⟩ := Multiset.mem_map.1 my'
  have uy := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ uχ ((hP _).1 y my)
  obtain ⟨Q, Qd, ε, JF⟩ := Ar.exists_jpss_factors I (y.f.tw χ) τ y.2 (Nat.succ_pos _)
  obtain ⟨g, d, -, lf⟩ := (I.ent k _ _ _ τ Q Qd ε y.2 (Nat.succ_pos _) uy tz.1 JF).1 fun t ⟨h, _⟩ => (lt y my).ne h
  rw [f] at H
  rcases H Q Qd ε g JF d lf with h | ⟨v, h⟩
  · exact nv y my Q Qd ε g (fun v => Ar.le_symm I y.2 (Nat.succ_pos _) v (JF v)) d lf (by simpa using h)
  by_cases m : v ∈ T.S
  · refine evq_ne_zero_of_cuspidal_of_rank_lt I y.2 (lt y my) ?_ (JF v) _ h
    rcases Types.mem_S.1 m with a | a
    · exact t.cu a
    · have := ((I.twC k n T l τ z τ z tz tz).2 _ a).2.1
      rwa [conjPlace_conjPlace₂] at this
  · exact nz_sph I y.2 (Nat.succ_pos _) tz.1 uχ ((sP _ v m).1 y my)
      (fun α e => tP _ v m α (Multiset.mem_bind.2 ⟨y, my, e⟩)) (JF v) (by rw [Complex.ofReal_re]) h
theorem Sl.exJ {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1 / 2) : ∃ J : ℕ, 0 < J ∧ (∀ m : ℕ, 0 < m → m ≤ J → ∀ z : ℤ, 2 * m * ν ≠ z) ∧
    1 / 2 < J * ν + 2 * ν ∧ (1 ≤ (J + 1) * ν ∨ (J + 1) * ν = 1 / 2) := by
  by_cases c : ∃ c : ℕ, 2 * c * ν = 1
  · obtain ⟨_ | _ | c, e⟩ := c
    · simp at e
    · simp at e; linarith
    push_cast at e
    refine ⟨c + 1, c.succ_pos, fun m a b z h => ?_, by push_cast; linarith, .inr (by push_cast; linarith)⟩
    have a' : (0 : ℝ) < m := by exact_mod_cast a
    have b' : (m : ℝ) ≤ c + 1 := by exact_mod_cast b
    have z0 : (0 : ℝ) < z := by rw [← h]; positivity
    have z1 : (z : ℝ) < 1 := by rw [← h]; nlinarith
    have : 0 < z := by exact_mod_cast z0
    have : z < 1 := by exact_mod_cast z1
    omega
  · have ex : ∃ J : ℕ, 1 ≤ (J + 1) * ν := by
      obtain ⟨J, h⟩ := exists_nat_ge (1 / ν)
      exact ⟨J, by rw [div_le_iff₀ h0] at h; linarith⟩
    have s := Nat.find_spec ex
    have J0 : 0 < Nat.find ex := Nat.pos_of_ne_zero fun e => by rw [e] at s; simp at s; linarith
    refine ⟨_, J0, fun m a b z h => ?_, by linarith, .inl s⟩
    have mn := Nat.find_min ex (m := m - 1) (by omega)
    rw [Nat.cast_pred a, sub_add_cancel, not_le] at mn
    have a' : (0 : ℝ) < m := by exact_mod_cast a
    have z0 : (0 : ℝ) < z := by rw [← h]; positivity
    have z1 : (z : ℝ) < 2 := by rw [← h]; linarith
    have : 0 < z := by exact_mod_cast z0
    have : z < 2 := by exact_mod_cast z1
    obtain rfl : z = 1 := by omega
    exact c ⟨m, by simpa using h⟩
theorem selk (I : In) (w2 : W2) (hf : HilbertNinetyBaseFields) (pw : Pow) (rm : RamanujanOverBaseField) (b7 : B7) (tp : ExistsTemperedSplitPlace) (nv : NonVan) : SelbergOverBaseField := by
  intro k _ _ π u₁ u₂ B M e1 e2
  simp only [Complex.add_re, Complex.sub_im] at e1 e2
  by_contra ne
  have r0 : u₁.re ≠ 0 := fun h => ne (Complex.ext (by linarith) (by linarith))
  have m := maass_abs (((-u₁.im : ℝ) : ℂ) * Complex.I) M.2.1
  rw [show u₁ + ((-u₁.im : ℝ) : ℂ) * Complex.I = (u₁.re : ℂ) from Complex.ext (by simp) (by simp),
    show u₂ + ((-u₁.im : ℝ) : ℂ) * Complex.I = -(u₁.re : ℂ) from Complex.ext (by simp; linarith) (by simp; linarith)] at m
  have b := M.2.2.1
  rw [Complex.sub_re, abs_lt] at b
  have M' : Maass (π.twAbs (((-u₁.im : ℝ) : ℂ) * Complex.I)) u₁.re (-u₁.re) := ⟨M.1.abs _, m, by
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]; rw [abs_lt]; constructor <;> linarith,
    fun v => (M.2.2.2 v).imp id (sph_abs _)⟩
  rcases lt_or_gt_of_ne r0 with h | h
  · obtain ⟨J, a, b, c, d⟩ := exJ (ν := -u₁.re) (by linarith) (by linarith)
    exact core I w2 hf pw rm b7 tp nv B M' (.inr (by simpa using m)) (by linarith) (by linarith) a b c d
  · obtain ⟨J, a, b, c, d⟩ := exJ h (by linarith)
    exact core I w2 hf pw rm b7 tp nv B M' (.inl m) h (by linarith) a b c d
end AutomorphicTensorProduct
end
end
