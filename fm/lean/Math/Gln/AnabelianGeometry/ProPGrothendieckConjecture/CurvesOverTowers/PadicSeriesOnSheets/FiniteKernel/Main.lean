import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.FiniteKernel.AllCurves
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.AdditiveMaps.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.InertiaAction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.AffineCurve.PrincipalMultiples
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.AffineCurve.Extension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.Finiteness.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.WildInertia

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A U : CurveWithCusps X} {N q : ℕ} {χ : X.Au → ZMod N} (hχ : A.IsHomExtendedByZero (pure 0) χ) (le : A.IsCoveringWithSameCusps U) (hU : ∀ s, s ∈ U.J ↔ s ∈ A.J ∧ χ s = 0)
include hχ le hU
theorem ncard_torsion_fixed_pow_eq_pow (lv : ∀ H, A.IsCoveringGroup H → ∃ A₁, A.IsCoveringWithSameCusps A₁ ∧ A₁.J = H) {k c : ℕ} (ek : A.RankCuspCondition k c) (hq : q.Prime) (nd : ¬ q ∣ N) {o : A.J} (o1 : χ o = 1) {ρ : A.J →* Module.End ℤ (s5D U q)} (hρ : ∀ g x, (ρ g x).1 = cj RatModInt₂ g.1 x.1)
    (d : ℕ) (hd : d ∣ N) : {x : s5D U q | q • x = 0 ∧ (ρ o ^ d) x = x}.ncard = q ^ (k * d + c) := by
  have om := o.2
  have hc := s5_cm (ZMod.castHom hd (ZMod d)).toAddMonoidHom hχ
  obtain ⟨-, -, c1, c2⟩ := additiveMap_pure_zero_iff.1 hc
  obtain ⟨B, lB, eB⟩ := lv ((monoidHomOfAdditiveMap hc.1).ker.map A.J.subtype) ⟨Subgroup.map_subtype_le _, s5_gm (s5_gi (curveGroup_mem_near_one A) c1) fun s k => ⟨⟨s, k.1⟩, k.2, rfl⟩, fun V v n s m e => ⟨⟨s, m⟩, c2 V v n s m e, rfl⟩⟩
  have ix : B.J.relIndex A.J = d := by
    have su : Function.Surjective (monoidHomOfAdditiveMap hc.1) := fun z => by
      obtain ⟨c, e⟩ := ZMod.intCast_surjective z.toAdd
      exact ⟨o ^ c, (additiveMap_zpow hc om c).trans (.trans (by simp [o1, ZMod.cast_one hd]) e)⟩
    rw [eB, Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective A.J.subtype_injective, Subgroup.index_ker, MonoidHom.range_eq_top.2 su, Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hB : ∀ s, s ∈ B.J ↔ s ∈ A.J ∧ ZMod.castHom hd (ZMod d) (χ s) = 0 := fun s => by
    rw [eB]
    refine ⟨?_, fun a => ⟨⟨s, a.1⟩, a.2, rfl⟩⟩
    rintro ⟨t, a, rfl⟩
    exact ⟨t.2, a⟩
  have e := (ncard_torsion_ratModInt_hom_eq_ncard_zmod_hom B (pow_pos hq.pos 1)).trans (ek q hq 1 B lB)
  rw [pow_one q, one_mul, ix] at e
  rw [← map_pow ρ o d]
  refine (s5_im _).trans (.trans (congrArg Set.ncard (Set.ext fun h => ⟨?_, fun a => ?_⟩)) ((s5_lev hχ le hU hq nd om o1 hd lB hB).trans e))
  · rintro ⟨a, b, c⟩
    exact ⟨a.1, congrArg Subtype.val b, (hρ (o ^ d) ⟨h, a⟩).symm.trans (congrArg Subtype.val c)⟩
  · exact ⟨⟨a.1, 1, by rw [pow_one, a.2.1]⟩, Subtype.ext a.2.1, Subtype.ext ((hρ (o ^ d) _).trans a.2.2)⟩
omit hχ hU in
theorem ncard_torsion_eq_pow {R c : ℕ} (hR : A.RankCuspCondition R c) (hq : q.Prime) (j : ℕ) : {x : s5D U q | q ^ j • x = 0}.ncard = q ^ (j * (R * U.J.relIndex A.J + c)) := by
  rw [s5_im, ← hR q hq j U le, ← ncard_torsion_ratModInt_hom_eq_ncard_zmod_hom U (pow_pos hq.pos j)]
  exact congrArg _ (Set.ext fun h => ⟨fun ⟨a, b⟩ => ⟨a.1, congrArg Subtype.val b⟩, fun a => ⟨⟨a.1, j, a.2⟩, Subtype.ext a.2⟩⟩)
end
def finiteKernelForAllCurves : Prop := ForallCharactersAndVertexData fun p _ _ A U q n _ o k v => ∀ r (ξ : AddChar RatModInt₂ (Qb p)) c, IsResidueReductionMap p r → Function.Injective ξ → A.RankCuspCondition k c → (∀ h, IsFaithfulTorsionCharacter U q (n * p) o h → ∃ h', IsFaithfulTorsionCharacter U q (n * p) o h' ∧ q • h' = h) ∧
  {h | IsFaithfulTorsionCharacter U q (n * p) o h ∧ ∀ i (a : ℕ), IsReducedClassOfCharacter U (v i) r ξ (cj RatModInt₂ (o ^ a) h) 0}.Finite
theorem finiteKernelForAllCurves_of_hypothesis (s3 : U3) : finiteKernelForAllCurves := by
  intro p hp X p2 A U q n χ o k v hq nd hχ le hU om o1 vx r ξ c₀ rd xi ek
  replace s3 := s3 p X p2 A U q n χ o k v hq nd hχ le hU om o1 vx r ξ
  replace s4 := fun i (x : s5D U q) => sheetPlaces_property_holds p X p2 A U q n χ o k v hq nd hχ le hU om o1 vx r ξ i x.1 rd xi x.2
  have pp := hp.out
  have n0 : n ≠ 0 := fun e => nd (by simp [e])
  have N1 : 1 < n * p := pp.one_lt.trans_le (Nat.le_mul_of_pos_left p n0.bot_lt)
  have := Fact.mk N1
  obtain ⟨ρ, hρ⟩ := s5_rho (q := q) hχ le hU
  obtain ⟨o, rfl⟩ : ∃ o' : A.J, o'.1 = o := ⟨⟨o, om⟩, rfl⟩
  have on : ρ o ^ (n * p) = 1 := LinearMap.ext fun x => Subtype.ext (by
    rw [← map_pow, hρ]
    exact s5_in x.2.1 ((hU _).2 ⟨pow_mem om _, by rw [Subgroup.coe_pow, additiveMap_pow hχ om, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩))
  have pr : ∀ x : s5D U q, ∃ k, q ^ k • x = 0 := fun x => x.2.2.imp fun _ => Subtype.ext
  have ae : ∀ x : s5D U q, aeval (ρ o) (cyclotomic (n * p) ℤ) x = 0 ↔ aeval (cj RatModInt₂ o.1) (cyclotomic (n * p) ℤ) x.1 = 0 := fun x =>
    Subtype.ext_iff.trans (iff_of_eq (congrArg (· = 0) (s5_int (s5D U q).subtype.toAddMonoidHom (hρ o) _ x)))
  have dv := s5_div hq.pos (ncard_torsion_eq_pow le ek hq) pr
  refine ⟨fun h a => ?_, ?_⟩
  · obtain ⟨y, b, c⟩ := exists_nsmul_eq_of_aeval_cyclotomic_eq_zero hq nd on pr dv ⟨h, a.1⟩ ((ae _).2 a.2)
    exact ⟨y.1, ⟨y.2, (ae y).1 b⟩, congrArg Subtype.val c⟩
  have cnt := ncard_torsion_ker_cyclotomic_eq_pow_totient (ρ o) hq nd N1 (ncard_torsion_fixed_pow_eq_pow hχ le hU (levelsRanksParameters_holds p X p2 A).1 ek hq nd o1 hρ)
  choose sp h1 h2 using fun i x => (s4 i x).1
  have ad : ∀ i x y, sp i (x + y) = sp i x + sp i y := fun i x y => (h2 i _ _ (((s4 i x).2 _ (h1 i x)).1 _ _ y.2 (h1 i y))).symm
  obtain ⟨s, hs⟩ : ∃ s : s5D U q →+ Fin k → ℤ → DivisorClassGroup₂ p, ∀ x i a, s x i a = sp i (ρ (o ^ a) x) :=
    ⟨.mk' (fun x i a => sp i (ρ (o ^ a) x)) fun x y => funext fun i => funext fun a => (congrArg (sp i) (map_add _ x y)).trans (ad i _ _), fun _ _ _ => rfl⟩
  obtain ⟨τ, mv, -⟩ := (a0_holds p p2).1 1 1 0 (by simp)
  replace mv : InducesDivisorClassMap (fun x => (x.1, x.2 + 1)) τ := by simpa using mv
  obtain ⟨tp, c, an⟩ := a3_of a0_holds a2_holds p p2 q hq (fun e => nd (e ▸ dvd_mul_left _ _)) τ mv
  have ac := fun i => s5_ac hχ (vx i).1 (pow_mem om n) (by rw [additiveMap_pow hχ om, smul_smul, mul_comm p, nsmul_eq_mul, ZMod.natCast_self, zero_mul]) (by
    rw [additiveMap_pow hχ om, o1, nsmul_one, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt n0.bot_lt (lt_mul_of_one_lt_right n0.bot_lt pp.one_lt))
  choose ig j j1 j2 using ac
  choose h p1 p3 using fun i => (f4_holds p q n (j i) _ τ c pp hq nd (j1 i) tp an).1
  have ti : ∀ i, Function.Injective (τ ^ j i :) := fun i => ((Module.End.isUnit_iff _).1 ((IsUnit.of_pow_eq_one tp pp.ne_zero).pow _)).1
  have pe : ∀ x i a, s x i (a + n) = (τ ^ j i) (s x i a) := fun x i a => by
    rw [hs, hs, add_comm, zpow_add, zpow_natCast, map_mul, Module.End.mul_apply]
    refine (h2 i _ _ ?_).symm
    rw [hρ]
    exact ((s4 i _).2 _ (h1 i _)).2 _ _ τ (ig i) (j2 i) mv
  have sq : ∀ (x : s5D U q) i (a : ℕ) c, IsReducedClassOfCharacter U (v i) r ξ (cj RatModInt₂ (o.1 ^ a) x.1) c → s x i a = c := fun x i a c e => by
    rw [hs, zpow_natCast]
    refine (h2 i _ _ ?_).symm
    rw [hρ]
    exact e
  have si : ∀ i x, s (ρ o x) i = LinearMap.funLeft ℤ (DivisorClassGroup₂ p) (· + (1 : ℤ)) (s x i) := fun i x => funext fun a => by
    rw [LinearMap.funLeft_apply, hs, hs, zpow_add_one, map_mul, Module.End.mul_apply]
  refine ((s5_ker hq nd on pr dv f2_holds s si h p3 (fun t t1 t2 => ?_) cnt).image Subtype.val).subset
    fun x m => ⟨⟨x, m.1.1⟩, ⟨(ae _).2 m.1.2, funext fun i => s5_per n0 (ti i) (pe _ i) (fun _ => (map_zero _).symm) fun a => sq _ i a _ (m.2 i a)⟩, rfl⟩
  obtain ⟨y, y1, y2⟩ := s3 (fun i a => t i a.1) 1 rd xi (funext fun i => funext fun a => by rw [pow_one]; exact congrFun (congrFun t1 i) a.1)
  refine ⟨⟨y, y1⟩, funext fun i => s5_per n0 (ti i) (pe _ i) (fun a => ?_) fun a => sq _ i a _ (y2 i a)⟩
  obtain ⟨f, e⟩ := t2 i
  rw [e]
  exact s5_sh (p1 i) f a
theorem smallTowerFirstLemma_of_hypothesis (u3 : U3) : SmallTowerFirstLemma := by
  intro p _ X hp A U q n χ o k v c2 c3 a l kk mo c4 c5 c₀ eu g u i hu
  obtain ⟨r, hr⟩ := (wildInertiaAndTameGroup_holds p hp 1).2.2.1
  obtain ⟨ξ, hξ⟩ := mu_xi (Qb p)
  obtain ⟨τ, hτ, -⟩ := (a0_holds p hp).1 1 1 0 (by simp)
  replace hτ : InducesDivisorClassMap (fun x => (x.1, x.2 + 1)) τ := by simpa using hτ
  have s4 := fun j h => sheetPlaces_property_holds p X hp A U q n χ o k v c2 c3 a l kk mo c4 c5 r ξ j h hr hξ
  obtain ⟨dv, fi⟩ := finiteKernelForAllCurves_of_hypothesis u3 p X hp A U q n χ o k v c2 c3 a l kk mo c4 c5 r ξ c₀ hr hξ eu
  have L := fun h => mu_list (q := q) (h := h) a l kk i (List.ofFn u) (by simpa [List.mem_ofFn] using fun j => (hu j).1)
  rw [List.map_ofFn] at L
  unfold KillsFaithfulPart
  set P := (List.ofFn fun j => cj RatModInt₂ g - cj RatModInt₂ (u j)).prod
  replace L : ∀ h, IsPrimaryTorsionCharacter U q h → IsPrimaryTorsionCharacter U q (P h) ∧ (∀ x ∈ A.J, cj RatModInt₂ x (P h) = P (cj RatModInt₂ x h)) ∧ ∀ w ∈ List.ofFn u, ∃ y, IsPrimaryTorsionCharacter U q y ∧ P h = cj RatModInt₂ g y - cj RatModInt₂ w y := L
  have ae {h} (d : IsPrimaryTorsionCharacter U q h) (f : ℤ[X]) : aeval (cj RatModInt₂ o) f (P h) = P (aeval (cj RatModInt₂ o) f h) := by
    induction f using Polynomial.induction_on' with
    | add f f' x y => simp only [map_add, LinearMap.add_apply, x, y]
    | monomial e z => simp only [aeval_monomial, mu_pow, Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul, (L h d).2.1 _ (pow_mem mo e)]
  have key {h} (d : IsFaithfulTorsionCharacter U q (n * p) o h) : IsFaithfulTorsionCharacter U q (n * p) o (P h) ∧ ∀ j (e : ℕ), IsReducedClassOfCharacter U (v j) r ξ (cj RatModInt₂ (o ^ e) (P h)) 0 := by
    refine ⟨⟨(L h d.1).1, by rw [ae d.1, d.2, map_zero]⟩, fun j e => ?_⟩
    have d' := isPrimaryTorsionCharacter_conjAction d.1 (normalizes_kernel_level_of_isInertiaFixingCharacter l kk (isInertiaFixingCharacter_of_mem_group a (pow_mem mo e)))
    obtain ⟨y, dy, ey⟩ := (L _ d').2.2 (u j) (List.mem_ofFn.2 ⟨j, rfl⟩)
    have ig := Ig_mul_of_Ig (isInertiaFixingCharacter_of_mem_group a (inv_mem (hu j).1)) i
    have du := isPrimaryTorsionCharacter_conjAction dy (normalizes_kernel_level_of_isInertiaFixingCharacter l kk (isInertiaFixingCharacter_of_mem_group a (hu j).1))
    have dg := isPrimaryTorsionCharacter_conjAction dy (normalizes_kernel_level_of_isInertiaFixingCharacter l kk i)
    obtain ⟨⟨c, hc, -⟩, t⟩ := s4 j _ du
    have t2 := (t c hc).2 _ 0 τ ig (hu j).2 hτ
    rw [mu_cm a kk ig (hu j).1 dy, ← mu_mul, mul_inv_cancel_left, pow_zero, Module.End.one_apply] at t2
    obtain ⟨⟨c0, h0, -⟩, t0⟩ := s4 j _ (mu_sub dg du)
    have t3 := (t0 c0 h0).1 _ _ du hc
    rw [sub_add_cancel] at t3
    have : c0 = 0 := by simpa using (s4 j _ dg).1.unique t3 t2
    rwa [(L h d.1).2.1 _ (pow_mem mo e), ey, ← this]
  have dk (e : ℕ) : ∀ h, IsFaithfulTorsionCharacter U q (n * p) o h → ∃ y, IsFaithfulTorsionCharacter U q (n * p) o y ∧ q ^ e • y = h := by
    induction e with
    | zero => exact fun h d => ⟨h, d, by simp⟩
    | succ e ih =>
      intro h d
      obtain ⟨y, dy, rfl⟩ := ih h d
      obtain ⟨z, dz, rfl⟩ := dv y dy
      exact ⟨z, dz, by rw [pow_succ, mul_smul]⟩
  have ev := (eventually_all_finite (l := atTop) fi (p := fun x (e : ℕ) => q ^ e • x = 0)).2 fun x m => by
    obtain ⟨e, he⟩ := m.1.1.2
    filter_upwards [eventually_ge_atTop e] with b hb
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
    rw [pow_add, mul_smul, he, smul_zero]
  obtain ⟨e, he⟩ := ev.exists
  intro h d
  obtain ⟨y, dy, rfl⟩ := dk e h d
  rw [map_nsmul]
  exact he _ (key dy)
end ProPGrothendieck.CurvesOverTowers
