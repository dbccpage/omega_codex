import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Divisors.AdeleMultiplication
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Ultraproducts.Orders
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.SimplePoleForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Finsupp IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G ProPGrothendieck.SurfaceActionLimitTower.A AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place IsUnif)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open AbsoluteGrothendieck.L0 (Qb)
theorem deg_mapDomain_place {k k' F E : Type} [Field k] [Field k'] [Field F] [Field E] [Algebra k F] [Algebra k' E] (σ : Place k F → Place k' E) (A : Dv k F) : deg (A.mapDomain σ) = deg A :=
  sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl
theorem reductionDivisorsAndGenus_of (_ : ReductionBasicStatement) (_ : HS) (_ : RiemannRochWithForms) (d0 : D0) (rp : ReductionPointsAndForms) : ReductionDivisorsAndGenus := by
  intro p hp F _ _ v D L p2 hv hc g x gn ga dx gd k _ _ ρ Y d r K rc re kn
  obtain ⟨d1, d2⟩ := d0 p F v D L p2 hv hc g x gn ga dx gd
  obtain ⟨p1, p2, -⟩ := rp p F v D L p2 hv hc g x gn ga dx gd k ρ Y d r K rc re kn
  obtain ⟨_, _, _, rfl⟩ := gn
  have mx := gd.1.1.1
  have al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F := by
    have := finiteDimensional_adjoin_of_transcendental₅ (k := Qb p) (f := (⟨x, mx⟩ : L)) fun o => transcendental_chart_coordinate hv hc gd.1.1 (o.algHom L.val)
    have := Algebra.IsAlgebraic.trans (Qb p)⟮(⟨x, mx⟩ : L)⟯ L F
    let φ : (Qb p)⟮(⟨x, mx⟩ : L)⟯ →+* (Qb p)⟮x⟯ := (algebraMap _ F).codRestrict _ fun a => (lift_adjoin_simple (Qb p) L ⟨x, mx⟩).le ⟨a, a.2, rfl⟩
    exact ⟨fun z => ((this.1 z).isIntegral.map_of_comp_eq φ (RingHom.id F) rfl).isAlgebraic⟩
  have res : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∃ U : Place (Qb p) L, V.comap (algebraMap L F) = U.1 := fun V pl =>
    ⟨⟨_, fun c => place_algebraMap_mem pl c, fun e => pl.1 (top_unique fun z _ => mem_valuationSubring_of_isIntegral₆ (R := L) (Algebra.IsIntegral.isIntegral z) V fun a => e.ge (ValuationSubring.mem_top a))⟩, rfl⟩
  have ext (U : Place (Qb p) L) : ∃ V, V.comap (algebraMap L F) = U.1 ∧ IsPlaceTrivialOnConstants (Qb p) V := (PadicSimpsonCocycles.exists_valuationSubring_extension (algebraMap L F) U.1).imp fun V e =>
    ⟨e, place_of_ne_top_of_isAlgClosed (fun o => U.2.2 (by rw [← e, o]; rfl)) fun c => e.ge (U.2.1 c)⟩
  have ex (U : Place (Qb p) L) : ∃ P : Place k Y.F, ∀ W V, V.comap (algebraMap L F) = U.1 → IsPlaceTrivialOnConstants (Qb p) V → IsSpecialFibrePoint₂ p v W → (PlaceLiesInResidueDisc L x W V ↔ ValuationLiesOverPlace v L r W P) := by
    obtain ⟨V₀, e₀, l₀⟩ := ext U
    obtain ⟨W₀, t₀, z₀⟩ := d1 V₀ l₀
    obtain ⟨P, o₀⟩ := p1 W₀ t₀
    refine ⟨P, fun W V e l t => ?_⟩
    have z := sz_congr_of_mem_iff mx (fun _ _ => .rfl) (fun a m => (mem_and_valuation_lt_one_iff_of_comap_eq e₀ ⟨a, m⟩).1.symm.trans (mem_and_valuation_lt_one_iff_of_comap_eq e ⟨a, m⟩).1) l z₀
    exact ⟨fun z' => ⟨t, fun a m a1 => Iff.trans ⟨mem_of_mem_of_sz_same_place hc gd t z' t₀ z m, mem_of_mem_of_sz_same_place hc gd t₀ z t z' m⟩ (o₀.2 a m a1)⟩,
      fun o => sz_congr_of_mem_iff mx (fun a m => (mem_iff_le_one_and_residue_mem_of_ov o₀ m).trans (mem_iff_le_one_and_residue_mem_of_ov o m).symm) (fun _ _ => .rfl) l z⟩
  choose σ hσ using ex
  have dk (P : Place k Y.F) : ∃ W A s, rdD (L := L) v D ρ d r x W P A s ∧ ∀ U, σ U = P ↔ ∃ V, V.comap (algebraMap L F) = U.1 ∧ PlaceLiesInResidueDisc L x W V := by
    obtain ⟨W, o⟩ := p2 P
    obtain ⟨t, u⟩ := exists_isUnif_thm P
    obtain ⟨a, m, a1, rfl⟩ := re.2.2 t
    replace a1 := a1.eq_of_not_lt fun l => u.1 ((residue_eq_zero_iff_abs_lt_one re m a1).2 l)
    obtain ⟨A, s, φ, hA, l, -, -, e, -, q⟩ := d2 W o.1 a (un_of_isUnif_residue re o m a1 u)
    have n := a0_L (hA.le s.2)
    refine ⟨W, A, ⟨s, n⟩, ⟨hv, hc, gd, re, o, Set.ext_iff.1 hA _, s.2, (CurveTowers.F.abv_eq_of_abv_sub_lt₂ hv (l.trans_eq a1.symm)).trans a1, (residue_eq_of_abs_sub_lt_one re m n a1.le l).symm ▸ u, (e 0 (by simp)).imp fun _ => And.left,
      fun V c z h => ⟨(q V c z h).1, fun a m l => ?_⟩⟩, fun U => ⟨fun e => (ext U).imp fun V h => ⟨h.1, (hσ U W V h.1 h.2 o.1).2 (e ▸ o)⟩, fun ⟨V, e, z⟩ => Subtype.ext (SetLike.ext fun y => ?_)⟩⟩
    · obtain ⟨b, -, b1, b2⟩ := (q V c z h).2 ⟨a, m⟩
      simpa [place_residue_unique z.1 b1 (d := 0) (by simpa using l)] using b2
    · obtain ⟨a, m, a1, rfl⟩ := re.2.2 y
      exact (((hσ U W V e z.1 o.1).1 z).2 a m a1).symm.trans (o.2 a m a1)
  have os (f : L) (f1 : v f = 1) (P) : (dv (Qb p) f).mapDomain σ P = ord P (r f) := let ⟨_, _, _, H, h⟩ := dk P; H.sum h res f f1
  have ig : IsRiemannGenus k Y.F (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen (Qb p) L) := by
    obtain ⟨γ, hγ⟩ := riemann (k := k) (F := Y.F)
    have r1 := residue_div_of_abs_eq_one re (one_mem _) (one_mem _) v.map_one.le v.map_one
    rw [div_one, div_self (residue_ne_zero_of_abs_eq_one re (one_mem _) v.map_one)] at r1
    obtain ⟨R, h⟩ := rk_res hγ (x := r x) (by rw [(re.1 x mx x mx gd.1.1.2.1 gd.1.1.2.1).2.2.2, dx, r1]) kn
    have h0 := h.rr hγ 0
    have h1 := h.rr hγ K
    rw [sub_self, riemannRochDim_zero] at h1
    rw [sub_zero, riemannRochDim_zero, deg_zero] at h0
    let D' : Derivation (Qb p) L L := Derivation.mk' ⟨⟨fun a => ⟨D a, (gd.1.2.2.2.2 a a.2).1⟩, fun a b => Subtype.ext (by simp)⟩, fun c a => Subtype.ext (by simp)⟩ fun a b => Subtype.ext (by simp)
    let M : NodalCurveReduction.CoordinatisedFunctionField (Qb p) := ⟨L⟩
    have e (a : L) : D' a = D' M.x * AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx (Qb p) L a := by
      have : D' a + (1 - D' M.x) * AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx (Qb p) L a = AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx (Qb p) L a :=
        DFunLike.congr_fun (NodalCurveReduction.derivation_eq_dx M (D' + (1 - D' M.x) • AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx (Qb p) L) (by
          show D' M.x + (1 - D' M.x) * AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx (Qb p) M.F M.x = 1
          rw [NodalCurveReduction.dx_coordinate_eq_one]; ring)) a
      linear_combination this
    have e0 : D' M.x ≠ 0 := fun o => by simpa [o, D', dx] using congrArg Subtype.val (e ⟨x, mx⟩)
    have e1 : (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dw (Qb p) (D' M.x)⁻¹).mapDomain σ = K := Finsupp.ext fun P => by
      obtain ⟨W, A, s, H, h⟩ := dk P
      have q := kn P _ H.un
      rw [(re.1 s s.2 s s.2 H.s1.le H.s1.le).2.2.2] at q
      have l : v (D s) ≤ 1 := by simpa [H.s1, dx] using (gd.1.2.2.2.2 s s.2).2
      have := mapDomain_apply_eq_zero_of_fiber_eq_zero (σ := σ) (P := P) (A := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dw (Qb p) (D' M.x)⁻¹ + dv (Qb p) (D' s)) fun U o => by
        obtain ⟨V, e', z⟩ := (h U).1 o
        obtain ⟨c, c1, -⟩ := z.2 _ (H.hA.1 H.sA)
        rw [Finsupp.add_apply, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.form_divisor_apply_eq_formOrder, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ordw_eq_ord_div_dx_uniformizer U (H.u1 z e' c1), principalDivisor_apply₂, div_eq_mul_inv, ← mul_inv, ← e, ord_inv, map_sub, D'.map_algebraMap, sub_zero, neg_add_cancel]
      rw [mapDomain_add, Finsupp.add_apply, os (D' s) (l.eq_of_not_lt fun o => q.1 ((residue_eq_zero_iff_abs_lt_one re (D' s).2 l).2 o))] at this
      exact (eq_neg_of_add_eq_zero_left this).trans q.2.symm
    have e2 := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_form_divisor_eq_two_genus_sub_two (k := Qb p) (inv_ne_zero e0)
    rw [← deg_mapDomain_place σ, e1] at e2
    rwa [show (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen (Qb p) L : ℤ) = γ by omega]
  refine ⟨ig, σ, hσ, fun A => ⟨fun f f1 e P => by rw [show A = dv (Qb p) f from Finsupp.ext e, os f f1], fun dA h m => ?_⟩⟩
  let R (A : Dv (Qb p) L) : Submodule k Y.F :=
    { carrier := {h | ∃ f ∈ RiemannRochSubmodule₅ A, v f.1 ≤ 1 ∧ r f = h}
      zero_mem' := ⟨0, zero_mem _, by simp, (residue_eq_zero_iff_abs_lt_one re (zero_mem _) (by simp)).2 (by simp)⟩
      add_mem' := fun ⟨a, a0, a1, a2⟩ ⟨b, b0, b1, b2⟩ => ⟨a + b, add_mem a0 b0, CurveTowers.F.abv_add_le_of_le_of_le hv a1 b1, a2 ▸ b2 ▸ (re.1 a a.2 b b.2 a1 b1).1⟩
      smul_mem' := fun z _ ⟨a, a0, a1, a2⟩ => by
        obtain ⟨c, c1, rfl⟩ := rc.2 z
        refine ⟨c • a, Submodule.smul_mem _ _ a0, (CurveTowers.F.abv_smul_eq_norm_mul hc c a.1).trans_le (mul_le_one₀ c1 (v.nonneg _) a1), ?_⟩
        rw [show (c • a).1 = algebraMap _ F c * a from Algebra.smul_def c a.1, (re.1 _ (L.algebraMap_mem c) a a.2 ((hc c).trans_le c1) a1).2.1, re.2.1 c c1, a2, Algebra.smul_def] }
  have le (A) : R A ≤ RiemannRochSubmodule₅ (A.mapDomain σ) := by
    rintro _ ⟨f, f0, f1, rfl⟩
    refine (mem_riemannRochSpace _ _).2 (f1.eq_or_lt.symm.imp (residue_eq_zero_iff_abs_lt_one re f.2 f1).2 fun o P => ?_)
    have := mapDomain_nonneg (f := σ) (g := A + dv (Qb p) f) (fun U => by
      have := ((mem_riemannRochSpace _ _).1 f0).resolve_left (by rintro rfl; simp at o) U
      rw [Finsupp.add_apply, principalDivisor_apply₂, Finsupp.zero_apply]; omega) P
    rw [mapDomain_add, Finsupp.add_apply, os f o, Finsupp.zero_apply] at this
    omega
  have dim (n : ℕ) : ∀ A, n ≤ dm (Qb p) (LL A) → n ≤ Module.finrank k (R A) := by
    induction n with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ n ih =>
      intro A l
      obtain ⟨f, f0, f1⟩ := (riemannRochDim_pos_iff A).1 (by omega)
      obtain ⟨c, -, c1⟩ := exists_ne_zero_abs_smul_eq_one hc gd f.2 (by simpa using f0)
      have := infinite_places (k := k) (F := Y.F)
      obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset (A.mapDomain σ + dv k (r (c • f).1)).support
      obtain ⟨W, B, s, H, h⟩ := dk P
      obtain ⟨V, z⟩ := H.ex
      obtain ⟨U, e⟩ := res V z.1
      have := riemannRochDim_add_single_le (A - single U 1) U
      rw [sub_add_cancel] at this
      have := finiteDimensional_riemannRochSpace₂ (A.mapDomain σ)
      have := Submodule.finiteDimensional_of_le (le A)
      refine (ih (A - single U 1) (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge
        (fun _ ⟨a, a0, a1⟩ => ⟨a, riemannRochSpace_mono₁₂ (sub_le_self _ (single_nonneg.2 zero_le_one)) a0, a1⟩) fun o => ?_))
      have := ((mem_riemannRochSpace _ _).1 (le _ (o ⟨c • f, Submodule.smul_mem _ _ ((mem_riemannRochSpace _ _).2 (.inr f1)), c1.le, rfl⟩))).resolve_left (residue_ne_zero_of_abs_eq_one re (c • f).2 c1) P
      rw [mapDomain_sub, mapDomain_single, (h U).2 ⟨V, e, z⟩, Finsupp.sub_apply, single_eq_same] at this
      rw [notMem_support_iff, Finsupp.add_apply, principalDivisor_apply₂] at hP
      omega
  have := finiteDimensional_riemannRochSpace₂ (A.mapDomain σ)
  have a1 := riemannRoch_of_two_mul_genus_sub_one_le_deg ig (D := A.mapDomain σ) (by rwa [deg_mapDomain_place])
  have a2 := riemannRoch_of_two_mul_genus_sub_one_le_deg AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.isRiemannGenus_genus dA
  rw [deg_mapDomain_place, ← a2, Nat.cast_inj] at a1
  obtain ⟨f, f0, f1⟩ := (Submodule.eq_of_le_of_finrank_le (le A) (dim _ A a1.le)).ge ((mem_riemannRochSpace _ _).2 m)
  exact ⟨f, (mem_riemannRochSpace _ _).1 f0, f1⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
