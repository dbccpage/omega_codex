import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Assembly

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open Multiplicative Function IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {D : Type} [Group D] [TopologicalSpace D]
theorem locallyConstant_hom_ext_two_marks (T : CuspidalExtension.ProPSurfaceGroup p 0 3 D) {G : Type} [Group G] [Finite G] (hG : IsPGroup p G) {t t' : D →* G} (l : IsLocallyConstant t) (l' : IsLocallyConstant t')
    (h : ∀ j : Fin 2, t' (T.c j.castSucc (ofAdd 1)) = t (T.c j.castSucc (ofAdd 1))) : t = t' := by
  have o : ∀ t : D →* G, t (T.c 0 (ofAdd 1)) * (t (T.c 1 (ofAdd 1)) * t (T.c 2 (ofAdd 1))) = 1 := fun t => by simpa [List.ofFn_succ] using AbsoluteGenusZero.l0_map T t
  have h0 : t' (T.c 0 (ofAdd 1)) = t (T.c 0 (ofAdd 1)) := h 0
  have h1 : t' (T.c 1 (ofAdd 1)) = t (T.c 1 (ofAdd 1)) := h 1
  have h2 : t' (T.c 2 (ofAdd 1)) = t (T.c 2 (ofAdd 1)) := by
    have := (o t').trans (o t).symm
    rw [h0, h1] at this
    exact mul_left_cancel (mul_left_cancel this)
  refine (T.univ G hG 1 1 (fun i => t (T.c i (ofAdd 1))) (by rw [AbsoluteGenusZero.l0_rel]; exact AbsoluteGenusZero.l0_map T t)).unique ⟨l, fun i => i.elim0, fun i => i.elim0, fun _ => rfl⟩ ⟨l', fun i => i.elim0, fun i => i.elim0, fun i => ?_⟩
  fin_cases i
  exacts [h0, h1, h2]
theorem kummer_character_const_factor {r : ℕ} {T : CuspidalExtension.ProPSurfaceGroup p 0 r D} {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {M : IntermediateField k F} {h : Ge M →* D} {ζ : ℕ → k} {x : F} {v : AbsoluteGenusZero.Cusp₂ T → k}
    (ku : AbsoluteGenusZero.HasKummerCharacters h ζ ⊤ x v) {a b m} (z0 : ζ m ≠ 0) (n : ¬ AbsoluteGenusZero.SameCuspClass ⊤ a b) {e : k} (e0 : e ≠ 0) {y : F} (hy : y ^ p ^ m = algebraMap k F e * ((x - algebraMap k F (v a)) / (x - algebraMap k F (v b)))) (s : Ge M) :
    s.1 y = (ζ m)⁻¹ ^ (AbsoluteGenusZero.ps ⊤ a b (h s)).appr m • y := by
  obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq e (pow_pos (Fact.out : p.Prime).pos m)
  have r0 : ρ ≠ 0 := fun o => e0 (by rw [o, zero_pow (pow_pos (Fact.out : p.Prime).pos m).ne'])
  have q := ku a b m (algebraMap k F ρ⁻¹ * y) n (by rw [mul_pow, hy, ← mul_assoc, ← map_pow, ← map_mul, inv_pow, inv_mul_cancel₀ e0, map_one, one_mul]) s trivial
  rw [map_mul, show s.1 (algebraMap k F ρ⁻¹) = algebraMap k F ρ⁻¹ from s.1.commutes (algebraMap k M ρ⁻¹), ← mul_smul_comm] at q
  rw [inv_pow, eq_inv_smul_iff₀ (pow_ne_zero _ z0)]
  exact mul_left_cancel₀ ((_root_.map_ne_zero _).2 (inv_ne_zero r0)) q
theorem k0_geo [Pf D] (p2 : p ≠ 2) (T : CuspidalExtension.ProPSurfaceGroup p 0 3 D) {F : Type} [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] {M : IntermediateField (PadicAlgCl p) F} {C} {h : Ge M →* D}
    (mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} (CuspGroups₄ T) M C h) : ∃ x : F, M = (PadicAlgCl p)⟮x⟯ ∧ (∃ ζ : ℕ → PadicAlgCl p, ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ∀ (k : Fin 2) y (t : D →* Multiplicative (ZMod (p ^ m))), y ^ p ^ m = x - (k : ℕ) →
      IsLocallyConstant t → (∀ j : Fin 2, t (T.c j.castSucc (ofAdd 1)) = ofAdd (if j = k then 1 else 0)) → ∀ s, s.1 y = ζ m ^ (t (h s)).toAdd.val • y) ∧
    ∀ (γ : RingAut F) (σ : RingAut (PadicAlgCl p)), γ x = x → AbsoluteGenusZero.Og γ σ → ∃ κ : AbsoluteGenusZero.CuspidalAut T, AbsoluteGenusZero.ActsByCuspidalAut h γ κ ∧ AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses κ ⊤ ∧ κ.1.2.1 = cyclotomicCharacter _ p σ := by
  have ly := AbsoluteGenusZero.layersGenusZero_holds
  obtain ⟨u, w, ζ, fm⟩ : ∃ (u : _ → AbsoluteGenusZero.Cusp₂ T → _) (w : _) (ζ : _), AbsoluteGenusZero.IsLayerCoordinateSystem h u w ζ :=
    AbsoluteGenusZero.at_of ly AbsoluteGenusZero.metabelianQuotients_holds₄ AbsoluteGenusZero.g0_holds (AbsoluteGenusZero.a1_of ly AbsoluteGenusZero.a0_holds) (AbsoluteGenusZero.a2_of ly AbsoluteGenusZero.a0_holds) p 0 D T F M C h p2 mc
  have K : AbsoluteGenusZero.LayerProperties T ⊤ := (ly p 0 D T ⊤ .top).2.1
  have cl : ∀ i j, AbsoluteGenusZero.SameCuspClass ⊤ (AbsoluteGenusZero.standardCusp T i) (AbsoluteGenusZero.standardCusp T j) ↔ i = j := fun i j => ⟨AbsoluteGenusZero.l0_sep (r := 0) T i j, fun e => by rw [e]; exact AbsoluteGenusZero.SameCuspClass.rfl⟩
  have tp : AbsoluteGenusZero.ThreeDistinctCuspClasses ⊤ (AbsoluteGenusZero.standardCusp T 0) (AbsoluteGenusZero.standardCusp T 2) (AbsoluteGenusZero.standardCusp T 1) := ⟨by rw [cl]; decide, by rw [cl]; decide, by rw [cl]; decide⟩
  have sp := fun a b => fm.1.sep ⊤ a b .top
  have gw := AbsoluteGenusZero.le_adjoin_normalisedCoordinate_and_mem_iff_fixed fm mc.1.2.1 .top tp
  have := mc.1.2.2.2.1
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) M).injective
  have : IsAlgClosure M F := ⟨inferInstance, inferInstance⟩
  have : IsGalois M F := {}
  refine ⟨AbsoluteGenusZero.wn u w ⊤ (AbsoluteGenusZero.standardCusp T 0) (AbsoluteGenusZero.standardCusp T 2) (AbsoluteGenusZero.standardCusp T 1), le_antisymm gw.1 (adjoin_simple_le_iff.2 ?_), ⟨fun m => (ζ m)⁻¹, fun m => ⟨(fm.1.prim m).inv, fun k y t hy lt ht s => ?_⟩⟩, fun γ σ e o => ?_⟩
  · obtain ⟨z, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) _).2 fun s => (gw.2 ⟨s, AbsoluteGenusZero.xa_ge M _⟩).1 trivial
    exact e ▸ z.2
  · have ne : ∀ {i j}, i ≠ j → u ⊤ (AbsoluteGenusZero.standardCusp T i) - u ⊤ (AbsoluteGenusZero.standardCusp T j) ≠ 0 := fun n => sub_ne_zero.2 fun e => n ((cl _ _).1 ((sp _ _).1 e))
    have k2 : ∀ j : Fin 2, j.castSucc ≠ 2 := by decide
    obtain ⟨e, e0, he⟩ : ∃ e ≠ 0, AbsoluteGenusZero.wn u w ⊤ (AbsoluteGenusZero.standardCusp T 0) (AbsoluteGenusZero.standardCusp T 2) (AbsoluteGenusZero.standardCusp T 1) - (k : ℕ) = algebraMap (PadicAlgCl p) F e *
        ((w ⊤ - algebraMap _ F (u ⊤ (AbsoluteGenusZero.standardCusp T k.castSucc))) / (w ⊤ - algebraMap _ F (u ⊤ (AbsoluteGenusZero.standardCusp T 2)))) := by
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact ⟨_, AbsoluteGenusZero.coordinate_ratio_ne_zero_of_tp sp tp, by rw [Fin.val_zero, Nat.cast_zero, sub_zero]; exact AbsoluteGenusZero.normalisedCoordinate_eq_const_mul_div⟩
      · refine ⟨_, div_ne_zero (ne (i := 0) (j := 2) (by decide)) (ne (i := 1) (j := 0) (by decide)), ?_⟩
        have a : w ⊤ - algebraMap _ F (u ⊤ (AbsoluteGenusZero.standardCusp T 2)) ≠ 0 := sub_ne_zero.2 fun e => AbsoluteGenusZero.transcendental_of_trdeg_one_le_adjoin mc.1.2.1 (fm.2 ⊤ .top).1.1 (e ▸ isAlgebraic_algebraMap _)
        have b := (_root_.map_ne_zero (algebraMap _ F)).2 (ne (i := 1) (j := 0) (by decide))
        rw [map_sub] at b
        rw [show ((1 : Fin 2).castSucc : Fin 3) = 1 from rfl, Fin.val_one, Nat.cast_one, AbsoluteGenusZero.wn, AbsoluteGenusZero.xr, map_div₀, map_sub, map_sub]
        field_simp
        ring
    have ps := K.ps (AbsoluteGenusZero.standardCusp T k.castSucc) (AbsoluteGenusZero.standardCusp T 2)
    let t' : D →* Multiplicative (ZMod (p ^ m)) := MonoidHom.mk' (fun d => ofAdd (PadicInt.toZModPow m (AbsoluteGenusZero.ps ⊤ (AbsoluteGenusZero.standardCusp T k.castSucc) (AbsoluteGenusZero.standardCusp T 2) d))) fun a b => by
      rw [ps.2.1 a trivial b trivial, map_add, ofAdd_add]
    have : NeZero (p ^ m) := ⟨(pow_pos (Fact.out : p.Prime).pos m).ne'⟩
    have et : t = t' := locallyConstant_hom_ext_two_marks T (IsPGroup.of_card (n := m) (by simp)) lt (((AbsoluteGenusZero.isLocallyConstant_toZModPow₅ m).comp_continuous (continuousOn_univ.1 ps.1)).comp ofAdd) fun j => by
      rw [ht, ← AbsoluteGenusZero.generator_top_standardCusp]
      show ofAdd (PadicInt.toZModPow m _) = _
      rw [ps.2.2]
      by_cases q : j = k <;> simp [AbsoluteGenusZero.dv, cl, k2, q]
    rw [et, kummer_character_const_factor (fm.2 ⊤ .top).2.1 ((fm.1.prim m).ne_zero (NeZero.ne _)) (mt (cl _ _).1 (k2 k)) e0 (hy.trans he) s, ← AbsoluteGenusZero.a2_val]
    rfl
  · obtain ⟨κ, a, b, c⟩ := AbsoluteGenusZero.surfaceZariskiDensity_of_layersGenusZero ly (AbsoluteGenusZero.xa_of ly AbsoluteGenusZero.metabelianQuotients_holds₄) (AbsoluteGenusZero.coordinateAutomorphismExtension_of_layersGenusZero ly AbsoluteGenusZero.a0_holds) p 0 D T F M C h p2 mc u w ζ γ σ fm o ⊤ _ _ _ .top tp e fun d => by
      obtain ⟨i, q, hq⟩ := d.2
      have ud : u ⊤ d = u ⊤ (AbsoluteGenusZero.standardCusp T i) := (sp _ _).2 ⟨q, trivial, Subtype.ext (funext hq)⟩
      have : AbsoluteGenusZero.cr u ⊤ (AbsoluteGenusZero.standardCusp T 0) (AbsoluteGenusZero.standardCusp T 2) (AbsoluteGenusZero.standardCusp T 1) d = AbsoluteGenusZero.cr u ⊤ (AbsoluteGenusZero.standardCusp T 0) (AbsoluteGenusZero.standardCusp T 2) (AbsoluteGenusZero.standardCusp T 1) (AbsoluteGenusZero.standardCusp T i) := congrArg (AbsoluteGenusZero.xr _ _ _) ud
      refine (congrArg σ this).trans (Eq.trans ?_ this.symm)
      obtain rfl | rfl | rfl : i = (0 : Fin 3) ∨ i = (1 : Fin 3) ∨ i = (2 : Fin 3) := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
      · simp [AbsoluteGenusZero.cr, AbsoluteGenusZero.xr]
      · rw [AbsoluteGenusZero.crossRatio_self_eq_one fm.1 .top tp, map_one]
      · simp [AbsoluteGenusZero.cr, AbsoluteGenusZero.xr]
    exact ⟨κ, a, c, b⟩
end ProPGrothendieck.MotivicMarkedExtensions.G
