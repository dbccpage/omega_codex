import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.DeepNormalSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.JordanBlocks.InnerCriterion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.LineScaling
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.ChangeOfLift
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main

noncomputable section
namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open ProPGrothendieck.SO.M AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups MulAut Multiplicative
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {τ : Multiplicative ℤ_[p] →* MulAut F} {s : MulAut F} {q u : ℤ_[p]ˣ}
theorem continuous_aut_pow (c : Continuous s) (n : ℕ) : Continuous (s ^ n : MulAut F) := n.rec continuous_id fun _ i => by rw [pow_succ]; exact i.comp c
theorem Tg_pow (h : IsTwistedOuterPair τ s q) (N : ℕ) : IsTwistedOuterPair τ (s ^ N) (q ^ N) := ⟨h.1, continuous_aut_pow h.2.1 N, fun z => by
  have nI : (conj : F →* _).range.Normal := ⟨by rintro _ ⟨y, rfl⟩ g; exact ⟨g y, by ext; simp⟩⟩
  induction N with
  | zero => simp
  | succ N i => simpa [pow_succ', mul_assoc] using mul_mem (nI.1 _ i s) (h.2.2 ((q ^ N :) * z))⟩
omit [TopologicalSpace F] in
theorem ofAdd_action_pow_eq_mul_natCast (n : ℕ) (z : ℤ_[p]) : τ (ofAdd z) ^ n = τ (ofAdd (z * n)) := by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul']
omit [TopologicalSpace F] in
theorem exists_conj_compatible_pow {D : Type} [Group D] {ι : D →* F} {s' : MulAut D} (h : ∃ f, ∀ y, s (ι y) = f * ι (s' y) * f⁻¹) (n : ℕ) : ∃ f, ∀ y, (s ^ n) (ι y) = f * ι ((s' ^ n) y) * f⁻¹ := by
  obtain ⟨f, h⟩ := h
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n i => exact i.elim fun g o => ⟨s g * f, fun y => by simp [pow_succ', o, h, mul_assoc]⟩
variable [IsTopologicalGroup F]
theorem conjCyc_map_of_continuous₃ (c : Continuous s) {x y : F} : ConjCyc x y → ConjCyc (s x) (s y) := fun ⟨t, h⟩ =>
  ⟨s t, le_antisymm (by simpa using b0_le s.toMonoidHom c h.le) (by simpa using b0_le s.toMonoidHom c h.ge)⟩
theorem Cyc_eq_of_Pw {y w : F} (h : MarkedGraphOfGroups.IsPadicPower₄ p y u w) : Cyc w = Cyc y := by
  obtain ⟨e, c, rfl, rfl⟩ := h
  have : ∀ a b : ℤ_[p], e (ofAdd (a * b)) ∈ Cyc (e (ofAdd a)) := fun a b => PadicInt.denseRange_natCast.induction_on b ((Subgroup.isClosed_topologicalClosure _).preimage (c.comp (continuous_const_mul a)))
    fun n => by rw [← nsmul_eq_mul', ofAdd_nsmul, map_pow]; exact pow_mem (b0_self _) n
  exact le_antisymm (b0_min (by simpa using this 1 u)) (b0_min (by simpa using this u u⁻¹.1))
omit [IsTopologicalGroup F] in
theorem exists_Pw_conj_of_Kp {k n} {G : CuspidalGraphOfGroups F k n} (h : KeepsFlagsWithExponent s u G) (e) : ∃ f, MarkedGraphOfGroups.IsPadicPower₄ p (G.c e) u (f⁻¹ * s (G.c e) * f) := by
  obtain ⟨I, a, f, -, b⟩ := h
  obtain ⟨d, -, o⟩ := b (.inl (e, true))
  exact ⟨_, by rwa [a] at o⟩
theorem conjCyc_edge_of_Kp {k n} {G : CuspidalGraphOfGroups F k n} (h : KeepsFlagsWithExponent s u G) (e) : ConjCyc (G.c e) (s (G.c e)) := (exists_Pw_conj_of_Kp h e).imp fun f o => by simpa [mul_assoc] using cyc_conj_eq_cyc_conj f (Cyc_eq_of_Pw o)
end
theorem exists_infinite_vertex_or_pow_inner (vg : TwistedPairRestrictsToVertex) : ForallMarkedGraphs fun p _ F _ _ _ _ _ G => ∀ τ s (q u : ℤ_[p]ˣ), ∀ N ≠ (0 : ℕ), IsTwistedOuterPair τ s q → KeepsFlagsWithExponent s u G → KeepsFlagsWithExponent (τ (ofAdd N)) (1 : ℤ_[p]ˣ) G → (∃ n ≠ (0 : ℕ), N ∣ n ∧ ∀ v, ∃ f, ∀ d ∈ G.D v, τ (ofAdd n) d = f * d * f⁻¹) ∨
    ∃ (v : _) (M : MarkedGroupWithDouble p) (ι : M.Q →* F) (τ' : _) (s' : _), IsInfiniteOuterOrder τ' ∧ Continuous ι ∧ Function.Injective ι ∧ M.g = G.gv v ∧ M.n + 1 = G.nv v ∧ Tm M τ' s' q u ∧ (∃ f, ∀ y, s (ι y) = f * ι (s' y) * f⁻¹) ∧
      (∀ z : ℤ_[p], ∃ f, ∀ y, τ (ofAdd (N * z)) (ι y) = f * ι (τ' (ofAdd z) y) * f⁻¹) ∧ ∀ y ≠ 1, ∀ e f, f * ι y * f⁻¹ ∈ Cyc (G.c e) → y ∈ Cusp M.x := by
  intro p _ F _ _ _ _ _ _ k n g G x p2 pp gd rg τ s q u N N0 tg a b
  choose M ι τ' s' c1 c2 c3 c4 c5 c6 c7 c8 c9 using vg p F k n g G x p2 pp gd rg τ s q u N tg a b
  refine or_iff_not_imp_right.2 fun o => ?_
  choose m m0 w hw using fun v => show ∃ m ≠ (0 : ℕ), ∃ w, conj w = τ' v (ofAdd m) by
    by_contra! h
    exact o ⟨v, M v, ι v, τ' v, s' v, fun m a ⟨w, e⟩ => h m a w e, c1 v, c2 v, c4 v, c5 v, c6 v, c7 v, c8 v, c9 v⟩
  refine ⟨N * ∏ v, m v, mul_ne_zero N0 (Finset.prod_ne_zero_iff.2 fun v _ => m0 v), dvd_mul_right _ _, fun v => ?_⟩
  obtain ⟨j, e⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ v)
  obtain ⟨f, h⟩ := c8 v (m v * j)
  refine ⟨f * ι v (w v ^ j), fun d i => ?_⟩
  obtain ⟨y, rfl⟩ := (c3 v).ge i
  rw [e, Nat.cast_mul, Nat.cast_mul, h, ← ofAdd_action_pow_eq_mul_natCast, ← hw, ← map_pow conj, conj_apply, map_mul, map_mul, map_inv]
  group
theorem existsOneEdgeInvariantGraph_of_cutAlongOneLine (lv : M.ExistsDeepLevels₂) (fu : PowersKeepFlags) (b1 : B1) (il : InfiniteOnDeepLevels) (fl : InvariantFamilyOnLevel) (mg : CutAlongOneLine) : ExistsOneEdgeInvariantGraph := by
  intro p _ M τ s q u tm nq inf
  obtain ⟨n0, n1⟩ := MarkedSurfaceGroups.proTwoSectionsEllipticCurve_holds₄ p M
  have cn : ∀ k v, (∃ w, M.RaisesMarksToPower k v w) ↔ ∃ φ, M.IsDoubleOfAut k v φ := fun k v => ⟨fun ⟨w, h⟩ => ((n1 k v).1 w h).1.exists, fun ⟨_, _, w, _, h, _⟩ => ⟨w, h⟩⟩
  let B : Subgroup (MulAut M.Q × ℤ_[p]ˣ) := ⟨⟨⟨{z | ∃ φ, M.IsDoubleOfAut z.1 z.2 φ}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, ((n1 _ _).2 _ a).2.2.1 _ _ _ b⟩⟩, ⟨_, by simpa using n0 1⟩⟩, fun ⟨_, a⟩ => ⟨_, ((n1 _ _).2 _ a).2.1⟩⟩
  obtain ⟨-, N₀, lv⟩ := lv p M
  obtain ⟨N₁, il⟩ := il p M τ s q u tm inf
  obtain ⟨y, sl, h⟩ := b1 p M _ le_sup_left (fun k m => let ⟨z, a, e⟩ := (sup_le (by rintro _ ⟨g, rfl⟩; exact ⟨(_, 1), ⟨_, n0 g⟩, rfl⟩) ((Subgroup.closure_le _).2 (by
      rintro _ (rfl | rfl); exacts [⟨(_, u), (cn _ _).1 tm.2.1, rfl⟩, ⟨(_, 1), (cn _ _).1 (tm.2.2 _), rfl⟩])) : conj.range ⊔ .closure {s, τ (ofAdd 1)} ≤ B.map (.fst _ _)) m; ⟨z.2, e ▸ (cn _ _).2 a⟩) fun N => by
    obtain ⟨O, le, cr⟩ := exists_characteristic_level_le M.mk' M.pro (N ⊓ N₀ ⊓ N₁)
    obtain ⟨l, rfl⟩ := lv O fun y m => (le m).1.2
    exact ⟨l, fun y m => (le m).1.1, cr, fl p M τ s q u tm nq l cr (il l (fun y m => (le m).2) cr)⟩
  obtain ⟨G, gd, rg, cc⟩ := mg p M y sl
  have key : ∀ k v, (k, v) ∈ B → k ∈ ({s, τ (ofAdd 1)} : Set _) → ∃ N ≠ (0 : ℕ), ∀ j, KeepsFlagsWithExponent (k ^ (N * j)) (v ^ (N * j)) G := fun k v b m => by
    obtain ⟨a, a0, o⟩ := h k (le_sup_right (a := conj.range) (Subgroup.subset_closure m))
    obtain ⟨w, c, e⟩ := (cn _ _).2 (pow_mem b a)
    replace o : ∀ i i', ConjCyc (G.c i) ((k ^ a) (G.c i')) := fun i i' => by
      rw [Subsingleton.elim i 0, Subsingleton.elim i' 0]; exact conjCyc_trans (conjCyc_symm₂ cc) (conjCyc_trans o (conjCyc_map_of_continuous₃ c cc))
    obtain ⟨I, -, nb⟩ := graphOfGroupsFunctoriality_holds p M.Y.odd M.Q _ _ _ _ _ M.Q _ _ _ _ 1 1 G G (k ^ a) (v ^ a) M.pro M.mk' M.mk' gd gd c
      (fun j => ⟨w j, M.u j, (M.lop j).1, (M.lop j).2, by rw [show (k ^ a) (M.x j) = _ from e j]; simp [mul_assoc]⟩) (fun i => ⟨i, o i i⟩) fun i => ⟨i, o i i⟩
    obtain ⟨N, N0, r⟩ := fu p M.Q _ _ _ G _ M.Y.odd M.pro gd rg (k ^ a) _ I c nb
    exact ⟨a * N, mul_ne_zero a0 N0, fun j => by simpa only [mul_assoc, pow_mul _ a] using r j⟩
  obtain ⟨a, a0, k1⟩ := key s u ((cn _ _).1 tm.2.1) (.inl rfl)
  obtain ⟨b, b0, k2⟩ := key _ 1 ((cn _ _).1 (tm.2.2 _)) (.inr rfl)
  exact ⟨G, a * b, mul_ne_zero a0 b0, gd, rg, k1 b, by simpa only [ofAdd_action_pow_eq_mul_natCast, one_mul, one_pow, mul_comm b] using k2 a⟩
theorem isOfFinOrder_div_of_pow_div_pow {A : Type} [CommGroup A] {a b : A} {N : ℕ} (n : N ≠ 0) (h : IsOfFinOrder (a ^ N / b ^ N)) : IsOfFinOrder (a / b) := (div_pow a b N ▸ h).of_pow n
theorem em_of (vg : TwistedPairRestrictsToVertex) (tw : GraphTwists) (mn : ExistsOneEdgeInvariantGraph) : MultiplierRatioFiniteOrder := by
  intro p _ M
  induction e : 3 * M.g + M.n using Nat.strong_induction_on generalizing M with
  | _ c ih =>
  intro τ s q u tm nq inf
  obtain ⟨G, N, N0, gd, rg, a, b⟩ := mn p M τ s q u tm nq inf
  refine isOfFinOrder_div_of_pow_div_pow N0 ?_
  obtain ⟨n, n0, -, h⟩ | ⟨v, M', -, τ', s', i, -, -, e1, e2, t, -⟩ := exists_infinite_vertex_or_pow_inner vg p M.Q _ _ _ G _ M.Y.odd M.pro gd rg τ _ _ _ N N0 (Tg_pow tm.1 N) a b
  · rw [tw p M.Q _ _ _ G _ M.Y.odd M.pro gd rg τ _ _ _ n n0 (Tg_pow tm.1 N) inf a h, div_self']; exact .one
  refine ih _ ?_ M' rfl τ' s' _ _ t (fun o => nq (o.of_pow N0)) i
  have c1 : ∑ w, G.gv w + 1 = M.g + G.r := gd.2.2.2.1
  have c2 : ∑ w, G.nv w = 2 + (M.n + 1) := by
    simpa [PowerKeptOnFlags] using Fintype.card_congr ((Equiv.sigmaCongrRight G.ev).trans (Equiv.sigmaFiberEquiv G.vx))
  have c3 := Finset.card_nsmul_le_sum (Finset.univ.erase v) (fun w => 3 * G.gv w + G.nv w) 3 fun w _ => by have := (gd.1.1 w).2.1.2.1; omega
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v)] at c1 c2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin, smul_eq_mul] at c3
  omega
theorem hasMultiplier_one_of_one_parameter {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {τ} {s : MulAut Y.Q} {q u} (tp : A.IsInfiniteTwistedPairMultiplier τ s q u) (z) : HasMultiplier₂ (τ z) 1 := ⟨A.continuous_line_element tp z, fun f g cf cg => by
  have c : ∀ (f : Y.Q →* Multiplicative ℤ_[p]) y, Continuous f → Continuous fun z : ℤ_[p] => (f (τ (ofAdd z) y)).toAdd := fun f y c => continuous_toAdd.comp (c.comp (tp.1.comp (continuous_ofAdd.prodMk continuous_const)))
  refine PadicInt.denseRange_natCast.induction_on (p := fun z => ProPGrothendieck.om p (τ (ofAdd z) ∘ Y.a) (τ (ofAdd z) ∘ Y.b) f g = _) z.toAdd
    (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => ((c f (Y.a i) cf).mul (c g (Y.b i) cg)).sub ((c f (Y.b i) cf).mul (c g (Y.a i) cg))) continuous_const) fun n => And.right (show HasMultiplier₂ (τ (ofAdd n)) 1 from ?_) f g cf cg
  induction n with
  | zero => simpa using C.hasMultiplier_conj_one (1 : Y.Q)
  | succ n i => simpa [ofAdd_add] using C.multiplier_Hm_mul i (A.hasMultiplier_line_generator_one tp)⟩
theorem exists_invariant_orthogonal_family (ae : A.CyclicClassFiniteOrbit) (ng : FiniteOrbitFamilyNormalizer) {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {τ} {s : MulAut Y.Q} {q u} (tp : A.IsInfiniteTwistedPairMultiplier τ s q u) :
    ∃ S : Set Y.Q, S.Nonempty ∧ 1 ∉ S ∧ (∀ a ∈ S, ∀ b ∈ S, U.Og a b) ∧ ∀ k, k ∈ In Y ∨ k = s ∨ k = τ (ofAdd 1) → ∀ a ∈ S, k a ∈ S := by
  obtain ⟨x, x1, n, n0, h⟩ := ae p Y τ s q u tp
  have : MeasureValuedCocycles.Pf Y.Q := {}
  obtain ⟨E, _, _, _, j, κ, π, σ, l, -, -, -, cπ, kj, -, -, cl, a, b⟩ := sd_E (C.proP_surfaceGroup Y) tp.1
  have hD : ∀ k, k ∈ κ.range ↔ ∃ y z, k = conj y * τ z := fun k => ⟨fun ⟨e, o⟩ => ⟨_, _, o ▸ b e⟩, fun ⟨y, z, o⟩ => ⟨j y * σ z, by rw [b, (a z).2, map_mul, (a z).1, show π (j y) = 1 from kj.ge ⟨y, rfl⟩, one_mul, o]⟩⟩
  have iD : In Y ≤ κ.range := fun _ ⟨y, o⟩ => (hD _).2 ⟨y, 1, by simp [o]⟩
  have tD : τ (ofAdd 1) ∈ κ.range := (hD _).2 ⟨1, ofAdd 1, by simp⟩
  obtain ⟨H, cH, hH⟩ := mk_H tp.1 x (O := ⊤) isClosed_univ fun _ _ _ => trivial
  have np : 0 < ‖(n : ℤ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 n0)
  let B := IsUltrametricDist.closedBall_openAddSubgroup ℤ_[p] np
  obtain ⟨S, s1, s2, s3, s4⟩ := ng p Y E κ ⟨B.toAddSubgroup.toSubgroup.comap π, B.isOpen.preimage cπ⟩ (by
      simp only [b]; exact ((cl.comp continuous_fst).mul (tp.1.comp (cπ.prodMap continuous_id))).mul (cl.comp continuous_fst).inv) iD
    (by_contra fun o => let ⟨m, m0, _, w⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero o tD; tp.2.2.2.2 m m0.ne' w.1) (fun e => by simpa [b] using C.multiplier_Hm_mul (C.hasMultiplier_conj_one (l e)) (hasMultiplier_one_of_one_parameter tp (π e))) x x1 fun e m => by
    have k : ∀ z : ℤ_[p], ofAdd (n * z) ∈ H := fun z => PadicInt.denseRange_natCast.induction_on z (cH.preimage (continuous_ofAdd.comp (continuous_const_mul (n : ℤ_[p])))) fun i => by
      obtain ⟨g, o⟩ := h _ (.inr rfl)
      rw [← nsmul_eq_mul', ofAdd_nsmul]
      exact pow_mem ((hH _).2 ⟨g, trivial, mem_cyc_conj_iff₅.1 (by rw [ofAdd_action_pow_eq_mul_natCast, one_mul] at o; exact o)⟩) i
    obtain ⟨z, ez⟩ : ∃ z : ℤ_[p], n * z = (π e).toAdd := ⟨⟨((π e).toAdd : ℚ_[p]) / (n : ℤ_[p]), by rw [norm_div]; exact (div_le_one np).2 (mem_closedBall_zero_iff.1 m)⟩,
      Subtype.ext (mul_div_cancel₀ _ (PadicInt.coe_ne_zero.2 (norm_pos_iff.1 np)))⟩
    obtain ⟨g, -, o⟩ := (hH _).1 (k z)
    rw [ez, ofAdd_toAdd] at o
    exact ⟨l e * g, mem_cyc_conj_iff₅.2 (by simpa [b, mul_assoc] using o)⟩
  refine ⟨S, s1, s2, s3, ?_⟩
  rintro _ (⟨y, rfl⟩ | rfl | rfl)
  exacts [s4 _ (Subgroup.le_normalizer (iD ⟨y, rfl⟩)) (C.hasMultiplier_conj_one y).1, s4 _ (A.mem_normalizer_line_inner_group τ tp.1 hD tp.2.1.1 tp.2.2.2.1) tp.2.1.1, s4 _ (Subgroup.le_normalizer tD) (A.continuous_line_element tp _)]
theorem multiplierAndInner_of_oneEdgeInvariantGraph (ae : A.CyclicClassFiniteOrbit) (ng : FiniteOrbitFamilyNormalizer) (gs : FamilyGraphWithFlagPair) (vg : TwistedPairRestrictsToVertex) (tw : GraphTwists) (em : MultiplierRatioFiniteOrder) (ow : MultiplierLinesOrthogonal) (mn : ExistsOneEdgeInvariantGraph) : MultiplierAndInnerOnVertexGroups := by
  intro p _ Y τ s q u tp
  obtain ⟨cτ, hs, nq, rel, inf⟩ := id tp
  have pp := C.proP_surfaceGroup Y
  have tg : IsTwistedOuterPair τ s q := ⟨cτ, hs.1, A.conj_line_mul_inv_scaled_mem_inner τ cτ hs.1 rel⟩
  replace inf : IsInfiniteOuterOrder τ := fun n a => by simpa only [ofAdd_action_pow_eq_mul_natCast, one_mul] using inf n a
  obtain ⟨G₀, N₀, e₀, N0, g0, r0, a0, b0⟩ : ∃ (G : Σ k, CuspidalGraphOfGroups Y.Q k 0) (N : ℕ) (_ : Fin G.1), N ≠ 0 ∧ G.2.Good p (NodalSurfaceGroup.nl _) Y.g ∧ G.2.Rig ∧ KeepsFlagsWithExponent (s ^ N) (u ^ N) G.2 ∧ KeepsFlagsWithExponent (τ (ofAdd N)) (1 : ℤ_[p]ˣ) G.2 := by
    obtain ⟨S, s1, s2, s3, s4⟩ := exists_invariant_orthogonal_family ae ng tp
    obtain ⟨k, G, N, k0, h1, h2, h3, h4, h5, -⟩ := gs p Y τ s q u S tp s1 s2 s3 (fun g => s4 (conj g) (.inl ⟨g, rfl⟩)) fun k o => .inl (s4 k (.inr o))
    exact ⟨⟨k, G⟩, N, ⟨0, k0⟩, h1, h2, h3, h4, h5⟩
  have fo : IsOfFinOrder (u / q) := isOfFinOrder_div_of_pow_div_pow N0 (by
    obtain ⟨n, n0, -, h⟩ | ⟨v, M', -, τ', s', i, -, -, -, -, t, -⟩ := exists_infinite_vertex_or_pow_inner vg p Y.Q _ _ _ _ _ Y.odd pp g0 r0 τ _ _ _ N₀ N0 (Tg_pow tg N₀) a0 b0
    · rw [tw p Y.Q _ _ _ _ _ Y.odd pp g0 r0 τ _ _ _ n n0 (Tg_pow tg N₀) inf a0 h, div_self']; exact .one
    exact em p M' τ' s' _ _ t (fun o => nq (o.of_pow N0)) i)
  have ct := fun z => cτ.comp (Continuous.prodMk_right z)
  have pw : ∀ {D : Type} [Group D] [TopologicalSpace D] (ι : D →* Y.Q) {y v w}, Continuous ι → MarkedGraphOfGroups.IsPadicPower₄ p y v w → MarkedGraphOfGroups.IsPadicPower₄ p (ι y) v (ι w) := fun ι _ _ _ c ⟨e, a, b, d⟩ => ⟨ι.comp e, c.comp a, congrArg ι b, congrArg ι d⟩
  let S := {x : Y.Q | x ≠ 1 ∧ ExponentIsMultiplier s u x ∧ ∃ N ≠ (0 : ℕ), ∃ f, MarkedGraphOfGroups.IsPadicPower₄ p x (1 : ℤ_[p]ˣ) (f⁻¹ * τ (ofAdd N) x * f)}
  have cj : ∀ (k : MulAut Y.Q) (v : ℤ_[p]) x g, (∃ f, MarkedGraphOfGroups.IsPadicPower₄ p x v (f⁻¹ * k x * f)) → ∃ f, MarkedGraphOfGroups.IsPadicPower₄ p (g * x * g⁻¹) v (f⁻¹ * k (g * x * g⁻¹) * f) := fun k v x g ⟨f, h⟩ =>
    ⟨k g * f * g⁻¹, by simpa [mul_assoc] using pw (conj g).toMonoidHom ((continuous_const.mul continuous_id).mul continuous_const) h⟩
  have cy : ∀ (k : MulAut Y.Q) (v : ℤ_[p]ˣ) x, (∃ f, MarkedGraphOfGroups.IsPadicPower₄ p x v (f⁻¹ * k x * f)) → ∃ g, k x ∈ Cyc (g * x * g⁻¹) := fun k v x ⟨f, h⟩ => ⟨f, mem_cyc_conj_iff₅.2 ((Cyc_eq_of_Pw h).le (b0_self _))⟩
  obtain ⟨k, G, N, k0, n0, gd, rg, a, b, c⟩ := gs p Y τ s q u S tp ⟨_, (g0.2.1.1 e₀).1.1, ⟨N₀, N0, exists_Pw_conj_of_Kp a0 e₀⟩, N₀, N0, exists_Pw_conj_of_Kp b0 e₀⟩ (fun h => h.1 rfl)
    (fun x h y o => ow p Y s u hs (fun f => nq (by simpa using f.mul fo.inv)) x y h.2.1 o.2.1) (fun g x ⟨h1, ⟨n, h2, h3⟩, m, h4, h5⟩ => ⟨by simpa using h1, ⟨n, h2, cj _ _ x g h3⟩, m, h4, cj _ _ x g h5⟩) (by
      rintro _ (rfl | rfl)
      exacts [.inr fun x ⟨_, ⟨n, h2, h3⟩, _⟩ => ⟨n, h2, cy _ _ x h3⟩, .inr fun x ⟨_, _, n, h2, h3⟩ => ⟨n, h2, by simpa only [ofAdd_action_pow_eq_mul_natCast, one_mul] using cy _ _ x h3⟩])
  obtain ⟨_, m0, ⟨j, rfl⟩, h⟩ | ⟨v, M, ι, τ', s', i, c1, c2, -, -, t, c3, c4, c5⟩ := exists_infinite_vertex_or_pow_inner vg p Y.Q _ _ _ G _ Y.odd pp gd rg τ _ _ _ N n0 (Tg_pow tg N) a b
  · refine ⟨fo, k, G, k0, gd, _, m0, by simpa only [ofAdd_action_pow_eq_mul_natCast, one_mul] using h, fun e => ?_⟩
    rw [pow_mul]
    exact j.rec (conjCyc_refl₂ _) fun j i => by rw [pow_succ']; exact conjCyc_trans (conjCyc_edge_of_Kp a e) (conjCyc_map_of_continuous₃ (continuous_aut_pow hs.1 N) i)
  obtain ⟨H, m, m0, d1, -, d2, d3⟩ := mn p M τ' s' _ _ t (fun o => nq (o.of_pow n0)) i
  have tr : ∀ (k : MulAut Y.Q) (k' : MulAut M.Q) (v : ℤ_[p]ˣ), (∃ f, ∀ y, k (ι y) = f * ι (k' y) * f⁻¹) → KeepsFlagsWithExponent k' v H → ∃ f, MarkedGraphOfGroups.IsPadicPower₄ p (ι (H.c 0)) v (f⁻¹ * k (ι (H.c 0)) * f) := fun k k' v ⟨f, e⟩ o =>
    (exists_Pw_conj_of_Kp o 0).elim fun g w => ⟨f * ι g, by simpa [e, mul_assoc] using pw ι c1 w⟩
  obtain ⟨e, f, o⟩ := c (ι (H.c 0)) ⟨(map_ne_one_iff ι c2).2 (d1.2.1.1 0).1.1, ⟨N * m, mul_ne_zero n0 m0, by simpa only [pow_mul] using tr _ _ _ (exists_conj_compatible_pow c3 m) d2⟩, N * m, mul_ne_zero n0 m0, by
    simpa only [Nat.cast_mul] using tr _ _ _ (c4 m) d3⟩
  exact ((d1.2.1.1 0).2 (c5 _ (d1.2.1.1 0).1.1 e f o)).elim
end ProPGrothendieck.SO.SurfaceGraphMultiplier
