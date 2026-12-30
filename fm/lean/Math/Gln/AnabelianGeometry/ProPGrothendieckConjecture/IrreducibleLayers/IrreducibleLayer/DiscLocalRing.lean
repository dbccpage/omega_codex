import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.IntegralOrder

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField Polynomial ProPGrothendieck.MarkedLine ProPGrothendieck.FinitelyGeneratedFields ProPGrothendieck.MeasureValuedCocycles
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap)
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint)
section
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {x : Ω} [Algebra.IsAlgebraic k⟮x⟯ Ω] {R V : ValuationSubring Ω} {O : ValuationSubring k} {a : k}
  {P : k → ValuationSubring Ω} {B : Subring Ω}
variable (x R V O a P B) in
structure duS : Prop where
  t : Transcendental k x
  G : LiesOverGaussPoint O x R
  v : ∀ c, algebraMap k Ω c ∈ V ↔ c ∈ O
  m : a ∈ O
  l : V.valuation (x - algebraMap k Ω a) < 1
  pl : ∀ b, isPlaceOver₂ x (P b) b
  mb : ∀ w, w ∈ B ↔ ∀ g : Ω ≃ₐ[k⟮x⟯] Ω, g w ∈ R ∧ ∀ b, O.valuation (b - a) < 1 → g w ∈ P b
variable (h : duS x R V O a P B)
include h
theorem duS.le {w} (m : w ∈ B) : w ∈ V := by
  have := hs_gal k⟮x⟯
  have e : ∀ u, u ∈ R.toSubring ⊓ ⨅ b, ⨅ _ : O.valuation (b - a) < 1, (P b).toSubring ↔ u ∈ R ∧ ∀ b, O.valuation (b - a) < 1 → u ∈ P b := fun u => by simp [Subring.mem_iInf]
  exact mem_valuationSubring_of_conjugates_mem (F := k⟮x⟯) _ (fun u o => mem_valuationSubring_of_regular_on_disc h.t h.G h.v h.m h.l h.pl u.2 ((e _).1 o).1 ((e _).1 o).2) fun g => (e _).2 ((h.mb w).1 m g)
omit [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic k⟮x⟯ Ω] in
theorem duS.c {c} (m : c ∈ O) : algebraMap k Ω c ∈ B := (h.mb _).2 fun g => (adjoin_algEquiv_algebraMap g c).symm ▸ ⟨(h.G.1 c).2 m, fun b _ => (h.pl b).c c⟩
omit [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic k⟮x⟯ Ω] in
theorem duS.st (g : Ω ≃ₐ[k⟮x⟯] Ω) {w} (m : w ∈ B) : g w ∈ B := (h.mb _).2 fun g' => (h.mb w).1 m (g' * g)
theorem duS.gi {b} (o : O.valuation (b - a) < 1) {g g' : Ω ≃ₐ[k⟮x⟯] Ω} (i : ∀ s ∈ B, (P b).valuation (g s) < 1 → V.valuation s < 1) (j : ∀ s ∈ B, (P b).valuation (g' s) < 1 → V.valuation s < 1) :
    ∀ w ∈ B, V.valuation ((g'⁻¹ * g) w - w) < 1 := fun w m => by
  obtain ⟨c, l⟩ := (h.pl b).res h.t (((h.mb w).1 m g).2 b o)
  have n : c ∈ O := by_contra fun n => by
    have z : c ≠ 0 := fun e => n (e ▸ O.zero_mem)
    refine (i _ (mul_mem (h.c ((O.mem_or_inv_mem (-c)).resolve_left (by simpa using n))) m |> add_mem (one_mem _)) ?_).ne (V.valuation.map_one_add_of_lt ?_)
    · rwa [map_add, map_one, map_mul, adjoin_algEquiv_algebraMap, show 1 + algebraMap k Ω (-c)⁻¹ * g w = algebraMap k Ω (-c)⁻¹ * (g w - algebraMap k Ω c) by simp [mul_sub, z]; ring, map_mul, (h.pl b).u (by simpa), one_mul]
    · rw [map_mul]
      exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (h.le m))).trans_lt ((valuation_map_lt_one_iff₅ _ h.v _).2 ((valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr (by simpa using n))))
  simpa using V.valuation.map_sub_lt (j _ (sub_mem (h.st (g'⁻¹ * g) m) (h.c n)) (by simpa [adjoin_algEquiv_algebraMap] using l)) (i _ (sub_mem m (h.c n)) (by simpa [adjoin_algEquiv_algebraMap] using l))
theorem duS.mu {w} (r : ∀ g : Ω ≃ₐ[k⟮x⟯] Ω, g w ∈ R) (i : ∀ b, O.valuation (b - a) < 1 → ∀ g : Ω ≃ₐ[k⟮x⟯] Ω, (∀ s ∈ B, (P b).valuation (g s) < 1 → V.valuation s < 1) → g w ∈ P b) :
    ∃ s ∈ B, V.valuation s = 1 ∧ s * w ∈ B := by
  classical
  have := hs_gal k⟮x⟯
  obtain ⟨T, e⟩ := exists_finset_mem_places_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic (R := k⟮x⟯) w)
  have : ∀ b, ∃ s ∈ B, V.valuation s = 1 ∧ (O.valuation (b - a) < 1 → ∀ g : Ω ≃ₐ[k⟮x⟯] Ω, g (s * w) ∈ P b) := fun b => by
    by_cases o : O.valuation (b - a) < 1
    · exact (exists_unit_multiplier_conjugates_mem ((h.pl b).ar h.t) (fun s m => ⟨h.le m, fun g => ((h.mb s).1 m g).2 b o⟩) (i b o)).imp fun s q => ⟨q.1, q.2.1, fun _ => q.2.2⟩
    · exact ⟨1, one_mem _, map_one _, fun q => (o q).elim⟩
  choose s s1 s2 s3 using this
  have q := fun T : Finset k => (h.mb _).1 (prod_mem (t := T) fun b _ => s1 b)
  refine ⟨∏ b ∈ T, s b, prod_mem fun b _ => s1 b, by simp [s2], (h.mb _).2 fun g => ⟨map_mul g _ w ▸ mul_mem (q T g).1 (r g), fun b o => ?_⟩⟩
  by_cases m : b ∈ T
  · rw [← Finset.prod_erase_mul _ _ m, mul_assoc, map_mul]
    exact mul_mem ((q _ g).2 b o) (s3 b o g)
  · exact map_mul g _ w ▸ mul_mem ((q T g).2 b o) (e _ b ((h.pl b).cm g) m)
theorem duS.un {y : Ω} (y0 : y ≠ 0) (yP : ∀ Q b, isPlaceOver₂ x Q b → O.valuation (b - a) < 1 → ∀ s : Ω ≃ₐ[k⟮x⟯] Ω, IsInertiaMap Q s → s y = y)
    (yI : ∀ g : Ω ≃ₐ[k⟮x⟯] Ω, (∀ w ∈ B, V.valuation (g w - w) < 1) → ∃ c, g y = algebraMap k Ω c * y) : ∃ f, R.valuation (f * y) = 1 ∧ ∀ g : Ω ≃ₐ[k⟮x⟯] Ω, g f = f ∧
      ∀ b, O.valuation (b - a) < 1 → (∀ s ∈ B, (P b).valuation (g s) < 1 → V.valuation s < 1) → (P b).valuation (f * g y) = 1 := by
  classical
  have : ∀ b, ∃ n : ℤ, ∀ g : Ω ≃ₐ[k⟮x⟯] Ω, O.valuation (b - a) < 1 → (∀ s ∈ B, (P b).valuation (g s) < 1 → V.valuation s < 1) → (P b).valuation (g y / (x - algebraMap k Ω b) ^ n) = 1 := fun b => by
    by_contra! q
    obtain ⟨g', o, j, -⟩ := q 0
    obtain ⟨n, e⟩ := ((h.pl b).cm g').ur h.t y0 (yP _ b ((h.pl b).cm g') o)
    obtain ⟨g, -, i, u⟩ := q n
    obtain ⟨c, f⟩ := yI _ (h.gi o i j)
    replace f : g y = algebraMap k Ω c * g' y := by simpa [adjoin_algEquiv_algebraMap] using congrArg g' f
    rw [f, mul_div_assoc, map_mul, (h.pl b).u (by rintro rfl; simp [y0] at f), one_mul] at u
    exact u (by simpa only [RingHom.coe_coe, map_div₀ g', map_zpow₀ g', map_sub, adjoin_algEquiv_algebraMap, adjoin_algEquiv_generator] using (NodalCurveReduction.valuation_map_eq_one_iff₃ (g' : Ω →+* Ω) (fun _ => .rfl) _).2 e)
  choose n e using this
  obtain ⟨T, e1⟩ := exists_finset_mem_places_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic (R := k⟮x⟯) y)
  obtain ⟨T', e2⟩ := exists_finset_mem_places_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic (R := k⟮x⟯) y⁻¹)
  have u : ∀ b (T : Finset k), b ∉ T → (P b).valuation (∏ c ∈ T, (x - algebraMap k Ω c) ^ n c) = 1 := fun b T m => by
    rw [map_prod]
    refine Finset.prod_eq_one fun c o => ?_
    rw [map_zpow₀, show x - algebraMap k Ω c = aeval x (X - C c : k[X]) by rw [map_sub, aeval_X, aeval_C], (h.pl b).f (f := X - C c) (by simpa [sub_eq_zero] using (ne_of_mem_of_not_mem o m).symm), one_zpow]
  obtain ⟨c, r⟩ := ((MarkedExtensions₂.M.gaussPoints_holds k Ω x h.t O).2 R h.G).2.2 (y / ∏ c ∈ T ∪ T', (x - algebraMap k Ω c) ^ n c) (Algebra.IsAlgebraic.isAlgebraic _)
    (div_ne_zero y0 (Finset.prod_ne_zero_iff.2 fun c _ => zpow_ne_zero _ fun o => transcendental_of_pow_eq_sub (a := c) h.t (pow_one _) (o ▸ isAlgebraic_zero)))
  refine ⟨algebraMap k Ω c / ∏ c ∈ T ∪ T', (x - algebraMap k Ω c) ^ n c, by rwa [div_mul_comm, mul_comm], fun g => ⟨by simp [adjoin_algEquiv_algebraMap, adjoin_algEquiv_generator], fun b o i => ?_⟩⟩
  rw [div_mul_comm, map_mul, (h.pl b).u (by rintro rfl; simp at r), mul_one]
  by_cases m : b ∈ T ∪ T'
  · rw [← Finset.mul_prod_erase _ _ m, ← div_div, map_div₀, e b g o i, u b _ (Finset.notMem_erase _ _), div_one]
  · rw [map_div₀, u b _ m, div_one]
    rw [Finset.mem_union, not_or] at m
    exact (NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ ..).2 ⟨by simpa, e1 _ b ((h.pl b).cm g) m.1, map_inv₀ g y ▸ e2 _ b ((h.pl b).cm g) m.2⟩
theorem duS.one {y : Ω} (y0 : y ≠ 0) (yR : ∀ g : Ω ≃ₐ[k⟮x⟯] Ω, ∃ d : Ω ≃ₐ[k⟮x⟯] Ω, SurfaceActionWeightCriterion.PreservesValuationSubring₃ d R ∧ g y = d y) (yP : ∀ Q b, isPlaceOver₂ x Q b → O.valuation (b - a) < 1 → ∀ s : Ω ≃ₐ[k⟮x⟯] Ω, IsInertiaMap Q s → s y = y)
    (yI : ∀ g : Ω ≃ₐ[k⟮x⟯] Ω, (∀ w ∈ B, V.valuation (g w - w) < 1) → ∃ c, g y = algebraMap k Ω c * y) {g : Ω ≃ₐ[k⟮x⟯] Ω} (i : ∀ w ∈ B, V.valuation (g w - w) < 1) {c} (cv : c ∈ V) (e : g y = c * y) :
    V.valuation (c - 1) < 1 := by
  obtain ⟨f, r, q⟩ := h.un y0 yP yI
  have r' : ∀ g : Ω ≃ₐ[k⟮x⟯] Ω, R.valuation (g (f * y)) = 1 := fun g => by
    obtain ⟨d, u, e⟩ := yR g
    rw [map_mul g, (q g).1, e, ← (q d).1, ← map_mul d]
    exact (NodalCurveReduction.valuation_map_eq_one_iff₃ (d : Ω →+* Ω) u _).2 r
  have q' := fun b o (g : Ω ≃ₐ[k⟮x⟯] Ω) i => (congrArg (P b).valuation ((map_mul g f y).trans (congrArg (· * g y) (q g).1))).trans ((q g).2 b o i)
  replace e : g (f * y) = c * (f * y) := by rw [map_mul, (q g).1, e, mul_left_comm]
  clear q
  generalize f * y = w at *
  obtain ⟨s, s1, s2, s3⟩ := h.mu (fun g => ((NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ ..).1 (r' g)).2.1) fun b o g i => ((NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ ..).1 (q' b o g i)).2.1
  obtain ⟨u, -, u2, u3⟩ := h.mu (w := w⁻¹) (fun g => map_inv₀ g w ▸ ((NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ ..).1 (r' g)).2.2) fun b o g i => map_inv₀ g w ▸ ((NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ ..).1 (q' b o g i)).2.2
  have v : V.valuation w = 1 := (NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ ..).2 ⟨((NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ ..).1 r).1, (unit_mul_mem_valuationSubring_iff s2).1 (h.le s3), (unit_mul_mem_valuationSubring_iff u2).1 (h.le u3)⟩
  have := V.valuation.map_sub_lt (i _ s3) (show V.valuation ((g s - s) * c * w) < 1 by
    rw [map_mul, v, mul_one, map_mul]; exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 cv)).trans_lt (i _ s1))
  rwa [map_mul g, e, show g s * (c * w) - s * w - (g s - s) * c * w = s * w * (c - 1) by ring, map_mul, map_mul, s2, v, one_mul, one_mul] at this
end
theorem discHasNoDegreePCover_holds : DiscHasNoDegreePCover := by
  intro p _ k Ω Q _ _ _ _ _ x z _ _ _ _ _ ρ N O R V a t pp hN op G hR v m l iz sz hP s is
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := hs_gal k⟮x⟯
  replace v : ∀ c, algebraMap k Ω c ∈ V ↔ c ∈ O := fun c => by rw [← v]; rfl
  choose P p1 p2 p3 using exists_valuationSubring_valuation_sub_const_lt_one x t
  let B := ⨅ g : Ω ≃ₐ[k⟮x⟯] Ω, (R.toSubring ⊓ ⨅ b, ⨅ _ : O.valuation (b - a) < 1, (P b).toSubring).comap (g : Ω →+* Ω)
  have h : duS x R V O a P B := ⟨t, G, v, m, l, fun b => ⟨⟨p1 b, fun u o => let ⟨c, e⟩ := exists_algebraMap_eq_of_isAlgebraic₆ o; e ▸ p2 b c⟩, p3 b⟩, fun w => by simp only [B, Subring.mem_iInf, Subring.mem_comap, Subring.mem_inf]; rfl⟩
  clear_value B
  have le : Subring.closure (insert x (algebraMap k Ω '' O)) ≤ B := Subring.closure_le.2 (by
    rintro _ (rfl | ⟨c, o, rfl⟩)
    exacts [(h.mb _).2 fun g => (adjoin_algEquiv_generator g).symm ▸ ⟨(R.valuation_le_one_iff _).1 (by simpa using (G.2 0 O.zero_mem).le), fun b _ => (h.pl b).m⟩, h.c o])
  have zB : z ∈ B := (h.mb z).2 fun g => ⟨mem_valuationSubring_of_isIntegral₈ (V := R.comap (g : Ω →+* Ω)) (fun c => ((h.mb _).1 (le c.2) g).1) iz, fun b o => mem_valuationSubring_of_isIntegral₈ (V := (P b).comap (g : Ω →+* Ω)) (fun c => ((h.mb _).1 (le c.2) g).2 b o) iz⟩
  let I : Subgroup (MulAction.stabilizer (Ω ≃ₐ[k⟮x⟯] Ω) z) := ⟨⟨⟨{g | ∀ w ∈ B, V.valuation (g.1 w - w) < 1}, fun {g g'} i j w o => by
    simpa using V.valuation.map_add_lt (i _ (h.st g'.1 o)) (j w o)⟩, fun w _ => by simp⟩, fun {g} i w o => by
    rw [Valuation.map_sub_swap]; simpa using i _ (h.st g.1⁻¹ o)⟩
  let J := I.map ρ.toMonoidHom
  let H := (J.comap ρ.toMonoidHom).map (Subgroup.subtype _)
  let π : H →* J := (ρ.toMonoidHom.comp (Subgroup.inclusion (Subgroup.map_subtype_le _))).codRestrict J (by rintro ⟨_, g, o, rfl⟩; exact o)
  have cπ : Continuous π := (ρ.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have : CompactSpace (MulAction.stabilizer (Ω ≃ₐ[k⟮x⟯] Ω) z) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral z)).isCompact
  have : CompactSpace ρ.toMonoidHom.range := isCompact_iff_compactSpace.1 (isCompact_range ρ.continuous)
  have i : ∀ w ∈ B, V.valuation (s w - w) < 1 := fun w o => is w (h.le o)
  have key := continuous_hom_trivial_of_characters_trivial p Ω (G := J) (fun κ k1 k2 => ?_) ρ.toMonoidHom.range pp (Subgroup.inclusion (Subgroup.map_le_range _ _)) (continuous_subtype_val.subtype_mk _) ⟨_, ⟨s, sz s (i z zB)⟩, i, rfl⟩
  · exact hN ▸ ⟨⟨s, sz s (i z zB)⟩, congrArg Subtype.val key, rfl⟩
  have k3 : ∀ g, ∃ n, (κ g).1 ^ p ^ n = 1 := fun g => (k2 g).imp fun n e => by rw [← Units.val_pow_eq_pow_val, e, Units.val_one]
  choose c e using fun g => exists_algebraMap_eq_of_isAlgebraic₆ (k := k) (c := (κ g).1) (let ⟨n, b⟩ := k3 g; .of_pow (NeZero.pos (p ^ n)) (b ▸ isAlgebraic_one))
  obtain ⟨y, y0, f⟩ := @km k⟮x⟯ Ω _ (algebraRat.charZero _) _ _ (@IsAlgClosure.mk _ _ _ _ _ (_) ‹_› ‹_›) H (κ.comp π) (k1.comp_continuous cπ) fun g u => show g.1 (κ (π u)).1 = (κ (π u)).1 from e _ ▸ adjoin_algEquiv_algebraMap _ _
  have yN : ∀ g ∈ N, g y = y := by
    rw [hN]
    rintro _ ⟨g, o, rfl⟩
    have m : g.1 ∈ H := ⟨g, show ρ.toMonoidHom g ∈ J from o.symm ▸ one_mem J, rfl⟩
    have := f ⟨_, m⟩
    rwa [MonoidHom.comp_apply, show π ⟨_, m⟩ = 1 from Subtype.ext o, map_one, Units.val_one, one_mul] at this
  rintro ⟨_, g, o, rfl⟩
  obtain ⟨n, b⟩ := k3 ⟨_, g, o, rfl⟩
  refine Units.ext (eq_one_of_pow_eq_one_of_valuation_sub_one_lt₂ (V := V) (by rw [Nat.cast_pow, map_pow, ← map_natCast (algebraMap k Ω), (NodalCurveReduction.valuation_map_eq_one_iff₃ _ v _).2 op, one_pow]) b (h.one y0 (fun g => (hR g).imp fun d q => ⟨q.1, ?_⟩)
    (fun U b u o s i => yN s (hP U b u.1 o u.2 s i)) (fun g i => ⟨_, (f ⟨g, ⟨g, sz g (i z zB)⟩, ⟨⟨g, sz g (i z zB)⟩, i, rfl⟩, rfl⟩).trans (congrArg (· * y) (e _).symm)⟩) o ?_ (f ⟨_, g, ⟨g, o, rfl⟩, rfl⟩)))
  · simpa using congrArg d (yN _ q.2)
  · exact (V.valuation_le_one_iff _).1 ((pow_eq_one_iff_left (NeZero.ne (p ^ n))).1 (by rw [← map_pow, b, map_one])).le
end ProPGrothendieck.IR.SingleIrreducibleLayer
