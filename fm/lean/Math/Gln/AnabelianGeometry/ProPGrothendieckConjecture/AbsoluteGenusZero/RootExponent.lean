import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspCoordinates.CuspidalDivisorRoots

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.SurfaceActionLimitTower IntermediateField PadicInt
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {k F : Type} [Field k] [Field F] [Algebra k F] {M : IntermediateField k F}
  {h : Ge M →* P} {O : Subgroup P} {Z : ℕ → F} {f g : F} {s s' : Ge M} {t u : ℤ_[p]}
variable (Z f s t) in
def RootExponentRelation : Prop := ∀ n y, y ^ p ^ n = f → Z n ^ (toZModPow n t).val * s.1 y = y
theorem a2_fix (s : Ge M) {n : ℕ} {z : F} (e : z ^ p ^ n = 1) : s.1 z = z := (hs_mem _).1 s.2 _ (.of_pow (NeZero.pos _) (e ▸ isAlgebraic_one))
theorem a2_ne {n : ℕ} {y : F} (f0 : f ≠ 0) (e : y ^ p ^ n = f) : y ≠ 0 := fun z => f0 (by simp [← e, z, NeZero.ne p])
theorem a2_val (n : ℕ) (t : ℤ_[p]) : (toZModPow n t).val = t.appr n := ZMod.val_natCast_of_lt (appr_lt t n)
variable [CharZero F] [IsAlgClosed F] (z : MarkedLine.IsCompatiblePrimitiveRootSystem₄ p Z)
include z
omit [CharZero F] [IsAlgClosed F] in
theorem a2_inj (n : ℕ) : Function.Injective fun x : ZMod (p ^ n) => Z n ^ x.val := fun _ _ o => ZMod.val_injective _ ((z n).1.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) o)
omit [CharZero F] in
theorem RootExponentRelation.un (f0 : f ≠ 0) (a : RootExponentRelation Z f s t) (b : RootExponentRelation Z f s u) : t = u := ext_of_toZModPow.1 fun n => by
  obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq f (NeZero.pos (p ^ n))
  exact a2_inj z n (mul_right_cancel₀ (by simpa using a2_ne f0 e) ((a n y e).trans (b n y e).symm))
theorem RootExponentRelation.comp (a : RootExponentRelation Z f s t) (b : RootExponentRelation Z f s' u) : RootExponentRelation Z f (s * s') (t + u) := fun n y e => by
  have := congrArg s.1 (b n y e)
  rw [map_mul, map_pow, a2_fix s (z n).1.1] at this
  rw [(((MarkedLine.rootsOfUnity_holds p F).2 Z z).2.1 ..).1, mul_assoc, Subgroup.coe_mul, AlgEquiv.mul_apply, this, a n y e]
theorem RootExponentRelation.mul (f0 : f ≠ 0) (a : RootExponentRelation Z f s t) (b : RootExponentRelation Z g s u) : RootExponentRelation Z (f * g) s (t + u) := fun n y e => by
  obtain ⟨w, o⟩ := IsAlgClosed.exists_pow_nat_eq f (NeZero.pos (p ^ n))
  obtain ⟨y, rfl⟩ : ∃ x, y = w * x := ⟨y / w, (mul_div_cancel₀ _ (a2_ne f0 o)).symm⟩
  rw [mul_pow, o] at e
  rw [(((MarkedLine.rootsOfUnity_holds p F).2 Z z).2.1 ..).1, map_mul, mul_mul_mul_comm, a n w o, b n y (mul_left_cancel₀ f0 e)]
theorem a2_ex (f0 : f ≠ 0) (fx : s.1 f = f) : ∃ t : ℤ_[p], RootExponentRelation Z f s t := by
  choose R e using fun x : F => IsAlgClosed.exists_pow_nat_eq x (NeZero.pos p)
  obtain ⟨r, r0, r1⟩ : ∃ r : ℕ → F, r 0 = f ∧ ∀ m, r (m + 1) ^ p = r m := ⟨Nat.rec f fun _ => R, rfl, fun _ => e _⟩
  have r2 : ∀ m, r m ^ p ^ m = f := Nat.rec (by simpa using r0) fun m o => by rw [pow_succ', pow_mul, r1, o]
  obtain ⟨t, t1, -⟩ := ((MarkedLine.rootsOfUnity_holds p F).2 Z z).2.2.1 (fun m => r m / s.1 (r m)) (by simp [*]) fun m => by rw [div_pow, ← map_pow, r1]
  refine ⟨t, fun m y o => ?_⟩
  have r3 := a2_ne f0 (r2 m)
  rw [← div_mul_cancel₀ y r3, map_mul, ← t1, a2_fix (p := p) (n := m) (z := y / r m) s (by rw [div_pow, o, r2, div_self f0]), mul_left_comm, div_mul_cancel₀ _ (by simpa using r3)]
theorem a2_chr [Algebra.IsAlgebraic M F] [CompactSpace (Ge M)] [T2Space P] (c : Continuous h) (su : Function.Surjective h) (o : IsOpen (O : Set P)) (f0 : f ≠ 0)
    (fx : ∀ s, h s ∈ O → s.1 f = f) (kr : ∀ n y, y ^ p ^ n = f → ∀ s, h s = 1 → s.1 y = y) :
    ∃ ψ : P → ℤ_[p], ContinuousOn ψ O ∧ (∀ x ∈ O, ∀ y ∈ O, ψ (x * y) = ψ x + ψ y) ∧ ∀ s, h s ∈ O → RootExponentRelation Z f s (ψ (h s)) := by
  have : ∀ q ∈ O, ∃ t : ℤ_[p], ∀ s, h s = q → RootExponentRelation Z f s t := su.forall.2 fun s m => (a2_ex z f0 (fx s m)).imp fun t a s' e => by
    simpa using a.comp z (s' := s⁻¹ * s') (u := 0) fun n y w => by simpa using kr n y w (s⁻¹ * s') (by simp [e])
  choose! ψ w using this
  refine ⟨ψ, ((c.isClosedMap.isQuotientMap c su).continuousOn_isOpen_iff o).2 (continuousOn_iff_continuous_domRestrict.2 ((FinitelyGeneratedFields.et_cont_iff _).2 fun m => ?_)),
    su.forall.2 fun s m => su.forall.2 fun s' m' => (w _ (mul_mem m m') _ (map_mul ..)).un z f0 ((w _ m s rfl).comp z (w _ m' s' rfl)), fun s m => w _ m s rfl⟩
  obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq f (NeZero.pos (p ^ m))
  refine .desc _ _ ?_ (a2_inj z m)
  convert (((MarkedLine.isLocallyConstant_algEquiv_apply₃ (A := M) y).comp_continuous continuous_subtype_val).comp_continuous continuous_subtype_val).comp (y / ·) using 1
  exact funext fun s => eq_div_of_mul_eq (by simpa using a2_ne f0 e) (w _ s.2 s.1 rfl m y e)
variable [CharZero k] [IsAlgClosed k] [T2Space P] {r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {C : Set (ValuationSubring M)} {x : F} {v : Cusp₂ S → k} (mc : IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups S) M C h) (G : IsGenusZeroSubgroup S O) (L : LayerProperties S O)
  (ch : IsLayerCoordinate h O x v) (sp : ∀ a b, v a = v b → SameCuspClass O a b) (a0 : ∀ (U : Subgroup (Ge M)) e, IsOpen (U : Set (Ge M)) → (U.subgroupOf (O.comap h)).Normal → U.relIndex (O.comap h) = p ^ e →
      (∀ V, IsPlaceTrivialOnConstants k V → InertiaImage h V = {1} → ∀ s : Ge M, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ U) → h.ker ≤ U)
include mc G L ch sp a0
theorem a2_pair (a b : Cusp₂ S) (n : ¬ SameCuspClass O a b) : ∃ l : ℤ_[p]ˣ, ∀ s, h s ∈ O → RootExponentRelation Z ((x - algebraMap k F (v a)) / (x - algebraMap k F (v b))) s (l.1 * ps O a b (h s)) := by
  have := mc.1.2.2.2.1
  have := compactSpace_Ge M
  have g : GeneratesLevelField h O x := ⟨ch.1, ch.2.1⟩
  have tr := transcendental_of_le_adjoin_simple mc.1 ch.1
  have f0 := div_ne_zero (sub_algebraMap_ne_zero_of_transcendental₅ tr (v a)) (sub_algebraMap_ne_zero_of_transcendental₅ tr (v b))
  have g' := g.of_eq (mobius_adjoin_sub_div_sub_eq_adjoin tr (mt (sp a b) n))
  have un : ∀ c W, IsPlaceTrivialOnConstants k W → InertiaImage h W = {1} → ¬ W.valuation (x - algebraMap k F (v c)) < 1 := fun c W w i j =>
    let ⟨V, u, e⟩ := exists_place_inertiaImage_eq_range mc c; ((g.of_eq (adjoin_simple_sub_algebraMap x (v c))).cl mc.1 G L u w (ch.2.2 V c u e) j e).1 i
  obtain ⟨ψ, c, ad, w⟩ := a2_chr z mc.2.1 mc.2.2.1 G.1 f0 (fun s => (g'.2 s).1) fun m y e =>
    ker_fixes_root_of_cuspidal_divisor mc.1 a0 e (fun s => (g'.2 s).1) fun W w i => valuation_sub_div_sub_eq_one w (un a W w i) (un b W w i)
  have q : IsCuspCharacter O (fun c : Cusp₂ S => ψ (gn O c)) ψ := ⟨c, ad, fun _ => rfl⟩
  have th : ∀ c : Cusp₂ S, ¬ SameCuspClass O c a → ¬ SameCuspClass O c b → ψ (gn O c) = 0 := fun c i j => by
    obtain ⟨V, u, e⟩ := exists_place_inertiaImage_eq_range mc c
    obtain ⟨s, m, o⟩ := e.superset (cuspGenerator_mem_range L c)
    have y := o.symm ▸ L.gm c
    refine o ▸ (w s y).un z f0 fun d t e' => ?_
    simpa using inertia_fixes_root_of_unit₂ u m (NeZero.ne _) (e' ▸ valuation_sub_div_sub_eq_one u (fun l => i (sp _ _ (A.place_residue_unique u (ch.2.2 V c u e) l))) fun l => j (sp _ _ (A.place_residue_unique u (ch.2.2 V c u e) l))) (e' ▸ (g'.2 s).1 y)
  replace w : ∀ s, h s ∈ O → RootExponentRelation Z _ s (ψ (gn O a) * ps O a b (h s)) := fun s m => by
    obtain ⟨T, -, t, -⟩ := G.2
    obtain ⟨d, ⟨i, j⟩, o⟩ := t a
    convert w s m using 1
    rw [L.span t q b m, Finset.sum_eq_single_of_mem d i fun c i' e => ?_, ← ps_congr j .rfl, ← L.cls q j]
    by_cases l : SameCuspClass O c b
    · rw [L.self l m, mul_zero]
    rw [th c (fun l => e (o c ⟨i', l.symm⟩)) l, zero_mul]
  suffices IsUnit (ψ (gn O a)) from ⟨this.unit, w⟩
  by_contra l
  obtain ⟨V, u, e⟩ := exists_place_inertiaImage_eq_range mc a
  obtain ⟨y, o⟩ := IsAlgClosed.exists_pow_nat_eq ((x - algebraMap k F (v a)) / (x - algebraMap k F (v b))) (NeZero.pos (p ^ 1))
  obtain ⟨s, i, j, -⟩ := exists_inertia_apply_root_eq (z := Z 1 * y) mc.1 g'.1 u (valuation_sub_div_sub_lt_one u (mt (sp a b) n) (ch.2.2 V a u e)) o (by rw [mul_pow, (z 1).1.1, one_mul, o])
  have := w s ((g'.2 s).2 i) 1 y o
  rw [map_mul, show toZModPow 1 (ψ (gn O a)) = 0 by rwa [← RingHom.mem_ker, ker_toZModPow, pow_one, ← maximalIdeal_eq_span_p], j] at this
  exact (z 1).1.ne_one (by simpa using (Fact.out : p.Prime).one_lt) (by simpa [a2_ne f0 o] using this)
theorem a2_all : ∃ l : ℤ_[p]ˣ, ∀ a b, ¬ SameCuspClass O a b → ∀ s, h s ∈ O → RootExponentRelation Z ((x - algebraMap k F (v a)) / (x - algebraMap k F (v b))) s (l.1 * ps O a b (h s)) := by
  choose! l w using a2_pair z mc G L ch sp a0
  have tr := sub_algebraMap_ne_zero_of_transcendental₅ (transcendental_of_le_adjoin_simple mc.1 ch.1)
  have t : ∀ a b c, ¬ SameCuspClass O a b → ¬ SameCuspClass O a c → ¬ SameCuspClass O b c → l a b = l a c ∧ l a b = l b c := fun a b c i j o => by
    have : ∀ d, (l a b).1 * dv O a b d + (l b c).1 * dv O b c d = (l a c).1 * dv O a c d := fun d => by
      obtain ⟨s, e⟩ := mc.2.2.1 (gn O d)
      have m := e.symm ▸ L.gm d
      have := (w a b i s m).mul z (div_ne_zero (tr _) (tr _)) (w b c o s m)
      rw [div_mul_div_cancel₀ (tr _)] at this
      simpa only [e, (L.ps _ _).2.2] using this.un z (div_ne_zero (tr _) (tr _)) (w a c j s m)
    exact ⟨Units.ext (by simpa [dv, SameCuspClass.rfl, i, j] using this a), Units.ext (by simpa [dv, SameCuspClass.rfl, mt SameCuspClass.symm i, o, neg_add_eq_zero] using this b)⟩
  have t1 : ∀ a b c, ¬ SameCuspClass O a b → ¬ SameCuspClass O a c → l a b = l a c := fun a b c i j => by
    by_cases o : SameCuspClass O b c
    · obtain ⟨d, u, u'⟩ := G.third a b
      exact (t a b d i (mt .symm u) (mt .symm u')).1.trans (t a d c (mt .symm u) j (mt o.iff.2 u')).1
    exact (t a b c i j o).1
  have t2 : ∀ a b, ¬ SameCuspClass O a b → l a b = l b a := fun a b i =>
    let ⟨d, u, u'⟩ := G.third a b; (t a b d i (mt .symm u) (mt .symm u')).2.trans (t1 b d a (mt .symm u') (mt .symm i))
  obtain ⟨-, b, -⟩ := G.2
  obtain ⟨a, o, -⟩ := G.third b b
  refine ⟨l a b, fun a' b' i => ?_⟩
  obtain ⟨c, u, u'⟩ := G.third a a'
  rw [t1 a b c o (mt .symm u), ← t2 c a u, t1 c a a' u u', t2 c a' u', t1 a' c b' (mt .symm u') i]
  exact w a' b' i
end
theorem a2_of (ly : LayersGenusZero) (a0 : A0) : A2 := by
  intro p _ n P _ _ _ S F _ _ _ M C h p2 mc ζ O x v z l ch sp
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) F).injective
  obtain ⟨G, L, -⟩ := ly p n P S O l
  have z' := MarkedLine.IsCompatiblePrimitiveRootSystem₄.map (algebraMap _ F) z
  refine (a2_all z' mc G L ch sp fun U e => a0 p n P S F M C h p2 mc O U e G.1).imp fun u w a b m y i e s o => ?_
  have := w a b i s o m y e
  rwa [(((MarkedLine.rootsOfUnity_holds p F).2 _ z').2.1 ..).2, a2_val, a2_val, ← map_pow, ← map_pow, ← Algebra.smul_def] at this
end ProPGrothendieck.AbsoluteGenusZero
