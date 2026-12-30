import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.KummerTheory.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.KummerTheory.Squares

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup IntermediateField
section
variable {l : ℕ} {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
theorem iterateFixesPowerRoots_pow_iff (y : Ω ≃ₐ[F] Ω) {k : ℕ} (k0 : 0 < k) (a : Ω) : IterateFixesPowerRoots l ⇑(y ^ k) a ↔ IterateFixesPowerRoots l y a := by
  refine ⟨fun ⟨m, m0, h⟩ => ⟨k * m, Nat.mul_pos k0 m0, fun n b e => ?_⟩, fun ⟨m, m0, h⟩ => ⟨m, m0, fun n b e => ?_⟩⟩
  · rw [Function.iterate_mul, ← AlgEquiv.coe_pow y k]
    exact h n b e
  · rw [AlgEquiv.coe_pow y k, ← Function.iterate_mul, mul_comm, Function.iterate_mul]
    exact Function.iterate_fixed (h n b e) k
open Pointwise in
theorem mem_decompositionSubgroup_iff_preserves (V : ValuationSubring Ω) (g : Ω ≃ₐ[F] Ω) : g ∈ V.decompositionSubgroup F ↔ PreservesValuationSubring₂ V g := by
  rw [← inv_mem_iff, ValuationSubring.decompositionSubgroup, MulAction.mem_stabilizer_iff, SetLike.ext_iff]
  simp only [ValuationSubring.mem_inv_pointwise_smul_iff]
  rfl
theorem vc_lt {V : ValuationSubring Ω} {g : Ω ≃ₐ[F] Ω} (h : PreservesValuationSubring₂ V g) {x : Ω} (o : V.valuation x < 1) : V.valuation (g x) < 1 := by
  refine lt_of_le_of_ne ((V.valuation_le_one_iff _).2 ((h x).2 ((V.valuation_le_one_iff _).1 o.le))) fun e => o.ne ?_
  rw [wp_one, ← map_inv₀, h, h] at e
  exact (wp_one V x).2 ⟨fun z => e.1 (by rw [z, map_zero]), e.2⟩
theorem vc_gr [IsGalois F Ω] {j : ℕ} {y : Fin j → Ω ≃ₐ[F] Ω} {W : ValuationSubring Ω} (w : IsGreatestUnitValuation W fun a => ∀ i, IterateFixesPowerRoots l (y i) a) (D : Subgroup (Ω ≃ₐ[F] Ω))
    (h : ∀ d ∈ D, ∀ i, d * y i * d⁻¹ ∈ (zpowers (y i)).topologicalClosure) : ∀ d ∈ D, PreservesValuationSubring₂ W d := by
  have w2 : ∀ V : ValuationSubring Ω, (HoldsOnValuationUnits V fun a => ∀ i, IterateFixesPowerRoots l (y i) a) → ∀ x ∈ V, x ∈ W := fun V o => w.2 o
  have ke : ∀ d ∈ D, ∀ x, d x ∈ W → x ∈ W := fun d o => w2 (W.comap d.toRingEquiv.toRingHom) fun a q i =>
    d.symm_apply_apply a ▸ iterateFixesPowerRoots_apply_of_conj_mem (d := d⁻¹) (h _ (D.inv_mem (D.inv_mem o)) i) (w.1 _ (valuation_map_eq_one_of_comap₂ W _ q) i)
  exact fun d o x => ⟨ke d o x, fun q => ke d⁻¹ (D.inv_mem o) _ ((d.symm_apply_apply x).symm ▸ q)⟩
end
theorem isGreatestUnitValuation_of_iff {Ω : Type} [Field Ω] {V : ValuationSubring Ω} {H : Ω → Prop} (h : ∀ a ≠ 0, H a ↔ V.valuation a = 1) : IsGreatestUnitValuation V H := by
  refine ⟨fun a o => (h a (by rintro rfl; simp at o)).2 o, fun W w x m => ?_⟩
  have u : ∀ a, W.valuation a = 1 → a ∈ V := fun a o => (V.valuation_le_one_iff a).1 ((h a (by rintro rfl; simp at o)).1 (w a o)).le
  obtain v | v := ((W.valuation_le_one_iff x).2 m).lt_or_eq
  · simpa using sub_mem (u _ (W.valuation.map_one_add_of_lt v)) (one_mem V)
  · exact u x v
theorem vc_cl {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (α : G ≃ₜ* H) {d y : G}
    (h : d * y * d⁻¹ ∈ (zpowers y).topologicalClosure) : α d * α y * (α d)⁻¹ ∈ (zpowers (α y)).topologicalClosure := by
  rw [← map_inv, ← map_mul, ← map_mul]
  refine map_mem_closure (map_continuous α) h ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨k, (map_zpow α y k).symm⟩
theorem isProLElement_map_continuousMulEquiv {l : ℕ} {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] (α : G ≃ₜ* H) {y : G} (h : IsProLElement₂ l y) : IsProLElement₂ l (α y) := fun V => by
  obtain ⟨n, o⟩ := h ⟨V.toOpenSubgroup.comap (α : G →* H) (map_continuous α), V.isNormal'.comap _⟩
  exact ⟨n, by rw [← map_pow]; exact o⟩
theorem vc_of (_ : RootFixingSubgroupProperties) (_ : FrameValuationStatement) (kp : ProLRootFixingOverClosedSubfield) (rs : ResidueFieldValueGroupDimension) (hi : TameInertiaConjugation) : ValuationComparisonUnderIso := by
  intro X U V j t _ Y α l S y U' W t' hl fr hV w vv
  have : Fact l.Prime := ⟨hl⟩
  have : IsAlgClosure X.F X.Ω := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure Y.F Y.Ω := ⟨inferInstance, inferInstance⟩
  have : CharZero X.F := charZero_of_injective_algebraMap (algebraMap X.L X.F).injective
  have : CharZero Y.F := charZero_of_injective_algebraMap (algebraMap Y.L Y.F).injective
  have k1 : ∀ g ∈ V.decompositionSubgroup X.F, PreservesValuationSubring₂ W (α g) := fun g o => vc_gr w ((V.decompositionSubgroup X.F).map (α : X.G →* Y.G)) (by
    rintro _ ⟨d, m, rfl⟩ i
    exact vc_cl α ((fr.mem i).2.2.2 d m)) _ ⟨g, o, rfl⟩
  let E := adjoin Y.L (U' : Set Y.Ω)
  let k := (algebraicClosure E Y.Ω).toSubfield
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed (K := algebraicClosure E Y.Ω) E
  have mk : ∀ x, x ∈ k ↔ Y.IsAlgebraicOverAdjoin U' x := fun x => mem_algebraicClosure_iff
  have ie : ∀ i, ∃ m > 0, IsInertiaElement₃ W ⇑(α (y i) ^ m) := fun i => by
    have p := isProLElement_map_continuousMulEquiv α (fr.mem i).2.1
    obtain ⟨m, m0, c⟩ := w.1 1 (map_one _) i
    choose r r0 hr using fo_of_pr p
    have M0 : 0 < m * ∏ u ∈ U', r u := Nat.mul_pos m0 (Finset.prod_pos fun u _ => r0 u)
    have fx : ∀ n x, n ∣ m * ∏ u ∈ U', r u → (α (y i))^[n] x = x → (α (y i) ^ (m * ∏ u ∈ U', r u)) x = x := fun n x ⟨s, e⟩ o => by
      rw [e, AlgEquiv.coe_pow, Function.iterate_mul]
      exact Function.iterate_fixed o s
    have ke : PreservesValuationSubring₂ W ⇑(α (y i) ^ (m * ∏ u ∈ U', r u)) := by
      rw [← map_pow]
      exact k1 _ (pow_mem (fr.mem i).1 _)
    refine ⟨_, M0, ?_⟩
    set z := α (y i) ^ (m * ∏ u ∈ U', r u)
    have fe : E ≤ fixedField (zpowers (z.restrictScalars Y.L)) := adjoin_le_iff.2 fun u o => by
      have : zpowers (z.restrictScalars Y.L) ≤ MulAction.stabilizer _ u := zpowers_le.2 (fx _ u ((Finset.dvd_prod_of_mem r o).mul_left m) (hr u))
      exact fun g => this g.2
    let z' : Y.Ω →ₐ[E] Y.Ω := ⟨z.toRingEquiv.toRingHom, fun e => fe e.2 ⟨_, mem_zpowers _⟩⟩
    have fk := kp l Y.F Y.Ω k z (fun V => (p V).imp fun _ o => pow_right_comm (α (y i)) _ _ ▸ pow_mem o _) (fun n b e => fx m b (dvd_mul_right _ _) (c n b e)) fun a o => by
      refine ⟨(mk _).2 (((mk a).1 o).algHom z'), (iterateFixesPowerRoots_pow_iff _ M0 a).2 ?_⟩
      by_cases a0 : a = 0
      · exact ⟨1, one_pos, fun n b e => by simp [eq_zero_of_pow_eq_zero (e.trans a0)]⟩
      · exact w.1 a ((wp_one W a).2 ⟨a0, vv.1 a ((mk a).1 o), vv.1 _ ((mk _).1 (inv_mem o))⟩) i
    intro x o
    obtain ⟨c, c1, c2⟩ := (rs Y U' W j t' vv).1 x o
    have := W.valuation.map_sub_lt (vc_lt ke c2) c2
    rwa [map_sub z, fk c ((mk c).2 c1), sub_sub_sub_cancel_right] at this
  choose m m0 ie using ie
  refine fun g => ⟨fun o => ?_, fun o => k1 g ((mem_decompositionSubgroup_iff_preserves V g).2 o)⟩
  refine vc_gr (l := l) (y := fun i => y i ^ m i) (isGreatestUnitValuation_of_iff fun a a0 => (forall_congr' fun i => iterateFixesPowerRoots_pow_iff _ (m0 i) a).trans (hV a a0))
    ((W.decompositionSubgroup Y.F).comap (α : X.G →* Y.G)) (fun d q i => ?_) g ((mem_decompositionSubgroup_iff_preserves W _).2 o)
  have := vc_cl α.symm (hi l Y.F Y.Ω W (α d) _ (fun c => vv.1 _ ((mk _).1 (SubfieldClass.ratCast_mem k c))) ((mem_decompositionSubgroup_iff_preserves W _).1 q) (ie i)).1
  simpa only [map_pow, ContinuousMulEquiv.symm_apply_apply] using this
end ProPGrothendieck.Birational₂
