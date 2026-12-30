import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part40
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part11

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield Kv)
open AbsoluteGrothendieck.L0 (Qb)
theorem valuation_eq_one_iff_one_le_norm {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) {L : IntermediateField (Qb p) F} {x y b : F} {W V : ValuationSubring F} (pt : IsSpecialFibrePoint₂ p v W) (sz : PlaceLiesInResidueDisc L x W V)
    (e : (chartLocalRing L y W : Set F) = ModelLocalRing L x W) (m : b ∈ chartLocalRing L y W) (w : b ∈ W) {c : Qb p} (h : V.valuation (b - algebraMap _ _ c) < 1) : W.valuation b = 1 ↔ 1 ≤ ‖c‖ := by
  have k : ∀ c : Qb p, algebraMap _ F c ∈ V := fun c => sz.1.2 _ (isAlgebraic_algebraMap c)
  have u : ∀ a ∈ chartLocalRing L y W, ∀ c, A.H.hasValueAt₂ V a c → W.valuation a < 1 → ‖c‖ < 1 := fun a m c o => (sz.2 a (e.le m)).elim fun d t => A.H.hasValueAt_unique₂ k t.1 o ▸ t.2
  refine ⟨fun o => not_lt.1 fun l => ?_, fun l => ((W.valuation_le_one_iff _).2 w).eq_of_not_lt fun o => (u b m c h o).not_ge l⟩
  obtain ⟨d, t, -⟩ := sz.2 _ (e.le (inv_mem_chartLocalRing m o))
  have c1 := A.H.hasValueAt_unique₂ k (A.H.hasValueAt_mul k h t) (d := 1) (by simp [A.H.hasValueAt₂, ne_zero_of_valuation_eq_one₂ o])
  have := u (algebraMap _ _ c * b⁻¹) (mul_mem ((chartLocalRing L y W).algebraMap_mem ⟨c, mem_unitBallValuationSubring_iff.2 l.le⟩) (inv_mem_chartLocalRing m o)) _ (A.H.hasValueAt_mul k (A.H.hasValueAt_algebraMap c) t) (by rw [map_mul, map_inv₀, o, inv_one, mul_one]; exact valuation_lt_one_of_point_of_abv_lt_one pt ((vc c).trans_lt l))
  simp [c1] at this
theorem image_localRing_eq_localRing : ForAllRetractedTowers fun p _ Y T v D x _ _ _ _ V _ => ∀ W₀ : ValuationSubring T.KK, IsSpecialFibrePoint₂ p v W₀ → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W₀ (V 0) → ∀ N, IsModelSubfield T N → x ∈ N → ∀ σ ∈ B.InertialCentralizer T N ∅,
    σ '' ModelLocalRing (fx (Qb p) T.af ⊤) x W₀ = ModelLocalRing (fx (Qb p) T.af ⊤) x W₀ := by
  intro p hp Y T v D x _ _ cv xm dx ζ γ r S V _ mk t re _ W pt sz N md xN
  suffices H : ∀ σ ∈ B.InertialCentralizer T N ∅, ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, σ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W from fun σ m => Set.Subset.antisymm (Set.image_subset_iff.2 (H σ m)) fun a o => ⟨_, H _ (inv_mem m) a o, σ.apply_symm_apply a⟩
  rintro σ m a ⟨y, yW, e, b, mb, o, ma⟩
  obtain ⟨g, hg⟩ := (B.inertialCentralizerLemma_holds p Y T N md ∅).1 σ m
  have cm : ∀ d a, T.af d (σ a) = σ (T.af d a) := fun d a => DFunLike.congr_fun (m.1 _ ⟨d, rfl⟩) a
  have σx : σ x = x := m.2 ⟨x, .inl (.inl xN)⟩
  have σy : σ y = y := by rcases e with rfl | rfl; exacts [σx, by rw [map_inv₀, σx]]
  have gn : ∀ c, ‖c‖ ≤ 1 → ‖g c‖ ≤ 1 := fun c l => by simpa using (IsUltrametricDist.norm_add_le_max _ c).trans (max_le ((hg c).2 l).le l)
  obtain ⟨-, -, -, -, -, ⟨u1, u2⟩, -⟩ := mk
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have cu := (CuspidalExtension.unitriangular_CU_holds p _ _ _ S (by have := re.1; omega)).2.2
  have kv : ∀ d, Kv (T.af d) ((V 0).comap σ.toRingHom) ↔ d ∈ Set.range (S.c 0) := fun d => .trans (by
    rw [Kv, Kv, σ.surjective.forall (p := fun a => T.af d a ∈ V 0 ↔ a ∈ V 0)]; simp only [cm]; rfl) ((u1 0).2 d)
  obtain ⟨i, q, E⟩ := u2 ((V 0).comap σ.toRingHom) (S.c 0 (ofAdd 1)) ⟨fun z => (u1 0).1.1 (top_unique (σ.surjective.forall.2 fun a _ => z.ge (trivial : a ∈ ⊤))), fun a l => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ a (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible l.isIntegral))
    exact show σ _ ∈ V 0 from (hg c).1 ▸ (u1 0).1.2 _ (isAlgebraic_algebraMap _)⟩ (fun z => one_ne_zero (congrArg toAdd ((cu 0).1 (z.trans (map_one _).symm)) : (1 : ℤ_[p]) = 0)) ((kv _).2 ⟨_, rfl⟩)
  have k2 : ∀ d, q * d * q⁻¹ ∈ Set.range (S.c 0) ↔ d ∈ Set.range (S.c i) := fun d => by
    rw [← kv, ← (u1 i).2, Kv, Kv, (T.af q).surjective.forall]
    refine forall_congr' fun a => ?_
    rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, RingAut.mul_apply, E, E]
  obtain ⟨s, hs⟩ := (k2 (q⁻¹ * S.c 0 (ofAdd 1) * q)).1 ⟨ofAdd 1, by group⟩
  obtain ⟨s', hs'⟩ := (k2 _).2 ⟨ofAdd 1, rfl⟩
  replace hs : S.c 0 (ofAdd 1) = q * S.c i (ofAdd s.toAdd) * q⁻¹ := by rw [ofAdd_toAdd, hs]; group
  have := (cu i).1 (by simpa using (MeasureValuedCocycles.map_apply_ofAdd_eq_conj_of_one _ _ (MonoidHom.id _) continuous_id _ q hs s'.toAdd).symm.trans hs' : S.c i (ofAdd (s.toAdd * s'.toAdd)) = S.c i (ofAdd 1))
  obtain rfl := ((cu 0).2.2 i (Units.mkOfMulEqOne _ _ (congrArg toAdd this)) (isConj_iff.2 ⟨q, hs.symm⟩)).1
  replace E : ∀ a ∈ fx (Qb p) T.af ⊤, σ a ∈ V 0 ↔ a ∈ V 0 := fun a m => by rw [← E a, (tower_mem_fixedField_top_iff T a).1 m]; rfl
  have ch : ∀ a ∈ ModelChart (fx (Qb p) T.af ⊤) y, σ a ∈ ModelChart (fx (Qb p) T.af ⊤) y := fun a m => ⟨(tower_mem_fixedField_top_iff T _).2 fun d => by rw [cm, (tower_mem_fixedField_top_iff T a).1 m.1], m.2.map_of_comp_eq (σ.toRingHom.restrict _ _ ((Subring.closure_le (t := (Subring.closure _).comap σ.toRingHom)).2 (by
    rintro _ (rfl | ⟨c, l, rfl⟩) <;> apply Subring.subset_closure
    exacts [.inl σy, .inr ⟨_, gn c l, (hg c).1.symm⟩]))) σ.toRingHom rfl⟩
  have cw : ∀ a ∈ ModelChart (fx (Qb p) T.af ⊤) y, a ∈ W := fun a m => mem_valuationSubring_of_isIntegral₇ W (Subring.closure_le.2 (by rintro _ (rfl | ⟨c, l, rfl⟩); exacts [yW, pt.2.2.1 c l])) m.2
  have eL := chartLocalRing_eq_Lr (fun z => by simp [z] at dx) xm yW e
  obtain ⟨c, h, -⟩ := sz.2 b (eL.le (mem_chartLocalRing_of_mem_dsB mb))
  refine ⟨y, yW, e, σ b, ch b mb, (valuation_eq_one_iff_one_le_norm cv pt sz eL (mem_chartLocalRing_of_mem_dsB (ch b mb)) (cw _ (ch b mb)) (c := g c) ?_).2 ?_, map_mul σ a b ▸ ch _ ma⟩
  · rwa [← (hg c).1, ← map_sub, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, E _ (inv_mem (sub_mem mb.1 (_root_.algebraMap_mem _ c))), map_eq_zero, ← FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂]
  have l := (valuation_eq_one_iff_one_le_norm cv pt sz eL (mem_chartLocalRing_of_mem_dsB mb) (cw b mb) h).1 o
  have := gn c⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ l)
  rwa [map_inv₀, norm_inv, inv_le_one₀ (by simpa using one_pos.trans_le l)] at this
end ProPGrothendieck.CurveTowers.W
