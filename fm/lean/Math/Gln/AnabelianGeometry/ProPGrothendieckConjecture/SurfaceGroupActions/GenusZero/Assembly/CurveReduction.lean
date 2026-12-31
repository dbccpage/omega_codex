import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ExtensionFibre
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.PlacesBaseChange
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Combined

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open ProPGrothendieck.SurfaceGroupOuterActions.C (totallyDisconnectedSpace_of_exact exists_continuous_conj_action_on_normal)
section
variable {p : ℕ} [Fact p.Prime]
theorem cyclotomic_character_eq_padicCyclotomicChar {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (c : PadicAlgCl p →+* Ω) (s : Ω ≃ₐ[F] Ω) (σ : padicAbsGaloisGroup p) (h : ∀ y, c (σ y) = s (c y)) :
    ProPGrothendieck.ck p s = (padicCyclotomicChar σ : ℤ_[p]ˣ) := by
  have : CharZero Ω := c.charZero_iff c.injective |>.1 inferInstance
  obtain ⟨ζ, z⟩ := (MarkedLine.rootsOfUnity_holds p (PadicAlgCl p)).1
  have w := z.map c
  refine PadicInt.ext_of_toZModPow.1 fun m => ZMod.val_injective _ ((w m).1.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_)
  rw [← ((MarkedLine.rootsOfUnity_holds p Ω).2 _ w).2.2.2.2 F s m, ← h, padicCyclotomicChar_bar m _ (z m).1.pow_eq_one, map_pow]
variable {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] [TopologicalSpace G] {n : ℕ} {i i' j k : Fin n}
theorem genusZeroReduction_tr (ε : Q ≃* G) (h : Continuous ε) (h' : Continuous ε.symm) {x : Fin n → Q} {y : Fin n → G} {c d t} (a : ∀ m, ε (x m) = y m) (b : ∀ q, ε (c q) = d (ε q)) :
    (∃ la u l, MarkedLine.ConjugatesMarksToPowers p x c la u ∧ MarkedLine.IsMarkDifferenceCharacter p x j k l ∧ t = (l (u i)).toAdd - (l (u i')).toAdd) → ∃ la u l, MarkedLine.ConjugatesMarksToPowers p y d la u ∧ MarkedLine.IsMarkDifferenceCharacter p y j k l ∧ t = (l (u i)).toAdd - (l (u i')).toAdd :=
  fun ⟨la, u, l, s, f, e⟩ => ⟨la, ε ∘ u, l.comp ε.symm.toMonoidHom, fun m => by simpa [a, b] using MarkedLine.g1_map ε.toMonoidHom h (s m),
    ⟨f.1.comp h', fun m => by simpa [← a] using f.2 m⟩, by simpa using e⟩
theorem ka_comp_equiv_eq (ε : Q ≃* G) (h : Continuous ε) (h' : Continuous ε.symm) (x : Fin n → Q) {c d} (b : ∀ q, ε (c q) = d (ε q)) : MarkedLine.ka p (ε ∘ x) i i' j k d = MarkedLine.ka p x i i' j k c :=
  congrArg Classical.epsilon (funext fun _ => propext ⟨genusZeroReduction_tr ε.symm h' h (by simp) fun q => ε.injective (by simp [b]), genusZeroReduction_tr ε h h' (fun _ => rfl) b⟩)
end
theorem genusZero_FLm : ExtensionFibreAtPoint → BasePointsGroupTheoretic → FramesAndWeightsAtPoint → NodeFourPointClassSplits → NonsplittingPointExists → LocalCurveComparison → SurfaceActionLimitTower.HyperbolicOneFibreCriterion → SurfaceActionLimitTower.GenusZeroDenseImageCriterion := by
  intro zl fa wf nk kv cu fm p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ n x j π u hp h3 cv mk ix cj ij cπ sπ kπ li mr ps
  obtain ⟨r, ι, f1, f2, f3⟩ := fa p K Ω F D hp cv
  have := cv.2.2.2.1
  have : T2Space Q := .of_injective_continuous ij cj
  have := totallyDisconnectedSpace_of_exact cj ij cπ kπ
  have : j.range.Normal := kπ ▸ inferInstance
  have hP : ProP p Q := fun U o _ => ix ⟨U, o⟩
  obtain ⟨κ, cκ, i1⟩ := exists_continuous_conj_action_on_normal cj ij
  have rs : ∀ (s : Ω ≃ₐ[F] Ω) y, (ι.symm (r s y) : Ω) = s (ι.symm y) := fun s y => by
    have := f2 s (ι.symm y) (restrictToConstants F s (ι.symm y)) rfl
    rw [ι.apply_symm_apply] at this
    rw [← this, ι.symm_apply_apply]; rfl
  have ch : ∀ s, ProPGrothendieck.ck p s = (padicCyclotomicChar (r s) : ℤ_[p]ˣ) := fun s => cyclotomic_character_eq_padicCyclotomicChar ((algebraMap _ Ω).comp ι.symm.toRingHom) s _ (rs s)
  choose u1 u2 q u3 using mr
  have u4 : ∀ i e, κ e (x i) = q i e * u i (.ofAdd (ProPGrothendieck.ck p (π e))) * (q i e)⁻¹ := fun i e => ij ((i1 e _).trans (u3 i e))
  have ce : ∀ e, Continuous (κ e) := fun e => cκ.comp (.prodMk_right e)
  let A : MarkedLine.MarkedOuterAction p x F Ω := ⟨E, π, κ, cπ, sπ, cκ, fun e => ⟨ce e, fun i => q i e, fun i => ⟨u i, u1 i, u2 i, by simp [u4, mul_assoc]⟩⟩,
    fun e o => let ⟨q, h⟩ := kπ.le o; ⟨q, fun y => ij (by simp [i1, h])⟩⟩
  have st : ∀ e, MarkedLine.PreservesMarks p x (κ e) (padicCyclotomicChar (r (π e)) : ℤ_[p]ˣ) := fun e => ch _ ▸ A.st e
  have ine : ∀ e, (∃ W, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D W ∧ ∀ y ∈ W, W.valuation (π e y - y) < 1) → ∃ q, κ e = MulAut.conj q := by
    rintro e ⟨W, a, b⟩
    obtain ⟨e', c, d⟩ := li W a _ b
    obtain ⟨q, z⟩ := A.io c
    exact ⟨q, MulEquiv.ext fun y => (z y).trans (by rw [show A.ρ e' y = y from ij (by simp [A, i1, d])]; rfl)⟩
  obtain ⟨O, hO⟩ := (MarkedLine.powerDivisibleElementsFinite_holds p K).2.1
  obtain ⟨-, hL, -, -, -, hA⟩ := MarkedLine.markedLine_G1 p Q _ x mk ix
  choose c c1 c2 using fun t : {t : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) // t.1 ≠ t.2.1 ∧ t.2.2 ≠ .last n ∧ MarkedLine.MarkIndicesDistinct t.1 t.2.1 (.last n) t.2.2} => MarkedLine.exists_cc_eq_ka MarkedLine.markedLine_G1 mk ix A t.2.2.2
  obtain ⟨V, v1, v2⟩ := kv p hp K Ω F D O cv hO _ c fun ⟨⟨i, i', k⟩, a, b, o⟩ => ⟨c1 _, fun U a b => sπ.forall.2 fun e h =>
    (c2 _ e).trans (MarkedLine.ka_eq_zero_of_degenerate MarkedLine.markedLine_G1 mk ix o (st e) (.inr (.inr ((ine e ⟨U, ⟨a, b⟩, h⟩).imp fun q z y => by rw [z]; rfl)))), by
      obtain ⟨e, t, w, g1, g2, g3⟩ := ps i o.1
      obtain ⟨l, hl⟩ := (hL (.last n) k).exists
      refine ⟨_, g1, ne_of_eq_of_ne ((c2 _ e).trans (((hA _ _ _ _ o).1 (κ e) 1 t l (fun m => ⟨u m, u1 m, u2 m, ?_⟩) hl).trans ?_)) g2⟩
      · rw [u2, ij ((i1 e _).trans (g3 m).1)]; simp [mul_assoc]
      · rw [(g3 _).2 l hl.1, (g3 _).2 l hl.1, if_pos rfl, if_neg (Ne.symm a), if_neg o.2.2.1, hl.2, if_pos rfl, if_neg (Ne.symm b)]; simp⟩
  let B : Subgroup (Ω ≃ₐ[F] Ω) := ⟨⟨⟨{s | ∀ y, s y ∈ V ↔ y ∈ V}, fun h h' y => (h _).trans (h' y)⟩, fun _ => .rfl⟩, fun {s} h y => (h _).symm.trans (by simp)⟩
  have P := f3 V B v1 fun _ => .rfl
  have ms : CuspedSurfaceGroupWeights.MarkSys p Fin.elim0 Fin.elim0 x := ⟨by omega, by omega, by simpa [CuspedSurfaceGroupWeights.rel] using mk.2.1, fun G _ _ h a b ξ e => by
    simpa [funext_iff] using mk.2.2 G h ξ (by simpa [CuspedSurfaceGroupWeights.rel] using e)⟩
  obtain ⟨k, E', _, _, _, _, _, _, π', ε, m, a1, a2, a3, -, -, a6, a7, a8⟩ := zl p _ Q E r B _ 0 _ _ _ x j π κ hp ix ms P cj ij cπ sπ (fun y => kπ.ge ⟨y, rfl⟩) i1 ine st
    (wf p _ Q E r B _ n x j π κ hp h3 mk hP P cj ij cπ sπ kπ i1 ine st fun i o => by
      obtain ⟨e, t, w, g1, g2, g3⟩ := ps i o
      exact ⟨e, t, w, AlgEquiv.ext fun y => ι.symm.injective (Subtype.ext ((rs _ y).trans ((hs_mem _).1 g1 _ (mem_algebraicClosure_iff.1 (ι.symm y).2)))), g2,
        fun c => ⟨ij ((i1 e _).trans (g3 c).1), (g3 c).2⟩⟩)
  have C := cu p k Q E' (π'.ker.subtype.comp ε.toMonoidHom) π' 0 _ _ _ x a1 hp hP a7.2.1 (continuous_subtype_val.comp a2) (Subtype.val_injective.comp ε.injective) a7.2.2.1
    (by rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 ε.surjective, ← MonoidHom.range_eq_map, Subgroup.range_subtype]) ms (a8 (by_contra fun ns => by
      obtain ⟨i, i', l, a, b1, b2, b3, b4⟩ := nk p _ E' π' _ _ (.last n) hp (Subsingleton.elim (ε ∘ Fin.elim0) (NodalSurfaceGroup.nl _) ▸ a7) ns
      obtain ⟨s, s1, s2⟩ := v2 ⟨⟨i, i', l⟩, b1, b2, b3⟩ a
      obtain ⟨e, rfl⟩ := sπ s
      refine s2 ((c2 _ e).trans ((ka_comp_equiv_eq ε a2 a3 x (a6 ⟨e, s1⟩).2).symm.trans ((b4 _).trans ?_)))
      rw [MarkedGraphOfGroups.chE, (a6 _).1, ch]))
  obtain ⟨pw, -, pz, pr⟩ := MarkedLine.padicPowers_holds₄ p Q ix
  have cy : ∀ c y, (ProcyclicUniformWeights.Cyc (y * x c * y⁻¹) : Set Q) = Set.range fun s => y * u c s * y⁻¹ := fun c y => (pr _).1.symm.trans (congrArg Set.range (funext fun s =>
    ((pz _ _ _).1 ⟨(MulAut.conj y).toMonoidHom.comp (u c), show Continuous fun s => y * u c s * y⁻¹ by have := u1 c; fun_prop, by simp [u2], rfl⟩).symm))
  simp only [cy] at C
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ_[p] k
  have hc : ∀ a : k, ι.symm a ∈ K⟮ι.symm α⟯ := fun a => by
    have : ℚ_[p]⟮α⟯ ≤ (K⟮ι.symm α⟯.toSubfield.comap (ι.symm.toRingHom.comp (algebraMap k _))).toIntermediateField fun z => by
        show ι.symm (algebraMap ℚ_[p] _ z) ∈ K⟮ι.symm α⟯
        rw [← f1, ι.symm_apply_apply]
        exact IntermediateField.algebraMap_mem _ _ := adjoin_simple_le_iff.2 (mem_adjoin_simple_self K _)
    exact this (hα ▸ mem_top)
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : IsAlgClosure k (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  refine fm p {p} K Ω Q E F D _ j π V K⟮ι.symm α⟯ hp rfl cv cj ij cπ sπ kπ li ?_ v1 (adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _))
    (NodalFibres.nodalFibres_cb_holds p {p} Q k _ K⟮ι.symm α⟯ _ _ ((ι.symm.toRingHom.comp (algebraMap k _)).codRestrict _ hc) ι.symm _ _ (fun _ => rfl) ?_ C)
  · rintro e _ ⟨_, rfl | ⟨i, y, rfl⟩, h⟩
    · exact ⟨1, ⟨_, .inl rfl, rfl⟩, by simp [Set.mem_singleton_iff.1 h]⟩
    obtain ⟨s, rfl⟩ := h
    refine ⟨_, ⟨_, .inr ⟨i, κ e y * q i e, rfl⟩, MarkedLine.g1_m (ProPGrothendieck.ck p (π e)) s, rfl⟩, .trans (congrArg j ?_) (i1 e _)⟩
    have := MarkedLine.g1_u (MarkedLine.g1_map (κ e).toMonoidHom (ce e) ⟨u i, u1 i, u2 i, rfl⟩) (a := s.toAdd) ⟨(MulAut.conj (q i e)).toMonoidHom.comp ((u i).comp (MarkedLine.g1_m (ProPGrothendieck.ck p (π e)))),
      show Continuous fun s => q i e * u i (MarkedLine.g1_m _ s) * (q i e)⁻¹ by have := u1 i; have := MarkedLine.g1_mc (ProPGrothendieck.ck p (π e)); fun_prop, by simp [u4, MarkedLine.padicMulHom_apply], rfl⟩
    simp only [map_mul, map_inv, show κ e (u i s) = _ from this]
    simp [mul_assoc]
  · rintro σ σ' d h ⟨e, b1, b2, b3⟩
    refine ⟨m ⟨e, b1⟩, funext fun y => ι.symm.injective (Subtype.ext ?_), fun y => ?_⟩
    · rw [h, b2, (a6 _).1, rs]
    · rw [ij ((b3 y).trans (i1 e y).symm)]
      exact congrArg Subtype.val ((a6 ⟨e, b1⟩).2 y)
end ProPGrothendieck.SurfaceGroupOuterActions.K
