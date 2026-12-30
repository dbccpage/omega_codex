import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part23

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology Module Function ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
attribute [local instance] cpDistribMulAction cpMulAction cpModuleAddMonoid cpModuleAddZeroClass cpDistribSMul qpDistribMulAction qpMulAction
set_option synthInstance.maxHeartbeats 100000
theorem averaging_projector_onto_range_sub_one {L H : Type} [Field L] [AddCommGroup H] [Module L H] {n : ℕ} (n0 : (n : L) ≠ 0) {D : End L H} (h : D ^ n = 1) :
    (∀ x ∈ (D - 1).range, x - (n : L)⁻¹ • (∑ t ∈ Finset.range n, D ^ t) x = x) ∧ ∀ x, x - (n : L)⁻¹ • (∑ t ∈ Finset.range n, D ^ t) x ∈ (D - 1).range := by
  refine ⟨?_, fun x => ?_⟩
  · rintro _ ⟨y, rfl⟩
    rw [← End.mul_apply, geom_sum_mul, h, sub_self, LinearMap.zero_apply, smul_zero, sub_zero]
  · have a : ∀ t : ℕ, x - (D ^ t) x ∈ (D - 1).range := fun t => ⟨-(∑ i ∈ Finset.range t, D ^ i) x, by
      rw [map_neg, ← End.mul_apply, mul_geom_sum]; simp⟩
    have e : x - (n : L)⁻¹ • (∑ t ∈ Finset.range n, D ^ t) x = (n : L)⁻¹ • ∑ t ∈ Finset.range n, (x - (D ^ t) x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub, ← Nat.cast_smul_eq_nsmul L, inv_smul_smul₀ n0, LinearMap.sum_apply]
    rw [e]
    exact Submodule.smul_mem _ _ (sum_mem fun t _ => a t)
theorem exists_eq_sum_of_mem_iSup_range {L H N : Type} [Field L] [AddCommGroup H] [Module L H] [AddCommGroup N] [Module L N] {k : ℕ} (T : Fin k → H →ₗ[L] N) {y : N} (m : y ∈ ⨆ T' ∈ Set.range T, LinearMap.range T') :
    ∃ h : Fin k → H, y = ∑ l, T l (h l) := by
  have le : ⨆ T' ∈ Set.range T, LinearMap.range T' ≤ LinearMap.range (∑ l, T l ∘ₗ LinearMap.proj l : (Fin k → H) →ₗ[L] N) := iSup₂_le (by
    rintro _ ⟨l, rfl⟩ _ ⟨h, rfl⟩
    refine ⟨Pi.single l h, ?_⟩
    rw [LinearMap.sum_apply, Finset.sum_eq_single l (fun j _ n => by simp [Pi.single_eq_of_ne n]) (by simp)]
    simp)
  obtain ⟨h, rfl⟩ := le m
  exact ⟨h, by simp [LinearMap.sum_apply]⟩
set_option maxHeartbeats 1600000 in
theorem cutOutDescentToPadics_holds : CutOutDescentToPadics := by
  intro p _ Γ M H Ω _ _ _ _ _ _ _ _ _ π g η P z r C ε k T mo inj li eq pz zp sp
  classical
  obtain ⟨σ, a, ρ, h1, h2, h3, h4, h5, h6⟩ := mo
  have rb := completeCurveMapsFreeValues_holds
  have ge := ge_holds
  have cv := fun i => (h1 i).1
  have tr : ∀ e l h, T l (η e h) = ρ e (T l h) := fun e l h => LinearMap.congr_fun ((h2 e).2.2 (T l) ⟨l, rfl⟩) h
  have ev : ∀ e l v, T l (P (g e v)) = ρ e (T l (P v)) := fun e l v => by rw [eq, tr]
  have hR : ∀ γ, actsOnGermsByMatrix C (π γ) (ρ γ) := fun γ => actsOnGermsByMatrix_of_symmetry rb ge cv (h2 γ).1 (b := fun i => ⟨(a γ i, π γ), ((h2 γ).1 i).1⟩) fun _ => ⟨rfl, rfl⟩
  have hε : actsOnGermsByMatrix C id ε := by
    obtain ⟨n, c, E, e0⟩ := Submodule.mem_span_set'.1 h3
    have : ∀ i, ∃ q : ℚ, (c i).1 = (q : ℂ_[p]) := fun i => by
      obtain ⟨q, hq⟩ := (Subfield.bot_eq_of_charZero (K := ℂ_[p])).le (c i).2
      exact ⟨q, hq.symm.trans (eq_ratCast _ q)⟩
    choose q hq using this
    have e1 : ∑ i, c i • (E i).1 = ∑ i, (q i : ℂ_[p]) • (E i).1 := Finset.sum_congr rfl fun i _ => by
      show (c i).1 • (E i).1 = _
      rw [hq]
    rw [← e0, e1]
    exact actsOnGermsByMatrix_sum_smul Finset.univ q fun i => actsOnGermsByMatrix_id_of_correspondence cv (E i).2
  have hz : actsOnGermsByMatrix C id (ρ z) := by
    have := hR z
    rwa [pz] at this
  have hN : actsOnGermsByMatrix C id (ε * ∑ t ∈ Finset.range p, ρ z ^ t) := by
    have := actsOnGermsByMatrix_sum_smul (Finset.range p) (fun _ => (1 : ℚ)) fun t => hε.pw hz t
    simpa [Finset.mul_sum] using this
  have he₁ : actsOnGermsByMatrix C id (ε - (p : ℂ_[p])⁻¹ • (ε * ∑ t ∈ Finset.range p, ρ z ^ t)) := by
    have := actsOnGermsByMatrix_sum_smul (Finset.univ : Finset Bool) (fun b => if b then 1 else -(p : ℚ)⁻¹) (E := fun b => if b then ε else ε * ∑ t ∈ Finset.range p, ρ z ^ t) fun b => by
      cases b
      · exact hN
      · exact hε
    simpa [sub_eq_add_neg] using this
  have he : actsOnGermsByMatrix C id ((ε - (p : ℂ_[p])⁻¹ • (ε * ∑ t ∈ Finset.range p, ρ z ^ t)) * ε) := he₁.mul hε
  generalize he' : (ε - (p : ℂ_[p])⁻¹ • (ε * ∑ t ∈ Finset.range p, ρ z ^ t)) * ε = e at he
  have εT : ∀ l h, ε (T l h) = T l h := fun l h => by
    obtain ⟨y, hy⟩ := h6.ge (Submodule.mem_iSup_of_mem (T l) (Submodule.mem_iSup_of_mem ⟨l, rfl⟩ ⟨h, rfl⟩))
    rw [← hy, ← End.mul_apply, h4]
  have pw : ∀ (t : ℕ) l h, (ρ z ^ t) (T l h) = T l ((η z ^ t) h) := fun t => by
    induction t with
    | zero => simp
    | succ t i => intro l h; rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ← tr, i]
  have eT : ∀ l h, e (T l h) = T l (h - (p : ℂ_[p])⁻¹ • (∑ t ∈ Finset.range p, η z ^ t) h) := fun l h => by
    rw [← he']
    simp only [End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, εT, pw, map_sub, map_smul, map_sum]
  obtain ⟨pj1, pj2⟩ := averaging_projector_onto_range_sub_one (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ_[p]) ≠ 0) zp
  have fixP : ∀ l v, e (T l (P v)) = T l (P v) := fun l v => by rw [eT, pj1 _ (sp.le (Submodule.subset_span ⟨v, rfl⟩))]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    exact h5 (LinearMap.range_eq_bot.1 (h6.trans (eq_bot_iff.2 (iSup₂_le fun _ ⟨l, _⟩ => l.elim0)))))
  have sg : ∀ l h, ∑ j, T j ((Pi.single l h : Fin (k' + 1) → H) j) = T l h := fun l h => by
    rw [Finset.sum_eq_single l (fun j _ n => by simp [Pi.single_eq_of_ne n]) (by simp)]
    simp
  have Ti : ∀ l, Injective (T l) := fun l h h' o => by
    have := congrFun (inj (a₁ := Pi.single l h) (a₂ := Pi.single l h') (by simp only [sg, o])) l
    simpa using this
  have := vc_module_finite cv
  have fM : Module.Finite ℚ_[p] M := finite_of_linearIndependent_bound (finrank ℂ_[p] (CurveHomProduct p C)) fun m v hv => by
    simpa using ((li m v hv).map' (T 0) (LinearMap.ker_eq_bot.2 (Ti 0))).fintype_card_le_finrank
  let b := Module.finBasis ℚ_[p] M
  have lw : LinearIndependent ℂ_[p] fun t : Fin (k' + 1) × Fin (finrank ℚ_[p] M) => T t.1 (P (b t.2)) := Fintype.linearIndependent_iff.2 fun c hc t => by
    rw [Fintype.sum_prod_type] at hc
    have := congrFun (inj (a₁ := fun l => ∑ s, c (l, s) • P (b s)) (a₂ := 0) (by simpa [map_sum] using hc)) t.1
    exact Fintype.linearIndependent_iff.1 (li _ b b.linearIndependent) (fun s => c (t.1, s)) this t.2
  have rP : ∀ l, ∀ x ∈ Submodule.span ℂ_[p] (Set.range P), T l x ∈ Submodule.span ℂ_[p] (Set.range fun t : Fin (k' + 1) × Fin (finrank ℚ_[p] M) => T t.1 (P (b t.2))) := fun l x m => by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨v, rfl⟩ := m
      rw [← b.sum_repr v, map_sum, map_sum]
      exact sum_mem fun s _ => by
        rw [map_smulₛₗ, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, s), rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ u v => rw [map_add]; exact add_mem u v
    | smul c _ _ u => rw [map_smul]; exact Submodule.smul_mem _ c u
  have rg : ∀ y, e y ∈ Submodule.span ℂ_[p] (Set.range fun t : Fin (k' + 1) × Fin (finrank ℚ_[p] M) => T t.1 (P (b t.2))) := fun y => by
    obtain ⟨h, hh⟩ := exists_eq_sum_of_mem_iSup_range T (h6.le ⟨y, rfl⟩)
    have : e y = e (ε y) := by rw [← he', End.mul_apply, End.mul_apply, ← End.mul_apply ε ε, h4]
    rw [this, hh, map_sum]
    exact sum_mem fun l _ => by
      rw [eT]
      exact rP l _ (sp.ge (pj2 _))
  obtain ⟨f₀, k1, k2⟩ := linearForm_key cv he lw (fun t => fixP _ _) rg
  obtain ⟨Ae, mA, eA⟩ := he
  have sΨ : ∀ q : Fin (k' + 1) × Fin (finrank ℚ_[p] M) → ℚ_[p], ∑ l, linearFormOfValues P f₀ (T l) (∑ s, q (l, s) • b s) = ∑ t, q t • linearFormGerms C f₀ (T t.1 (P (b t.2))) := fun q => by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun l _ => by
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
  have a1 : ∀ l v, Ae (linearFormOfValues P f₀ (T l) v) = linearFormOfValues P f₀ (T l) v := fun l v => (eA f₀ _).symm.trans (congrArg (linearFormGerms C f₀) (fixP l v))
  have a2 : ∀ f y, Ae (linearFormGerms C f y) ∈ ⨆ l, (linearFormOfValues P f₀ (T l)).range := fun f y => by
    obtain ⟨q, hq⟩ := k2 f y
    rw [← eA, hq, ← sΨ]
    exact sum_mem fun l _ => Submodule.mem_iSup_of_mem l ⟨_, rfl⟩
  choose t ht using fun i => (cv i).1
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, r, k', fun l => linearFormOfValues P f₀ (T l), fun v v' o => ?_, ?_, ?_, fun X cx γ => ?_⟩
  · have q0 := k1 (fun t => b.repr (v t.1 - v' t.1) t.2) (by
      rw [← sΨ]
      have sr : ∀ l, ∑ s, b.repr (v l - v' l) s • b s = v l - v' l := fun l => b.sum_repr _
      simp only [sr]
      simp only [map_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 o)
    exact funext fun l => sub_eq_zero.1 (b.repr.map_eq_zero_iff.1 (Finsupp.ext fun s => congrFun q0 (l, s)))
  · obtain ⟨i₀⟩ : Nonempty (Fin r) := not_isEmpty_iff.1 fun _ => h5 (LinearMap.ext fun _ => funext isEmptyElim)
    have cx := (AbsoluteGenusZero.N.liftingStatement_holds p Ω _ (cv i₀)).2.1 (Finset.univ.biUnion t)
    exact ⟨_, cx, fun l v i => j1_le ge (cv i) cx (le_sup_of_le_right (ht i ▸ adjoin.mono _ _ _ (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem t (Finset.mem_univ i))))) (linearFormGerms_mem_germSpanOfClasses rb cv _ _ _)⟩
  · have o : ∀ i, ∀ x ∈ C i, ∀ᶠ e in 𝓝 (1 : Γ), σ e i = i ∧ a e i x = x := fun i x m =>
      ((h1 i).2 x m).1.mem_nhds ⟨by simp, (a 1 i).injective (by simpa using (((h1 i).2 x m).2 1 1).symm)⟩
    refine ⟨Finset.univ.biUnion t, ?_⟩
    filter_upwards [eventually_all.2 fun i => ((o i 0 (zero_mem _)).mono fun _ h => h.1).and
      ((eventually_all_finset _).2 fun x m => (o i x (ht i ▸ subset_adjoin _ _ m)).mono fun _ h => h.2)] with γ n s' e' a3 l v i
    have := linearFormGerms_symmetry_apply rb ge cv (h2 γ).1 (b := ⟨(a γ i, π γ), ((h2 γ).1 i).1⟩) rfl f₀ (T l (P v))
    show linearFormGerms C f₀ (T l (P (g γ v))) i = _
    rw [ev γ l v, (congrArg _ (n i).1.symm).trans this]
    refine germ_action_eq_of_agree ge (cv i) (fun x m => ringAut_eq_of_mem_adjoin (k' := Qb p) _ _ (t i) (fun x m => ((n i).2 x m).trans (a3 x (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, m⟩)).symm) (fun c => ?_) x (ht i ▸ m)) (linearFormGerms_mem_germSpanOfClasses rb cv _ _ _)
    rw [s'.2 c, e']
    exact ((h2 γ).1 i).1 c
  · choose E e1 e2 e3 using fun i => averagingOperatorExists_of_germsNatural ge p Ω _ (cv i) X cx
    obtain ⟨R, mR, eR⟩ := hR γ
    obtain ⟨Mx, m1, m2⟩ := (mA.mul mR).mul (matrix_entries_pi_comp_proj id e1)
    refine ⟨fun i j => ⟨Mx i j, m1 i j⟩, fun l v i => ?_, fun x hx j => ?_⟩
    · have e5 : linearFormOfValues P f₀ (T l) (g γ v) = Ae (R (linearFormOfValues P f₀ (T l) v)) := by
        rw [← a1 l (g γ v)]
        exact congrArg Ae ((congrArg (linearFormGerms C f₀) (ev γ l v)).trans (eR f₀ _))
      rw [← m2, e5]
      exact congrArg (fun x => Ae (R x) i) (funext fun j => (e3 j _ (linearFormGerms_mem_germSpanOfClasses rb cv _ _ _)).symm)
    · obtain ⟨w, hw⟩ := exists_linearFormGerms_eq_smul cv (x := fun i => E i ((Pi.single j x : Fin r → _) i)) fun i => e2 i _ (by
        rw [Pi.single_apply]; split_ifs; exacts [hx, zero_mem _])
      obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero : (1 : ℂ_[p]) ≠ 0)
      convert a2 f (ρ γ w) using 1
      rw [eR, hw, hf, one_smul]
      refine funext fun i => Eq.trans ?_ (m2 (Pi.single j x) i).symm
      rw [Finset.sum_eq_single j (fun b _ n => by rw [Pi.single_eq_of_ne n, map_zero]) (by simp), Pi.single_eq_same]
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
theorem ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.curveAtEachPlace_quotientCurves_holds : ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S.CutOutDescentToPadics := ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S.cutOutDescentToPadics_holds
