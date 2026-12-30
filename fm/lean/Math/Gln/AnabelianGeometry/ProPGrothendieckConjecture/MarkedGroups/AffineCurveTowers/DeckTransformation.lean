import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.PointCoordinates
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.ActionOnCharacters

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionLimitTower.A Polynomial ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts
open scoped Classical
theorem dp_cl {Ω : Type} [Field Ω] [IsAlgClosed Ω] (k : Subfield Ω) (h : ∀ z, IsAlgebraic k z → z ∈ k) : IsAlgClosed k := .of_exists_root _ fun q m i => by
  obtain ⟨z, e⟩ := IsAlgClosed.exists_aeval_eq_zero Ω q (degree_pos_of_irreducible i).ne'
  exact ⟨⟨z, h z ⟨q, m.ne_zero, e⟩⟩, (algebraMap k Ω).injective ((aeval_algebraMap_apply_eq_algebraMap_eval _ q).symm.trans (e.trans (map_zero _).symm))⟩
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem dp_of (fg : ExistsGeneralConstants) : PointPushAroundHandle := by
  intro p _ X hp R _ _ _ _ _ _ T g a b z t B x y P0 ht hB pp M kx pn _ xP y0 ey tp rk e1 _ th n
  have := tower_isGalois_fixedField_top T
  have := Module.finite_of_finrank_eq_succ rk
  have al : Algebra.IsAlgebraic X.Ω⟮x.1⟯ T.KK := dp_tw (F := fx X.Ω T.af ⊤) fun c => (dp_tr (val _) x c).2 (.of_finite _ _)
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap X.Ω T.KK).injective
  have nm : t ∉ Finset.univ.image fun i : Fin (2 * g) => X.c ((i : ℕ) + 1) := fun h => (Finset.mem_image.1 h).elim fun _ h => ht (h.2 ▸ isAlgebraic_algebraMap _)
  have ci : Function.Injective fun i : Fin (2 * g) => X.c ((i : ℕ) + 1) := fun i j h => Fin.ext (by simpa using h)
  have ey' : y ^ 2 = aeval x (∏ b ∈ B, (Polynomial.X - C b)) := by simp [ey]
  obtain ⟨θ, t1, t2, t3⟩ := th (.refl _) (-1) fun _ _ => rfl
  obtain ⟨ι, κ, o, hι⟩ := kx _ θ t1 fun O d n hd w => by
    obtain ⟨c, f, hf⟩ := pn.2 O d n hd
    have m : x.1 ∉ O.1 := fun m => xP (by simpa using (hf _).2 (by rwa [(tower_mem_fixedField_top_iff T _).1 x.2]))
    obtain ⟨S, hS⟩ := unique_pole_of_odd_natDegree ey' (by rw [natDegree_finsetProd_X_sub_C_eq_card, hB, Finset.card_insert_of_notMem nm, Finset.card_image_of_injective _ ci]; simp) tp w
    exact (hS ((O.1.comap (algebraMap (fx X.Ω T.af ⊤) T.KK)).comap θ.toRingHom) (fun c => show (θ _).1 ∈ O.1 by rw [t1]; exact O.2.1 c) (fun h : (θ x).1 ∈ O.1 => m (t2 ▸ h))).trans (hS (O.1.comap (algebraMap _ T.KK)) O.2.1 m).symm
  have i1 : ι x = x := by rw [hι, t2]
  have i2 : ι y = -y := by simp [hι, t3]
  have yi := involutionInvertsCharacters_holds _ R T p x ι κ hp (SurfaceGroupOuterActions.A.index_eq_prime_pow_of_proP pp) (fun O d l hd => by_contra fun n => by
      obtain ⟨c, f, hf⟩ := pn.2 O d (fun h => n (by simp [h])) hd
      have : f⁻¹ * d * f ∈ l.1.ker := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (by
        simpa [CuspedSurfaceGroupWeights.rel, map_list_prod, List.map_ofFn, Function.comp_def] using congrArg l.1 M.2.2.1)) (isClosed_singleton.preimage l.2) ((pn.1 c _).1 fun z => by
          rw [hf, hd, hf, ← RingAut.mul_apply (T.af f), ← map_mul, ← RingAut.mul_apply, ← map_mul]; group)
      exact n (by simpa using this)) x.2
    (by
      have := relfinrank_map_map X.Ω⟮x⟯ ⊤ (fx X.Ω T.af ⊤).val
      rwa [relfinrank_top_right, rk, adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val] at this)
    ⟨o.1, o.2.1, by simp [i1]⟩ ⟨y, y.2, by simpa [i2, CharZero.neg_eq_self_iff] using y0⟩
  obtain ⟨l, cl, la, -⟩ := CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_markLim p _ _ _ M _ (CuspedSurfaceGroupWeights.ActionOnDouble.proP_multiplicative_padicInt p) (fun _ => .ofAdd 1) 1 1 (by simp [CuspedSurfaceGroupWeights.rel])
  obtain ⟨C, c1, c2⟩ := dp_cnt T pp M x.1
  obtain ⟨α, hα⟩ := fg p X hp t C n ht c1
  have kB : ∀ k : Subfield X.Ω, t ∈ k → ∀ b ∈ B, b ∈ k := fun k h => by simp [hB, h, or_imp, forall_and, add_mem]
  have nk : ∀ (k : Subfield X.Ω) (w : X.Ω), Transcendental k w → w ∉ k := fun k w h m => h (isAlgebraic_algebraMap (⟨w, m⟩ : k))
  refine ⟨α, fun c d e => by_contra fun n => ?_, fun c m => ?_, fun P p0 hP c c0 => ?_⟩
  · obtain ⟨k, -, -, h, -, h', -⟩ := hα d _ rfl
    exact nk k _ h' (e ▸ h c n)
  · obtain ⟨k, h, -, -, -, h', -⟩ := hα c _ rfl
    exact nk k _ h' (kB k h _ m)
  obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 c0
  obtain ⟨k, k1, k2, k3, k4, k5, ⟨γ, k6, k7⟩, k8⟩ := hα c _ rfl
  have := dp_cl k k4
  obtain ⟨A, hA⟩ : ∃ A : IntermediateField k T.KK, ∀ z, z ∈ A ↔ IsAlgebraic k⟮x.1⟯ z := ⟨(algebraicClosure k⟮x.1⟯ T.KK).restrictScalars k, fun _ => mem_algebraicClosure_iff⟩
  have gd : ∀ d ≠ c.succ, valuesOnSubfieldAreConstants k X.Ω A (P d).1 := Fin.cases (fun _ => valuesOnSubfieldAreConstants_of_notMem hA (P 0).2.1 (dp_x hA) p0) fun d n =>
    valuesOnSubfieldAreConstants_of_notMem hA (P _).2.1 (inv_mem (sub_mem (dp_x hA) (A.algebraMap_mem ⟨_, k3 d fun e => n (congrArg _ e)⟩))) (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 (hP d)).resolve_left fun e =>
      e1.1 ((Subtype.ext (sub_eq_zero.1 e) : x = algebraMap X.Ω _ _) ▸ isAlgebraic_algebraMap _))
  have g1 := mem_Fx_iff_forall_apply_eq.1 k6
  have aq : ∀ (N : Type) [Field N] [Algebra X.Ω N] (w : N), aeval w (∏ b ∈ B.attach, (Polynomial.X - Polynomial.C (⟨b.1, kB k k1 _ b.2⟩ : k))) = ∏ b ∈ B, (w - algebraMap X.Ω N b) := fun N _ _ w => by
    rw [map_prod, ← B.prod_attach]
    exact Finset.prod_congr rfl fun b _ => by rw [map_sub, aeval_X, aeval_C]; rfl
  obtain ⟨s, σ, τ, w, v, s1, s2, s3, s4, s5, s6, s7⟩ := dp_core T (Q := fun s => s '' X.ConstantField₃ = X.ConstantField₃) e1.1 tp rk (ey' ▸ algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ x)) y0
    ((show y.1 ^ 2 = _ by simpa using congrArg (val _) ey).trans (aq _ x.1).symm) hA ((congrArg _ (Set.ext hA)).trans (c2 k k2)) (gd 0 c0.symm) o i1 i2 (a ⟨0, by have := M.2.1; omega⟩) (P c.succ) k5 (hP c)
    γ.toRingEquiv (fun c => g1 _ (.inl c.2)) (γ.commutes _) (fun β h => by
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ_[p] X.Ω (α c) - t) two_pos
      obtain ⟨r', hr'⟩ := IsAlgClosed.exists_pow_nat_eq (∏ i : Fin (2 * g), (algebraMap ℚ_[p] (Qb p) (α c) - ((i : ℕ) + 1))) two_pos
      have e : β ^ 2 = (r * X.c r') ^ 2 := by
        rw [h, aq, hB, Finset.prod_insert nm, Finset.prod_image ci.injOn, mul_pow, hr, ← map_pow, hr', map_prod]
        exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [map_sub, IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) X.Ω]; rfl)
      show γ β = _
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with rfl | rfl <;> simp [k7 r hr, g1 _ (.inr ⟨r', rfl⟩)]) k8
  have sc : ∀ z ∈ X.ConstantField₃, σ z = z := fun z m => by
    obtain ⟨u, hu, rfl⟩ := s1.ge m
    have : σ (s (γ u)) = γ (s u) := RingEquiv.congr_fun s2 u
    rwa [g1 _ (.inr hu), g1 _ (.inr m)] at this
  refine ⟨.ofRingEquiv (f := σ) fun r => sc _ ⟨_, (IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) X.Ω r).symm⟩, mem_Fx_iff_forall_apply_eq.2 fun z m => m.elim (fun e => e ▸ s3 ⟨t, k1⟩) (sc z),
    τ, 1, Pi.mulSingle c.succ w, s4, fun _ _ => rfl, fun d => ?_, ⟨l, cl⟩, fun d => ?_⟩ <;> rcases eq_or_ne d c.succ with rfl | n
  · rwa [Pi.mulSingle_eq_same]
  · intro z
    rw [Pi.mulSingle_eq_of_ne n, inv_one, map_one]
    exact s7 _ (gd d n) z
  · rw [Pi.mulSingle_eq_same]
    refine iff_of_false (fun h : l w = 1 => ?_) (by simp)
    have := congrArg l s6
    rw [map_mul, map_mul, map_mul, map_inv, h, show l (κ _) = _ from yi ⟨l, cl⟩ _, mul_comm, mul_right_inj] at this
    simpa [la, CharZero.eq_neg_self_iff] using congrArg Multiplicative.toAdd this
  · simp [n]
end ProPGrothendieck.MarkedSurfaceGroups
