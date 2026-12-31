import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CurveGroupAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Correspondences.ScalarExtension

noncomputable section
namespace ProPGrothendieck.CurveTowers.N
open IntermediateField Module Filter Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal TensorProduct ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {L : Subfield F} {Z : IntermediateField (Qb p) F} {π : (F ≃ₐ[L] F) →* padicAbsGaloisGroup p} {d : F ≃ₐ[L] F} {m : ℕ}
  {V : Type} [AddCommGroup V] [Module ℚ_[p] V] {ι : V →ₗ[ℚ_[p]] Ge Z → ℚ_[p]} {g : (F ≃ₐ[L] F) →* End ℚ_[p] V} {H : Type} [AddCommGroup H] [Module ℂ_[p] H] {η : (F ≃ₐ[L] F) →* End ℂ_[p] H}
theorem additive_function_fixed_of_forall_apply_eq {γ : F ≃ₐ[L] F} (f : ∀ z ∈ Z, γ z = z) {R : Type} [AddCommGroup R] {l : Ge Z → R} (a : ∀ x y, l (x * y) = l x + l y) : CarriesFunctionTo γ l l := by
  obtain ⟨w, o⟩ := ge_fix (C := Z) γ.toRingEquiv f
  intro s v q
  have : v * w = w * s := Subtype.ext (AlgEquiv.ext fun z => show v.1 (w.1 z) = w.1 (s.1 z) by rw [← o, ← o]; exact q z)
  have t := congrArg l this
  rwa [a, a, add_comm, add_left_cancel_iff] at t
theorem exists_action_on_additive_functions [IsAlgClosed F] (h : IsCyclicCovering Z π d m) (kp : ∀ (γ : F ≃ₐ[L] F), ∀ z ∈ Z, γ z ∈ Z) : ∃ r : (F ≃ₐ[L] F) → Ge Z → Ge Z, (∀ γ δ, r (γ * δ) = r δ ∘ r γ) ∧
    (∀ γ, ∀ l ∈ PadicH1OfSubfield p Z, l ∘ r γ ∈ PadicH1OfSubfield p Z) ∧ ∀ (γ : F ≃ₐ[L] F) (R : Type) (l l' : _ → R), CarriesFunctionTo γ l l' ↔ l' = l ∘ r γ := by
  choose r hr using fun γ : F ≃ₐ[L] F => exists_conj_of_mapsTo (C := Z) (C' := Z) γ.toRingEquiv (kp γ)
  replace hr : ∀ (γ : F ≃ₐ[L] F) v z, v.1 (γ z) = γ ((r γ v).1 z) := hr
  have un : ∀ (γ : F ≃ₐ[L] F) v s, (∀ z, v.1 (γ z) = γ (s.1 z)) → r γ v = s := fun γ v s e => Subtype.ext (AlgEquiv.ext fun z => γ.injective ((hr γ v z).symm.trans (e z)))
  have mv : ∀ (γ : F ≃ₐ[L] F) (R : Type) (l l' : _ → R), CarriesFunctionTo γ l l' ↔ l' = l ∘ r γ := fun γ R l l' =>
    ⟨fun e => funext fun v => e _ v (hr γ v), fun e s v o => by rw [e, Function.comp, un γ v s o]⟩
  refine ⟨r, fun γ δ => funext fun v => un _ _ _ fun z => by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hr, hr]; rfl, fun γ l o => ?_, mv⟩
  obtain ⟨l', e⟩ := (ge_mv h.2.2.1 h.2.2.1 ⟨(γ.toRingEquiv, (π γ).toRingEquiv), h.2.2.2.1 γ⟩ ((kp γ)) ⟨l, o⟩ (gof_groupMapGerm l)).1
  exact (mv γ _ _ _).1 e ▸ l'.2
theorem eigenspace_eq_span_range_projector [IsAlgClosed F] (rb : AbsoluteGenusZero.CompleteCurveMapsFreeValues) (h : IsCyclicCovering Z π d m) (kp : ∀ (γ : F ≃ₐ[L] F), ∀ z ∈ Z, γ z ∈ Z) (nw : CyclicCoveringCondition d m ι g) : (∀ γ, Commute (g γ) (g d)) ∧ ∀ θ : ℂ_[p], IsPrimitiveRoot θ (p ^ (m + 1)) →
    ∀ (H : Submodule ℂ_[p] (Ge Z → ℂ_[p])) (P : V → _ → _), (∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel Z ∅ p : Set (Ge Z)) ∧ CarriesFunctionTo d l (θ • l)) →
    (∀ v x, P v x = ∑ i ∈ Finset.range (p ^ (m + 1)), ι (g (d ^ i) v) x • θ⁻¹ ^ i) → H = Submodule.span _ (Set.range P) := by
  obtain ⟨ij, gm, rg⟩ := nw
  have pp : p.Prime := Fact.out
  have n0 : 0 < p ^ (m + 1) := pow_pos pp.pos _
  obtain ⟨r, rm, rq, mv⟩ := exists_action_on_additive_functions h kp
  obtain ⟨N, x, -, b, c⟩ := rb p (Qb p) F _ ⟨RingHom.id _⟩ h.2.2.1
  replace gm := fun γ v => (mv γ _ _ _).1 (gm γ v)
  have iq : ∀ v, ι v ∈ PadicH1OfSubfield p Z := fun v => let ⟨a, a', _, e⟩ := (rg _).1 ⟨v, rfl⟩; e ▸ sub_mem a'.2 a.2
  have fd : FiniteDimensional ℚ_[p] V := .of_injective (LinearMap.funLeft ℚ_[p] ℚ_[p] x ∘ₗ ι) fun v w e => ij (congrArg Subtype.val (b.1 (a₁ := ⟨_, iq v⟩) (a₂ := ⟨_, iq w⟩) e))
  obtain ⟨y, y0, hZ, hy, ζ, z, dy⟩ := h.2.2.2.2.2
  have gk : ∀ (γ : F ≃ₐ[L] F) (c : L), γ c = c := fun γ c => γ.commutes c
  have fz : ∀ γ, π γ = 1 → γ y = y → ∀ z ∈ Z, γ z = z := fun γ e f z o => ringAut_eq_of_mem_adjoin (k' := Qb p) γ.toRingEquiv 1 (insert y L) (fun z o => o.elim (fun o => o ▸ f) fun o => gk γ ⟨z, o⟩)
    (fun c => (h.2.2.2.1 γ c).trans (by rw [e]; rfl)) z (hZ ▸ o)
  have fx : ∀ γ, π γ = 1 → γ y = y → ∀ l ∈ PadicH1OfSubfield p Z, l ∘ r γ = l := fun γ e f l o => ((mv γ _ _ _).1 (additive_function_fixed_of_forall_apply_eq (fz γ e f) (h1_mem.1 o).2.1)).symm
  have g1 : ∀ γ, π γ = 1 → γ y = y → g γ = 1 := fun γ e f => LinearMap.ext fun v => ij ((gm γ v).trans (fx γ e f _ (iq v)))
  have d1 := h.2.2.2.2.1
  have dp : ∀ i : ℕ, (d ^ i) y = (ζ ^ i : L) * y := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, gk, dy, pow_succ, Subfield.coe_mul, mul_assoc]
  have e1 : π (d ^ p ^ (m + 1)) = 1 := by rw [map_pow, d1, one_pow]
  have e2 : (d ^ p ^ (m + 1)) y = y := by rw [dp, z.pow_eq_one, Subfield.coe_one, one_mul]
  refine ⟨fun γ => ?_, fun θ t H P hH hP => ?_⟩
  · obtain ⟨a, e⟩ : ∃ c : L, γ y = c * y := by
      have : NeZero (p ^ (m + 1)) := ⟨n0.ne'⟩
      obtain ⟨j, -, e⟩ := (z.map_of_injective L.subtype.injective).eq_pow_of_pow_eq_one (ξ := γ y / y) (by
        rw [div_pow, ← map_pow, show γ (y ^ _) = y ^ _ from gk γ ⟨_, hy⟩, div_self (pow_ne_zero _ y0)])
      exact ⟨ζ ^ j, (div_eq_iff y0).1 e.symm⟩
    have := g1 ((d * γ)⁻¹ * (γ * d)) (by simp [d1]) ((d * γ).symm_apply_eq.2 (show γ (d y) = d (γ y) by
      simp only [dy, e, map_mul, gk]; ring))
    exact (map_mul g _ _).symm.trans (((congrArg g (mul_inv_cancel_left (d * γ) _)).symm.trans (by rw [map_mul, this, mul_one])).trans (map_mul g _ _))
  let J := functionsBaseChange ℂ_[p] ι
  have ji : Function.Injective J := functionsBaseChange_injective ι ij
  have jc := functionsBaseChange_baseChange_comp (L := ℂ_[p]) ι (gm d)
  have key : H = (End.eigenspace ((g d).baseChange ℂ_[p]) θ).map J := by
    ext w
    rw [hH, mv]
    refine ⟨fun ⟨o, e⟩ => ?_, ?_⟩
    · suffices w ∈ J.range by
        obtain ⟨s, rfl⟩ := this
        exact ⟨s, End.mem_eigenspace_iff.2 (ji (by rw [jc, ← e, map_smul])), rfl⟩
      have pw : ∀ i : ℕ, w ∘ r (d ^ i) = θ ^ i • w := fun i => by
        induction i with
        | zero => rw [pow_zero, pow_zero, one_smul, ← (mv 1 _ _ _).1 (additive_function_fixed_of_forall_apply_eq (fun _ _ => rfl) o.2.1)]
        | succ i ih => rw [pow_succ', rm, ← Function.comp_assoc, ih, Pi.smul_comp, ← e, smul_smul, pow_succ]
      choose l hl using fun j => b.2 (Pi.single j 1)
      have q : w = ∑ j, fun u => (l j).1 u • w (x j) := c.injOn o (hc_mem.1 (sum_mem fun j _ => j1_up (l j).2 _)) (funext fun i => by
        have : ∀ j, (l j).1 (x i) = (Pi.single j 1 : _ → ℚ_[p]) i := fun j => congrFun (hl j) i
        simp [this, Pi.single_apply, -Fintype.sum_sum_type])
      choose v hv using fun j => (rg _).2 ⟨l j, ⟨_, rq (d ^ p ^ m) _ (l j).2⟩, (mv _ _ _ _).2 rfl, rfl⟩
      have t1 : θ ^ p ^ m - 1 ≠ 0 := sub_ne_zero.2 (t.pow_ne_one_of_pos_of_lt (pow_pos pp.pos _).ne' (Nat.pow_lt_pow_right pp.one_lt m.lt_succ_self))
      rw [← Submodule.smul_mem_iff _ t1, sub_smul, one_smul, ← pw]
      refine ⟨∑ j, w (x j) ⊗ₜ v j, funext fun s => ?_⟩
      rw [Pi.sub_apply, Function.comp, congrFun q s, congrFun q (r _ s), map_sum]
      simp only [Finset.sum_apply, J, functionsBaseChange_tmul, hv, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Function.comp]
    · rintro ⟨s, o, rfl⟩
      refine ⟨hc_mem.1 ?_, by rw [← jc, End.mem_eigenspace_iff.1 o, map_smul]⟩
      clear o
      induction s with
      | zero => simp
      | tmul a v => exact (funext (functionsBaseChange_tmul ι a v) : J _ = _) ▸ j1_up (iq v) a
      | add _ _ a a' => rw [map_add]; exact add_mem a a'
  rw [key, v1_span n0 (by rw [← map_pow, g1 _ e1 e2]) t.pow_eq_one, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext v s
  simp only [Function.comp, map_sum, Finset.sum_apply, J, functionsBaseChange_tmul, hP, map_pow]
attribute [local instance] cpDistribMulAction cpMulAction cpModuleAddMonoid cpModuleAddZeroClass cpDistribSMul qpDistribMulAction qpMulAction
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000 in
theorem exists_equivariant_projector_span_eq_top [IsAlgClosed F] (rb : AbsoluteGenusZero.CompleteCurveMapsFreeValues) (cc : IsCyclicCovering Z π d m) (nw : CyclicCoveringCondition d m ι g) {θ : ℂ_[p]} {τ : (F ≃ₐ[L] F) → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p fun _ : Fin 1 => Z)} {j : H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p fun _ : Fin 1 => Z}
    (ji : Function.Injective j) (jr : j.range = (τ d).eigenspace θ) (hθ : IsPrimitiveRoot θ (p ^ (m + 1)))
    (sy : ∀ γ, AbsoluteGenusZero.IsCurvePermutingAction (fun _ : Fin 1 => Z) (π γ) 1 (fun _ => γ.toRingEquiv) (τ γ) ∧ ∀ l, j (η γ l) = τ γ (j l)) :
    ∃ (P : V →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H) (J : H →ₗ[ℂ_[p]] Ge Z → ℂ_[p]), (∀ h, J h = (j h 0).1) ∧ Function.Injective J ∧ (∀ (γ : F ≃ₐ[L] F) h, CarriesFunctionTo γ (J h) (J (η γ h))) ∧
      (∀ v, J (P v) = fun x => ∑ i ∈ Finset.range (p ^ (m + 1)), ι (g (d ^ i) v) x • θ⁻¹ ^ i) ∧ Submodule.span ℂ_[p] (Set.range P) = ⊤ ∧ ∀ γ v, P (g γ v) = η γ (P v) := by
  obtain ⟨J, hJ⟩ : ∃ J : H →ₗ[ℂ_[p]] Ge Z → ℂ_[p], ∀ h, J h = (j h 0).1 := ⟨Submodule.subtype _ ∘ₗ LinearMap.proj 0 ∘ₗ j, fun _ => rfl⟩
  have Ji : Function.Injective J := fun a b e => ji (funext fun i => Subtype.ext (by rwa [Subsingleton.elim i 0, ← hJ, ← hJ]))
  have pr := fun (γ : F ≃ₐ[L] F) z => (((sy γ).1 0).2.1 z).2
  have mv : ∀ (γ : F ≃ₐ[L] F) h, CarriesFunctionTo γ (J h) (J (η γ h)) := fun γ h a b o => by rw [hJ, hJ, (sy γ).2]; exact ((sy γ).1 0).2.2 _ a b o
  obtain ⟨cm, hv⟩ := eigenspace_eq_span_range_projector rb cc pr nw
  refine (And.intro (hv θ hθ J.range _ (fun l => ⟨?_, fun ⟨a, b⟩ => ?_⟩) fun _ _ => rfl) trivial).elim fun sp _ => ?_
  · rintro ⟨h, rfl⟩
    refine ⟨hJ h ▸ hc_mem.1 (j h 0).2, ?_⟩
    rw [← map_smul, ← ji (((sy d).2 h).trans ((End.mem_eigenspace_iff.1 (jr ▸ ⟨h, rfl⟩)).trans (map_smul j θ h).symm))]
    exact mv d h
  · obtain ⟨h, e⟩ : (fun _ => ⟨l, Submodule.subset_span a⟩) ∈ j.range := jr ▸ End.mem_eigenspace_iff.2 (funext fun i => Subtype.ext (j1_mv d.toRingEquiv (pr d) (((sy d).1 i).2.2 _) b))
    exact ⟨h, by rw [hJ, e]⟩
  choose P hP using fun v => sp.ge (Submodule.subset_span ⟨v, rfl⟩)
  refine ⟨⟨⟨P, fun a b => Ji ?_⟩, fun c a => Ji ?_⟩, J, hJ, Ji, mv, hP, Submodule.map_injective_of_injective Ji ?_, fun γ v => Ji (j1_mv γ.toRingEquiv (pr γ) (fun a b o => ?_) (mv γ _))⟩
  · rw [map_add, hP, hP, hP]; funext; simp [add_smul, Finset.sum_add_distrib]
  · show J (P (c • a)) = J (_ • P a)
    rw [J.map_smul, hP a, hP (c • a), algebraMap_smul]; funext; simp [Finset.smul_sum, mul_smul]
  · rw [Submodule.map_span, Submodule.map_top, ← Set.range_comp, sp]
    exact congrArg _ (congrArg _ (funext hP))
  · show J (P _) _ = J (P _) _
    rw [hP, hP]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← nw.2.1 γ (g (d ^ i) v) a b o, map_pow, ← End.mul_apply, ← ((cm γ).pow_right i).eq, End.mul_apply]
theorem exists_scalar_extension_linearFormGerms_eq (rb : AbsoluteGenusZero.CompleteCurveMapsFreeValues) (ge : AbsoluteGenusZero.N.GermsNatural) {Ω' : Type} [Field Ω'] [Algebra (Qb p) Ω'] [IsAlgClosed Ω'] {r : ℕ} {C : Fin r → IntermediateField (Qb p) Ω'} (cv : ∀ i, Cv (C i) ∅) (ii : Function.Injective ι)
    {P : V → H} {J : H →ₗ[ℂ_[p]] Ge Z → ℂ_[p]} {s : Finset ℕ} {D : ℕ → V → V} {c : ℕ → ℂ_[p]} (hP : ∀ v, J (P v) = fun x => ∑ i ∈ s, ι (D i v) x • c i)
    (sp : Submodule.span ℂ_[p] (Set.range P) = ⊤) {ψ : V →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω'} (hψ : ∀ v i, ψ v i ∈ GermSpanOfClasses p (C i)) :
    ∃ T : H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p C, ∀ h (f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]), ∃ v, ι v = f ∘ J h ∧ linearFormGerms C f (T h) = ψ v := by
  let R := fun h w => ∀ f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p], ∃ v, ι v = f ∘ J h ∧ linearFormGerms C f w = ψ v
  have ad : ∀ h w h' w', R h w → R h' w' → R (h + h') (w + w') := fun h w h' w' a b f => by
    obtain ⟨v, a, a'⟩ := a f
    obtain ⟨v', b, b'⟩ := b f
    exact ⟨v + v', by rw [map_add, map_add, a, b]; exact funext fun _ => (f.map_add _ _).symm, by rw [map_add, map_add, a', b']⟩
  have sm : ∀ (c : ℂ_[p]) h w, R h w → R (c • h) (c • w) := fun c h w a f => by
    rw [map_smul]
    exact a (f ∘ₗ LinearMap.mulLeft _ c)
  have un : ∀ h w w', R h w → R h w' → w = w' := fun h w w' a b => eq_of_linearFormGerms_eq rb ge cv fun f => by
    obtain ⟨v, a, a'⟩ := a f
    obtain ⟨v', b, b'⟩ := b f
    rw [a', b', ii (a.trans b.symm)]
  choose κ hκ using fun v => exists_linearFormGerms_eq_smul cv (hψ v)
  have ex : ∀ h ∈ Submodule.span ℂ_[p] (Set.range P), ∃ w, R h w := fun h m => by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨v, rfl⟩ := m
      refine ⟨∑ i ∈ s, c i • κ (D i v), fun f => ⟨∑ i ∈ s, f (c i) • D i v, funext fun x => by simp [hP, mul_comm], ?_⟩⟩
      simp only [map_sum, linearFormGerms_smul, hκ, map_smul]
      simp
    | zero => exact ⟨0, fun f => ⟨0, by rw [map_zero, map_zero]; exact funext fun _ => f.map_zero.symm, by rw [map_zero, map_zero]⟩⟩
    | add _ _ _ _ a b => exact a.elim fun _ a => b.elim fun _ b => ⟨_, ad _ _ _ _ a b⟩
    | smul c _ _ a => exact a.elim fun _ a => ⟨_, sm c _ _ a⟩
  choose T hT using fun h => ex h (sp ▸ trivial)
  exact ⟨⟨⟨T, fun a b => un _ _ _ (hT _) (ad _ _ _ _ (hT a) (hT b))⟩, fun c a => un _ _ _ (hT _) (sm c _ _ (hT a))⟩, hT⟩
end ProPGrothendieck.CurveTowers.N
