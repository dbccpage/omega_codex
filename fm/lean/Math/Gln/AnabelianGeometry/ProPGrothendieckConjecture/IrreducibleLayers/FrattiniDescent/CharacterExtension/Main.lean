import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CharacterExtension.Extension

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime]
theorem t2_inj : Function.Injective (rootsOfUnityCoeHom p) := fun _ _ e => Subtype.ext (Units.ext e)
theorem t2_lift {V : Type} [Group V] (ψ : V →* ℂ_[p]) (h : ∀ v, ψ v ^ p = 1) : ∃ ζ : V →* rootsOfUnity p ℂ_[p], (rootsOfUnityCoeHom p).comp ζ = ψ :=
  ⟨ψ.toHomUnits.codRestrict _ fun v => Units.ext (h v), rfl⟩
def characterExtensionCondition {V : Type} [Group V] [TopologicalSpace V] (ψ : V →* ℂ_[p]) (k : V → V) (a : ℂ_[p]) : Prop := ∃ A, IsActionOnCohomology ψ k A ∧ LinearMap.trace _ _ A = a
theorem t2_of (ud : CompleteDVRSeriesStatement) (r1 : R1) : T2 := by
  rintro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG E _ _ _ _ κ - O - h x χ cκ rfl cr - - u - ir ph ζ₁ c₀ n₀ p₀
  by_contra nt
  obtain ⟨f1, f2, f3, -⟩ := foxVectorStatement_holds p Q g a b _ hp pp sf inn hG O h x χ cr u
  obtain ⟨h2, k1, -⟩ := surfaceFoxMatrixProducts_of foxVectorStatement_holds p Q g a b _ hp pp sf inn hG O h x χ cr u
  have jm := foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g a b _ hp pp sf inn hG O h x χ cr u
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ := Fintype.ofFinite (rootsOfUnity p ℂ_[p])
  obtain ⟨ζ₀, rfl⟩ := t2_lift ζ₁ (DFunLike.congr_fun p₀)
  have ck : ∀ e, Continuous (κ e) := fun e => (hG _ ⟨e, rfl⟩).1
  have : O.Normal := ⟨fun y m q => cr.2 _ (hG _ (inn ⟨q, rfl⟩)).1 y m⟩
  let r : E →* MulAut O := .mk' (fun e => ⟨⟨fun v => ⟨κ e v, cr.2 _ (ck e) _ v.2⟩, fun v => ⟨κ e⁻¹ v, cr.2 _ (ck _) _ v.2⟩, fun v => Subtype.ext (by simp), fun v => Subtype.ext (by simp)⟩,
    fun v w => Subtype.ext (by simp)⟩) fun e e' => MulEquiv.ext fun v => Subtype.ext (by simp)
  have er : ∀ e v, (r e v : Q) = κ e v := fun _ _ => rfl
  have cr' : ∀ e, Continuous (r e) := fun e => ((ck e).comp continuous_subtype_val).subtype_mk _
  clear_value r
  choose j hj using fun q => inn ⟨q, rfl⟩
  replace hj : ∀ q, r (j q) = MulAut.conjNormal q := fun q => MulEquiv.ext fun v => Subtype.ext (by rw [er, hj]; rfl)
  let M : Subgroup E :=
    { carrier := {e | ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (r e y) = l y}
      one_mem' := by simp
      mul_mem' := fun s t l c y => by rw [map_mul, MulAut.mul_apply, s l c, t l c]
      inv_mem' := fun {e} s l c y => by simpa using (s l c (r e⁻¹ y)).symm }
  have : M.Normal := ⟨fun e s f l c y => by simpa using s (l.comp (r f).toMonoidHom) (c.comp (cr' f)) (r f⁻¹ y)⟩
  have mM : ∀ e, e ∈ M ↔ ∀ y, χ (r e y * y⁻¹) = 1 := fun e => by
    simp only [(k1 _).2.1]
    simp only [map_mul, map_inv, mul_inv_eq_one]
    exact ⟨fun s y l c => s l c y, fun s l c y => s y l c⟩
  have mχ : ∀ e ∈ M, ∀ y, χ (r e y) = χ y := fun e s y => by rw [← inv_mul_cancel_right (r e y) y, map_mul, (mM e).1 s, one_mul]
  have mT : ∀ e ∈ M, ⇑(r e) ∈ HomologyTrivialStabilizer₂ p (cs κ.range) O := fun e s => ⟨⟨_, ⟨_, ⟨e, rfl⟩, rfl⟩, er e⟩, s⟩
  have ho : ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → ∀ e (y : O), l (κ e y) = l (r e y * y⁻¹ : O) + l y := fun l o e y => by rw [← o.2.2 _ (Subtype.property _) _ y.2]; simp [er]
  obtain ⟨-, ⟨k, t, g1, g2, g3⟩, -⟩ := r1 p Q g a b _ hp pp sf inn hG E κ (M.map κ) O O h x χ cκ rfl cr cr le_rfl u (fun k => ⟨by
    rintro ⟨e, s, rfl⟩
    refine ⟨⟨e, rfl⟩, fun l o => funext fun y => (em (y ∈ O)).elim (fun m => (ho l o e ⟨y, m⟩).trans (by rw [(k1 _).2.2.1 ((mM e).1 s _) l o, zero_add])) fun m => ?_⟩
    exact (o.2.1 _ fun n => m (by simpa using cr.2 _ (ck e⁻¹) _ n)).trans (o.2.1 y m).symm, by
    rintro ⟨⟨e, rfl⟩, s⟩
    exact ⟨e, (mM e).2 fun y => (k1 _).2.2.2 fun l o => add_eq_right.1 ((ho l o e y).symm.trans (congrFun (s l o) y)), rfl⟩⟩) ir
  have : ∀ i, ∃ e : (⁅M, M⁆ : Subgroup E), ⇑(r e) = k i := fun i => by
    obtain ⟨⟨_, ⟨c, m, rfl⟩, e⟩, -⟩ := g1 i
    obtain ⟨f, n, rfl⟩ := (Subgroup.map_commutator M M κ).ge m
    exact ⟨⟨f, n⟩, funext fun y => Subtype.ext ((er _ _).trans (e y).symm)⟩
  choose k' hk using this
  have le := Subgroup.commutator_le_left M M
  have ev : ∀ ψ : O →* ℂ_[p], Continuous ψ → ∃ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev ∧ ψ = ev.toMonoidHom.comp χ := fun ψ c => by
    obtain ⟨ev, c', e⟩ := f3 ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp ψ) (TrivSqZeroExt.continuous_inl.comp c)
    exact ⟨klF ev, continuous_fst_eval c', MonoidHom.ext fun y => congrArg TrivSqZeroExt.fst (DFunLike.congr_fun e y).symm⟩
  have on : ∀ ψ : O →* ℂ_[p], Continuous ψ → ∀ e ∈ M, ∃ A, IsActionOnCohomology ψ (r e) A := fun ψ c e m => by
    obtain ⟨ev, -, rfl⟩ := ev ψ c
    exact kl_ex (r e).toMonoidHom (cr' e) fun v => congrArg ev (mχ e m v).symm
  have up : ∀ ω, rootsOfUnityCoeHom p ω ^ p = 1 := fun ω => (mem_rootsOfUnity' _ _).1 ω.2
  have pw : ∀ (ψ : O →* ℂ_[p]) ζ, (ψ * (rootsOfUnityCoeHom p).comp ζ) ^ p = ψ ^ p := fun ψ ζ => MonoidHom.ext fun y => by simp [mul_pow, up]
  have cj : ∀ (ψ : O →* ℂ_[p]) e f a, characterExtensionCondition ψ (r (f * e * f⁻¹)) a ↔ characterExtensionCondition (ψ.comp (r f).toMonoidHom) (r e) a := by
    have : ∀ (ψ ψ' : O →* ℂ_[p]) e f a, (∀ v, ψ' v = ψ (r f⁻¹ v)) → characterExtensionCondition ψ (r e) a → characterExtensionCondition ψ' (r (f * e * f⁻¹)) a := fun ψ ψ' e f a s ⟨A, o, t⟩ => by
      have c := cr' f⁻¹
      simp only [map_mul, map_inv] at s c ⊢
      obtain ⟨F, w⟩ := exists_cohomology_equiv_conj_transport (r f) (cr' f) c s o
      exact ⟨_, w, by rw [LinearMap.trace_conj', t]⟩
    exact fun ψ e f a => ⟨fun s => by simpa [mul_assoc] using this _ (ψ.comp (r f).toMonoidHom) _ f⁻¹ a (by simp) s, this _ _ e f a (by simp)⟩
  let T : Subgroup (O →* rootsOfUnity p ℂ_[p]) :=
    { carrier := {ζ | Continuous ((rootsOfUnityCoeHom p).comp ζ) ∧ ∀ ψ : O →* ℂ_[p], Continuous ψ → ψ ^ p ≠ 1 → ∀ e ∈ ⁅M, M⁆, ∀ a, characterExtensionCondition ψ (r e) a ↔ characterExtensionCondition (ψ * (rootsOfUnityCoeHom p).comp ζ) (r e) a}
      one_mem' := ⟨continuous_const, by simp⟩
      mul_mem' := fun {ζ ξ} s t => by
        rw [Set.mem_ofPred, MonoidHom.comp_mul]
        exact ⟨s.1.mul t.1, fun ψ c n e m a => mul_assoc ψ _ _ ▸ (s.2 ψ c n e m a).trans (t.2 _ (c.mul s.1) (by rwa [pw]) e m a)⟩
      inv_mem' := fun {ζ} s => by
        have c' : Continuous ((rootsOfUnityCoeHom p).comp ζ⁻¹) := (s.1.comp continuous_inv).congr fun y => congrArg (rootsOfUnityCoeHom p) (map_inv ζ y)
        refine ⟨c', fun ψ c n e m a => ?_⟩
        rw [s.2 (ψ * _) (c.mul c') (by rwa [pw]) e m a, mul_assoc, ← MonoidHom.comp_mul]
        simp }
  have : Finite T := .of_injective (fun ζ => ζ.1 ∘ x) fun ζ ξ e => Subtype.ext (MonoidHom.ext fun y => t2_inj (DFunLike.congr_fun (t2_ext pp u ζ.2.1 ξ.2.1 fun i => congrArg (rootsOfUnityCoeHom p) (congrFun e i)) y))
  have : Nontrivial T := by
    refine ⟨⟨ζ₀, c₀, fun ψ c n e m a => ?_⟩, 1, fun o => n₀ (by rw [show ζ₀ = 1 from congrArg Subtype.val o]; rfl)⟩
    obtain ⟨A, a1⟩ := on ψ c e (le m)
    obtain ⟨B, b1⟩ := on (ψ * (rootsOfUnityCoeHom p).comp ζ₀) (c.mul c₀) e (le m)
    have : _ = _ := by_contra fun o => nt ⟨ψ, M.map ((MulAut.toPerm O).comp r), A, B, c, fun z => n (by rw [z, one_pow]), fun z => n (by rw [← pw, z, one_pow]), by
      rintro _ ⟨e, s, rfl⟩; exact mT e s, _, (Subgroup.map_commutator M M _).le ⟨e, m, rfl⟩, a1, b1, o⟩
    exact ⟨fun ⟨_, s, t⟩ => ⟨B, b1, by rw [← this, gi_uniq a1 s, t]⟩, fun ⟨_, s, t⟩ => ⟨A, a1, by rw [this, gi_uniq b1 s, t]⟩⟩
  let _ : MulAction Q T :=
    { smul := fun q ζ => ⟨ζ.1.comp (r (j q⁻¹)).toMonoidHom, ζ.2.1.comp (cr' _), fun ψ c n e m a => by
        have := ζ.2.2 (ψ.comp (r (j q⁻¹)⁻¹).toMonoidHom) (c.comp (cr' _)) (fun z => n (MonoidHom.ext fun y => by simpa using DFunLike.congr_fun z (r (j q⁻¹) y))) _ (Subgroup.Normal.conj_mem inferInstance e m (j q⁻¹)) a
        rw [cj, cj] at this
        convert this using 2 <;> ext y <;> simp⟩
      one_smul := fun ζ => Subtype.ext (MonoidHom.ext fun y => congrArg ζ.1 (show r _ _ = _ by simp [hj]))
      mul_smul := fun q q' ζ => Subtype.ext (MonoidHom.ext fun y => congrArg ζ.1 (show r _ _ = r _ (r _ _) by simp [hj])) }
  obtain ⟨l, ix⟩ := exists_index_openSubgroup_eq_pow_of_proP Fact.out pp ⟨O, u.1⟩
  obtain ⟨ζ, z1, z2⟩ := t2_fix (p := p) (Q := Q) (H := T) (fun ζ => ⟨1, Subtype.ext (MonoidHom.ext fun y => t2_inj (by simpa using up _))⟩) (fun _ => rfl) fun q => ⟨l, fun ζ => Subtype.ext (MonoidHom.ext fun y => by
    obtain ⟨v, e⟩ : ∃ v : O, q ^ p ^ l = v := ⟨⟨_, ix ▸ O.pow_index_mem q⟩, rfl⟩
    show ζ.1 (r _ y) = _
    rw [hj, e, show MulAut.conjNormal (v : Q)⁻¹ y = v⁻¹ * y * v⁻¹⁻¹ from rfl]
    simp)⟩
  obtain ⟨c, hc⟩ := t2_core ud pp u f1 f2 (r.comp (⁅M, M⁆ : Subgroup E).subtype) (fun e => ⟨cr' _, mχ _ (le e.2)⟩) (fun q e => ⟨⟨_, Subgroup.Normal.conj_mem inferInstance _ e.2 (j q)⟩, by simp [hj]⟩) k' t
    (fun i i' => by simpa [hk] using g2 i i') g3 ζ ζ.2.1 (fun q y => by rw [← hj, ← inv_inv q]; exact DFunLike.congr_fun (congrArg Subtype.val (z2 q⁻¹)) y) fun e => by
      obtain ⟨⟨J, t, δ, m⟩, jm⟩ := jm _ (mT _ (le e.2))
      let o : Fin h ⊕ Fin h := .inl ⟨0, by omega⟩
      refine ⟨J, t, δ, m, fun f hf d => ?_⟩
      have := kl_div ((1 + X o) ^ p - 1) (fun z => by simpa [pderiv_pow, NeZero.ne p] using congrArg (constantCoeff ∘ pderiv (R := ℤ_[p]) o) z) (Option.elim · t f) (Option.elim · (-1) (rootsOfUnityCoeHom p))
        (seriesVanishingAtTorsionPoints_holds p _ _ _ _ fun v c _ => ?_) d
      · exact Eq.symm (by simpa [neg_add_eq_zero] using this)
      simp only [map_mul, mul_left_comm _ (v (_ - _)), ← Finset.mul_sum]
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => ?_)
      obtain ⟨v', c', e'⟩ := ev (v.toMonoidHom.comp χ * (rootsOfUnityCoeHom p).comp ζ.1) ((c.comp u.2.2.1).mul ζ.2.1)
      have w : ∀ i, v' (1 + X i) = rootsOfUnityCoeHom p (ζ.1 (x i)) * v (1 + X i) := fun i => by rw [← u.2.2.2, mul_comm]; exact (DFunLike.congr_fun e' _).symm
      obtain ⟨A, a1, a2, -⟩ := (jm J t δ m _ v _ c rfl ⟨o, Ne.isUnit fun z => n (by simp [z])⟩).2
      obtain ⟨B, b1, b2, -⟩ := (jm J t δ m _ v' _ c' e' ⟨o, Ne.isUnit fun z => n (by simpa [z, mul_pow, up, sub_eq_zero] using congrArg (· ^ p) (w o).symm)⟩).2
      obtain ⟨B', b3, b4⟩ := (ζ.2.2 _ (c.comp u.2.2.1) (fun z => n (by simpa [u.2.2.2, sub_eq_zero] using DFunLike.congr_fun z (x o))) _ e.2 _).1 ⟨A, a1, a2⟩
      simp [← hf v v' c c' w, ← b2, ← b4, gi_uniq b1 b3]
  obtain ⟨ξ, rfl⟩ := t2_lift c fun q => (hc q).1
  let F := mulEquivOfPrimeCardEq (G := rootsOfUnity p ℂ_[p]) (G' := Multiplicative (ZMod p)) (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ p) (by simp)
  have e : ∀ y : O, ξ y = ζ.1 y := fun y => t2_inj ((hc 1).2 y)
  refine z1 (Subtype.ext (MonoidHom.ext fun y => (e y).symm.trans (F.injective ((ph (F.toMonoidHom.comp ξ) (continuous_of_continuousAt_one _ ((continuousAt_const (y := 1)).congr ?_)) y.2).trans (map_one F).symm))))
  filter_upwards [(u.1.isOpenMap_subtype_val _ ((Set.toFinite (rootsOfUnityCoeHom p '' {1}ᶜ)).isClosed.isOpen_compl.preimage ζ.2.1)).mem_nhds ⟨1, fun ⟨_, a, b⟩ => a ((t2_inj b).trans (map_one _)), rfl⟩]
  rintro _ ⟨y, m, rfl⟩
  simp [e, show ζ.1 y = 1 from by_contra fun n => m ⟨_, n, rfl⟩]
end ProPGrothendieck.IR
