import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.DirectionalDerivative
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.WeightFiltration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.SkolemNoether
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.Example

noncomputable section
namespace ProPGrothendieck.IR
open MvPowerSeries TrivSqZeroExt Multiplicative IntermediateField
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem transvection_rank_two_le_frattini_layer : ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ G => ∀ (A B : Q → ℂ_[p]) (s : ℂ_[p]), ∀ c ∈ G, s ≠ 0 → IsZeroExtendedHom ⊤ A → IsZeroExtendedHom ⊤ B → B ≠ 0 → (∀ q, A (c q) = A q + s * B q) → (∀ q, B (c q) = B q) →
    IrreducibleOnCofinalLayers p (cs G) → HasIrreducibleCharacteristicLayer p (cs G) := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG A B s c hc s0 hA hB B0 cA cB gl
  have jm := foxMatrixStatement_of_foxVector foxVectorStatement_holds
  have kl := kl_of foxVectorStatement_holds jm seriesVanishingAtTorsionPoints_holds
  have : Finite {f : Q →* Multiplicative (ZMod p) // Continuous f} := Finite.of_injective (fun f => (f.1 ∘ a, f.1 ∘ b)) fun f f' e => Subtype.ext
    (FinitelyGeneratedFields.et_uniq sf (.of_card (n := 1) (by simp)) _ _ ((IsLocallyConstant.iff_continuous _).2 f.2) ((IsLocallyConstant.iff_continuous _).2 f'.2) (congrArg Prod.fst e) (congrArg Prod.snd e))
  obtain ⟨O, o1, hO, ir⟩ := exists_irreducible_layer_le gl (⨅ f : {f : Q →* Multiplicative (ZMod p) // Continuous f}, f.1.ker) (by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun f => ((IsLocallyConstant.iff_continuous _).2 f.2).isOpen_fiber 1)
  have ph : LiesInFrattiniSubgroup p O := fun f hf => o1.trans (iInf_le_of_le ⟨f, hf⟩ le_rfl)
  refine ⟨O, hO, ir, ?_, .inl ph⟩
  by_contra r2
  obtain ⟨h, x, χ, hx⟩ := universalStatement_holds p Q g a b G hp pp sf inn hG O hO.1
  let i : Fin h ⊕ Fin h := .inl ⟨0, lt_of_lt_of_le two_pos hx.2.1.1⟩
  refine B0 (tt_of universalStatement_holds foxVectorStatement_holds jm (gi_of foxVectorStatement_holds jm seriesVanishingAtTorsionPoints_holds) kl equalTracesIntertwiner_holds powerSeriesNotNorm_holds p Q g a b G hp pp sf inn hG O ⊤ B hO ir le_top
    (fun f hf y hy => ph (.mk' (fun x => ofAdd (f x)) fun u v => congrArg ofAdd (hf.2.2 _ trivial _ trivial)) (continuous_ofAdd.comp hf.1) hy) hB
    ((kl p Q g a b G hp pp sf inn hG O h x χ hO hx (x i) B (by rw [hx.2.2.2, Ne, add_eq_left]; exact tt_x0 i)
      ⟨IsClopen.continuous_indicator ⟨O.isClosed_of_isOpen hO.1, hO.1⟩ hB.1, fun y m => Set.indicator_of_notMem m _, fun u m v n => ?_⟩).1.1 ?_))
  · rw [Set.indicator_of_mem m, Set.indicator_of_mem n, Set.indicator_of_mem (O.mul_mem m n)]
    exact hB.2.2 _ trivial _ trivial
  rintro ψ cψ nt ⟨-, m, hm⟩ sψ k hk E γ hE e
  let ω : O →* ℂ_[p] := (fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.toMonoidHom.comp ψ
  have cω : Continuous ω := TrivSqZeroExt.continuous_fst.comp cψ
  obtain ⟨L, P⟩ := derivative_linear_and_finite_orbit p Q g a b G hp pp sf inn hG O h x χ hO hx ω cω
  choose! w hw using L nt
  obtain ⟨n, n0, hn⟩ := P m hm c hc
  obtain ⟨α, α1, α2, α3⟩ := exists_dualNumber_deformation_character ω cω hA
  have lin (k) (u v : ℂ_[p]) : ∑ i, (u * A (x i) + v * B (x i)) * w k i = u * ∑ i, A (x i) * w k i + v * ∑ i, B (x i) * w k i := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, add_mul, mul_assoc]
  have K : IsTraceRatioConstantAlong p (cs G) O (· = ω) fun q => γ.snd * A q + -(∑ i, A (x i) * w k i) * B q := by
    intro φ cφ _ e1 e2 k' hk' E' γ' hE' e'
    rw [(hw k' hk' φ (fun q => γ.snd * A q + -(∑ i, A (x i) * w k i) * B q) cφ (congrFun e1) e2).2 γ' ⟨E', hE', e'⟩, lin]
    obtain ⟨⟨g1, h1⟩, t1⟩ := hw k' hk' ψ B cψ (fun _ => rfl) sψ
    obtain ⟨⟨g2, h2⟩, t2⟩ := hw k hk α A α1 α2 α3
    obtain ⟨⟨g3, h3⟩, t3⟩ := hw k' hk' α A α1 α2 α3
    rw [← t1 _ h1, ← t2 _ h2, ← t3 _ h3]
    by_contra z
    refine r2 ⟨![ψ, α], ![k, k'], !![γ, g1; g2, g3], Fin.forall_fin_two.2 ⟨⟨cψ, hk, Fin.forall_fin_two.2 ⟨⟨E, hE, e⟩, h1⟩⟩, α1, hk', Fin.forall_fin_two.2 ⟨h2, h3⟩⟩,
      fun y => (α2 y).symm, nt, fun o => z ?_⟩
    rw [Matrix.det_fin_two] at o
    exact Eq.trans (by simp; ring) o
  have pw (n : ℕ) : ∀ q, A ((c ^ n) q) = A q + n * s * B q ∧ B ((c ^ n) q) = B q := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro q
      rw [pow_succ', MulAut.mul_apply, cA, cB, (ih q).1, (ih q).2]
      exact ⟨by push_cast; ring, rfl⟩
  have K' := Kd_comp_of_fixes_character (fun k m => (hG k m).1) hO (G.pow_mem hc n) hn K
  rw [show (fun q => γ.snd * A q + -(∑ i, A (x i) * w k i) * B q) ∘ (c ^ n) = fun q => γ.snd * A q + (γ.snd * (n * s) - ∑ i, A (x i) * w k i) * B q from
    funext fun q => by simp only [Function.comp_apply, pw n q]; ring] at K'
  obtain ⟨β, β1, β2, β3⟩ := exists_dualNumber_deformation_character ω cω (l := fun q => γ.snd * A q + (γ.snd * (n * s) - ∑ i, A (x i) * w k i) * B q)
    ⟨(continuous_const.mul hA.1).add (continuous_const.mul hB.1), fun _ m => (m trivial).elim, fun u m v m' => by simp only [hA.2.2 u m v m', hB.2.2 u m v m']; ring⟩
  obtain ⟨⟨g1, E1, h1, h2⟩, t1⟩ := hw k hk β (fun q => γ.snd * A q + (γ.snd * (n * s) - ∑ i, A (x i) * w k i) * B q) β1 β2 β3
  have := (t1 _ ⟨E1, h1, h2⟩).symm.trans (K' β β1 (nt.imp fun y o => (β2 y).trans_ne o) (funext β2) β3 k hk E1 g1 h1 h2)
  rw [lin, ← (hw k hk ψ B cψ (fun _ => rfl) sψ).2 γ ⟨E, hE, e⟩] at this
  have z : γ.snd ^ 2 * (n * s) = 0 := by linear_combination this
  simpa [n0, s0] using z
theorem toAdd_hom_ext_of_generators {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} {a b : Fin g → Q} (H : IsProPSurfaceGroup p a b) {l m : Q →* Multiplicative ℤ_[p]} (hl : Continuous l) (hm : Continuous m)
    (e : ∀ i, (l (a i)).toAdd = (m (a i)).toAdd ∧ (l (b i)).toAdd = (m (b i)).toAdd) (q : Q) : (l q).toAdd = (m q).toAdd := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  let r : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ n)) := AddMonoidHom.toMultiplicative (PadicInt.toZModPow n).toAddMonoidHom
  have lc (l : Q →* Multiplicative ℤ_[p]) (hl : Continuous l) : IsLocallyConstant (r.comp l) := ((FinitelyGeneratedFields.et_cont_iff _).1 (continuous_toAdd.comp hl) n).comp ofAdd
  exact congrArg toAdd (DFunLike.congr_fun (FinitelyGeneratedFields.et_uniq H (.of_card (n := n) (by simp)) _ _ (lc l hl) (lc m hm)
    (funext fun i => congrArg r (toAdd.injective (e i).1)) (funext fun i => congrArg r (toAdd.injective (e i).2))) q)
theorem traceDeterminantExample_of_rank (_rk : ProPGrothendieck.IR.SurfaceRankInPowerSeriesRing) (hif : ProPGrothendieck.IR.IrreducibleLayersCriterion) : ProPGrothendieck.IR.TraceDeterminantExample := by
  intro p _ r d hp hr hd H
  obtain ⟨hK, X⟩ := OpenSubgroupCriterionFirstCase.cyclotomicSecondHomologyMembers_holds p r d hp hr hd
  refine X ?_
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g a b j π h1 h2 hs hpro hj hi h7 h8 hk h0 e1 e2 _ hc s
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  obtain ⟨κ, hκ⟩ := SurfaceActionWeightCriterion.exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  have con e : Continuous (κ e) := (hj.isClosedEmbedding hi).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
  let i : Fin g := ⟨0, zero_lt_two.trans_le hs.1⟩
  obtain ⟨l, hl, la, lb⟩ := FinitelyGeneratedFields.et_ex hs 1 0
  obtain ⟨m, hm, ma, mb⟩ := FinitelyGeneratedFields.et_ex hs 0 1
  have gl := (hif p _ hp hK Ω Q E F A R j π h1 h2 hj hi h7 h8 hk h0 g a b hs hpro hc).2
    ⟨OpenSubgroupCriterionFirstCase.oneFibre_or_openImage_with_members.1 p _ hp hK Ω Q E F A R g a b j π h1 h2 hs hpro hj hi h7 h8 hk h0 (.inr ⟨hc, s⟩), im_inf p j π a b hi κ hκ con i l hl (la i) s⟩
  refine H Ω Q E F A R j π h1 h2 hj hi h7 h8 hk h0 g a b hs hpro hc e1 e2 ?_
  have eG : {k : Q → Q | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹} = cs (((Ge F).comap π).map κ) := Set.ext fun c =>
    ⟨fun ⟨e, e1, e2⟩ => ⟨_, ⟨e, e1, rfl⟩, funext fun q => hi (by rw [e2, hκ])⟩, by rintro ⟨_, ⟨e, e1, rfl⟩, rfl⟩; exact ⟨e, e1, hκ e⟩⟩
  rw [eG] at gl ⊢
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  have : IsAlgClosed (algebraicClosure ℚ_[p] Ω) := IsAlgClosure.isAlgClosed ℚ_[p]
  have : CharZero (algebraicClosure ℚ_[p] Ω) := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  obtain ⟨N, s⟩ := s
  obtain ⟨e, c, c1, c2, c3⟩ := s a (fun k => b k * a k ^ p ^ N)
    (fun l m _ _ => Finset.sum_congr rfl fun k _ => by simp only [map_mul, map_pow, toAdd_mul, toAdd_pow, nsmul_eq_mul]; ring)
    fun l _ k => ⟨by simp, (l (a k)).toAdd, by simp⟩
  obtain rfl : c = κ e := funext fun x => hi ((c2 x).trans (hκ e x).symm)
  have ho (l : Q →* Multiplicative ℤ_[p]) (hl : Continuous l) : IsZeroExtendedHom ⊤ fun q => zC p (l q).toAdd :=
    ⟨continuous_padicInt_to_padicComplex₂.comp (continuous_toAdd.comp hl), fun _ m => (m trivial).elim, fun u _ v _ => by simp⟩
  refine transvection_rank_two_le_frattini_layer p Q g a b _ hp (fun N o _ => hpro ⟨N, o⟩) hs ?_ ?_ _ _ ((p : ℂ_[p]) ^ N) _ ⟨e, c1, rfl⟩ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (ho l hl) (ho m hm)
    (fun z => by simpa [mb] using congrFun z (b i)) (fun q => ?_) (fun q => congrArg _ (toAdd_hom_ext_of_generators hs (l := m.comp (κ e).toMonoidHom) (hm.comp (con e)) hm (fun k => ?_) q)) gl
  · rintro _ ⟨q, rfl⟩
    exact ⟨j q, Subgroup.ker_le_comap _ _ (hk.ge ⟨q, rfl⟩), MulEquiv.ext fun u => hi (by rw [hκ]; simp)⟩
  · rintro _ ⟨e, o, rfl⟩
    refine ⟨con e, fun l m u v => ?_⟩
    rw [hc e _ (hκ e) l m u v, CurvesBelowTowersStatements.chi_eq p (algebraicClosure ℚ_[p] Ω).val.toRingHom 1 (π e).toRingEquiv
      fun z => ((_root_.mem_fixingSubgroup_iff _).1 o z (mem_algebraicClosure_iff.1 z.2)).symm, map_one, Units.val_one, one_mul]
  · refine (congrArg (zC p) (toAdd_hom_ext_of_generators hs (l := l.comp (κ e).toMonoidHom) (m := l * m ^ p ^ N) (hl.comp (con e)) (hl.mul (hm.pow _)) (fun k => ?_) q)).trans (by simp)
    exact ⟨(congrArg toAdd (c3 l hl k).1).trans (by simp [ma]), (congrArg toAdd (c3 l hl k).2).trans (by simp [la, mb])⟩
  · exact ⟨congrArg toAdd (c3 m hm k).1, (congrArg toAdd (c3 m hm k).2).trans (by simp [ma])⟩
end ProPGrothendieck.IR
