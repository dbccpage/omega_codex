import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.MarkedGroups.ReferenceCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.NormalFormOnCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ShapiroIsomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime]
theorem om_comp_eq_mul_closed_quotient {V : Type} [Group V] [TopologicalSpace V] [Pf V] {h k : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p h k V) (Y : ClosedProPSurfaceGroup p) (q : V →* Y.Q) (qc : Continuous q) (qs : Function.Surjective q) {J : Set V}
    (qk : q.ker = primeSetResidualKernel {p} J) (j1 : ∀ b t, T.c b t ∈ J) (j2 : ∀ w ∈ J, w = 1 ∨ ∃ b t, IsConj (T.c b t) w) (σ : V →* V) (cσ : Continuous σ) (c : Y.Q → Y.Q) (hc : ∀ v, q (σ v) = c (q v)) (u : ℤ_[p])
    (ho : ∀ l m : V →ₜ* Multiplicative ℤ_[p], (∀ i t, l (T.c i t) = 1) → (∀ i t, m (T.c i t) = 1) → T.om (l ∘ σ) (m ∘ σ) = u * T.om l m)
    (m m' : Y.Q →* Multiplicative ℤ_[p]) (cm : Continuous m) (cm' : Continuous m') : om p (c ∘ Y.a) (c ∘ Y.b) m m' = u * om p Y.a Y.b m m' := by
  have k1 : ∀ b t, q (T.c b t) = 1 := fun b t => qk.ge (Subgroup.mem_sInf.2 fun U o => o.2.2.2 (j1 b t))
  obtain ⟨c, cc, e⟩ : ∃ d : Y.Q →* Y.Q, Continuous d ∧ ⇑d = c := by
    obtain ⟨d, a, b⟩ := CurveSurfaceGroup.as_lift q (q.comp σ) qc qs (qc.comp cσ) fun v o => (hc v).trans (by rw [o, ← map_one q, ← hc, map_one])
    exact ⟨d, a, funext (qs.forall.2 fun v => (b v).trans (hc v))⟩
  subst e
  obtain ⟨y, hy⟩ := OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p Y.Q ⊤ Y.g h _ _ (tp (q ∘ T.a)) (tp (q ∘ T.b)) (isProPSurfaceGroup_surfaceSystem_top Y.sf) (Subtype.ext (by
    simpa [CuspidalExtension.rel, map_list_prod, List.map_ofFn, Function.comp_def, k1] using congrArg q T.one))
  have z : ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → IsHom p ⊤ fun u => toAdd (l u) := fun l o => ⟨(continuous_toAdd.comp o).continuousOn, fun u _ v _ => by simp⟩
  replace hy : ∀ l l' : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous l' → T.om (l ∘ q) (l' ∘ q) = y * om p Y.a Y.b l l' := fun l l' a b => hy _ _ (z l a) (z l' b)
  rcases h with _ | h
  · obtain rfl : m = 1 := (MonoidHom.cancel_right qs).1 (continuous_hom_ext_of_topological_generators T.dense _ _ (cm.comp qc) continuous_const (by
      rintro _ ((⟨i, -⟩ | ⟨i, -⟩) | ⟨i, rfl⟩)
      exacts [i.elim0, i.elim0, by simp [k1]]))
    simp [om]
  have f : ∀ l : V →ₜ* Multiplicative ℤ_[p], (∀ i t, l (T.c i t) = 1) → ∃ l' : Y.Q →* Multiplicative ℤ_[p], Continuous l' ∧ l' ∘ q = l := fun l o => by
    refine (CurveSurfaceGroup.as_lift q l.toMonoidHom qc qs l.continuous fun v m => toAdd.injective (PadicInt.ext_of_toZModPow.1 fun n => ?_)).imp fun _ a => ⟨a.1, funext a.2⟩
    let t : V →* Multiplicative (ZMod (p ^ n)) := (AddMonoidHom.toMultiplicative (PadicInt.toZModPow n).toAddMonoidHom).comp l.toMonoidHom
    have lc : IsLocallyConstant t := ((isLocallyConstant_toZModPow₉ n).comp_continuous (f := fun v => toAdd (l v)) (by fun_prop)).comp ofAdd
    refine (congrArg toAdd (Subgroup.mem_sInf.1 (qk.le m) t.ker ⟨inferInstance, lc.isOpen_fiber 1, fun r a b => ?_, fun w a => ?_⟩)).trans (map_zero _).symm
    · rw [Subgroup.index_ker] at b
      have := b.trans (Subgroup.card_subgroup_dvd_card _)
      rw [Nat.card_congr toAdd, Nat.card_zmod] at this
      exact (Nat.prime_dvd_prime_iff_eq a Fact.out).1 (a.dvd_of_dvd_pow this)
    · obtain rfl | ⟨b, s, e⟩ := j2 w a
      · exact map_one t
      · exact (isConj_iff_eq.1 (t.map_isConj e)).symm.trans (by simp [t, o])
  obtain ⟨l0, a1, a2, a3⟩ := CuspidalExtension.exists_padic_character_trivial_on_cusps T (Pi.single 0 1) 0
  obtain ⟨m0, b1, b2, b3⟩ := CuspidalExtension.exists_padic_character_trivial_on_cusps T 0 1
  obtain ⟨l1, c1, d1⟩ := f l0 a3
  obtain ⟨m1, c2, d2⟩ := f m0 b3
  have y0 : y ≠ 0 := fun o => by
    have := hy l1 m1 c1 c2
    rw [d1, d2, o] at this
    simp [CuspidalExtension.ProPSurfaceGroup.om, a1, a2, b1, b2, Fin.sum_univ_succ] at this
  refine mul_left_cancel₀ y0 ((hy (m.comp c) (m'.comp c) (cm.comp cc) (cm'.comp cc)).symm.trans ?_)
  rw [mul_left_comm, ← hy m m' cm cm']
  refine .trans ?_ (ho ⟨m.comp q, cm.comp qc⟩ ⟨m'.comp q, cm'.comp qc⟩ (fun i t => (congrArg m (k1 i t)).trans (map_one m)) fun i t => (congrArg m' (k1 i t)).trans (map_one m'))
  exact congrArg₂ T.om (funext fun v => congrArg m (hc v).symm) (funext fun v => congrArg m' (hc v).symm)
variable {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [T2Space Q] (hP : ProP p Q) {g : ℕ} {a b : Fin g → Q} (V : Subgroup Q) (oV : IsOpen (V : Set Q)) [Pf V] (κ : MulAut Q) (cκ : Continuous κ)
  (σ : V →ₜ* V) (hσ : ∀ v, (σ v : Q) = κ v) (u : ℤ_[p])
include hP oV cκ hσ
theorem exists_closed_surface_group_multiplier (sf : IsProPSurfaceGroup p a b) (H : NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp a) (tp b) κ u) : ∃ (h : ℕ) (T : CuspidalExtension.ProPSurfaceGroup p h 0 V), ∀ l m : V →ₜ* Multiplicative ℤ_[p], T.om (l ∘ σ) (m ∘ σ) = u * T.om l m := by
  obtain ⟨h, α, β, ⟨-, s1, s2⟩, w⟩ := CharacterOnH2FromWeights.SecondHomologyWeight.wt_sys p hP (isProPSurfaceGroup_surfaceSystem_top sf) V oV
  refine ⟨h, ⟨α, β, Fin.elim0, CuspidalExtension.Pp_of_proP (GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP oV), by simpa [CuspidalExtension.rel] using s1, fun D _ _ o x y z r => by simpa using s2 D o x y (by simpa [CuspidalExtension.rel] using r)⟩, fun l m => ?_⟩
  have z : ∀ l : V →ₜ* Multiplicative ℤ_[p], IsHom p ⊤ fun u => toAdd (l u) := fun l => ⟨Continuous.continuousOn (by fun_prop), fun u _ v _ => by simp⟩
  obtain ⟨l', l1, l2⟩ := GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p V _ (z l)
  obtain ⟨m', m1, m2⟩ := GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p V _ (z m)
  simpa only [SecondMomentModules.om, CuspidalExtension.ProPSurfaceGroup.om, Function.comp, ← hσ, l2, m2] using w κ u cκ (fun v => hσ v ▸ (σ v).2) H l' m' l1 m1
theorem exists_marked_surface_group_multiplier [nV : V.Normal] {n : ℕ} {x : Fin (n + 1) → Q} (hM : CuspedSurfaceGroupWeights.MarkSys p a b x) (H : ∀ c, ∃ q w, MarkedGraphOfGroups.IsPadicPower₄ p (x c) u w ∧ κ (x c) = q * w * q⁻¹) : ∃ (h k : ℕ) (T : CuspidalExtension.ProPSurfaceGroup p h k V),
    (∀ b t, (T.c b t : Q) ∈ ⋃₀ MarkedSurfaceGroups.In x) ∧ (∀ w : V, w.1 ∈ ⋃₀ MarkedSurfaceGroups.In x → w = 1 ∨ ∃ b t, IsConj (T.c b t) w) ∧
      ∀ l m : V →ₜ* Multiplicative ℤ_[p], (∀ i t, l (T.c i t) = 1) → (∀ i t, m (T.c i t) = 1) → T.om (l ∘ σ) (m ∘ σ) = u * T.om l m := by
  choose c hc using fun i => ((CuspidalExtension.padicPowersInProPGroups_holds p).2.2 Q (CuspidalExtension.Pp_of_proP hP) (x i)).exists
  obtain rfl : (fun i => c i (ofAdd 1)) = x := funext hc
  choose t ht using fun i => show ∃ q, ∀ z, κ (c i (ofAdd z)) = q * c i (ofAdd (u * z)) * q⁻¹ by
    obtain ⟨q, _, ⟨e, e1, e2, rfl⟩, o⟩ := H i
    rw [continuous_hom_padicInt_ext_one e (c i).toMonoidHom e1 (c i).continuous e2] at o
    exact ⟨q, map_apply_ofAdd_eq_conj_of_one _ _ κ.toMonoidHom cκ u q o⟩
  obtain ⟨k, cu, τ, μ, y, hC, -⟩ := (GenusZeroAndOpenSubgroups.CuspWreathProduct.cuspLogarithm_holds₂ p Q g _ _ _ _ hP hM V oV).1 0
  obtain ⟨h, α, β, s, ⟨-, -, m1, m2⟩, -⟩ := OrbifoldSurfaceGroup.sh_core hP hM V oV hC
  obtain ⟨c1, -, c2⟩ := hC
  have hV := CuspidalExtension.Pp_of_proP (GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP oV)
  choose d hd using fun b => ((CuspidalExtension.padicPowersInProPGroups_holds p).2.2 V hV (s b * y b * (s b)⁻¹)).exists
  choose e he using fun i => OrbifoldSurfaceGroup.sh_exp (c i) V oV 1
  replace he : ∀ i q z, q * c i (ofAdd z) * q⁻¹ ∈ V ↔ (p : ℤ_[p]) ^ e i ∣ z := fun i q z => (nV.mem_comm_iff.trans (by simp)).trans (he i z)
  have hμ : ∀ b, μ b = p ^ e (cu b) := fun b => Nat.dvd_antisymm (((c1 b).2.2 _).1 (by rw [← OrbifoldSurfaceGroup.sh_nat, he, Nat.cast_pow])) (by
    have := ((c1 b).2.2 _).2 dvd_rfl
    rw [← OrbifoldSurfaceGroup.sh_nat, he, ← Int.cast_natCast (R := ℤ_[p]) (μ b), PadicInt.pow_p_dvd_int_iff] at this
    exact_mod_cast this)
  obtain ⟨r, hr⟩ : ∃ r : _ → Q, ∀ b, r b = s b * τ b := ⟨_, fun _ => rfl⟩
  have hT : ∀ b z, (d b (ofAdd z) : Q) = r b * c (cu b) (ofAdd (p ^ e (cu b) * z)) * (r b)⁻¹ := fun b => map_apply_ofAdd_eq_conj_of_one _ _ V.subtype continuous_subtype_val _ _ (by
    rw [hd, ← Nat.cast_pow, OrbifoldSurfaceGroup.sh_nat, ← hμ, hr]
    simp [(c1 b).1, mul_assoc])
  replace c2 : ∀ i w, ∃! b, cu b = i ∧ ∃ v ∈ V, ∃ z, w = v * r b * c i z := fun i w => (existsUnique_congr fun b => and_congr_right fun _ => (OrbifoldSurfaceGroup.sh_orb _ V oV _ _).symm.trans
    ⟨fun ⟨v, m, z, o⟩ => ⟨v * (s b : Q)⁻¹, mul_mem m (inv_mem (s b).2), z, by rw [o, hr]; group⟩, fun ⟨v, m, z, o⟩ => ⟨v * s b, mul_mem m (s b).2, z, by rw [o, hr]; group⟩⟩).1 (c2 i w)
  have cj : ∀ b (w : V) q z, (∃ v ∈ V, ∃ z, q = v * r b * c (cu b) z) → w.1 = q * c (cu b) (ofAdd (p ^ e (cu b) * z)) * q⁻¹ → IsConj (d b (ofAdd z)) w := by
    rintro b w _ z ⟨v, m, z', rfl⟩ o
    refine isConj_iff.2 ⟨⟨v, m⟩, Subtype.ext ?_⟩
    rw [o, mul_assoc (v * r b), ← map_mul, mul_comm z', map_mul, Subgroup.coe_mul, Subgroup.coe_mul, hT, Subgroup.coe_inv]
    group
  have cy : ∀ i q w, w ∈ Cyc (q * c i (ofAdd 1) * q⁻¹) ↔ ∃ z, q * c i (ofAdd z) * q⁻¹ = w := fun i q =>
    CuspedSurfaceGroupWeights.CuspDistribution.kap_range p ((MulAut.conj q).toMonoidHom.comp (c i).toMonoidHom) ((continuous_mulAut_conj₅ q).comp (c i).continuous)
  let T : CuspidalExtension.ProPSurfaceGroup p h (k + 1) V := ⟨α, β, d, hV, by simp only [hd]; exact m1, by simp only [hd]; exact m2⟩
  refine ⟨h, _, T, fun b z => ⟨_, .inr ⟨cu b, r b, rfl⟩, (cy _ _ _).2 ⟨_, (hT b (toAdd z)).symm⟩⟩, ?_, fun l m hl hm => ?_⟩
  · rintro w ⟨_, rfl | ⟨i, q, rfl⟩, o⟩
    · exact .inl (Subtype.ext o)
    obtain ⟨z, o⟩ := (cy _ _ _).1 o
    obtain ⟨z, rfl⟩ := (he i q z).1 (o ▸ w.2)
    obtain ⟨b, rfl, m⟩ := (c2 i q).exists
    exact .inr ⟨b, _, cj b w q z m o.symm⟩
  choose f f1 f2 using fun i => show ∃ b, cu b = cu i ∧ ∃ v ∈ V, ∃ z, κ (r b) * t (cu i) = v * r i * c (cu i) z by
    obtain ⟨b, o, v, m, z, w⟩ := (c2 (cu i) (κ.symm (r i * (t (cu i))⁻¹))).exists
    rw [κ.symm_apply_eq, map_mul, map_mul, ← ofAdd_toAdd z, ht, mul_inv_eq_iff_eq_mul] at w
    exact ⟨b, o, (κ v)⁻¹, inv_mem (hσ ⟨v, m⟩ ▸ (σ _).2), (ofAdd (u * toAdd z))⁻¹, by rw [w, map_inv]; group⟩
  have fi : Function.Injective f := fun i i' o => by
    have w : cu i' = cu i := by rw [← f1, ← o, f1]
    exact (c2 (cu i) _).unique ⟨rfl, f2 i⟩ ⟨w, by simpa only [o, w] using f2 i'⟩
  have fs := Finite.surjective_of_injective fi
  have k1 : ∀ i, IsConj (T.c i (ofAdd u)) (σ (T.c (f i) (ofAdd 1))) := fun i => cj i _ _ u (f2 i) (by
    rw [hσ, show T.c = d from rfl, hT, map_mul, map_mul, map_inv, f1, ht, mul_one, mul_comm u]
    group)
  rcases Nat.eq_zero_or_pos h with rfl | h0
  · simp [CuspidalExtension.ProPSurfaceGroup.om]
  obtain ⟨v, hv⟩ := CuspidalExtension.surfaceGroups_EO_holds p h _ _ V V T T σ
  obtain ⟨u1, -, u2⟩ := hv (fs.forall.2 fun i => CuspidalExtension.mem_closure_normalClosure_of_isConj_cusp T (k1 i))
  rw [← u2 _ ⟨f, fi⟩ k.succ_pos h0 k1 fun i hi => absurd (fs i) hi]
  exact u1 l m hl hm
omit hP oV cκ hσ
theorem characterOnLevelsReferenceCurve_holds : ProPGrothendieck.IR.CharacterOnLevelsReferenceCurve := by
  intro p _ K _ hp sK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π hF _ cj ij _ _ kπ _ 𝓘
  have : T2Space Q := .of_injective_continuous ij cj
  refine ⟨fun P m ⟨_, _, _, _, _, _, _, _, _, mc, _⟩ => Rf_of_Mc_reference_curve hp m (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p K F sK (IntermediateField.fg_top_iff.2 (IntermediateField.essFiniteType_iff.2 ⟨A, hF.symm⟩))) mc, ?_⟩
  rintro ⟨pro, g, a, b, H⟩ l cr e c hc
  have : j.range.Normal := kπ ▸ inferInstance
  obtain ⟨κ, ck, i1⟩ := SurfaceGroupOuterActions.C.exists_continuous_conj_action_on_normal cj ij
  have cκ : Continuous (κ e) := ck.comp (.prodMk_right e)
  have : Pf Q := {}
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  have : Pf l.O.toSubgroup := {}
  have hP : ProP p Q := fun U o _ => pro ⟨U, o⟩
  let σ : l.O.toSubgroup →ₜ* l.O.toSubgroup := ⟨((κ e).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun v => cr.2 _ cκ _ v.2, (cκ.comp continuous_subtype_val).subtype_mk _⟩
  have q : ∀ v, l.q (σ v) = c (l.q v) := fun v => hc v _ (i1 e v)
  rcases H with ⟨sf, hx, rfl⟩ | ⟨n, x, hM, hx, rfl⟩
  · obtain ⟨h, T, w⟩ := exists_closed_surface_group_multiplier hP _ cr.1 (κ e) cκ σ (fun _ => rfl) _ sf ((h2_action_iff_forall_om_comp_eq_mul _ _ _ _).2 (hx e _ (i1 e)))
    exact om_comp_eq_mul_closed_quotient T l.Y l.q l.con l.sur l.ker (fun i => i.elim0) (fun v o => .inl (by simpa using o)) σ.toMonoidHom σ.continuous c q _ fun l m _ _ => w l m
  · obtain ⟨h, k, T, w1, w2, w⟩ := exists_marked_surface_group_multiplier hP _ cr.1 (κ e) cκ σ (fun _ => rfl) _ hM fun i => (hx e i).imp fun _ o => o.imp fun _ o => ⟨o.1, ij ((i1 _ _).trans o.2)⟩
    exact om_comp_eq_mul_closed_quotient T l.Y l.q l.con l.sur l.ker w1 w2 σ.toMonoidHom σ.continuous c q _ w
end ProPGrothendieck.IR
