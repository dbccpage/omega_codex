import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.OpenCentralizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.LevelsAlongForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.DensityBound

noncomputable section
namespace ProPGrothendieck.SO.D
open ProPGrothendieck.SO.V ProPGrothendieck.SO.U ProPGrothendieck.SO.C MulAction Multiplicative Subgroup
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_retraction_centralizer {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] {F : Subgroup B} [F.Normal] (o : IsOpen (F : Set B)) (i : F.index = p) (tf : ∀ z ∈ F, z ^ p = 1 → z = 1) {s : B} (e : s ^ p = 1) (n : s ∉ F) :
    ∃ r : centralizer {s} →* ↥(centralizer {s} ⊓ F), Continuous r ∧ ∀ g, ∃ k : ℕ, g.1 = r g * s ^ k := by
  choose ι h using (d1_bi i (x := (s : B ⧸ F)) (by simpa using n)).2
  have := QuotientGroup.discreteTopology o
  have m : ∀ g : centralizer {s}, g.1 * (s ^ (ι g.1).1)⁻¹ ∈ centralizer {s} ⊓ F := fun g => ⟨(centralizer {s}).mul_mem g.2 (inv_mem (pow_mem (mem_centralizer_singleton_iff.2 rfl) _)), (QuotientGroup.eq_one_iff _).1 (mul_inv_eq_one.2 (h g.1).symm)⟩
  refine ⟨.mk' (fun g => ⟨_, m g⟩) fun a b => Subtype.ext ?_, (continuous_subtype_val.mul ((continuous_of_discreteTopology (f := fun q => (s ^ (ι q).1)⁻¹)).comp (QuotientGroup.continuous_mk.comp continuous_subtype_val))).subtype_mk _,
    fun g => ⟨_, (inv_mul_cancel_right _ _).symm⟩⟩
  have c : Commute b.1 s := mem_centralizer_singleton_iff.1 b.2
  have := tf (s ^ (ι (a * b).1).1 * (s ^ ((ι a.1).1 + (ι b.1).1))⁻¹) ((QuotientGroup.eq_one_iff _).1 (mul_inv_eq_one.2 ((h (a * b).1).trans (.trans (congrArg₂ (· * ·) (h a.1) (h b.1)).symm (pow_add ..).symm))))
    (by rw [(Commute.pow_pow_self ..).inv_right.mul_pow, inv_pow, pow_right_comm, pow_right_comm s (_ + _), e]; simp)
  change _ * _ * _ = _ * _ * (_ * _)
  rw [mul_inv_eq_one.1 this, add_comm, pow_add, mul_inv_rev, mul_assoc a.1, mul_assoc a.1, ← mul_assoc b.1, ← mul_assoc _ b.1, (c.pow_right _).inv_right.eq]
set_option maxHeartbeats 800000 in
theorem central_retraction_statement_of (ci : InfiniteIndexClosedSubgroups) (tr : ProductIsTransfer) (dy : DualOfFormAlongLevels) : FX := by
  intro p hp B _ _ _ _ pr Y j cj i o n f c oc
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have := profinite_t2Space (B := B)
  have cp : c ^ p = 1 := oc ▸ pow_orderOf_eq_one c
  have c1 : c ≠ 1 := fun e => hp.out.ne_one (by rw [← oc, e, orderOf_one])
  have tf : ∀ z ∈ j.range, z ^ p = 1 → z = 1 := by rintro _ ⟨z, rfl⟩ e; rw [surfaceGroup_eq_one_of_pow_eq_one hp.out.ne_zero (i ((map_pow ..).trans (e.trans (map_one j).symm))), map_one]
  have := j.range.quotient_finite_of_isOpen o
  refine .of_injective ((QuotientGroup.mk' j.range).comp (Subgroup.subtype _)) ((injective_iff_map_eq_one _).2 fun ⟨_, xc⟩ m => by_contra fun x1 => ?_)
  obtain ⟨x, rfl⟩ := (QuotientGroup.eq_one_iff _).1 m
  obtain ⟨κ, hκ⟩ : ∃ κ : B →* MulAut Y.Q, ∀ e q, j (κ e q) = e * j q * e⁻¹ :=
    ⟨(MulAut.congr (MonoidHom.ofInjective i).symm).toMonoidHom.comp MulAut.conjNormal, fun e q => congrArg Subtype.val ((MonoidHom.ofInjective i).apply_symm_apply (MulAut.conjNormal e (MonoidHom.ofInjective i q)))⟩
  have kc : ∀ e, Continuous (κ e) := fun e => (cj.isClosedEmbedding i).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
  obtain ⟨g, t⟩ := exists_not_commute_conj (x := x) fun e => x1 (Subtype.ext (by simp [e]))
  obtain ⟨V, v, v1, -, l, l', l1, l2, t⟩ := exists_open_subgroup_independent_forms_of_not_commute t
  obtain ⟨l, l1, l2⟩ : ∃ l : Y.Q → ℤ_[p], IsZeroExtendedHom V l ∧ l x ≠ 0 := by_contra fun z => t (by push Not at z; simp [z l l1, z l' l2])
  obtain ⟨O, cO, le⟩ := exists_Cr_subset_of_isOpen Y v (one_mem _)
  obtain ⟨l, l3, l4⟩ := exists_form_restrict_open l1 le cO.1
  obtain ⟨k, k0, -, xO⟩ := exists_pow_mem_of_index_ne_zero (finiteIndex_of_isOpen_subgroup cO.1).1 x
  replace l2 : l (x ^ k) ≠ 0 := by rw [← l4 _ xO, u_n l1 v1]; exact smul_ne_zero k0.ne' l2
  replace xc : κ c (x ^ k) = x ^ k := by rw [map_pow, show κ c x = x from i ((hκ ..).trans (mul_inv_eq_of_eq_mul (mem_centralizer_singleton_iff.1 xc).symm))]
  generalize x ^ k = x at l2 xO xc
  obtain ⟨A, h, a1, a2⟩ : ∃ A : Y.Q → ℤ_[p], IsZeroExtendedHom O A ∧ A x ≠ 0 ∧ ∀ z, A (κ c z) = A z := ⟨∑ r ∈ Finset.range p, l ∘ κ (c ^ r), Ho_of_mem_span (sum_mem fun r _ => Submodule.subset_span (isForm_comp_of_isOpenInvariant l3 (kc _) (Ke_of_Cr cO (kc _)))), by
    rw [Finset.sum_apply, Finset.sum_congr rfl (g := fun _ => l x) fun r _ => show (l ∘ κ (c ^ r)) x = _ from congrArg l (by rw [map_pow]; exact pow_mem (S := stabilizer (MulAut Y.Q) x) xc r)]; simp [l2, hp.out.ne_zero], fun z => by
    have := (Finset.sum_range_succ' (fun r => l (κ (c ^ r) z)) p).symm.trans (Finset.sum_range_succ ..)
    simpa [cp, pow_succ, -map_pow] using this⟩
  have ex := PadicInt.unitCoeff_spec a1
  generalize PadicInt.unitCoeff a1 = ε, (A x).valuation = N at ex
  obtain ⟨U, hU⟩ : ∃ U, U = formLevelSubgroup h N := ⟨_, rfl⟩
  have u : IsOpen (U : Set Y.Q) := hU ▸ isOpen_formLevelSubgroup h cO.1 N
  have xU : x ∈ U := hU ▸ (mem_formLevelSubgroup_iff h).2 ⟨xO, ex ▸ dvd_mul_left _ _⟩
  have ke : IsOpenInvariant (κ c) U := ⟨u, fun z => by rw [hU, mem_formLevelSubgroup_iff, mem_formLevelSubgroup_iff, a2, (Ke_of_Cr cO (kc c)).2]⟩
  obtain ⟨a, ha⟩ := exists_monoidHom_eq_form h
  have uO : U ≤ O := hU ▸ fun _ m => m.1
  obtain ⟨α, cα, hα⟩ := exists_character_div_of_dvd (a.comp (inclusion uO)) ((h.1.comp continuous_subtype_val).congr fun z => ha (inclusion uO z)) a1 fun z => by
    rw [ex, Units.mul_left_dvd]; exact ha _ ▸ ((mem_formLevelSubgroup_iff h).1 (hU ▸ z.2)).2
  replace hα : ∀ z : U, A z = A x * (α z).toAdd := fun z => (ha (inclusion uO z)).trans (hα z)
  have αx : (α ⟨x, xU⟩).toAdd = 1 := mul_left_cancel₀ a1 ((hα _).symm.trans (mul_one _).symm)
  have := profinite_of_isClosed₃ (isClosed_of_isOpen U u)
  obtain ⟨y, y1, y2, -⟩ := dy p Y U α u cα (surjective_of_eq_ofAdd_one cα αx)
  obtain ⟨I, pa⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  obtain ⟨η, y1⟩ := (isPairingDual_iff pa u y.1.2 _).1 y1
  replace y1 := αx.symm.trans (y1 _)
  obtain ⟨w, hw⟩ := exists_hasMultiplier_of_continuous pa (kc c)
  obtain rfl : w = 1 := by
    have := (pa U u).2.2.1 _ _ (hasMultiplier_pow hw p) (ke.pow p) y.1 x
    rw [← map_pow, cp, map_one] at this
    have e : w ^ p = 1 := Units.ext (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one y1.symm) (this.symm.trans (one_mul _).symm))
    exact SO.U.padicInt_unit_eq_one_of_isOfFinOrder_of_toZMod Y.odd (isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.out.pos, e⟩) (by simpa using congrArg (PadicInt.toZMod ·.1) e)
  obtain ⟨D, hD⟩ : ∃ D, D = U.map j ⊔ zpowers c := ⟨_, rfl⟩
  have uo : IsOpen (U.map j : Set B) := isOpenMap_inclusion_hom cj i o _ u
  have uD : U.map j ≤ D := hD ▸ le_sup_left
  have dO := isOpen_mono uD uo
  have := profinite_of_isClosed₃ (isClosed_of_isOpen D dO)
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun z => i (by simp [hκ])
  have kd : ∀ (P : Subgroup (MulAut Y.Q)), κ c ∈ P → (∀ q ∈ U, MulAut.conj q ∈ P) → ∀ e : D, κ e ∈ P := fun P a b e => (sup_le (by rintro _ ⟨q, m, rfl⟩; exact show κ _ ∈ P from kj q ▸ b q m) (zpowers_le.2 a) : U.map j ⊔ zpowers c ≤ P.comap κ) (hD.le e.2)
  have k1 : ∀ e : D, IsOpenInvariant (κ e) U := kd ⟨⟨⟨{k | IsOpenInvariant k U}, IsOpenInvariant.mul⟩, u, fun _ => .rfl⟩, IsOpenInvariant.inv⟩ ke fun q m => ⟨u, fun z => (U.le_normalizer m z).symm⟩
  have k2 : ∀ e : D, HasMultiplier₂ (κ e) 1 := kd ⟨⟨⟨{k | HasMultiplier₂ k 1}, fun a b => by simpa using multiplier_Hm_mul a b⟩, by simpa using hasMultiplier_conj_one (1 : Y.Q)⟩, fun {s} a => ⟨continuous_inv_mulAut_of_t2 a.1, fun l m u v => by simpa [Function.comp_def, om] using (a.2 (l.comp s⁻¹.toMonoidHom) (m.comp s⁻¹.toMonoidHom) (u.comp (continuous_inv_mulAut_of_t2 a.1)) (v.comp (continuous_inv_mulAut_of_t2 a.1))).symm⟩⟩ hw fun q _ => hasMultiplier_conj_one q
  let F := (U.map j).subgroupOf D
  have nF : F.Normal := ⟨by rintro ⟨_, _⟩ ⟨q, m, rfl⟩ e; exact ⟨_, ((k1 e).2 q).2 m, hκ e q⟩⟩
  have fo : IsOpen (F : Set D) := uo.preimage continuous_subtype_val
  have := finiteIndex_of_isOpen_subgroup fo
  let b : D := ⟨c, hD ▸ mem_sup_right (mem_zpowers c)⟩
  have bp : b ^ p = 1 := Subtype.ext cp
  replace tf : ∀ z ∈ F, z ^ p = 1 → z = 1 := fun z m e => Subtype.ext (tf _ (map_le_range j U m) (congrArg Subtype.val e))
  have nb : b ∉ F := fun m => c1 (congrArg Subtype.val (tf b m bp))
  have dec : ∀ e : D, e ∈ F ⊔ zpowers b := fun e => (mem_map_iff_mem D.subtype_injective).1 (by rw [Subgroup.map_sup, map_subgroupOf_eq_of_le uD, MonoidHom.map_zpowers]; exact hD.le e.2)
  have ix : F.index = p := (orderOf_eq_card_of_forall_mem_zpowers (g := (b : D ⧸ F)) (QuotientGroup.mk_surjective.forall.2 fun e => by
    obtain ⟨_, ⟨r, rfl⟩, v, m, rfl⟩ := mem_sup_of_normal_right.1 (sup_comm F _ ▸ dec e)
    exact ⟨r, by simp [m]⟩)).symm.trans (orderOf_eq_prime (congrArg _ bp) (by simpa using nb))
  let ι : U →* D := (j.comp U.subtype).codRestrict D fun z => uD ⟨_, z.2, rfl⟩
  have cι : Continuous ι := (cj.comp continuous_subtype_val).subtype_mk _
  have ιk : ∀ (e : D) (z : U), ι ⟨_, ((k1 e⁻¹).2 z).2 z.2⟩ = e⁻¹ * ι z * e := fun e z => Subtype.ext ((hκ ..).trans (by simp [ι]))
  have xt : ∀ φ : Y.Q → ℤ_[p], IsZeroExtendedHom U φ → φ ∘ κ c = φ → ∃ ψ : D →* Multiplicative ℤ_[p], Continuous ψ ∧ ∀ z, (ψ (ι z)).toAdd = φ z := fun φ a e => by
    replace e := kd ⟨⟨⟨{k | φ ∘ k = φ}, fun {s t} a b => (congrArg (· ∘ t) a).trans b⟩, rfl⟩, fun {s} a => funext fun z => (congrFun a _).symm.trans (by simp)⟩ e fun q => form_comp_conj a
    obtain ⟨ν, b'⟩ := exists_monoidHom_eq_form a
    obtain ⟨μ, m1, m2⟩ := exists_continuous_factor_of_ker_le (B := F) (ι.codRestrict _ fun z => ⟨_, z.2, rfl⟩) (cι.subtype_mk _) (fun z => z.2.elim fun q m => ⟨⟨q, m.1⟩, Subtype.ext (Subtype.ext m.2)⟩) ν ((a.1.comp continuous_subtype_val).congr b')
      fun z m => by rw [show z = 1 from Subtype.ext (i ((congrArg (·.1.1) m).trans (map_one j).symm))]; exact one_mem _
    have := Fintype.ofFinite (D ⧸ F)
    have t : ∀ z, (μ.transfer (ι z)).toAdd = p * φ z := fun z => by
      have w : ∀ e : D, (μ ⟨_, nF.conj_mem' (ι z) ⟨_, z.2, rfl⟩ e⟩).toAdd = φ z := fun s => (congrArg (μ ·) (Subtype.ext (ιk s z).symm)).trans ((m2 ⟨_, ((k1 s⁻¹).2 z).2 z.2⟩).trans ((b' _).symm.trans (congrFun (e s⁻¹) z)))
      rw [SO.U.transfer_toAdd_eq_finsum μ (nF.conj_mem' _ ⟨_, z.2, rfl⟩), finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun q _ => w q.out,
        Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
      exact congrArg (fun a : ℕ => (a : ℤ_[p]) * _) ix
    obtain ⟨ψ, s1, s2⟩ := exists_character_div_of_dvd μ.transfer (continuous_transfer₂ fo m1) (NeZero.ne (p : ℤ_[p])) fun e => by
      obtain ⟨⟨_, _⟩, ⟨q, m, rfl⟩, _, ⟨r, rfl⟩, rfl⟩ := mem_sup_of_normal_left.1 (dec e)
      rw [map_mul, map_zpow, multiplicative_padicInt_eq_one_of_pow hp.out.ne_zero ((map_pow _ b p).symm.trans (by rw [bp, map_one])), one_zpow, mul_one]
      exact ⟨_, t ⟨q, m⟩⟩
    exact ⟨ψ, s1, fun z => mul_left_cancel₀ (NeZero.ne (p : ℤ_[p])) ((s2 _).symm.trans (t z))⟩
  obtain ⟨A', h', a3⟩ := IR.exists_extension_of_continuous_additive₂ u (continuous_toAdd.comp cα) fun u v => congrArg toAdd (map_mul α u v)
  obtain ⟨α', cα', e1⟩ := xt A' h' (funext fun z => (em (z ∈ U)).elim (fun m => (a3 ⟨_, (ke.2 z).2 m⟩).trans (.trans (mul_left_cancel₀ a1 ((hα _).symm.trans ((a2 z).trans (hα ⟨z, m⟩)))) (a3 ⟨z, m⟩).symm))
    fun m => (h'.2.1 _ (mt (ke.2 z).1 m)).trans (h'.2.1 z m).symm)
  replace e1 : ∀ z, α' (ι z) = α z := fun z => (e1 z).trans (a3 z)
  obtain ⟨β, cβ, e2⟩ := xt _ (u_ho pa u xU) (funext fun z => by simpa [xc] using (pa U u).2.2.1 _ _ hw ke x z)
  have fin := d1_fin ix (b := b) (pro_sub pr D) tf
  let : MulAction D {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} :=
    { smul := fun g c => ⟨g * c.1 * g⁻¹, by rw [conj_pow, c.2.1]; simp, QuotientGroup.eq.1 ((QuotientGroup.eq.2 c.2.2).trans (by simp [d1_cm ix (g : D ⧸ F)]))⟩
      one_smul := fun c => Subtype.ext (show 1 * c.1 * 1⁻¹ = _ by simp)
      mul_smul := fun g k c => Subtype.ext (show g * k * c.1 * (g * k)⁻¹ = g * (k * c.1 * k⁻¹) * g⁻¹ by group) }
  have : ContinuousSMul D {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} := ⟨continuous_induced_rng.2 ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst.inv)⟩
  have : CompactSpace {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} := isCompact_iff_compactSpace.1 ((isClosed_eq (continuous_pow p) continuous_const).inter ((isClosed_of_isOpen F fo).preimage (continuous_const_mul _))).isCompact
  have st : ∀ c : {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F}, stabilizer D c = centralizer {c.1} := fun c => Subgroup.ext fun g => Subtype.ext_iff.trans (mul_inv_eq_iff_eq_mul.trans mem_centralizer_singleton_iff.symm)
  simp only [← st] at fin
  have := profinite_of_isClosed₃ (U := α'.ker) (isClosed_singleton.preimage cα')
  have go : IsOpen ((F.subgroupOf α'.ker : Subgroup _) : Set α'.ker) := fo.preimage continuous_subtype_val
  have := profinite_of_isClosed₃ (isClosed_of_isOpen _ go)
  have : FirstCountableTopology D := Topology.IsInducing.subtypeVal.firstCountableTopology
  have zt : ∀ (ψ : D →* Multiplicative ℤ_[p]) s, s ^ p = 1 → ψ s = 1 := fun ψ s e => multiplicative_padicInt_eq_one_of_pow hp.out.ne_zero (by rw [← map_pow, e, map_one])
  obtain ⟨γ, δ, cγ, cδ, H⟩ := tr p D (pro_sub pr D) _ F fo nF ⟨⟨b, bp, by simp⟩⟩ (fun A _ => fin A) α' ((AddMonoidHom.toMultiplicative (PadicInt.toZMod (p := p)).toAddMonoidHom).comp β) (ι ⟨x, xU⟩) cα' (continuous_padicInt_toZMod₂.comp cβ) ((e1 _).trans αx)
    (openCentralizer_h2 cj i o ci ((D.subtype.comp α'.ker.subtype).comp (Subgroup.subtype _)) ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_subtype_val) ((Subtype.val_injective.comp Subtype.val_injective).comp Subtype.val_injective)
      (fun g => map_le_range j U g.2) fun q => by
        obtain ⟨k, k0, -, z, w⟩ := exists_pow_mem_of_index_ne_zero (finiteIndex_of_isOpen_subgroup q).1 (j x)
        exact one_ne_zero (αx.symm.trans ((e1 _).symm.trans (multiplicative_padicInt_eq_one_of_pow k0.ne' ((map_pow ..).symm.trans ((congrArg α' (Subtype.ext w.symm)).trans z.1.2)))))) fun s => by
    have ns : s.1 ∉ F := fun m => nb (inv_mem_iff.1 ((mul_mem_cancel_right m).1 s.2.2))
    obtain ⟨r, r1, r2⟩ := exists_retraction_centralizer fo ix tf s.2.1 ns
    have := profinite_of_isClosed₃ (U := centralizer {s.1} ⊓ F) ((Set.isClosed_centralizer _).inter (isClosed_of_isOpen F fo))
    obtain ⟨v, w⟩ := openCentralizer_h2 cj i o ci (D.subtype.comp (centralizer {s.1} ⊓ F).subtype) (continuous_subtype_val.comp continuous_subtype_val) (Subtype.val_injective.comp Subtype.val_injective) (fun g => map_le_range j U g.2.2)
      (fun q => ns (by
        rw [show s.1 = 1 from Subtype.ext (eq_one_of_isOpen_centralizer cj i n f (isOpen_mono (by rintro _ ⟨z, rfl⟩; exact mem_centralizer_singleton_iff.2 (congrArg Subtype.val (mem_centralizer_singleton_iff.1 z.2.1))) q))]; exact one_mem F))
      (fun g h => PadicInt.toZMod (α' g).toAdd * PadicInt.toZMod (β h).toAdd) ⟨(IsLocallyConstant.iff_continuous _).2 ((continuous_padicInt_toZMod₂.comp (cα'.comp (continuous_subtype_val.comp continuous_fst))).mul
        (continuous_padicInt_toZMod₂.comp (cβ.comp (continuous_subtype_val.comp continuous_snd)))), fun _ _ _ => by simp; ring⟩
    have q : ∀ (ψ : D →* Multiplicative ℤ_[p]) g, ψ (r g) = ψ g := fun ψ g => (r2 g).elim fun k e => by rw [e, map_mul, map_pow, zt ψ _ s.2.1, one_pow, mul_one]
    rw [st]
    refine ⟨fun g => if m : g ∈ centralizer {s.1} then v (r ⟨g, m⟩) else 0, by simpa [Function.comp_def] using (isCoboundaryOn_top_iff.1 w).1.comp_continuous r1, fun g a k b => ?_⟩
    have := (isCoboundaryOn_top_iff.1 w).2 (r ⟨g, a⟩) (r ⟨k, b⟩)
    rw [q, q, ← map_mul r] at this
    simp only [dif_pos a, dif_pos b, dif_pos (mul_mem a b)]; exact this
  let ρ : α.ker →* F.subgroupOf α'.ker := ((ι.comp α.ker.subtype).codRestrict _ fun z => (e1 _).trans z.2).codRestrict _ fun z => ⟨_, z.1.2, rfl⟩
  have cρ : Continuous ρ := ((cι.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have iv : ∀ (e : D) (χ : F.subgroupOf α'.ker →* Multiplicative (ZMod p)) y', Continuous χ → y'.1.1 = e⁻¹ * ι y * e → χ y' = χ (ρ y) := fun e χ y' a b => by
    have s : ∀ z z' : U, z'.1 = κ e⁻¹.1 z → α z' = α z := fun z z' w => by rw [← e1, ← e1, show z' = ⟨_, ((k1 e⁻¹).2 z).2 z.2⟩ from Subtype.ext w, ιk]; simp
    exact (congrArg χ (Subtype.ext (Subtype.ext (b.trans (ιk e _).symm)))).trans (y2 _ (χ.comp ρ) ⟨_, (s _ _ rfl).trans y.2⟩ (k2 e⁻¹) (k1 e⁻¹).2 s (a.comp cρ) rfl)
  let y' : α'.ker := ⟨_, α'.normal_ker.conj_mem' _ (ρ y).1.2 (ι ⟨x, xU⟩)⟩
  have H' := H (ρ y) y' rfl
  rw [show γ y' = γ (ρ y) from iv _ (γ.comp (Subgroup.subtype _)) ⟨y', nF.conj_mem' _ (ρ y).2 _⟩ (cγ.comp continuous_subtype_val) rfl, div_self', one_mul] at H'
  have := Fintype.ofFinite (α'.ker ⧸ F.subgroupOf α'.ker)
  have r1 : F.relIndex α'.ker ≠ 1 := fun e => nb (relIndex_eq_one.1 e (zt α' b bp))
  have r2 : F.relIndex α'.ker ∣ p := (relIndex_dvd_index_of_normal F α'.ker).trans ix.dvd
  have w : ∀ e : α'.ker, (δ ⟨e⁻¹ * ρ y * e, nF.conj_mem' _ (ρ y).2 e.1⟩).toAdd = (δ (ρ y)).toAdd := fun e => iv e.1 δ _ cδ rfl
  have := (congrArg PadicInt.toZMod (e2 y)).symm.trans ((congrArg toAdd H').trans ((SO.U.transfer_toAdd_eq_finsum δ fun e => nF.conj_mem' _ (ρ y).2 e.1).trans (finsum_congr fun q => w q.out)))
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
    show Nat.card (α'.ker ⧸ F.subgroupOf α'.ker) = p from ((Nat.dvd_prime hp.out).1 r2).resolve_left r1, (pa U u).2.1] at this
  simpa [show PadicInt.toZMod (I U y.1 x) = 0 by simpa using this] using congrArg PadicInt.toZMod y1
end ProPGrothendieck.SO.D
