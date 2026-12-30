import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part28

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open Module Filter Topology Function ProPGrothendieck.CurveTowers
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel st_le center_eq_bot_and_topologically_fg st_lq)
variable {p : ℕ} [Fact p.Prime]
theorem motivic_of_equivariant_linearEquiv {Ω : Type} [Field Ω] {Γ Γ' H H' : Type} [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ']
    [AddCommGroup H] [Module ℂ_[p] H] [AddCommGroup H'] [Module ℂ_[p] H'] {π : Γ → Ω → Ω} {η : Γ →* End ℂ_[p] H} {π' : Γ' → Ω → Ω} {η' : Γ' →* End ℂ_[p] H'} {Z : Subfield ℂ_[p]}
    (φ : Γ' →* Γ) (hφ : Continuous φ) (Φ : H' ≃ₗ[ℂ_[p]] H) (hπ : ∀ e, π' e = π (φ e)) (hη : ∀ e l, Φ (η' e l) = η (φ e) (Φ l)) (h : AbsoluteGenusZero.IsCutOutOfCurves π η Z) : AbsoluteGenusZero.IsCutOutOfCurves π' η' Z := by
  obtain ⟨Ω', _, _, _, t, C, ε, B, σ, a, ρ, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨Ω', _, _, inferInstance, t, C, ε, (· ∘ₗ Φ.toLinearMap) '' B, σ.comp φ, fun e => a (φ e), fun e => ρ (φ e),
    fun i => ⟨(h1 i).1, fun z m => ⟨((h1 i).2 z m).1.preimage hφ, fun e e' => by have := ((h1 i).2 z m).2 (φ e) (φ e'); rwa [← map_mul] at this⟩⟩,
    fun e => ⟨hπ e ▸ (h2 _).1, (h2 _).2.1, ?_⟩, h3, h4, h5, h6.trans ?_⟩
  · rintro _ ⟨T, m, rfl⟩
    refine LinearMap.ext fun l => ?_
    have := LinearMap.congr_fun ((h2 (φ e)).2.2 T m) (Φ l)
    simpa [hη] using this
  · rw [iSup_image]
    exact biSup_congr fun T _ => (LinearEquiv.range_comp Φ T).symm
variable {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [Group E]
theorem inv_mulAut_mem_of_finiteIndex (O : Subgroup P) [O.FiniteIndex] (k : MulAut P) (h : ∀ y ∈ O, k y ∈ O) : ∀ y ∈ O, k⁻¹ y ∈ O := fun y m => by
  have e : O = O.comap k.toMonoidHom := by_contra fun n => (Subgroup.index_strictAnti (lt_of_le_of_ne (show O ≤ O.comap k.toMonoidHom from h) n)).ne (O.index_comap_of_surjective k.surjective)
  exact e.ge (show k (k⁻¹ y) ∈ O by simpa using m)
variable [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
theorem exists_character_data₂ {j : P →* E} (ji : Injective j) (k : E →* MulAut P) (kc : ∀ e, Continuous (k e)) (ke : ∀ e y, j (k e y) = e * j y * e⁻¹) (O : OpenSubgroup P) (ψ : O →* ℂ_[p]) :
    ∃ (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* End ℂ_[p] H),
    (∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹ ∧ ψ y = ψ x) ∧ (∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅ ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) ∧
    ∀ (e : Γ) (l : H) (x y : ψ.ker), j y.1 = e.1 * j x.1 * e.1⁻¹ → (η e l).1 y = l.1 x := by
  have : Finite (P ⧸ O.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ O.isOpen
  have : O.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let Γ : Subgroup E :=
    { carrier := {e | ∀ x : O, ∃ h : k e x ∈ O, ψ ⟨_, h⟩ = ψ x}
      mul_mem' := fun {a b} u v x => by
        obtain ⟨h, k⟩ := v x
        obtain ⟨h', k'⟩ := u ⟨_, h⟩
        simp only [map_mul]
        exact ⟨h', k'.trans k⟩
      one_mem' := fun x => ⟨by simp, by simp⟩
      inv_mem' := fun {a} u x => by
        have h : k a⁻¹ x ∈ O := map_inv k a ▸ inv_mulAut_mem_of_finiteIndex O.toSubgroup (k a) (fun y m => (u ⟨y, m⟩).1) x x.2
        exact ⟨h, (u ⟨_, h⟩).2.symm.trans (congrArg ψ (Subtype.ext (by simp)))⟩ }
  let b : Γ → O → O := fun e x => ⟨k e.1 x.1, (e.2 x).1⟩
  let c : Γ → ψ.ker → ψ.ker := fun e x => ⟨b e x, (e.2 x).2.trans x.2⟩
  let H : Submodule ℂ_[p] (ψ.ker → ℂ_[p]) :=
    { carrier := {l | l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅ ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x}
      add_mem' := fun u v => ⟨⟨u.1.1.add v.1.1, fun x y => by simp only [Pi.add_apply, u.1.2.1, v.1.2.1]; ring, by simp⟩, fun d x => by simp only [Pi.add_apply, u.2 d, v.2 d, mul_add]⟩
      zero_mem' := ⟨⟨continuous_const, by simp, by simp⟩, fun d x => by simp⟩
      smul_mem' := fun t l u => ⟨⟨u.1.1.const_smul t, fun x y => by simp only [Pi.smul_apply, u.1.2.1, smul_add], by simp⟩, fun d x => by simp only [Pi.smul_apply, u.2 d, smul_eq_mul, mul_left_comm]⟩ }
  have hc : ∀ e, ∀ l ∈ H, LinearMap.funLeft ℂ_[p] ℂ_[p] (c e) l ∈ H := fun e l ⟨m, w⟩ =>
    ⟨⟨m.1.comp (Continuous.subtype_mk (Continuous.subtype_mk ((kc e.1).comp (continuous_subtype_val.comp continuous_subtype_val)) _) _), fun x y => by
      show l (c e (x * y)) = l (c e x) + l (c e y)
      rw [← m.2.1]; exact congrArg l (Subtype.ext (Subtype.ext (map_mul _ _ _))), by simp⟩, fun d x => by
      show l (c e (MulAut.conjNormal d x)) = ψ d * l (c e x)
      rw [← (e.2 d).2, ← w]
      exact congrArg l (Subtype.ext (Subtype.ext (by simp [c, b])))⟩
  let η : Γ →* End ℂ_[p] H :=
    { toFun := fun e => (LinearMap.funLeft _ _ (c e⁻¹)).restrict (hc e⁻¹)
      map_one' := LinearMap.ext fun l => Subtype.ext (funext fun x => congrArg l.1 (Subtype.ext (Subtype.ext (by simp [c, b]))))
      map_mul' := fun a b' => LinearMap.ext fun l => Subtype.ext (funext fun x => congrArg l.1 (Subtype.ext (Subtype.ext (by simp [c, b, map_mul])))) }
  refine ⟨Γ, H, η, fun e => ⟨fun h x => ⟨⟨_, (h x).1⟩, ke e x, (h x).2⟩, fun h x => ?_⟩, fun _ => Iff.rfl, fun e l x y q => ?_⟩
  · obtain ⟨⟨y, m⟩, q, w⟩ := h x
    obtain rfl : y = k e x := ji (q.trans (ke e x).symm)
    exact ⟨m, w⟩
  · show l.1 (c e⁻¹ y) = l.1 x
    refine congrArg l.1 (Subtype.ext (Subtype.ext (ji ?_)))
    show j (k (e.1)⁻¹ y.1.1) = _
    rw [ke, show j y.1.1 = _ from q]
    group
set_option maxHeartbeats 800000 in
theorem mt_of_layer [TopologicalSpace E] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)} (ji : Injective j) (k : E →* MulAut P) (kc : ∀ e, Continuous (k e)) (ke : ∀ e y, j (k e y) = e * j y * e⁻¹)
    {K' : Type} [Field K'] [Algebra K' κ] {O : Subgroup P} (hO : IsOpen (O : Set P)) {R : Subgroup E} {j' : O →* R} {π' : R →* (κ ≃ₐ[K'] κ)} (hj : ∀ x, (j' x).1 = j x) (hπ : ∀ e y, π' e y = π e y)
    (mt : IsMotivicExtension p j π) : IsMotivicExtension p j' π' := by
  intro O' ψ' Γ' H' η' lc pw hΓ' hH' hη' h0 top
  let Q : OpenSubgroup P := ⟨O'.toSubgroup.map O.subtype, hO.isOpenEmbedding_subtypeVal.isOpenMap _ O'.isOpen⟩
  have QO : ∀ x : Q, ∃ m : x.1 ∈ O, ⟨_, m⟩ ∈ O' := by rintro ⟨_, u, a, rfl⟩; exact ⟨u.2, a⟩
  let f : Q →* O' := { toFun := fun x => ⟨⟨x.1, (QO x).1⟩, (QO x).2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have fc : Continuous f := (continuous_subtype_val.subtype_mk _).subtype_mk _
  let g : O' → Q := fun y => ⟨y.1.1, y.1, y.2, rfl⟩
  have gc : Continuous g := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have fs : Surjective f := fun y => ⟨g y, rfl⟩
  let ψ := ψ'.comp f
  let f₀ : ψ.ker → ψ'.ker := fun x => ⟨f x, x.2⟩
  let g₀ : ψ'.ker → ψ.ker := fun x => ⟨g x, x.2⟩
  have fd : ∀ d x, f₀ (MulAut.conjNormal d x) = MulAut.conjNormal (f d) (f₀ x) := fun d x => Subtype.ext (show f (d * x * d⁻¹) = f d * f x * (f d)⁻¹ by rw [map_mul, map_mul, map_inv])
  have fm : ∀ x y, f₀ (x * y) = f₀ x * f₀ y := fun x y => Subtype.ext (map_mul f x.1 y.1)
  have fg : ∀ x, f₀ (g₀ x) = x := fun _ => rfl
  have gf : ∀ x, g₀ (f₀ x) = x := fun _ => rfl
  have fs₀ : Surjective f₀ := fun y => ⟨_, fg y⟩
  have fc₀ : Continuous f₀ := (fc.comp continuous_subtype_val).subtype_mk _
  have gc₀ : Continuous g₀ := (gc.comp continuous_subtype_val).subtype_mk _
  clear_value g₀
  obtain ⟨Γ, H, η, hΓ, hH, hη⟩ := exists_character_data₂ ji k kc ke Q ψ
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : H' ≃ₗ[ℂ_[p]] H, ∀ l x, (Φ l).1 x = l.1 (f₀ x) := by
    have a : ∀ l ∈ H', LinearMap.funLeft ℂ_[p] ℂ_[p] f₀ l ∈ H := fun l u => by
      obtain ⟨u, v⟩ := (hH' l).1 u
      exact (hH _).2 ⟨⟨u.1.comp fc₀, fun x y => (congrArg l (fm x y)).trans (u.2.1 _ _), fun _ m => m.elim⟩, fun d x => (congrArg l (fd d x)).trans (v _ _)⟩
    refine ⟨.ofBijective ((LinearMap.funLeft _ _ f₀).restrict a) ⟨fun l l' e => Subtype.ext (fs₀.injective_comp_right (congrArg (·.1) e)), fun l => ?_⟩, fun l x => rfl⟩
    obtain ⟨u, v⟩ := (hH _).1 l.2
    refine ⟨⟨l.1 ∘ g₀, (hH' _).2 ⟨⟨u.1.comp gc₀, fs₀.forall₂.2 fun x y => ?_, fun _ m => m.elim⟩, fs.forall.2 fun d => fs₀.forall.2 fun x => ?_⟩⟩, Subtype.ext (funext fun x => congrArg l.1 (gf x))⟩
    · rw [← fm, comp_apply, comp_apply, comp_apply, gf, gf, gf, u.2.1]
    · rw [← fd, comp_apply, comp_apply, gf, gf, v]; rfl
  have K0 : ∀ (e : R) (x y : O), j' y = e * j' x * e⁻¹ ↔ j y = e * j x * e.1⁻¹ := fun e x y => by
    rw [Subtype.ext_iff, ← hj, ← hj]; rfl
  have K1 : ∀ e : Γ', e.1.1 ∈ Γ := fun e => (hΓ _).2 fun x => by
    obtain ⟨y, b, c⟩ := (hΓ' _).1 e.2 (f x)
    exact ⟨g y, (K0 _ _ _).1 b, c⟩
  let φ : Γ' →* Γ := (R.subtype.comp Γ'.subtype).codRestrict Γ K1
  have he : ∀ e l, Φ (η' e l) = η (φ e) (Φ l) := fun e l => Subtype.ext (funext fun y => by
    obtain ⟨x, c, d⟩ := (hΓ _).1 (inv_mem (K1 e)) y
    have c' : j y.1 = e.1.1 * j x * e.1.1⁻¹ := by rw [c]; group
    rw [hΦ, hη (φ e) (Φ l) ⟨x, d.trans y.2⟩ y c', hΦ]
    exact hη' _ l _ _ ((K0 _ _ _).2 c'))
  have hn : H ≠ ⊥ := by
    have := Submodule.nontrivial_iff_ne_bot.2 h0
    exact Submodule.nontrivial_iff_ne_bot.1 Φ.injective.nontrivial
  have ht : Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ := by
    have := congrArg (Subalgebra.map (Φ.conjAlgEquiv ℂ_[p]).toAlgHom) top
    rw [AlgHom.map_adjoin, Algebra.map_top, (AlgHom.range_eq_top _).2 (Φ.conjAlgEquiv ℂ_[p]).surjective] at this
    refine eq_top_iff.2 (this.ge.trans (Algebra.adjoin_mono ?_))
    rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
    refine ⟨φ e, LinearMap.ext fun l => ?_⟩
    obtain ⟨l, rfl⟩ := Φ.surjective l
    rw [← he e]
    show _ = Φ (η' _ (Φ.symm (Φ l)))
    rw [Φ.symm_apply_apply]
  rw [← fs.range_comp ψ']
  exact motivic_of_equivariant_linearEquiv φ ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) Φ (fun e => funext (hπ e.1)) he
    (mt Q ψ Γ H η (lc.comp_continuous fc) (pw.imp fun n e => MonoidHom.ext fun x => DFunLike.congr_fun e (f x)) hΓ hH hη hn ht)
variable [TotallyDisconnectedSpace P]
theorem exists_openNormal_centre_le (zc : Subgroup.center P = ⊥) {O : Subgroup P} (o : IsOpen (O : Set P)) : ∃ N : OpenNormalSubgroup P, ∀ x, (∀ y, y⁻¹ * (x * y * x⁻¹) ∈ N) → x ∈ O := by
  have : Nonempty (OpenNormalSubgroup P) := ⟨⟨⊤, Subgroup.normal_top⟩⟩
  obtain ⟨N, hN⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed (o.isClosed_compl.isCompact) (fun N : OpenNormalSubgroup P => {x | ∀ y, y⁻¹ * (x * y * x⁻¹) ∈ N}) (fun N => by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun y => N.toOpenSubgroup.isClosed.preimage (by fun_prop)) (Set.eq_empty_of_forall_notMem fun x ⟨a, b⟩ => a (by
      have : x ∈ Subgroup.center P := Subgroup.mem_center_iff.2 fun y => by
        by_contra n
        obtain ⟨N, s⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := y⁻¹ * (x * y * x⁻¹))) (fun e => n (by
          rw [Set.mem_singleton_iff, eq_inv_mul_iff_mul_eq, mul_one, eq_mul_inv_iff_mul_eq] at e; exact e))
        exact s (Set.mem_iInter.1 b N y) rfl
      exact (Subgroup.mem_bot.1 (zc.le this)).symm ▸ one_mem O)) (fun N N' => ⟨N ⊓ N', fun x m y => (m y).1, fun x m y => (m y).2⟩)
  exact ⟨N, fun x m => by_contra fun n => (hN.le ⟨n, m⟩ :)⟩
theorem mem_proPKernel_of_commutator_mem (hp : p ≠ 2) {g : ℕ} (sq : ∀ (O : OpenSubgroup P) l, l.Prime → ∃ a b : Fin (O.toSubgroup.index * (g - 1) + 1) → O.toSubgroup, IsProPSurfaceGroup l a b) (U : OpenSubgroup P) [U.toSubgroup.Normal] :
    (ProPQuotientKernel p U.toSubgroup).Normal ∧ ∀ d, (∀ u ∈ U, d * u * d⁻¹ * u⁻¹ ∈ ProPQuotientKernel p U.toSubgroup) → d ∈ ProPQuotientKernel p U.toSubgroup := by
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  obtain ⟨a, b, sf⟩ := sq U p Fact.out
  have g2 : 2 ≤ g := by
    have := sf.1
    by_contra c
    rw [show g - 1 = 0 by omega] at this
    omega
  obtain ⟨Y, r, yg, rc, rs, rk, -, ac⟩ := proPQuotientCocyclesPass_holds p U.toSubgroup _ a b hp sf
  have ce := center_eq_bot_and_topologically_fg Y
  have kn : r.ker.map U.toSubgroup.subtype = ProPQuotientKernel p U.toSubgroup := by rw [ProPQuotientKernel, st_lq, rk]; rfl
  obtain ⟨κ, -, kr⟩ := ac P MulAut.conjNormal (Continuous.subtype_mk (show Continuous fun z : P × U.toSubgroup => z.1 * z.2.1 * z.1⁻¹ by fun_prop) _)
  refine ⟨kn ▸ ⟨by rintro _ ⟨y, m, rfl⟩ d; exact ⟨MulAut.conjNormal d y, (kr d y).trans (by rw [show r y = 1 from m, map_one]), rfl⟩⟩, fun d h => ?_⟩
  have ci : Function.Injective (MulAut.conj : Y.Q →* _) := (injective_iff_map_eq_one _).2 fun x o => ce.1.le (Subgroup.mem_center_iff.2 fun g =>
    (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun o g)).symm)
  have ku : ∀ u : U.toSubgroup, κ u = MulAut.conj (r u) := fun u => MulEquiv.ext (rs.forall.2 fun y => by
    rw [← kr, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]
    rfl)
  have kd : κ d = 1 := MulEquiv.ext (rs.forall.2 fun y => by
    obtain ⟨z, m, e⟩ := kn.ge (h y y.2)
    rw [← kr, MulAut.one_apply, show MulAut.conjNormal d y = z * y from Subtype.ext (mul_inv_eq_iff_eq_mul.1 e.symm), map_mul, show r z = 1 from m, one_mul])
  have le : U.toSubgroup ≤ MulAut.conj.range.comap κ := fun u m => ⟨_, (ku ⟨u, m⟩).symm⟩
  let W : OpenSubgroup P := ⟨MulAut.conj.range.comap κ, Subgroup.isOpen_mono le U.isOpen⟩
  choose f hf using fun w : W.toSubgroup => (w.2 : ∃ q, MulAut.conj q = κ w)
  let ρ : W.toSubgroup →* Y.Q := .mk' f fun x y => ci (by rw [map_mul, hf, hf, hf, ← map_mul]; rfl)
  have ρu : ρ ∘ Subgroup.inclusion le = r := funext fun u => ci ((hf _).trans (ku u))
  have ρc : Continuous ρ := continuous_of_continuousAt_one ρ
    (((Topology.IsOpenEmbedding.inclusion le (U.isOpen.preimage continuous_subtype_val)).continuousAt_iff (g := ρ) (x := (1 : U.toSubgroup))).1 (by
      show ContinuousAt (ρ ∘ Subgroup.inclusion le) 1
      rw [ρu]
      exact rc.continuousAt))
  obtain ⟨a', b', sf'⟩ := sq W p Fact.out
  have k := st_le sf' Y.sf ρ ρc (Function.Surjective.of_comp (ρu ▸ rs))
  rw [yg, Nat.add_le_add_iff_right, Nat.mul_le_mul_right_iff (by omega)] at k
  have : Finite (P ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have du : d ∈ U.toSubgroup := by
    by_contra c
    exact (Subgroup.index_strictAnti (lt_of_le_of_ne le fun e => c (e.ge ⟨1, by rw [kd, map_one]⟩))).not_ge k
  exact kn.le ⟨⟨d, du⟩, ci (by rw [← ku, map_one]; exact kd), rfl⟩
omit [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] [Fact p.Prime] in
theorem coe_mem_kn {O : Subgroup P} {x : O} (m : x ∈ ProPQuotientKernel p ⊤) : x.1 ∈ ProPQuotientKernel p O := by
  obtain ⟨y, a, rfl⟩ := m
  exact ⟨y.1, Subgroup.mem_sInf.2 fun U ⟨o, n, e, he⟩ => Subgroup.mem_sInf.1 a (U.comap (Subgroup.subtype ⊤))
    ⟨o.preimage continuous_subtype_val, inferInstance, e, (U.index_comap_of_surjective fun z => ⟨⟨z, trivial⟩, rfl⟩).trans he⟩, rfl⟩
theorem inv_mul_mem_of_commutator_criterion {G Q : Type} [Group G] [Group Q] (A B : G →* Q) (N O : Subgroup Q) [N.Normal] (H : Subgroup G) [hH : H.Normal] (ab : ∀ u ∈ H, (A u)⁻¹ * B u ∈ N) (hs : ∀ o ∈ O, ∃ u ∈ H, B u = o)
    (st : ∀ d, (∀ u ∈ O, d * u * d⁻¹ * u⁻¹ ∈ N) → d ∈ N) (u : G) : (A u)⁻¹ * B u ∈ N := st _ fun o m => by
  obtain ⟨w, a, rfl⟩ := hs o m
  have e1 : QuotientGroup.mk' N (A w) = QuotientGroup.mk' N (B w) := QuotientGroup.eq.2 (ab w a)
  have e2 : QuotientGroup.mk' N (A _) = QuotientGroup.mk' N (B _) := QuotientGroup.eq.2 (ab _ (hH.conj_mem w a u))
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply]
  simp only [map_mul, map_inv] at e2 ⊢
  rw [show ∀ a b c : Q ⧸ N, a⁻¹ * b * c * (a⁻¹ * b)⁻¹ * c⁻¹ = a⁻¹ * (b * c * b⁻¹) * a * c⁻¹ from fun _ _ _ => by group, ← e2, e1]
  group
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
