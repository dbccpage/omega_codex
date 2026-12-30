import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LocalFactors.NewformsComparison

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Newforms2
namespace NewformLocalConstants
open GeneralLinearForms.Main.Top GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SymmetricFunctions GeneralLinearForms.WhittakerRays GeneralLinearForms.MainStatements₂.Level GeneralLinearForms.Proofs₂
open GeneralLinearForms.ConverseTheoremPreliminaries (Same)
open GeneralLinearForms.Local (lr)
open GeneralLinearForms.LanglandsGroupStatements (FunctorialLifts₂.sat)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem same_symm {f g : RamanujanSelberg.Form K} (a : Same f g) : Same g f := a.mono fun _ ⟨x, h⟩ => ⟨x, h.symm⟩
theorem same_trans {f g h : RamanujanSelberg.Form K} (a : Same f g) (b : Same g h) : Same f h :=
  (a.and b).mono fun v ⟨⟨x, p⟩, _, r⟩ => ⟨x, p.1, satake_uniqueness K g v _ _ r.1 p.2 ▸ r.2⟩
theorem same_of (π : CuspidalRep K) {φ} (a : φ ∈ π.vectors) (e : IsEigen φ) : Same π.form (π.toForm ⟨φ, a⟩) := (Form.same π (π.toForm ⟨φ, a⟩) e).2 (congrArg _ (Form.vecs_eq π a).symm)
theorem cl_of (π : CuspidalRep K) {φ} (a : φ ∈ π.vectors) (e : IsEigen φ) (ψ) : ψ ∈ π.forms ↔ InCuspidalClass (π.toForm ⟨φ, a⟩) ψ := (Form.cl π ψ).trans
  ⟨fun ⟨c, s, l⟩ => ⟨c, same_trans (same_symm (same_of π a e)) s, l⟩, fun ⟨c, s, l⟩ => ⟨c, same_trans (same_of π a e) s, l⟩⟩

variable [AdeleTopologyProperties K]
theorem solves (π : CuspidalRep K) {v β w} (E : Equation π v β (π.conductor v) w) : β = π.roots v ∧ w = π.rootNumber v ∧
    ∀ (c : π.Component v) a' w', IsEpsilon (π.roots v) a' w' c.coefficients ↔ a' = π.conductor v ∧ w' = π.rootNumber v := by
  have F := Factor.core (s_form K)
  have E : Newforms.Equation v π.form β (π.conductor v) w := (equation_iff π (Form.cl π) v _ _ _).1 E
  obtain ⟨d, hd, -⟩ := EpsilonFactors₂.Loc.dif (K := K)
  obtain ⟨e, -, he⟩ := EpsilonFactors₂.Loc.sgn v (Form.eigen π)
  obtain rfl := (gam E (Form.eigen π) he hd).1
  have eps (c : π.Component v) (a' w') : IsEpsilon (π.roots v) a' w' c.coefficients ↔ a' = π.conductor v ∧ w' = w := by
    rw [(F.same v _ _ _).2, (F.comp π v c).2, F.roots, ← Prod.mk.injEq]
    exact GodementJacquetLocalFactors.epsilon_free (F.comp π v c).1 E a' w'
  obtain rfl : π.rootNumber v = w := ((eps (F.ne π v).some _ _).1 (Classical.epsilon_spec
    (p := fun w => ∀ c : π.Component v, IsEpsilon (π.roots v) (π.conductor v) w c.coefficients) ⟨_, fun c => (eps c _ _).2 ⟨rfl, rfl⟩⟩ _)).2
  exact ⟨by rw [F.roots], rfl, eps⟩

section
variable (V : Set (G K (m + 1) → ℂ)) (ne : V.Nonempty) (gen : ∀ φ ∈ V, generated φ = V)
abbrev mk : CuspidalRep K := ⟨m + 1, m.succ_pos, V, ne, gen⟩
variable {V ne gen}
abbrev eig {φ} (a : φ ∈ (mk V ne gen).forms) : Newforms.CuspEigenformOfRank K m := ⟨φ, ((mk V ne gen).toForm ⟨φ, a.1⟩).cusp, a.2.1⟩
omit [AdeleTopologyProperties K] in
theorem cl_eig {φ} (a : φ ∈ (mk V ne gen).forms) (ψ) : ψ ∈ (mk V ne gen).forms ↔ InCuspidalClass (eig a).f ψ := cl_of (mk V ne gen) a.1 a.2.1 ψ
omit [AdeleTopologyProperties K] in
theorem stable_iff {φ} (a : φ ∈ (mk V ne gen).forms) (v U) : StableAt (mk V ne gen) v U ↔ (eig a).Stable v U :=
  forall₂_congr fun ψ _ => and_congr_left' (or_congr_right (cl_eig a ψ))

theorem full {φ} (a : φ ∈ (mk V ne gen).forms) : ∃ 𝔠 : Pl K →₀ ℕ, (mk V ne gen).conductor = 𝔠 ∧ Newforms.Full (eig a) 𝔠 (mk V ne gen).roots (mk V ne gen).rootNumber := by
  set π := mk V ne gen
  have cl := cl_eig a
  obtain ⟨𝔠, β, w, full⟩ := Newforms.noPremise K m (eig a)
  obtain ⟨U, bot, st, hU⟩ := full.space
  have mU (φ) : φ ∈ π.forms ↔ φ ∈ U ∧ φ ≠ 0 := (cl φ).trans
    ⟨fun h => ⟨(hU φ).2 (.inr h), h.1.ne⟩, fun h => ((hU φ).1 h.1).resolve_left h.2⟩
  have c (v) : π.conductor v = 𝔠 v := by
    have : {l | ∃ φ ∈ π.forms, HasLevel v l φ} = Set.Ici (𝔠 v) := Set.ext fun l =>
      (exists_congr fun φ => (and_congr (mU φ) (hasLevel_iff v l φ)).trans and_assoc).trans ((full.place v).least U (st v) bot l)
    rw [CuspidalRep.conductor, this, csInf_Ici]
  have s (v) := solves π (v := v) ((equation_iff π cl v _ _ _).2 (((full.place v).equation _ _ _).2 ⟨rfl, congrArg _ (c v), rfl⟩))
  obtain rfl : β = π.roots := funext fun v => (s v).1
  obtain rfl : w = π.rootNumber := funext fun v => (s v).2.1
  exact ⟨𝔠, funext c, full⟩

omit [AdeleTopologyProperties K] in
theorem above_iff {𝔠 : Pl K →₀ ℕ} (c : (mk V ne gen).conductor = 𝔠) (j φ) : Above (mk V ne gen) j φ ↔ Newforms.Level (𝔠 + j) φ :=
  forall_congr' fun v => by rw [c]; exact hasLevel_iff v _ φ
omit [AdeleTopologyProperties K] in
theorem above_zero {𝔠 : Pl K →₀ ℕ} (c : (mk V ne gen).conductor = 𝔠) (φ) : Above (mk V ne gen) 0 φ ↔ Newforms.Level 𝔠 φ := by rw [above_iff c, add_zero]

theorem bound (v l φ) (a : φ ∈ V) (e : IsEigen φ) (h : HasLevel v l φ) : (mk V ne gen).conductor v ≤ l := by
  obtain ⟨ϖ, hϖ⟩ := WhittakerRayIdentity.exUnif v
  have fx := (hasLevel_iff v l φ).1 h ϖ hϖ
  obtain ⟨Φ, hΦ, rel, -⟩ := s_RecurrencesAndSeparation_St_lvl K v ((mk V ne gen).toForm ⟨φ, a⟩) e (Subgroup.isOpen_of_mem_nhds
    ⟨⟨⟨{x | ∀ g, φ (g * finitePlaceEmbedding v x) = φ g}, fun x y g => by rw [map_mul, ← mul_assoc, y, x]⟩, fun g => by simp⟩, fun {x} h g => by rw [← h, map_inv, inv_mul_cancel_right]⟩
    (mem_of_superset (BigCellSupportInduction.kl_nhd (adelic_analysis_basis_statement K) _ (pow_ne_zero l ϖ.ne_zero)) fun x hx => fx x hx.1 (LocalLevelBoundSimpleVector.row_of hx)))
  refine Nat.sInf_le ⟨Φ, (cl_of (mk V ne gen) a e Φ).2 hΦ, fun x hx hr g => ?_⟩
  have ac : ∀ (F : G K (m + 1) → ℂ) g, act (.single (finitePlaceEmbedding v x) 1 - .single 1 1) F g = F (g * finitePlaceEmbedding v x) - F g := fun F g => by
    rw [act, Finsupp.sum_sub_index (fun _ _ _ => by ring), Finsupp.sum_single_index (by ring), Finsupp.sum_single_index (by ring), one_mul, one_mul, mul_one]
  rw [← sub_eq_zero, ← ac]
  refine congrFun (rel _ (fun y hy => ?_) (_root_.funext fun g => (ac φ g).trans (sub_eq_zero.2 (h x hx hr g)))) g
  obtain h | h := Finset.mem_union.1 (Finsupp.support_sub hy) <;> rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
  exacts [RecurrencesAndSeparation_Lib_co.on_jFin (adelicAnalysis_aux_three_holds K _) v x, LocalLevelBoundSimpleVector.on_one _]

theorem newform : ∃ φ ∈ (mk V ne gen).forms, Above (mk V ne gen) 0 φ := by
  have a := mem (s_form K) (mk V ne gen)
  obtain ⟨𝔠, c, full⟩ := full a
  obtain ⟨U, bot, st, hU⟩ := full.space
  obtain ⟨φ, hφ, h0, lv⟩ := (full.least U st bot 𝔠).2 le_rfl
  exact ⟨φ, (cl_eig a φ).2 (((hU φ).1 hφ).resolve_left h0), (above_zero c φ).2 lv⟩

theorem place (v) : AtPlace (mk V ne gen) v := by
  set π := mk V ne gen
  have a := mem (s_form K) π
  have cl := cl_eig a
  obtain ⟨𝔠, c, full⟩ := full a
  have P := full.place v
  have lv (l φ) := hasLevel_iff (m := m) v l φ
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  have rD := Factor.radius_eq hD v
  rw [← congrFun c v] at P
  refine ⟨fun φ h => ?_, fun β a w => (equation_iff π cl v _ _ _).trans (P.equation _ _ _), fun U s b l => ?_, fun l φ => bound v l φ, fun U ϖ j s u => ?_, fun φ h l => ?_,
    fun ϖ x φ h l u r => ?_, fun φ h l => ?_, fun ϖ δ B φ h l u r b => P.gauss φ ϖ δ D B ((cl φ).1 h) ((lv _ _).1 l) u hD (r.trans rD) b, fun α d φ h e i l z U r => ?_,
    fun x r two φ h e fx U => ?_⟩
  · obtain ⟨W, le, σ, k⟩ := (GodementJacquetLocalFactors.free K).1.ex π.form v _ ((Form.cl π φ).1 h)
    refine ⟨{ V := W, σ := σ, irreducible := k.irr, i := W.subtype, comm := k.comm, mem := fun x y => (Form.cl π _).2 (k.cl x y) }, ?_⟩
    rw [translates_eq]
    exact W.range_subtype.trans_le le
  · exact (exists_congr fun φ => and_congr_right' (and_congr_right' (lv l φ))).trans (P.least U ((stable_iff a v U).1 s) b l)
  · have := P.old U ϖ j ((stable_iff a v U).1 s) u
    simp only [← lv, ← raising_eq] at this
    exact this
  · simp only [translates_eq]
    exact (P.dimension φ ((cl φ).1 h) ((lv _ _).1 l)).1
  · have r0 : 0 < radius v := rD ▸ norm_pos_iff.2 (D.isUnit.map (pv v)).ne_zero
    have := P.whittaker φ ϖ x ((cl φ).1 h) ((lv _ _).1 l) u ⟨fun e => by simp [e] at r; exact r0.ne r, fun E hE w hw => by
      obtain rfl : w = v := by simpa using hw
      rw [((adelic_analysis_basis_statement K).alg x).2.1, r, Factor.radius_eq hE]⟩
    simp only [← whittaker_eq, ← trivialAt_iff, ← schur_eq] at this
    exact this
  · have := P.hecke φ ((cl φ).1 h) ((lv _ _).1 l)
    exact ⟨this.1, fun p => ⟨Nat.lt_succ_of_le (this.2 p).1, fun ϖ u i hi => (hecke_eq v ϖ i φ).trans ((this.2 p).2 ϖ u i (Nat.le_of_lt_succ hi))⟩⟩
  · obtain ⟨e1, e2⟩ := iwahori ((P.equation _ _ _).2 ⟨rfl, rfl, rfl⟩) α D d ⟨l, z, π.toForm ⟨φ, h⟩, same_of π h e, i, U⟩ hD (rD.symm.trans r)
    exact ⟨by exact_mod_cast eq_sub_iff_add_eq.1 e1, e2⟩
  · have s : ∀ᶠ w in cofinite, Sat w φ (FunctorialLifts₂.sat π.form w) := (same_of π h e).mono fun w ⟨b, k⟩ =>
      satake_uniqueness K π.form w _ _ k.1 (LanglandsGroupStatements.FunctorialLifts₂.HasSatakeParameterAt.sat (g := π.form) ⟨b, k.1⟩) ▸ k.2
    rw [(Factor.core (s_form K)).roots]
    exact MainTheorems₃.MaassForms₂.eigenU_free (π.toForm ⟨φ, h⟩) (Set.Finite.toFinset s) _ v x two (fun w hw => not_not.1 fun k => hw ((Set.Finite.mem_toFinset s).2 k)) fx U

theorem idele (𝔠 : Pl K →₀ ℕ) : ∃ N : (Ad K)ˣ, pinf N.val = 1 ∧ ∀ v, SpinorDefinitions.od (pv v N.val) = 𝔠 v := by
  have C := adelicAnalysis_aux_three_holds K 1
  choose ϖ hϖ using fun v : Pl K => WhittakerRayIdentity.exUnif v
  obtain ⟨g, a, b⟩ := C.ex 1 (fun v => dg fun _ => ϖ v ^ 𝔠 v) (𝔠.support.eventually_cofinite_notMem.mono fun v h => by
    rw [Finsupp.notMem_support_iff.1 h]
    convert (KO v 1).one_mem
    exact Units.ext (by simp [dg]))
  refine ⟨GeneralLinearGroup.det g, ?_, fun v => ?_⟩
  · have := congrArg (fun x : GL (Fin 1) (EE K) => x.val 0 0) a
    simpa [glInfiniteComponent] using this
  · have := congrArg (fun x : GL (Fin 1) (v.adicCompletion K) => x.val 0 0) (b v)
    have : pv v (GeneralLinearGroup.det g).val = (ϖ v).val ^ 𝔠 v := by simpa [gv, dg] using this
    have u : Valued.v (ϖ v).val = WithZero.exp (-1 : ℤ) := hϖ v
    rw [this, SpinorDefinitions.od, map_pow, u, ← WithZero.exp_nsmul, WithZero.log_exp]
    simp

theorem invariants : (mk V ne gen).Invariants := by
  set π := mk V ne gen
  have f := s_form K
  have F := Factor.core f
  obtain ⟨φ, a, nw⟩ := newform (V := V) (ne := ne) (gen := gen)
  obtain ⟨𝔠, c, full⟩ := full a
  have P := place (V := V) (ne := ne) (gen := gen)
  refine ⟨fun v => ⟨F.ne π v, fun c c' => (GodementJacquetLocalFactors.free K).1.uniq _ v _ _ _ _ _ _ (F.comp π v c).1 (F.comp π v c').1⟩, fun v c => ?_, fun v c β => ?_,
    fun v => (solves π (((P v).equation _ _ _).2 ⟨rfl, rfl, rfl⟩)).2.2, ?_, fun v b => ⟨fun ⟨ψ, h, s⟩ => ?_, ?_⟩, fun τ l => ?_, ⟨φ, a, nw⟩, fun v j ψ h l => ?_⟩
  · exact and_assoc.1 ((GodementJacquetLocalFactors.free K).1.adm _ v _ _ _ (F.comp π v c).1)
  · rw [(F.same v _ _ _).1, (F.same v _ _ _).1, (F.comp π v c).2, F.roots]
    exact (GodementJacquetLocalFactors.free K).2.cusp _ v _ _ _ (F.comp π v c).1 β
  · obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
    obtain ⟨N, n1, n2⟩ := idele 𝔠
    obtain ⟨_, -, -, -, -, h, -⟩ := full.fricke D N ((cl_eig a φ).1 a) ((above_zero c φ).1 nw) hD n1 n2
    filter_upwards [h, 𝔠.support.eventually_cofinite_notMem] with v x y
    exact ⟨(congrFun c v).trans (Finsupp.notMem_support_iff.1 y), x.1⟩
  · have z : π.conductor v = 0 := Nat.sInf_eq_zero.2 (.inl ⟨_, h, fun k hk _ => s.2.1 k hk⟩)
    exact ⟨z, satake_uniqueness K (π.toForm ⟨ψ, h.1⟩) v _ _ (((P v).hecke ψ h fun k hk _ => s.2.1 k hk).1 z) s⟩
  · rintro ⟨z, rfl⟩
    exact ⟨φ, a, ((P v).hecke φ a (nw v)).1 z⟩
  · exact ⟨fun ⟨φ, h, s⟩ => (s_ExactTransfers_St_inU K _ _ τ _ _ ((f.cl π φ).1 h).2.1 (f.inf π τ) s).symm, fun e => ⟨_, mem f π, e ▸ f.inf π τ⟩⟩
  · rw [translates_eq]
    rw [congrFun c v] at l ⊢
    refine Eq.trans ?_ (((full.place v).dimension ψ ((cl_eig a ψ).1 h) ((hasLevel_iff v _ ψ).1 l)).2 j)
    exact congrArg _ (Set.ext fun χ => and_congr_right' (hasLevel_iff v _ χ))

theorem global : Global (mk V ne gen) := by
  set π := mk V ne gen
  have a := mem (s_form K) π
  have cl := cl_eig a
  obtain ⟨𝔠, c, P⟩ := full a
  have st (U) : (∀ v, StableAt π v U) ↔ ∀ v, (eig a).Stable v U := forall_congr' fun v => stable_iff a v U
  have J := (adelicAnalysis_aux_three_holds K (m + 1)).jE
  refine ⟨?_, fun U s b 𝔫 => ?_, fun j => ?_, fun φ h l => ?_, fun D φ h l d => ?_, fun D N φ φ' h l d n1 n2 e => ?_⟩
  · obtain ⟨U, -, s, h⟩ := P.space
    exact ⟨U, (st U).2 s, fun φ => (h φ).trans (or_congr_right (cl φ).symm)⟩
  · rw [c]
    exact (exists_congr fun φ => and_congr_right' (and_congr_right' (forall_congr' fun v => hasLevel_iff v _ φ))).trans (P.least U ((st U).1 s) b 𝔫)
  · obtain ⟨ν, x, y⟩ := P.old j
    refine ⟨ν, fun i z hz => ⟨(infinitePart_one z).2 (x i z hz).1, fun v h => (trivialAt_iff v z).2 ((x i z hz).2 v (by simpa using h))⟩, fun U s => ?_⟩
    have := y U ((st U).1 s)
    simp only [← above_iff c, ← above_zero c] at this
    exact this
  · have := P.dimension φ ((cl φ).1 h) ((above_zero c φ).1 l)
    simp only [← above_iff c, ← finite_eq] at this
    exact this
  · obtain ⟨⟨g, x⟩, y⟩ := P.whittaker φ D ((cl φ).1 h) ((above_zero c φ).1 l) ((dif_iff D).1 d)
    simp only [whittaker_eq, infinitePart_eq, schur_eq]
    rw [← shifted_one] at x y
    refine ⟨⟨jE g, by rw [(J g).1]; exact x⟩, fun g t t1 t2 => y (glInfiniteComponent g) t t1 (Units.ext (Matrix.ext fun i j => ?_))⟩
    show pinf (diagonal _ i j) = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (EE K)) i j
    simp only [diagonal_apply, one_apply]
    split_ifs
    · exact (fst_eq_one_iff_archPart_eq_one _).1 (t2 i)
    · exact map_zero _
  · obtain ⟨𝔡, c', P⟩ := full h
    obtain ⟨⟨ψ, k, E⟩, x, y, l', L, s, w⟩ := P.fricke D N ((cl_eig h φ).1 h) ((above_zero c' φ).1 l) ((dif_iff D).1 d) ((fst_eq_one_iff_archPart_eq_one _).1 n1) fun v => (n2 v).trans (congrArg _ (congrFun c' v))
    obtain rfl : φ' = ψ := funext fun g => (e g).trans (x g).symm
    refine ⟨?_, fun g => ?_⟩
    · have S := Form.strong _ m.succ_pos φ' k
      have m0 : φ' ∈ generated φ' := (Form.gen φ').symm ▸ S.1
      have g0 : ∀ χ ∈ generated φ', generated χ = generated φ' := fun χ hχ => by
        rw [Form.gen] at hχ
        rw [Form.gen, Form.gen]
        exact (S.2.2.2 ⟨k, E⟩).1.2 χ hχ
      have b : φ' ∈ (mk _ ⟨_, m0⟩ g0).forms := ⟨m0, E, (Form.level φ').2 y.2.2⟩
      obtain ⟨𝔢, c'', Q⟩ := full b
      obtain ⟨U, bot, sU, -⟩ := Q.space
      obtain rfl : 𝔢 = 𝔡 := le_antisymm ((Q.least U sU bot _).1 ((L U sU bot _).2 le_rfl)) ((L U sU bot _).1 ((Q.least U sU bot _).2 le_rfl))
      exact ⟨⟨_, m0⟩, g0, b, (above_zero c'' φ').2 l', c''.trans c'.symm, s.mono fun v z => (((invariants (V := generated φ')).satake v _).1 ⟨φ', b, z.2⟩).2⟩
    · have := w (glInfiniteComponent g)
      rw [← shifted_one, ← ginf_longest_mul_inverseTranspose] at this
      simp only [whittaker_eq, infinitePart_eq]
      exact this
end

omit [AdeleTopologyProperties K] in
theorem cases {p : CuspidalRep K → Prop} (h : ∀ m V ne gen, p (mk (m := m) V ne gen)) (π : CuspidalRep K) : p π := by
  obtain ⟨_ | m, pos, V, ne, gen⟩ := π
  · exact absurd pos (lt_irrefl _)
  · exact h m V ne gen
end NewformLocalConstants

open GeneralLinearForms.Main.Top in
theorem free : Free where
  adeles K _ _ := by
    have := s_Ra_adelesLocallyCompact K
    obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
    rw [NewformLocalConstants.haar_eq]
    exact ⟨(adelicAnalysis_measure_holds K).1, (adelicAnalysis_measure_holds K).2.1, (adelic_analysis_strong_approximation K).2.1, (adelic_analysis_strong_approximation K).1, D, (NewformLocalConstants.dif_iff D).2 hD⟩
  invariants K _ _ := have := s_Ra_adelesLocallyCompact K; NewformLocalConstants.cases fun _ _ _ _ => NewformLocalConstants.invariants
  place K _ _ := have := s_Ra_adelesLocallyCompact K; NewformLocalConstants.cases fun _ _ _ _ => NewformLocalConstants.place
  global K _ _ := have := s_Ra_adelesLocallyCompact K; NewformLocalConstants.cases fun _ _ _ _ => NewformLocalConstants.global

end GeneralLinearForms.MainStatements₂.Newforms2
