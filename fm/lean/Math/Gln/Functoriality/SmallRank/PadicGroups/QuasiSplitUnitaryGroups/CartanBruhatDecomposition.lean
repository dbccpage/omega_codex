import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Elimination
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.DiagonalConjugation
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FixedUniformiser
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Wh
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open WhittakerFunctionals (IsMonomialMatrix UpperUnipotentGroup)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem toGL_val (w : Ov v) (g : LocalOddUnitary n v) (a b) : (toGL w g).val a b = evO w (M g a b) := rfl
def cw (w : Ov v) : Fv E w.1 →+* Fv E (cO w).1 := cL rfl
theorem norm_conjugatePlaceMap_eq (w : Ov v) (x) : ‖cw w x‖ = ‖x‖ := norm_cL _ _
theorem ev_cs (w : Ov v) (x : SemilocalCompletion v) : evO (cO w) (star x) = cw w (evO w x) := semilocalEval_conjPlaceOver_star w x
theorem ev_c (w : Ov v) (g : LocalOddUnitary n v) (a b) : evO (cO w) (M g a b) = cw w ((toGL w g)⁻¹.val b.rev a.rev) := by
  rw [← map_inv, toGL_val, M_inv_apply, ← ev_cs]; simp
theorem mem_K {g : LocalOddUnitary n v} : g ∈ OddUnitaryIntegralPoints n v ↔ ∀ a b, ‖M g a b‖ ≤ 1 :=
  mem_oddUnitaryIntegralPoints_iff.trans ⟨fun h a b => h _ _, fun h i j => flagMatrix_apply_index g i j ▸ h _ _⟩
theorem K_of (w : Ov v) {g : LocalOddUnitary n v} (h : toGL w g ∈ IntegralGLSubgroup w.1 _) : g ∈ OddUnitaryIntegralPoints n v := mem_K.2 fun a b => by
  rw [semilocalCompletion_norm_eq_max w, ev_c, norm_conjugatePlaceMap_eq]; exact max_le ((mem_integralGLSubgroup.1 h).1 a b) ((mem_integralGLSubgroup.1 h).2 _ _)
theorem zero_of (w : Ov v) {g : LocalOddUnitary n v} {a b} (h : (toGL w g).val a b = 0) (h' : (toGL w g)⁻¹.val b.rev a.rev = 0) :
    M g a b = 0 := norm_le_zero_iff.1 (by rw [semilocalCompletion_norm_eq_max w, ev_c, norm_conjugatePlaceMap_eq, h', ← toGL_val, h]; simp)
theorem toGL_inj (w : Ov v) : Function.Injective (toGL (n := n) w) := fun g h e => M_inj (by
  ext a b
  refine localAlgebra_ext fun u => ?_
  rcases placeOver_eq_or_eq_conj w u with rfl | rfl
  · rw [← toGL_val, e, toGL_val]
  · rw [ev_c, ev_c, e])
open Classical in
def singleTerm₂ (w : Ov v) (c : Fv E w.1) : SemilocalCompletion v := mkA (Pi.single w c)
@[simp] theorem eval_single_same (w : Ov v) (c) : evO w (singleTerm₂ w c) = c := by simp [singleTerm₂]
theorem eval_single_eq_zero_of_ne {w u : Ov v} (h : u ≠ w) (c) : evO u (singleTerm₂ w c) = 0 := by simp [singleTerm₂, h]
theorem lift (hs : Split v) (w : Ov v) : Function.Surjective (toGL (n := n) w) := fun h => by
  have ne : ∀ c, evO w (star (singleTerm₂ w c)) = 0 := fun c =>
    (semilocalEval_star _ _).trans ((congrArg _ (eval_single_eq_zero_of_ne ((split_iff' w).1 hs) c)).trans (map_zero _))
  let X : MM n (SemilocalCompletion v) := of fun a b => singleTerm₂ w (h.val a b) + star (singleTerm₂ w (h⁻¹.val b.rev a.rev))
  have e1 : ∀ a b, evO w (X a b) = h.val a b := fun a b => by rw [show X a b = _ + _ from rfl, map_add, ne, eval_single_same, add_zero]
  have e2 : ∀ a b, evO w (sig X a b) = h⁻¹.val a b := fun a b => by 
    rw [show sig X a b = star (_ + _) from rfl, star_add, star_star, map_add, ne, eval_single_same, zero_add, Fin.rev_rev, Fin.rev_rev]
  have e3 : ∀ a b, evO w ((X * sig X) a b) = (1 : Matrix _ _ _) a b := fun a b => by
    simp only [mul_apply, map_sum, map_mul, e1, e2]; rw [← mul_apply, Units.mul_inv]
  refine ⟨mkM X (Matrix.ext fun a b => localAlgebra_ext fun u => ?_), Units.ext (Matrix.ext fun a b => by
    rw [toGL_val, M_mk, e1])⟩
  rcases placeOver_eq_or_eq_conj w u with rfl | rfl
  · simp [e3, one_apply, apply_ite (evO u)]
  · rw [show X * sig X = sig (X * sig X) by rw [sig_mul, sig_sig], sig_apply, ev_cs, e3]
    by_cases z : a = b
    · rw [z, one_apply_eq, one_apply_eq, map_one, map_one]
    · rw [one_apply_ne z, one_apply_ne (by simpa [eq_comm] using z), map_zero, map_zero]
theorem isField (h : ¬ Split v) : IsField (SemilocalCompletion v) :=
  MulEquiv.isField (Field.toIsField _) (RingEquiv.ofBijective _ ⟨semilocalEval_injective_of_not_split h (chosenPlaceAbove₂ v), semilocalEval_surjective _⟩).toMulEquiv
theorem norm_mul_of_not_split₂ (h : ¬ Split v) (x y : SemilocalCompletion v) : ‖x * y‖ = ‖x‖ * ‖y‖ := by
  simp only [semilocalCompletion_norm_eq_of_not_split h (chosenPlaceAbove₂ v), map_mul, norm_mul]
theorem iso_le (h : ¬ Split v) {x : FlagIndex n → SemilocalCompletion v} (hx : Iso x) {B : ℝ} (h0 : 0 ≤ B) (hB : ∀ b ≠ mid n, ‖x b‖ ≤ B) (b) :
    ‖x b‖ ≤ B := by
  by_cases e : b = mid n
  swap; exact hB b e
  rw [Iso, ← Finset.add_sum_erase _ _ (Finset.mem_univ (mid n)), rev_mid, add_eq_zero_iff_eq_neg] at hx
  have := congrArg norm hx
  rw [norm_neg, norm_mul_of_not_split₂ h, norm_star] at this
  refine e ▸ (abs_le_of_sq_le_sq' (a := ‖x (mid n)‖) ?_ h0).2
  rw [sq, sq, this]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun c hc => ?_
  have k := (Finset.mem_erase.1 hc).1
  rw [norm_mul_of_not_split₂ h, norm_star]
  exact mul_le_mul (hB c k) (hB _ fun z => k (by rw [← rev_mid, ← z, Fin.rev_rev])) (norm_nonneg _) h0
theorem cartan_decomposition_of_not_split (h : ¬ Split v) (g : LocalOddUnitary n v) : ∃ p ∈ OddUnitaryIntegralPoints n v, ∃ q ∈ OddUnitaryIntegralPoints n v, ∃ π : Equiv.Perm (FlagIndex n),
    (∀ a, π a.rev = (π a).rev) ∧ ∀ a, Sg (p * g * q) a (π a) := by
  classical
  have := (isField h).isDomain
  refine elim' (good := fun x b0 => ∀ b, ‖x b‖ ≤ ‖x b0‖) (fun x b0 a b c d => ?_) (fun g R hs ⟨a1, m1, n1⟩ H => ?_) g
  · obtain ⟨c, hc⟩ := (isField h).mul_inv_cancel c
    obtain ⟨T, t⟩ := clear x a b0 b c hc
    have k : ∀ b, ‖c * x b‖ ≤ 1 := fun b => by
      rw [← norm_one (α := SemilocalCompletion v), ← hc, norm_mul_of_not_split₂ h, norm_mul_of_not_split₂ h, mul_comm]
      exact mul_le_mul_of_nonneg_right (d b) (norm_nonneg _)
    refine ⟨T, mem_K.2 fun i j => ?_, cl_of t⟩
    rcases t.2 i j with e | ⟨-, -, e | e⟩ | ⟨-, -, e⟩ <;> simp only [e, norm_neg, norm_star, k, one_int]
  obtain ⟨⟨a0, b0⟩, m0, mx⟩ := ((Rᶜ.erase (mid n)) ×ˢ (Finset.univ.erase (mid n))).exists_max_image
    (fun p : FlagIndex n × FlagIndex n => ‖M g p.1 p.2‖) ⟨(a1, a1), by simp [m1, n1]⟩
  simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ, and_true, Prod.forall] at m0 mx
  obtain ⟨⟨n0, m0⟩, n1⟩ := m0
  have r := iso_le h (row_iso g n0) (norm_nonneg _) fun b e => mx a0 b ⟨⟨n0, m0⟩, e⟩
  have h0 : M g a0 b0 ≠ 0 := fun z => let ⟨b, k⟩ := row_ne g a0; k (by simpa [z] using r b)
  have nm : ∀ {a : FlagIndex n}, a ≠ mid n → a.rev ≠ mid n := fun h e => h (by rw [← rev_mid, ← e, Fin.rev_rev])
  refine ⟨a0, m0, n0, b0, n1, h0, r, iso_le h (row_iso _ (nm n1)) (norm_nonneg _) fun c e => ?_⟩
  simp only [M_inv_apply, Fin.rev_rev, norm_star]
  by_cases k : c.rev ∈ R
  · simp [H a0 m0 b0 h0 _ k]
  · exact mx _ _ ⟨⟨nm e, k⟩, n1⟩
theorem perm_K (π : Equiv.Perm (FlagIndex n)) (h : ∀ a, π a.rev = (π a).rev) :
    ∃ w ∈ OddUnitaryIntegralPoints n v, ∀ a b, M w a b = if b = π a then 1 else 0 :=
  let ⟨w, e⟩ := perm_ex π h
  ⟨w, mem_K.2 fun a b => by rw [e]; split_ifs <;> simp, e⟩
theorem cartan (g : LocalOddUnitary n v) : ∃ k ∈ OddUnitaryIntegralPoints n v, ∃ t, ∃ k' ∈ OddUnitaryIntegralPoints n v, (∀ a, Sg t a a) ∧ g = k * t * k' := by
  by_cases h : Split v
  · obtain ⟨k, a, t, k', b, e⟩ := LocalHarmonicAnalysis.GelfandKazhdan.cartan_GL (toGL (chosenPlaceAbove₂ v) g)
    obtain ⟨k, rfl⟩ := lift h _ k
    obtain ⟨k', rfl⟩ := lift h _ k'
    obtain ⟨t', ht⟩ := lift h _ (dg t)
    refine ⟨k, K_of _ a, t', k', K_of _ b, fun a b e => zero_of (chosenPlaceAbove₂ v) ?_ ?_, toGL_inj (chosenPlaceAbove₂ v) (by simp [e, ht])⟩
    · rw [ht]; exact diagonal_apply_ne _ e.symm
    · rw [ht]; exact diagonal_apply_ne _ (by simpa)
  obtain ⟨p, a, q, b, π, c, d⟩ := cartan_decomposition_of_not_split h g
  obtain ⟨w, w1, w2⟩ := perm_K (v := v) π c
  exact ⟨_, inv_mem a, p * g * q * w⁻¹, _, mul_mem w1 (inv_mem b),
    fun a => (d a).mul (Sg.inv fun b e => by rw [w2, if_neg e]), by group⟩
def UpperTriangularSubgroup₂ (n : ℕ) (v : V E) : Subgroup (LocalOddUnitary n v) where
  carrier := {g | (M g).BlockTriangular id}
  one_mem' := by show (M 1).BlockTriangular id; rw [M_one]; exact blockTriangular_one
  mul_mem' {a b} ha hb := by show (M _).BlockTriangular id; rw [M_mul]; exact BlockTriangular.mul ha hb
  inv_mem' {a} ha := fun i j l => by rw [M_inv_apply, show M a j.rev i.rev = 0 from ha (Fin.rev_lt_rev.2 l), star_zero]
theorem mem_B {g : LocalOddUnitary n v} : g ∈ UpperTriangularSubgroup₂ n v ↔ ∀ a b, b < a → M g a b = 0 := Iff.rfl
theorem N_le_B : OddUnitaryBorelRadical n (SemilocalCompletion v) ≤ UpperTriangularSubgroup₂ n v := fun g h => mem_B.2 fun a b l => (mem_N.1 h a b l.le).trans (one_apply_ne l.ne')
def IsMonomialElement (r : LocalOddUnitary n v) (π : Ov v → Equiv.Perm (FlagIndex n)) : Prop := ∀ w a b, b ≠ π w a → evO w (M r a b) = 0
theorem bruhat_decomposition_GL {F : Type} [Field F] [NumberField F] {u : Pl F} {m : ℕ} (g : GL (Fin m) (Fv F u)) :
    ∃ p w q : GL (Fin m) (Fv F u), ∃ π : Equiv.Perm (Fin m), (∀ x ∈ [p, p⁻¹, q, q⁻¹], ∀ a b, b < a → x.val a b = 0) ∧
      (∀ a b, b ≠ π a → w.val a b = 0 ∧ w⁻¹.val b a = 0) ∧ g = p * w * q := by
  obtain ⟨w, ⟨π', a⟩, p, hp, q, hq, e⟩ := WhittakerFunctionals.exists_bruhat_decomposition_leviSp (v := u) (fun _ => 1) (WhittakerFunctionals.mu0 m) (WhittakerFunctionals.mu0 m) ⟨mS g, (G2.mem_leviSp_one_iff_exists_mSH _).2 ⟨g, rfl⟩⟩
  obtain ⟨w', ew⟩ := (G2.mem_leviSp_one_iff_exists_mSH _).1 w.2
  obtain ⟨p', ep⟩ := (G2.mem_leviSp_one_iff_exists_mSH _).1 p.2
  obtain ⟨q', eq⟩ := (G2.mem_leviSp_one_iff_exists_mSH _).1 q.2
  have hr : ∀ a, WhittakerFunctionals.Sg (siegelLeviHom₂ w') a (π' a) := fun x => ew ▸ (a x).2
  have k : ∀ a, ∃ b, π' (.inl a) = .inl b := fun a => by
    rcases e : π' (.inl a) with b | b
    · exact ⟨b, rfl⟩
    · exact ((hr (.inl a)).ne (by rw [e]; rfl)).elim
  choose f hf using k
  have pi : Function.Injective f := fun a b e => Sum.inl_injective (π'.injective (by rw [hf, hf, e]))
  have T : ∀ x : GL (Fin m) (Fv F u), siegelLeviHom₂ x ∈ parabolicSp u (WhittakerFunctionals.mu0 m) → ∀ a b, b < a → x.val a b = 0 :=
    fun x h a b c => G1.mem_parabolicSp.1 h (.inl a) (.inl b) (WhittakerFunctionals.strictAnti_regularWeight c)
  replace hp : siegelLeviHom₂ p' ∈ parabolicSp u (WhittakerFunctionals.mu0 m) := ep ▸ hp
  replace hq : siegelLeviHom₂ q' ∈ parabolicSp u (WhittakerFunctionals.mu0 m) := eq ▸ hq
  refine ⟨p', w', q', Equiv.ofBijective f pi.bijective_of_finite, fun x hx => T x ?_, fun a b z => ⟨?_, ?_⟩,
    G2.isClosedEmbedding_mSH.injective (by rw [map_mul, map_mul, ew, ep, eq]; exact congrArg Subtype.val e)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hp, by rw [map_inv]; exact inv_mem hp, hq, by rw [map_inv]; exact inv_mem hq]
  · exact hr (.inl a) (.inl b) (by rw [hf]; exact fun y => z (Sum.inl_injective y))
  · obtain ⟨c, rfl⟩ := pi.bijective_of_finite.2 b
    have := (hr (.inl c)).inv (.inl a) (fun y => z (by rw [Sum.inl_injective y]; rfl))
    rwa [hf, ← map_inv] at this
theorem bruhat (g : LocalOddUnitary n v) : ∃ p ∈ UpperTriangularSubgroup₂ n v, ∃ q ∈ UpperTriangularSubgroup₂ n v, ∃ r π, IsMonomialElement r π ∧ g = p * r * q := by
  classical
  by_cases h : Split v
  · obtain ⟨p, r, q, π, a, b, e⟩ := bruhat_decomposition_GL (toGL (chosenPlaceAbove₂ v) g)
    obtain ⟨p, rfl⟩ := lift h _ p
    obtain ⟨q, rfl⟩ := lift h _ q
    obtain ⟨r, rfl⟩ := lift h _ r
    refine ⟨p, mem_B.2 fun i j l => zero_of _ (a _ (by simp) _ _ l) (a _ (by simp) _ _ (Fin.rev_lt_rev.2 l)),
      q, mem_B.2 fun i j l => zero_of _ (a _ (by simp) _ _ l) (a _ (by simp) _ _ (Fin.rev_lt_rev.2 l)), r,
      fun w => if w = chosenPlaceAbove₂ v then π else Fin.revPerm * π * Fin.revPerm, fun w i j l => ?_, toGL_inj (chosenPlaceAbove₂ v) (by simp [e])⟩
    rcases placeOver_eq_or_eq_conj (chosenPlaceAbove₂ v) w with rfl | rfl
    · exact (b i j (by simpa using l)).1
    · rw [ev_c, (b _ _ fun z => l (by beta_reduce; erw [if_neg ((split_iff' _).1 h)]; simp [← z])).2, map_zero]
  have := (isField h).isDomain
  obtain ⟨p, a, q, b, π, c, d⟩ := bruhat_decomposition_of_isField (isField h) g
  exact ⟨_, inv_mem (N_le_B a), _, inv_mem (N_le_B b), p * g * q, fun _ => π,
    fun w i j l => by rw [d i j l, map_zero], by group⟩
end UnitaryLift.Wh
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Wh
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open LocalHarmonicAnalysis.GelfandKazhdan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem M_cont (a b) : Continuous fun g : LocalOddUnitary n v => M g a b := mat_entry_cont _ _
theorem cont_M {X : Type} [TopologicalSpace X] {f : X → LocalOddUnitary n v} (h : ∀ a b, Continuous fun x => M (f x) a b) :
    Continuous f := continuous_unitaryGroupOfForm_of_matrix oddFormMatrix_mul_self (continuous_matrix fun i j => by simpa only [flagMatrix_apply_index] using h (ixE n i) (ixE n j))
theorem ball_cpt (r : ℝ) : IsCompact {g : LocalOddUnitary n v | ∀ a b, ‖M g a b‖ ≤ r} := by
  convert isClosedEmbedding_unitaryGroup_val.isCompact_preimage ((gl_closedEmb (ι := OddUnitaryIndex n)).isCompact_preimage
    ((isCompact_semilocal_matrix_closedBall (v := v) r).prod (isCompact_semilocal_matrix_closedBall r))) using 1
  ext g
  exact ⟨fun h => ⟨fun i j => (flagMatrix_apply_index g i j ▸ h _ _ : ‖mat g i j‖ ≤ r), fun i j => (flagMatrix_apply_index g⁻¹ i j ▸ by
    rw [M_inv_apply, norm_star]; exact h _ _ : ‖mat g⁻¹ i j‖ ≤ r)⟩, fun h a b => h.1 _ _⟩
theorem small_G : LocalHarmonicAnalysis.GelfandKazhdan.Small (LocalOddUnitary n v) := fun s hs => by
  have emb : IsClosedEmbedding fun g : LocalOddUnitary n v => glE _ v g.1 :=
    (glE _ v).toHomeomorph.isClosedEmbedding.comp isClosedEmbedding_unitaryGroup_val
  rw [emb.isInducing.nhds_eq_comap, mem_comap] at hs
  obtain ⟨t, ht, l⟩ := hs
  rw [nhds_pi, mem_pi] at ht
  obtain ⟨I, -, u, hu, l'⟩ := ht
  choose J a b c using fun w => small_GL (u w) (by simpa using hu w)
  refine ⟨(Subgroup.pi Set.univ J).comap ((glE _ v).toMulEquiv.toMonoidHom.comp (UG _).subtype),
    (isOpen_set_pi Set.finite_univ fun w _ => a w).preimage emb.continuous,
    emb.isCompact_preimage (isCompact_univ_pi b), fun g hg => l (l' fun w _ => c w (hg w trivial))⟩
theorem tau_antiInvolution : IsContinuousAntiInvolution (tau : LocalOddUnitary n v → _) :=
  ⟨cont_M fun a b => by simp only [M_tau]; exact (continuous_const.mul (M_cont _ _)).mul continuous_const,
    tau_mul, tau_tau⟩
theorem tau_K (k) (h : k ∈ OddUnitaryIntegralPoints n v) : tau k ∈ OddUnitaryIntegralPoints n v := mem_K.2 fun a b => by
  have : ∀ c : FlagIndex n, ‖(eta c : SemilocalCompletion v)‖ ≤ 1 := fun c => by
    rcases neg_one_pow_eq_or (SemilocalCompletion v) c with e | e <;> simp [eta, e]
  rw [M_tau]
  exact (norm_mul_le _ _).trans (mul_le_one₀ ((norm_mul_le _ _).trans (mul_le_one₀ (this _) (norm_nonneg _)
    (mem_K.1 h _ _))) (norm_nonneg _) (this _))
theorem tau_mem_doubleCoset (g : LocalOddUnitary n v) : ∃ k ∈ OddUnitaryIntegralPoints n v, ∃ k' ∈ OddUnitaryIntegralPoints n v, tau g = k * g * k' := by
  obtain ⟨k, a, t, k', b, d, rfl⟩ := cartan g
  obtain ⟨s, s1, s2⟩ := perm_K (n := n) (v := v) Fin.revPerm fun _ => rfl
  have e : tau t = s * t * s := M_inj (by
    have : M s = AntidiagonalMatrix₅ n _ := Matrix.ext s2
    ext a b
    rw [M_mul, M_mul, this, mul_antidiagonalMatrix_apply₃, JJ_mul_apply, M_tau]
    by_cases z : a = b
    · rw [z, mul_right_comm, eta_sq, one_mul]
    · rw [d _ _ (by simpa using z), d _ _ (by simpa [eq_comm] using z)]; simp)
  refine ⟨_, mul_mem (mul_mem (tau_K _ b) s1) (inv_mem a), _, mul_mem (inv_mem b) (mul_mem s1 (tau_K _ a)), ?_⟩
  rw [tau_mul, tau_mul, e]; group
theorem isMulRightInvariant_of_antiInvolution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G} (hc : IsCompact (K : Set G))
    (ho : IsOpen (K : Set G)) {τ : G → G} (ai : IsContinuousAntiInvolution τ) (hK : ∀ k ∈ K, τ k ∈ K)
    (hG : ∀ g : G, ∃ k ∈ K, ∃ k' ∈ K, τ g = k * g * k') (μ : Measure G) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  have iv : ∀ g : G, τ g⁻¹ = (τ g)⁻¹ := fun g =>
    eq_inv_of_mul_eq_one_left (by rw [← ai.mul]; simp [ai.one])
  let e : G ≃ₜ* G :=
    { toFun := fun k => τ k⁻¹
      invFun := fun k => τ k⁻¹
      left_inv := fun k => by simp [iv, ai.inv]
      right_inv := fun k => by simp [iv, ai.inv]
      map_mul' := fun a b => by simp [ai.mul]
      continuous_toFun := ai.cont.comp continuous_inv
      continuous_invFun := ai.cont.comp continuous_inv }
  set ν := normalizedHaar G K
  have hν : ν.IsHaarMeasure := (normalisedHaar_isHaarMeasure_and_eq_one hc ho).1
  have h1 : ν K = 1 := (normalisedHaar_isHaarMeasure_and_eq_one hc ho).2
  have me : Measurable e := e.continuous.measurable
  have := e.isHaarMeasure_map ν
  have h : ν.map e = ν := eq_normalizedHaar_of_measure_eq_one _ (by
    rw [Measure.map_apply me ho.measurableSet, ← h1]
    congr 1; ext k
    exact ⟨fun h => by simpa [e, ai.inv] using hK _ h, fun h => hK _ (inv_mem h)⟩)
  refine right_of_mod μ fun g => ?_
  have q : Measure.modularCharacter (e g) = Measure.modularCharacter g := by
    have a := Measure.map_right_mul_eq_modularCharacterFun_smul ν g
    have b := Measure.map_right_mul_eq_modularCharacterFun_smul ν (e g)
    have c : (ν.map (· * g)).map e = (ν.map e).map (· * e g) := by
      rw [Measure.map_map me (measurable_mul_const g), Measure.map_map (measurable_mul_const _) me]
      congr 1; ext x : 1; simp
    rw [h, a, b, Measure.map_smul, h] at c
    have := congrArg (· (K : Set G)) c
    simp only [Measure.smul_apply, h1] at this
    exact (by simpa using this : Measure.modularCharacterFun g = Measure.modularCharacterFun (e g)).symm
    all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)
  obtain ⟨k, a, k', b, c⟩ := hG g
  rw [show e g = (k * g * k')⁻¹ by rw [← c]; exact iv g] at q
  have := congrArg (· * Measure.modularCharacter (k * g * k')) q
  simp only [← map_mul, inv_mul_cancel, map_one] at this
  simp only [map_mul, mod_compactOpen hc ho a, mod_compactOpen hc ho b, one_mul, mul_one] at this
  exact (pow_eq_one_iff_of_nonneg (zero_le) two_ne_zero).1 (by rw [sq, ← this])
theorem right_G (μ : Measure (LocalOddUnitary n v)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant :=
  isMulRightInvariant_of_antiInvolution isCompact_oddIntegralSubgroup isOpen_oddIntegralSubgroup tau_antiInvolution tau_K tau_mem_doubleCoset μ
theorem exists_compact_subgroup_le_borelRadical (C : Set (LocalOddUnitary n v)) (hC : IsCompact C) (l : C ⊆ OddUnitaryBorelRadical n (SemilocalCompletion v)) :
    ∃ J : Subgroup (LocalOddUnitary n v), J ≤ OddUnitaryBorelRadical n (SemilocalCompletion v) ∧ IsCompact (J : Set (LocalOddUnitary n v)) ∧ C ⊆ J := by
  obtain ⟨B0, hB⟩ := hC.exists_bound_of_continuousOn (f := fun g (p : FlagIndex n × FlagIndex n) => M g p.1 p.2)
    (continuous_pi fun p => M_cont _ _).continuousOn
  obtain ⟨B, b1, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ g ∈ C, ∀ a b, ‖M g a b‖ ≤ B := ⟨max 1 B0, le_max_left _ _, fun g h a b =>
    ((norm_le_pi_norm (fun p : FlagIndex n × FlagIndex n => M g p.1 p.2) (a, b)).trans (hB g h)).trans (le_max_right _ _)⟩
  refine ⟨{ carrier := {g | g ∈ OddUnitaryBorelRadical n (SemilocalCompletion v) ∧ ∀ a b : FlagIndex n, ‖M g a b‖ ≤ B ^ ((b : ℕ) - a)}
            one_mem' := ⟨one_mem _, fun a b => by rw [M_one]; exact (one_int _ _).trans (one_le_pow₀ b1)⟩
            mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, fun a b => ?_⟩
            inv_mem' := fun {x} hx => ⟨inv_mem hx.1, fun a b => ?_⟩ }, fun _ h => h.1, ?_, fun g h => ⟨l h, fun a b => ?_⟩⟩
  · rw [M_mul, mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun c _ => ?_
    rcases lt_or_ge c a with k | k
    · rw [mem_B.1 (N_le_B hx.1) a c k]; simp; positivity
    rcases lt_or_ge b c with k' | k'
    · rw [mem_B.1 (N_le_B hy.1) c b k']; simp; positivity
    refine (norm_mul_le _ _).trans ((mul_le_mul (hx.2 _ _) (hy.2 _ _) (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [← pow_add]; congr 1; simp only [Fin.le_def] at k k'; omega
  · rw [M_inv_apply, norm_star]
    refine (hx.2 _ _).trans_eq ?_
    have := a.2; have := b.2
    congr 1; simp only [Fin.val_rev]; omega
  · refine (ball_cpt (B ^ (2 * n + 1))).of_isClosed_subset ((isClosed_unitaryUnipotentRadical _).inter ?_) fun g h a b =>
      (h.2 a b).trans (pow_le_pow_right₀ b1 (by have := b.2; omega))
    show IsClosed {g : LocalOddUnitary n v | ∀ a b : FlagIndex n, ‖M g a b‖ ≤ B ^ ((b : ℕ) - a)}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le (M_cont a b).norm continuous_const
  · rcases le_or_gt b a with k | k
    · rw [mem_N.1 (l h) a b k]; exact (one_int _ _).trans (one_le_pow₀ b1)
    · exact (hB g h a b).trans (le_self_pow₀ b1 (by simp only [Fin.lt_def] at k; omega))
theorem chr_N (h : IsUnramifiedAdditiveDatum ψ) : Chr (OddUnitaryBorelRadical n (SemilocalCompletion v)) (inverseGenericCharacter ψ) :=
  ⟨((isLocallyConstant_semilocalChar h).comp_continuous (show Continuous fun g : LocalOddUnitary n v => whittakerArgument g by
      simp only [whittakerArg_eq_flagMatrix, ell]
      exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => by
        split_ifs
        exacts [M_cont _ _, continuous_const])).comp (·⁻¹),
    fun a ha b hb => by simp only [inverseGenericCharacter, whittakerArg_mul_of_mem_borelRadical ha hb, semilocalAddChar_add₂, mul_inv], by simp [inverseGenericCharacter, whittakerArg_eq_flagMatrix, M_one, ell_one]⟩
variable {r : LocalOddUnitary n v} {π : Ov v → Equiv.Perm (FlagIndex n)}
theorem IsMonomialElement.row (h : IsMonomialElement r π) (w a) (X : MM n (SemilocalCompletion v)) (b) :
    evO w ((M r * X) a b) = evO w (M r a (π w a)) * evO w (X (π w a) b) := by
  rw [mul_apply, map_sum, Finset.sum_eq_single (π w a) (fun c _ e => by rw [map_mul, h w a c e, zero_mul]) (by simp),
    map_mul]
theorem IsMonomialElement.col (h : IsMonomialElement r π) (w a) (X : MM n (SemilocalCompletion v)) (b) :
    evO w ((X * M r) a (π w b)) = evO w (X a b) * evO w (M r b (π w b)) := by
  rw [mul_apply, map_sum, Finset.sum_eq_single b (fun c _ e => by
    rw [map_mul, h w c _ ((π w).injective.ne e.symm), mul_zero]) (by simp), map_mul]
theorem IsMonomialElement.ne (h : IsMonomialElement r π) (w a) : evO w (M r a (π w a)) ≠ 0 := fun z => by
  have := h.row w a (M r⁻¹) a
  rw [← M_mul, mul_inv_cancel, M_one, one_apply_eq, map_one, z, zero_mul] at this
  exact one_ne_zero this
theorem IsMonomialElement.conj (h : IsMonomialElement r π) (w a b) (X : MM n (SemilocalCompletion v)) : evO w ((M r * X * M r⁻¹) a b) =
    evO w (M r a (π w a)) * evO w (X (π w a) (π w b)) * (evO w (M r b (π w b)))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq₀ (h.ne w b), ← h.col, mul_assoc, ← M_mul, inv_mul_cancel, M_one, mul_one, h.row]
theorem IsMonomialElement.single (h : IsMonomialElement r π) (w a b c) : M r * single (π w a) (π w b) (singleTerm₂ w c) * M r⁻¹ =
    single a b (singleTerm₂ w (evO w (M r a (π w a)) * (evO w (M r b (π w b)))⁻¹ * c)) := by
  ext i j
  refine localAlgebra_ext fun u => ?_
  rw [h.conj]
  by_cases e : u = w
  · subst e
    simp only [single_apply, EmbeddingLike.apply_eq_iff_eq]
    split_ifs with y
    · rw [← y.1, ← y.2, eval_single_same, eval_single_same, mul_right_comm]
    · simp
  · have : ∀ p q i j c, evO u (Matrix.single (p : FlagIndex n) (q : FlagIndex n) (singleTerm₂ w c) i j) = 0 := fun p q i j c => by
      rw [single_apply]; split_ifs
      exacts [eval_single_eq_zero_of_ne e c, map_zero _]
    rw [this, this]; simp
theorem psiA_sgl₂ (w : Ov v) (c) : semilocalAddChar₂ ψ (singleTerm₂ w c) = ψ w c := by
  rw [semilocalAddChar₂, Finset.prod_eq_single w (fun u _ e => by rw [eval_single_eq_zero_of_ne e]; simp) (by simp), eval_single_same]
def dl (R : Type) [Ring R] (a : FlagIndex n) : R := if (a : ℕ) < n then 1 else -1
theorem psi_root (h : IsUnramifiedAdditiveDatum ψ) {p q : FlagIndex n} (l : p < q) (w c) {y} (hy : IsCayleyTransform (single p q (singleTerm₂ w c)) y) :
    semilocalAddChar₂ ψ (whittakerArgument y) = ψ w ((if (q : ℕ) = p + 1 then 2 * dl _ p else 0) * c) := by
  have := (hy.N (SU.single l _)).2
  rw [sig_single, ell_single, ell_single] at this
  have hp := p.2; have hq := q.2
  simp only [Fin.val_rev] at *
  unfold dl
  by_cases e : (q : ℕ) = p + 1
  · by_cases e' : (p : ℕ) < n
    · rw [if_neg (by omega), if_pos ⟨e, e'⟩, mul_zero, add_zero] at this
      simp [this, e, e', two_mul, semilocalAddChar_add₂, psiA_sgl₂, AddChar.map_add_eq_mul]
    · rw [if_pos (by omega), if_neg (by omega), mul_zero, add_eq_zero_iff_eq_neg] at this
      simp [this, e, e', two_mul, semilocalAddChar_add₂, psiA_sgl₂, AddChar.map_add_eq_mul, semilocalAddChar_neg, semilocalChar_star h, AddChar.map_neg_eq_inv]
  · rw [if_neg (by omega), if_neg (by omega), mul_zero, add_zero] at this
    simp [this, e]
end UnitaryLift.Wh
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Wh
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open LocalHarmonicAnalysis.GelfandKazhdan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {r r' : LocalOddUnitary n v} {π : Ov v → Equiv.Perm (FlagIndex n)}
theorem IsMonomialElement.ext (h : IsMonomialElement r π) (h' : IsMonomialElement r' π) (e : ∀ w a, evO w (M r' a (π w a)) = evO w (M r a (π w a))) : r' = r :=
  M_inj (Matrix.ext fun a b => localAlgebra_ext fun w => by
    by_cases k : b = π w a
    · rw [k, e]
    · rw [h w a b k, h' w a b k])
theorem IsMonomialElement.uniq (h : IsMonomialElement r π) (h' : IsMonomialElement r' π) {x y} (hx : x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) (hy : y ∈ OddUnitaryBorelRadical n (SemilocalCompletion v))
    (e : r' = x * r * y) : r' = r := h.ext h' fun w a => by
  have e : M x⁻¹ * M r' = M r * M y := by rw [← M_mul, ← M_mul, e]; group
  have := h'.col w a (M x⁻¹) a
  rw [e, h.row, mem_N.1 hy _ _ le_rfl, mem_N.1 (inv_mem hx) _ _ le_rfl] at this
  simpa using this.symm
theorem IsMonomialElement.dg (h : IsMonomialElement r π) {s t : LocalOddUnitary n v} (hs : ∀ a, Sg s a a) (ht : ∀ a, Sg t a a) : IsMonomialElement (s * r * t) π :=
  fun w a b e => by
    rw [mul_assoc, (hs a).row, map_mul, M_mul, h.row, ht _ _ e]; simp
def dd (R : Type) [Ring R] (a : FlagIndex n) : R := if (a : ℕ) ≤ n then 1 else (-1) ^ ((a : ℕ) + n)
theorem diagonalSign_mul_self₂ {R : Type} [CommRing R] (a : FlagIndex n) : dd R a * dd R a = 1 := by
  unfold dd; split_ifs <;> simp [← mul_pow]
theorem diagonalSign_mul_succ {R : Type} [CommRing R] {a b : FlagIndex n} (e : (b : ℕ) = a + 1) : dd R a * dd R b = dl R a := by
  unfold dd dl
  rw [e]
  rcases lt_trichotomy (a : ℕ) n with l | l | l
  · rw [if_pos l.le, if_pos (by omega), if_pos l, one_mul]
  · rw [if_pos l.le, if_neg (by omega), if_neg (by omega), one_mul]; exact Odd.neg_one_pow ⟨n, by omega⟩
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), ← pow_add]; exact Odd.neg_one_pow ⟨a + n, by omega⟩
theorem diagonalSign_mul_rev {R : Type} [CommRing R] (a : FlagIndex n) : dd R a * dd R a.rev = (-1) ^ n * (-1) ^ (a : ℕ) := by
  have := a.2
  unfold dd
  rw [Fin.val_rev, ← pow_add]
  rcases lt_trichotomy (a : ℕ) n with l | l | l
  · rw [if_pos l.le, if_neg (by omega), one_mul, show 2 * n + 1 - (a + 1) + n = n + a + 2 * (n - a) by omega, pow_add,
      pow_mul]; simp
  · rw [if_pos l.le, if_pos (by omega), one_mul]; exact (Even.neg_one_pow ⟨n, by omega⟩).symm
  · rw [if_neg (by omega), if_pos (by omega), mul_one, add_comm]
theorem rel (h : IsUnramifiedAdditiveDatum ψ) (m : IsMonomialElement r π) : tau r = r ∨ ∃ a ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∃ b ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), a * r = r * b ∧
    inverseGenericCharacter ψ a ≠ inverseGenericCharacter ψ b := by
  rw [or_iff_not_imp_right]
  intro H
  have key : ∀ w a, π w (π w a).rev = a.rev ∧ eta a * evO w (M r (π w a).rev a.rev) * eta (π w a) =
      evO w (M r a (π w a)) := fun w => by
    obtain ⟨ε, hε⟩ : ∃ ε : FlagIndex n → Fv E w.1, ∀ a, evO w (M r a (π w a)) = ε a := ⟨_, fun _ => rfl⟩
    have e0 : ∀ a, ε a ≠ 0 := fun a => hε a ▸ m.ne w a
    have := mirror (π := π w) (e := fun a => ε a * dd _ a * dd _ (π w a)) fun a b e l => by
      have ab : a < b := by show (a : ℕ) < b; omega
      have := char_sep (h.ne w) (x := 2 * dl _ a * (ε a * (ε b)⁻¹))
          (y := if (π w b : ℕ) = π w a + 1 then 2 * dl _ (π w a) else 0) fun c => by
        obtain ⟨y, hy⟩ := exists_isCayleyTransform (SU.single l (singleTerm₂ w c))
        have hy' := hy.conj r
        rw [m.single, hε, hε] at hy'
        by_contra z
        refine H ⟨_, (hy'.N (SU.single ab _)).1, _, (hy.N (SU.single l _)).1, by simp, ?_⟩
        rw [inverseGenericCharacter, inverseGenericCharacter, psi_root h l w c hy, psi_root h ab w _ hy', if_pos e]
        simpa only [mul_assoc, ne_eq, _root_.inv_inj, Circle.coe_inj] using z
      split_ifs at this with y
      · refine ⟨y, ?_⟩
        rw [← diagonalSign_mul_succ e, ← diagonalSign_mul_succ y] at this
        have := e0 b; have := diagonalSign_mul_self₂ (R := Fv E w.1) b; have := diagonalSign_mul_self₂ (R := Fv E w.1) (π w a)
        field_simp at *; grind
      · have : dl (Fv E w.1) a ≠ 0 := by unfold dl; split_ifs <;> simp
        simp_all
    intro a
    refine ⟨(this a).1, ?_⟩
    have k := (this a).2
    have k1 := hε (π w a).rev
    simp only [(this a).1] at k k1
    have a1 := diagonalSign_mul_rev (R := Fv E w.1) a; have a2 := diagonalSign_mul_rev (R := Fv E w.1) (π w a)
    have a3 := diagonalSign_mul_self₂ (R := Fv E w.1) a; have a4 := diagonalSign_mul_self₂ (R := Fv E w.1) (π w a)
    have a5 : ((-1) ^ n * (-1) ^ n : Fv E w.1) = 1 := by simp [← mul_pow]
    rw [k1, hε, eta, eta]; grind
  refine m.ext (fun w a b e => ?_) fun w a => by simpa [M_tau, eta] using (key w a).2
  rw [M_tau, map_mul, map_mul, m w _ _ fun z => e ?_]
  · simp
  · rw [← (key w a).1, (π w).apply_eq_iff_eq, Fin.rev_inj] at z
    exact z.symm
theorem exists_gelfandKazhdanData (h : IsUnramifiedAdditiveDatum ψ) : ∃ d S, GelfandKazhdanData (UpperTriangularSubgroup₂ n v) (OddUnitaryBorelRadical n (SemilocalCompletion v)) tau (inverseGenericCharacter ψ) d S := by
  classical
  choose d hd using fun p : UpperTriangularSubgroup₂ n v => exists_diagonal_part_of_upperTriangular (mem_B.1 p.2)
  have sd : ∀ p a, Sg (d p) a a := fun p a b e => by rw [hd, diagonal_apply_ne _ e.symm]
  choose s hs using fun π : {π : Ov v → Equiv.Perm (FlagIndex n) // ∃ r : LocalOddUnitary n v, IsMonomialElement r π} => π.2
  have one : ∀ (p : UpperTriangularSubgroup₂ n v) a, M p.1 a a * M (d p)⁻¹ a a = 1 := fun p a => by simpa [hd] using (sd p a).one
  refine ⟨d, Finset.univ.image s, tau_antiInvolution, chr_N h, N_le_B, ?_, exists_compact_subgroup_le_borelRadical, fun a ha => ⟨(tau_N ha).1, by
    rw [inverseGenericCharacter, (tau_N ha).2, semilocalChar_star h, inverseGenericCharacter]⟩, cont_M fun a b => ?_, fun p => mem_N.2 fun a b l => ?_,
    fun p => mem_N.2 fun a b l => ?_, fun g => ?_, fun x hx p q p' q' a ha b hb e => ?_, fun x hx p q => ?_⟩
  · show IsClosed {g : LocalOddUnitary n v | ∀ a b, b < a → M g a b = 0}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_eq (M_cont a b) continuous_const
  · simp only [hd, diagonal_apply]
    split_ifs
    exacts [(M_cont a a).comp continuous_subtype_val, continuous_const]
  · rw [M_mul, mul_apply, Finset.sum_eq_single b (fun c _ e => by rw [(sd p c).inv b e.symm, mul_zero]) (by simp)]
    rcases l.eq_or_lt with rfl | l
    · rw [one, one_apply_eq]
    · rw [mem_B.1 p.2 a b l, zero_mul, one_apply_ne l.ne']
  · rw [(sd p a).inv.row]
    rcases l.eq_or_lt with rfl | l
    · rw [mul_comm, one, one_apply_eq]
    · rw [mem_B.1 p.2 a b l, mul_zero, one_apply_ne l.ne']
  · obtain ⟨p, hp, q, hq, r, π, m, rfl⟩ := bruhat g
    have m' := hs ⟨π, r, m⟩
    refine ⟨s ⟨π, r, m⟩, by simp, WhittakerFunctionals.mem_doubleCoset_iff_exists_mul.2 ⟨p * (r * (s ⟨π, r, m⟩)⁻¹), mul_mem hp (mem_B.2 fun a b l => localAlgebra_ext fun w => ?_),
      q, hq, by group⟩⟩
    have := m'.col w a (M (r * (s ⟨π, r, m⟩)⁻¹)) b
    rw [← M_mul, inv_mul_cancel_right, m w a _ ((π w).injective.ne l.ne)] at this
    rw [map_zero]; exact (mul_eq_zero.1 this.symm).resolve_right (m'.ne w b)
  · obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 hx
    exact ((hs π).dg (sd p) (sd q)).uniq ((hs π).dg (sd p') (sd q')) ha hb e
  · obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 hx
    exact rel h ((hs π).dg (sd p) (sd q))
end UnitaryLift.Wh
namespace UnitaryLift
theorem tWh : TWh := by
  rintro E _ _ _ n v ψ - h V _ _ π ha hi ⟨ip, a, b, c⟩ l l' hl hl' h0
  obtain ⟨d, S, H⟩ := Wh.exists_gelfandKazhdanData (n := n) h
  have := Wh.right_G (n := n) (v := v) Measure.haar
  exact LocalHarmonicAnalysis.GelfandKazhdan.UnitaryFormData.uniq ⟨Wh.small_G, ha, a, b, c⟩ H (fun u _ => by
    rw [inverseGenericCharacter, map_inv₀, conj_semilocalAddChar, inv_inv, inv_mul_cancel₀ (semilocalAddChar_ne_zero _)]) Measure.haar hi hl hl' h0
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
namespace EntryNormBounds
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem vec_add_le {x y : Fin n → SemilocalCompletion v} {r : ℝ} (hr : 0 ≤ r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 fun i => localAlgebra_norm_add_le ((norm_le_pi_norm x i).trans hx) ((norm_le_pi_norm y i).trans hy)
theorem ent_le {x y : Fin n → SemilocalCompletion v} {L : ℝ} (hL : 0 ≤ L) (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) (i j) :
    ‖vecMulVec (star x) y i j‖ ≤ L ^ 2 := by
  rw [vecMulVec_apply, sq]
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ ((norm_le_pi_norm y j).trans hy) (norm_nonneg _) hL)
  rw [Pi.star_apply, norm_star]
  exact (norm_le_pi_norm x i).trans hx
def BoundedHeisenbergSubgroup (L : ℝ) (hL : 0 ≤ L) : Subgroup (LocalOddUnitary n v) where
  carrier := {g | ∃ x b h, g = uG x b h ∧ ‖x‖ ≤ L ∧ ∀ i j, ‖b i j‖ ≤ L ^ 2}
  mul_mem' := by
    rintro _ _ ⟨x, b, h, rfl, hx, hb⟩ ⟨y, c, h', rfl, hy, hc⟩
    refine ⟨_, _, _, oddUnipotent_mul x y b c h h', vec_add_le hL hx hy, fun i j => ?_⟩
    rw [Matrix.sub_apply, sub_eq_add_neg, Matrix.add_apply]
    exact localAlgebra_norm_add_le (localAlgebra_norm_add_le (hb i j) (hc i j)) ((norm_neg _).trans_le (ent_le hL hx hy i j))
  one_mem' := ⟨0, 0, by simp, oddUnipotent_zero.symm, by simpa using hL, fun i j => by
    rw [Matrix.zero_apply, norm_zero]; positivity⟩
  inv_mem' := by
    rintro _ ⟨x, b, h, rfl, hx, hb⟩
    exact ⟨_, _, _, oddUnipotent_inv x b h, by simpa using hx, fun i j => by simpa using hb j i⟩
theorem XL_le_of_nonneg (L : ℝ) (hL : 0 ≤ L) : BoundedHeisenbergSubgroup (n := n) (v := v) L hL ≤ OddUnitaryBorelRadical n (SemilocalCompletion v) := by
  rintro _ ⟨x, b, h, rfl, -⟩
  exact oddUnipotent_mem_NG x b h
theorem XL_eq_of_nonneg (L : ℝ) (hL : 0 ≤ L) : (BoundedHeisenbergSubgroup (n := n) (v := v) L hL : Set (LocalOddUnitary n v)) = (UQ n n (SemilocalCompletion v) : Set (LocalOddUnitary n v)) ∩
    ({g | ∀ i, ‖mat g (.inr ()) (.inl (.inr i))‖ ≤ L} ∩
      {g | ∀ i j, ‖mat g (.inl (.inl i)) (.inl (.inr j))‖ ≤ L ^ 2}) := by
  ext g
  constructor
  · rintro ⟨x, b, h, rfl, hx, hb⟩
    refine ⟨oddUnipotent_mem_UQ x b h, fun i => ?_, fun i j => ?_⟩
    · simpa [mat_oddUnipotent] using (norm_le_pi_norm x i).trans hx
    · simpa [mat_oddUnipotent] using hb i j
  · rintro ⟨hg, h1, h2⟩
    obtain ⟨x, b, h, rfl⟩ := mem_oddUnitaryParabolicRadical_iff.1 hg
    refine ⟨x, b, h, rfl, (pi_norm_le_iff_of_nonneg hL).2 fun i => ?_, fun i j => ?_⟩
    · simpa [mat_oddUnipotent] using h1 i
    · simpa [mat_oddUnipotent] using h2 i j
theorem isCompact_XL (L : ℝ) (hL : 0 ≤ L) : IsCompact (BoundedHeisenbergSubgroup (n := n) (v := v) L hL : Set (LocalOddUnitary n v)) := by
  have r1 : (1 : ℝ) ≤ max 1 (max L (L ^ 2)) := le_max_left _ _
  have r2 : L ≤ max 1 (max L (L ^ 2)) := (le_max_left _ _).trans (le_max_right _ _)
  have r3 : L ^ 2 ≤ max 1 (max L (L ^ 2)) := (le_max_right _ _).trans (le_max_right _ _)
  generalize max 1 (max L (L ^ 2)) = r at r1 r2 r3
  refine IsCompact.of_isClosed_subset (Wh.ball_cpt r) ?_ ?_
  · rw [XL_eq_of_nonneg]
    refine (isClosed_unitaryUnipotentRadical _).inter (IsClosed.inter ?_ ?_)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (mat_entry_cont _ _).norm continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (mat_entry_cont _ _).norm continuous_const
  · rintro _ ⟨x, b, h, rfl, hx, hb⟩ a c
    obtain ⟨a, rfl⟩ := (ixE n).surjective a
    obtain ⟨c, rfl⟩ := (ixE n).surjective c
    rw [Wh.flagMatrix_apply_index]
    have hx' : ∀ i, ‖x i‖ ≤ r := fun i => ((norm_le_pi_norm x i).trans hx).trans r2
    have hb' : ∀ i j, ‖b i j‖ ≤ r := fun i j => (hb i j).trans r3
    have h0 : (0 : ℝ) ≤ r := zero_le_one.trans r1
    rcases a with (a | a) | a <;> rcases c with (c | c) | c <;> simp [mat_oddUnipotent, one_apply, hx', hb', h0, r1] <;>
      split_ifs <;> simp [h0, r1]
theorem chr (h : IsUnramifiedAdditiveDatum ψ) (L : ℝ) (hL : 0 ≤ L) :
    LocalHarmonicAnalysis.GelfandKazhdan.Chr (BoundedHeisenbergSubgroup (n := n) (v := v) L hL) fun g => semilocalAddChar₂ ψ (whittakerArgument g) :=
  ⟨(isLocallyConstant_semilocalChar h).comp_continuous continuous_whittakerArg₂, fun a ha b hb => by
    rw [whittakerArg_mul₂ (XL_le_of_nonneg L hL ha) (XL_le_of_nonneg L hL hb), semilocalAddChar_add₂], by rw [whittakerArg_one₂, semilocalAddChar_zero₂]⟩
def xo (g : LocalOddUnitary n v) : Fin n → SemilocalCompletion v := fun i => mat g (.inr ()) (.inl (.inr i))
theorem xo_uG_eq (x : Fin n → SemilocalCompletion v) (b h) : xo (uG x b h) = x := by
  ext1 i; simp [xo, mat_oddUnipotent]
theorem cut_aux {W₀ : LocalOddUnitary n v → ℂ} (hW : IsUnitaryWhittakerFunction ψ W₀) (b : LocalSiegelLevi n v) (x : Fin n → SemilocalCompletion v) (c hc) :
    semilocalAddChar₂ ψ (whittakerArgument (uG x c hc)) * W₀ (mG b * uG x c hc) =
      semilocalAddChar₂ ψ ((eA n _ ᵥ* b.val - eA n _) ⬝ᵥ star x) * W₀ (mG b) := by
  have e : mG b * uG x c hc = (mG b * uG x c hc * (mG b)⁻¹) * mG b := by group
  rw [e, oddLevi_conj_oddUnipotent, hW _ (oddUnipotent_mem_NG _ _ _), whittakerArg_oddUnipotent, whittakerArg_oddUnipotent, star_vecMul, conjTranspose_conjTranspose,
    dotProduct_mulVec, sub_dotProduct, sub_eq_add_neg, semilocalAddChar_add₂, semilocalAddChar_neg, semilocalAddChar_neg, inv_inv]
  ring
theorem star_le {x : Fin n → SemilocalCompletion v} {L : ℝ} (hL : 0 ≤ L) (hx : ‖x‖ ≤ L) : ‖star x‖ ≤ L :=
  (pi_norm_le_iff_of_nonneg hL).2 fun i => by
    rw [Pi.star_apply, norm_star]; exact (norm_le_pi_norm x i).trans hx
theorem th_le {θ : SemilocalCompletion v} (t : ‖θ‖ ≤ 1) {x : Fin n → SemilocalCompletion v} {L : ℝ} (hL : 0 ≤ L) (hx : ‖x‖ ≤ L) (i j) :
    ‖(-(θ • vecMulVec (star x) x)) i j‖ ≤ L ^ 2 := by
  rw [Matrix.neg_apply, norm_neg, Matrix.smul_apply, smul_eq_mul]
  refine (norm_mul_le _ _).trans ?_
  have := ent_le hL hx hx i j
  nlinarith [norm_nonneg θ, norm_nonneg (vecMulVec (star x) x i j), sq_nonneg L]
theorem cond_theta {θ : SemilocalCompletion v} (t : θ + star θ = 1) (x : Fin n → SemilocalCompletion v) :
    -(θ • vecMulVec (star x) x) + (-(θ • vecMulVec (star x) x))ᴴ = -vecMulVec (star x) x := by
  ext i j
  simp only [Matrix.add_apply, conjTranspose_apply, Matrix.neg_apply, vecMulVec_apply, Pi.star_apply,
    Matrix.smul_apply, smul_eq_mul, star_neg, star_mul', star_star]
  linear_combination (-(star (x i) * x j)) * t
end EntryNormBounds
open EntryNormBounds in
theorem stSecPsiCut : StSecPsiCut := fun E _ _ _ n v ψ h => by
  classical
  have ex : ∀ w : Ov v, ∃ t, ψ w t ≠ 1 := fun w => by
    by_contra c
    push Not at c
    exact h.ne w (by ext t; simp [c t])
  choose t ht using ex
  have hT : 0 < 1 + ∑ w, ‖t w‖ := by positivity
  have hTw : ∀ w, ‖t w‖ ≤ 1 + ∑ w, ‖t w‖ := fun w => by
    have := Finset.single_le_sum (f := fun w => ‖t w‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ w)
    have h2 : ‖t w‖ ≤ ∑ w, ‖t w‖ := this
    linarith
  generalize 1 + ∑ w, ‖t w‖ = T at hT hTw
  refine ⟨T, hT, fun L hL r hr => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => semilocalCompletion_norm_le_iff.2 fun w => ?_
  by_contra c
  push Not at c
  have a0 : 0 < ‖evO w (r i)‖ := (by positivity : 0 < T / L).trans c
  have an : evO w (r i) ≠ 0 := norm_pos_iff.1 a0
  have hc : ‖t w / evO w (r i)‖ ≤ L := by
    rw [norm_div, div_le_iff₀ a0]
    have := (div_lt_iff₀ hL).1 c
    nlinarith [hTw w]
  have hs : ‖UnitaryMatrixIdentities.singleTerm₂ w (t w / evO w (r i))‖ ≤ L := semilocalCompletion_norm_le_iff.2 fun u => by
    by_cases e : u = w
    · subst e
      show ‖UnitaryMatrixIdentities.singleTerm₂ u _ u‖ ≤ L
      rw [UnitaryMatrixIdentities.semilocalSingle_eq_same]; exact hc
    · show ‖UnitaryMatrixIdentities.singleTerm₂ w _ u‖ ≤ L
      rw [UnitaryMatrixIdentities.semilocalSingle_eq_of_ne e, norm_zero]; exact hL.le
  have hy : ‖(Pi.single i (UnitaryMatrixIdentities.singleTerm₂ w (t w / evO w (r i))) : Fin n → SemilocalCompletion v)‖ ≤ L :=
    (pi_norm_le_iff_of_nonneg hL.le).2 fun k => by
      by_cases e : k = i
      · subst e; simpa using hs
      · simpa [e] using hL.le
  have e : r ⬝ᵥ (Pi.single i (UnitaryMatrixIdentities.singleTerm₂ w (t w / evO w (r i))) : Fin n → SemilocalCompletion v) = UnitaryMatrixIdentities.singleTerm₂ w (t w) := by
    rw [dotProduct_single]
    refine funext fun u => ?_
    show evO u (r i * _) = UnitaryMatrixIdentities.singleTerm₂ w (t w) u
    rw [map_mul]
    by_cases e : u = w
    · subst e
      show _ * UnitaryMatrixIdentities.singleTerm₂ u _ u = _
      rw [UnitaryMatrixIdentities.semilocalSingle_eq_same, UnitaryMatrixIdentities.semilocalSingle_eq_same]
      field_simp
    · show _ * UnitaryMatrixIdentities.singleTerm₂ w _ u = _
      rw [UnitaryMatrixIdentities.semilocalSingle_eq_of_ne e, UnitaryMatrixIdentities.semilocalSingle_eq_of_ne e, mul_zero]
  have := hr _ hy
  rw [e, UnitaryMatrixIdentities.semilocalAddChar_single] at this
  exact ht w (Circle.ext (by simpa using this))
open EntryNormBounds in
theorem stSecCutG : StSecCutG := fun E _ _ _ n v ψ _ h 𝒲 hW W₀ hW₀ L hL => by
  have hL' := hL.le
  have : CompactSpace (BoundedHeisenbergSubgroup (n := n) (v := v) L hL') := isCompact_iff_compactSpace.1 (isCompact_XL L hL')
  have A : LocalHarmonicAnalysis.GelfandKazhdan.AD hW.1.1.rep (BoundedHeisenbergSubgroup L hL') (fun g => semilocalAddChar₂ ψ (whittakerArgument g)) :=
    ⟨LocalHarmonicAnalysis.Jac.rep_smooth _ hW.1.2.2.1, isCompact_XL L hL', chr h L hL'⟩
  refine ⟨(LocalHarmonicAnalysis.GelfandKazhdan.av A ⟨W₀, hW₀⟩).1, (LocalHarmonicAnalysis.GelfandKazhdan.av A ⟨W₀, hW₀⟩).2, 1, one_ne_zero, fun b => ?_⟩
  let ℓ : 𝒲 →ₗ[ℂ] ℂ := (LinearMap.proj (mG b)).comp 𝒲.subtype
  have e := LocalHarmonicAnalysis.GelfandKazhdan.linear_av_eq_integral A ⟨W₀, hW₀⟩ ℓ
  let φ : BoundedHeisenbergSubgroup (n := n) (v := v) L hL' → ℂ := fun j => semilocalAddChar₂ ψ ((eA n _ ᵥ* b.val - eA n _) ⬝ᵥ star (xo j.1))
  have f : ∀ j : BoundedHeisenbergSubgroup (n := n) (v := v) L hL', semilocalAddChar₂ ψ (whittakerArgument j.1) * ℓ (hW.1.1.rep j.1 ⟨W₀, hW₀⟩) = φ j * W₀ (mG b) := by
    rintro ⟨_, x, c, hc, rfl, -⟩
    show semilocalAddChar₂ ψ (whittakerArgument (uG x c hc)) * W₀ (mG b * uG x c hc) = _
    rw [cut_aux (hW.2.1 W₀ hW₀) b x c hc]
    simp only [φ, xo_uG_eq]
  have e2 : (LocalHarmonicAnalysis.GelfandKazhdan.av A ⟨W₀, hW₀⟩).1 (mG b) = (∫ j, φ j ∂normalizedHaar (BoundedHeisenbergSubgroup (n := n) (v := v) L hL') Set.univ) * W₀ (mG b) := by
    rw [← integral_mul_const]
    exact e.trans (integral_congr_ae (ae_of_all _ f))
  rw [e2]
  split_ifs with c
  · have : ∀ j, φ j = 1 := fun j => by
      obtain ⟨j, x, d, hd, rfl, hx, -⟩ := j
      simp only [φ, xo_uG_eq]
      exact c _ (star_le hL' hx)
    simp [this]
  · push Not at c
    obtain ⟨y, hy, hne⟩ := c
    obtain ⟨θ, t1, t2⟩ := exists_theta h
    have hx0 := star_le hL' hy
    let j0 : BoundedHeisenbergSubgroup (n := n) (v := v) L hL' := ⟨uG (star y) _ (cond_theta t2 (star y)),
      star y, _, cond_theta t2 (star y), rfl, hx0, th_le t1 hL' hx0⟩
    have p0 : φ j0 ≠ 1 := by
      simp only [φ, j0, xo_uG_eq, star_star]
      exact hne
    have m : ∀ j, φ (j0 * j) = φ j0 * φ j := by
      rintro ⟨_, x, d, hd, rfl, -⟩
      show semilocalAddChar₂ ψ (_ ⬝ᵥ star (xo (uG (star y) _ (cond_theta t2 (star y)) * uG x d hd))) =
        semilocalAddChar₂ ψ (_ ⬝ᵥ star (xo (uG (star y) _ (cond_theta t2 (star y))))) * semilocalAddChar₂ ψ (_ ⬝ᵥ star (xo (uG x d hd)))
      rw [oddUnipotent_mul, xo_uG_eq, xo_uG_eq, xo_uG_eq, star_add, dotProduct_add, semilocalAddChar_add₂]
    have I := integral_mul_left_eq_self (μ := normalizedHaar (BoundedHeisenbergSubgroup (n := n) (v := v) L hL') Set.univ) φ j0
    simp only [m] at I
    rw [integral_const_mul] at I
    have z : (φ j0 - 1) * ∫ j, φ j ∂normalizedHaar (BoundedHeisenbergSubgroup (n := n) (v := v) L hL') Set.univ = 0 := by
      linear_combination I
    rw [(mul_eq_zero.1 z).resolve_left (sub_ne_zero.2 p0), zero_mul]
end UnitaryLift
end
end
