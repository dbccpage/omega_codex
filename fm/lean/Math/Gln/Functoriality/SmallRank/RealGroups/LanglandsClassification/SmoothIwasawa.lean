import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
section
open Matrix MeasureTheory
open scoped ComplexConjugate ContDiff ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.B
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def IsSmoothInEntries₂ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : G 𝕜 n → E) : Prop :=
  ∃ F : (Fin n → Fin n → 𝕜) → E, ContDiffOn ℝ ∞ F (InvertibleMatrixSet 𝕜 (Fin n)) ∧ ∀ g, f g = F (ent g)
section
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
theorem ex_ent {x} (h : x ∈ InvertibleMatrixSet 𝕜 (Fin n)) : ∃ g : G 𝕜 n, x = ent g :=
  ⟨GeneralLinearGroup.mkOfDetNeZero _ h, rfl⟩
theorem IsSmoothInEntries₂.comp {f : G 𝕜 n → E} (h : IsSmoothInEntries₂ f) {φ : E → E'} {s} (hφ : ContDiffOn ℝ ∞ φ s) (hs : ∀ g, f g ∈ s) :
    IsSmoothInEntries₂ fun g => φ (f g) :=
  let ⟨F, h, e⟩ := h
  ⟨φ ∘ F, hφ.comp h fun x hx => by obtain ⟨g, rfl⟩ := ex_ent hx; rw [← e]; exact hs g, fun g => by simp [e]⟩
theorem IsSmoothInEntries₂.comp' {f : G 𝕜 n → E} (h : IsSmoothInEntries₂ f) {φ : E → E'} (hφ : ContDiff ℝ ∞ φ) : IsSmoothInEntries₂ fun g => φ (f g) :=
  h.comp (s := Set.univ) hφ.contDiffOn fun _ => trivial
theorem IsSmoothInEntries₂.of {F : (Fin n → Fin n → 𝕜) → E} (h : ContDiff ℝ ∞ F) : IsSmoothInEntries₂ fun g : G 𝕜 n => F (ent g) :=
  ⟨F, h.contDiffOn, fun _ => rfl⟩
theorem IsSmoothInEntries₂.cont {f : G 𝕜 n → E} (h : IsSmoothInEntries₂ f) : Continuous f := by
  obtain ⟨F, h, e⟩ := h
  rw [funext e]
  exact h.continuousOn.comp_continuous (by unfold ent; fun_prop) ent_mem
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A]
theorem IsSmoothInEntries₂.mul {f f' : G 𝕜 n → A} (h : IsSmoothInEntries₂ f) (h' : IsSmoothInEntries₂ f') : IsSmoothInEntries₂ fun g => f g * f' g :=
  let ⟨_, h, e⟩ := h; let ⟨_, h', e'⟩ := h'; ⟨_, h.mul h', fun g => by simp only [e, e']⟩
theorem IsSmoothInEntries₂.prod {ι : Type} (s : Finset ι) {f : ι → G 𝕜 n → A} (h : ∀ i, IsSmoothInEntries₂ (f i)) : IsSmoothInEntries₂ fun g => ∏ i ∈ s, f i g := by
  choose F h e using h
  exact ⟨fun x => ∏ i ∈ s, F i x, contDiffOn_prod fun i _ => h i, fun g => by simp [e]⟩
end
theorem contDiff_pad_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : E → Matrix (Fin n) (Fin n) 𝕜}
    (h : ∀ a b, ContDiff ℝ ∞ fun x => M x a b) (p : Fin n → Prop) [DecidablePred p] (a b) :
    ContDiff ℝ ∞ fun x => pad p (M x) a b := by
  unfold pad; split_ifs
  · exact h a b
  · exact contDiff_const
theorem contDiff_star_rclike : ContDiff ℝ ∞ fun x : 𝕜 => star x := (RCLike.conjCLE (K := 𝕜)).contDiff
theorem contDiff_rowGramMatrix (i a b) : ContDiff ℝ ∞ fun x : Fin n → Fin n → 𝕜 => RowGramMatrix i (of x) a b :=
  contDiff_pad_apply (fun a b => by
    simp only [mul_apply, conjTranspose_apply, of_apply]
    exact ContDiff.sum fun c _ => ContDiff.mul (by fun_prop) (contDiff_star_rclike.comp (by fun_prop))) _ a b
theorem sm_det_Gm (i) : IsSmoothInEntries₂ fun g : G 𝕜 n => (RowGramMatrix i g.val).det := IsSmoothInEntries₂.of (contDiff_det_of_entries (contDiff_rowGramMatrix i))
theorem sm_fun_Dl (i) : IsSmoothInEntries₂ fun g : G 𝕜 n => RowExteriorNorm i g := by
  have := ((sm_det_Gm (𝕜 := 𝕜) (n := n) i).comp' RCLike.reCLM.contDiff).comp (φ := Real.sqrt) (s := {x | x ≠ 0})
    (fun x hx => (Real.contDiffAt_sqrt hx).contDiffWithinAt) fun g => by
      simp only [det_Gm, RCLike.reCLM_apply, RCLike.ofReal_re]; exact (pow_pos (zero_lt_rowExteriorNorm _ _) 2).ne'
  simpa only [det_Gm, RCLike.reCLM_apply, RCLike.ofReal_re, Real.sqrt_sq (zero_lt_rowExteriorNorm _ _).le] using this
theorem sm_fun_dI (a) : IsSmoothInEntries₂ fun g : G 𝕜 n => dI g a := by
  have := (sm_fun_Dl (𝕜 := 𝕜) (n := n) a).mul ((sm_fun_Dl (a + 1)).comp (contDiffOn_inv ℝ) fun g => (zero_lt_rowExteriorNorm _ g).ne')
  simpa only [rowExteriorNorm_eq_mul_succ, mul_inv_cancel_right₀ (zero_lt_rowExteriorNorm _ _).ne'] using this
theorem contDiff_ofReal_rclike : ContDiff ℝ ∞ fun x : ℝ => (x : 𝕜) := (RCLike.ofRealCLM (K := 𝕜)).contDiff
theorem sm_kP_entry (a e) : IsSmoothInEntries₂ fun g : G 𝕜 n => (iwasawaCompactPart g).val a e := by
  simp only [kP_apply_eq_adjugate]
  refine ((sm_fun_dI a).comp' contDiff_ofReal_rclike).mul (IsSmoothInEntries₂.mul ((sm_det_Gm a).comp (contDiffOn_inv ℝ) fun g => ?_)
    (IsSmoothInEntries₂.of (F := fun x => ∑ c, (RowGramMatrix a (of x)).adjugate a c * x c e) (ContDiff.sum fun c _ => ContDiff.mul ?_ (by fun_prop))))
  · rw [det_Gm]; simpa using (zero_lt_rowExteriorNorm _ _).ne'
  · simp only [adjugate_apply]
    refine contDiff_det_of_entries fun u v => ?_
    simp only [updateRow_apply]; split_ifs
    · exact contDiff_const
    · exact contDiff_rowGramMatrix _ _ _
theorem continuous_kP : Continuous (iwasawaCompactPart : G 𝕜 n → G 𝕜 n) :=
  cont_gl (fun a e => (sm_kP_entry a e).cont) fun a e => by
    simp only [K_inv (kP_mem_KK _), conjTranspose_apply]; exact (sm_kP_entry e a).cont.star
variable {χ : Fin n → 𝕜 → ℂ}
theorem borelCharacter_mul (h : ∀ a, IsQuasiCharacter₂ (χ a)) {b b' : G 𝕜 n} (hb : b.val.BlockTriangular id) (hb' : b'.val.BlockTriangular id) :
    cB χ (b * b') = cB χ b * cB χ b' := by
  simp only [cB, ← Finset.prod_mul_distrib, Units.val_mul, tri_diag hb hb', norm_mul, Complex.ofReal_mul]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [(h a).mul _ _ (tri_ne hb a) (tri_ne hb' a), Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]; ring
theorem borelCharacter_of_mem_maximalCompact {t : G 𝕜 n} (h : t.val.BlockTriangular id) (h' : t ∈ MaximalCompactGL 𝕜 n) : cB χ t = ∏ a, χ a (t.val a a) := by
  simp [cB, norm_diag_eq_one_of_triangular_compact h h']
theorem sm_cB_bP (h : ∀ a, IsQuasiCharacter₂ (χ a)) : IsSmoothInEntries₂ fun g : G 𝕜 n => cB χ (bP g) := by
  simp only [cB, bP_diag_eq_dI, RCLike.norm_ofReal, abs_of_pos (iwasawaDiag_pos _ _), ofReal_cpow_eq_exp_log (iwasawaDiag_pos _ _)]
  refine IsSmoothInEntries₂.prod _ fun a => IsSmoothInEntries₂.mul (((sm_fun_dI a).comp' contDiff_ofReal_rclike).comp (h a).sm fun g => by simpa using (iwasawaDiag_pos g a).ne') ?_
  exact ((sm_fun_dI a).comp Real.contDiffOn_log fun g => (iwasawaDiag_pos g a).ne').comp'
    (φ := fun x : ℝ => Complex.exp (x * (Module.finrank ℝ 𝕜 * rhoB n a)))
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
def extendFromMaximalCompact (χ : Fin n → 𝕜 → ℂ) : (MaximalCompactGL 𝕜 n → ℂ) →ₗ[ℂ] (G 𝕜 n → ℂ) where
  toFun φ g := cB χ (bP g) * φ ⟨iwasawaCompactPart g, kP_mem_KK g⟩
  map_add' _ _ := by funext g; simp [mul_add]
  map_smul' _ _ := by funext g; simp; ring
theorem ext' : Ext 𝕜 := fun n => by
  refine ⟨fun a => (sm_fun_dI a).comp' Complex.ofRealCLM.contDiff, fun b k hb hk => dI_triangular_mul_compact hb hk, fun χ F h hF => ?_⟩
  have key (b k : G 𝕜 n) (hb : b.val.BlockTriangular id) (hk : k ∈ MaximalCompactGL 𝕜 n) :
      cB χ (bP (b * k)) * F (iwasawaCompactPart (b * k)) = cB χ b * F k := by
    obtain ⟨t, h1, h2, h3, h4⟩ := cmp hb hk (bP_blockTriangular _) (kP_mem_KK _) (eq_bP_mul_kP (b * k))
    rw [h4, hF t h1 h2 k hk]
    conv_rhs => rw [h3, borelCharacter_mul h (bP_blockTriangular _) h2, borelCharacter_of_mem_maximalCompact h2 h1]
    ring
  have ev : Eqv χ fun g => cB χ (bP g) * F (iwasawaCompactPart g) := fun b g hb => by
    obtain ⟨b', k, h1, h2, rfl⟩ := iwasawa_decomposition₂ g
    simp only
    rw [← mul_assoc, key (b * b') k (hb.mul h2) h1, key b' k h2 h1, borelCharacter_mul h hb h2, mul_assoc]
  refine ⟨_, ev, fun k hk => ?_, fun c => (sm_cB_bP h).cont.mul (c.comp continuous_kP), fun s fd => ⟨?_, ?_, ev⟩⟩
  · have := key 1 k blockTriangular_one hk
    simpa [cB, (h _).one] using this
  · exact (sm_cB_bP h).mul (Loc.smoothG_comp s (θ := iwasawaCompactPart) sm_kP_entry)
  · refine BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem ((Submodule.span ℂ (Set.range fun k : MaximalCompactGL 𝕜 n => fun x : MaximalCompactGL 𝕜 n => F (x * k))).map (extendFromMaximalCompact χ))
      fun k hk => ⟨_, Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩, funext fun g => ?_⟩
    show cB χ (bP g) * F (iwasawaCompactPart g * k) = cB χ (bP (g * k)) * F (iwasawaCompactPart (g * k))
    conv_rhs => rw [eq_bP_mul_kP g, mul_assoc, key _ _ (bP_blockTriangular g) (mul_mem (kP_mem_KK g) hk)]
end LocalHarmonicAnalysis.Lr.B
namespace LocalHarmonicAnalysis.Lr
theorem ext {𝕜 : Type} [RCLike 𝕜] : Ext 𝕜 := B.ext'
end LocalHarmonicAnalysis.Lr
end
end
section
open scoped ComplexConjugate
noncomputable section
namespace LocalHarmonicAnalysis.Lr
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification Complex
theorem C.qcC (k u) : IsQuasiCharacter₂ (chC k u) := ⟨(complexCharHom k u).map_one, fun x y _ _ => (complexCharHom k u).map_mul x y, contDiffOn_complexCharHom k u,
  fun x hx => by simp [chC, hx]⟩
theorem C.qcR (e u) : IsQuasiCharacter₂ (chR e u) := ⟨by simp [chR], fun x y _ _ => by simpa only [realCharHom_apply] using (realCharHom e u).map_mul x y,
  funext (realCharHom_apply e u) ▸ contDiffOn_realCharHom e u, fun x hx => by rw [realChar_eq_complexChar]; exact (C.qcC _ _).un _ (by simpa using hx)⟩
theorem C.cjC (k u) {x : ℂ} (h : x ≠ 0) : conj (chC k (-conj u) x) * chC k u x = 1 := by
  have n : (‖x‖ : ℂ) ≠ 0 := by simpa using h
  rw [complexChar_eq_zpow_mul_exp _ _ h, complexChar_eq_zpow_mul_exp _ _ h, map_mul, mul_mul_mul_comm, map_zpow₀, ← mul_zpow, ← exp_conj, ← exp_add,
    show conj (x / ‖x‖) * (x / ‖x‖) = 1 by rw [map_div₀, conj_ofReal, div_mul_div_comm, conj_mul']; field_simp]
  simp only [map_mul, map_neg, conj_ofReal, conj_conj, map_ofNat]
  simp
theorem casselmanTheoremReal_of_ext_of_inv (hE : Ext ℝ) (hI : Inv ℝ) : CasselmanTheoremReal := fun n σ a ha => by
  obtain ⟨i, h⟩ := C.casselman_exists_maps_principalSeries σ hE hI (fun p : ℕ × ℂ => chR p.1 p.2) (fun θ s _ => by
    have u : ∀ z : unitary ℝ, z = 1 ∨ z = -1 := fun z =>
      (mul_self_eq_one_iff.1 (show z.1 * z.1 = 1 from z.2.1)).imp Subtype.ext Subtype.ext
    obtain ⟨e, he⟩ : ∃ e : ℕ, θ (-1) = (-1) ^ e := by
      rcases mul_self_eq_one_iff.1 (show θ (-1) * θ (-1) = 1 by rw [← map_mul]; simp) with h | h
      exacts [⟨0, by simpa⟩, ⟨1, by simpa⟩]
    have k : ∀ v (z : unitary ℝ), chR e v z = θ z := fun v z => by 
      rcases u z with rfl | rfl
      · simp [chR]
      · rw [he]; show chR e v (-1) = _; simp [chR]
    refine ⟨(e, -conj s), (e, s), C.qcR _ _, C.qcR _ _, k _, k _, fun t => CM.realChar_exp e s t, fun x hx => ?_⟩
    simpa [realChar_eq_complexChar, neg_div, map_ofNat] using C.cjC e (s / 2) (ofReal_ne_zero.2 hx)) ha
  exact ⟨fun b => (i b).1, fun b => (i b).2, h⟩
theorem casselmanTheoremComplex_of_ext_of_inv (hE : Ext ℂ) (hI : Inv ℂ) : CasselmanTheoremComplex := fun n σ a ha => by
  obtain ⟨i, h⟩ := C.casselman_exists_maps_principalSeries σ hE hI (fun p : ℤ × ℂ => chC p.1 p.2) (fun θ s hd => by
    let γ : ℝ → unitary ℂ := fun t => ⟨exp (t * I), Unitary.mem_iff_star_mul_self.2 (by
      rw [star_def, ← exp_conj, ← exp_add]; simp)⟩
    have ga : ∀ s t, γ (s + t) = γ s * γ t := fun s t => Subtype.ext (by simp [γ, add_mul, exp_add])
    have g0 : γ 0 = 1 := Subtype.ext (by simp [γ])
    have d := (hd I (by simp) γ fun t => by simp [γ, exp_eq_exp_ℂ]).hasDerivAt
    generalize deriv (fun t => θ (γ t)) 0 = c at d
    have d' : ∀ s, HasDerivAt (fun t => θ (γ t) * exp (-(t * c))) 0 s := fun s => by
      rw [← sub_self s] at d
      have a : HasDerivAt (fun t => θ (γ t)) (θ (γ s) * c) s :=
        ((d.comp_sub_const s s).const_mul (θ (γ s))).congr_of_eventuallyEq (.of_forall fun t => by
          simp only [← map_mul, ← ga, add_sub_cancel])
      exact (a.fun_mul ((ofRealCLM.hasDerivAt (x := s)).mul_const c).neg.cexp).congr_deriv (by simp; ring)
    have e : ∀ t : ℝ, θ (γ t) = exp (t * c) := fun t => by
      have := is_const_of_deriv_eq_zero (fun s => (d' s).differentiableAt) (fun s => (d' s).deriv) t 0
      simp only [g0, map_one, exp_neg] at this
      simpa [mul_inv_eq_one₀ (exp_ne_zero _)] using this
    obtain ⟨k, hk⟩ := exp_eq_one_iff.1 ((e (2 * Real.pi)).symm.trans (by
      rw [show γ (2 * Real.pi) = 1 from Subtype.ext (by simp [γ]), map_one]))
    have hc : c = k * I := mul_left_cancel₀ (a := ((2 * Real.pi : ℝ) : ℂ)) (by simp) (by rw [hk]; push_cast; ring)
    have K : ∀ v (z : unitary ℂ), chC k v z = θ z := fun v z => by
      have n : ‖z.1‖ = 1 := CStarRing.norm_coe_unitary z
      have : z = γ (arg z) := Subtype.ext (by simpa [n, γ] using (norm_mul_exp_arg_mul_I z).symm)
      rw [chC, n]
      conv_rhs => rw [this, e, hc, mul_left_comm, exp_int_mul]
      rw [← show z.1 = exp (arg z * I) from congrArg Subtype.val this]; simp
    refine ⟨(k, -conj (s / 2)), (k, s / 2), C.qcC _ _, C.qcC _ _, K _, K _, fun t => ?_, fun x hx => C.cjC _ _ hx⟩
    have := CM.realChar_exp 0 s t
    rw [realChar_eq_complexChar] at this
    rw [← this]
    simp [chC, abs_of_pos (Real.exp_pos t), -ofReal_exp]) ha
  exact ⟨fun b => (i b).1, fun b => (i b).2, h⟩
end LocalHarmonicAnalysis.Lr
end
end
