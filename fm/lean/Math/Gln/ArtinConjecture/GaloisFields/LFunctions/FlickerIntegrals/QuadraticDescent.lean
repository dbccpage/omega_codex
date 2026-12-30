import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MirabolicEmbeddings
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.SchwartzAction
open NumberField IsDedekindDomain Matrix Filter Topology Polynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.a5_l5
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.MirabolicRankinSelberg
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] {v : Pl F} {w : Pl k} {n j : ℕ}
  {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {f : Fv F v →+* Fv k w} {δ : Fv k w} {ψ : AddChar (Fv k w) Circle} {c : ℤ}

structure IsQuadraticPairData (f : Fv F v →+* Fv k w) (δ : Fv k w) (ψ : AddChar (Fv k w) Circle) : Prop where
  cont : Continuous f
  dec : ∀ a, ∃ p q, a = f p + δ * f q
  triv : ∀ a, ψ (f a) = 1

def kap (f : Fv F v →+* Fv k w) : GG j v →* GG j w := GeneralLinearGroup.map f

theorem kap_val (g : GG j v) : (kap f g).val = g.val.map f := rfl

theorem kap_emb (h : j ≤ n) (g : GG j v) : kap f (emb h g) = emb h (kap f g) := Units.ext (Matrix.ext fun a b => by
  rw [kap_val, Matrix.map_apply, emb_val, emb_val, upperLeftEmbedMatrix_apply, upperLeftEmbedMatrix_apply]
  split_ifs with e
  · rfl
  · simp [one_apply, apply_ite f])

theorem map_columnUnipotent₂ (h : j < n) (u : Fin j → Fv F v) : kap f (xk h u) = xk h (fun i => f (u i)) :=
  Units.ext (Matrix.ext fun a b => by
    rw [kap_val, Matrix.map_apply, xk_val_eq_xM, xk_val_eq_xM, xM_apply_eq_dite, xM_apply_eq_dite]
    split_ifs with e
    · rfl
    · simp [one_apply, apply_ite f])

theorem kap_cont (hf : Continuous f) : Continuous (kap f : GG j v → GG j w) := by
  have c : Continuous fun g : Matrix (Fin j) (Fin j) (Fv F v) => g.map f := continuous_id.matrix_map hf
  exact Units.continuous_iff.2 ⟨c.comp Units.continuous_val, c.comp Units.continuous_coe_inv⟩

def descendedAddChar (f : Fv F v →+* Fv k w) (δ : Fv k w) (ψ : AddChar (Fv k w) Circle) : AddChar (Fv F v) Circle :=
  ψ.compAddMonoidHom ((AddMonoidHom.mulLeft δ).comp f.toAddMonoidHom)

theorem descendedChar_apply (b : Fv F v) : descendedAddChar f δ ψ b = ψ (δ * f b) := rfl

theorem IsQuadraticPairData.continuous_descendedChar (H : IsQuadraticPairData f δ ψ) (hc : Continuous ψ) : Continuous (descendedAddChar f δ ψ) :=
  hc.comp (continuous_const.mul H.cont)

theorem IsQuadraticPairData.descendedChar_ne_one (H : IsQuadraticPairData f δ ψ) (h1 : ψ ≠ 1) : descendedAddChar f δ ψ ≠ 1 := fun e => h1 <| by
  refine DFunLike.ext _ _ fun a => ?_
  obtain ⟨p, q, rfl⟩ := H.dec a
  rw [AddChar.map_add_eq_mul, H.triv, ← descendedChar_apply, e]
  simp

def deltaColumn (f : Fv F v →+* Fv k w) (δ : Fv k w) (u : Fin j → Fv F v) : Fin j → Fv k w := fun i => δ * f (u i)

theorem IsQuadraticPairData.isSmoothAdditiveFamily_deltaColumn {π : Representation ℂ (GG n w) V} (H : IsQuadraticPairData f δ ψ) (hs : Smooth π) (h : j < n) :
    IsSmoothAdditiveFamily π fun u : Fin j → Fv F v => xk h (deltaColumn f δ u) :=
  ⟨hs, (XD_xk_of_smooth h hs).c.comp (continuous_pi fun i => continuous_const.mul (H.cont.comp (continuous_apply i))),
    fun a b => by
      rw [← columnUnipotent_add]; congr 1; funext i; simp [deltaColumn, mul_add]⟩

theorem kap_emb_mul_xk_dcol_eq (h : j < n) (g : GG j v) (u : Fin j → Fv F v) :
    kap f (emb h.le g) * xk h (deltaColumn f δ u) = xk h (deltaColumn f δ (g.val *ᵥ u)) * kap f (emb h.le g) := by
  rw [kap_emb, embed_mul_columnUnipotent]
  congr 2
  funext i
  simp [deltaColumn, kap_val, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

theorem dcol_dotProduct_eA (u : Fin j → Fv F v) : deltaColumn f δ u ⬝ᵥ eA j (Fv k w) = δ * f (u ⬝ᵥ eA j (Fv F v)) := by
  simp [deltaColumn, dotProduct, eA, Finset.mul_sum, apply_ite f]

theorem dot_f (u : Fin j → Fv F v) : (fun i => f (u i)) ⬝ᵥ eA j (Fv k w) = f (u ⬝ᵥ eA j (Fv F v)) := by
  simp [dotProduct, eA, apply_ite f]

theorem IsQuadraticPairData.col_dec (H : IsQuadraticPairData f δ ψ) (u : Fin j → Fv k w) :
    ∃ a b : Fin j → Fv F v, u = (fun i => f (a i)) + deltaColumn f δ b := by
  choose p q e using fun i => H.dec (u i)
  exact ⟨p, q, funext e⟩

variable (ρ : Representation ℂ (GG n w) V)

def res (f : Fv F v →+* Fv k w) (h : j ≤ n) : Representation ℂ (GG j v) V :=
  ρ.comp ((kap f).comp (emb h))

def one' (v : Pl F) (j : ℕ) : Representation ℂ (GG j v) ℂ := 1

def bil {W : Type} [AddCommGroup W] [Module ℂ W] (D : V →ₗ[ℂ] W) : V →ₗ[ℂ] ℂ →ₗ[ℂ] W :=
  (LinearMap.lsmul ℂ W).flip ∘ₗ D

theorem bil_app {W : Type} [AddCommGroup W] [Module ℂ W] (D : V →ₗ[ℂ] W) (y : V) (a : ℂ) : bil D y a = a • D y := rfl

variable (f ψ)

structure QuadraticDescentStep (hn : j < n) (τ : (Fv F v)ˣ →* Module.End ℂ E) (ℓ : V →ₗ[ℂ] E) : Prop where
  u : Unr τ
  g : ∀ (g : GG j v) y, ℓ (res ρ f hn.le g y) = τ (GeneralLinearGroup.det g) (ℓ y)
  w : ∀ u, IsUnipotentTrivialColumns (j + 1) u → ∀ y, ℓ (ρ u y) = (ψ (supA u.val) : ℂ) • ℓ y
  x : ∀ u : Fin j → Fv F v, ∀ y, ℓ (ρ (kap f (xk hn u)) y) = ℓ y

variable {f ψ ρ}

theorem one_smooth : Smooth (one' v j) := fun y => by simp [one']

theorem res_smooth (H : IsQuadraticPairData f δ ψ) (hs : Smooth ρ) (h : j ≤ n) : Smooth (res ρ f h) :=
  smooth_comp hs _ ((kap_cont H.cont).comp (emb_cont h))

variable {τ : (Fv F v)ˣ →* Module.End ℂ E}

theorem quadraticDescentStep_of_equivariant (hn : j + 1 ≤ n) {D} {fl : V →ₗ[ℂ] ℂ →ₗ[ℂ] E}
    (H : TrilinearFormData (res ρ f hn) (one' v (j + 1)) τ D) (h : IsLocallyDiagonalForm (res ρ f hn) (one' v (j + 1)) D fl)
    (hw : ∀ u, IsUnipotentTrivialColumns (j + 1) u → ∀ y, fl (ρ u y) 1 = (ψ (supA u.val) : ℂ) • fl y 1) :
    QuadraticDescentStep f ψ ρ hn (sc τ) (fl.flip 1) := by
  refine ⟨fun t e => by simp [sc, e, H.u t e], fun g y => ?_, hw, fun u y => ?_⟩
  · have := h.eqv H (eA_vecMul_emb g) y 1
    simp only [res, one', MonoidHom.comp_apply, emb_emb, MonoidHom.one_apply, Module.End.one_apply] at this
    simp only [LinearMap.flip_apply, res, MonoidHom.comp_apply]
    rw [this, emb_det, show GeneralLinearGroup.det (emb _ g) = GeneralLinearGroup.det g from
      Units.ext (emb_det _ g)]; rfl
  · have := h.eqv H (eA_vecMul_xk u) y 1
    simp only [res, one', MonoidHom.comp_apply, emb_xk', MonoidHom.one_apply, Module.End.one_apply] at this
    simp only [LinearMap.flip_apply]
    rw [this, H.u.det (by rw [(uniT_xk _ u).det, norm_one]), (uniT_xk _ u).det]; simp

theorem QuadraticDescentStep.desc (H : IsQuadraticPairData f δ ψ) (h : Cond (descendedAddChar f δ ψ) c) (hs : Smooth ρ) {hn : j + 1 < n} {ℓ : V →ₗ[ℂ] E}
    (S : QuadraticDescentStep f ψ ρ hn τ ℓ) : ∃ D fl, (∀ y a φ, D y a φ = a • ℓ ((H.isSmoothAdditiveFamily_deltaColumn hs hn).act h y φ)) ∧
      IsLocallyDiagonalForm (res ρ f hn.le) (one' v (j + 1)) D fl ∧ TrilinearFormData (res ρ f hn.le) (one' v (j + 1)) τ D ∧
      QuadraticDescentStep f ψ ρ hn.le (sc τ) (fl.flip 1) := by
  let X := H.isSmoothAdditiveFamily_deltaColumn hs hn
  let D := bil ((X.act h).compr₂ ℓ)
  have hD : ∀ y a φ, D y a φ = a • ℓ (X.act h y φ) := fun _ _ _ => rfl
  have HF : TrilinearFormData (res ρ f hn.le) (one' v (j + 1)) τ D := ⟨res_smooth H hs hn.le, one_smooth, S.u, fun g y a φ => by
    rw [hD, hD, map_smul, ← S.g]
    show a • _ = a • ℓ (ρ (kap f (emb hn.le g)) (X.act h y φ))
    rw [X.act_conj h (kap_emb_mul_xk_dcol_eq hn g)]; rfl⟩
  obtain ⟨fl, I⟩ := HF.ex
  have a0 : ∀ (u : Fin (j + 1) → Fv F v) y, fl (ρ (kap f (xk hn u)) y) 1 = fl y 1 := fun u y => by
    obtain ⟨i, p, q⟩ := ((I.ev HF (ρ (kap f (xk hn u)) y) 1).and (I.ev HF y 1)).exists
    have := X.act_conj h (a := 1) (g := kap f (xk hn u)) (fun z => by
      rw [map_columnUnipotent₂, ← columnUnipotent_add, Units.val_one, one_mulVec, add_comm (fun i => f (u i)), columnUnipotent_add]) y (bl (eA (j + 1) (Fv F v)) (-↑i))
    rw [map_one, Module.End.one_apply] at this
    rw [p, q, hD, hD, ← this, S.x]
  have a1 : ∀ u y, fl (ρ (xk hn u) y) 1 = (ψ (u ⬝ᵥ eA _ _) : ℂ) • fl y 1 := fun u y => by
    obtain ⟨a, b, rfl⟩ := H.col_dec u
    rw [columnUnipotent_add, pi_mul, ← map_columnUnipotent₂, a0]
    obtain ⟨i, p, q, r⟩ := ((I.ev HF (ρ (xk hn (deltaColumn f δ b)) y) 1).and ((I.ev HF y 1).and
      (eventually_mul_ballIndicator_eq_smul h (eA _ _) b))).exists
    rw [p, q, hD, hD, X.act_tr, r, map_smul, map_smul]
    simp only [one_smul]
    rw [smul_comm, add_dotProduct, dot_f, dcol_dotProduct_eA, AddChar.map_add_eq_mul, H.triv, one_mul, dotProduct_comm]
    rfl
  refine ⟨D, fl, hD, I, HF, quadraticDescentStep_of_equivariant hn.le HF I fun u hu y => ?_⟩
  obtain ⟨a, u', b, rfl, -⟩ := exists_xk_mul_Yk_succ hn hu
  rw [pi_mul, a1, superdiagonalSum_mul (uniT_xk _ _) b.1, supA_xk_eq_dotProduct, AddChar.map_add_eq_mul, Circle.coe_mul, mul_smul]
  congr 1
  obtain ⟨i, p, q⟩ := ((I.ev HF (ρ u' y) 1).and (I.ev HF y 1)).exists
  rw [p, q, hD, hD, one_smul, one_smul, smul_comm]
  congr 1
  refine X.act_ext h ℓ ((ψ (supA u'.val) : ℂ) • ℓ) (fun z => ?_) _
  have U : UniT (xk hn (deltaColumn f δ z) * u' * (xk hn (deltaColumn f δ z))⁻¹) := ((uniT_xk _ _).mul b.1).mul (uniT_xk _ _).inv
  have := S.w _ (by simpa only [emb_xk', Nat.succ_eq_add_one] using Yk_conj_emb hn b (g := xk (Nat.lt_succ_self _) (deltaColumn f δ z)) (by rwa [emb_xk'])) (ρ (xk hn (deltaColumn f δ z)) y)
  rw [superdiagonalSum_mul ((uniT_xk _ _).mul b.1) (uniT_xk _ _).inv, superdiagonalSum_mul (uniT_xk _ _) b.1, superdiagonalSum_inv (uniT_xk _ _),
    add_neg_cancel_comm, ← pi_mul, inv_mul_cancel_right, pi_mul] at this
  exact this

theorem exists_monic_aeval_mem_radical_coinvariants (hs : Smooth ρ) (hi : Irred ρ) (μ : Fin n → ℤ) {z : GG n w} (h1 : z ∈ (glD w (Fin n)).L μ)
    (h2 : ∀ g ∈ (glD w (Fin n)).L μ, z * g = g * z) : ∃ Q : ℂ[X], Q.Monic ∧
    ∀ y, aeval (ρ z) Q y ∈ cv ρ (unipotentRadicalGL μ (Fv k w)) := by
  let D := glD w (Fin n)
  obtain ⟨Q, a, b⟩ := cen_poly (D.jac_adm (admissible_of_smooth_irreducible_GL w ρ hs hi) (μ := μ) trivial) (D.jac_fg trivial hs (irr_fg hi))
    (z := ⟨z, h1⟩) fun g => Subtype.ext (h2 g.1 g.2)
  refine ⟨Q, a, fun y => (Submodule.Quotient.mk_eq_zero (cv ρ (D.U μ))).1 ?_⟩
  have := map_aeval_of_intertwining (cv ρ (D.U μ)).mkQ (a := ρ z) (b := D.jac ρ μ ⟨z, h1⟩) (fun _ => rfl) Q y
  rwa [b] at this

variable (f ψ ρ) (Λ : V →ₗ[ℂ] ℂ)

def QuadraticRestrictionDescent (hn : j < n) : Prop := ∃ (y0 : V) (Q : ℂ[X]), Q ≠ 0 ∧
  Gd (fun g : GG j v => Λ (res ρ f hn.le g y0)) ∧
  ∀ (E : Type) [AddCommGroup E] [Module ℂ E] τ (ℓ : V →ₗ[ℂ] E), QuadraticDescentStep f ψ ρ hn τ ℓ → ℓ y0 = 0 →
    ∀ y, aeval (τ (unif v)) Q (ℓ y) = 0

variable {f ψ ρ Λ}

theorem quadraticRestrictionDescent_zero (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs : Smooth ρ) (hi : Irred ρ) (hΛ : IsWhittakerFunctionalGL ρ ψ Λ) {y1}
    (e : Λ y1 = 1) (hn : 0 < n) : QuadraticRestrictionDescent f ψ ρ Λ hn := by
  refine ⟨y1, 1, one_ne_zero, ⟨by simp [e, res], fun g => .inr ⟨by
    rw [show g = 1 from Units.ext (Subsingleton.elim _ _)]; simp [e, res], by simp⟩⟩, fun E _ _ τ ℓ S z y => ?_⟩
  rw [map_one, Module.End.one_apply]
  refine GelfandKazhdan.dual_ext fun q => ?_
  obtain ⟨a, ha⟩ := whittaker_functional_unique hc h1 hs hi hΛ (l' := q ∘ₗ ℓ) (fun u hu x => by simp [S.w u (Yk_one_of_uniT hu)])
    (by rintro rfl; simp at e)
  have p := LinearMap.congr_fun ha y
  have r := LinearMap.congr_fun ha y1
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, e, z, map_zero, smul_eq_mul, mul_one] at p r
  rw [p, ← r]; simp

theorem good_quadraticStep (H : IsQuadraticPairData f δ ψ) (hn : j + 1 ≤ n) (hΛ : IsWhittakerFunctionalGL ρ ψ Λ) {y0 i}
    (s : IsCommonLevel (res ρ f hn) (one' v (j + 1)) i y0 1)
    (G : Gd (fun g : GG j v => Λ (res ρ f (Nat.le_of_succ_le hn) g y0))) :
    Gd (fun g : GG (j + 1) v => (bl (eA _ _) (-i)).1 (eA _ _ ᵥ* g.val) * Λ (res ρ f hn g y0)) := by
  refine ⟨?_, fun g => ?_⟩
  · have := G.1
    simp only [map_one, Units.val_one, vecMul_one, ballIndicator_apply, sub_self] at this ⊢
    rw [if_pos (norm_zero.le.trans (residueCard_zpow_pos _).le), one_mul, this]
  beta_reduce
  by_cases b : ‖eA _ _ ᵥ* g.val - eA _ _‖ ≤ qv v ^ (-(i : ℤ))
  swap; · left; rw [ballIndicator_apply, if_neg b, zero_mul]
  obtain ⟨κ, k1, k2⟩ := trK s.1 b
  obtain ⟨g', u, e⟩ := mirabolic_decomposition₂ (p := g * κ⁻¹) (by
    rw [Units.val_mul, ← vecMul_vecMul, ← k2, vecMul_vecMul, ← Units.val_mul]; simp)
  rw [mul_inv_eq_iff_eq_mul] at e
  have s1 : res ρ f hn κ y0 = y0 := (s.2 κ k1).1
  have : ‖g.val.det‖ = ‖g'.val.det‖ := by
    rw [e, Units.val_mul, Units.val_mul, det_mul, det_mul, (uniT_xk _ u).det, emb_det, norm_mul,
      norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ _ k1), one_mul, mul_one]
  rw [ballIndicator_apply, if_pos b, one_mul, this, e]
  simp only [map_mul, Module.End.mul_apply, s1]
  simp only [res, MonoidHom.comp_apply, emb_emb, emb_xk', map_columnUnipotent₂]
  rw [hΛ _ (uniT_xk _ _), supA_xk_eq_dotProduct, dot_f, H.triv, Circle.coe_one, one_mul]
  exact G.2 g'

theorem quadraticRestrictionDescent_succ (H : IsQuadraticPairData f δ ψ) (h : Cond (descendedAddChar f δ ψ) c) (hs : Smooth ρ) (hi : Irred ρ) (hΛ : IsWhittakerFunctionalGL ρ ψ Λ)
    (hn : j + 1 < n) (R : QuadraticRestrictionDescent f ψ ρ Λ hn.le) : QuadraticRestrictionDescent f ψ ρ Λ hn := by
  obtain ⟨y0, Q, Q0, G, K⟩ := R
  obtain ⟨i, s⟩ := (eventually_isCommonLevel (res_smooth H hs hn.le) (one_smooth (v := v)) y0 (1 : ℂ)).exists
  let z := kap f (emb hn.le (tμ (j + 1) v fun _ => 1))
  have zv : z.val = diagonal fun a => if a.val < j + 1 then f (unif v).val else 1 := Matrix.ext fun a b => by
    simp only [z, kap_val, Matrix.map_apply, emb_val, upperLeftEmbedMatrix_apply, tμ, diagonalGL_val, diagonal_apply, one_apply, zpow_one]
    by_cases e : a = b
    · subst e; by_cases l : a.val < j + 1 <;> simp [l]
    · split_ifs <;> simp_all [Fin.ext_iff]
  obtain ⟨P, P1, hP⟩ := exists_monic_aeval_mem_radical_coinvariants hs hi (om n (j + 1)) (z := z) (mem_weightLeviGL.2 fun a b l => by
      rw [zv, diagonal_apply_ne]; rintro rfl; exact l rfl) fun g hg => Units.ext (Matrix.ext fun a b => by
      rw [Units.val_mul, Units.val_mul, zv, diagonal_mul, mul_diagonal]
      by_cases e : om n (j + 1) a = om n (j + 1) b
      · have : a.val < j + 1 ↔ b.val < j + 1 := by
          simp only [om] at e; split_ifs at e <;> simp_all <;> omega
        simp only [this, mul_comm]
      · rw [mem_weightLeviGL.1 hg a b e, mul_zero, zero_mul])
  let X := H.isSmoothAdditiveFamily_deltaColumn hs hn
  refine ⟨X.act h y0 (bl (eA _ _) (-i)), nxt v j P Q, nextPolynomial_ne_zero P1 Q0, ?_, fun E _ _ τ ℓ S z0 y => ?_⟩
  · convert good_quadraticStep H hn.le hΛ s G using 3 with g
    refine X.apply_act_eq_of_eigen h y0 _ (Λ ∘ₗ res ρ f hn.le g) _ fun u _ => ?_
    show Λ (ρ (kap f (emb hn.le g)) (ρ (xk hn (deltaColumn f δ u)) y0)) = _
    rw [← pi_mul, kap_emb_mul_xk_dcol_eq, pi_mul, hΛ _ (uniT_xk _ _), supA_xk_eq_dotProduct, dcol_dotProduct_eA, ← descendedChar_apply, dotProduct_comm,
      dotProduct_mulVec, dotProduct_comm]; rfl
  obtain ⟨D, fl, hD, I, HF, S'⟩ := S.desc H h hs
  have z' : fl y0 1 = 0 := by
    have := I i _ _ s _ fun x => norm_sub_le_of_bl_ne_zero
    rw [hD, z0, schwartzBruhatIntegral_ballIndicator, smul_zero] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (qC _)
  let T := aeval (sc τ (unif v)) Q
  let B1 := T ∘ₗ ℓ
  have kd : ∀ u y, B1 (ρ (xk hn (deltaColumn f δ u)) y) = B1 y := fun u y => X.kill h B1
    (fun y φ e => by
      have h0 := I.zero HF T (comm_aeval Q) (fun y a => by
        have hl : fl y a = a • fl y 1 := by rw [← map_smul, smul_eq_mul, mul_one]
        rw [hl, map_smul]
        exact smul_eq_zero_of_right _ (K E _ (fl.flip 1) S' z' y)) y 1 φ e
      rw [hD, one_smul] at h0
      exact h0) u y
  have k1 : ∀ u y, B1 (ρ (xk hn u) y) = B1 y := fun u y => by
    obtain ⟨a, b, rfl⟩ := H.col_dec u
    rw [columnUnipotent_add, pi_mul, ← map_columnUnipotent₂]
    exact (congrArg T (S.x a _)).trans (kd b y)
  rw [aeval_nxt_apply]
  have cm : ∀ y, B1 (ρ z y) = τ (GeneralLinearGroup.det (tμ (j + 1) v fun _ => 1)) (B1 y) := fun y => by
    show T (ℓ _) = _
    rw [show ρ z = res ρ f hn.le (tμ (j + 1) v fun _ => 1) from rfl, S.g, ← Module.End.mul_apply,
      (comm_aeval Q _).eq]; rfl
  rw [show aeval (sc τ (unif v)) Q (ℓ y) = B1 y from rfl, ← map_aeval_of_intertwining B1 cm]
  refine coinvariantsKer_le₂ (S := LinearMap.ker B1) (fun u hu ξ => ?_) (hP y)
  obtain ⟨a, u', b, b', rfl⟩ := rad_dec hn hu
  rw [LinearMap.mem_ker, map_sub, pi_mul, k1]
  simp [B1, S.w u' b, b']

theorem quadraticRestrictionDescent_all (H : IsQuadraticPairData f δ ψ) (h : Cond (descendedAddChar f δ ψ) c) (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs : Smooth ρ)
    (hi : Irred ρ) (hΛ : IsWhittakerFunctionalGL ρ ψ Λ) {y1} (e : Λ y1 = 1) (j : ℕ) : ∀ hn : j < n, QuadraticRestrictionDescent f ψ ρ Λ hn := by
  induction j with
  | zero => exact fun hn => quadraticRestrictionDescent_zero hc h1 hs hi hΛ e hn
  | succ j ih => exact fun hn => quadraticRestrictionDescent_succ H h hs hi hΛ hn (ih _)

theorem exists_annihilating_poly_of_equivariant_form {n : ℕ} {ρ : Representation ℂ (GG (j + 1) w) V} (H : IsQuadraticPairData f δ ψ) (hs : Smooth ρ) (hi : Irred ρ)
    (hΛ : IsWhittakerFunctionalGL ρ ψ Λ) (R : QuadraticRestrictionDescent f ψ ρ Λ (Nat.lt_succ_self j)) : ∃ (y0 : V) (φ0 : SchwartzBruhatSpace (j + 1) v) (Q : ℂ[X]), Q ≠ 0 ∧
      Gd (fun g : GG (j + 1) v => Λ (ρ (kap f g) y0) * φ0.1 (eA _ _ ᵥ* g.val)) ∧
      ∀ (E : Type) [AddCommGroup E] [Module ℂ E] τ (D : V →ₗ[ℂ] SchwartzBruhatSpace (j + 1) v →ₗ[ℂ] E), Unr τ →
        (∀ g y φ, D (ρ (kap f g) y) (opM g φ) = τ (GeneralLinearGroup.det g) (D y φ)) →
        D y0 φ0 = 0 → ∀ y φ, aeval (τ (unif v)) Q (D y φ) = 0 := by
  obtain ⟨y0, Q, Q0, G, K⟩ := R
  obtain ⟨i, s⟩ := (eventually_isCommonLevel (res_smooth H hs le_rfl) (one_smooth (v := v)) y0 (1 : ℂ)).exists
  let t : GG (j + 1) v := tμ _ v fun _ => 1
  have zv : (kap f t).val = diagonal fun _ => f (unif v).val := by
    simp [t, kap_val, tμ, diagonalGL_val, diagonal_map]
  obtain ⟨P, P1, hP⟩ := cen_poly (admissible_of_smooth_irreducible_GL w ρ hs hi) (irr_fg hi) (z := kap f t) fun g => Units.ext (by
    rw [Units.val_mul, Units.val_mul, zv]; exact (scalar_commute _ (mul_comm _) g.val).eq)
  refine ⟨y0, bl (eA _ _) (-i), nxt v j P Q, nextPolynomial_ne_zero P1 Q0, ?_, fun E _ _ τ D0 hu he z0 y φ => ?_⟩
  · have := good_quadraticStep H le_rfl hΛ s G
    simp only [res, MonoidHom.comp_apply, emb_self] at this
    simpa only [mul_comm] using this
  let D := bil D0
  have HF : TrilinearFormData (res ρ f le_rfl) (one' v (j + 1)) τ D := ⟨res_smooth H hs le_rfl, one_smooth, hu, fun g y a φ => by
    simp only [D, bil_app, LinearMap.smul_apply, res, one', MonoidHom.comp_apply, emb_self, MonoidHom.one_apply,
      Module.End.one_apply, he, map_smul]⟩
  obtain ⟨fl, I⟩ := HF.ex
  have S := quadraticDescentStep_of_equivariant (ψ := ψ) le_rfl HF I (fun u hu y => by simp [eq_one_of_Yk_of_le hu le_rfl])
  have z' : fl y0 1 = 0 := by
    have := I i _ _ s _ fun x => norm_sub_le_of_bl_ne_zero
    rw [show D y0 1 _ = _ from one_smul _ _, z0, schwartzBruhatIntegral_ballIndicator] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (qC _)
  let T := aeval (sc τ (unif v)) Q
  have i0 : (ind (j + 1) v 0).1 0 = 1 := if_pos (norm_zero.le.trans (residueCard_zpow_pos _).le)
  have k1 : ∀ y φ, T (D0 y φ) = φ.1 0 • T (D0 y (ind _ v 0)) := fun y φ => by
    rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub, ← map_sub]
    have h0 := I.zero HF T (comm_aeval Q) (fun y a => by
      have hl : fl y a = a • fl y 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      rw [hl, map_smul]
      exact smul_eq_zero_of_right _ (K E _ (fl.flip 1) S z' y)) y 1 (φ - φ.1 0 • ind (j + 1) v 0)
      (by show φ.1 0 - φ.1 0 * (ind (j + 1) v 0).1 0 = 0; rw [i0, mul_one, sub_self])
    simpa [D, bil_app] using h0
  rw [aeval_nxt_apply, k1, map_smul]
  let B1 : V →ₗ[ℂ] E := T ∘ₗ D0.flip (ind (j + 1) v 0)
  refine smul_eq_zero_of_right _ ?_
  rw [show T (D0 y _) = B1 y from rfl, ← map_aeval_of_intertwining B1 (a := ρ (kap f t)) (fun y => ?_), hP, LinearMap.zero_apply,
    map_zero]
  have := k1 (ρ (kap f t) y) (opM t (ind _ v 0))
  rw [he, leviOperator_apply, zero_vecMul, i0, one_smul, ← Module.End.mul_apply, (comm_aeval Q _).eq] at this
  exact this.symm

end ArtinGaloisProofs.a5_l5
