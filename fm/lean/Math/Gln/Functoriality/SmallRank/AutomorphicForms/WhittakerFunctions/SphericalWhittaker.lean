import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.CasselmanShalika
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph LocalHarmonicAnalysis.GelfandKazhdan AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding ext GG
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {ρ : Rp (GLv (Fin n) v)} {α : Fin n → ℂ} {W : GLv (Fin n) v → ℂ}
theorem hecke_ne (h : HeckeM ρ α) (i) : α i ≠ 0 := by
  obtain ⟨-, z, -, e⟩ := h
  rw [e]; exact residueCardNegPow_ne_zero _
theorem ind_fix {z : Fin n → ℂ} {f} (hf : f ∈ AutomorphicComparison.ParabolicInducedSpace (borel n) (fun _ => triv (GLv _ v)) z)
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k f = f) (g) : f g = iwasawaSphericalFunction (fun a => (qv v : ℂ) ^ (-z a)) g • f 1 := by
  obtain ⟨u, μ, k, a, b, rfl⟩ := iwasawa_GL g
  obtain ⟨l, hl⟩ := (borel n).exists_hasLeviComponent (p := u * tμ n v μ) fun x y l => by
    have l : y < x := l
    simp [tμ, diagonalGL_val, mul_diagonal, b x y l.le, one_apply_ne l.ne']
  have := (AutomorphicComparison.mem_parabolicInducedSpace.1 hf).2 l _ 1 hl
  have e : ∀ i : Fin n, (u * tμ n v μ).val i i = (unif v ^ μ i).val := fun i => by
    simp [tμ, diagonalGL_val, mul_diagonal, b i i le_rfl]
  have e' : ∀ i : Fin n, (((qv v : ℝ) : ℂ) ^ (z i + rhoB n i)) ^ (-μ i) =
      ↑(qv v ^ (-(((n : ℝ) - 1) / 2 - i) * ↑(μ i))) * ((qv v : ℂ) ^ (-z i)) ^ μ i := fun i => by
    rw [Complex.ofReal_cpow (residueCard_pos₃ v).le, ← Complex.cpow_int_mul, ← Complex.cpow_int_mul,
      ← Complex.cpow_add _ _ qc0, rhoB]
    congr 1; push_cast; ring
  rw [show f (u * tμ n v μ * k) = f (u * tμ n v μ * 1) by rw [mul_one]; exact congrFun (hK k a) _, this,
    isPhi_iwasawaSphericalFunction _ _ _ _ a b, δnh, Complex.ofReal_prod, ← prod_mul_distrib]
  refine congrArg₂ (· • ·) (prod_congr rfl fun i _ => ?_) (LinearMap.congr_fun PiTensorProduct.map_one _)
  beta_reduce
  have U : Subsingleton ((borel n).B i) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  rw [det_eq_elem_of_subsingleton _ (⟨i, rfl⟩ : (borel n).B i), ← hl.2,
    e i]
  rw [norm_unif_zpow, LA.zpow_cpow, show (borel n).rho i = rhoB n i from Lc.rho_borel i]
  exact e' i
theorem hecke_eig (hs : Smooth ρ.π) (h : HeckeM ρ α) {y} (hy : ∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k y = y) (l : ρ.Y →ₗ[ℂ] ℂ) (T) :
    ∫ k : IntegralGLSubgroup v (Fin n), l (ρ.π (k.1 * tμ n v (ind T)) y) ∂normalizedHaar _ Set.univ = HeckeFormulaConstant v T * es T.card α * l y := by
  obtain ⟨-, z, ⟨A, a1, a2, S, s1, s2⟩, e⟩ := h
  obtain rfl : α = fun a => (qv v : ℂ) ^ (-z a) := funext e
  let D : AD a2.rep (IntegralGLSubgroup v (Fin n)) fun _ => 1 := ⟨fun f => by
    simpa [Subtype.ext_iff, FSmooth] using AutomorphicComparison.smooth_of_mem_parabolicInducedSpace f.1 (a1 f.2), integralGLSubgroup_compact, chr_one _⟩
  obtain ⟨f, hf, rfl⟩ : y ∈ A.map S := s1 ▸ Submodule.mem_top
  have fx : ∀ x : A, ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (av D x).1 = (av D x).1 := fun x k hk => by
    simpa [Subtype.ext_iff] using smul_action_average D hk x
  obtain ⟨f', e1, e2⟩ : ∃ f' : A, S f' = S f ∧ ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k f'.1 = f'.1 :=
    ⟨av D ⟨f, hf⟩, map_average_eq_of_forall D (S ∘ₗ A.subtype) fun k hk => by simpa [s2 k f hf] using hy k hk, fx _⟩
  rw [← e1]
  have k1 : (av D (a2.rep (tμ n v (ind T)) f')).1 = (HeckeFormulaConstant v T * es T.card fun a => (qv v : ℂ) ^ (-z a)) • f'.1 := by
    funext g
    rw [ind_fix (a1 (av D _).2) (fx _), Pi.smul_apply, ind_fix (a1 f'.2) e2 g, smul_comm]
    congr 1
    refine dual_ext fun ℓ => ?_
    rw [show ℓ ((av D _).1 1) = _ from linear_av_eq_integral D _ (ℓ ∘ₗ LinearMap.proj 1 ∘ₗ A.subtype), map_smul, smul_eq_mul,
      ← (isPhi_iwasawaSphericalFunction (v := v) _).hecke, ← integral_mul_const]
    congr 1; funext k
    simp only [one_mul, LinearMap.comp_apply, Submodule.subtype_apply, IsRightInvariantSpace.rep_val, LinearMap.proj_apply, rt]
    rw [ind_fix (a1 f'.2) e2, map_smul, smul_eq_mul]
  have := linear_av_eq_integral D (a2.rep (tμ n v (ind T)) f') (l ∘ₗ S ∘ₗ A.subtype)
  simp only [one_mul, LinearMap.comp_apply, Submodule.subtype_apply, IsRightInvariantSpace.rep_val, k1, map_smul, smul_eq_mul] at this
  rw [this]
  congr 1; funext k
  rw [s2 _ _ (a2 _ _ f'.2), s2 _ _ f'.2, map_mul]; rfl
theorem cs_K (h : IsCasselmanShalika ψ α W) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) (g) : W (g * k) = W g := by
  obtain ⟨u, μ, k', a, b, rfl⟩ := iwasawa_GL g
  rw [mul_assoc, h _ _ _ (mul_mem a hk) b, h _ _ _ a b]
theorem isCasselmanShalika_rightTranslate (h : IsCasselmanShalika ψ α W) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : rt k W = W := funext (cs_K h hk)
theorem cs_N (h : IsCasselmanShalika ψ α W) {u} (hu : UniT u) (g) : W (u * g) = ψ (supA u.val) * W g := by
  obtain ⟨u', μ, k', a, b, rfl⟩ := iwasawa_GL g
  rw [← mul_assoc, ← mul_assoc, h _ _ _ a (hu.mul b), h _ _ _ a b, superdiagonalSum_mul hu b, AddChar.map_add_eq_mul]
  push_cast; ring
theorem superdiagSum_one₂ : supA (1 : GLv (Fin n) v).val = 0 := by
  have := superdiagonalSum_mul (UniT.one (ι := Fin n) (A := Fv F v)) UniT.one
  rw [mul_one] at this; exact left_eq_add.1 this
theorem cs_t (h : IsCasselmanShalika ψ α W) (μ) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : W (tμ n v μ * k) = δnh v μ * dominantSchur μ α := by
  have := h 1 μ k hk UniT.one
  rw [one_mul, superdiagSum_one₂] at this
  simp [this, dominantSchur]
theorem cs_k (h : IsCasselmanShalika ψ α W) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : W k = 1 := by
  simpa [δnh_zero, dominantSchur, show Antitone (0 : Fin n → ℤ) from antitone_const,
    show schur (0 : Fin n → ℤ) α = 1 from schur_zero α] using cs_t h 0 hk
theorem cs_one (h : IsCasselmanShalika ψ α W) : W 1 = 1 := cs_k h (one_mem _)
theorem cs_cont (h : IsCasselmanShalika ψ α W) : Continuous W :=
  (smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open, fun k hk => isCasselmanShalika_rightTranslate h hk⟩ : FSmooth W).isLocallyConstant.continuous
theorem cs_of (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, W (g * k) = W g) (hN : ∀ u, UniT u → ∀ g, W (u * g) = ψ (supA u.val) * W g)
    (h : ∀ μ, W (tμ n v μ) = δnh v μ * dominantSchur μ α) : IsCasselmanShalika ψ α W := fun u μ k a b => by
  rw [hK k a, hN u b, h, dominantSchur]; split_ifs <;> simp
theorem hecke_cs (hs : Smooth ρ.π) (h : HeckeM ρ α) (hψ : Unram v ψ) {Λ} (hΛ : IsWhittakerFunctionalGL ρ.π ψ Λ) {y}
    (hy : ∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k y = y) (hW : IsCasselmanShalika ψ α W) (g) : Λ (ρ.π g y) = Λ y * W g := by
  obtain ⟨u, μ, k, a, b, rfl⟩ := iwasawa_GL g
  have := shintani hψ (hecke_ne h) (W := fun g => Λ (ρ.π g y)) (fun k hk g => by rw [map_mul, Module.End.mul_apply, hy k hk])
    (fun u hu g => by rw [map_mul, Module.End.mul_apply, hΛ u hu])
    (fun T g => by simpa using hecke_eig hs h hy (Λ ∘ₗ ρ.π g) T) μ
  rw [mul_assoc, cs_N hW b, cs_t hW _ a, map_mul, Module.End.mul_apply, hΛ u b, map_mul, Module.End.mul_apply, hy k a, this]
  simp; ring
theorem eq_zero_of_whittakerFunctional_eq_zero {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GLv (Fin n) v) V} {Λ} (S : WhittakerFunctionalData π ψ Λ) {y}
    (h : ∀ g, Λ (π g y) = 0) : y = 0 := by
  let A : Submodule ℂ V := ⨅ g, LinearMap.ker (Λ ∘ₗ π g)
  have mA : ∀ {y}, y ∈ A ↔ ∀ g, Λ (π g y) = 0 := by simp [A]
  rcases S.i.2 A (fun g y hy => mA.2 fun x => by simpa using mA.1 hy (x * g)) with e | e
  · exact (Submodule.eq_bot_iff _).1 e y (mA.2 h)
  · exact (S.ne (LinearMap.ext fun x => by simpa using mA.1 (e ▸ Submodule.mem_top : x ∈ A) 1)).elim
theorem sph_vec {Λ} (S : WhittakerFunctionalData ρ.π ψ Λ) (h : HeckeM ρ α) (hψ : Unram v ψ) :
    ∃ y, (∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k y = y) ∧ IsCasselmanShalika ψ α (Wf ρ.π Λ y) := by
  obtain ⟨y, y0, hy⟩ := h.1
  obtain ⟨W, hW⟩ := exists_isCasselmanShalika hψ α
  have e := hecke_cs S.s h hψ S.w hy hW
  have : Λ y ≠ 0 := fun z => y0 (eq_zero_of_whittakerFunctional_eq_zero S fun g => by rw [e, z, zero_mul])
  refine ⟨(Λ y)⁻¹ • y, fun k hk => by rw [map_smul, hy k hk], ?_⟩
  rwa [show Wf ρ.π Λ ((Λ y)⁻¹ • y) = W from funext fun g => by simp [Wf, e, this]]
theorem sph_cs (g : ρ.Good) (h : HeckeM ρ α) (hc : Continuous ψ) (hψ : Unram v ψ) (w : Generic ρ ψ) :
    ∃ W ∈ Wh ρ ψ, IsCasselmanShalika ψ α W := by
  obtain ⟨Λ, S⟩ := exists_whittakerFunctionalData_of_generic hc (fun e => let ⟨x, _, h⟩ := hψ.2; h (by simp [e])) g w
  obtain ⟨y, -, a⟩ := sph_vec S h hψ
  exact ⟨_, S.wh.2 ⟨y, rfl⟩, a⟩
theorem sgn_sph (g : ρ.Good) (s : ρ.Sph) : centralCharacterNegOne ρ = 1 := by
  obtain ⟨c, hc⟩ := GelfandKazhdan.schur (admissible_of_smooth_irreducible_GL v _ g.1 g.2) g.2 (ρ.π (GeneralLinearGroup.scalar _ (-1))) fun a x => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, GeneralLinearGroup.scalar_commute]
  have : ρ.π (GeneralLinearGroup.scalar _ (-1)) = centralCharacterNegOne ρ • 1 := Classical.epsilon_spec
    (p := fun c : ℂ => ρ.π (GeneralLinearGroup.scalar _ (-1)) = c • 1)
    ⟨c, by ext x; simpa using hc x⟩
  obtain ⟨y, y0, hy⟩ := s
  have e := hy (GeneralLinearGroup.scalar _ (-1)) (mem_integralGLSubgroup.2 ⟨fun a b => by
    by_cases e : a = b <;> simp [e], fun a b => by rw [← map_inv]; by_cases e : a = b <;> simp [e]⟩)
  rw [this] at e
  exact smul_left_injective ℂ y0 (by simpa using e)
theorem unram_inv (h : Unram v ψ) : Unram v ψ⁻¹ :=
  ⟨fun x hx => by rw [AddChar.inv_apply, h.1 _ (by rwa [norm_neg])], let ⟨x, a, b⟩ := h.2
    ⟨-x, by rwa [norm_neg], by rwa [AddChar.inv_apply, neg_neg]⟩⟩
theorem inverseTranspose_mem_integralGL₂ {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : invTranspose k ∈ IntegralGLSubgroup v (Fin n) :=
  mem_integralGLSubgroup.2 ⟨fun a b => (mem_integralGLSubgroup.1 hk).2 b a, fun a b => (mem_integralGLSubgroup.1 hk).1 b a⟩
theorem tilde_eq (W : GLv (Fin n) v → ℂ) (g) : tilde W g = W (Jn n _ * invTranspose g) := by
  rw [tilde, toGL_eq (M := (g⁻¹).valᵀ) (g := invTranspose g) rfl]
theorem cs_tilde (h : IsCasselmanShalika ψ α W) (h0 : ∀ i, α i ≠ 0) : IsCasselmanShalika ψ⁻¹ α⁻¹ (tilde W) := by
  refine cs_of (fun k hk g => by rw [tilde_eq, tilde_eq, inverseTranspose_mul₃, ← mul_assoc, cs_K h (inverseTranspose_mem_integralGL₂ hk)]) (fun u hu g => by
    rw [tilde_eq, tilde_eq, inverseTranspose_mul₃, ← mul_assoc, show Jn n _ * invTranspose u = starGL u * Jn n _ by
      rw [starGL_eq, mul_assoc _ (Jn n _), Jn_mul_self_eq_one, mul_one], mul_assoc, cs_N h hu.star, superdiagonalSum_starGL hu,
      AddChar.inv_apply]) fun μ => ?_
  have e : Jn n (Fv F v) * invTranspose (tμ n v μ) = tμ n v ((-μ) ∘ Fin.revPerm) * Jn n _ := by
    rw [show invTranspose (tμ n v μ) = tμ n v (-μ) from Units.ext (by rw [tμ_neg]; simp [invTranspose, tμ, ← diagonalGL_inv₃, diagonalGL_val])]
    ext a b
    simp [tμ, diagonalGL_val, Jn_val, mul_diagonal, diagonal_mul]
    split_ifs with e <;> simp [e]
  rw [tilde_eq, e, cs_t h _ Jn_mem_integralGL, δnh_rev, show δnh v (-μ) = (δnh v μ)⁻¹ from eq_inv_of_mul_eq_one_left (by
    rw [← δnh_add, neg_add_cancel, δnh_zero]), inv_inv, dominantSchur, dominantSchur]
  have : Antitone ((-μ) ∘ Fin.revPerm) ↔ Antitone μ := ⟨fun a i j l => by
    simpa using a (Fin.rev_le_rev.2 l), fun a i j l => neg_le_neg (a (Fin.rev_le_rev.2 l))⟩
  simp only [this]
  split_ifs with a
  · exact congrArg _ (inSchurDual n μ α a h0).1
  · rfl
end RankinSelbergTheory
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.GelfandKazhdan AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem whittaker_apply_neg_one {v : Pl K} {ρ : Rp (GLv (Fin n) v)} {ψ W} (g : ρ.Good) (h : W ∈ Wh ρ ψ) :
    W (GeneralLinearGroup.scalar _ (-1)) = centralCharacterNegOne ρ * W 1 := by
  obtain ⟨c, hc⟩ := GelfandKazhdan.schur (admissible_of_smooth_irreducible_GL v _ g.1 g.2) g.2 (ρ.π (GeneralLinearGroup.scalar _ (-1))) fun a x => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, GeneralLinearGroup.scalar_commute]
  have : ρ.π (GeneralLinearGroup.scalar _ (-1)) = centralCharacterNegOne ρ • 1 := Classical.epsilon_spec
    (p := fun c : ℂ => ρ.π (GeneralLinearGroup.scalar _ (-1)) = c • 1) ⟨c, by ext x; simpa using hc x⟩
  obtain ⟨Λ, -, y, rfl⟩ := h
  simp [this]
end RankinSelbergTheory
end
end
section
open NumberField Matrix Filter Topology Finset
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.SphericalWhittaker
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem ex_T (v : Pl F) (m : ℕ) : ∃ T : Finset (Fv F v), (T.card : ℝ) = qv v ^ m ∧ (∀ r ∈ T, ‖r‖ ≤ 1) ∧
    (∀ r ∈ T, ∀ r' ∈ T, ‖r - r'‖ ≤ (qv v)⁻¹ ^ m → r = r') ∧ ∀ x, ‖x‖ ≤ 1 → ∃ r ∈ T, ‖x - r‖ ≤ (qv v)⁻¹ ^ m := by
  obtain ⟨R, r0, r1, r2, r3⟩ := exists_reps v
  have q := residueCard_pos₃ v
  have q1 : (qv v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)
  induction m with
  | zero => exact ⟨{0}, by simp, by simp, by simp, fun x hx => ⟨0, by simp, by simpa using hx⟩⟩
  | succ m ih =>
    obtain ⟨T, t0, t1, t2, t3⟩ := ih
    have nm (x : Fv F v) : ‖(unif v).val * x‖ = (qv v)⁻¹ * ‖x‖ := by rw [norm_mul, norm_unif]
    have sm (x : Fv F v) (h : ‖x‖ ≤ 1) : ‖(unif v).val * x‖ < 1 := by
      rw [nm]; exact (mul_le_of_le_one_right (by positivity) h).trans_lt q1
    have key : ∀ p ∈ R ×ˢ T, ∀ p' ∈ R ×ˢ T, ‖p.1 + (unif v).val * p.2 - (p'.1 + (unif v).val * p'.2)‖ ≤ (qv v)⁻¹ ^ (m + 1) →
        p = p' := fun p hp p' hp' h => by
      obtain ⟨a, b⟩ := mem_product.1 hp
      obtain ⟨a', b'⟩ := mem_product.1 hp'
      have e : p.1 = p'.1 := r2 _ a _ a' (by
        rw [show p.1 - p'.1 = p.1 + (unif v).val * p.2 - (p'.1 + (unif v).val * p'.2) + (unif v).val * (p'.2 - p.2) by ring]
        exact norm_add_lt_of_lt_local (h.trans_lt (pow_lt_one₀ (by positivity) q1 m.succ_ne_zero)) (sm _ (norm_sub_le_of_le_local (t1 _ b') (t1 _ b))))
      rw [e, add_sub_add_left_eq_sub, ← mul_sub, nm, pow_succ'] at h
      exact Prod.ext e (t2 _ b _ b' (le_of_mul_le_mul_left h (by positivity)))
    refine ⟨(R ×ˢ T).image fun p => p.1 + (unif v).val * p.2, ?_, ?_, ?_, fun x hx => ?_⟩
    · rw [card_image_of_injOn fun p hp p' hp' e => key p hp p' hp' (by simp only [e, sub_self, norm_zero]; positivity),
        card_product, Nat.cast_mul, r0, t0, pow_succ']
    · simp only [mem_image]
      rintro _ ⟨p, hp, rfl⟩
      exact norm_add_le_of_le_local (r1 _ (mem_product.1 hp).1) (sm _ (t1 _ (mem_product.1 hp).2)).le
    · simp only [mem_image]
      rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ h
      rw [key p hp p' hp' h]
    · obtain ⟨r, hr, h1⟩ := r3 x hx
      rw [norm_lt_one_iff] at h1
      have e : x - r = (unif v).val * (((unif v)⁻¹).val * (x - r)) := by simp
      obtain ⟨t, ht, h2⟩ := t3 (((unif v)⁻¹).val * (x - r)) (by
        rw [e, nm] at h1; exact (mul_le_iff_le_one_right (by positivity)).1 h1)
      refine ⟨_, mem_image_of_mem _ (mem_product.2 ⟨hr, ht⟩ : (r, t) ∈ R ×ˢ T), ?_⟩
      rw [← sub_sub, e, ← mul_sub, nm, pow_succ']; gcongr
def TT (v : Pl F) (m : ℕ) : Finset (Fv F v) := (ex_T v m).choose
def IsHermiteNormalForm (μ : Fin n → ℕ) (h : GLv (Fin n) v) : Prop := (∀ a b, b < a → h.val a b = 0) ∧
  (∀ a, h.val a a = (unif v).val ^ μ a) ∧ ∀ a b, a < b → h.val a b ∈ TT v (μ a)
abbrev SU (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
def hM (μ : Fin n → ℕ) (x : SU n → Fv F v) : Matrix (Fin n) (Fin n) (Fv F v) :=
  of fun a b => if h : a < b then x ⟨(a, b), h⟩ else if a = b then (unif v).val ^ μ a else 0
theorem blockTriangular_hM (μ) (x : SU n → Fv F v) : (hM μ x).BlockTriangular id := fun a b h => by
  have h : b < a := h
  simp [hM, h.not_gt, h.ne']
def hG (μ : Fin n → ℕ) (x : SU n → Fv F v) : GLv (Fin n) v := GeneralLinearGroup.mkOfDetNeZero (hM μ x) (by
  rw [det_of_upperTriangular (blockTriangular_hM μ x)]; exact prod_ne_zero_iff.2 fun a _ => by simp [hM])
def HeckeCosetRepresentatives₆ (v : Pl F) (μ : Fin n → ℕ) : Finset (GLv (Fin n) v) := (Fintype.piFinset fun p : SU n => TT v (μ p.1.1)).image (hG μ)
theorem mem_Hs {μ : Fin n → ℕ} {h : GLv (Fin n) v} : h ∈ HeckeCosetRepresentatives₆ v μ ↔ IsHermiteNormalForm μ h := by
  simp only [HeckeCosetRepresentatives₆, mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨blockTriangular_hM μ x, fun a => by simp [hG, hM], fun a b h => by simpa [hG, hM, h] using hx ⟨(a, b), h⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun p => h.val p.1.1 p.1.2, fun p => h3 _ _ p.2, Units.ext (Matrix.ext fun a b => ?_)⟩
    rcases lt_trichotomy a b with l | rfl | l
    · simp [hG, hM, l]
    · simp [hG, hM, h2]
    · simp [hG, hM, l.not_gt, l.ne', h1 _ _ l]
theorem card_Hs (μ : Fin n → ℕ) : ((HeckeCosetRepresentatives₆ v μ).card : ℝ) = ∏ a : Fin n, (qv v ^ (n - 1 - a)) ^ μ a := by
  rw [HeckeCosetRepresentatives₆, card_image_of_injective _ fun x y e => funext fun p => by
    simpa [hG, hM, p.2] using congrArg (fun g : GLv (Fin n) v => g.val p.1.1 p.1.2) e, Fintype.card_piFinset]
  push_cast
  simp only [TT, (ex_T v _).choose_spec.1]
  rw [← prod_subtype (univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp) fun p => qv v ^ μ p.1, prod_filter,
    Fintype.prod_prod_type]
  refine prod_congr rfl fun a _ => ?_
  dsimp only
  rw [← prod_filter, filter_lt_eq_Ioi, prod_const, Fin.card_Ioi, ← pow_mul, ← pow_mul, mul_comm]
theorem norm_uniformizer_pow₅ (m : ℕ) : ‖(unif v).val ^ m‖ = (qv v)⁻¹ ^ m := by rw [norm_pow, norm_unif]
theorem inv_residueCard_pow_le_one (m : ℕ) : (qv v)⁻¹ ^ m ≤ 1 := pow_le_one₀ (inv_pos.2 (residueCard_pos₃ v)).le (inv_le_one_of_one_le₀ (one_lt_residueCard₇ v).le)
variable {μ μ' : Fin n → ℕ} {h h' : GLv (Fin n) v}
theorem IsHermiteNormalForm.int (H : IsHermiteNormalForm μ h) : IsIntegralMatrix₃ v h.val := fun a b => by
  rcases lt_trichotomy a b with l | rfl | l
  · exact (ex_T v _).choose_spec.2.1 _ (H.2.2 a b l)
  · rw [H.2.1, norm_uniformizer_pow₅]; exact inv_residueCard_pow_le_one _
  · simp [H.1 _ _ l]
theorem IsHermiteNormalForm.dec (H : IsHermiteNormalForm μ h) : ∃ u, UniT u ∧ h = u * tμ n v fun a => μ a := by
  refine ⟨h * (tμ n v fun a => μ a)⁻¹, fun a b l => ?_, by simp⟩
  rw [tμ, ← diagonalGL_inv₃, Units.val_mul, diagonalGL_val, mul_diagonal]
  rcases l.eq_or_lt with rfl | l
  · simp [H.2.1]
  · simp [H.1 _ _ l, l.ne']
theorem IsHermiteNormalForm.det (H : IsHermiteNormalForm μ h) : ‖h.val.det‖ = (qv v)⁻¹ ^ ∑ a, μ a := by
  rw [det_of_upperTriangular H.1, norm_prod, ← prod_pow_eq_pow_sum]; simp only [H.2.1, norm_uniformizer_pow₅]
theorem IsHermiteNormalForm.uniq (H : IsHermiteNormalForm μ h) (H' : IsHermiteNormalForm μ' h') (hk : h⁻¹ * h' ∈ IntegralGLSubgroup v (Fin n)) : μ = μ' ∧ h = h' := by
  obtain ⟨u, a, e⟩ := H.dec
  obtain ⟨u', a', e'⟩ := H'.dec
  obtain rfl : μ = μ' := funext fun i => Nat.cast_injective (R := ℤ) (congrFun (iwasawa_unique a a' hk (one_mem _)
    (by rw [← e, ← e']; simp)) i)
  refine ⟨rfl, ?_⟩
  generalize hkk : h⁻¹ * h' = k at hk
  obtain rfl : h' = h * k := by rw [← hkk]; simp
  have t : k.val.BlockTriangular id := by
    rw [← hkk]; refine BlockTriangular.mul ?_ H'.1
    rw [coe_units_inv]; exact blockTriangular_inv_of_blockTriangular H.1
  suffices k = 1 by simp [this]
  refine Units.ext (Matrix.ext fun a j => ?_)
  induction a using WellFoundedGT.induction with
  | _ a ih =>
  have s : (h * k).val a j = (unif v).val ^ μ a * (k.val a j - (1 : Matrix _ _ (Fv F v)) a j) + h.val a j := by
    have : (h * k).val a j - (h.val * 1 : Matrix _ _ (Fv F v)) a j = ∑ l, h.val a l * (k.val l j - (1 : Matrix _ _ (Fv F v)) l j) := by
      simp only [Units.val_mul, mul_apply, mul_sub, sum_sub_distrib]
    rw [sum_eq_single a (fun l _ hl => by
      rcases lt_or_gt_of_ne hl with l' | l'
      · rw [H.1 _ _ l', zero_mul]
      · rw [ih l l']; simp) (by simp), H.2.1, mul_one] at this
    linear_combination this
  have z : (h * k).val a j = h.val a j := by
    rcases lt_trichotomy a j with l | rfl | l
    · refine (ex_T v _).choose_spec.2.2.1 _ (H'.2.2 a j l) _ (H.2.2 a j l) ?_
      rw [s, add_sub_cancel_right, norm_mul, norm_uniformizer_pow₅, one_apply_ne l.ne, sub_zero]
      exact mul_le_of_le_one_right (by have := residueCard_pos₃ v; positivity) ((mem_integralGL_iff_norm_det.1 hk).1 a j)
    · rw [H.2.1, H'.2.1]
    · rw [H.1 _ _ l, H'.1 _ _ l]
  rw [z, right_eq_add, mul_eq_zero] at s
  exact sub_eq_zero.1 (s.resolve_left (by simp))
theorem exists_isHermiteNormalForm {g : GLv (Fin n) v} (hg : IsIntegralMatrix₃ v g.val) : ∃ μ h, IsHermiteNormalForm μ h ∧ h⁻¹ * g ∈ IntegralGLSubgroup v (Fin n) := by
  obtain ⟨u, ν, k, hk, hu, rfl⟩ := iwasawa_GL g
  generalize hb : u * tμ n v ν = b at hg ⊢
  have bi : IsIntegralMatrix₃ v b.val := by
    rw [show b = b * k * k⁻¹ by simp, Units.val_mul]; exact hg.mul (mem_integralGL_iff_norm_det.1 (inv_mem hk)).1
  have b0 : ∀ a c, c < a → b.val a c = 0 := fun a c l => by simp [← hb, mul_t, hu a c l.le, l.ne']
  have b1 : ∀ a, b.val a a = (unif v ^ ν a).val := fun a => by simp only [← hb, mul_t, hu a a le_rfl, one_apply_eq, one_mul]
  let μ : Fin n → ℕ := fun a => (ν a).toNat
  have b2 : ∀ a, b.val a a = (unif v).val ^ μ a := fun a => by
    rw [b1, ← Int.toNat_of_nonneg (nu_le.1 (b1 a ▸ bi a a) : 0 ≤ ν a), zpow_natCast, Units.val_pow_eq_pow_val]
  have col (j : Fin n) (t : ℕ) : ∃ z : Fin n → Fv F v, (∀ a, ‖z a‖ ≤ 1) ∧ (∀ a, j ≤ a → z a = (1 : Matrix _ _ (Fv F v)) a j) ∧
      ∀ a : Fin n, n ≤ a + t → a < j → (b.val *ᵥ z) a ∈ TT v (μ a) := by
    induction t with
    | zero => exact ⟨fun a => (1 : Matrix _ _ (Fv F v)) a j, fun a => (mem_integralGL_iff_norm_det.1 (one_mem _)).1 a j, fun _ _ => rfl,
        fun a h => absurd a.2 (by omega)⟩
    | succ t ih =>
      obtain ⟨z, z1, z2, z3⟩ := ih
      by_cases e : ∃ a : Fin n, a + t + 1 = n ∧ a < j
      · obtain ⟨a, e, l⟩ := e
        obtain ⟨r, hr, h⟩ := (ex_T v (μ a)).choose_spec.2.2.2 ((b.val *ᵥ z) a)
          (by
            rw [mulVec, dotProduct]
            exact norm_sum_le_of_le_local _ _ zero_le_one fun c _ => by rw [norm_mul]; exact mul_le_one₀ (bi a c) (norm_nonneg _) (z1 c))
        obtain ⟨c, hc⟩ : ∃ c, c = ((b.val *ᵥ z) a - r) / (unif v).val ^ μ a := ⟨_, rfl⟩
        refine ⟨z - Pi.single a c, fun a' => ?_, fun a' h' => ?_, fun a' h1 h2 => ?_⟩
        · rw [Pi.sub_apply]
          refine norm_sub_le_of_le_local (z1 a') ?_
          rw [Pi.single_apply]; split_ifs
          · rw [hc, norm_div, norm_uniformizer_pow₅]; exact div_le_one_of_le₀ h (by have := residueCard_pos₃ v; positivity)
          · simp
        · simp [z2 a' h', (l.trans_le h').ne']
        · rw [mulVec_sub, Pi.sub_apply, mulVec_single]
          by_cases e' : a' = a
          · subst e'
            have : (unif v).val ^ μ a' ≠ 0 := by simp
            have e2 : (b.val *ᵥ z) a' - (MulOpposite.op c • b.val.col a') a' = r := by
              show _ - b.val a' a' * c = r
              rw [b2, hc]; field_simp; ring
            rwa [e2]
          · simpa [b0 a' a (by have : a'.val ≠ a := fun h => e' (Fin.ext h); show a.val < a'; omega)] using
              z3 a' (by have : a'.val ≠ a := fun h => e' (Fin.ext h); omega) h2
      · exact ⟨z, z1, z2, fun a h1 h2 => z3 a (by by_contra c; exact e ⟨a, by omega, h2⟩) h2⟩
  choose z z1 z2 z3 using fun j => col j n
  obtain ⟨w, w1, w2⟩ := exU (of fun a j => z j a) fun a j l => z2 j a l
  have wK : w ∈ IntegralGLSubgroup v (Fin n) := (mem_sphericalWhittakerSubgroup w2 fun a j => by rw [w1]; exact z1 j a).2
  refine ⟨μ, b * w, ⟨(show b.val.BlockTriangular id from b0).mul fun a c (l : c < a) => by simp [w2 a c l.le, l.ne'],
    fun a => ?_, fun a j l => by rw [Units.val_mul, w1]; exact z3 j a (by omega) l⟩, by simpa [mul_assoc] using mul_mem (inv_mem wK) hk⟩
  rw [Units.val_mul, mul_apply, sum_eq_single a (fun l _ hl => by
    rcases lt_or_gt_of_ne hl with l' | l'
    · rw [b0 _ _ l', zero_mul]
    · simp [w2 l a l'.le, hl]) (by simp), w2 a a le_rfl, one_apply_eq, mul_one, b2]
end RankinSelbergTheory.SphericalWhittaker
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph LocalHarmonicAnalysis.GelfandKazhdan AutomorphicRepresentationsGL LocalHarmonicAnalysis.WeilRepresentationPresentation
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding ext GG
open LocalHarmonicAnalysis.MirabolicRankinSelberg (ext)
open SymplecticTransfer.E2 (nd normDetPow_mul normDetPow_add normDetPow_of_mem_integralGL)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {n m j : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {α : Fin n → ℂ} {β : Fin m → ℂ} {W : GLv (Fin n) v → ℂ} {W' : GLv (Fin m) v → ℂ}
theorem unram_cond (h : Unram v ψ) : Cond ψ 0 := ⟨by simpa using h.1, by simpa using h.2⟩
theorem selfDualVolume_of_unramified (h : Unram v ψ) : selfDualVolume₂ ψ = 1 := by
  suffices e : IsGreatest {r : ℝ | ∃ x : Fv F v, ‖x‖ = r ∧ ∀ y, ‖y‖ ≤ r → ψ y = 1} 1 by
    rw [selfDualVolume₂, e.csSup_eq, Real.one_rpow]
  refine ⟨⟨1, norm_one, h.1⟩, ?_⟩
  rintro r ⟨x, rfl, e⟩
  by_contra! l
  obtain ⟨t, a, b⟩ := (unram_cond h).exists_dot (k := 0) (y := fun _ : Fin 1 => x) (by simpa using l)
  refine b (e _ ((norm_dot_le _ _).trans ?_))
  simpa using mul_le_of_le_one_left (norm_nonneg x) (by simpa using a)
theorem hat_one (h : Unram v ψ) : hat ψ (integralVectorIndicator n v) = integralVectorIndicator n v := by
  have e : integralVectorIndicator n v = (WeilRepresentationPresentation.ind n v 0).1 := funext fun x => by simp [integralVectorIndicator, WeilRepresentationPresentation.ind]
  have := congrArg Subtype.val (show (unram_cond h).W (WeilRepresentationPresentation.ind n v 0) = WeilRepresentationPresentation.ind n v 0 by rw [Cond.W_ind]; simp)
  funext y
  rw [hat, selfDualVolume_of_unramified h, e, ← congrFun this y, Cond.W_apply]; simp
theorem integralIndicator_mem_schwartzBruhat₂ : integralVectorIndicator n v ∈ SchwartzBruhatSpace n v := by
  rw [show integralVectorIndicator n v = (WeilRepresentationPresentation.ind n v 0).1 from funext fun x => by simp [integralVectorIndicator, WeilRepresentationPresentation.ind]]; exact (WeilRepresentationPresentation.ind n v 0).2
theorem int_add {A : Matrix (Fin n) (Fin n) (Fv F v)} (h : IsIntegralMatrix₃ v A) : IsIntegralMatrix₃ v (1 + A) := fun a b =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsIntegralMatrix₃.one a b) (h a b))
theorem lowerBlock_mem_integralGL (hm : m ≤ n) {x : Fin j → Fin m → Fv F v} (h : ∀ a b, ‖x a b‖ ≤ 1) : lw hm (of x) ∈ IntegralGLSubgroup v (Fin n) :=
  mem_integralGLSubgroup.2 ⟨int_add fun a b => by rw [lowerBlockMatrix_apply]; split_ifs <;> simp [h],
    int_add (A := lM n (-of x)) fun a b => by rw [lowerBlockMatrix_apply]; split_ifs <;> simp [h]⟩
theorem unipotentColumn_mem_integralGL {k} (h : k < n) {u : Fin k → Fv F v} (hu : ∀ i, ‖u i‖ ≤ 1) : xk h u ∈ IntegralGLSubgroup v (Fin n) :=
  mem_integralGL_iff_norm_det.2 ⟨fun a b => by rw [xk_val_eq_xM, xM_apply_eq_dite]; split_ifs; exacts [hu _, IsIntegralMatrix₃.one a b], by simp [(uniT_xk h u).det]⟩
theorem row_int (hψ : Unram v ψ) (h : IsCasselmanShalika ψ α W) (hm : m ≤ n) {r : Fin j} (hr : m + r + 1 < n) (g)
    (x : Fin j → Fin m → Fv F v) (hx : ∀ a : Fin j, r.val + 1 ≤ a → x a = 0) (z : W (emb hm g * lw hm (of x)) ≠ 0) :
    ‖x r‖ ≤ 1 := not_lt.1 fun l => by
  have hc : m ≤ m + r + 1 := by omega
  obtain ⟨w, w1, w2⟩ := (unram_cond hψ).exists_dot (k := 0) (y := x r) (by simpa using l)
  have p : emb hm g * lw hm (of x) = emb hr.le (emb hc g * lw hc (of x)) := by
    rw [map_mul, emb_emb, embed_lowerUnipotent hc hr.le (x := of x) fun a l => hx a (by omega)]
  have q := cs_N h (uniT_xk hr ((emb hc g * lw hc (of x)).val *ᵥ (LeadingInclusionMatrix (Fv F v) _ m *ᵥ w))) (emb hr.le (emb hc g * lw hc (of x)))
  rw [← embed_mul_columnUnipotent, cs_K h (unipotentColumn_mem_integralGL hr fun i => by
      rw [leadingInclusionMatrix_mulVec]; split_ifs
      exacts [(norm_le_pi_norm w _).trans (by simpa using w1), by simp]), ← p, supA_xk_eq_dotProduct, dotProduct_comm,
    dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul,
    show eA (m + r + 1) (Fv F v) ᵥ* ((emb hc g * lw hc (of x)).val * LeadingInclusionMatrix (Fv F v) (m + r + 1) m) = x r from funext fun i => by
      have := i.2
      rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂, mul_leadingInclusionMatrix_apply hc, embed_mul_lowerUnipotent_val, Matrix.add_apply, upperLeftEmbedMatrix_apply, lowerBlockMatrix_apply, dif_neg (by simp),
        dif_pos (by simp), one_apply_ne (by simp [Fin.ext_iff]; omega), zero_add]
      simp, dotProduct_comm] at q
  exact w2 (Circle.coe_eq_one.1 ((mul_eq_right₀ z).1 q.symm))
theorem x_int (hψ : Unram v ψ) (h : IsCasselmanShalika ψ α W) (hm : m ≤ n) (hj : m + j < n) (g) (r : ℕ) :
    ∀ x : Fin j → Fin m → Fv F v, (∀ a : Fin j, r ≤ a → x a = 0) → W (emb hm g * lw hm (of x)) ≠ 0 → ∀ a b, ‖x a b‖ ≤ 1 := by
  induction r with
  | zero => intro x e _ a b; simp [e a (Nat.zero_le _)]
  | succ r ih =>
    intro x hx z
    by_cases l : r < j
    swap; · exact ih x (fun a e => absurd a.2 (by omega)) z
    have b := row_int hψ h hm (r := ⟨r, l⟩) (by simp; omega) g x hx z
    have s : ∀ a, ‖x ⟨r, l⟩ a‖ ≤ 1 := fun a => (norm_le_pi_norm _ a).trans b
    have e : of x = of (Function.update x ⟨r, l⟩ 0) + of (Pi.single ⟨r, l⟩ (x ⟨r, l⟩)) := Matrix.ext fun a b => by
      by_cases e : a = ⟨r, l⟩ <;> simp [e]
    rw [e, lowerUnipotent_add₃, ← mul_assoc, cs_K h (lowerBlock_mem_integralGL hm fun a b => by by_cases e : a = ⟨r, l⟩ <;> simp [e, s])] at z
    have := ih _ (fun a e => by
      by_cases e' : a = ⟨r, l⟩
      · simp [e']
      · rw [Function.update_of_ne e']; exact hx a (by have : a.val ≠ r := fun c => e' (Fin.ext c); omega)) z
    intro a c
    by_cases e : a = ⟨r, l⟩
    · rw [e]; exact s c
    · simpa [e] using this a c
open Classical in
theorem cs_blk (hψ : Unram v ψ) (h : IsCasselmanShalika ψ α W) (hj : m + j < n) (g : GLv (Fin m) v) (x : Fin j → Fin m → Fv F v) :
    W (blk n g x) = if ∀ a b, ‖x a b‖ ≤ 1 then W (emb (by omega) g) else 0 := by
  have hm : m ≤ n := by omega
  rw [blk_eq hm]
  split_ifs with e
  · exact cs_K h (lowerBlock_mem_integralGL hm e) _
  · exact by_contra fun z => e (x_int hψ h hm hj g j x (fun a l => absurd a.2 (by omega)) z)
theorem isCasselmanShalika_integral_block (hψ : Unram v ψ) (h : IsCasselmanShalika ψ α W) (hj : m + j < n) (g : GLv (Fin m) v) :
    ∫ x : Fin j → Fin m → Fv F v, W (blk n g x) ∂normalizedAddHaar _ {x | ∀ a b, ‖x a b‖ ≤ 1} = W (emb (by omega) g) := by
  have e : {x : Fin j → Fin m → Fv F v | ∀ a b, ‖x a b‖ ≤ 1} = MatrixNormBall v j m 0 := by simp only [MirabolicRankinSelberg.MatrixNormBall, zpow_zero]
  have : (fun x : Fin j → Fin m → Fv F v => W (blk n g x)) = (MatrixNormBall v j m 0).indicator fun _ => W (emb (by omega) g) :=
    funext fun x => by rw [cs_blk hψ h hj, ← e, Set.indicator_apply]; congr
  rw [this, integral_indicator (isOpen_matrixNormBall 0).measurableSet, setIntegral_const]
  exact (congrArg (fun z : ENNReal => z.toReal • _) (isAddHaarMeasure_and_matrixNormBall_zero (v := v) (j := j) (m := m)).2).trans (by simp)
open Classical in
def Tm (α : Fin n → ℂ) (β : Fin m → ℂ) (μ : Fin m → ℤ) : ℂ :=
  if Antitone μ ∧ 0 ≤ lastZ μ then schur (ext n μ) α * schur μ β else 0
def IsUnramifiedIntegrand (c : ℂ) (α : Fin n → ℂ) (β : Fin m → ℂ) (f : GLv (Fin m) v → ℂ) : Prop := Continuous f ∧
  ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin m), f (tμ m v μ * k) * nd (-c) (tμ m v μ) = δnh v μ ^ 2 * Tm α β μ
theorem normDetPow_torus (s : ℂ) (μ : Fin m → ℤ) : nd s (tμ m v μ) = Xs v s ^ ∑ i, μ i := by
  rw [nd, norm_det_tμ, LA.zpow_cpow, Xs, Complex.cpow_neg, _root_.zpow_neg, _root_.inv_zpow]
theorem IsUnramifiedIntegrand.val {c f} (h : IsUnramifiedIntegrand (v := v) c α β f) (s μ) {k} (hk : k ∈ IntegralGLSubgroup v (Fin m)) :
    f (tμ m v μ * k) * nd (s - c) (tμ m v μ * k) = δnh v μ ^ 2 * (Tm α β μ * Xs v s ^ ∑ i, μ i) := by
  rw [normDetPow_mul, normDetPow_of_mem_integralGL _ hk, mul_one, sub_eq_add_neg, normDetPow_add, mul_comm (nd s _), ← mul_assoc, h.2 μ k hk, normDetPow_torus, mul_assoc]
theorem norm_residueCard_cpow_neg₂ (s : ℂ) : ‖Xs v s‖ = qv v ^ (-s.re) := Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v) _
theorem IsUnramifiedIntegrand.zt {c f} (h : IsUnramifiedIntegrand (v := v) c α β f) (hm : m ≤ n) (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0) {s : ℂ}
    (b : ∀ i j, ‖α i * β j‖ < qv v ^ s.re) : QuotientZetaIntegral c f s = (eul α β ((qv v : ℂ) ^ (-s)))⁻¹ := by
  have := cauchy hm hα hβ (residueCardNegPow_ne_zero (v := v) s) fun i j => by
    rw [norm_mul, norm_residueCard_cpow_neg₂, Real.rpow_neg (residueCard_pos₃ v).le]
    exact (mul_inv_lt_iff₀ (Real.rpow_pos_of_pos (residueCard_pos₃ v) _)).2 (by simpa using b i j)
  refine Eq.trans (tsum_congr fun μ => ?_) ((Subtype.val_injective.hasSum_iff
    (f := fun μ => Tm α β μ * Xs v s ^ ∑ i, μ i) fun μ e => by
      rw [Tm, if_neg fun z => e ⟨⟨μ, z⟩, rfl⟩, zero_mul]).1 (hs_congr this (fun μ => by simp [Tm, μ.2]) rfl)).tsum_eq
  have : (δnh v μ : ℂ) ≠ 0 := by exact_mod_cast (δnh_pos μ).ne'
  simp only [h.val s μ (Subtype.prop _), integral_const, probReal_univ, one_smul]
  push_cast; field_simp
theorem IsUnramifiedIntegrand.abs' {c f} (h : IsUnramifiedIntegrand (v := v) c α β f) (hm : m ≤ n) (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0) {R : ℝ}
    (a : ∀ i, ‖α i‖ ≤ R) (b : ∀ i, ‖β i‖ ≤ R) {s : ℂ} (l : R ^ 2 * qv v ^ (-s.re) < 1) :
    ∃ S, 1 ≤ S ∧ S ≤ (1 - R ^ 2 * qv v ^ (-s.re))⁻¹ ^ (n * n) ∧
      ∫⁻ g, ‖f g * nd (s - c) g‖ₑ ∂mN m v = ENNReal.ofReal S := by
  obtain ⟨S, s1, s2⟩ := cauchy_abs hm hα hβ a b (Real.rpow_pos_of_pos (residueCard_pos₃ v) _) l
  have s3 := (Subtype.val_injective.hasSum_iff (f := fun μ => ‖Tm α β μ * Xs v s ^ ∑ i, μ i‖) fun μ e => by
      rw [Tm, if_neg fun z => e ⟨⟨μ, z⟩, rfl⟩, zero_mul, norm_zero]).1 (hs_congr' s2 fun μ => by simp [Tm, μ.2, norm_residueCard_cpow_neg₂])
  refine ⟨S, le_trans ?_ (le_hasSum s3 0 fun _ _ => norm_nonneg _), s1, ?_⟩
  · have : ext n (0 : Fin m → ℤ) = fun _ => 0 := funext fun a => by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]
    rw [Tm, if_pos ⟨antitone_const, lastZ_nonneg fun _ => le_rfl⟩, this, schur_zero,
      show schur (0 : Fin m → ℤ) β = 1 from schur_zero β]; simp
  rw [lm (fun g => ‖f g * nd (s - c) g‖ₑ) (h.1.mul (continuous_normDetPow _)).enorm.measurable, ← s3.tsum_eq]
  refine Eq.trans (tsum_congr fun μ => ?_) (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) s3.summable).symm
  have := δnh_pos (v := v) μ
  simp only [h.val s μ (Subtype.prop _), lintegral_const, measure_univ, mul_one]
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg this.le, inv_mul_cancel_left₀ (by positivity)]
theorem IsUnramifiedIntegrand.abs {c f} (h : IsUnramifiedIntegrand (v := v) c α β f) (hm : m ≤ n) (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0) {R : ℝ}
    (a : ∀ i, ‖α i‖ ≤ R) (b : ∀ i, ‖β i‖ ≤ R) {s : ℂ} (l : R ^ 2 * qv v ^ (-s.re) < 1) :
    ∫⁻ g, ‖f g * nd (s - c) g‖ₑ ∂mN m v ≤ ENNReal.ofReal ((1 - R ^ 2 * qv v ^ (-s.re))⁻¹ ^ (n * n)) :=
  let ⟨_, _, p, e⟩ := h.abs' hm hα hβ a b l; e.trans_le (ENNReal.ofReal_le_ofReal p)
theorem IsUnramifiedIntegrand.real {c f} (h : IsUnramifiedIntegrand (v := v) c α β f) (hm : m ≤ n) (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0) {R : ℝ}
    (a : ∀ i, ‖α i‖ ≤ R) (b : ∀ i, ‖β i‖ ≤ R) {s : ℂ} (l : R ^ 2 * qv v ^ (-s.re) < 1) :
    1 ≤ ∫ g, ‖f g * nd (s - c) g‖ ∂mN m v ∧
      ∫ g, ‖f g * nd (s - c) g‖ ∂mN m v ≤ (1 - R ^ 2 * qv v ^ (-s.re))⁻¹ ^ (n * n) := by
  obtain ⟨S, p, q, e⟩ := h.abs' hm hα hβ a b l
  rw [integral_norm_eq_lintegral_enorm (f := fun g => f g * nd (s - c) g) (h.1.mul (continuous_normDetPow _)).aestronglyMeasurable, e,
    ENNReal.toReal_ofReal (zero_le_one.trans p)]
  exact ⟨p, q⟩
theorem IsUnramifiedIntegrand.int {c f} (h : IsUnramifiedIntegrand (v := v) c α β f) (hm : m ≤ n) (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0) {R : ℝ}
    (a : ∀ i, ‖α i‖ ≤ R) (b : ∀ i, ‖β i‖ ≤ R) {s : ℂ} (l : R ^ 2 * qv v ^ (-s.re) < 1) :
    Integrable (fun g => f g * nd (s - c) g) (mN m v) :=
  ⟨(h.1.mul (continuous_normDetPow _)).aestronglyMeasurable, (h.abs hm hα hβ a b l).trans_lt ENNReal.ofReal_lt_top⟩
theorem δ_ext (hm : m ≤ n) (μ : Fin m → ℤ) :
    (δnh v (ext n μ) : ℂ) * nd (-(((n : ℂ) - m) / 2)) (tμ m v μ) = δnh v μ := by
  have e : δnh v (ext n μ) = ∏ i : Fin m, qv v ^ (-(((n : ℝ) - 1) / 2 - i) * μ i) :=
    (Finset.prod_of_injOn (Fin.castLE hm) (Fin.castLE_injective hm).injOn (by simp) (fun a _ e => by
      rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext, dif_neg fun l => e ⟨⟨a, l⟩, mem_coe.2 (mem_univ _), rfl⟩]; simp) fun i _ => by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]).symm
  have : -(-(((n : ℂ) - m) / 2)) = ((((n : ℝ) - m) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [normDetPow_torus, Xs, this, ← Complex.ofReal_cpow (residueCard_pos₃ v).le, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, e, δnh,
    ← Real.rpow_sum_of_pos (residueCard_pos₃ v), ← Real.rpow_sum_of_pos (residueCard_pos₃ v), ← Real.rpow_mul_intCast (residueCard_pos₃ v).le,
    ← Real.rpow_add (residueCard_pos₃ v)]
  push_cast
  rw [mul_sum, ← sum_add_distrib]
  congr 2
  exact sum_congr rfl fun i _ => by ring
theorem isUnramifiedIntegrand_of_lt {ψ'} (h : IsCasselmanShalika ψ α W) (h' : IsCasselmanShalika ψ' β W') (hm : m < n) :
    IsUnramifiedIntegrand (((n : ℂ) - m) / 2) α β fun g => W (emb hm.le g) * W' g := by
  refine ⟨((cs_cont h).comp (emb_cont hm.le)).mul (cs_cont h'), fun μ k hk => ?_⟩
  simp only [map_mul, emb_t, cs_t h _ (emb_K hm.le hk), cs_t h' _ hk]
  rw [mul_right_comm, mul_right_comm _ (dominantSchur _ _), δ_ext hm.le, Tm, dominantSchur, dominantSchur]
  by_cases e : Antitone μ ∧ 0 ≤ lastZ μ
  · rw [if_pos e, if_pos e.1, if_pos (ext_dom ⟨μ, e⟩ n).1]; ring
  · rw [if_neg e]
    split_ifs with a b
    · exact (e ⟨b, lastZ_nonneg fun i => by
        simpa [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext] using a (show i.castLE hm.le ≤ ⟨m, hm⟩ from i.2.le)⟩).elim
    all_goals simp
theorem one_t (μ : Fin n → ℤ) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) :
    integralVectorIndicator n v (eA n _ ᵥ* (tμ n v μ * k).val) = if 0 ≤ lastZ μ then 1 else 0 := by
  rw [Units.val_mul, ← vecMul_vecMul, integralVectorIndicator, norm_vecMul_K hk]
  refine if_congr ?_ rfl rfl
  cases n with
  | zero => rw [Subsingleton.elim (_ ᵥ* _ : Fin 0 → Fv F v) 0, norm_zero]; simp [lastZ]
  | succ n =>
    have : lastZ μ = μ (Fin.last n) := MirabolicRankinSelberg.lastBasisVector_vecMul₂ (of fun i (_ : Unit) => μ i) ()
    rw [this, pi_norm_le_iff_of_nonneg zero_le_one]
    simp only [MirabolicRankinSelberg.lastBasisVector_vecMul₂, tμ, diagonalGL_val]
    refine ⟨fun a => ?_, fun a i => ?_⟩
    · have := a (Fin.last n)
      rw [diagonal_apply_eq, norm_unif_zpow, zpow_le_one_iff_right₀ (one_lt_residueCard₇ v)] at this; omega
    · rw [diagonal_apply]; split_ifs
      · rw [norm_unif_zpow, zpow_le_one_iff_right₀ (one_lt_residueCard₇ v)]; omega
      · simp
theorem isUnramifiedIntegrand_of_eq {ψ'} {β : Fin n → ℂ} {W' : GLv (Fin n) v → ℂ} (h : IsCasselmanShalika ψ α W) (h' : IsCasselmanShalika ψ' β W') :
    IsUnramifiedIntegrand 0 α β fun g => W g * W' g * integralVectorIndicator n v (eA n _ ᵥ* g.val) := by
  refine ⟨((cs_cont h).mul (cs_cont h')).mul (integralIndicator_mem_schwartzBruhat₂.1.continuous.comp
    (continuous_const.matrix_vecMul Units.continuous_val)), fun μ k hk => ?_⟩
  have : ext n μ = μ := funext fun a => by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]
  simp only [one_t μ hk, cs_t h _ hk, cs_t h' _ hk, neg_zero, E2.normDetPow_zero, Tm, dominantSchur, this]
  by_cases a : Antitone μ <;> by_cases b : 0 ≤ lastZ μ <;> simp [a, b]
  ring
theorem psiJ_eq_zeta_of_isCasselmanShalika {χ} (hχ : selfDualVolume₂ χ = 1) (hψ : Unram v ψ) (h : IsCasselmanShalika ψ α W) (hj : m + j < n) (W' : GLv (Fin m) v → ℂ) :
    PsiJ χ j W W' = QuotientZetaIntegral (((n : ℂ) - m) / 2) fun g => W (emb (by omega) g) * W' g := funext fun s => by
  simp only [PsiJ, isCasselmanShalika_integral_block hψ h hj, hχ, one_pow, Complex.ofReal_one, one_mul]; rfl
theorem psiJ_eq_inv_eulerFactor {χ ψ'} (hχ : selfDualVolume₂ χ = 1) (hψ : Unram v ψ) (h : IsCasselmanShalika ψ α W) (h' : IsCasselmanShalika ψ' β W') (hj : m + j < n) (hα : ∀ i, α i ≠ 0)
    (hβ : ∀ i, β i ≠ 0) {s : ℂ} (b : ∀ i j, ‖α i * β j‖ < qv v ^ s.re) :
    PsiJ χ j W W' s = (eul α β ((qv v : ℂ) ^ (-s)))⁻¹ := by
  rw [psiJ_eq_zeta_of_isCasselmanShalika hχ hψ h hj]; exact (isUnramifiedIntegrand_of_lt h h' (by omega)).zt (by omega) hα hβ b
theorem psiE_eq_inv_eulerFactor {ψ'} {β : Fin n → ℂ} {W' : GLv (Fin n) v → ℂ} (h : IsCasselmanShalika ψ α W) (h' : IsCasselmanShalika ψ' β W') (hα : ∀ i, α i ≠ 0)
    (hβ : ∀ i, β i ≠ 0) {s : ℂ} (b : ∀ i j, ‖α i * β j‖ < qv v ^ s.re) :
    PsiE W W' (integralVectorIndicator n v) s = (eul α β ((qv v : ℂ) ^ (-s)))⁻¹ := by
  rw [← (isUnramifiedIntegrand_of_eq h h').zt le_rfl hα hβ b, QuotientZetaIntegral, sub_zero]; rfl
theorem blockWeylElement_mem_integralGL (hm : m ≤ n) : partialLongWeylElement₂ n m v ∈ IntegralGLSubgroup v (Fin n) := weylElement_eq_inv_tailReversal (v := v) hm ▸ inv_mem (permGL_mem _)
end RankinSelbergTheory
end
end
