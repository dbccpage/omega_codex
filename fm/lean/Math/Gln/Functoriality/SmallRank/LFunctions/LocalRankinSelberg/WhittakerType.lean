import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.LeviSubgroups
section
open NumberField IsDedekindDomain Matrix Filter Topology Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB Jac
open MirabolicRankinSelberg hiding WhittakerFunctionalData Res res_zero res_succ res_all res_top
section alg
variable {V V' E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup E] [Module ℂ E]
  {z : Module.End ℂ V} {z' : Module.End ℂ V'} {S : Module.End ℂ E}
def pr (A : Multiset ℂ) : ℂ[X] := (A.map fun a => X - C a).prod
theorem rootPolynomial_monic (A) : (pr A).Monic := monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
theorem rootPolynomial_eval_eq_zero_iff {A z} : (pr A).eval z = 0 ↔ z ∈ A := by simp [pr, eval_multiset_prod, sub_eq_zero]
theorem pairing_aeval_eq_zero_of_scalar {B : V →ₗ[ℂ] V' →ₗ[ℂ] E} {a : ℂ} {Q' R : ℂ[X]} (h : Q' ∣ R.comp (C a * X)) (k : ∀ y y', B (z y) y' = a • B y y')
    (k' : ∀ y y', B y (aeval z' Q' y') = 0) (e : ∀ y y', B (z y) (z' y') = S (B y y')) (y y') : aeval S R (B y y') = 0 := by
  obtain ⟨r, hr⟩ := h
  rw [← map_aeval_of_intertwining (B y) (a := a • z') (fun x => by rw [← e, k]; simp), show aeval (a • z') R = aeval z' (R.comp (C a * X)) by
    simp [aeval_comp, Algebra.smul_def], hr, map_mul, Module.End.mul_apply, k']
def RankinSelbergRootPolynomial (A A' : Multiset ℂ) : ℂ[X] := pr (A.bind fun a => A'.map (a * ·))
theorem rootPolynomial_dvd_comp_scale (a : ℂ) (A : Multiset ℂ) : pr A ∣ (pr (A.map (a * ·))).comp (C a * X) := by
  induction A using Multiset.induction_on with
  | empty => simp [pr]
  | cons b A ih =>
    simp only [pr, Multiset.map_cons, Multiset.prod_cons, mul_comp] at *
    exact mul_dvd_mul ⟨C a, by simp; ring⟩ ih
theorem pairing_aeval_rootProducts_eq_zero {A A' : Multiset ℂ} : ∀ {B : V →ₗ[ℂ] V' →ₗ[ℂ] E}, (∀ y y', B (aeval z (pr A) y) y' = 0) →
    (∀ y y', B y (aeval z' (pr A') y') = 0) → (∀ y y', B (z y) (z' y') = S (B y y')) → ∀ y y',
    aeval S (RankinSelbergRootPolynomial A A') (B y y') = 0 := by
  induction A using Multiset.induction_on with
  | empty => intro B k _ _ y y'; simpa [RankinSelbergRootPolynomial, pr] using k y y'
  | cons a A ih =>
    intro B k k' e y y'
    have c : ∀ y, z (z y - a • y) = z (z y) - a • z y := by simp
    have := ih (B := B ∘ₗ (z - a • 1)) (fun y y' => by simpa [pr, Algebra.algebraMap_eq_smul_one] using k y y')
      (fun y y' => k' _ _) (fun y y' => by simp [← e])
    have := pairing_aeval_eq_zero_of_scalar (B := B.compr₂ (aeval S (RankinSelbergRootPolynomial A A'))) (z := z) (z' := z') (S := S) (rootPolynomial_dvd_comp_scale a A') (fun y y' => by
      simpa [sub_eq_zero] using this y y') (fun y y' => by simp [k']) (fun y y' => by
        simp only [LinearMap.compr₂_apply, e]; exact (map_aeval_of_intertwining S (fun _ => rfl) _ _).symm) y y'
    simpa [RankinSelbergRootPolynomial, pr] using this
theorem ex_poly {G : Type} [Group G] {π : Representation ℂ G V} {U : Subgroup G} {t : G} {Q : ℂ[X]} (Q0 : Q ≠ 0)
    (h : ∀ y, aeval (π t) Q y ∈ cv π U) : ∃ A : Multiset ℂ, (∀ a, a ∈ A ↔ SquareIntegrableExponents.Ex π U t a) ∧ ∀ y, aeval (π t) (pr A) y ∈ cv π U := by
  let I : Ideal ℂ[X] :=
    { carrier := {p | ∀ y, aeval (π t) p y ∈ cv π U}
      zero_mem' := fun _ => by simp
      add_mem' := fun a b y => by simpa using add_mem (a y) (b y)
      smul_mem' := fun c p a y => by rw [smul_eq_mul, mul_comm, map_mul]; exact a _ }
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal I).principal
  have mA : ∀ r, r ∈ I ↔ p ∣ r := fun r => by rw [hp]; exact Ideal.mem_span_singleton
  have p0 : p ≠ 0 := by rintro rfl; exact Q0 (zero_dvd_iff.1 ((mA Q).1 h))
  have e := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))
  have k : pr p.roots ∈ I := (mA _).2 ⟨C p.leadingCoeff⁻¹, by
    have : C p.leadingCoeff⁻¹ * C p.leadingCoeff = 1 := by rw [← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 p0), C_1]
    unfold pr; linear_combination C p.leadingCoeff⁻¹ * e - Multiset.prod _ * this⟩
  exact ⟨p.roots, fun a => ⟨fun ha r hr => eval_eq_zero_of_dvd_of_eval_eq_zero ((mA r).1 hr) ((mem_roots p0).1 ha),
    fun h => rootPolynomial_eval_eq_zero_iff.1 (h _ k)⟩, k⟩
end alg
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m k : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
structure WhittakerTypeFunctional (ρ : Representation ℂ (GG n v) V) (ψ : AddChar (Fv F v) Circle) (Λ : V →ₗ[ℂ] ℂ) : Prop where
  c : Continuous ψ
  c1 : ψ ≠ 1
  a : Admis ρ
  w : IsWhittakerFunctionalGL ρ ψ Λ
  ne : Λ ≠ 0
  u : ∀ l, IsWhittakerFunctionalGL ρ ψ l → ∃ c : ℂ, l = c • Λ
  p : ∀ μ, ∃ Q : ℂ[X], Q ≠ 0 ∧ ∀ y, aeval (ρ (tμ n v μ)) Q y ∈ cv ρ (unipotentRadicalGL μ (Fv F v))
  z : ∃ c : ℂ, ρ (GeneralLinearGroup.scalar _ (-1)) = c • 1
variable (ρ : Representation ℂ (GG n v) V) (ρ' : Representation ℂ (GG m v) V')
def KillsJacquetPairings (j : ℕ) (R : ℂ[X]) : Prop := ∀ (E : Type) [AddCommGroup E] [Module ℂ E] (B : V →ₗ[ℂ] V' →ₗ[ℂ] E) (S : Module.End ℂ E),
  (∀ w ∈ unipotentRadicalGL (om n j) (Fv F v), ∀ y y', B (ρ w y) y' = B y y') → (∀ w ∈ unipotentRadicalGL (om m j) (Fv F v), ∀ y y', B y (ρ' w y') = B y y') →
  (∀ y y', B (ρ (tμ n v (om n j)) y) (ρ' (tμ m v (om m j)) y') = S (B y y')) → ∀ y y', aeval S R (B y y') = 0
variable (ψ) (Λ : V →ₗ[ℂ] ℂ) (Λ' : V' →ₗ[ℂ] ℂ) (y1' : V')
def Res (Q : ℂ[X]) (hn : k < n) (hm : k ≤ m) : Prop := ∃ y0 : V,
  Gd (fun g : GG k v => Λ (ρ (emb hn.le g) y0) * Λ' (ρ' (emb hm g) y1')) ∧
  ∀ (E : Type) [AddCommGroup E] [Module ℂ E] τ (B : V →ₗ[ℂ] V' →ₗ[ℂ] E), MirabolicDescentStep ψ ρ ρ' hn hm τ B → B y0 y1' = 0 →
    ∀ y y', aeval (τ (unif v)) Q (B y y') = 0
variable {ρ ρ' ψ Λ Λ' y1'}
theorem WhittakerTypeFunctional.s (S : WhittakerTypeFunctional ρ ψ Λ) : Smooth ρ := S.a.1
theorem killsJacquetPairings_rootPolynomial {j A A'} (h : ∀ y, aeval (ρ (tμ n v (om n j))) (pr A) y ∈ cv ρ (unipotentRadicalGL (om n j) _))
    (h' : ∀ y, aeval (ρ' (tμ m v (om m j))) (pr A') y ∈ cv ρ' (unipotentRadicalGL (om m j) _)) : KillsJacquetPairings ρ ρ' j (RankinSelbergRootPolynomial A A') :=
  fun E _ _ B S a b e => pairing_aeval_rootProducts_eq_zero (fun y y' => SquareIntegrableExponents.map_eq_zero_of_mem_coinvariantKernel (q := B.flip y') (fun u hu y => a u hu y y') (h y))
    (fun y y' => SquareIntegrableExponents.map_eq_zero_of_mem_coinvariantKernel (fun u hu => b u hu y) (h' y')) e
theorem res_zero (S : WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeFunctional ρ' ψ⁻¹ Λ') {y1} (e : Λ y1 = 1) (e' : Λ' y1' = 1) (hn : 0 < n) :
    Res ψ ρ ρ' Λ Λ' y1' 1 hn (Nat.zero_le m) := by
  refine ⟨y1, ⟨by simp [e, e'], fun g => .inr ⟨by
    rw [show g = 1 from Units.ext (Subsingleton.elim _ _)]; simp [e, e'], by simp⟩⟩, fun E _ _ τ B T z y y' => ?_⟩
  rw [map_one, Module.End.one_apply]
  refine GelfandKazhdan.dual_ext fun ℓ => ?_
  obtain ⟨a, ha⟩ := S.u (ℓ ∘ₗ B.flip y') (fun u hu x => by simp [T.w u (Yk_one_of_uniT hu)])
  obtain ⟨b, hb⟩ := S'.u (ℓ ∘ₗ B y1)
    (fun u hu x => by simp only [LinearMap.comp_apply, T.w' u (Yk_one_of_uniT hu), map_smul, smul_eq_mul])
  have p := LinearMap.congr_fun ha y
  have q := LinearMap.congr_fun ha y1
  have r := LinearMap.congr_fun hb y'
  have s := LinearMap.congr_fun hb y1'
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply, e, e', z, map_zero, smul_eq_mul,
    mul_one] at p q r s
  rw [p, ← q, r, ← s]; simp
theorem res_succ (h : Cond ψ c) (hs : Smooth ρ) (hs' : Smooth ρ') (hΛ : IsWhittakerFunctionalGL ρ ψ Λ) (hΛ' : IsWhittakerFunctionalGL ρ' ψ⁻¹ Λ') (hn : k + 1 < n)
    (hm : k + 1 ≤ m) {Q R} (hR : KillsJacquetPairings ρ ρ' (k + 1) R) (R0 : Res ψ ρ ρ' Λ Λ' y1' Q hn.le (Nat.le_of_succ_le hm)) :
    Res ψ ρ ρ' Λ Λ' y1' (nxt v k R Q) hn hm := by
  obtain ⟨y0, G, K⟩ := R0
  obtain ⟨j, s⟩ := (eventually_isCommonLevel (smooth_comp hs _ (emb_cont hn.le)) (smooth_comp hs' _ (emb_cont hm)) y0 y1').exists
  let X := XD_xk_of_smooth hn hs
  refine ⟨X.act h y0 (bl (eA _ _) (-j)), ?_, fun E _ _ τ B S z y y' => ?_⟩
  · convert isUnitDetIndicator_succ hn.le hm hΛ hΛ' s G using 3 with g
    refine X.functional_act_eq_apply_mul h y0 _ (Λ ∘ₗ ρ (emb hn.le g)) _ fun u _ => ?_
    rw [LinearMap.comp_apply, ← pi_mul, embed_mul_columnUnipotent, pi_mul, hΛ _ (uniT_xk _ _), supA_xk_eq_dotProduct, dotProduct_comm,
      dotProduct_mulVec, dotProduct_comm]; rfl
  obtain ⟨D, fl, hD, I, H, S'⟩ := S.desc h hs hs'
  have z' : fl y0 y1' = 0 := by
    have := I j _ _ s _ fun x => norm_sub_le_of_bl_ne_zero
    rw [hD, z, schwartzBruhatIntegral_ballIndicator] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (qC _)
  let T := aeval (sc τ (unif v)) Q
  let B1 := B.compr₂ T
  have k1 : ∀ u y y', B1 (ρ (xk hn u) y) y' = B1 y y' := fun u y y' => X.kill h (B1.flip y')
    (fun y φ e => (congrArg T (hD y y' φ)).symm.trans (I.zero H T (comm_aeval Q) (K E _ fl S' z') y y' φ e)) u y
  rw [aeval_nxt_apply]
  refine hR E B1 _ (fun w hw ξ y' => ?_) (fun w hw y ξ => ?_) (fun y y' => ?_) y y'
  · obtain ⟨u, w', a, b, rfl⟩ := rad_dec hn hw
    rw [pi_mul, k1]
    simp [B1, S.w w' a, b]
  · rcases hm.lt_or_eq with l | rfl
    swap; · simp [rad_top hw]
    obtain ⟨u, w', a, b, rfl⟩ := rad_dec l hw
    rw [pi_mul, ← k1 u]
    simp [B1, S.w' w' a, b, S.x l]
  · rw [← embed_torus_one_eq_fundamentalCoweight hn.le, ← embed_torus_one_eq_fundamentalCoweight hm, LinearMap.compr₂_apply, S.g, ← Module.End.mul_apply, (comm_aeval Q _).eq]; rfl
def DescentPolynomial (v : Pl F) (R : ℕ → ℂ[X]) : ℕ → ℂ[X]
  | 0 => 1
  | k + 1 => nxt v k (R (k + 1)) (DescentPolynomial v R k)
theorem descentPolynomial_ne {R : ℕ → ℂ[X]} (h : ∀ j, (R j).Monic) : ∀ k, DescentPolynomial v R k ≠ 0
  | 0 => one_ne_zero
  | k + 1 => nextPolynomial_ne_zero (h _) (descentPolynomial_ne h k)
theorem exists_factor_root_of_QQ_root {R : ℕ → ℂ[X]} : ∀ k z, (DescentPolynomial v R k).eval z = 0 →
    ∃ j, 0 < j ∧ j ≤ k ∧ (R j).eval ((z * (qv v : ℂ) ^ ((j : ℤ) - k)) ^ j) = 0
  | 0, _, h => by simp [DescentPolynomial] at h
  | k + 1, z, h => by
    rw [DescentPolynomial, MirabolicRankinSelberg.nxt, eval_mul, mul_eq_zero, eval_comp, eval_comp] at h
    rcases h with h | h
    · exact ⟨k + 1, k.succ_pos, le_rfl, by simpa using h⟩
    · obtain ⟨j, a, b, e⟩ := exists_factor_root_of_QQ_root k _ h
      refine ⟨j, a, b.trans k.le_succ, by
        rw [← e, show (j : ℤ) - (k + 1 : ℕ) = -1 + (j - k) by push_cast; ring, zpow_add₀ qc0, eval_mul, eval_C, eval_X,
          _root_.zpow_neg_one, Complex.ofReal_inv]; ring_nf⟩
theorem res_all (S : WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeFunctional ρ' ψ⁻¹ Λ') (e' : Λ' y1' = 1) {R : ℕ → ℂ[X]} (k : ℕ)
    (hR : ∀ j, 0 < j → j ≤ k → KillsJacquetPairings ρ ρ' j (R j)) : ∀ (hn : k < n) (hm : k ≤ m), Res ψ ρ ρ' Λ Λ' y1' (DescentPolynomial v R k) hn hm := by
  obtain ⟨c, h⟩ := exists_conductor ψ S.c S.c1
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 S.ne
  induction k with
  | zero => exact fun hn _ => res_zero S S' (y1 := (Λ y)⁻¹ • y) (by rw [map_smul]; exact inv_mul_cancel₀ hy) e' hn
  | succ k ih =>
    exact fun hn hm => res_succ h S.s S'.s S.w S'.w hn hm (hR _ k.succ_pos le_rfl) <|
      ih (fun j a b => hR j a (b.trans k.le_succ)) _ _
theorem res_top {ρ : Representation ℂ (GG (k + 1) v) V} {ρ' : Representation ℂ (GG (k + 1) v) V'}
    (hs : Smooth ρ) (hs' : Smooth ρ') (hΛ : IsWhittakerFunctionalGL ρ ψ Λ) (hΛ' : IsWhittakerFunctionalGL ρ' ψ⁻¹ Λ') {Q R} (hR : KillsJacquetPairings ρ ρ' (k + 1) R)
    (R0 : Res ψ ρ ρ' Λ Λ' y1' Q (Nat.lt_succ_self k) (Nat.le_succ k)) : ∃ (y0 : V) (φ0 : SchwartzBruhatSpace (k + 1) v),
      Gd (fun g => Λ (ρ g y0) * Λ' (ρ' g y1') * φ0.1 (eA _ _ ᵥ* g.val)) ∧ φ0.1 0 = 0 ∧
      ∀ (E : Type) [AddCommGroup E] [Module ℂ E] τ (D : V →ₗ[ℂ] V' →ₗ[ℂ] SchwartzBruhatSpace (k + 1) v →ₗ[ℂ] E), TrilinearFormData ρ ρ' τ D →
        D y0 y1' φ0 = 0 → (∀ y y' φ, aeval (τ (unif v)) (nxt v k R Q) (D y y' φ) = 0) ∧
          ∀ y y' φ, φ.1 0 = 0 → aeval (sc τ (unif v)) Q (D y y' φ) = 0 := by
  obtain ⟨y0, G, K⟩ := R0
  have e : ρ.comp (emb le_rfl) = ρ := MonoidHom.ext fun g => by simp [emb_self]
  have e' : ρ'.comp (emb le_rfl) = ρ' := MonoidHom.ext fun g => by simp [emb_self]
  obtain ⟨j, s⟩ := (eventually_isCommonLevel hs hs' y0 y1').exists
  have om1 : tμ (k + 1) v (om (k + 1) (k + 1)) = tμ _ v fun _ => 1 := by rw [← embed_torus_one_eq_fundamentalCoweight le_rfl, emb_self]
  refine ⟨y0, bl (eA _ _) (-j), ?_, if_neg fun l => ?_, fun E _ _ τ D H z => ?_⟩
  · have := isUnitDetIndicator_succ le_rfl le_rfl hΛ hΛ' (j := j) (by rwa [e, e']) G
    simp only [emb_self] at this
    exact (congrArg MirabolicRankinSelberg.Gd (funext fun g => mul_rotate _ _ _)).mp this
  · change ‖(0 : Fin _ → Fv F v) - eA _ _‖ ≤ _ at l
    rw [zero_sub, norm_neg] at l
    have := (norm_le_pi_norm _ (Fin.last k)).trans l
    rw [lastBasisVector_last, norm_one] at this
    exact absurd this (not_le.2 (zpow_lt_one_of_neg₀ (one_lt_residueCard₇ v) (by have := s.1; omega)))
  obtain ⟨fl, I⟩ := H.ex
  have S := mirabolicDescentStep_of_equivariant (ψ := ψ) le_rfl le_rfl (τ := τ) (D := D) (fl := fl) (by rwa [e, e']) (by rwa [e, e'])
    (fun w hw => by simp [eq_one_of_Yk_of_le hw le_rfl]) (fun w hw => by simp [eq_one_of_Yk_of_le hw le_rfl])
  have z' : fl y0 y1' = 0 := by
    have := I j _ _ s _ fun x => norm_sub_le_of_bl_ne_zero
    rw [z, schwartzBruhatIntegral_ballIndicator] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (qC _)
  let T := aeval (sc τ (unif v)) Q
  have i0 : (ind (k + 1) v 0).1 0 = 1 := if_pos (norm_zero.le.trans (residueCard_zpow_pos _).le)
  have k1 : ∀ y y' φ, T (D y y' φ) = φ.1 0 • T (D y y' (ind _ v 0)) := fun y y' φ => by
    rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub, ← map_sub]
    exact I.zero H T (comm_aeval Q) (K E _ fl S z') y y' _ (by show φ.1 0 - φ.1 0 * (ind (k + 1) v 0).1 0 = 0; rw [i0, mul_one, sub_self])
  refine ⟨fun y y' φ => ?_, I.zero H T (comm_aeval Q) (K E _ fl S z')⟩
  rw [aeval_nxt_apply, k1, map_smul]
  let B1 : V →ₗ[ℂ] V' →ₗ[ℂ] E := D.compr₂ (T ∘ₗ LinearMap.applyₗ (ind (k + 1) v 0))
  refine smul_eq_zero_of_right _ (hR E B1 _ (fun w hw => by simp [rad_top hw]) (fun w hw => by simp [rad_top hw])
    (fun y y' => ?_) y y')
  rw [om1]
  have := k1 (ρ (tμ _ v fun _ => 1) y) (ρ' (tμ _ v fun _ => 1) y') (opM (tμ _ v fun _ => 1) (ind _ v 0))
  rw [H.e, leviOperator_apply, zero_vecMul, i0, one_smul, ← Module.End.mul_apply, (comm_aeval Q _).eq] at this
  exact this.symm
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {X : Type} {R : Rel v X} {x0 : X} {Q P Pd : ℂ[X]} {Ψ Ψd : X → ℂ → ℂ} {c : ℂ}
theorem rat' (U : Un R x0 Q) (h : SatisfiesLinearRelations R (fun t s => nt t (c - s)) Ψ) {a} (h0 : ∀ᶠ s in lR, Ψ x0 s = a) (x) :
    ∃ e, La v e ∧ ∀ᶠ s in lR, e s = Ψ x s * Q.eval (nt (unif v) (c - s)) := by
  let S : Submodule ℂ (ℂ → ℂ) :=
    { carrier := {f | ∃ e, La v e ∧ ∀ᶠ s in lR, f s = e s}
      zero_mem' := ⟨_, isLaurentPolynomialIn_const 0, by simp⟩
      add_mem' := fun ⟨_, a1, a2⟩ ⟨_, b1, b2⟩ => ⟨_, a1.add b1, (a2.and b2).mono fun s c => by simp [c.1, c.2]⟩
      smul_mem' := fun c _ ⟨_, a1, a2⟩ => ⟨_, (isLaurentPolynomialIn_const c).mul a1, a2.mono fun s c => by simp [c]⟩ }
  let τ0 : Representation ℂ (Fv F v)ˣ (ℂ → ℂ) :=
    { toFun := fun t => Algebra.lmul ℂ _ fun s => nt t (c - s)
      map_one' := by ext f s; simp [nt]
      map_mul' := fun a b => by ext f s; simp [nt_map_mul, mul_assoc] }
  have i : Jac.Inv τ0 S := fun t _ ⟨_, a1, a2⟩ => ⟨_, (La_nt_sub t c).mul a1, a2.mono fun s c => by simp [τ0, c]⟩
  have := U _ (Jac.quo τ0 S i) (fun x => S.mkQ (Ψ x)) (fun t e => by
      refine LinearMap.ext fun z => ?_
      obtain ⟨f, rfl⟩ := S.mkQ_surjective z
      exact congrArg S.mkQ (funext fun s => by simp [τ0, nt_eq_one_of_norm_eq_one e]))
    (fun x1 x2 x3 a b t e => (Submodule.Quotient.eq S (y := a • Ψ x2 + b • τ0 t (Ψ x3))).2
      ⟨_, isLaurentPolynomialIn_const 0, (h _ _ _ _ _ _ e).mono fun s c => by simp [τ0, c, mul_assoc]⟩)
    ((Submodule.Quotient.mk_eq_zero S).2 ⟨_, isLaurentPolynomialIn_const a, h0⟩) x
  rw [← map_aeval_of_intertwining S.mkQ (a := τ0 (unif v)) (fun _ => rfl)] at this
  obtain ⟨e, a1, a2⟩ := (Submodule.Quotient.mk_eq_zero S).1 this
  refine ⟨_, a1, a2.mono fun s c' => ?_⟩
  have := map_aeval_of_intertwining (LinearMap.proj s : (ℂ → ℂ) →ₗ[ℂ] ℂ) (a := τ0 (unif v))
    (b := algebraMap ℂ _ (nt (unif v) (c - s))) (fun _ => by simp [τ0]) Q (Ψ x)
  rw [aeval_algebraMap_apply, coe_aeval_eq_eval] at this
  simp only [LinearMap.proj_apply, Module.algebraMap_end_apply, smul_eq_mul] at this
  rw [← c', this]; ring
theorem gen_dvd {𝓘 : Set (ℂ → ℂ)} (G : GeneratesLFactorIdeal v 𝓘 P) {d : ℂ → ℂ} (hd : La v d)
    (h : ∀ Ψ ∈ 𝓘, ∃ e, La v e ∧ ∀ᶠ s in lR, e s = Ψ s * d s) : ∃ e, La v e ∧ ∀ s, d s = e s * P.eval (Xs v s) := by
  suffices ∃ g, La v g ∧ ∀ s, (1 : ℂ → ℂ) s * d s = g s * P.eval (Xs v s) by simpa using this
  exact Ja.span_quot G
    { carrier := {e | ∃ g, La v g ∧ ∀ s, e s * d s = g s * P.eval (Xs v s)}
      zero_mem' := ⟨_, isLaurentPolynomialIn_const 0, by simp⟩
      add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, fun s => by simp [b, d, add_mul]⟩
      smul_mem' := fun c e ⟨_, a, b⟩ => ⟨_, (isLaurentPolynomialIn_const c).mul a, fun s => by simp [b, mul_assoc]⟩ } fun Ψ m e q => by
    obtain ⟨g, a, b⟩ := h Ψ m
    refine ⟨g, a, congrFun (La.ext ((quot_iff.1 q).1.mul hd) (a.mul (isLaurentPolynomialIn_eval P)) ?_)⟩
    filter_upwards [b, (quot_iff.1 q).2] with s p r
    show e s * d s = g s * _
    rw [p, r]; ring
end
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m j : ℕ} {ψ χ : AddChar (Fv F v) Circle} {c : ℤ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {ρ : Representation ℂ (GG n v) V} {ρ' : Representation ℂ (GG m v) V'} {Λ : V →ₗ[ℂ] ℂ} {Λ' : V' →ₗ[ℂ] ℂ}
theorem WhittakerTypeFunctional.one (S : WhittakerTypeFunctional ρ ψ Λ) : ∃ y, Λ y = 1 := by
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 S.ne
  exact ⟨(Λ y)⁻¹ • y, by rw [map_smul]; exact inv_mul_cancel₀ hy⟩
theorem WhittakerTypeFunctional.wh {ρ : AutomorphicComparison.Rp (GG n v)} {Λ} (S : WhittakerTypeFunctional ρ.π ψ Λ) {W} : W ∈ Wh ρ ψ ↔ ∃ y, W = Wf ρ.π Λ y :=
  ⟨fun ⟨l, a, y, e⟩ => let ⟨c, hc⟩ := S.u l a
    ⟨c • y, e.trans (funext fun g => by simp [hc, Wf])⟩, fun ⟨y, e⟩ => ⟨Λ, S.w, y, e⟩⟩
theorem WhittakerTypeFunctional.cont (S : WhittakerTypeFunctional ρ ψ Λ) (y) : Continuous (Wf ρ Λ y) := ((orb_lc S.s y).comp Λ).continuous
theorem WhittakerTypeFunctional.uni (S : WhittakerTypeFunctional ρ ψ Λ) {u} (hu : UniT u) (y g) : Wf ρ Λ y (u * g) = ψ (supA u.val) * Wf ρ Λ y g := by
  rw [Wf, pi_mul, S.w u hu]; rfl
theorem WhittakerTypeFunctional.gauge (S : WhittakerTypeFunctional ρ ψ Λ) (y) : Gauge (Wf ρ Λ y) :=
  let ⟨_, h⟩ := exists_conductor ψ S.c S.c1; MirabolicRankinSelberg.gauge h S.a S.w y
theorem wl_inv_comp_dSign (h : IsWhittakerFunctionalGL ρ ψ Λ) : IsWhittakerFunctionalGL ρ ψ⁻¹ (Λ ∘ₗ ρ (dSign n _)) := fun u hu y => by
  rw [LinearMap.comp_apply, ← pi_mul, ← inv_mul_cancel_right (dSign n _ * u) (dSign n _), pi_mul,
    h (dSign n _ * u * (dSign n _)⁻¹) (hu.conj_diagonalGL _), superdiagonalSum_signDiagonal_conj, AddChar.inv_apply]; rfl
theorem comp_inj {g} {l l' : V →ₗ[ℂ] ℂ} (h : l ∘ₗ ρ g = l' ∘ₗ ρ g) : l = l' := by
  ext y; simpa [Jac.pi_inv'] using LinearMap.congr_fun h (ρ g⁻¹ y)
theorem inverseTranspose_antidiagonal_eq_self : invTranspose (Jn n (Fv F v)) = Jn n _ := Units.ext (by show ((Jn n _)⁻¹).valᵀ = _; rw [Jn_inv_eq_self, Jn_transpose_eq_self])
theorem WhittakerTypeFunctional.flip (S : WhittakerTypeFunctional ρ ψ Λ) : WhittakerTypeFunctional ρ ψ⁻¹ (Λ ∘ₗ ρ (dSign n _)) :=
  ⟨cont_inv S.c, inv_ne_one.2 S.c1, S.a, wl_inv_comp_dSign S.w, fun e => S.ne (comp_inj (e.trans (LinearMap.zero_comp _).symm)),
    fun l hl => let ⟨c, e⟩ := S.u _ (inv_inv ψ ▸ wl_inv_comp_dSign hl); ⟨c, comp_inj (g := dSign n _) (e.trans (by
      ext y; simp [← pi_mul, dSign_sq]))⟩, S.p, S.z⟩
theorem whittakerFunctional_tilde (h : IsWhittakerFunctionalGL ρ ψ Λ) : IsWhittakerFunctionalGL (tρ ρ) ψ⁻¹ (tΛ ρ Λ) := fun u hu y => by
  rw [tΛ, LinearMap.comp_apply, tρ_app, ← pi_mul, show Jn n _ * invTranspose u = starGL u * Jn n _ by
    rw [starGL_eq, mul_assoc _ (Jn n _), Jn_mul_self_eq_one, mul_one], pi_mul, h _ hu.star, superdiagonalSum_starGL hu, AddChar.inv_apply]; rfl
theorem continuous_inverseTranspose₂ : Continuous (invTranspose : GG n v → GG n v) := Units.continuous_iff.2
  ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
theorem inverseTranspose_torus (μ) : invTranspose (tμ n v μ) = tμ n v (-μ) := by
  rw [tμ_neg]; exact Units.ext (diagonal_transpose _)
theorem inverseTranspose_mem_radical {μ u} (h : u ∈ unipotentRadicalGL μ (Fv F v)) : invTranspose u ∈ unipotentRadicalGL (-μ : Fin n → ℤ) (Fv F v) :=
  mem_unipotentRadicalGL.2 fun a b l => (mem_unipotentRadicalGL.1 (inv_mem h) b a (by simpa using l)).trans (by simp [one_apply, eq_comm])
theorem cv_radGL_le_cv_radGL_neg (μ) : cv ρ (unipotentRadicalGL μ (Fv F v)) ≤ cv (tρ ρ) (unipotentRadicalGL (-μ) _) :=
  coinvariantsKer_le₂ fun u hu y => action_sub_mem_coinvariantsKer (π := tρ ρ) (inverseTranspose_mem_radical hu) y
theorem admissible_tilde (h : Admis ρ) : Admis (tρ ρ) := by
  refine ⟨Jac.smooth_comp h.1 _ continuous_inverseTranspose₂, fun J o => ?_⟩
  obtain ⟨S, f, hS⟩ := h.2 (J.comap (iT n v).toMonoidHom) (o.preimage continuous_inverseTranspose₂)
  exact ⟨S, f, fun y hy => hS y fun g hg => hy _ hg⟩
theorem WhittakerTypeFunctional.tilde_whittakerType (S : WhittakerTypeFunctional ρ ψ Λ) : WhittakerTypeFunctional (tρ ρ) ψ⁻¹ (tΛ ρ Λ) :=
  ⟨cont_inv S.c, inv_ne_one.2 S.c1, admissible_tilde S.a, whittakerFunctional_tilde S.w, fun e => S.ne (comp_inj (e.trans (LinearMap.zero_comp _).symm)),
    fun l hl => let ⟨c, e⟩ := S.u _ (inv_inv ψ ▸ whittakerFunctional_tilde hl); ⟨c, comp_inj (ρ := tρ ρ) (g := Jn n _) (e.trans (by
      ext y; simp [tΛ, tρ_app, ← pi_mul, inverseTranspose_antidiagonal_eq_self, Jn_mul_self_eq_one]))⟩,
    fun μ => let ⟨Q, a, b⟩ := S.p (-μ); ⟨Q, a, fun y => by
      have := cv_radGL_le_cv_radGL_neg _ (b y); rwa [neg_neg, ← inverseTranspose_torus] at this⟩,
    let ⟨c, e⟩ := S.z; ⟨c, by rw [← e, tρ_app]; congr 1; rw [show GeneralLinearGroup.scalar (Fin n) (-1 : (Fv F v)ˣ) = -1 from Units.ext (by simp [← diagonal_neg])]; exact Units.ext (by simp [invTranspose])⟩⟩
theorem whittakerTypeFunctional_of_mirabolic (S : MirabolicRankinSelberg.WhittakerFunctionalData ρ ψ Λ) : WhittakerTypeFunctional ρ ψ Λ :=
  ⟨S.c, S.c1, admissible_of_smooth_irreducible_GL v ρ S.s S.i, S.w, S.ne, fun l h => whittaker_functional_unique S.c S.c1 S.s S.i S.w h S.ne,
    fun μ => let ⟨Q, a, b⟩ := exists_monic_annihilating_jacquet S.s S.i μ; ⟨Q, a.ne_zero, b⟩,
    let ⟨c, hc⟩ := GelfandKazhdan.schur (admissible_of_smooth_irreducible_GL v _ S.s S.i) S.i (ρ (GeneralLinearGroup.scalar _ (-1))) fun a x => by
      rw [← pi_mul, ← pi_mul, GeneralLinearGroup.scalar_commute]
    ⟨c, by ext x; simpa using hc x⟩⟩
theorem convergent_f0 (S : WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeFunctional ρ' ψ⁻¹ Λ') (h : m < n) (x) : Cv (f0 ρ Λ ρ' Λ' h.le x) := by
  obtain ⟨c, C, A, A1, a⟩ := S.gauge x.1
  obtain ⟨c', C', A', A1', a'⟩ := S'.gauge x.2
  refine ⟨((S.cont _).comp (emb_cont _)).mul (S'.cont _), fun u hu g => ?_, c * m, C * C', A * A',
    one_le_mul_of_one_le_of_one_le A1 A1', fun μ k hk => ⟨fun z i => ?_, ?_⟩⟩
  · rw [f0, map_mul, S.uni (emb_uni _ hu), S'.uni hu, emb_sup, mul_mul_mul_comm, mul_comm (ψ _ : ℂ), inv_mul_val,
      one_mul]; rfl
  · have := chain ((a _ _ (emb_K h.le hk)).1 (by rw [← emb_t h.le, ← map_mul]; exact left_ne_zero_of_mul z))
      (m - i) (i.castLE h.le) ⟨m, h⟩ (by simp)
    have l : c * (m - i) ≤ c * m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    simp only [MirabolicRankinSelberg.ext, lt_irrefl, dif_neg, not_false_eq_true, Fin.val_castLE, i.2, dif_pos, ← Nat.cast_mul] at this
    exact le_trans (by omega) this
  · rw [f0, norm_mul, map_mul, emb_t]
    exact bd_mul (ext_sum h.le μ ▸ (a _ _ (emb_K h.le hk)).2) (a' μ k hk).2 (norm_nonneg _) (norm_nonneg _)
theorem convergent_fE {ρ : Representation ℂ (GG (n + 1) v) V} {ρ' : Representation ℂ (GG (n + 1) v) V'}
    (S : WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeFunctional ρ' ψ⁻¹ Λ') (x) : Cv (fE ρ Λ ρ' Λ' x) := by
  obtain ⟨c, C, A, A1, a⟩ := S.gauge x.1
  obtain ⟨c', C', A', A1', a'⟩ := S'.gauge x.2.1
  obtain ⟨l, hl⟩ := exists_bound_support_SB x.2.2
  obtain ⟨B, hB⟩ := x.2.2.2.1.continuous.bounded_above_of_compact_support x.2.2.2.2
  refine ⟨((S.cont _).mul (S'.cont _)).mul (x.2.2.2.1.continuous.comp
    (continuous_const.matrix_vecMul Units.continuous_val)), fun u hu g => ?_, c * n + l.toNat, C * C' * B, A * A' * 1,
    by rw [mul_one]; exact one_le_mul_of_one_le_of_one_le A1 A1', fun μ k hk => ⟨fun z i => ?_, ?_⟩⟩
  · rw [fE, S.uni hu, S'.uni hu, mul_mul_mul_comm, mul_comm (ψ _ : ℂ), inv_mul_val, one_mul, Units.val_mul,
      ← vecMul_vecMul, SymplecticTransfer.lastBasisVector_vecMul hu]; rfl
  · have := chain ((a _ _ hk).1 (left_ne_zero_of_mul (left_ne_zero_of_mul z))) (n - i) i (Fin.last n)
      (by have := i.2; simp; omega)
    have l1 : c * (n - i) ≤ c * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have l2 := not_lt.1 fun e => right_ne_zero_of_mul z (hl _ e)
    rw [Units.val_mul, ← vecMul_vecMul, norm_vecMul_K hk] at l2
    have l3 := (norm_le_pi_norm _ (Fin.last n)).trans l2
    rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂, tμ, diagonalGL_val, diagonal_apply_eq, norm_unif_zpow, zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ v)] at l3
    simp only [← Nat.cast_mul] at this
    omega
  · rw [fE, norm_mul, norm_mul]
    exact bd_mul (bd_mul (a μ k hk).2 (a' μ k hk).2 (norm_nonneg _) (norm_nonneg _))
      (by rw [one_pow, mul_one]; exact hB _) (by positivity) (norm_nonneg _)
theorem sgn_ne {ρ : AutomorphicComparison.Rp (GG n v)} {Λ} (S : WhittakerTypeFunctional ρ.π ψ Λ) : centralCharacterNegOne ρ ≠ 0 := fun z => by
  have : ρ.π (GeneralLinearGroup.scalar _ (-1)) = centralCharacterNegOne ρ • 1 := Classical.epsilon_spec
    (p := fun c : ℂ => ρ.π (GeneralLinearGroup.scalar _ (-1)) = c • 1) S.z
  rw [z, zero_smul] at this
  obtain ⟨y, hy⟩ := S.one
  rw [Jac.pi_eq_zero.1 (LinearMap.congr_fun this y)] at hy; simp at hy
theorem row_bd (S : WhittakerTypeFunctional ρ χ Λ) (hm : m ≤ n) {r : Fin j} (hr : m + r + 1 < n) (y : V) : ∃ R : ℤ, ∀ g (x : Fin j → Fin m → Fv F v),
    (∀ a : Fin j, r.val + 1 ≤ a → x a = 0) → Wf ρ Λ y (emb hm g * lw hm (of x)) ≠ 0 → ‖x r‖ ≤ qv v ^ R := by
  obtain ⟨c, h⟩ := exists_conductor χ S.c S.c1
  have hc : m ≤ m + r + 1 := by omega
  have lc : IsLocallyConstant fun w : Fin m → Fv F v => ρ (xk hr (LeadingInclusionMatrix (Fv F v) _ m *ᵥ w)) y :=
    ((XD_xk_of_smooth hr S.s).lc y).comp_continuous (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨ε, hε, e⟩ := Metric.eventually_nhds_iff.1 (lc.eventually_eq 0)
  obtain ⟨k, hk⟩ := exists_residueCard_zpow_le (v := v) (half_pos hε)
  refine ⟨c - k, fun g x hx z => not_lt.1 fun l => ?_⟩
  obtain ⟨w, w1, w2⟩ := Cond.exists_dot h l
  have := e (y := w) (by rw [dist_zero_right]; exact (w1.trans hk).trans_lt (half_lt_self hε))
  rw [mulVec_zero, xk_map_zero, map_one, Module.End.one_apply] at this
  have p : emb hm g * lw hm (of x) = emb hr.le (emb hc g * lw hc (of x)) := by
    rw [map_mul, emb_emb, embed_lowerUnipotent hc hr.le (x := of x) fun a l => hx a (by omega)]
  have q := S.uni (uniT_xk hr ((emb hc g * lw hc (of x)).val *ᵥ (LeadingInclusionMatrix (Fv F v) _ m *ᵥ w))) y (emb hr.le (emb hc g * lw hc (of x)))
  rw [← embed_mul_columnUnipotent, Wf, pi_mul, this, ← p, supA_xk_eq_dotProduct, dotProduct_comm, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul,
    show eA (m + r + 1) (Fv F v) ᵥ* ((emb hc g * lw hc (of x)).val * LeadingInclusionMatrix (Fv F v) (m + r + 1) m) = x r from funext fun i => by
      have := i.2
      rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂, mul_leadingInclusionMatrix_apply hc, embed_mul_lowerUnipotent_val, Matrix.add_apply, upperLeftEmbedMatrix_apply, lowerBlockMatrix_apply, dif_neg (by simp),
        dif_pos (by simp), one_apply_ne (by simp [Fin.ext_iff]; omega), zero_add]
      simp, dotProduct_comm] at q
  exact w2 (Circle.coe_eq_one.1 ((mul_eq_right₀ z).1 q.symm))
theorem x_supp (S : WhittakerTypeFunctional ρ χ Λ) (hm : m ≤ n) (hj : m + j < n) (r : ℕ) : ∀ y : V, ∀ᶠ R : ℤ in atTop,
    ∀ g (x : Fin j → Fin m → Fv F v), (∀ a : Fin j, r ≤ a → x a = 0) →
      Wf ρ Λ y (emb hm g * lw hm (of x)) ≠ 0 → x ∈ MatrixNormBall v j m R := by
  induction r with
  | zero =>
    refine fun y => .of_forall fun R g x h _ a b => ?_
    rw [h a (Nat.zero_le _)]; exact norm_zero.le.trans (residueCard_zpow_pos _).le
  | succ r ih =>
    intro y
    by_cases l : r < j
    swap; · exact (ih y).mono fun R h g x _ => h g x fun a e => absurd a.2 (by omega)
    obtain ⟨R1, h1⟩ := row_bd S hm (r := ⟨r, l⟩) (by simp; omega) y
    have fin := Jac.orb_fin S.s ((isCompact_matrixNormBall (j := j) R1).image (continuous_lowerUnipotent₃ hm)) y
    filter_upwards [(eventually_all_finite fin).2 fun y _ => ih y, eventually_ge_atTop R1] with R h2 h3 g x hx z
    have b := h1 g x hx z
    have s : ∀ a, ‖x ⟨r, l⟩ a‖ ≤ qv v ^ R1 := fun a => (norm_le_pi_norm _ a).trans b
    have := h2 _ ⟨_, ⟨Pi.single ⟨r, l⟩ (x ⟨r, l⟩), fun a b => by
      by_cases e : a = ⟨r, l⟩
      · rw [e, Pi.single_eq_same]; exact s b
      · rw [Pi.single_eq_of_ne e]; exact norm_zero.le.trans (residueCard_zpow_pos _).le, rfl⟩, rfl⟩ g (Function.update x ⟨r, l⟩ 0)
      (fun a e => by
        by_cases p : a = ⟨r, l⟩
        · rw [p, Function.update_self]
        · rw [Function.update_of_ne p, hx a (by have : a.val ≠ r := fun c => p (Fin.ext c); omega)]) (by
      rwa [Wf, ← pi_mul, mul_assoc, ← lowerUnipotent_add₃, show of (Function.update x ⟨r, l⟩ 0) + of (Pi.single ⟨r, l⟩ (x ⟨r, l⟩)) =
        of x from funext fun a => by
          show Function.update x ⟨r, l⟩ 0 a + Pi.single (M := fun _ => Fin m → Fv F v) ⟨r, l⟩ (x ⟨r, l⟩) a = x a
          by_cases p : a = ⟨r, l⟩
          · rw [p, Function.update_self, Pi.single_eq_same, zero_add]
          · rw [Function.update_of_ne p, Pi.single_eq_of_ne p, add_zero]])
    intro a b
    by_cases p : a = ⟨r, l⟩
    · rw [p]; exact (s b).trans (residueCard_zpow_mono h3)
    · have := this a b; rwa [Function.update_of_ne p] at this
theorem lowerUnipotentIntegral_eq_whittaker (S : WhittakerTypeFunctional ρ χ Λ) (hm : m ≤ n) (hj : m + j < n) (y) :
    (∃ z, ∀ g, LowerUnipotentIntegral j ρ Λ hm y g = Wf ρ Λ z (emb hm g)) ∧
    ∀ g, Integrable (fun x => Wf ρ Λ y (emb hm g * lw hm (of x))) (mM v j m) := by
  obtain ⟨R, h⟩ := (x_supp S hm hj j y).exists
  replace h := fun g x => h g x fun a e => absurd a.2 (by omega)
  obtain ⟨z, hz⟩ := GelfandKazhdan.ex_int ((orb_lc S.s y).comp_continuous (continuous_lowerUnipotent₃ (j := j) hm)) (mM v j m) (isCompact_matrixNormBall R)
  refine ⟨⟨z, fun g => ?_⟩, fun g => ((S.cont y).comp (continuous_const.mul (continuous_lowerUnipotent₃ hm))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_matrixNormBall R) (h g))⟩
  rw [LowerUnipotentIntegral, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by_contra fun c => hx (h g x c)]
  simpa only [Wf, pi_mul, LinearMap.comp_apply, Function.comp] using (hz (Λ ∘ₗ ρ (emb hm g))).symm
theorem lowerUnipotentIntegral_linear (S : WhittakerTypeFunctional ρ χ Λ) (hm : m ≤ n) (hj : m + j < n) (a b : ℂ) (y y' g) :
    LowerUnipotentIntegral j ρ Λ hm (a • y + b • y') g = a * LowerUnipotentIntegral j ρ Λ hm y g + b * LowerUnipotentIntegral j ρ Λ hm y' g := by
  rw [LowerUnipotentIntegral, LowerUnipotentIntegral, LowerUnipotentIntegral, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (((lowerUnipotentIntegral_eq_whittaker S hm hj y).2 g).const_mul a) (((lowerUnipotentIntegral_eq_whittaker S hm hj y').2 g).const_mul b)]
  simp [Wf]
theorem lowerUnipotentIntegral_block_equivariant (S : WhittakerTypeFunctional ρ χ Λ) (hm : m ≤ n) {N : GG n v} (hN : UniT N) (B : GG j v) (hB : ‖B.val.det‖ = 1)
    (h1 : (LeadingInclusionMatrix (Fv F v) n m)ᵀ * N.val = (LeadingInclusionMatrix (Fv F v) n m)ᵀ) (h2 : N.val * LeadingInclusionMatrix (Fv F v) n m = LeadingInclusionMatrix (Fv F v) n m)
    (h3 : N.val * ShiftedInclusionMatrix (Fv F v) n m j * B.val = ShiftedInclusionMatrix (Fv F v) n m j) (y g) :
    LowerUnipotentIntegral j ρ Λ hm (ρ N y) g = χ (supA N.val) * LowerUnipotentIntegral j ρ Λ hm y g := by
  rw [LowerUnipotentIntegral, LowerUnipotentIntegral, ← int_left B hB fun x => Wf ρ Λ y (emb hm g * lw hm x), ← integral_const_mul]
  congr 1; funext x
  rw [← S.uni hN, ← emb_mul_lw_mul_eq_mul_emb_mul_lw hm h1 h2 h3, Wf, Wf, pi_mul _ N]
theorem lowerUnipotentIntegral_transvection (S : WhittakerTypeFunctional ρ χ Λ) (hm : m < n) {p q : Fin n} (h : p ≠ q) (h1 : m ≤ p.val) (h2 : p.val + 1 < n)
    (h3 : q.val < m ∨ p < q) (t y g) : LowerUnipotentIntegral (n - m - 1) ρ Λ hm.le (ρ (WhittakerFunctionals.tv h t) y) g =
      χ (supA (WhittakerFunctionals.tv h t).val) * LowerUnipotentIntegral (n - m - 1) ρ Λ hm.le y g := by
  have := q.2
  rcases h3 with l | l
  · rw [GelfandKazhdan.supA_tv_eq_ite_mul, if_neg (by omega), zero_mul, AddChar.map_zero_eq_one, Circle.coe_one, one_mul,
      ← IJ_apply_lw hm.le (Pi.single ⟨p - m, by omega⟩ (Pi.single ⟨q, l⟩ t)) y g]
    congr 3
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [WhittakerFunctionals.transvectionGL_val_apply, lowerUnipotent_val₃, Matrix.add_apply, lowerBlockMatrix_apply]
    simp only [of_apply, Pi.single_apply, Fin.ext_iff, ite_apply, Pi.zero_apply]
    congr 1; split_ifs <;> first | rfl | omega
  have l' : p.val < q.val := l
  have e1 : ((LeadingInclusionMatrix (Fv F v) n m)ᵀ * (WhittakerFunctionals.tv h t).val : Matrix (Fin m) (Fin n) (Fv F v)) = (LeadingInclusionMatrix (Fv F v) n m)ᵀ := Matrix.ext fun a b => by
    have := a.2
    rw [leadingInclusionMatrix_transpose_mul_apply hm.le, WhittakerFunctionals.transvectionGL_val_apply, if_neg (by simp [Fin.ext_iff]; omega), add_zero]; simp [LeadingInclusionMatrix, one_apply, Fin.ext_iff, eq_comm]
  have e2 : ((WhittakerFunctionals.tv h t).val * LeadingInclusionMatrix (Fv F v) n m : Matrix (Fin n) (Fin m) (Fv F v)) = LeadingInclusionMatrix (Fv F v) n m := Matrix.ext fun a b => by
    have := b.2
    rw [mul_leadingInclusionMatrix_apply hm.le, WhittakerFunctionals.transvectionGL_val_apply, if_neg (by simp [Fin.ext_iff]; omega), add_zero]; simp [LeadingInclusionMatrix, one_apply, Fin.ext_iff]
  have e3 : ∀ a b, ((WhittakerFunctionals.tv h t).val * ShiftedInclusionMatrix (Fv F v) n m (n - m - 1) : Matrix (Fin n) (Fin (n - m - 1)) (Fv F v)) a b =
      (WhittakerFunctionals.tv h t).val a ⟨m + b, by omega⟩ := fun a b => by
    rw [mul_apply, Finset.sum_eq_single ⟨m + b, by omega⟩ (fun i _ e => by
      rw [ShiftedInclusionMatrix, of_apply, if_neg fun c => e (Fin.ext c), mul_zero]) (by simp), ShiftedInclusionMatrix, of_apply, if_pos rfl, mul_one]
  by_cases c : q.val + 1 < n
  · have ne : (⟨p - m, by omega⟩ : Fin (n - m - 1)) < ⟨q - m, by omega⟩ := by simp; omega
    refine lowerUnipotentIntegral_block_equivariant S hm.le (GelfandKazhdan.unitriangular_transvection l t) (WhittakerFunctionals.tv ne.ne t)⁻¹ (by rw [(GelfandKazhdan.unitriangular_transvection ne t).inv.det, norm_one]) e1 e2 ?_ y g
    rw [show ((WhittakerFunctionals.tv h t).val * ShiftedInclusionMatrix (Fv F v) n m (n - m - 1) : Matrix (Fin n) (Fin (n - m - 1)) (Fv F v)) =
      ShiftedInclusionMatrix (Fv F v) n m (n - m - 1) * (WhittakerFunctionals.tv ne.ne t).val from
      Matrix.ext fun a b => ?_, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    have := b.2
    rw [e3, shiftedInclusionMatrix_mul_apply]
    simp only [WhittakerFunctionals.transvectionGL_val_apply, one_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega | exact add_zero _
  · refine lowerUnipotentIntegral_block_equivariant S hm.le (GelfandKazhdan.unitriangular_transvection l t) 1 (by simp) e1 e2 (Matrix.ext fun a b => ?_) y g
    have := b.2
    rw [Units.val_one, Matrix.mul_one, e3, WhittakerFunctionals.transvectionGL_val_apply, if_neg (by simp [Fin.ext_iff]; omega), add_zero]
    simp [ShiftedInclusionMatrix, one_apply, Fin.ext_iff]
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m k : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {Λ : V →ₗ[ℂ] ℂ} {Λ' : V' →ₗ[ℂ] ℂ}
abbrev Xp (ρ : Representation ℂ (GG n v) V) (μ : Fin n → ℤ) := SquareIntegrableExponents.Ex ρ (unipotentRadicalGL μ (Fv F v)) (tμ n v μ)
theorem ex_R {ρ : Representation ℂ (GG n v) V} {ρ' : Representation ℂ (GG m v) V'} {χ} (S : WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeFunctional ρ' χ Λ') :
    ∃ R : ℕ → ℂ[X], (∀ j, (R j).Monic) ∧ (∀ j, KillsJacquetPairings ρ ρ' j (R j)) ∧
      ∀ j z, (R j).eval z = 0 → ∃ a a', Xp ρ (om n j) a ∧ Xp ρ' (om m j) a' ∧ z = a * a' := by
  choose A a b using fun j => (S.p (om n j)).elim fun Q h => ex_poly h.1 h.2
  choose A' a' b' using fun j => (S'.p (om m j)).elim fun Q h => ex_poly h.1 h.2
  refine ⟨fun j => RankinSelbergRootPolynomial (A j) (A' j), fun j => rootPolynomial_monic _, fun j => killsJacquetPairings_rootPolynomial (b j) (b' j), fun j z h => ?_⟩
  obtain ⟨x, hx, h⟩ := Multiset.mem_bind.1 (rootPolynomial_eval_eq_zero_iff.1 h)
  obtain ⟨y, hy, h⟩ := Multiset.mem_map.1 h
  exact ⟨x, y, (a _ _).1 hx, (a' _ _).1 hy, h.symm⟩
section
variable {ρ : Representation ℂ (GG (n + 1) v) V} {ρ' : Representation ℂ (GG (n + 1) v) V'}
theorem zetaIntegrals_satisfy_relations_equal_rank (S : WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeFunctional ρ' ψ⁻¹ Λ') :
    SatisfiesLinearRelations (EqualRankLinearRelation ρ ρ').r (fun t s => nt t (0 - s)) fun x => QuotientZetaIntegral 0 (fE ρ Λ ρ' Λ' x) := by
  refine quotientZetaIntegral_satisfies_relations (convergent_fE S S') ?_
  rintro _ ⟨y, y', φ⟩ ⟨z, z', χ⟩ a b g (⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e, e'⟩ | ⟨rfl, e, e'⟩⟩ | ⟨rfl, rfl, rfl⟩) k
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e; simp [fE, Wf]; ring
  · simp only at e e'; simp [fE, Wf, e, e']; ring
  · simp only at e e'; simp [fE, Wf, e, e']; ring
  · simp [fE, Wf, leviOperator_apply]
theorem core_eq (S : WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeFunctional ρ' ψ⁻¹ Λ') {R} (hR : ∀ j, 0 < j → j ≤ n + 1 → KillsJacquetPairings ρ ρ' j (R j)) :
    ∃ x0 a, Un (EqualRankLinearRelation ρ ρ').r x0 (DescentPolynomial v R (n + 1)) ∧ a ≠ 0 ∧ (∀ᶠ s in lR, QuotientZetaIntegral 0 (fE ρ Λ ρ' Λ' x0) s = a) ∧ x0.2.2.1 0 = 0 := by
  obtain ⟨y1', e'⟩ := S'.one
  obtain ⟨y0, φ0, G, p0, K⟩ := res_top S.s S'.s S.w S'.w (hR _ n.succ_pos le_rfl)
    (res_all S S' e' n (fun j a b => hR j a (b.trans n.le_succ)) _ _)
  obtain ⟨a, a0, ha⟩ := exists_Zt_eventually_const (convergent_fE S S' (y0, y1', φ0)) G 0
  have U : Un (EqualRankLinearRelation ρ ρ').r (y0, y1', φ0) (DescentPolynomial v R (n + 1)) := fun E _ _ τ B u s z x => by
    have l : ∀ x1 x2 x3 a b, EqualRankLinearRelation ρ ρ' x1 x2 x3 a b 1 → B x1 = a • B x2 + b • B x3 := fun x1 x2 x3 a b r => by
      simpa using s _ _ _ _ _ _ ⟨1, rfl, r⟩
    exact (K E τ (mkL (fun y => mkL (fun y' => mkL (fun φ => B (y, y', φ))
      fun a b p q => l _ _ _ _ _ (.inl ⟨rfl, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩))
      fun a b p q => LinearMap.ext fun φ => l _ (_, _, φ) (_, _, φ) _ _ (.inl ⟨rfl, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩))
      fun a b p q => LinearMap.ext₂ fun y' φ => l _ (_, y', φ) (_, y', φ) _ _ (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩))
      ⟨S.s, S'.s, u, fun g y y' φ => by
        simpa [mkL] using s _ (y, y', φ) (y, y', φ) _ _ _ ⟨g, rfl, .inr ⟨rfl, rfl, rfl⟩⟩⟩ z).1 x.1 x.2.1 x.2.2
  exact ⟨_, a, U, a0, ha, p0⟩
theorem gen_eq (S : WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeFunctional ρ' ψ⁻¹ Λ') : ∃ P, GeneratesLFactorIdeal v (Set.range fun x => QuotientZetaIntegral 0 (fE ρ Λ ρ' Λ' x)) P := by
  obtain ⟨R, m, hR, -⟩ := ex_R S S'
  obtain ⟨x0, a, U, a0, ha, -⟩ := core_eq S S' fun j _ _ => hR j
  obtain ⟨g, hg⟩ := exists_norm_det_eq_qv (v := v) (Nat.succ_pos n)
  exact exists_lFactor_generator_range (descentPolynomial_ne m _) U (zetaIntegrals_satisfy_relations_equal_rank S S') a0 ha fun x => ⟨_, _, hg, g, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
theorem le_eq {ρ ρ' : AutomorphicComparison.Rp (GG (n + 1) v)} {Λ Λ'} (S : WhittakerTypeFunctional ρ.π ψ Λ) (S' : WhittakerTypeFunctional ρ'.π ψ⁻¹ Λ') :
    ∃ P Pd ε, LEpsilonFactorsOfEq ρ ρ' ψ P Pd ε := by
  obtain ⟨c, h⟩ := exists_conductor ψ S.c S.c1
  obtain ⟨R, m, hR, -⟩ := ex_R S S'
  obtain ⟨x0, a, U, a0, ha, -⟩ := core_eq S S' fun j _ _ => hR j
  obtain ⟨P, G⟩ := gen_eq S S'
  obtain ⟨Pd, Gd⟩ := gen_eq S.tilde_whittakerType S'.tilde_whittakerType
  let H : SchwartzBruhatEnd (n + 1) v := ((selfDualVolume₂ ψ ^ (n + 1) : ℝ) : ℂ) • Cond.W h
  have hH : ∀ φ : SchwartzBruhatSpace (n + 1) v, hat ψ φ.1 = (H φ).1 := fun _ => rfl
  obtain ⟨ε, hε⟩ := fe (descentPolynomial_ne m _) U (zetaIntegrals_satisfy_relations_equal_rank S S') (Pd := Pd)
    (Ψd := fun x => QuotientZetaIntegral 0 (fE (tρ ρ.π) (tΛ ρ.π Λ) (tρ ρ'.π) (tΛ ρ'.π Λ') (x.1, x.2.1, H x.2.2)))
    (quotientZetaIntegral_satisfies_dual_relations (fun x => convergent_fE S.tilde_whittakerType S'.tilde_whittakerType _) (by
      rintro _ ⟨y, y', φ⟩ ⟨z, z', χ⟩ a b g (⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e, e'⟩ | ⟨rfl, e, e'⟩⟩ | ⟨rfl, rfl, rfl⟩) k
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e; simp [fE, Wf, inverseTranspose_one₃, E2.nd]; ring
      · simp only at e e'; simp [fE, Wf, e, e', inverseTranspose_one₃, E2.nd]; ring
      · simp only at e e'; simp [fE, Wf, e, e', inverseTranspose_one₃, E2.nd]; ring
      · have := LinearMap.congr_fun (Cond.weylOperator_mul_leviOperator h g) χ
        simp only [Module.End.mul_apply, LinearMap.smul_apply] at this
        simp only [fE, Wf, tρ_app' (ρ := ρ.π) g, tρ_app' (ρ := ρ'.π) g, H, LinearMap.smul_apply, this, pi_mul,
          Submodule.coe_smul, Pi.smul_apply, leviOperator_apply, Units.val_mul, vecMul_vecMul, smul_eq_mul, E2.nd,
          mul_zero, zero_sub, Complex.cpow_neg_one, Complex.ofReal_inv]
        ring)) a0 ha G fun x => Gd.2.1 _ ⟨_, rfl⟩
  have sg := pow_ne_zero (n + 1 - 1) (sgn_ne S')
  refine ⟨P, Pd, fun s => ε s / centralCharacterNegOne ρ' ^ (n + 1 - 1), ?_, ?_, fun W hW W' hW' Φ hΦ e e' p q s => ?_⟩
  · convert G; ext Ψ
    simp only [S.wh, S'.wh, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨by rintro ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, Φ, hΦ, rfl⟩; exact ⟨_, (equalRank_integral_eq_quotientZetaIntegral y y' ⟨Φ, hΦ⟩).symm⟩,
      by rintro ⟨⟨y, y', φ⟩, rfl⟩; exact ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, _, φ.2, (equalRank_integral_eq_quotientZetaIntegral y y' φ).symm⟩⟩
  · convert Gd; ext Ψ
    simp only [S.wh, S'.wh, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨by rintro ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, Φ, hΦ, rfl⟩; exact ⟨_, by
        rw [tilde_Wf, tilde_Wf]; exact (equalRank_integral_eq_quotientZetaIntegral y y' ⟨Φ, hΦ⟩).symm⟩,
      by rintro ⟨⟨y, y', φ⟩, rfl⟩; exact ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, _, φ.2, by
        rw [tilde_Wf, tilde_Wf]; exact (equalRank_integral_eq_quotientZetaIntegral y y' φ).symm⟩⟩
  · obtain ⟨y, rfl⟩ := S.wh.1 hW
    obtain ⟨y', rfl⟩ := S'.wh.1 hW'
    rw [tilde_Wf, tilde_Wf, hH ⟨Φ, hΦ⟩, equalRank_integral_eq_quotientZetaIntegral] at q
    rw [mul_div_cancel₀ _ sg]
    exact hε (y, y', ⟨Φ, hΦ⟩) e e' (equalRank_integral_eq_quotientZetaIntegral y y' ⟨Φ, hΦ⟩ ▸ p) q s
end
variable {ρ : Representation ℂ (GG n v) V} {ρ' : Representation ℂ (GG m v) V'}
theorem whittakerFunction_transvection (S : WhittakerTypeFunctional ρ ψ Λ) (hm : m ≤ n) {p q : Fin n} (h : p < q) (t) (l : m + 1 ≤ q.val) (y g) :
    Wf ρ Λ (ρ (WhittakerFunctionals.tv h.ne t) y) (emb hm g) = ψ (supA (WhittakerFunctionals.tv h.ne t).val) * Wf ρ Λ y (emb hm g) := by
  obtain ⟨q, hq⟩ := q
  obtain ⟨c, rfl⟩ : ∃ c, q = c + 1 := ⟨q - 1, by simp only at l; omega⟩
  have hc : m ≤ c := Nat.le_of_succ_le_succ l
  rw [show WhittakerFunctionals.tv h.ne t = xk hq (Pi.single ⟨p, h⟩ t) from (xk_single_eq_tv hq ⟨p, h⟩ t).symm, Wf, ← pi_mul,
    ← emb_emb hq.le (hc.trans (Nat.le_succ c)), embed_mul_columnUnipotent, pi_mul, S.w _ (uniT_xk _ _), supA_xk_eq_dotProduct, supA_xk_eq_dotProduct, dotProduct_comm,
    dotProduct_mulVec, ← emb_emb (Nat.le_succ c) hc, eA_vecMul_emb, dotProduct_comm]; rfl
theorem zetaIntegrals_satisfy_relations_unequal_rank (S : WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeFunctional ρ' ψ⁻¹ Λ') (hm : m < n) (c) :
    SatisfiesLinearRelations (LowerRankLinearRelation ψ ρ ρ' hm).r (fun t s => nt t (c - s)) fun x => QuotientZetaIntegral c (f0 ρ Λ ρ' Λ' hm.le x) := by
  refine quotientZetaIntegral_satisfies_relations (convergent_f0 S S' hm) ?_
  rintro _ ⟨y, y'⟩ ⟨z, z'⟩ a b g (⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, p, q, h, t, l, rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩) k
  · simp only at e; simp [f0, Wf, e]; ring
  · simp only at e; simp [f0, Wf, e]; ring
  · simp only [f0, whittakerFunction_transvection S hm.le h t l]; ring
  · simp [f0, Wf]
theorem core_lt (S : WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeFunctional ρ' ψ⁻¹ Λ') (hm : m < n) (c) {R} (hR : ∀ j, 0 < j → j ≤ m → KillsJacquetPairings ρ ρ' j (R j)) :
    ∃ x0 a, Un (LowerRankLinearRelation ψ ρ ρ' hm).r x0 (DescentPolynomial v R m) ∧ a ≠ 0 ∧ ∀ᶠ s in lR, QuotientZetaIntegral c (f0 ρ Λ ρ' Λ' hm.le x0) s = a := by
  obtain ⟨y1', e'⟩ := S'.one
  obtain ⟨y0, G, K⟩ := res_all S S' e' m hR hm le_rfl
  simp only [emb_self] at G
  obtain ⟨a, a0, ha⟩ := exists_Zt_eventually_const (convergent_f0 S S' hm (y0, y1')) G c
  have U : Un (LowerRankLinearRelation ψ ρ ρ' hm).r (y0, y1') (DescentPolynomial v R m) := fun E _ _ τ B u s z x => by
    have l : ∀ x1 x2 x3 a b, LowerRankLinearRelation ψ ρ ρ' hm x1 x2 x3 a b 1 → B x1 = a • B x2 + b • B x3 := fun x1 x2 x3 a b r => by
      simpa using s _ _ _ _ _ _ ⟨1, rfl, r⟩
    refine K E τ (mkL (fun y => mkL (fun y' => B (y, y'))
      fun a b p q => l _ _ _ _ _ (.inl ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩))
      fun a b p q => LinearMap.ext fun y' => l _ (_, y') (_, y') _ _ (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩))
      ⟨u, fun g y y' => ?_, fun w hw => ?_, fun w hw y y' => by simp [eq_one_of_Yk_of_le hw (Nat.le_succ m)],
        fun h => absurd h (lt_irrefl m)⟩ z x.1 x.2
    · simpa [mkL, emb_self] using s _ (y, y') (y, y') _ _ _ ⟨g, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
    · refine isUnipotentTrivialColumns_induction (fun w => ∀ y y', B (ρ w y, y') = (ψ (supA w.val) : ℂ) • B (y, y')) (by simp)
        (fun a b ua ub p q y y' => ?_) (fun p q h t i y y' => ?_) hw
      · rw [pi_mul, p, q, superdiagonalSum_mul ua ub, AddChar.map_add_eq_mul, Circle.coe_mul, mul_smul]
      · simpa using l _ (y, y') (y, y') _ _ (.inl ⟨rfl, .inr (.inr ⟨rfl, p, q, h, t, i, rfl, rfl⟩)⟩)
  exact ⟨_, a, U, a0, ha⟩
theorem gen_lt (S : WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeFunctional ρ' ψ⁻¹ Λ') (hm : m < n) (m0 : 0 < m) (c) :
    ∃ P, GeneratesLFactorIdeal v (Set.range fun x => QuotientZetaIntegral c (f0 ρ Λ ρ' Λ' hm.le x)) P := by
  obtain ⟨R, m, hR, -⟩ := ex_R S S'
  obtain ⟨x0, a, U, a0, ha⟩ := core_lt S S' hm c fun j _ _ => hR j
  obtain ⟨g, hg⟩ := exists_norm_det_eq_qv (v := v) m0
  exact exists_lFactor_generator_range (descentPolynomial_ne m _) U (zetaIntegrals_satisfy_relations_unequal_rank S S' hm c) a0 ha fun x => ⟨_, _, hg, g, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
theorem le_lt {ρ : AutomorphicComparison.Rp (GG n v)} {ρ' : AutomorphicComparison.Rp (GG m v)} {Λ Λ'} (S : WhittakerTypeFunctional ρ.π ψ Λ) (S' : WhittakerTypeFunctional ρ'.π ψ⁻¹ Λ')
    (hm : m < n) (m0 : 0 < m) : ∃ P Pd ε, LEpsilonFactorsOfLt ρ ρ' ψ P Pd ε := by
  obtain ⟨R, mo, hR, -⟩ := ex_R S S'
  obtain ⟨x0, a, U, a0, ha⟩ := core_lt S S' hm (((n : ℂ) - m) / 2) fun j _ _ => hR j
  obtain ⟨P, G⟩ := gen_lt S S' hm m0 (((n : ℂ) - m) / 2)
  obtain ⟨Pd, Gd⟩ := gen_lt S.tilde_whittakerType S'.tilde_whittakerType hm m0 (((n : ℂ) - m) / 2)
  have hj : m + (n - m - 1) < n := by omega
  let fd : ρ.Y × ρ'.Y → GG m v → ℂ := fun x g => (selfDualVolume₂ ψ ^ ((n - m - 1) * m) : ℝ) *
    LowerUnipotentIntegral (n - m - 1) (tρ ρ.π) (tΛ ρ.π Λ) hm.le (tρ ρ.π (partialLongWeylElement₂ n m v) x.1) g * Wf (tρ ρ'.π) (tΛ ρ'.π Λ') x.2 g
  have red : ∀ x, ∃ x', fd x = f0 (tρ ρ.π) (tΛ ρ.π Λ) (tρ ρ'.π) (tΛ ρ'.π Λ') hm.le x' := fun x => by
    obtain ⟨z, hz⟩ := (lowerUnipotentIntegral_eq_whittaker S.tilde_whittakerType hm.le hj (tρ ρ.π (partialLongWeylElement₂ n m v) x.1)).1
    exact ⟨(((selfDualVolume₂ ψ ^ ((n - m - 1) * m) : ℝ) : ℂ) • z, x.2), funext fun g => by
      simp only [fd, hz, f0, Wf, map_smul, smul_eq_mul]⟩
  obtain ⟨ε, hε⟩ := fe (descentPolynomial_ne mo _) U (zetaIntegrals_satisfy_relations_unequal_rank S S' hm _) (Pd := Pd) (Ψd := fun x => QuotientZetaIntegral _ (fd x))
    (quotientZetaIntegral_satisfies_dual_relations (fun x => let ⟨_, e⟩ := red x; e ▸ convergent_f0 S.tilde_whittakerType S'.tilde_whittakerType hm _) (by
      rintro _ ⟨y, y'⟩ ⟨z, z'⟩ a b g (⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, p, q, h, t, l, rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩) k
      · simp only at e
        simp only [fd, e, map_add, map_smul, lowerUnipotentIntegral_linear S.tilde_whittakerType hm.le hj, inverseTranspose_one₃, mul_one, E2.normDetPow_of_mem_integralGL _ (one_mem _)]; ring
      · simp only at e
        simp only [fd, e, Wf, map_add, map_smul, inverseTranspose_one₃, mul_one, E2.normDetPow_of_mem_integralGL _ (one_mem _), smul_eq_mul]; ring
      · have := p.2
        have := q.2
        have h' : p.val < q.val := h
        simp only [fd]
        rw [tρ_app' (ρ := ρ.π) (WhittakerFunctionals.tv _ _), ← pi_mul, weylElement_mul_inverseTranspose_transvection hm.le, pi_mul, lowerUnipotentIntegral_transvection S.tilde_whittakerType hm _
          (by rw [tailReversal_val]; split_ifs <;> omega) (by rw [tailReversal_val]; split_ifs <;> omega)
          (by rw [Fin.lt_def, tailReversal_val, tailReversal_val]; split_ifs <;> omega), GelfandKazhdan.supA_tv_eq_ite_mul, GelfandKazhdan.supA_tv_eq_ite_mul, AddChar.inv_apply,
          if_congr (show (sg hm.le p).val = (sg hm.le q).val + 1 ↔ q.val = p.val + 1 by
            rw [tailReversal_val, tailReversal_val]; split_ifs <;> omega) rfl rfl, mul_neg, neg_neg]
        ring
      · simp only [fd]
        rw [tρ_app' (ρ := ρ.π) (emb _ _), tρ_app' (ρ := ρ'.π) g, inverseTranspose_embed, ← pi_mul, w_emb, pi_mul, IJ_apply_emb,
          show 2 * (((n : ℂ) - m) / 2) - 1 = ((n - m - 1 : ℕ) : ℂ) by
            rw [Nat.cast_sub (by omega), Nat.cast_sub hm.le]; push_cast; ring, ← neg_neg ((n - m - 1 : ℕ) : ℂ),
          ← nd_invT_eq_nd_neg, E2.nd, Complex.cpow_neg, Complex.cpow_natCast]
        simp only [Wf, pi_mul]; push_cast; ring)) a0 ha G
    fun x => let ⟨x', e⟩ := red x; Gd.2.1 _ ⟨x', congrArg _ e.symm⟩
  have sg := pow_ne_zero (n - 1) (sgn_ne S')
  refine ⟨P, Pd, fun s => ε s / centralCharacterNegOne ρ' ^ (n - 1), ?_, ?_, fun W hW W' hW' e e' p q s => ?_⟩
  · convert G; ext Ψ
    simp only [S.wh, S'.wh, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨by rintro ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, rfl⟩; exact ⟨_, (psi_zero_eq_quotientZetaIntegral ψ hm.le y y').symm⟩,
      by rintro ⟨⟨y, y'⟩, rfl⟩; exact ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, (psi_zero_eq_quotientZetaIntegral ψ hm.le y y').symm⟩⟩
  · convert Gd; ext Ψ
    simp only [S.wh, S'.wh, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨by rintro ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, rfl⟩; exact ⟨_, by
        rw [tilde_Wf, tilde_Wf]; exact (psi_zero_eq_quotientZetaIntegral ψ hm.le y y').symm⟩,
      by rintro ⟨⟨y, y'⟩, rfl⟩; exact ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, by
        rw [tilde_Wf, tilde_Wf]; exact (psi_zero_eq_quotientZetaIntegral ψ hm.le y y').symm⟩⟩
  · obtain ⟨y, rfl⟩ := S.wh.1 hW
    obtain ⟨y', rfl⟩ := S'.wh.1 hW'
    rw [tilde_Wf, tilde_Wf, rt_Wf_eq_Wf_apply, psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ hm.le] at q
    rw [mul_div_cancel₀ _ sg]
    exact hε (y, y') e e' (psi_zero_eq_quotientZetaIntegral ψ hm.le y y' ▸ p) q s
def HasWhittakerTypeFunctional (ρ : AutomorphicComparison.Rp (GG n v)) (ψ : AddChar (Fv F v) Circle) : Prop := ∃ Λ, WhittakerTypeFunctional ρ.π ψ Λ
theorem HasWhittakerTypeFunctional.flip {ρ : AutomorphicComparison.Rp (GG n v)} (h : HasWhittakerTypeFunctional ρ ψ) : HasWhittakerTypeFunctional ρ ψ⁻¹ := h.elim fun _ S => ⟨_, S.flip⟩
theorem wt_good {ρ : AutomorphicComparison.Rp (GG n v)} (hc : Continuous ψ) (h1 : ψ ≠ 1) (g : ρ.Good) (h : Generic ρ ψ) : HasWhittakerTypeFunctional ρ ψ :=
  (exists_whittakerFunctionalData_of_generic hc h1 g h).imp fun _ => whittakerTypeFunctional_of_mirabolic
theorem exists_LE {ρ : AutomorphicComparison.Rp (GG n v)} {ρ' : AutomorphicComparison.Rp (GG m v)} (hn : 0 < n) (hm : 0 < m) (w : HasWhittakerTypeFunctional ρ ψ) (w' : HasWhittakerTypeFunctional ρ' ψ) :
    ∃ P Pd ε, HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε := by
  obtain ⟨Λ, S⟩ := w
  obtain ⟨Λ', S'⟩ := w'
  rcases lt_trichotomy m n with l | rfl | l
  · obtain ⟨P, Pd, ε, h⟩ := le_lt S S'.flip l hm
    exact ⟨P, Pd, ε, .inl ⟨l, h⟩⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨P, Pd, ε, h⟩ := le_eq S S'.flip
    exact ⟨P, Pd, ε, .inr (.inr ⟨rfl, h⟩)⟩
  · obtain ⟨P, Pd, ε, h⟩ := le_lt S' S.flip l hn
    exact ⟨P, Pd, ε, .inr (.inl ⟨l, h⟩)⟩
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m k j : ℕ}
theorem zetaIntegral_left_diagonal {d : GG k v} (t) (e : d = dg t) (hd : d ∈ IntegralGLSubgroup v (Fin k)) (c) (f : GG k v → ℂ) :
    QuotientZetaIntegral c (fun g => f (d * g)) = QuotientZetaIntegral c f := funext fun s => tsum_congr fun μ => by
  congr 1
  rw [← integral_mul_left_eq_self (μ := normalizedHaar _ Set.univ) (fun κ : IntegralGLSubgroup v (Fin k) => f (tμ k v μ * κ.1) * nd (s - c) (tμ k v μ * κ.1)) ⟨d, hd⟩]
  congr 1; funext κ
  have : d * tμ k v μ = tμ k v μ * d := e ▸ diagonalGL_comm₂ _ _
  simp only [Subgroup.coe_mul, ← mul_assoc, this, normDetPow_mul, normDetPow_of_mem_integralGL _ hd, mul_one]
theorem zetaIntegral_const_mul₂ (a c : ℂ) (f : GG k v → ℂ) : QuotientZetaIntegral c (fun g => a * f g) = fun s => a * QuotientZetaIntegral c f s := funext fun s => by
  simp only [QuotientZetaIntegral, intN, mul_assoc, integral_const_mul, ← tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm _ _ _
theorem Zt_mul_nd_eq_shift (a c : ℂ) (f : GG k v → ℂ) : QuotientZetaIntegral c (fun g => f g * nd a g) = fun s => QuotientZetaIntegral c f (s + a) := funext fun s => by
  simp only [QuotientZetaIntegral, mul_assoc, ← normDetPow_add]; congr; funext g; congr 2; ring
theorem zetaIntegral_shift (a c : ℂ) (f : GG k v → ℂ) (s) : QuotientZetaIntegral (c - a) f s = QuotientZetaIntegral c f (s + a) := by
  simp only [QuotientZetaIntegral]; congr; funext g; congr 2; ring
theorem inner_step (H : GG (k + 1) v → ℂ) (hc : Continuous H) (hx : ∀ u g, H (xk (Nat.lt_succ_self k) u * g) = H g)
    (hj : 0 < j) (hK : ∀ κ ∈ PrincipalCongruenceSubgroupGL v _ j, ∀ g, H (g * κ) = H g) :
    ∫ κ : IntegralGLSubgroup v (Fin (k + 1)), H κ * (bl (eA _ _) (-j)).1 (eA _ _ ᵥ* κ.1.val) ∂normalizedHaar _ Set.univ =
      (∫ κ : IntegralGLSubgroup v (Fin (k + 1)), (bl (eA _ _) (-j)).1 (eA _ _ ᵥ* κ.1.val) ∂normalizedHaar _ Set.univ) *
        ∫ κ : IntegralGLSubgroup v (Fin k), H (emb k.le_succ κ.1) ∂normalizedHaar _ Set.univ := by
  set b : GG (k + 1) v → ℂ := fun g => (bl (eA _ _) (-j)).1 (eA _ _ ᵥ* g.val) with hb
  have bc : Continuous b := (bl _ _).2.1.continuous.comp (continuous_const.matrix_vecMul Units.continuous_val)
  have : ∀ κ' : IntegralGLSubgroup v (Fin k), ∫ κ : IntegralGLSubgroup v (Fin (k + 1)), H κ * b κ ∂normalizedHaar _ Set.univ =
      ∫ κ : IntegralGLSubgroup v (Fin (k + 1)), H (emb k.le_succ κ'.1 * κ) * b κ ∂normalizedHaar _ Set.univ := fun κ' => by
    rw [← integral_mul_left_eq_self (μ := normalizedHaar _ Set.univ) _ ⟨_, emb_K k.le_succ κ'.2⟩]
    simp only [hb, Subgroup.coe_mul, Units.val_mul, ← vecMul_vecMul, eA_vecMul_emb]
  show ∫ κ : IntegralGLSubgroup v (Fin (k + 1)), H κ * b κ ∂_ = (∫ κ : IntegralGLSubgroup v (Fin (k + 1)), b κ ∂_) * _
  have e := emb_cont (v := v) k.le_succ
  rw [← integral_mul_const, ← one_smul ℝ (∫ κ : IntegralGLSubgroup v (Fin (k + 1)), H κ * b κ ∂_), ← probReal_univ (μ := normalizedHaar (IntegralGLSubgroup v (Fin k)) Set.univ),
    ← integral_const, integral_congr_ae (.of_forall this), integral_integral_swap (Continuous.integrable_of_hasCompactSupport
      (by unfold Function.uncurry; fun_prop) (.of_compactSpace _))]
  congr 1; funext κ
  rw [integral_mul_const, mul_comm]
  by_cases z : b κ = 0
  · simp [z]
  congr 1
  obtain ⟨κ1, k1, k2⟩ := trK hj (norm_sub_le_of_bl_ne_zero z)
  obtain ⟨g, u, e⟩ := mirabolic_decomposition₂ (p := κ.1 * κ1⁻¹) (by
    rw [Units.val_mul, ← vecMul_vecMul, ← k2, vecMul_vecMul, ← Units.val_mul]; simp)
  have pK := mem_integralGL_iff_norm_det.1 (mul_mem κ.2 (inv_mem (principalCongruenceSubgroupGL_le₄ _ k1)))
  have gK : g ∈ IntegralGLSubgroup v (Fin k) := mem_integralGL_iff_norm_det.2 ⟨fun a c => by
    have := pK.1 a.castSucc c.castSucc
    rwa [e, Units.val_mul, xk_val_eq_xM, columnUnipotentMatrix_mul_apply, emb_val, upperLeftEmbedMatrix_apply, upperLeftEmbedMatrix_apply, dif_pos ⟨a.2, c.2⟩, dif_neg (by simp),
      one_apply_ne (fun h => c.2.ne (congrArg Fin.val h).symm), mul_zero, add_zero] at this,
    by rw [← pK.2, e, Units.val_mul, det_mul, (uniT_xk _ u).det, emb_det, one_mul]⟩
  rw [mul_inv_eq_iff_eq_mul] at e
  rw [← integral_mul_right_eq_self (μ := normalizedHaar _ Set.univ) (fun κ : IntegralGLSubgroup v (Fin k) => H (emb k.le_succ κ.1)) ⟨g, gK⟩]
  congr 1; funext κ'
  rw [e, ← mul_assoc, hK _ k1, ← mul_assoc, embed_mul_columnUnipotent, mul_assoc, hx, ← map_mul]; rfl
theorem integral_ballIndicator_ne_zero (hj : 0 < j) :
    ∫ κ : IntegralGLSubgroup v (Fin (k + 1)), (bl (eA _ _) (-j)).1 (eA _ _ ᵥ* κ.1.val) ∂normalizedHaar _ Set.univ ≠ 0 := by
  let r : IntegralGLSubgroup v (Fin (k + 1)) → ℝ := fun κ => ((bl (eA _ _) (-j)).1 (eA _ _ ᵥ* κ.1.val)).re
  have e : ∀ κ, (bl (eA _ _) (-j)).1 (eA _ _ ᵥ* κ.1.val) = r κ ∧ 0 ≤ r κ := fun κ => by
    simp only [r, ballIndicator_apply]; split_ifs <;> simp
  simp only [e]
  rw [integral_complex_ofReal, Complex.ofReal_ne_zero]
  exact (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (Complex.continuous_re.comp ((bl _ _).2.1.continuous.comp
    (continuous_const.matrix_vecMul (Units.continuous_val.comp continuous_subtype_val)))) (.of_compactSpace _)
    (fun κ => (e κ).2) (x := 1) (by simp [ballIndicator_apply, pow_nonneg (residueCard_pos₃ v).le])).ne'
theorem zetaIntegral_ballIndicator_descent (hj : 0 < j) : ∃ a : ℂ, a ≠ 0 ∧ ∀ G : GG (k + 1) v → ℂ, Continuous G → (∀ u, UniT u → ∀ g, G (u * g) = G g) →
    (∀ κ ∈ PrincipalCongruenceSubgroupGL v _ j, ∀ g, G (g * κ) = G g) → ∀ c s, QuotientZetaIntegral c (fun g => G g * (bl (eA _ _) (-j)).1 (eA _ _ ᵥ* g.val)) s =
      a * QuotientZetaIntegral (c + 1) (fun g => G (emb k.le_succ g)) s := ⟨_, integral_ballIndicator_ne_zero (v := v) (k := k) hj, fun G hc hN hK c s => by
  have inj : Function.Injective (MirabolicRankinSelberg.ext (k + 1) : (Fin k → ℤ) → _) := fun a b e => funext fun i => by
    simpa [MirabolicRankinSelberg.ext] using congrFun e i.castSucc
  have sm : ∀ (μ : Fin k → ℤ) (w : Fin (k + 1) → ℤ), ∑ i, w i * MirabolicRankinSelberg.ext (k + 1) μ i = ∑ i : Fin k, w i.castSucc * μ i := fun μ w => by
    simp [Fin.sum_univ_castSucc, MirabolicRankinSelberg.ext]
  rw [QuotientZetaIntegral, QuotientZetaIntegral, intN, intN, ← tsum_mul_left, ← inj.tsum_eq fun μ h => ?_]
  · refine tsum_congr fun μ => ?_
    have := inner_step (fun g => G (emb k.le_succ (tμ k v μ) * g)) (by fun_prop) (fun u g => by
      rw [← mul_assoc, embed_mul_columnUnipotent, mul_assoc, hN _ (uniT_xk _ _)]) hj fun κ h g => by rw [← mul_assoc, hK κ h]
    have n1 : ∀ κ : IntegralGLSubgroup v (Fin (k + 1)), nd (s - c) (emb k.le_succ (tμ k v μ) * κ.1) = nd (s - c) (tμ k v μ) := fun κ => by
      rw [normDetPow_mul, normDetPow_of_mem_integralGL _ κ.2, mul_one, nd, emb_det]; rfl
    have n2 : ∀ κ : IntegralGLSubgroup v (Fin k), nd (s - (c + 1)) (tμ k v μ * κ.1) = nd (s - c) (tμ k v μ) * nd (-1) (tμ k v μ) := fun κ => by
      rw [normDetPow_mul, normDetPow_of_mem_integralGL _ κ.2, mul_one, ← normDetPow_add]; congr 1; ring
    simp only [← emb_t k.le_succ, n1, n2, integral_mul_const, Units.val_mul, ← vecMul_vecMul, eA_vecMul_emb, this, map_mul]
    have : (((δnh v (MirabolicRankinSelberg.ext (k + 1) μ) ^ 2)⁻¹ : ℝ) : ℂ) = ((δnh v μ ^ 2)⁻¹ : ℝ) * nd (-1) (tμ k v μ) := by
      rw [nd, Complex.cpow_neg_one, norm_det_tμ, auxiliarySquare, auxiliarySquare, sm, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        ← zpow_add₀ (residueCard_ne_zero₄ v), ← neg_add, ← Finset.sum_add_distrib]
      congr 5; funext i; simp; ring
    rw [this]; ring
  · by_cases z : μ (Fin.last k) = 0
    · exact ⟨fun i => μ i.castSucc, funext fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [MirabolicRankinSelberg.ext, z]⟩
    refine absurd (mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun κ => ?_))) h
    refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (by_contra fun b => z ?_)) _
    obtain ⟨κ1, k1, k2⟩ := trK hj (norm_sub_le_of_bl_ne_zero b)
    have := congrArg norm k2
    rw [Units.val_mul, ← vecMul_vecMul, norm_vecMul_K κ.2, norm_vecMul_K (principalCongruenceSubgroupGL_le₄ _ k1),
      show eA (k + 1) _ ᵥ* (tμ (k + 1) v μ).val = (unif v ^ μ (Fin.last k)).val • eA (k + 1) (Fv F v) from funext fun i => by
        rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂]; simp [tμ, diagonalGL_val, diagonal_apply, eA, Fin.ext_iff, eq_comm], norm_smul, norm_unif_zpow] at this
    have e0 : ‖eA (k + 1) (Fv F v)‖ ≠ 0 := norm_ne_zero_iff.2 fun e => by simpa [eA] using congrFun e (Fin.last k)
    simpa [zpow_eq_one_iff_right₀ (residueCard_pos₃ v).le (one_lt_residueCard₇ v).ne'] using (mul_left_eq_self₀.1 this.symm).resolve_right e0⟩
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m k j : ℕ} {ψ : AddChar (Fv F v) Circle}
  {ρ : Rp (GG n v)} {ρ' : Rp (GG m v)} {P P' : ℂ[X]}
def fk (hn : k ≤ n) (hm : k ≤ m) (W : GG n v → ℂ) (W' : GG m v → ℂ) (Φ : SchwartzBruhatSpace k v) (g : GG k v) : ℂ :=
  W (emb hn g) * W' (emb hm g) * Φ.1 (eA k _ ᵥ* g.val)
def ZetaIntegralFamily (ρ : Rp (GG n v)) (ρ' : Rp (GG m v)) (ψ : AddChar (Fv F v) Circle) (k : ℕ) : Set (ℂ → ℂ) :=
  {Ψ | ∃ hn hm, ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, ∃ Φ, Ψ = QuotientZetaIntegral (((n : ℂ) + m) / 2 - k) (fk (k := k) hn hm W W' Φ)}
def LL (ρ : Rp (GG n v)) (ρ' : Rp (GG m v)) (ψ : AddChar (Fv F v) Circle) (P : ℂ[X]) : Prop := GeneratesLFactorIdeal v (ZetaIntegralFamily ρ ρ' ψ (min n m)) P
theorem FK_swap_inv : ZetaIntegralFamily ρ ρ' ψ k = ZetaIntegralFamily ρ' ρ ψ⁻¹ k := Set.ext fun Ψ => by
  simp only [ZetaIntegralFamily, inv_inv, add_comm (m : ℂ)]
  constructor <;> rintro ⟨a, b, W, h, W', h', Φ, rfl⟩ <;> exact ⟨b, a, W', h', W, h, Φ, congrArg _ (funext fun g => by
    simp only [fk, mul_comm (W _)])⟩
theorem whittakerModel_rightTranslate_mem {W} (h : W ∈ Wh ρ ψ) (x) : (fun g => W (g * x)) ∈ Wh ρ ψ := by
  obtain ⟨Λ, a, y, rfl⟩ := h; exact ⟨Λ, a, ρ.π x y, by simp⟩
theorem whittakerModel_smul_mem {W} (h : W ∈ Wh ρ ψ) (c : ℂ) : (fun g => c * W g) ∈ Wh ρ ψ := by
  obtain ⟨Λ, a, y, rfl⟩ := h; exact ⟨Λ, a, c • y, by simp⟩
theorem whittakerModel_signDiagonal_mem_inv {W} (h : W ∈ Wh ρ ψ) : (fun g => W (dSign n _ * g)) ∈ Wh ρ ψ⁻¹ := by
  obtain ⟨Λ, a, y, rfl⟩ := h; exact ⟨_, wl_inv_comp_dSign a, y, by simp⟩
theorem d_emb (h : k ≤ n) (g : GG k v) : dSign n _ * (emb h g * (emb h (dSign k _) * dSign n _)) = emb h (dSign k _ * g) := by
  have : dSign n _ * emb h (g * dSign k _) = emb h (dSign k _ * g) * dSign n (Fv F v) := Units.ext (Matrix.ext fun a b => by
    simp only [Units.val_mul, dSign, diagonalGL_val, diagonal_mul, mul_diagonal, emb_val, upperLeftEmbedMatrix_apply]
    split_ifs
    · ring
    · by_cases e : a = b <;> simp [e, mul_comm])
  rw [← mul_assoc (emb h g), ← map_mul, ← mul_assoc, this, mul_assoc, dSign_sq, mul_one]
theorem FK_subset_FK_inv : ZetaIntegralFamily ρ ρ' ψ k ⊆ ZetaIntegralFamily ρ ρ' ψ⁻¹ k := by
  rintro _ ⟨a, b, W, h, W', h', Φ, rfl⟩
  refine ⟨a, b, _, whittakerModel_rightTranslate_mem (whittakerModel_signDiagonal_mem_inv h) (emb a (dSign k _) * dSign n _), _, whittakerModel_rightTranslate_mem (whittakerModel_signDiagonal_mem_inv h') (emb b (dSign k _) * dSign m _),
    opM (GeneralLinearGroup.scalar _ ((-1) ^ k)) Φ, ?_⟩
  rw [← zetaIntegral_left_diagonal (d := dSign k _) _ rfl (dSign_mem_integralGLSubgroup (v := v))]
  congr 1; funext g
  simp only [fk, d_emb, leviOperator_apply, Units.val_mul, ← vecMul_vecMul]
  refine congrArg (_ * Φ.1 ·) ?_
  rw [show eA k _ ᵥ* (dSign k (Fv F v)).val = ((-1 : Fv F v) ^ k) • eA k _ from funext fun i => by
    simp only [dSign, diagonalGL_val, vecMul_diagonal, eA, Pi.smul_apply]; split_ifs with e <;> simp [e], smul_vecMul]
  rw [show (GeneralLinearGroup.scalar (Fin k) ((-1) ^ k : (Fv F v)ˣ)).val = diagonal fun _ => (-1) ^ k from
    congrArg diagonal (funext fun _ => by simp)]
  funext i; rw [vecMul_diagonal, mul_comm]; rfl
theorem FK_inv_character : ZetaIntegralFamily ρ ρ' ψ⁻¹ k = ZetaIntegralFamily ρ ρ' ψ k := (FK_subset_FK_inv.trans (by rw [inv_inv])).antisymm FK_subset_FK_inv
theorem FK_swap : ZetaIntegralFamily ρ ρ' ψ k = ZetaIntegralFamily ρ' ρ ψ k := FK_swap_inv.trans FK_inv_character
theorem LL.symm (h : LL ρ ρ' ψ P) : LL ρ' ρ ψ P := by rwa [LL, FK_swap, min_comm] at h
theorem LL_inv_character_iff : LL ρ ρ' ψ⁻¹ P ↔ LL ρ ρ' ψ P := by rw [LL, FK_inv_character, LL]
theorem FK_subset_of_Wh_subset {ρ1 ρ1'} (h : Wh ρ1 ψ ⊆ Wh ρ ψ) (h' : Wh ρ1' ψ⁻¹ ⊆ Wh ρ' ψ⁻¹) : ZetaIntegralFamily ρ1 ρ1' ψ k ⊆ ZetaIntegralFamily ρ ρ' ψ k :=
  fun _ ⟨a, b, W, p, W', q, r⟩ => ⟨a, b, W, h p, W', h' q, r⟩
theorem absorb (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs : Smooth ρ.π) (hk : k < n) {W} (h : W ∈ Wh ρ ψ) :
    (∀ Φ : SchwartzBruhatSpace k v, ∃ W1 ∈ Wh ρ ψ, ∀ g, W1 (emb hk.le g) = W (emb hk.le g) * Φ.1 (eA k _ ᵥ* g.val)) ∧
    ∃ Φ : SchwartzBruhatSpace k v, ∀ g, W (emb hk.le g) = W (emb hk.le g) * Φ.1 (eA k _ ᵥ* g.val) := by
  obtain ⟨c, hc⟩ := exists_conductor ψ hc h1
  obtain ⟨Λ, a, y, rfl⟩ := h
  have k : ∀ Φ g, Λ (ρ.π (emb hk.le g) ((XD_xk_of_smooth hk hs).act hc y Φ)) = Λ (ρ.π (emb hk.le g) y) * Φ.1 (eA k _ ᵥ* g.val) := fun Φ g =>
    ((XD_xk_of_smooth hk hs).functional_act_eq_apply_mul hc y _ (Λ ∘ₗ ρ.π (emb hk.le g)) _ fun u _ => by
      rw [LinearMap.comp_apply, ← pi_mul, embed_mul_columnUnipotent, pi_mul, a _ (uniT_xk _ _), supA_xk_eq_dotProduct, dotProduct_comm,
        dotProduct_mulVec, dotProduct_comm]; rfl).trans (mul_comm _ _)
  obtain ⟨N, e⟩ := ((XD_xk_of_smooth hk hs).act_ind hc y).exists
  exact ⟨fun Φ => ⟨_, ⟨Λ, a, _, rfl⟩, k Φ⟩, _, fun g => by rw [← k, e]⟩
theorem rankinSelbergIntegral_zero_eq_zetaIntegral (χ) (hm : m ≤ n) (W : GG n v → ℂ) (W' : GG m v → ℂ) :
    PsiJ χ 0 W W' = QuotientZetaIntegral (((n : ℂ) + m) / 2 - m) fun g => W (emb hm g) * W' g := funext fun s => by
  rw [show ((n : ℂ) + m) / 2 - m = (n - m) / 2 by ring]
  have : ∀ g, ∫ x : Fin 0 → Fin m → Fv F v, W (blk n g x) ∂mM v 0 m = W (emb hm g) := fun g => by
    have := IJ_zero_eq_Wf (ρ := AutomorphicComparison.rtR _ ℂ) (Λ := LinearMap.proj 1) hm W g
    simp only [blk_eq hm]
    exact (integral_congr_ae (.of_forall fun x => congrArg W (one_mul _).symm)).trans (this.trans (congrArg W (one_mul _)))
  simp only [PsiJ, QuotientZetaIntegral]; congr 1; funext g
  rw [← this g]; simp [nd, MirabolicRankinSelberg.mM]
theorem setOf_PsiJ_eq_FK_of_lt (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs : Smooth ρ.π) (l : m < n) :
    {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, Ψ = PsiJ ψ 0 W W'} = ZetaIntegralFamily ρ ρ' ψ m := Set.ext fun Ψ => by
  constructor
  · rintro ⟨W, a, W', b, rfl⟩
    obtain ⟨Φ, e⟩ := (absorb hc h1 hs l a).2
    exact ⟨l.le, le_rfl, W, a, W', b, Φ, (rankinSelbergIntegral_zero_eq_zetaIntegral _ l.le _ _).trans (congrArg _ (funext fun g => by
      rw [fk, emb_self, mul_right_comm, ← e]))⟩
  · rintro ⟨_, _, W, a, W', b, Φ, rfl⟩
    obtain ⟨W1, a1, e⟩ := (absorb hc h1 hs l a).1 Φ
    exact ⟨W1, a1, W', b, .trans (congrArg _ (funext fun g => by
      rw [fk, emb_self, mul_right_comm, ← e])) (rankinSelbergIntegral_zero_eq_zetaIntegral _ l.le _ _).symm⟩
theorem equalRankIntegral_eq_zetaIntegral (W W' : GG n v → ℂ) (Φ : SchwartzBruhatSpace n v) : PsiE W W' Φ.1 = QuotientZetaIntegral (((n : ℂ) + n) / 2 - n) (fk le_rfl le_rfl W W' Φ) :=
  funext fun s => by simp [PsiE, QuotientZetaIntegral, fk, emb_self, nd]
theorem setOf_PsiE_eq_FK {ρ' : Rp (GG n v)} :
    {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, ∃ Φ ∈ SchwartzBruhatSpace n v, Ψ = PsiE W W' Φ} = ZetaIntegralFamily ρ ρ' ψ n := Set.ext fun Ψ =>
  ⟨fun ⟨W, a, W', b, Φ, c, e⟩ => ⟨le_rfl, le_rfl, W, a, W', b, ⟨Φ, c⟩, e.trans (equalRankIntegral_eq_zetaIntegral W W' ⟨Φ, c⟩)⟩,
    fun ⟨_, _, W, a, W', b, Φ, e⟩ => ⟨W, a, W', b, Φ, Φ.2, e.trans (equalRankIntegral_eq_zetaIntegral W W' Φ).symm⟩⟩
theorem LF_iff_LL (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs : Smooth ρ.π) (hs' : Smooth ρ'.π) : LF ρ ρ' ψ P ↔ LL ρ ρ' ψ P := by
  rcases lt_trichotomy m n with l | rfl | l
  · simp [AutomorphicRepresentationsGL.LF, LL, l, l.le, l.ne, l.not_gt, setOf_PsiJ_eq_FK_of_lt hc h1 hs l]
  · simp only [AutomorphicRepresentationsGL.LF, LL, lt_irrefl, false_and, false_or, min_self, exists_const, setOf_PsiE_eq_FK]
  · simp [AutomorphicRepresentationsGL.LF, LL, l, l.le, l.ne', l.not_gt, setOf_PsiJ_eq_FK_of_lt hc h1 hs' l, FK_swap (ρ := ρ')]
theorem whittaker_function_smooth (hs : Smooth ρ.π) {W} (h : W ∈ Wh ρ ψ) : Continuous W ∧ (∀ u, UniT u → ∀ g, W (u * g) = ψ (supA u.val) * W g) ∧
    ∀ᶠ j in atTop, ∀ κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) j, ∀ g, W (g * κ) = W g := by
  obtain ⟨Λ, a, y, rfl⟩ := h
  exact ⟨((GelfandKazhdan.orb_lc hs y).comp Λ).continuous, fun u hu g => by simp [a u hu],
    (eventually_isCommonLevel hs hs y y).mono fun j s κ h g => by simp [(s.2 κ h).1]⟩
theorem whittakerModel_eventually_congruence_invariant (hs : Smooth ρ.π) {W} (h : W ∈ Wh ρ ψ) (hk : k ≤ n) :
    ∀ᶠ j in atTop, ∀ κ ∈ PrincipalCongruenceSubgroupGL v (Fin k) j, ∀ g, W (emb hk (g * κ)) = W (emb hk g) := by
  obtain ⟨Λ, a, y, rfl⟩ := h
  have := Jac.smooth_comp hs _ (emb_cont hk)
  exact (eventually_isCommonLevel this this y y).mono fun j s κ h g => by simp [show ρ.π (emb hk κ) y = y from (s.2 κ h).1]
theorem FK_subset_FK_succ (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs : Smooth ρ.π) (hs' : Smooth ρ'.π) (hn : k < n) (hm : k < m) :
    ZetaIntegralFamily ρ ρ' ψ k ⊆ ZetaIntegralFamily ρ ρ' ψ (k + 1) := by
  rintro _ ⟨_, _, W, a, W', b, Φ, rfl⟩
  obtain ⟨W1, a1, e⟩ := (absorb hc h1 hs hn a).1 Φ
  obtain ⟨j, j0, p, q⟩ := ((eventually_gt_atTop 0).and ((whittakerModel_eventually_congruence_invariant hs a1 hn).and (whittakerModel_eventually_congruence_invariant hs' b hm))).exists
  obtain ⟨c, c0, h⟩ := zetaIntegral_ballIndicator_descent (v := v) (k := k) j0
  refine ⟨hn, hm, _, whittakerModel_smul_mem a1 c⁻¹, W', b, bl (eA _ _) (-j), funext fun s => ?_⟩
  have := h (fun g => W1 (emb hn g) * W' (emb hm g)) (((whittaker_function_smooth hs a1).1.comp (emb_cont _)).mul ((whittaker_function_smooth hs' b).1.comp (emb_cont _)))
    (fun u hu g => by
      rw [map_mul, map_mul, (whittaker_function_smooth hs a1).2.1 _ (emb_uni _ hu), (whittaker_function_smooth hs' b).2.1 _ (emb_uni _ hu), emb_sup, emb_sup,
        mul_mul_mul_comm, mul_comm (ψ _ : ℂ), inv_mul_val, one_mul]) (fun κ h g => by rw [p κ h, q κ h])
    (((n : ℂ) + m) / 2 - (k + 1 : ℕ)) s
  simp only [emb_emb, e] at this
  unfold fk
  simp only [mul_assoc c⁻¹, zetaIntegral_const_mul₂, this, inv_mul_cancel_left₀ c0, mul_right_comm _ (Φ.1 _)]
  congr 1; push_cast; ring
theorem FK_subset_FK_min (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs : Smooth ρ.π) (hs' : Smooth ρ'.π) (h : k ≤ min n m) :
    ZetaIntegralFamily ρ ρ' ψ k ⊆ ZetaIntegralFamily ρ ρ' ψ (min n m) := by
  induction h' : min n m - k generalizing k with
  | zero => rw [show k = min n m by omega]
  | succ d ih => exact (FK_subset_FK_succ hc h1 hs hs' (by omega) (by omega)).trans (ih (by omega) (by omega))
theorem dvd_of_laurent_quotient {e} (h0 : P.eval 0 ≠ 0) (h : La v e) (e1 : ∀ s, P'.eval (Xs v s) = e s * P.eval (Xs v s)) : P ∣ P' := by
  obtain ⟨p, N, h⟩ := h
  have : P' * X ^ N = p * P := by
    by_contra c
    obtain ⟨s, hs⟩ := (poly_ev (v := v) (sub_ne_zero.2 c)).exists
    exact hs (by simp only [eval_sub, eval_mul, eval_pow, eval_X, e1, ← h]; ring)
  exact (IsCoprime.pow_right (n := N) ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun a => by
    by_cases e : a = 0 <;> simp [e, h0])).dvd_of_dvd_mul_right ⟨p, this.trans (mul_comm _ _)⟩
theorem lGenerator_dvd_of_quotient {𝓘} (G : GeneratesLFactorIdeal v 𝓘 P) (h : ∀ Ψ ∈ 𝓘, ∃ e, Quot v P' Ψ e) : P ∣ P' :=
  let ⟨_, a, b⟩ := gen_dvd G (isLaurentPolynomialIn_eval P') fun Ψ m => (h Ψ m).imp fun _ => quot_iff.1
  dvd_of_laurent_quotient (G.1 ▸ one_ne_zero) a b
theorem lGenerator_dvd_of_subset {𝓘 𝓙} (G : GeneratesLFactorIdeal v 𝓘 P) (G' : GeneratesLFactorIdeal v 𝓙 P') (h : 𝓘 ⊆ 𝓙) : P ∣ P' := lGenerator_dvd_of_quotient G fun Ψ m => G'.2.1 Ψ (h m)
theorem eq_of_dvd (h : P ∣ P') (h' : P' ∣ P) (e : P.eval 0 = 1) (e' : P'.eval 0 = 1) : P = P' := by
  obtain ⟨u, rfl⟩ := associated_of_dvd_dvd h h'
  obtain ⟨c, -, hc⟩ := isUnit_iff.1 u.isUnit
  rw [← hc, eval_mul, e, eval_C, one_mul] at e'
  rw [← hc, e', C_1, mul_one]
theorem LL.uniq (h : LL ρ ρ' ψ P) (h' : LL ρ ρ' ψ P') : P = P' :=
  eq_of_dvd (lGenerator_dvd_of_subset h h' le_rfl) (lGenerator_dvd_of_subset h' h le_rfl) h.1 h'.1
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
