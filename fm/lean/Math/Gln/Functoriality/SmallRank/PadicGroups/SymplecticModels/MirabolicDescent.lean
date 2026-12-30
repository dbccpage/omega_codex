import Gln.Functoriality.SmallRank.PadicGroups.SymplecticModels.LeviGelfandKazhdan
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MirabolicEmbeddings
open NumberField IsDedekindDomain Matrix Filter Topology Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.FourierJacobiUniqueness
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB Jac MirabolicRankinSelberg
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n k : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
def LF (z : Module.End ℂ V) (A : Submodule ℂ V) : Prop := (∀ x ∈ A, z x ∈ A) ∧
  ∃ Q : ℕ → ℂ[X], (∀ m, (Q m).Monic) ∧ ∀ y, ∃ m, aeval z (Q m) y ∈ A
theorem LF_cv_of_admis {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (D : JD v ι G) {π : Representation ℂ G V} (ha : Admis π) {μ} (h : μ ∈ D.Λ) : LF (π (D.t μ)) (cv π (D.U μ)) := by
  let z : D.L μ := ⟨D.t μ, D.t_L h μ⟩
  have st : ∀ m, ∀ x ∈ fx (D.jac π μ) ((D.levi μ h).J m), D.jac π μ z x ∈ fx (D.jac π μ) ((D.levi μ h).J m) :=
    fun m x hx g hg => by rw [← pi_mul, ← show z * g = g * z from Subtype.ext (D.t_comm h g.2), pi_mul, hx g hg]
  choose Q a b using fun m => have := fd_adm (D.jac_adm ha h) ((D.levi μ h).J_open m)
    Algebra.IsIntegral.isIntegral (R := ℂ) ((D.jac π μ z).restrict (st m))
  refine ⟨fun x => D.torus_apply_mem_jacquetKernel h, Q, a, fun y => ?_⟩
  obtain ⟨m, -, hy⟩ := D.exists_mem_fixedVectors_congruence ha.1 y
  refine ⟨m, (Submodule.Quotient.mk_eq_zero (cv π (D.U μ))).1 ?_⟩
  have e := map_aeval_of_intertwining (cv π (D.U μ)).mkQ (a := π (D.t μ)) (b := D.jac π μ z) (fun _ => rfl) (Q m) y
  have := map_aeval_of_intertwining (fx _ _).subtype (a := (D.jac π μ z).restrict (st m)) (b := D.jac π μ z) (fun _ => rfl) (Q m)
    ⟨_, D.fixedVectors_map_le_jacquet h ⟨y, hy, rfl⟩⟩
  rw [aeval_def, b] at this
  exact e.trans this.symm
theorem pairing_bilinear_eq_zero_of_LF {z : Module.End ℂ V} {z' : Module.End ℂ V'} {A A'} (h : LF z A) (h' : LF z' A') :
    ∃ S : Set ℂ, S.Countable ∧ ∀ a ∉ S, ∀ B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ, (∀ x ∈ A, ∀ y', B x y' = 0) →
      (∀ x ∈ A', ∀ y, B y x = 0) → (∀ y y', B (z y) (z' y') = a * B y y') → ∀ y y', B y y' = 0 := by
  obtain ⟨s, Q, q, H⟩ := h
  obtain ⟨s', Q', q', H'⟩ := h'
  choose R r hR using fun m : ℕ × ℕ => pair_poly (q m.1) (q' m.2)
  refine ⟨⋃ m, {a | (R m).IsRoot a}, Set.countable_iUnion fun m => (finite_setOf_isRoot (r m).ne_zero).countable,
    fun a ha B k k' e y y' => ?_⟩
  obtain ⟨m, hm⟩ := H y
  obtain ⟨m', hm'⟩ := H' y'
  have st : ∀ x ∈ A.comap (aeval z (Q m)), z x ∈ A.comap (aeval z (Q m)) := fun x hx => by
    rw [Submodule.mem_comap, ← map_aeval_of_intertwining z (a := z) fun _ => rfl]; exact s _ hx
  have st' : ∀ x ∈ A'.comap (aeval z' (Q' m')), z' x ∈ A'.comap (aeval z' (Q' m')) := fun x hx => by
    rw [Submodule.mem_comap, ← map_aeval_of_intertwining z' (a := z') fun _ => rfl]; exact s' _ hx
  have := hR (m, m') _ _ ℂ (B.domRestrict₁₂ _ _) (z.restrict st) (z'.restrict st') (algebraMap _ _ a)
    (fun x x' => k _ (by
      rw [map_aeval_of_intertwining (Submodule.subtype _) (a := z.restrict st) (b := z) (fun _ => rfl) _ x]
      exact x.2) _)
    (fun x x' => k' _ (by
      rw [map_aeval_of_intertwining (Submodule.subtype _) (a := z'.restrict st') (b := z') (fun _ => rfl) _ x']
      exact x'.2) _) (fun x x' => e _ _) ⟨y, hm⟩ ⟨y', hm'⟩
  rw [aeval_algebraMap_apply, coe_aeval_eq_eval] at this
  exact (mul_eq_zero.1 this).resolve_left fun c => ha (Set.mem_iUnion.2 ⟨_, c⟩)
abbrev E2 := Fin 2 → ℂ
def sca (θ : (Fv F v)ˣ →* ℂ) : (Fv F v)ˣ →* Module.End ℂ E2 := (algebraMap ℂ _).toMonoidHom.comp θ
theorem sca_apply (θ : (Fv F v)ˣ →* ℂ) (t x) : sca θ t x = θ t • x := rfl
def nrm (v : Pl F) : (Fv F v)ˣ →* ℂ where
  toFun t := (‖t.val‖ : ℝ)
  map_one' := by simp
  map_mul' a b := by simp
theorem sc_scalarAction (θ : (Fv F v)ˣ →* ℂ) : sc (sca θ) = sca (nrm v * θ) :=
  MonoidHom.ext fun t => LinearMap.ext fun x => (mul_smul (nrm v t) (θ t) x).symm
theorem det_one (k : ℕ) : GeneralLinearGroup.det (tμ k v fun _ => 1) = unif v ^ k :=
  Units.ext (by rw [GeneralLinearGroup.val_det_apply, tμ_det]; simp [← zpow_natCast])
theorem exists_countable_character_values_notMem {S S' : Set ℂ} (h : S.Countable) (h' : S'.Countable) (k : ℕ) : ∃ T : Set ℂ, T.Countable ∧
    ∀ θ : (Fv F v)ˣ →* ℂ, θ (unif v) ∉ T → (nrm v * θ) (unif v) ∉ S ∧ θ (unif v ^ (k + 1)) ∉ S' := by
  refine ⟨(nrm v (unif v) * ·) ⁻¹' S ∪ ⋃ a ∈ S', {x | (X ^ (k + 1) - C a).IsRoot x}, (h.preimage
    (mul_right_injective₀ ((Group.isUnit _).map (nrm v)).ne_zero)).union (h'.biUnion fun a _ =>
      (finite_setOf_isRoot (X_pow_sub_C_ne_zero k.succ_pos a)).countable), fun θ e => ⟨fun a => e (.inl a),
      fun a => e (.inr (Set.mem_biUnion a (by simp)))⟩⟩
variable (ρ : Representation ℂ (GG n v) V) (π : Representation ℂ (Sp n (Fv F v)) V')
def IsUnipotentEquivariantForm (ψ : AddChar (Fv F v) Circle) (B : V →ₗ[ℂ] V' →ₗ[ℂ] E2) : Prop :=
  ∀ b y y', B y (π (nS b) y') = kS ψ (nS b) • B y y'
def BilinearVanishingOffCountable (ψ : AddChar (Fv F v) Circle) (hn : k < n) : Prop := ∃ S : Set ℂ, S.Countable ∧ ∀ θ : (Fv F v)ˣ →* ℂ,
  θ (unif v) ∉ S → ∀ B, MirabolicDescentStep ψ ρ (π.comp siegelLeviHom₂) hn hn.le (sca θ) B → IsUnipotentEquivariantForm π ψ B →
    ∃ l : E2 →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ y y', l (B y y') = 0
variable {ρ π}
theorem exists_ne_zero_functional_apply_eq_zero (x : E2) : ∃ l : E2 →ₗ[ℂ] ℂ, l ≠ 0 ∧ l x = 0 := by
  by_cases h : x 0 = 0
  · exact ⟨LinearMap.proj 0, fun e => by simpa using LinearMap.congr_fun e 1, h⟩
  · exact ⟨x 1 • LinearMap.proj 0 - x 0 • LinearMap.proj 1,
      fun e => h (by simpa using LinearMap.congr_fun e (Pi.single 1 1)), by simp [mul_comm]⟩
theorem res2_zero (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs : Smooth π) (hi : Irred π) {Λ : V →ₗ[ℂ] ℂ}
    (hΛ : ∀ l, IsWhittakerFunctionalGL ρ ψ l → ∃ c : ℂ, l = c • Λ) (hn : 0 < n) : BilinearVanishingOffCountable ρ π ψ hn := by
  refine ⟨∅, Set.countable_empty, fun θ _ B S U => ?_⟩
  have a : ∀ (m : E2 →ₗ[ℂ] ℂ) y', ∃ c : ℂ, ∀ y, m (B y y') = c * Λ y := fun m y' =>
    (hΛ (m ∘ₗ B.flip y') fun u hu x => by simp [S.w u (Yk_one_of_uniT hu)]).imp fun c e y => LinearMap.congr_fun e y
  have w : ∀ (m : E2 →ₗ[ℂ] ℂ) y, ∀ u ∈ BorelUnipotentSp n v, ∀ x, (m ∘ₗ B y) (π u x) = kS ψ u * (m ∘ₗ B y) x := fun m y u hu x => by
    obtain ⟨u, b, h, rfl⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 hu
    have := S.w' u (Yk_one_of_uniT h) y (π (nS b) x)
    rw [LinearMap.comp_apply, pi_mul, show B y (π (mS u) _) = _ from this, U, kS, kS, genericCharacterArg_siegelLevi_mul_siegelUnipotent _ h, genericCharacterArg_siegelUnipotent,
      AddChar.map_add_eq_mul, AddChar.inv_apply', Circle.coe_mul, Circle.coe_inv, mul_inv]
    simp [mul_assoc]
  by_cases z : ∀ y, LinearMap.proj 0 ∘ₗ B y = 0
  · exact ⟨LinearMap.proj 0, fun e => by simpa using LinearMap.congr_fun e 1, fun y => LinearMap.congr_fun (z y)⟩
  push Not at z
  obtain ⟨y1, z⟩ := z
  obtain ⟨y1', z'⟩ : ∃ x, B y1 x 0 ≠ 0 := by by_contra! h; exact z (LinearMap.ext h)
  obtain ⟨l, l0, l1⟩ := exists_ne_zero_functional_apply_eq_zero (B y1 y1')
  refine ⟨l, l0, fun y y' => ?_⟩
  obtain ⟨c, e⟩ := whittaker_functional_unique_Sp hc h1 hs hi (w _ y1) (w l y1) z
  have c0 : c = 0 := by simpa [l1, z'] using LinearMap.congr_fun e y1'
  obtain ⟨d, hd⟩ := a l y'
  obtain ⟨d', hd'⟩ := a (LinearMap.proj 0) y1'
  have := (hd y1).symm.trans (LinearMap.congr_fun e y')
  rw [c0, zero_smul, LinearMap.zero_apply, mul_eq_zero, or_iff_left fun x => z' ((hd' y1).trans (by simp [x]))] at this
  rw [hd, this, zero_mul]
theorem exists_eq_mS_mul_nS {j : ℕ} (hj : j ≤ n) {w : Sp n (Fv F v)} (hw : w ∈ (spD v n).U (wtL (om n j))) :
    ∃ a b, a ∈ unipotentRadicalGL (om n j) (Fv F v) ∧ (j < n → genericCharacterArg 2⁻¹ (nS b) = 0) ∧ w = mS a * nS b := by
  have r : Rad (wtL (om n j)) w.val := mem_unipotentRadicalGL.1 hw
  obtain ⟨a, b, rfl⟩ := exists_eq_siegelLevi_mul_siegelUnipotent (g := w) (Matrix.ext fun x y => (r (.inr x) (.inl y) (by
    simp only [wtL, om, Sum.elim_inl, Sum.elim_inr]; split_ifs <;> omega)).trans (by simp))
  have ha : a ∈ unipotentRadicalGL (om n j) (Fv F v) := mem_unipotentRadicalGL.2 fun x y l => by
    have := r (.inl x) (.inl y) l
    rw [siegelLevi_mul_siegelUnipotent_val] at this; simpa [one_apply] using this
  refine ⟨a, b, ha, fun l => ?_, rfl⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have u : UniT a := fun x y e => mem_unipotentRadicalGL.1 ha x y (by
    have : y.val ≤ x.val := e; simp only [om]; split_ifs <;> omega)
  have := r (.inl (Fin.last n)) (.inr (Fin.last n)) (by simp [wtL, om]; split_ifs <;> omega)
  rw [siegelLevi_mul_siegelUnipotent_val, fromBlocks_apply₁₂, ← MirabolicRankinSelberg.lastBasisVector_vecMul₂ (a.val * b.1), ← vecMul_vecMul, SymplecticTransfer.lastBasisVector_vecMul u, one_apply_ne (by simp)] at this
  rw [genericCharacterArg_siegelUnipotent, dotProduct_eA_eq_last, this, zero_mul]
theorem lfs (ha : Admis ρ) (ha' : Admis π) (j : ℕ) : ∃ S : Set ℂ, S.Countable ∧ ∀ a ∉ S, ∀ B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ,
    (∀ w ∈ unipotentRadicalGL (om n j) (Fv F v), ∀ y y', B (ρ w y) y' = B y y') →
    (∀ w ∈ (spD v n).U (wtL (om n j)), ∀ y y', B y (π w y') = B y y') →
    (∀ y y', B (ρ (tμ n v (om n j)) y) (π (mS (tμ n v (om n j))) y') = a * B y y') → ∀ y y', B y y' = 0 := by
  obtain ⟨S, a, b⟩ := pairing_bilinear_eq_zero_of_LF (LF_cv_of_admis (glD v (Fin n)) ha (μ := om n j) trivial) (LF_cv_of_admis (spD v n) ha' (symplecticWeight_mem_cocharacters (om n j)))
  refine ⟨S, a, fun x hx B k k' e => b x hx B
    (fun y hy y' => coinvariantsKer_le₂ (S := LinearMap.ker (B.flip y')) (fun w hw ξ => by simp [k w hw]) hy)
    (fun y' hy y => coinvariantsKer_le₂ (S := LinearMap.ker (B y)) (fun w hw ξ => by simp [k' w hw]) hy) ?_⟩
  rwa [glDatum_torus_eq₂, show (spD v n).t (wtL (om n j)) = mS (tμ n v (om n j)) from (spD v n).emb.injective
    (((spD v n).φ_t (symplecticWeight_mem_cocharacters _)).trans (symplecticToGL_t _).symm)]
theorem zero2 {π1 : Representation ℂ (GG (k + 1) v) V} {π2 : Representation ℂ (GG (k + 1) v) V'} {θ D fl}
    (H : TrilinearFormData π1 π2 (sca θ) D) (I : IsLocallyDiagonalForm π1 π2 D fl) {l : E2 →ₗ[ℂ] ℂ} (h : ∀ y y', l (fl y y') = 0) (y y')
    (φ : SchwartzBruhatSpace (k + 1) v) (e : φ.1 0 = 0) : l (D y y' φ) = 0 := by
  simpa using congrFun (I.zero H (l.smulRight 1) (fun t => (Algebra.commutes (θ t) _).symm) (by simp [h]) y y' φ e) 0
theorem res2_succ (h : Cond ψ c) (ha : Admis ρ) (ha' : Admis π) (hn : k + 1 < n) (R : BilinearVanishingOffCountable ρ π ψ hn.le) :
    BilinearVanishingOffCountable ρ π ψ hn := by
  obtain ⟨S, a, b⟩ := R
  obtain ⟨S', a', b'⟩ := lfs ha ha' (k + 1)
  obtain ⟨T, t, ht⟩ := exists_countable_character_values_notMem (v := v) a a' k
  refine ⟨T, t, fun θ hθ B St U => ?_⟩
  obtain ⟨D, fl, hD, I, H, St'⟩ := St.desc h ha.1 (smooth_comp ha'.1 _ continuous_siegelLevi₂)
  obtain ⟨l, l0, hl⟩ := b _ (ht θ hθ).1 fl (sc_scalarAction θ ▸ St') fun x y y' => by
    obtain ⟨j, p, q⟩ := ((I.ev H y (π (nS x) y')).and (I.ev H y y')).exists
    rw [p, q, hD, hD, U, smul_comm]
  let B1 := B.compr₂ l
  have k1 : ∀ u y y', B1 (ρ (xk hn u) y) y' = B1 y y' := fun u y y' => (XD_xk_of_smooth hn ha.1).kill h (B1.flip y')
    (fun y φ e => (congrArg l (hD y y' φ)).symm.trans (zero2 H I hl y y' φ e)) u y
  refine ⟨l, l0, b' _ (ht θ hθ).2 B1 (fun w hw y y' => ?_) (fun w hw y y' => ?_) fun y y' => ?_⟩
  · obtain ⟨u, w', x, z, rfl⟩ := rad_dec hn hw
    rw [pi_mul, k1]; simp [B1, St.w w' x, z]
  · obtain ⟨g, s, hg, z, rfl⟩ := exists_eq_mS_mul_nS hn.le hw
    obtain ⟨u, w', x, z', rfl⟩ := rad_dec hn hg
    have e1 := St.x hn u y (π (mS w') (π (nS s) y'))
    have e2 := St.w' w' x y (π (nS s) y')
    rw [pi_mul, siegelLevi_mul, pi_mul, ← k1 u]
    exact (congrArg l (e1.trans e2)).trans (by simp [B1, U s, kS, z hn, z'])
  · have := St.g (tμ (k + 1) v fun _ => 1) y y'
    rw [embed_torus_one_eq_fundamentalCoweight, det_one] at this
    exact (congrArg l this).trans (by rw [sca_apply, map_smul]; rfl)
theorem res2_all (h : Cond ψ c) (hc : Continuous ψ) (h1 : ψ ≠ 1) (ha : Admis ρ) (ha' : Admis π) (hi : Irred π)
    {Λ : V →ₗ[ℂ] ℂ} (hΛ : ∀ l, IsWhittakerFunctionalGL ρ ψ l → ∃ c : ℂ, l = c • Λ) (k : ℕ) : ∀ hn : k < n, BilinearVanishingOffCountable ρ π ψ hn := by
  induction k with
  | zero => exact res2_zero hc h1 ha'.1 hi hΛ
  | succ k ih => exact fun hn => res2_succ h ha ha' hn (ih _)
theorem mul_bl' (h : Cond ψ c) {d : ℕ} (q : (Fin d → Fv F v) → Fv F v) (hq : Continuous q) (ξ) : ∀ᶠ j : ℕ in atTop,
    h.mul q hq (bl ξ (-j)) = (ψ (q ξ) : ℂ) • bl ξ (-j) := by
  obtain ⟨ε, e0, e⟩ := Metric.eventually_nhds_iff.1 ((h.lc.comp_continuous hq).eventually_eq ξ)
  obtain ⟨l, hl⟩ := exists_residueCard_zpow_le (v := v) (half_pos e0)
  filter_upwards [eventually_ge_atTop (-l).toNat] with j hj
  refine Subtype.ext (funext fun x => ?_)
  show (ψ (q x) : ℂ) * (bl ξ (-j)).1 x = ψ (q ξ) * (bl ξ (-j)).1 x
  by_cases z : (bl ξ (-j)).1 x = 0
  · rw [z, mul_zero, mul_zero]
  · exact congrArg (· * _) (e (by
      rw [dist_eq_norm]; exact ((norm_sub_le_of_bl_ne_zero z).trans ((residueCard_zpow_mono (by omega)).trans hl)).trans_lt (half_lt_self e0)))
theorem res2_top {ρ : Representation ℂ (GG (k + 1) v) V} {π : Representation ℂ (Sp (k + 1) (Fv F v)) V'}
    (h : Cond ψ c) (hc : Continuous ψ) (h1 : ψ ≠ 1) (ha : Admis ρ) (ha' : Admis π) (hi : Irred π)
    {Λ : V →ₗ[ℂ] ℂ} (hΛ : ∀ l, IsWhittakerFunctionalGL ρ ψ l → ∃ c : ℂ, l = c • Λ) : ∃ T : Set ℂ, T.Countable ∧ ∀ θ : (Fv F v)ˣ →* ℂ,
      θ (unif v) ∉ T → ∀ D, TrilinearFormData ρ (π.comp siegelLeviHom₂) (sca θ) D → (∀ b y y' φ, D y (π (nS b) y') (h.N b φ) = D y y' φ) →
        ∃ l : E2 →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ y y' φ, l (D y y' φ) = 0 := by
  obtain ⟨S, a, b⟩ := res2_all h hc h1 ha ha' hi hΛ k (Nat.lt_succ_self k)
  obtain ⟨S', a', b'⟩ := lfs ha ha' (k + 1)
  obtain ⟨T, t, ht⟩ := exists_countable_character_values_notMem (v := v) a a' k
  refine ⟨T, t, fun θ hθ D H U => ?_⟩
  have e : ρ.comp (emb le_rfl) = ρ := MonoidHom.ext fun g => by simp [emb_self]
  have e' : (π.comp siegelLeviHom₂).comp (emb le_rfl) = π.comp siegelLeviHom₂ := MonoidHom.ext fun g => by simp [emb_self]
  obtain ⟨fl, I⟩ := H.ex
  have St := mirabolicDescentStep_of_equivariant (ψ := ψ) (ρ' := π.comp siegelLeviHom₂) le_rfl le_rfl (τ := sca θ) (D := D) (fl := fl) (by rwa [e, e'])
    (by rwa [e, e']) (fun w hw => by simp [eq_one_of_Yk_of_le hw le_rfl]) (fun w hw => by simp [eq_one_of_Yk_of_le hw le_rfl])
  obtain ⟨l, l0, hl⟩ := b _ (ht θ hθ).1 fl (sc_scalarAction θ ▸ St) fun x y y' => by
    obtain ⟨j, p, q, r⟩ := ((I.ev H y (π (nS x) y')).and ((I.ev H y y').and
      (mul_bl' h (fun z => (z ᵥ* x.1) ⬝ᵥ z / 2) (by fun_prop) (eA _ _)))).exists
    rw [p, q, ← U x y y', Cond.N, r, map_smul, smul_comm (kS _ _), kS, genericCharacterArg_siegelUnipotent, ← div_eq_mul_inv,
      inv_smul_smul₀ (Circle.coe_ne_zero _)]
  have i0 : (ind (k + 1) v 0).1 0 = 1 := if_pos (norm_zero.le.trans (residueCard_zpow_pos _).le)
  have k1 : ∀ y y' φ, l (D y y' φ) = φ.1 0 • l (D y y' (ind _ v 0)) := fun y y' φ => by
    rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub, ← map_sub]
    exact zero2 H I hl y y' _ (by show φ.1 0 - φ.1 0 * (ind (k + 1) v 0).1 0 = 0; rw [i0, mul_one, sub_self])
  let B1 : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ := D.compr₂ (l ∘ₗ LinearMap.applyₗ (ind (k + 1) v 0))
  refine ⟨l, l0, fun y y' φ => ?_⟩
  rw [k1]
  refine smul_eq_zero_of_right _ (b' _ (ht θ hθ).2 B1 (fun w hw y y' => by simp [rad_top hw])
    (fun w hw y y' => ?_) (fun y y' => ?_) y y')
  · obtain ⟨g, s, hg, -, rfl⟩ := exists_eq_mS_mul_nS le_rfl hw
    have := k1 y (π (nS s) y') (h.N s (ind _ v 0))
    rw [U, h.N_apply, i0] at this
    rw [rad_top hg, siegelLevi_one₂, one_mul]
    exact Eq.trans (by simp [B1]) this.symm
  · rw [← embed_torus_one_eq_fundamentalCoweight le_rfl, emb_self]
    have := k1 (ρ (tμ _ v fun _ => 1) y) (π.comp siegelLeviHom₂ (tμ _ v fun _ => 1) y') (opM (tμ _ v fun _ => 1) (ind _ v 0))
    rw [H.e, leviOperator_apply, zero_vecMul, i0, one_smul, det_one, sca_apply, map_smul] at this
    exact this.symm
end LocalHarmonicAnalysis.FourierJacobiUniqueness
