import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.TangentPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS Cl
variable {g g' : ℕ} {X : AbS ℂ g} {Y : AbS ℂ g'}
theorem exp_app {d : X.Lie} {d' : Y.Lie} {ex ex'} {φ : Hom X Y} {D : d.V →ₗ[ℂ] d'.V} (hx : IsExp X d ex)
    (hy : IsExp Y d' ex') (hD : Lie.IsDifferentialOf d d' φ D) (v : d.V) : ex' (D v) = Hom.app φ _ (ex v) := by
  obtain ⟨Γ, e, ℓ, h, l, hv⟩ := hx
  obtain ⟨Γ', e', ℓ', h', l', hv'⟩ := hy
  apply Subtype.ext
  rw [Hom.app_val, hv, hv']
  exact (UnitarySimilitudeShimura.un0.2 g g' X Y d d' Γ e Γ' e' ℓ ℓ' φ D h h' l l' hD v).symm
theorem exp_zero {d : X.Lie} {ex} (hx : IsExp X d ex) {v : d.V}
    (h0 : ∀ n : ℕ, 0 < n → ex ((n : ℂ)⁻¹ • v) = 0) : v = 0 := by
  obtain ⟨Γ, e, ℓ, h, l, hv⟩ := hx
  have hp : ∀ w, ex w = Un.pt h (ℓ w) := fun w => Subtype.ext ((hv w).trans (Un.pt_val h _).symm)
  have : ℓ v = 0 := Un.lat_zero h.lat fun n hn => ⟨ℓ ((n : ℂ)⁻¹ • v), (Un.pt_zero h).1 (by rw [← hp]; exact h0 n hn), by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]⟩
  simpa using this
theorem app_inj {X Y : AbS ℂ g} (θ : Hom X Y) (hθ : IsIso (Hom.m θ)) {x : X.P ℂ} (h : Hom.app θ _ x = 0) : x = 0 := by
  have h' : Hom.app θ _ x = Hom.app θ _ 0 := by rw [h, map_zero]
  have := congrArg Subtype.val h'
  rw [Hom.app_val, Hom.app_val] at this
  exact Subtype.ext ((cancel_mono (Hom.m θ)).1 this)
theorem W_tr {X Y : AbS ℂ g} (θ : Hom X Y) {M : X.A.Modules} {N : Y.A.Modules} (hM : Inv M) (hN : Inv N)
    (hl : LocallyIsomorphicOnBase X (pb (Hom.m θ) N) M) {m : ℕ} (hm : 0 < m) {x y : X.P ℂ} (hx : m • x = 0) (hy : m • y = 0) {c : ℂ}
    (h : Lvc.W X M m x y c) : Lvc.W Y N m (Hom.app θ _ x) (Hom.app θ _ y) c := by
  obtain ⟨c', hc', -⟩ := Lvc.W.existsUnique_weilPairing_value hN hm (x := Hom.app θ _ x) (y := Hom.app θ _ y)
    (by rw [← map_nsmul, hx, map_zero]) (by rw [← map_nsmul, hy, map_zero])
  have a := Lvc.W.pb θ hx hc'
  have b := LevelGroupActionPolarization.pairCl_holds ℂ g X _ _ m x y c' (invertible_pullback _ hN) hM (Obj.sameCl_of_lIso_of_inv (invertible_pullback _ hN) hM hl) hm hx hy a
  have := (Lvc.W.existsUnique_weilPairing_value hM hm hx hy).unique h b
  subst this; exact hc'
variable {c : UnitaryAlgebraSetting}
def invMulAddMonoidHom₂ (x : FiniteAdelicUnitGroupData c) : c.B →+ c.D.V :=
  AddMonoidHom.mk' (emb c x) fun a b => by simp [emb, TensorProduct.tmul_add, mul_add]
theorem emb_nsmul (x : FiniteAdelicUnitGroupData c) (m : ℕ) (y : c.B) : emb c x (m • y) = m • emb c x y := map_nsmul (invMulAddMonoidHom₂ x) m y
theorem presentationIsomorphism_holds₂ : PresentationIsomorphism := by
  intro c i O O' θ d d' ex ex' D τ J q κ hI hD hE' hP
  have hE := hP.exp
  have hT := exp_app hE hE' hD
  have hinj : Function.Injective D := (injective_iff_map_eq_zero D).2 fun v hv => exp_zero hE fun n hn =>
    app_inj θ hI.1 (by rw [← hT, map_smul, hv, smul_zero, map_zero])
  have hsurj : Function.Surjective D := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
    obtain ⟨_, _, ℓ, _⟩ := hE
    obtain ⟨_, _, ℓ', _⟩ := hE'
    rw [ℓ.finrank_eq, ℓ'.finrank_eq]
  have hz : ∀ v, ex' (D v) = 0 ↔ ex v = 0 := fun v => by
    rw [hT]; exact ⟨app_inj θ hI.1, fun h => by rw [h, map_zero]⟩
  have tor : ∀ (m : ℕ) (y : c.B), m • emb c τ.x y ∈ c.D.Λ → m • ex (J y) = 0 := fun m y h => by
    rw [← map_nsmul, ← map_nsmul]; exact (hP.ker _).2 (by rw [emb_nsmul]; exact h)
  refine ⟨⟨hE', hP.lat, hinj.comp hP.inj, fun y => ?_, fun v hv => ?_, fun b y => ?_, fun j y h => ?_, fun s y h => ?_,
    fun m y y' hm hy hy' => ?_⟩, hinj.comp hP.injectivePeriodPresentation, fun y => ?_⟩
  · exact (hz _).trans (hP.ker y)
  · obtain ⟨w, rfl⟩ := hsurj v
    obtain ⟨y, rfl⟩ := hP.onto w ((hz w).1 hv)
    exact ⟨y, rfl⟩
  · show ex' (D (J _)) = orderActionOnPoints O'.ι b (ex' (D (J y)))
    rw [hT, hT, hP.lin, orderActionOnPoints, orderActionOnPoints, ← Hom.comp_app, ← Hom.comp_app, hI.2.1 b]
  · show (ex' (D (J y))).1 = O'.P j
    rw [hT, Hom.app_val, hP.P j y h]; exact hI.2.2.2.1 j
  · show (ex' (D (J y))).1 = O'.Q s
    rw [hT, Hom.app_val, hP.Q s y h]; exact hI.2.2.2.2 s
  · show Lvc.W O'.X O'.M m (ex' (D (J y))) (ex' (D (J y'))) _
    rw [hT, hT]
    exact W_tr θ O.inv O'.inv hI.2.2.1 hm (tor m y hy) (tor m y' hy') (hP.weil m y y' hm hy hy')
  · show D (J _) - aC' c • D (J y) = D (κ _)
    rw [← map_smul, ← map_sub, hP.kap y]
end UnitaryShimuraModels.PeriodMap₃
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS Cl
variable {c : UnitaryAlgebraSetting}
def obP (i : Lev c.D) (p : c.ComplexInfiniteLevelPoint) : AbelianVarietyWithLevel₂ c i :=
  ⟨p.X, p.i, tp p.L i.t, invertible_tensorPower p.inv _, fun j => (p.μ.η ((i.n : ℚ)⁻¹ • c.D.e j)).1, fun s => (p.μ.η (i.x s)).1⟩
theorem dv (n : ℕ) (hn : 0 < n) (y : c.B) : ∃ y', n • y' = y :=
  ⟨((n : c.k)⁻¹) • y, by
    rw [← Nat.cast_smul_eq_nsmul c.k, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]⟩
theorem emb_mul (x : FiniteAdelicUnitGroupData c) (b : c.D.O) (y : c.B) : emb c x (y * (c.b.eO b).unop) = b • emb c x y := by
  apply c.b.eV.injective
  rw [c.b.eV_lin]
  simp [emb, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
theorem rationalTrace_one_ne_zero₃ : trQ c.k (1 : c.B) ≠ 0 := by
  have h : LinearMap.mulLeft c.k (1 : c.B) = 1 := LinearMap.mulLeft_one _ _
  rw [trQ, h, LinearMap.trace_one]
  have h2 : ((Module.finrank c.k c.B : ℕ) : c.k) = algebraMap ℚ c.k (Module.finrank c.k c.B : ℕ) := by simp
  rw [h2, Algebra.trace_algebraMap]
  have : 0 < Module.finrank c.k c.B := Module.finrank_pos
  have : 0 < Module.finrank ℚ c.k := Module.finrank_pos
  simp; omega
theorem frm_ne {y : c.B} (hy : y ≠ 0) (β : c.Bˣ) : ∃ y', frm c β y y' ≠ 0 := by
  have h1 : star y * (β : c.B) ≠ 0 := mul_ne_zero (star_ne_zero.2 hy) β.ne_zero
  have h2 : algebraMap c.k c.B c.b.ξ ≠ 0 := by simpa using c.b.ξ_ne
  refine ⟨(star y * (β : c.B))⁻¹ * (algebraMap c.k c.B c.b.ξ)⁻¹, ?_⟩
  rw [frm, ← mul_assoc (star y * _) , mul_inv_cancel₀ h1, one_mul, mul_inv_cancel₀ h2]
  exact rationalTrace_one_ne_zero₃
theorem exists_isPeriodPresentation_of_uniformisation (i : Lev c.D) (p : c.ComplexInfiniteLevelPoint) (τ : c.Tri) (hU : c.Un p τ) :
    ∃ (d₀ : p.X.Lie) (ex₀ : d₀.V →+ p.X.P ℂ) (J : c.B →+ d₀.V) (q : ℚ) (κ : (Fin c.D.N → ℂ) →ₗ[ℂ] d₀.V),
      IsPeriodPresentation (obP i p) d₀ ex₀ τ J q κ := by
  obtain ⟨Γ, e, d₀, ℓ, Da, j, E, c₀, κ₀, hU, hL, hDa, hjΓ, hΓj, hη, hR, hPE, hE, hκ, hkap⟩ := hU
  have hη' : ∀ y, p.μ.η (emb c τ.x y) = Un.pt hU (j y) := fun y =>
    Subtype.ext ((hη y).trans (Un.pt_val hU _).symm)
  have van : ∀ (f : c.B →+ (Fin c.D.g → ℂ)), (∀ y, f y ∈ Γ) → ∀ y, f y = 0 := fun f hf y =>
    Un.lat_zero hU.lat fun n hn => by
      obtain ⟨y', rfl⟩ := dv n hn y
      exact ⟨f y', hf y', (map_nsmul f n y').symm⟩
  have hc₀ : c₀ ≠ 0 := by
    rintro rfl
    have h0 : E = 0 := Un.lat_ext₂ hU.lat fun a ha b hb => by
      obtain ⟨y, rfl⟩ := hΓj a ha
      obtain ⟨y', rfl⟩ := hΓj b hb
      rw [hE y y']; simp
    have hg := c.D.g_pos
    have hv : (fun _ => 1 : Fin c.D.g → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hg⟩)
    have := hR.2 _ hv
    simp [h0] at this
  have jinj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun y hy => by
    by_contra h
    obtain ⟨y', h'⟩ := frm_ne h τ.β
    have := hE y y'
    rw [hy, map_zero, LinearMap.zero_apply] at this
    have h2 : c₀ * trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * τ.β * y')) = 0 := by exact_mod_cast this.symm
    exact (mul_ne_zero hc₀ h') h2
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℤ, (s : ℝ) = c.sg ∧ s ≠ 0 := by
    rcases c.hsg with h | h
    · exact ⟨1, by simp [h], one_ne_zero⟩
    · exact ⟨-1, by simp [h], by simp⟩
  have ht : 0 < i.t := by have := i.ht; omega
  let ex₀ : d₀.V →+ p.X.P ℂ := (Un.pt hU).comp ℓ.toLinearMap.toAddMonoidHom
  let J : c.B →+ d₀.V := ℓ.symm.toLinearMap.toAddMonoidHom.comp j
  have hex : ∀ y, ex₀ (J y) = p.μ.η (emb c τ.x y) := fun y => by
    rw [hη']; simp [ex₀, J]
  have hexp : IsExp p.X d₀ ex₀ := ⟨Γ, e, ℓ, hU, hL, fun v => Un.pt_val hU _⟩
  have hmem : ∀ y, emb c τ.x y ∈ c.D.Λ ↔ j y ∈ Γ := fun y => (hjΓ y).symm
  have hT := exp_app hexp hexp hDa
  have hDJ : ∀ y, J (y * aB c) = Da (J y) := fun y => by
    have h0 := van (AddMonoidHom.mk' (fun y => j (y * aB c) - ℓ (Da (ℓ.symm (j y)))) fun a b => by
      simp only [add_mul, map_add]; abel) (fun y => by
        show j _ - _ ∈ Γ
        rw [← Un.pt_zero hU, map_sub, ← hη', emb_mul, p.μ.lin, hη', sub_eq_zero]
        exact (congrArg (Hom.app (End.h (p.i c.D.a)) _) (by simp [ex₀, J])).trans
          ((hT (J y)).symm.trans (by simp [ex₀, J]))) y
    have h1 : j (y * aB c) = ℓ (Da (ℓ.symm (j y))) := sub_eq_zero.1 h0
    apply ℓ.injective
    simp only [J, AddMonoidHom.comp_apply]
    simpa using h1
  refine ⟨d₀, ex₀, J, s * i.t * c₀, ℓ.symm.toLinearMap ∘ₗ κ₀, ⟨hexp, ⟨fun w => ?_, ?_, fun y y' hy hy' => ?_⟩,
    ?_, fun y => ?_, fun v hv => ?_, fun b y => ?_, fun a y h => ?_, fun a y h => ?_,
    fun m y y' hm hy hy' => ?_⟩, ?_, fun y => ?_⟩
  · obtain ⟨n, hn, hw⟩ := c.D.tors w
    have h1 : n • p.μ.η w = 0 := by rw [← map_nsmul]; exact (p.μ.ker _).2 hw
    obtain ⟨a, ha, hx⟩ := Un.tors_pt hU hn h1
    obtain ⟨y, rfl⟩ := hΓj a ha
    obtain ⟨y', rfl⟩ := dv n hn y
    refine ⟨y', (p.μ.ker _).1 ?_⟩
    rw [map_sub, hη', hx, sub_eq_zero, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
  · have : (i.t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
    have : (s : ℚ) ≠ 0 := by exact_mod_cast hs0
    positivity
  · obtain ⟨n, hn⟩ := hR.1.int _ ((hmem y).1 hy) _ ((hmem y').1 hy')
    rw [hE y y'] at hn
    have h2 : c₀ * frm c τ.β y y' = n := by exact_mod_cast hn
    exact ⟨s * i.t * n, by push_cast; rw [← h2, mul_assoc (_ * _ : ℚ)]⟩
  · exact ℓ.symm.injective.comp jinj |>.comp (fun _ _ h => h) 
  · exact (by rw [hex] : ex₀ (J y) = 0 ↔ p.μ.η (emb c τ.x y) = 0).trans ((p.μ.ker _).trans (Iff.rfl))
  · refine ((hΓj (ℓ v) ((Un.pt_zero hU).1 hv))).imp fun y hy => ?_
    simp [J, hy]
  · show ex₀ (J _) = orderActionOnPoints p.i b (ex₀ (J y))
    rw [hex, hex, emb_mul]; exact p.μ.lin b _
  · show (ex₀ (J y)).1 = (p.μ.η _).1
    rw [hex, sub_eq_zero.1 (show p.μ.η _ - p.μ.η _ = 0 by rw [← map_sub]; exact (p.μ.ker _).2 h)]
  · show (ex₀ (J y)).1 = (p.μ.η _).1
    rw [hex, sub_eq_zero.1 (show p.μ.η _ - p.μ.η _ = 0 by rw [← map_sub]; exact (p.μ.ker _).2 h)]
  · have ha : j (m • y) ∈ Γ := (hmem _).1 (by rw [emb_nsmul]; exact hy)
    have hb : j (m • y') ∈ Γ := (hmem _).1 (by rw [emb_nsmul]; exact hy')
    have W0 := Un.weilPairing_tensorPower₂ hU p.inv hPE hm ht ha hb
    have e1 : ∀ y, Un.pt hU ((m : ℂ)⁻¹ • j (m • y)) = ex₀ (J y) := fun y => by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
      simp [ex₀, J]
    rw [e1, e1] at W0
    have hx : E (j y) (j y') = ((c₀ * frm c τ.β y y' : ℚ) : ℝ) := hE y y'
    have e2 : c.sg * (i.t * E (j (m • y)) (j (m • y'))) / m = ((m * (s * i.t * c₀ * frm c τ.β y y') : ℚ) : ℝ) := by
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      have a1 : ∀ y, j (m • y) = (m : ℝ) • j y := fun y => by rw [map_nsmul, Nat.cast_smul_eq_nsmul]
      rw [a1, a1]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hx, ← hs]
      push_cast
      field_simp
    rw [e2, Complex.ofReal_ratCast] at W0
    exact W0
  · exact ℓ.symm.injective.comp hκ
  · have hJ : J y = ℓ.symm (j y) := rfl
    have h2 : Da (J y) - aC' c • J y = ℓ.symm (κ₀ (star τ.v ᵥ* (c.I.ψ τ.β * c.I.ψ y))) := by
      rw [← hkap y, map_sub, ℓ.symm.map_smul, ℓ.symm_apply_apply, hJ]
    refine (congrArg (· - aC' c • J y) (hDJ y)).trans (h2.trans ?_)
    simp [uu, Matrix.vecMul_vecMul]
theorem presentationOfUniformisation_holds : PresentationOfUniformisation := by
  intro c i p τ o d ex hU hv hE
  obtain ⟨θ, h1, h2, h3, h4, h5⟩ := hv
  obtain ⟨d₀, ex₀, J, q, κ, hP⟩ := exists_isPeriodPresentation_of_uniformisation i p τ hU
  obtain ⟨D, hD, -⟩ := lieD_holds ℂ _ _ p.X o.X d₀ d θ
  have sp : spm (algebraMap ℂ ℂ) = 𝟙 (Sp ℂ) := Un.id_comp_id_eq_specMap_algebraMap.symm.trans (Category.id_comp _)
  refine ⟨_, _, _, presentationIsomorphism_holds₂ c i (obP i p) (ob o) θ d₀ d ex₀ ex D τ J q κ
    ⟨h1, h2, h3, fun j => ?_, fun s => ?_⟩ hD hE hP⟩
  · refine (h4 j).trans ?_
    rw [sp, Category.id_comp]
  · refine (h5 s).trans ?_
    rw [sp, Category.id_comp]
end UnitaryShimuraModels.PeriodMap₃
end
end
