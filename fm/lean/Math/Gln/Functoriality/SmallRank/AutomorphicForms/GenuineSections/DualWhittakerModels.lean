import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.FinitenessAndBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.PureTensors
import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.FinitenessAndLevel
import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.WeilRepresentation
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LocalBounds
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E4
open AdelicSymplecticBasics GlobalWeilRepresentation AdelicThetaCover E6
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)}
theorem dualWhittakerMap_injective : Function.Injective (dualWhittakerLinear : (GL (Fin n) (Fv F v) → ℂ) → _) := fun W W' h => funext fun a => by
  have : dualWhittaker₂ W _ = dualWhittaker₂ W' _ := congrFun h (starGL ((dSign n _)⁻¹ * a))
  simpa [dualWhittaker₂] using this
theorem irr_dual (h : IrrAdmFn P) : IrrAdmFn (dualP P) := by
  have e : dualP P = P.map dualWhittakerLinear := (P.map dualWhittakerLinear).span_eq
  refine ⟨h.1.dualP, fun e' => h.2.1 ?_, fun W hW => ?_, fun Q hQ hr => ?_, fun J hJ => ?_⟩
  · rw [e] at e'
    exact (Submodule.map_injective_of_injective dualWhittakerMap_injective) (e'.trans (Submodule.map_bot _).symm)
  · obtain ⟨W, a, rfl⟩ := mem_dualWhittakerSpace.1 hW
    exact (h.2.2.1 W a).smooth_dualWhittaker
  · have := h.2.2.2.1 (Q.comap dualWhittakerLinear ⊓ P) inf_le_right fun a W hW => ⟨by
      have := hr (starGL a) _ hW.1
      rwa [show dualWhittakerLinear W = dualWhittaker₂ W from rfl, translate_dualW_eq_dualW_starGL, starGL_starGL] at this, h.1 a W hW.2⟩
    rcases this with a | a
    · refine .inl (eq_bot_iff.2 fun W hW => ?_)
      obtain ⟨W, b, rfl⟩ := mem_dualWhittakerSpace.1 (hQ hW)
      have : W ∈ Q.comap dualWhittakerLinear ⊓ P := ⟨hW, b⟩
      rw [a, Submodule.mem_bot] at this
      rw [this]; rfl
    · refine .inr (le_antisymm hQ fun W hW => ?_)
      obtain ⟨W, b, rfl⟩ := mem_dualWhittakerSpace.1 hW
      rw [← a] at b; exact b.1
  · obtain ⟨V, a, b⟩ := h.2.2.2.2 (J.comap starGLHom) (hJ.preimage continuous_starGL)
    refine ⟨V.map dualWhittakerLinear, inferInstance, fun W hW hj => ?_⟩
    obtain ⟨W, c, rfl⟩ := mem_dualWhittakerSpace.1 hW
    refine ⟨W, b W c fun j k => dualWhittakerMap_injective ?_, rfl⟩
    have := hj _ k
    rwa [translate_dualW_eq_dualW_starGL, starGLHom_apply, starGL_starGL] at this
theorem sph_dual {W : GL (Fin n) (Fv F v) → ℂ} (h : IsNormalizedSphericalGL W) : IsNormalizedSphericalGL (dualWhittaker₂ W) :=
  ⟨by rw [dualWhittaker₂, starGL_one, mul_one, ← one_mul (dSign n _), ← rightTranslate_apply₂ (dSign n _) W, h.2 _ dSign_mem_integralGLSubgroup, h.1],
    fun k hk => by rw [translate_dualW_eq_dualW_starGL, h.2 _ (starGL_mem_integralGLSubgroup.2 hk)]⟩
end loc
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
  {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
theorem strictAnti_neg_fin_cast : StrictAnti fun i : Fin n => -(i : ℤ) := fun _ _ h => neg_lt_neg (by exact_mod_cast h)
theorem mem_leviUnipotentRadical_iff {a : AdelicGL F S0 (Fin n)} : a ∈ LeviUnipotentRadical F S0 n ↔ UniT a.1 ∧ UniT a.2 := by
  rw [mem_adelicRadicalGL_iff, isUnitriangular_iff_radical strictAnti_neg_fin_cast, isUnitriangular_iff_radical strictAnti_neg_fin_cast]
def dA (S0 : Finset (Pl F)) (n : ℕ) : AdelicGL F S0 (Fin n) := rationalToAdelicGL₃ (dSign n F)
theorem adelicAuxElement_eq : dA (F := F) S0 n = (dSign n _, dSign n _) := Prod.ext (map_dSign _) (map_dSign _)
theorem uni_d {A : Type} [CommRing A] {u : GL (Fin n) A} (h : UniT u) :
    UniT (dSign n A * u * (dSign n A)⁻¹) := h.conj_diagonalGL _
theorem star_mem_leviUnipotentRadical {u} (h : u ∈ LeviUnipotentRadical F S0 n) : adelicContragredient u ∈ LeviUnipotentRadical F S0 n :=
  mem_leviUnipotentRadical_iff.2 ⟨(mem_leviUnipotentRadical_iff.1 h).1.star, (mem_leviUnipotentRadical_iff.1 h).2.star⟩
theorem conj_mem_leviUnipotentRadical {u} (h : u ∈ LeviUnipotentRadical F S0 n) : dA S0 n * u * (dA S0 n)⁻¹ ∈ LeviUnipotentRadical F S0 n := by
  rw [adelicAuxElement_eq]; exact mem_leviUnipotentRadical_iff.2 ⟨uni_d (mem_leviUnipotentRadical_iff.1 h).1, uni_d (mem_leviUnipotentRadical_iff.1 h).2⟩
theorem adelicAuxElement_inv : (dA (F := F) S0 n)⁻¹ = dA S0 n := by rw [adelicAuxElement_eq, Prod.inv_mk, dSign_inv, dSign_inv]
def starN : LeviUnipotentRadical F S0 n ≃ₜ* LeviUnipotentRadical F S0 n where
  toFun g := ⟨adelicContragredient g.1, star_mem_leviUnipotentRadical g.2⟩
  invFun g := ⟨adelicContragredient g.1, star_mem_leviUnipotentRadical g.2⟩
  left_inv _ := Subtype.ext (adelicContragredient_involutive _)
  right_inv _ := Subtype.ext (adelicContragredient_involutive _)
  map_mul' _ _ := Subtype.ext (adelicContragredient_mul _ _)
  continuous_toFun := (continuous_adelicContragredient.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_adelicContragredient.comp continuous_subtype_val).subtype_mk _
theorem star_Γ {u} (h : u ∈ ΓL F S0 (Fin n)) : adelicContragredient u ∈ ΓL F S0 (Fin n) := by
  obtain ⟨γ, rfl⟩ := mem_ΓL.1 h
  exact mem_ΓL.2 ⟨_, (adelicContragredient_rational γ).symm⟩
theorem ψL_mul {u u'} (h : u ∈ LeviUnipotentRadical F S0 n) (h' : u' ∈ LeviUnipotentRadical F S0 n) : ψL ψ (u * u') = ψL ψ u * ψL ψ u' := by
  rw [ψL_eq, ψL_eq, ψL_eq, Prod.fst_mul, Prod.snd_mul, superdiagonalSum_mul (mem_leviUnipotentRadical_iff.1 h).1 (mem_leviUnipotentRadical_iff.1 h').1,
    superdiagonalSum_mul (mem_leviUnipotentRadical_iff.1 h).2 (mem_leviUnipotentRadical_iff.1 h').2, ψ.semilocalChar_add, ψ.finiteAdelicChar_add]; ring
theorem ψL_Γ {u} (h : u ∈ ΓL F S0 (Fin n)) : ψL ψ u = 1 := by
  obtain ⟨γ, rfl⟩ := mem_ΓL.1 h
  rw [ψL_eq, ← ψ.semilocalChar_mul_finiteAdelicChar_eq_one (supA γ.val), ← superdiagonalSum_map₂, ← superdiagonalSum_map₂]; rfl
theorem whittaker_comp_starA {Φ : AdelicGL F S0 (Fin n) → ℂ} (h : ∀ γ a, Φ (rationalToAdelicGL₃ γ * a) = Φ a) (a) :
    WL ψ l (fun x => Φ (adelicContragredient x)) a = WL ψ l Φ (dA S0 n * adelicContragredient a) := by
  have hΓ : ∀ γ ∈ ΓL F S0 (Fin n), ∀ a, Φ (γ * a) = Φ a := fun γ hγ a => by
    obtain ⟨γ, rfl⟩ := mem_ΓL.1 hγ; exact h γ a
  have hd : dA S0 n ∈ ΓL F S0 (Fin n) := mem_ΓL.2 ⟨_, rfl⟩
  have e1 := l.q.integral_conj l.q (g := dA S0 n) (fun u => ⟨conj_mem_leviUnipotentRadical, fun hu => by
      have := conj_mem_leviUnipotentRadical hu
      rw [adelicAuxElement_inv] at this
      rw [show u = (dA S0 n)⁻¹ * (dA S0 n * u * (dA S0 n)⁻¹) * dA S0 n by group, adelicAuxElement_inv]; exact this⟩)
    (fun u _ => conj_mem_iff hd u) (f := fun u => Φ (u * (dA S0 n * adelicContragredient a)) * (ψL ψ u)⁻¹)
    fun γ a b u c => by rw [mul_assoc, hΓ _ a, ψL_mul b c, ψL_Γ a, one_mul]
  have e2 := l.q.integral_eq (l.q.iso starN fun u => ⟨star_Γ, fun h => adelicContragredient_involutive u.1 ▸ star_Γ h⟩)
    (f := fun u => Φ (u.1 * adelicContragredient a) * (ψL ψ (adelicContragredient u.1))⁻¹) fun γ b u => by
      rw [Subgroup.coe_mul, mul_assoc, hΓ _ b, adelicContragredient_mul, ψL_mul (star_mem_leviUnipotentRadical γ.2) (star_mem_leviUnipotentRadical u.2), ψL_Γ (star_Γ b), one_mul]
  have e3 := integral_transport (ν := l.ν) (E := l.E) starN.toHomeomorph
    fun u => Φ (u.1 * adelicContragredient a) * (ψL ψ (adelicContragredient u.1))⁻¹
  rw [WL, WL, ← e1]
  refine Eq.trans ?_ ((e2.trans e3).symm.trans ?_)
  · exact integral_congr_ae (.of_forall fun u => by
      simp only [adelicContragredient_mul]
      exact congrArg (fun t => _ * (ψL ψ t)⁻¹) (adelicContragredient_involutive u.1).symm)
  · refine integral_congr_ae (.of_forall fun u => ?_)
    have : dA S0 n * u.1 * (dA S0 n)⁻¹ * (dA S0 n * adelicContragredient a) = dA S0 n * (u.1 * adelicContragredient a) := by group
    simp only [this, hΓ _ hd]
    congr 2
    rw [ψL_eq, ψL_eq, adelicAuxElement_eq, adelicContragredient, superdiagonalSum_starGL (mem_leviUnipotentRadical_iff.1 u.2).1, superdiagonalSum_starGL (mem_leviUnipotentRadical_iff.1 u.2).2,
      ← superdiagonalSum_signDiagonal_conj, ← superdiagonalSum_signDiagonal_conj]; rfl
theorem finSmooth_star {Φ : AdelicGL F S0 (Fin n) → ℂ} (h : FinSmooth Φ) : FinSmooth fun x => Φ (adelicContragredient x) := by
  refine finSmooth_of ?_
  filter_upwards [(starGL_cont.tendsto' 1 1 starGL_one).eventually (FinSmooth.ev h)] with a ha
  funext x
  have := congrFun ha (adelicContragredient x)
  rw [rightTranslate_apply₂, adelicContragredient_mul]; simpa [adelicContragredient] using this
theorem isCompL_star (hn : 1 ≤ n) (hρ : l.Cusp ρ) {𝒰} (h : IsCompL ψ l ρ 𝒰) :
    IsCompL ψ l (starρ ρ) fun v => dualP (𝒰 v) := by
  refine ⟨fun v => ⟨irr_dual (h.1 v).1, fun W hW => ?_⟩,
    h.2.1.mono fun v ⟨W, a, b⟩ => ⟨_, mem_dualWhittakerSpace.2 ⟨W, a, rfl⟩, sph_dual b⟩, fun φ hφ hs g => ?_⟩
  · obtain ⟨W, a, rfl⟩ := mem_dualWhittakerSpace.1 hW
    exact IsWhittakerFunctionGL.isWhittakerFunctionGL_dualWhittaker ((h.1 v).2 W a)
  have e : ex φ = fun x => ex (starφ φ) (adelicContragredient x) := funext fun x => by
    rw [ex_starφ hn]; exact congrArg _ (adelicContragredient_involutive x).symm
  have e' : ex (starφ φ) = fun x => ex φ (adelicContragredient x) := funext (ex_starφ hn φ)
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a : FiniteAdelicGL₅ F S0 n => dSign n _ * starGL a)
    (h.2.2 _ hφ (e' ▸ finSmooth_star hs) (dSign n _ * starGL g))
  rw [Submodule.map_span] at this
  have e2 : (fun h => WL ψ l (ex φ) (g, h)) = fun h => WL ψ l (ex (starφ φ)) (dA S0 n * adelicContragredient (g, h)) :=
    funext fun h => by rw [e, whittaker_comp_starA (ex_rat hn hρ (mem_starρ.1 hφ))]
  rw [e2, adelicAuxElement_eq]
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨W, a, rfl⟩, rfl⟩
  refine ⟨fun v => dualWhittaker₂ (W v), ⟨fun v => mem_dualWhittakerSpace.2 ⟨_, a.1 v, rfl⟩, a.2.mono fun v => sph_dual⟩, ?_⟩
  funext x
  simp only [LinearMap.funLeft_apply, whittakerEulerProduct, dualWhittaker₂, map_mul, map_dSign, map_starGL]
end SymplecticTransfer.E4
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E4
open AdelicSymplecticBasics GlobalWeilRepresentation AdelicThetaCover
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle} {N : Mp n v χ}
  {P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)} {f : N.G → GL (Fin n) (Fv F v) → ℂ}
def leviWeilFactor (N : Mp n v χ) (a : GL (Fin n) (Fv F v)) : ℂ := N.γψ a.val.det * (‖a.val.det‖ ^ rh n : ℝ)
theorem jv_eq_gamma_mul_norm_det_pow (a : GL (Fin n) (Fv F v)) :
    N.γψ a.val.det * (‖a.val.det‖ : ℂ) ^ ((0 : ℂ) + (n + 1) / 2) = leviWeilFactor N a := by
  rw [leviWeilFactor, Complex.ofReal_cpow (norm_nonneg _)]; simp
theorem jv_ne_zero (a) : leviWeilFactor N a ≠ 0 := mul_ne_zero (LA.γ_ne N a)
  (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (LA.norm_det_pos₂ a) _).ne')
theorem sec_m (h : IsSec N P 0 f) (a x) : f (N.mt a * x) = leviWeilFactor N a • rt a (f x) := by
  have := h.2.2.1 a 0 x
  rwa [HeightsAndSections.unipotentLift_zero₂, mul_one, jv_eq_gamma_mul_norm_det_pow] at this
theorem sec_n (h : IsSec N P 0 f) (b x) : f (N.nt b * x) = f x := by
  have := h.2.2.1 1 b x
  rw [mul_assoc, sec_m h, jv_eq_gamma_mul_norm_det_pow, rightTranslate_one₃, rightTranslate_one₃] at this
  exact smul_right_injective _ (jv_ne_zero 1) this
end loc
theorem continuous_of_continuous_mul_compact {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y]
    {P K : Set G} (hP : IsClosed P) (hK : IsCompact K) (hs : ∀ g, ∃ k ∈ K, g * k⁻¹ ∈ P) {f : G → Y}
    (h : Continuous fun q : P × K => f (q.1.1 * q.2.1)) : Continuous f := by
  have := isCompact_iff_compactSpace.1 hK
  let S : Set (G × K) := {q | q.1 * q.2.1⁻¹ ∈ P}
  have hS : IsClosed S := hP.preimage (by fun_prop)
  have q : IsQuotientMap fun q : S => q.1.1 :=
    (isClosedMap_fst_of_compactSpace.comp hS.isClosedMap_subtype_val).isQuotientMap (by fun_prop)
      fun g => let ⟨k, a, b⟩ := hs g; ⟨⟨(g, ⟨k, a⟩), b⟩, rfl⟩
  rw [q.continuous_iff]
  refine (h.comp (f := fun q : S => (⟨q.1.1 * q.1.2.1⁻¹, q.2⟩, q.1.2)) (by fun_prop)).congr fun q => ?_
  simp
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
  {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
abbrev realCoverInclusion (y : ∀ w, (C.re w).G) : AdelicMetaplecticGroup C M := ((y, 1), 1)
theorem ad_cont (r) : Continuous (ad r : AdelicGL F S0 (Fin n) → ℂ) :=
  Complex.continuous_ofReal.comp (abDet_cont.rpow_const fun a => .inl (abDet_pos a).ne')
theorem θ_P {α} (N : MpR n α) {p : N.G} {a b} (h : N.pr p = mS a * nS b) : θr N p ≠ 0 := by
  have : θr N (N.mt a * N.nt b) ≠ 0 := by
    rw [θr_m, ← mul_one (N.nt b), θr_n, θr_one, mul_one]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.1 (by rw [N.γψ_norm _ a.det_ne_zero]; simp)))
      (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (abs_pos.2 a.det_ne_zero) _).ne')
  rcases realMetaplectic_eq_or_eq_center_mul N (x := p) (y := N.mt a * N.nt b) (by rw [h, map_mul, N.proj_auxMap_eq, N.proj_unipotentLift]) with e | e
  · rwa [e]
  · rw [e, realTheta_center_mul]; exact neg_ne_zero.2 this
theorem cont_of (h : Gen f) (hN : IsSiegelUnipotentInvariant f) (hc : ∀ x, Continuous (Psi f x)) {m} {t : Fin m → AdelicMetaplecticGroup C M}
    {c : Fin m → (∀ w, (C.re w).G) → ℂ} (h1 : ∀ j, Continuous (c j))
    (h2 : ∀ k, realCoverInclusion k ∈ CoverMaximalCompact C M → rt (realCoverInclusion k) f = ∑ j, c j k • rt (t j) f) (x : AdelicMetaplecticGroup C M) :
    Continuous fun y => f (x * realCoverInclusion y) := by
  let x' : AdelicMetaplecticGroup C M := ((1, x.1.2), x.2)
  suffices Continuous fun y => f (realCoverInclusion y * x') from
    (this.comp (continuous_const_mul x.1.1)).congr fun y => congrArg f (Prod.ext (Prod.ext (by simp [x']) (by simp [x'])) (by simp [x']))
  let P : Set (∀ w, (C.re w).G) := {p | ∀ w, ((C.re w).pr (p w)).val.toBlocks₂₁ = 0}
  have en : ∀ w i j, Continuous fun p : ∀ w, (C.re w).G => ((C.re w).pr (p w)).val i j := fun w i j =>
    (continuous_symplectic_entry i j).comp ((C.re w).cov.continuous.comp (continuous_apply w))
  refine continuous_of_continuous_mul_compact (P := P) (K := Set.univ.pi fun w => {y | (C.re w).pr y ∈ Kre n}) ?_
    (isCompact_univ_pi fun w => E5.mpr_cpt _) (fun g => ?_) ?_
  · simp only [P, Set.setOf_forall]
    exact isClosed_iInter fun w => isClosed_eq (continuous_matrix fun i j => en w _ _) continuous_const
  · choose a b k hk e using fun w => real_iwasawa_decomposition ((C.re w).pr (g w))
    choose y hy using fun w => (C.re w).surj (k w)
    refine ⟨y, fun w _ => by simpa [hy] using hk w, fun w => ?_⟩
    rw [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, hy, e, mul_inv_cancel_right, siegelLevi_mul_siegelUnipotent_val]; simp
  choose a b e using fun (p : P) w => exists_eq_siegelLevi_mul_siegelUnipotent (p.2 w)
  choose A hA hA' using fun p : P => exists_semilocalGL_of_components (S0 := S0) (a p) fun _ => 1
  have Ac : Continuous A := by
    refine cont_gl (fun i j => ?_) fun i j => ?_
    · refine ((continuous_pi fun w => (en w (.inl i) (.inl j)).comp continuous_subtype_val).prodMk
        (continuous_const (y := fun _ => (1 : Matrix _ _ _) i j))).congr fun p => Prod.ext (funext fun w => ?_)
          (funext fun v => ?_)
      · simp only [Function.comp, e, siegelLevi_mul_siegelUnipotent_val, ← hA p w]; rfl
      · exact (congrArg (fun g => g.val i j) (hA' p v)).symm
    · refine ((continuous_pi fun w => (en w (.inr j) (.inr i)).comp continuous_subtype_val).prodMk
        (continuous_const (y := fun _ => (1 : Matrix _ _ _) i j))).congr fun p => Prod.ext (funext fun w => ?_)
          (funext fun v => ?_)
      · simp only [Function.comp, e, siegelLevi_mul_siegelUnipotent_val, ← hA p w]; rfl
      · exact (congrArg (fun g => g⁻¹.val i j) (hA' p v)).symm
  have t0 : ∀ p : P, Θ (realCoverInclusion p.1 : AdelicMetaplecticGroup C M) ≠ 0 := fun p => by
    simp only [Θ, ΘR, ΘF_one, Pi.one_apply, θf_one, Finset.prod_const_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun w _ => θ_P _ (e p w)
  have tc : Continuous fun p : P => Θ (realCoverInclusion p.1 : AdelicMetaplecticGroup C M) := by
    simp only [Θ, ΘR, ΘF_one, Pi.one_apply, θf_one, Finset.prod_const_one, mul_one]
    exact continuous_finsetProd _ fun w _ => (θr_cont _).comp ((continuous_apply w).comp continuous_subtype_val)
  have Ac' : Continuous fun p => ((A p, 1) : AdelicGL F S0 (Fin n)) := Ac.prodMk continuous_const
  refine Continuous.congr (f := fun q => (ad (1 / 2) (A q.1, 1) / Θ (realCoverInclusion q.1.1 : AdelicMetaplecticGroup C M) * ad (rh n) (A q.1, 1)) *
    ∑ j, c j q.2.1 * Psi f (x' * t j) (A q.1, 1)) ?_ fun q => ?_
  · exact ((((((ad_cont _).comp Ac').div tc t0).mul ((ad_cont _).comp Ac'))).comp continuous_fst).mul
      (continuous_finsetSum _ fun j _ => ((h1 j).comp (continuous_subtype_val.comp continuous_snd)).mul
        (((hc _).comp Ac').comp continuous_fst))
  · have e1 : (realCoverInclusion (q.1.1 * q.2.1) * x' : AdelicMetaplecticGroup C M) = realCoverInclusion q.1.1 * (x' * realCoverInclusion q.2.1) :=
      Prod.ext (by simp [x']) (by simp [x'])
    have hk : realCoverInclusion q.2.1 ∈ CoverMaximalCompact C M := ⟨fun w => q.2.2 w trivial, fun v => by simp [prH, SemilocalMetaplecticCovers.pr], one_mem _⟩
    rw [e1, ← Psi_one h, Psi_P (a := (A q.1, 1)) (u := ((fun w => nS (b q.1 w), 1), 1)) h hN
      (mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun w => mem_siegelRadical_iff.2 ⟨_, rfl⟩, fun _ => one_mem _, one_mem _⟩)
      (Prod.ext (Prod.ext (funext fun w => by simp [prH, SemilocalMetaplecticCovers.pr, mA, e, hA])
        (funext fun w => by simp [prH, SemilocalMetaplecticCovers.pr, mA, hA'])) (by simp [prH, mA]))
      (div_mul_cancel₀ _ (t0 _)), Psi_exp (h2 _ hk)]
    simp
variable {𝒰 : PMs S0 n} {fv : LocalSectionTuple ψ M}
def PureTensorWhittaker (fv : LocalSectionTuple ψ M) (x : Ghf M) : FiniteAdelicGL₅ F S0 n → ℂ := whittakerEulerProduct fun v => fv v (x.1.2 v)
theorem loc_pure (h : LocSec ψ M 𝒰 false fv) (x : Ghf M) : IsPureWhittakerTensorGL 𝒰 fun v => fv v (x.1.2 v) := by
  refine ⟨fun v => (h.1 v).1 _, ?_⟩
  filter_upwards [h.2, Ghf_ae x] with v a ⟨k, e⟩
  rw [e, ← one_mul ((M v).s k), a.2.2]; exact a.2.1
theorem PW_genuine (h : LocSec ψ M 𝒰 false fv) {z : Ghf M} (hz : z.1.1 = 1) (x) : PureTensorWhittaker fv (z * x) = eF z • PureTensorWhittaker fv x :=
  funext fun a => prodF_odd (g := fun v y => fv v y (GeneralLinearGroup.map (finiteAdeleEval v) a))
    (fun v y => congrFun ((h.1 v).2.1 y) _) hz (eventually_whittaker_finiteAdeleEval_eq_one (loc_pure h x).2 a)
theorem PW_mF_mul (h : LocSec ψ M 𝒰 false fv) (a x) :
    PureTensorWhittaker fv (mF M a * x) = (γF M a * (finiteAdelicAbs F S0 a.val.det ^ rh n : ℝ)) • rt a (PureTensorWhittaker fv x) := by
  funext b
  rw [Pi.smul_apply, rightTranslate_apply₂, smul_eq_mul, γF, ← (fp_pow a _).2, ← fp_mul (γ_ae a) (fp_pow a _).1, PureTensorWhittaker, PureTensorWhittaker, whittakerEulerProduct,
    whittakerEulerProduct, ← fp_mul (((γ_ae (M := M) a).and (fp_pow a _).1).mono fun v h => by rw [h.1, h.2, one_mul])
      (eventually_whittaker_finiteAdeleEval_eq_one (loc_pure h x).2 _)]
  refine finprod_congr fun v => (congrFun (sec_m (h.1 v) _ _) _).trans ?_
  rw [leviWeilFactor, det_map, map_mul]; rfl
theorem PW_siegelRadical_invariant (h : LocSec ψ M 𝒰 false fv) {u} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) (x) :
    PureTensorWhittaker fv ((nH C M u).2 * x) = PureTensorWhittaker fv x := by
  unfold PureTensorWhittaker; congr 1; funext v
  obtain ⟨b, e⟩ := (nH_exists_components (C := C) (M := M) hu).2.2.2 v
  exact (congrArg (fun y => fv v (y * x.1.2 v)) e).trans (sec_n (h.1 v) _ _)
theorem PW_exists_level (h : LocSec ψ M 𝒰 false fv) : ∃ J, IsOpenLevelFamily J ∧ ∀ k, MemLevelSubgroup J k → ∀ x, PureTensorWhittaker fv (x * k) = PureTensorWhittaker fv x := by
  refine ⟨fun v => (M v).compactStabilizer (fv v), ⟨fun v => by rw [Mp.coe_compactStabilizer]; exact (h.1 v).2.2.2,
    h.2.mono fun v a => eq_top_iff.2 fun k _ => ?_⟩, fun k hk x => ?_⟩
  · rw [← SetLike.mem_coe, Mp.coe_compactStabilizer]; exact fun x => a.2.2 x k
  · unfold PureTensorWhittaker; congr 1; funext v
    obtain ⟨j, a, e⟩ := hk v
    rw [← SetLike.mem_coe, Mp.coe_compactStabilizer] at a
    exact (congrArg (fun y => fv v (x.1.2 v * y)) e).trans (a _)
theorem Psi_nR (h : Gen f) (hN : IsSiegelUnipotentInvariant f) {u} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) (x) :
    Psi f (((nH C M u).1, 1) * x) = Psi f x := by
  obtain ⟨h0, h1, h2, -⟩ := nH_exists_components (C := C) (M := M) hu
  choose b h1 using h1
  choose b' h2 using h2
  simpa using Psi_P (p := ((nH C M u).1, 1)) (a := 1) (g := 1) (u := (u.1, 1)) h hN
    (mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨(mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hu).1, (mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hu).2.1, one_mem _⟩)
    (by rw [adelicSiegelLevi_one, one_mul]; have := congrArg Prod.fst h0; exact Prod.ext this rfl) (by
      have a (w) : θr _ ((C.re w).nt (b w)) = 1 := by rw [← mul_one ((C.re w).nt _), θr_n, θr_one]
      have a' (w) : θf _ ((C.fin w).nt (b' w)) = 1 := by rw [← mul_one ((C.fin w).nt _), θf_n, θf_one]
      simp [Θ, ΘR, h1, h2, a, a']) x
theorem fin_tr {X : Type} [MulAction ℂ X] {f : AdelicMetaplecticGroup C M → X} (h : Gen f) {J} (hJ : IsOpenLevelFamily J)
    (hf : ∀ k, MemLevelSubgroup J k → ∀ x, f (x * (1, k)) = f x) : ∃ T : Finset (Ghf M), ∀ k : Ghf M, k.1.1 ∈ Kf S0 n →
      ∃ r ∈ T, ∃ c : ℂ, ∀ x, f (x * (1, k)) = c • f (x * (1, r)) := by
  classical
  choose s hs using exists_Ghf (M := M)
  obtain ⟨T, -, hT⟩ := (Kf_compact (S0 := S0) (n := n)).elim_nhds_subcover
    (fun g => {g' | ∃ k : Ghf M, MemLevelSubgroup J k ∧ k.1.1 = g⁻¹ * g'}) fun g _ =>
      ((continuous_const_mul g⁻¹).tendsto' g 1 (inv_mul_cancel g)).eventually
        (p := fun g => ∃ k : Ghf M, MemLevelSubgroup J k ∧ k.1.1 = g) ((ev_glob 1 hJ).mono
        fun g ⟨y, k, a, _, b, c⟩ => ⟨k, b, by rw [mul_one, one_mul] at c; rw [← c, a]⟩)
  refine ⟨T.image s, fun k hk => ?_⟩
  obtain ⟨g, hg, j, a, b⟩ := Set.mem_iUnion₂.1 (hT hk)
  have hz : prH C M (1, k * (s g * j)⁻¹) = 1 := Prod.ext semilocalCover_proj_one (by simp [prH, hs, b])
  refine ⟨_, Finset.mem_image_of_mem _ hg, eR (1 : C.G) * eF (k * (s g * j)⁻¹), fun x => ?_⟩
  rw [← hf j a (x * (1, s g)), ← h _ _ hz, ← mul_assoc, ← mul_assoc, ← ker_comm hz x]
  congr 1; simp [mul_assoc]
theorem build (hn : 1 ≤ n) (I : InFourier ψ l) (I' : FlathUniquenessGL ψ l) (hρ : l.Cusp ρ) (hU : IsCompL ψ l ρ 𝒰) {FR}
    (hR : SectionOccursIn ψ M C l ρ false FR) (hv : LocSec ψ M 𝒰 false fv) :
    ∃ f, Sec C M ρ false f ∧ IsPureSection ψ M C l f FR fv := by
  obtain ⟨f0, h0, x0, rfl⟩ := hR
  obtain ⟨h1, h2, h3, h4⟩ := sec_iff.1 h0
  have g0 := GenFn.gen h1
  have : ∀ x : AdelicMetaplecticGroup C M, ∃ Φ ∈ Aρ ρ, ∀ g h, WL ψ l Φ (g, h) = WL ψ l (Psi f0 (x.1, x0)) (g, 1) * PureTensorWhittaker fv x.2 h := by
    intro x
    obtain ⟨φ, a, e⟩ := mem_Aρ.1 (h4 (x.1, x0))
    obtain ⟨φ', a', -, b⟩ := ((I' ρ hρ).2 𝒰 hU).1 φ a (e ▸ Psi_finSmooth h1 h3 _) 1 _ (loc_pure hv x.2)
    exact ⟨_, ⟨φ', a', rfl⟩, e ▸ b⟩
  choose Φ hA hW using this
  have uq : ∀ x Ψ, Ψ ∈ Aρ ρ → (∀ g h, WL ψ l (Psi f0 (x.1, x0)) (g, 1) * PureTensorWhittaker fv x.2 h = WL ψ l Ψ (g, h)) →
      Φ x = Ψ := fun x Ψ a b => eq_of_whittaker_eq hn I hρ (hA x) a fun p => (hW x p.1 p.2).trans (b _ _)
  have sp : ∀ (p y : C.G), ((p * y, x0) : AdelicMetaplecticGroup C M) = (p, 1) * (y, x0) := fun p y => by simp
  have sp' : ∀ (p y : C.G), ((y * p, x0) : AdelicMetaplecticGroup C M) = (y, x0) * (p, 1) := fun p y => by simp
  have gΦ : Gen Φ := fun z x hz => uq _ _ (Submodule.smul_mem _ _ (hA x)) fun g h => by
    have hz' := congrArg Prod.fst hz
    rw [Prod.fst_mul, sp, Psi_gen g0 (z.1, 1) _ (Prod.ext hz' rfl), Prod.snd_mul,
      PW_genuine hv (congrArg Prod.snd hz), leviWhittaker_smul, leviWhittaker_smul, hW]
    simp; ring
  have mΦ : ∀ a x, Φ (mH C M a * x) = (γH C M a * ad (rh n) a) • rt a (Φ x) := fun a x =>
    uq _ _ (Submodule.smul_mem _ _ (cuspidalSpace_right_invariant hn hρ _ _ (hA x))) fun g h => by
      rw [mH_eq_mR_mF, Prod.fst_mul, sp, Psi_semilocalLeviLift_mul g0 h3, Prod.snd_mul, PW_mF_mul hv, leviWhittaker_smul, leviWhittaker_smul, leviWhittaker_rightTranslate, leviWhittaker_rightTranslate,
        ← Prod.mk.eta (p := a), Prod.mk_mul_mk, Prod.mk_mul_mk, hW, γH_eq, ad_split, ad_split]
      simp [finiteAdelicAbs_one]; ring
  have nΦ : ∀ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), ∀ x, Φ (nH C M u * x) = Φ x := fun u hu x =>
    uq _ _ (hA x) fun g h => by rw [Prod.fst_mul, sp, Psi_nR g0 h3 hu, Prod.snd_mul, PW_siegelRadical_invariant hv hu, hW]
  have pΦ : ∀ x, Psi (fun x => Φ x 1) x = Φ x := fun x => funext fun a => by
    rw [Psi, mΦ, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (mul_ne_zero (γH_ne _) (ad_ne _ _)), rightTranslate_apply₂,
      one_mul]
  obtain ⟨J, hJ, lv⟩ := PW_exists_level hv
  have lF : ∀ k, MemLevelSubgroup J k → ∀ x, Φ (x * (1, k)) = Φ x := fun k hk x =>
    uq _ _ (hA x) fun g h => by rw [Prod.snd_mul, lv k hk, hW]; simp
  obtain ⟨m, t, c, B, -, hc⟩ := translate_expansion_bounded h1 (S := {k | k ∈ CoverMaximalCompact C M ∧ k.2 = 1}) fun _ h => h.1
  have kR : ∀ k ∈ CoverMaximalCompact C M, ∀ x, Φ (x * (k.1, 1)) =
      ∑ j, ((c j).sum fun x a => a * f0 (x * (k.1, 1))) • Φ (x * ((t j).1.1, 1)) := fun k hk x =>
    uq _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hA _)) fun g h => by
      rw [Prod.fst_mul, sp', Psi_exp (hc _ ⟨fst_one_mem_KH hk, rfl⟩).1,
        whittaker_finset_sum _ fun j => (Aρ_cont hn hρ (h4 _)).const_smul _, whittaker_finset_sum _ fun j => (Aρ_cont hn hρ (hA _)).const_smul _,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (((t j).1.1, 1) : AdelicMetaplecticGroup C M) = t j := Prod.ext rfl (t j).2.2.symm
      rw [leviWhittaker_smul, leviWhittaker_smul, hW, Prod.fst_mul, sp']
      simp only [Prod.snd_mul, mul_one, mul_assoc]
      rw [this]
  have g1 : Gen fun x => Φ x 1 := fun z x hz => congrFun (gΦ z x hz) 1
  have n1 : IsSiegelUnipotentInvariant fun x => Φ x 1 := fun u hu x => congrFun (nΦ u hu x) 1
  refine ⟨fun x => Φ x 1, sec_iff.2 ⟨⟨g1.isZ, ?_, ?_⟩, ?_, n1, fun x => by rw [pΦ]; exact hA x⟩, fun x => ?_⟩
  · refine cont_of g1 n1 (fun x => by rw [pΦ]; exact Aρ_cont hn hρ (hA x)) (t := fun j => ((t j).1.1, 1))
      (c := fun j k => (c j).sum fun x a => a * f0 (x * realCoverInclusion k))
      (fun j => continuous_finsetSum _ fun x _ => continuous_const.mul (h1.2.1 x)) fun k hk => funext fun x => ?_
    simpa using congrFun (kR _ hk x) 1
  · obtain ⟨J0, J', a, -, -, b⟩ := h1.2.2
    refine ⟨J0, J, a, hJ.1, hJ.2, fun k e1 e2 e3 => funext fun x => ?_⟩
    rw [rightTranslate_apply₂, show x * k = x * (k.1, 1) * (1, k.2) by simp [mul_assoc], lF _ e3]
    refine congrFun (uq _ _ (hA x) fun g h => ?_) 1
    rw [Prod.fst_mul, sp', ← Psi_rightTranslate, b (k.1, 1) e1 e2 fun v => ⟨1, one_mem _, by simp⟩, hW]; simp
  · obtain ⟨T, hT⟩ := fin_tr gΦ hJ lF
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun p : Fin m × T =>
      rt (((t p.1).1.1, p.2.1) : AdelicMetaplecticGroup C M) fun x => Φ x 1)
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun p : Fin m × T =>
      rt (((t p.1).1.1, p.2.1) : AdelicMetaplecticGroup C M) fun x => Φ x 1)) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨r, hr, d, e⟩ := hT k.2 hk.2.2
    have : rt k (fun x => Φ x 1) = ∑ j, (d * (c j).sum fun x a => a * f0 (x * (k.1, 1))) •
        rt (((t j).1.1, r) : AdelicMetaplecticGroup C M) fun x => Φ x 1 := funext fun x => by
      rw [rightTranslate_apply₂, show x * k = x * (k.1, 1) * (1, k.2) by simp [mul_assoc], e,
        show x * (k.1, 1) * (1, r) = x * (1, r) * (k.1, 1) by simp [mul_assoc], kR k hk]
      simp [Finset.mul_sum, mul_assoc]
    show rt k _ ∈ _
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, ⟨r, hr⟩), rfl⟩)
  · dsimp only
    rw [sectionWhittakerValue_eq_leviWhittaker, sectionWhittakerValue_eq_leviWhittaker, pΦ]
    refine (hW x 1 1).trans ?_
    simp only [PureTensorWhittaker, whittakerEulerProduct, map_one]; rfl
end SymplecticTransfer.E4
end
end
