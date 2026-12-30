import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.Basic
namespace ArtinSoluble.R.Setting
open Filter
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : SliceRing p D.d} {y y' : D.Pt X} {w : Place p} {q : D.Probe}
  {g : 𝔾 p} {x : D.W} {S : Set (Place p)} {G : Type} [CommGroup G] [TopologicalSpace G]
open PointWeights Matrix
section ring
variable {κ : Type} [CommRing κ] {ρ : MatRep D.GK (ZMod p) κ}
theorem near_map (hS : IsPrimeSet D.K S) (π : D.GK →ₜ* G) (hπ : ∀ g, toCl _ S g = 1 → π g = 1) (φ : G →ₜ* D.Γ)
    (hφ : ∀ g, φ (π g) = D.toΓ g) (f : Iwasawa X.Λbar G →+* κ) (hf : ∀ a, f a = 0 → Iwasawa.push _ φ a ∈ y.asIdeal) :
    D.Near y ((D.Vtw X π).map f) := by
  refine ⟨(Units.map f.toMonoidHom).comp (D.θtw X G), (Units.map f.toMonoidHom).comp ((Iwasawa.univChar X.Λbar G).comp π.toMonoidHom),
    ?_, fun x g e => ?_, S, hS, fun g _ hg => by simp [hπ g hg]⟩
  · ext g i j; simp [Vtw, V_apply, apply_ite f]
  · have := hf ((D.θtw X G x).1 * Iwasawa.of _ (π g) - 1) (by simpa [sub_eq_zero] using congrArg Units.val e)
    simpa [mem_ptKer, bracket_apply, coe_θtw, hφ] using this

theorem near_VΓ (f : Iwasawa X.Λbar D.Γ →+* κ) (hf : ∀ a, f a = 0 → a ∈ y.asIdeal) : D.Near y ((D.VΓ X).map f) :=
  near_map (isLevel_pPlaces _).toIsPrimeSet D.toΓ (fun g hg => by simpa using congrArg (D.classGroupToMinusQuotient _) hg) (.id _) (fun _ => rfl) f
    (by simpa using hf)

theorem near_self (y : D.Pt X) : D.Near y ((D.VΓ X).base y.asIdeal.ResidueField) :=
  near_VΓ _ fun _ => Ideal.algebraMap_residueField_eq_zero.1

theorem Near.twist_ω (h : D.Near y ρ) {χ : D.GK →* κˣ} (hχ : ∀ g : D.GK, (g : 𝔾 p) ∈ D.Kω → χ g = 1) : D.Near y (ρ.twist χ) := by
  obtain ⟨θ, η, rfl, h, S, hS, hη⟩ := h
  refine ⟨θ, χ * η, MonoidHom.ext fun g => by simp [mul_smul], fun x g e => ?_, S, hS, fun g h1 h2 => by simp [hχ g h1, hη g h1 h2]⟩
  have h2 : χ g ^ 2 = 1 := by rw [← map_pow]; exact hχ _ (sq_mem_Kω g.2)
  rw [← pow_mem_ptKer two_ne_zero]
  rw [Prod.pow_mk, ← map_pow D.toΓ]
  exact h (x ^ 2) (g ^ 2) (by simpa [mul_pow, h2] using congrArg (fun a : κˣ => a ^ (2 : ℕ)) e)

theorem Near.dual (h : D.Near y ρ) : D.Near y ρ.dual := by
  obtain ⟨θ, η, rfl, h, S, hS, hη⟩ := h
  refine ⟨θ⁻¹, η⁻¹, ?_, fun x g e => h x g (by simpa [mul_comm] using congrArg (·⁻¹) e), S, hS, fun g h1 h2 => by simp [hη g h1 h2]⟩
  ext g i j
  have hF := D.K_le_F g.2
  by_cases e : i = D.act g j
  · have h1 : D.ξ (D.act g j) (g : 𝔾 p)⁻¹ = (D.ξ j g)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← D.ξ_mul (inv_mem g.2) g.2]; simp)
    simp [V_apply, e, ← D.act_mul (inv_mem hF) hF, h1]
  · have : j ≠ D.act (g : 𝔾 p)⁻¹ i := fun h => e (by simp [h, ← D.act_mul hF (inv_mem hF)])
    simp [V_apply, e, this]

theorem Near.tate (h : D.Near y ρ) (A : Type) [CommRing A] [CharP A p] [Algebra A κ] : D.Near y (ρ.tate A) := by
  have : ρ.tate A = ρ.dual.twist (epsChar _ A κ) := rfl
  rw [this]
  refine h.dual.twist_ω fun g _ => epsChar_eq_one_of_char (by rw [← map_natCast (algebraMap A κ), CharP.cast_eq_zero, map_zero]) ?_
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
  simp [D.eps_K g g.2]

theorem PointWeights.mulVec_K1 (θ : D.W →* κˣ) (η : D.GK →* κˣ) {g : D.GK} (hg : (g : 𝔾 p) ∈ D.K1) (v : ZMod p → κ) (j) :
    ((D.V θ).twist η g *ᵥ v) j = (θ (D.ξ j g) * η g : κˣ) * v j := by
  simp [D.V_K1 θ hg, Matrix.smul_mulVec, mulVec_diagonal]; ring
end ring

variable {κ : Type} [Field κ] {ρ : MatRep D.GK (ZMod p) κ}

theorem Near.apply_eq_zero (h : D.Near y ρ) {g : D.GK} (hg : (g : 𝔾 p) ∈ D.K1) {j} (hj : D.wt j g ∉ D.ptKer y) {v : ZMod p → κ}
    (hv : ρ g *ᵥ v = v) : v j = 0 := by
  obtain ⟨θ, η, rfl, h, -⟩ := h
  by_contra h0
  have := congrFun hv j
  rw [mulVec_K1 θ η hg, mul_eq_right₀ h0] at this
  exact hj (wt_eq j g.2 ▸ h _ _ (Units.ext this))

theorem Near.localInv_eq_bot (h : D.Near y ρ) (hw : D.NoInv y w) {L : LimitField p} (hL : L.toSubgroup ≤ D.K.toSubgroup) :
    localInv (ρ.res hL).lin w = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => funext fun j => ?_
  obtain ⟨g, hD, hg, hj⟩ := hw j
  obtain ⟨n, hn, hnL⟩ := exists_pow_mem L g
  exact h.apply_eq_zero (g := ⟨g ^ n, hL hnL⟩) (pow_mem hg n) (by rwa [wt_pow j hg, pow_mem_ptKer hn])
    (hv ⟨g ^ n, hnL⟩ (Place.mem_D.1 (pow_mem hD n)))

theorem Near.eq_zero_of_fixed (h : D.Near y ρ) (hy : D.MemOpenSet y) (L : LimitField p) {v : ZMod p → κ}
    (hv : ∀ g : D.GK, (g : 𝔾 p) ∈ L → (ρ g).mulVec v = v) : v = 0 := by
  obtain ⟨z, hL, hz, -, a, ha, e⟩ := hy.exists_scalar L
  exact funext fun j => h.apply_eq_zero (g := ⟨z, D.K1_le_K hz⟩) hz (e j ▸ ha) (hv _ hL)

theorem Near.span_eq_top (h : D.Near y ρ) (hy : D.MemOpenSet y) :
    Submodule.span κ (ρ '' {g | (g : 𝔾 p) ∈ D.Kω}) = ⊤ := by
  obtain ⟨θ, η, rfl, h, -⟩ := h
  obtain ⟨x, hx⟩ := hy.axis
  obtain ⟨m, hm⟩ := D.ξ_open
  set M := Submodule.span κ ((D.V θ).twist η '' {g | (g : 𝔾 p) ∈ D.Kω})
  have hV (g : 𝔾 p) (hg : g ∈ D.Kω) : D.V θ ⟨g, D.Kω_le_K hg⟩ ∈ M :=
    (M.smul_mem_iff (η ⟨g, D.Kω_le_K hg⟩).ne_zero).1 (Submodule.subset_span ⟨⟨g, D.Kω_le_K hg⟩, hg, rfl⟩)
  have ht : (θ (x ^ p ^ m)).1 - 1 ≠ 0 := fun e => hx <| (pow_mem_ptKer (pow_ne_zero m (Fact.out : p.Prime).ne_zero)).1 (by
    simpa using h (x ^ p ^ m) 1 (Units.ext (by simpa [sub_eq_zero] using e)))
  rw [eq_top_iff, ← (Matrix.stdBasis κ (ZMod p) (ZMod p)).span_eq, Submodule.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  obtain ⟨g, hg, -, e⟩ := hm (Pi.mulSingle j x)
  obtain ⟨r, hr, hi⟩ := D.rot_surj (i - j)
  rw [Matrix.stdBasis_eq_single]
  refine (M.smul_mem_iff (mul_ne_zero (θ (D.ξ j r)).ne_zero ht)).1 ?_
  convert M.sub_mem (hV _ (mul_mem hr (D.K1_le_Kω hg))) (hV r hr) using 1
  ext a b
  simp only [Matrix.sub_apply, V_apply, D.act_mul (D.K_le_F (D.Kω_le_K hr)) (D.K_le_F (D.K1_le_K hg)), D.act_K1 hg,
    D.act_Kω hr, hi, D.ξ_mul_K1 (D.Kω_le_K hr) hg, e]
  by_cases hb : b = j
  · by_cases ha : a = i
    · simp [ha, hb, mul_sub]
    · simp [ha, hb, Ne.symm ha]
  · simp [hb, Ne.symm hb]
end ArtinSoluble.R.Setting
