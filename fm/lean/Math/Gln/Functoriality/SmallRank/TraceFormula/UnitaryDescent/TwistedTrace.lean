import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.FixedVectorsAbstract
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.LevelsAndSemigroups
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.Lemmas
section
open scoped Classical
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.TwistedHeckeTrace
open InertHeckeOperators UnitaryDescentAscent
variable {G Γ : Type} [Group G] [Group Γ]
section tw
variable {R : Rp G} {σ : Rp Γ} {i : Γ →* G} {p : G →* Γ} {J : Subgroup G} {Jv : Subgroup Γ}
  (P : IsLocalProductDecomposition J Jv i p) {Λ : Module.End ℂ σ.Y →ₗ[ℂ] Module.End ℂ R.Y} (L : Lift σ R i Λ)
  (top : up R i (⊤ : Submodule ℂ σ.Y) = ⊤)
include P L top
theorem tw_place [FiniteDimensional ℂ (fx σ Jv)] (ne : fx σ Jv ≠ ⊥) {θ : Γ → Γ} (hθ : ∀ g, θ (θ g) = g)
    {k : Module.End ℂ R.Y} (hk : ∀ g y, k (R.π (i g) y) = R.π (i (θ g)) (k y))
    {κ : Module.End ℂ σ.Y} (hκ : ∀ g y, κ (σ.π (θ g) y) = σ.π g (κ y)) (κκ : ∀ y, κ (κ y) = y)
    (sκ : PreservesSubmodule (fx σ Jv) κ) {D : Submodule ℂ σ.Y} (le : D ≤ fx σ Jv) (sD : PreservesSubmodule D κ) :
    ∃ d : ProjectorPlaceData R J (fun g => i (p g)), ∃ κ' b, κ' ∈ d.𝒜 ∧ b ∈ d.𝒜 ∧ κ' * κ' = 1 ∧ d.T (κ' * b) (trOn D κ) ∧
      (∀ x ∈ d.𝒜, Commute (k * κ') x) ∧ (∀ y, b y ∈ up R i D) ∧ ∀ y ∈ up R i D, b y = y := by
  obtain ⟨d, h𝒜, hT, -⟩ := exists_placeData P L top ne
  have t : ∀ y, y ∈ up R i (⊤ : Submodule ℂ σ.Y) := fun y => top ▸ trivial
  have := Submodule.finiteDimensional_of_le le
  let δ : Module.End ℂ σ.Y := ext D 1
  have δ1 : ∀ y ∈ D, δ y = y := fun y hy => ext_val (1 : Module.End ℂ D) ⟨y, hy⟩
  have δ2 : ∀ y, δ y ∈ D := fun y => ext_mem _ y
  have sδ : PreservesSubmodule (fx σ Jv) δ := fun y _ => le (δ2 y)
  have one : Λ 1 = 1 := LinearMap.ext fun y => L.one y (t y)
  have tw := L.tw hk hκ hθ κκ
  have kk1 : κ * κ = 1 := LinearMap.ext κκ
  refine ⟨d, Λ κ, Λ δ, h𝒜 ▸ ⟨κ, sκ, rfl⟩, h𝒜 ▸ ⟨δ, sδ, rfl⟩, ?_, ?_, ?_, fun y => ?_, fun y hy => ?_⟩
  · rw [← L.mul, kk1, one]
  · rw [← L.mul]
    have := hT _ (sκ.mul sδ)
    rwa [trOn_idem le (fun y _ => δ2 y) δ1 sD] at this
  · intro x hx
    rw [h𝒜] at hx
    obtain ⟨A, a, rfl⟩ := hx
    refine LinearMap.ext fun y => ?_
    have e1 : κ * (κ * A) * κ = A * κ := by rw [← mul_assoc, kk1, one_mul]
    have e2 : κ * κ * κ = κ := by rw [kk1, one_mul]
    have h1 := tw (κ * A) y (t y)
    have h2 := tw κ (Λ A y) (t _)
    have h3 := tw κ y (t y)
    rw [e1, L.mul] at h1
    rw [e2] at h3
    simp only [Module.End.mul_apply, L.mul] at h1 ⊢
    rw [h1, h3]
  · exact L.maps (D := ⊤) (fun u _ => δ2 u) y (t y)
  · exact (L.congr (B := 1) (fun u hu => δ1 u hu) y hy).trans (L.one y (up_mono le_top hy))
end tw
theorem gen_tw {ρ : Rp G} {J : Subgroup G} (hJ : Fin' J) (θ : G →* G) (hθ : ∀ g, θ (θ g) = g) (θJ : ∀ g ∈ J, θ g ∈ J)
    {k : Module.End ℂ ρ.Y} (hk : ∀ g y, k (ρ.π g y) = ρ.π (θ g) (k y)) {Λ : Set G} {χ : G → ℂ}
    (hΛ : ∀ x ∈ Λ, θ x ∈ Λ ∧ χ (θ x) = χ x) : PreservesSubmodule (gen ρ J Λ id χ) k := fun y hy => by
  obtain ⟨s, t⟩ := hkL_twist_automorphism hJ θ hθ θJ hk
  rw [mem_gen hJ] at hy ⊢
  refine ⟨s y hy.1, fun x hx => ?_⟩
  obtain ⟨m, e⟩ := hy.2 _ (hΛ x hx).1
  refine ⟨m, ?_⟩
  have := pow_map k (V := fx ρ J) (A := hkL ρ J (θ x)) (A' := hkL ρ J x) (hkL_stable_fx hJ _)
    (fun y hy => by rw [t _ y hy, hθ]) (χ x) m y hy.1
  simp only [id] at e ⊢
  rw [← this, ← (hΛ x hx).2, e, map_zero]
theorem gen_iso' {ρ : Rp G} {i : Γ →* G} {p : G →* Γ} {J : Subgroup G} {Jv : Subgroup Γ} {X : Type} {Λs : Set X} {s : X → Γ}
    {χ : X → ℂ} (P : IsLocalProductDecomposition J Jv i p) (sur : Function.Surjective i) (hv : Fin' Jv) {y : ρ.Y}
    (hy : y ∈ gen ρ J Λs (fun x => i (s x)) χ) : y ∈ gen (rs ρ i) Jv Λs s χ := by
  have hJ := FixedVectorTrace₂.fin_of P sur hv
  rw [mem_gen hJ] at hy
  rw [mem_gen hv]
  exact ⟨P.mem_fx_comp_local ρ hy.1, fun x hx => (nil_loc ρ hJ P hv hy.1).1 (hy.2 x hx)⟩
theorem sq_norm {σ : Rp Γ} (hσ : IsSchurIrreducible σ) {θ : Γ → Γ} (hθ : ∀ g, θ (θ g) = g) (e : σ.Y ≃ₗ[ℂ] σ.Y)
    (he : ∀ g y, e (σ.π g y) = σ.π (θ g) (e y)) :
    ∃ κ : Module.End ℂ σ.Y, (∀ y, κ (κ y) = y) ∧ ∀ g y, κ (σ.π g y) = σ.π (θ g) (κ y) := by
  obtain ⟨c, hc⟩ := hσ.2 (e.toLinearMap * e.toLinearMap) (fun g y => by simp [he, hθ])
  have := hσ.1.1
  obtain ⟨y₀, y0⟩ := exists_ne (0 : σ.Y)
  have c0 : c ≠ 0 := fun h => y0 (by
    have := hc y₀
    simpa [h] using this)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self c
  have s0 : s ≠ 0 := fun h => c0 (by rw [hs, h, mul_zero])
  refine ⟨s⁻¹ • e.toLinearMap, fun y => ?_, fun g y => ?_⟩
  · have := hc y
    simp only [Module.End.mul_apply, LinearEquiv.coe_coe] at this
    simp only [LinearMap.smul_apply, LinearEquiv.coe_coe, map_smul, this, smul_smul, hs]
    rw [show s⁻¹ * (s⁻¹ * (s * s)) = 1 by field_simp, one_smul]
  · simp [he]
theorem proj_prod {Y P : Type} [AddCommGroup Y] [Module ℂ Y] (F : Submodule ℂ Y) (U : P → Submodule ℂ Y)
    (b : P → Module.End ℂ Y) (B : List P) (nd : B.Nodup) (h1 : ∀ p ∈ B, PreservesSubmodule F (b p)) (h2 : ∀ p ∈ B, ∀ y, b p y ∈ U p)
    (h3 : ∀ p ∈ B, ∀ y ∈ U p, b p y = y) (h4 : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → PreservesSubmodule (U q) (b p)) :
    (∀ y ∈ F, (B.map b).prod y ∈ F ∧ ∀ p ∈ B, (B.map b).prod y ∈ U p) ∧
      ∀ y, (∀ p ∈ B, y ∈ U p) → (B.map b).prod y = y := by
  induction B with
  | nil => exact ⟨fun y hy => ⟨by simpa using hy, by simp⟩, fun y _ => by simp⟩
  | cons p B ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    have m : ∀ {q}, q ∈ B → q ∈ p :: B := List.mem_cons_of_mem _
    obtain ⟨i1, i2⟩ := ih n2 (fun q hq => h1 q (m hq)) (fun q hq => h2 q (m hq)) (fun q hq => h3 q (m hq))
      fun q hq r hr => h4 q (m hq) r (m hr)
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    refine ⟨fun y hy => ⟨h1 p List.mem_cons_self _ (i1 y hy).1, fun q hq => ?_⟩, fun y hy => ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq'
      · exact h2 q hq _
      · exact h4 p List.mem_cons_self q hq (fun e => n1 (e ▸ hq')) _ ((i1 y hy).2 q hq')
    · rw [i2 y fun q hq => hy q (m hq), h3 p List.mem_cons_self y (hy p List.mem_cons_self)]
section tr
variable {P : Type} {R : Rp G} {J : Subgroup G} {e : P → G → G} (d : ∀ p, ProjectorPlaceData R J (e p))
  (ec : ∀ p q, p ≠ q → ∀ g g', Commute (e p g) (e q g'))
include ec in
theorem tr_U [FiniteDimensional ℂ (fx R J)] (hR : SymplecticTransfer.Irred R.π) (dec : ∀ g, ∃ S : Finset P, ∀ l : List P, l.Nodup →
    (∀ p ∈ S, p ∈ l) → ∃ j ∈ J, g = (l.map fun p => e p g).prod * j) (ne : fx R J ≠ ⊥) {k : Module.End ℂ R.Y}
    (sk : PreservesSubmodule (fx R J) k) (kk : k * k = 1) (u : P) (A B : List P) (nd : (u :: (A ++ B)).Nodup) (c : P → P)
    (κ b : P → Module.End ℂ R.Y) (τ : P → ℂ)
    (h1 : ∀ p ∈ u :: (A ++ B), κ p ∈ (d p).𝒜 ∧ b p ∈ (d p).𝒜 ∧ κ p * κ p = 1 ∧ (d p).T (κ p * b p) (τ p))
    (h2 : ∀ p ∈ u :: (A ++ B), (c p = p ∧ ∀ x ∈ (d p).𝒜, Commute (k * κ p) x) ∨
      (κ p = 1 ∧ c p ∉ u :: (A ++ B) ∧ (d (c p)).ε = k * (d p).ε * k ∧ ∀ x ∈ (d p).𝒜, k * x * k ∈ (d (c p)).𝒜))
    (ho : ∀ p, p ∈ u :: (A ++ B) ∨ (∃ w ∈ u :: (A ++ B), p = c w) ∨ ∀ y ∈ fx R J, (d p).ε y = y)
    (hA : ∀ p ∈ A, b p = 1) {U : Submodule ℂ R.Y} (hU : U ≤ fx R J) (hP : ∀ y ∈ fx R J, (B.map b).prod y ∈ U)
    (hP' : ∀ y ∈ U, (B.map b).prod y = y) (sU : PreservesSubmodule U (k * b u)) :
    ‖trOn U (k * b u)‖ = ‖τ u‖ * ‖(A.map τ).prod‖ * ‖(B.map τ).prod‖ := by
  have t := tr_H d ec hR dec ne sk kk _ nd c κ b τ h1 h2 ho
  have e1 : (A.map b).prod = 1 := List.prod_eq_one fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact hA p hp
  have e2 : ((u :: (A ++ B)).map b).prod = b u * (B.map b).prod := by
    simp [List.map_append, List.prod_append, e1]
  rw [e2, ← mul_assoc, trOn_idem hU hP hP' sU] at t
  rw [t]; simp [List.map_append, List.prod_append, mul_assoc]
end tr
end UnitaryBaseChange.TwistedHeckeTrace
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.TwistedHeckeTrace
open AdelicMatching InertHeckeOperators UnitaryDescentAscent FixedVectorTrace₂
def θM (R : Type) [Group R] [StarMul R] : R →* R := MonoidHom.mk' (fun x => (star x)⁻¹) fun a b => by simp
theorem θθ {R : Type} [Group R] [StarMul R] (x : R) : θM R (θM R x) = x := by simp [θM, star_inv]
theorem eta_of {Y : Type} [AddCommGroup Y] [Module ℂ Y] {V : Submodule ℂ Y} {κ : Module.End ℂ Y} (h : Module.finrank ℂ V = 1)
    (s : PreservesSubmodule V κ) (kk : ∀ y, κ (κ y) = y) : ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ y ∈ V, κ y = η • y := by
  obtain ⟨y0, y00, hy⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨η, hη⟩ := hy ⟨κ y0, s _ y0.2⟩
  have e1 : κ y0.1 = η • y0.1 := (congrArg Subtype.val hη).symm
  have n0 : y0.1 ≠ 0 := fun e => y00 (Subtype.ext e)
  have h2 : η * η = 1 := by
    have := kk y0.1
    rw [e1, map_smul, e1, smul_smul] at this
    exact smul_left_injective ℂ n0 (by simpa using this)
  refine ⟨η, ?_, fun y hy' => ?_⟩
  · have := congrArg norm h2
    rw [norm_mul, norm_one] at this
    exact (mul_self_eq_one_iff.1 this).resolve_right (by linarith [norm_nonneg η])
  · obtain ⟨c, hc⟩ := hy ⟨y, hy'⟩
    obtain rfl : c • y0.1 = y := congrArg Subtype.val hc
    rw [map_smul, e1, smul_comm]
theorem exists_plc_of_bijective {G Γ : Type} [Group G] [Group Γ] {i : Γ →* G} (bij : Function.Bijective i) (J : Subgroup G) :
    ∃ q : G →* Γ, IsLocalProductDecomposition J (J.comap i) i q := by
  let e := MulEquiv.ofBijective i bij
  have iq : ∀ g, i (e.symm g) = g := e.apply_symm_apply
  exact ⟨e.symm.toMonoidHom, ⟨e.symm_apply_apply, fun s c hc => by
    have : c = 1 := by rw [← iq c]; simpa using congrArg i hc
    rw [this]; exact Commute.one_right _, fun s hs => hs, fun g hg => by
    show i (e.symm g) ∈ J
    rwa [iq]⟩⟩
section occ
variable {H G1 : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1] {j1 : G1 →* H} {p : H →* G1} {M : Rp H}
  {N : Submodule ℂ M.Y} {ρ : Rp G1}
theorem admissible_of_occurs (hs : LocA.Spl j1 p) (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N) (h : LocA.OccursAlong j1 M N ρ) : SymplecticTransfer.Admis ρ.π := by
  obtain ⟨⟨ρ₀, o, ad⟩, u⟩ := LocA.occ M N hN hs hM
  exact LocalHarmonicAnalysis.RestrictedProductFlath.admissible_of_rIso (u ρ ρ₀ h o) ad
end occ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
abbrev eW (w : Pl E) (x : FiniteAdelicUnits₃ E 𝔅) : FiniteAdelicUnits₃ E 𝔅 := Z.inc w (prW w x)
theorem commute_eW_of_ne {w w' : Pl E} (h : w ≠ w') (g g' : FiniteAdelicUnits₃ E 𝔅) : Commute (eW Z w g) (eW Z w' g') := Z.ext _ _ fun u => by
  by_cases e : u = w
  · subst e; simp [Z.inc_ne _ _ _ h, Z.inc_self]
  · simp [Z.inc_ne _ _ _ e]
theorem prW_list_prod_eW (g : FiniteAdelicUnits₃ E 𝔅) (l : List (Pl E)) (nd : l.Nodup) (w : Pl E) :
    prW w (l.map fun p => eW Z p g).prod = if w ∈ l then prW w g else 1 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    rw [List.map_cons, List.prod_cons, map_mul, ih n2]
    by_cases e : w = p
    · subst e; simp [Z.inc_self, n1]
    · simp [Z.inc_ne _ _ _ e, e]
theorem exists_eq_list_prod_eW_mul (L : FrameLevel₂ Z) (g : FiniteAdelicUnits₃ E 𝔅) : ∃ S : Finset (Pl E), ∀ l : List (Pl E), l.Nodup → (∀ p ∈ S, p ∈ l) →
    ∃ j ∈ L.J, g = (l.map fun p => eW Z p g).prod * j := by
  have f : {w : Pl E | prW w g ∉ L.Jw w}.Finite := by
    have : ∀ᶠ w in cofinite, prW w g ∈ L.Jw w := by
      filter_upwards [Z.ae g, L.ae] with w h1 h2
      rwa [h2]
    exact this
  refine ⟨f.toFinset, fun l nd h => ⟨_, ?_, (mul_inv_cancel_left _ g).symm⟩⟩
  refine (mem_J Z).2 fun w => ?_
  rw [map_mul, map_inv, prW_list_prod_eW Z g l nd]
  by_cases e : w ∈ l
  · simp [e, one_mem]
  · simp only [e, if_false, inv_one, one_mul]
    by_contra c
    exact e (h w (f.mem_toFinset.2 c))
theorem star_inv_placeComponent_star_inv (w : Pl E) (g : FiniteAdelicUnits₃ E 𝔅) : (star (eW Z w (star g)⁻¹))⁻¹ = eW Z (cP w) g := Z.ext _ _ fun u => by
  by_cases e : u = cP w
  · subst e
    have := Z.star_loc w (eW Z w (star g)⁻¹) (star g)⁻¹ (Z.inc_self w _)
    rw [map_inv, this]; simp [Z.inc_self]
  · rw [map_inv, LocB.star_inc Z w _ u e]; simp [Z.inc_ne _ _ _ e]
theorem J_θ (L : FrameLevel₂ Z) {g : FiniteAdelicUnits₃ E 𝔅} (h : g ∈ L.J) : (star g)⁻¹ ∈ L.J := inv_mem ((mem_J Z).2 fun u => by
  have := L.st (cP u) g ((mem_J Z).1 h _)
  rwa [cPP] at this)
theorem finite_doubleCosets_localLevel (L : FrameLevel₂ Z) (w : Pl E) : Fin' (L.Jw w) := fun t => doubleCoset_cosets_finite (L.op w).1
  ((Z.K_cpt w).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (L.op w).1) (L.op w).2) t
variable {L : FrameLevel₂ Z} {R : Rp (FiniteAdelicUnits₃ E 𝔅)}
theorem place_w (hM : IsSmoothAdmissibleUnitarisable R) (hI : IsIrreducibleSubrepresentation R ⊤) (ne : fx R L.J ≠ ⊥) (w : Pl E) {ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ} (h : IsUnitsLocalComponent R ⊤ w ρ) :
    ∃ Λ, Lift ρ R (Z.inc w) Λ ∧ up R (Z.inc w) (⊤ : Submodule ℂ ρ.Y) = ⊤ ∧ FiniteDimensional ℂ (fx ρ (L.Jw w)) ∧
      fx ρ (L.Jw w) ≠ ⊥ := by
  have o := (LocB.localComponent_units_iff_occurs Z R ⊤ w ρ).1 h
  have s := LocB.localSplitting_finiteAdelicUnits (𝔅 := 𝔅) Z w
  have sch := sch_of_occ s hM hI o
  have P := placeFactor_localAlgebra L w
  obtain ⟨Λ, Lf⟩ := lift (M := R) (i := Z.inc w) sch
  have le := le_isotypic_top_of_occurs P hI o
  exact ⟨Λ, Lf, eq_top_iff.2 le, finiteDimensional_fx_of_admissible (admissible_of_occurs s hM hI o) (L.op w).1, fx_ne_bot_of_inf_fx_ne_bot P sch le (by simpa using ne)⟩
end UnitaryBaseChange.TwistedHeckeTrace
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.TwistedHeckeTrace
open AdelicMatching InertHeckeOperators UnitaryDescentAscent FixedVectorTrace₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
variable {v : V E} (hv : ¬ Split v)
instance isTopologicalGroup_localUnits : IsTopologicalGroup (LocalInvolutionMatrixUnits n v) := inferInstanceAs (IsTopologicalGroup (GL (OddUnitaryIndex n) (SemilocalCompletion v)))
theorem toLocalGL_eq_eval (s : LocalInvolutionMatrixUnits n v) : toH (chosenPlaceAbove₂ v) s = ev' (chosenPlaceAbove₂ v) s := Units.ext rfl
theorem continuous_toLocalGL : Continuous (toH (n := n) (chosenPlaceAbove₂ v)) := by
  have : (toH (n := n) (chosenPlaceAbove₂ v) : LocalInvolutionMatrixUnits n v → _) = ev' (chosenPlaceAbove₂ v) := funext toLocalGL_eq_eval
  rw [this]; exact LocC.ev'_cont _
theorem inertInclusion_inertProjection (x : FiniteAdelicUnits₃ E 𝔅) : iH Z hv (Z.prI hv x) = eW Z (chosenPlaceAbove₂ v).1 x :=
  ext_at Z hv (by
    rw [prI_iH_eq_self]
    exact pr_eq_of_prW_eq Z _ fun w hw => by rw [inert_eq hv hw (chosenPlaceAbove₂ v).2]; exact (Z.inc_self _ _).symm) fun u hu => by
    have hne : u ≠ (chosenPlaceAbove₂ v).1 := fun e => hu (e ▸ (chosenPlaceAbove₂ v).2)
    rw [prW_iH_eq_one Z hv _ hu, eW, Z.inc_ne _ _ _ hne]
theorem gl_iH (s : LocalInvolutionMatrixUnits n v) : Z.gl (Z.nS hv _ (chosenPlaceAbove₂ v).2) (prW (chosenPlaceAbove₂ v).1 (iH Z hv s)) = toH (chosenPlaceAbove₂ v) s := by
  rw [gl_prW_eq_ev_pr Z (Z.nS hv) (chosenPlaceAbove₂ v)]
  exact (congrArg _ (prI_iH_eq_self Z hv s)).trans (toLocalGL_eq_eval s).symm
theorem splitting_inertInclusion_inertProjection (L : FrameLevel₂ Z) : LocA.Spl (iH Z hv) (Z.prI hv) where
  c1 := LocC.iH_cont Z hv
  cp := LocC.continuous_localProjection₂ Z _
  pj := prI_iH_eq_self Z hv
  comm a b hb := ((placeFactor_units hv L).comm a b hb).eq
  lg := Sf.locallyProfinite_finAdelicUnits
include Z hv in
theorem θ_cont : Continuous (θM (LocalInvolutionMatrixUnits n v)) := by
  have : (θM (LocalInvolutionMatrixUnits n v) : LocalInvolutionMatrixUnits n v → LocalInvolutionMatrixUnits n v) = fun s => Z.prI hv (star (iH Z hv s))⁻¹ := funext fun s => by
    rw [map_inv, prI_map_star, prI_iH_eq_self]; rfl
  rw [this]
  exact (LocC.continuous_localProjection₂ Z _).comp ((LocB.continuous_star_finiteAdelicUnits.comp (LocC.iH_cont Z hv)).inv)
variable {L : FrameLevel₂ Z} {R : Rp (FiniteAdelicUnits₃ E 𝔅)}
theorem place_T (bij : Function.Bijective (toH (n := n) (chosenPlaceAbove₂ v))) (hIw : IwH n v = (AutomorphicRepresentationsGL.Iw _ _).comap (toH (chosenPlaceAbove₂ v)))
    (hKH : IntegralLevelSubgroup n v = (SymplecticTransfer.IntegralGLSubgroup _ _).comap (toH (chosenPlaceAbove₂ v))) (hfin : Fin' (IwH n v)) (hop : IsOpen (IwH n v : Set (LocalInvolutionMatrixUnits n v)))
    (stI : ∀ j ∈ IwH n v, star j ∈ IwH n v) (stK : ∀ j ∈ IntegralLevelSubgroup n v, star j ∈ IntegralLevelSubgroup n v) (jv : L.Jv v = IwH n v)
    (hR : IsSmoothAdmissibleUnitarisable R) (hI : IsIrreducibleSubrepresentation R ⊤) (ne : fx R L.J ≠ ⊥) {k : Module.End ℂ R.Y}
    (hk : ∀ x y, k (R.π x y) = R.π (star x)⁻¹ (k y)) (kk : ∀ y, k (k y) = y) {π : Rp (GLv (Fin (2 * n + 1)) (chosenPlaceAbove₂ v).1)}
    (good : π.Good) (f1 : Module.finrank ℂ (fx π (SymplecticTransfer.IntegralGLSubgroup _ _)) = 1) {ρ : Rp (LocalisedAlgebra 𝔅 (chosenPlaceAbove₂ v).1)ˣ}
    (hρ : IsUnitsLocalComponent R ⊤ (chosenPlaceAbove₂ v).1 ρ) (iso : AutomorphicRepresentationsGL.IsIsomorphicRep ρ (Z.pull (Z.nS hv _ (chosenPlaceAbove₂ v).2) π)) {χ : LocalInvolutionMatrixUnits n v → ℂ} {m : ℕ}
    (hχ : ∀ t ∈ ΛI n v, (star t)⁻¹ ∈ ΛI n v ∧ χ (star t)⁻¹ = χ t)
    (K2 : ∀ (k : Module.End ℂ π.Y) (η : ℂ), (∀ x : LocalInvolutionMatrixUnits n v, k * π.π (toH (chosenPlaceAbove₂ v) x) = π.π (toH (chosenPlaceAbove₂ v) (star x)⁻¹) * k) →
      (∀ y ∈ fx π (SymplecticTransfer.IntegralGLSubgroup _ _), k y = η • y) → trOn (gen π (AutomorphicRepresentationsGL.Iw _ _) (ΛI n v) (toH (chosenPlaceAbove₂ v)) χ) k = η * m) :
    ∃ d : ProjectorPlaceData R L.J (eW Z (chosenPlaceAbove₂ v).1), ∃ κ' b, ∃ τ : ℂ, κ' ∈ d.𝒜 ∧ b ∈ d.𝒜 ∧ κ' * κ' = 1 ∧ d.T (κ' * b) τ ∧
      (∀ x ∈ d.𝒜, Commute (k * κ') x) ∧ ‖τ‖ = m ∧ (∀ y, b y ∈ restrictedGenHeckeEigenspace R (iH Z hv) (IwH n v) (ΛI n v) id χ) ∧
      ∀ y ∈ restrictedGenHeckeEigenspace R (iH Z hv) (IwH n v) (ΛI n v) id χ, b y = y := by
  have P := placeFactor_units hv L
  rw [jv] at P
  let σ : Rp (LocalInvolutionMatrixUnits n v) := rs π (toH (chosenPlaceAbove₂ v))
  let θ := θM (LocalInvolutionMatrixUnits n v)
  have hσs : SymplecticTransfer.Smooth σ.π := fun ξ => (good.1 ξ).preimage continuous_toLocalGL
  have hσi : SymplecticTransfer.Irred σ.π := ⟨good.2.1, fun W hW => good.2.2 W fun g ξ hξ => by
    obtain ⟨s, rfl⟩ := bij.2 g; exact hW s ξ hξ⟩
  have occ1 : LocA.OccursAlong (iH Z hv) R ⊤ σ := by
    obtain ⟨-, -, j0, j00, -, jh⟩ := (LocB.localComponent_units_iff_occurs Z R ⊤ _ ρ).1 hρ
    obtain ⟨e, he⟩ := iso
    refine ⟨hσs, hσi, j0 ∘ₗ e.symm.toLinearMap, fun c => j00 (LinearMap.ext fun y => ?_), fun _ => trivial, fun a y => ?_⟩
    · simpa using LinearMap.congr_fun c (e y)
    · have h1 := he (prW (chosenPlaceAbove₂ v).1 (iH Z hv a)) (e.symm y)
      have h2 : Z.inc (chosenPlaceAbove₂ v).1 (prW (chosenPlaceAbove₂ v).1 (iH Z hv a)) = iH Z hv a :=
        (inertInclusion_inertProjection Z hv (iH Z hv a)).symm.trans (by rw [prI_iH_eq_self])
      simp only [LinearEquiv.apply_symm_apply] at h1
      have h3 : e.symm (σ.π a y) = ρ.π (prW (chosenPlaceAbove₂ v).1 (iH Z hv a)) (e.symm y) := by
        rw [LinearEquiv.symm_apply_eq, h1]
        show _ = π.π (Z.gl _ _) y
        rw [gl_iH]; rfl
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [h3, jh, h2]
  have sp := splitting_inertInclusion_inertProjection Z hv L
  have sch := sch_of_occ sp hR hI occ1
  have occ2 : LocA.OccursAlong (iH Z hv) R ⊤ (rs σ θ) := by
    obtain ⟨-, -, j1, j10, -, j1h⟩ := occ1
    refine ⟨fun ξ => (hσs ξ).preimage (θ_cont Z hv), ((schur_restrict_iff_of_surjective fun g => ⟨θ g, θθ g⟩).2 sch).1, k ∘ₗ j1,
      fun c => j10 (LinearMap.ext fun y => ?_), fun _ => trivial, fun a y => ?_⟩
    · have := congrArg k (LinearMap.congr_fun c y)
      simpa [kk] using this
    · have e : (star (iH Z hv (θ a)))⁻¹ = iH Z hv a := by
        rw [star_iH, ← map_inv]; exact congrArg _ (θθ a)
      show k (j1 (σ.π (θ a) y)) = _
      rw [j1h, hk, e]; rfl
  obtain ⟨ε, hε⟩ := (LocA.occ R ⊤ hI sp hR).2 σ (rs σ θ) occ1 occ2
  obtain ⟨κ, κκ, hκ⟩ := sq_norm sch (θ := θ) θθ ε hε
  have hκ' : ∀ g y, κ (σ.π (θ g) y) = σ.π g (κ y) := fun g y => by rw [hκ, θθ]
  have θI : ∀ g ∈ IwH n v, θ g ∈ IwH n v := fun g hg => inv_mem (stI g hg)
  have sκ : PreservesSubmodule (fx σ (IwH n v)) κ := (hkL_twist_automorphism hfin θ θθ θI hκ).1
  have sD : PreservesSubmodule (gen σ (IwH n v) (ΛI n v) id χ) κ := gen_tw hfin θ θθ θI hκ fun x hx => hχ x hx
  have le : gen σ (IwH n v) (ΛI n v) id χ ≤ fx σ (IwH n v) := gen_le hfin
  have up1 := le_isotypic_top_of_occurs P hI occ1
  have top : up R (iH Z hv) (⊤ : Submodule ℂ σ.Y) = ⊤ := eq_top_iff.2 up1
  have t : ∀ y, y ∈ up R (iH Z hv) (⊤ : Submodule ℂ σ.Y) := fun y => top ▸ trivial
  obtain ⟨Λ, Lf⟩ := lift (M := R) (i := iH Z hv) sch
  have : FiniteDimensional ℂ (fx σ (IwH n v)) := finiteDimensional_fx_of_admissible (admissible_of_occurs sp hR hI occ1) hop
  have tw := tw_place P Lf top (fx_ne_bot_of_inf_fx_ne_bot P sch up1 (by simpa using ne)) (θ := θ) θθ (k := k) (fun g y => by
    rw [hk, star_iH, ← map_inv]; rfl) hκ' κκ sκ le sD
  have E1 : (fun g => iH Z hv (Z.prI hv g)) = eW Z (chosenPlaceAbove₂ v).1 := funext (inertInclusion_inertProjection Z hv)
  rw [E1] at tw
  obtain ⟨d, κ', b, a1, a2, a3, a4, a5, a6, a7⟩ := tw
  refine ⟨d, κ', b, _, a1, a2, a3, a4, a5, ?_, fun y => (Lf.gen hfin (t _)).1 (a6 y), fun y hy => a7 y ((Lf.gen hfin (t y)).2 hy)⟩
  obtain ⟨q, Pq⟩ := exists_plc_of_bijective bij (AutomorphicRepresentationsGL.Iw (chosenPlaceAbove₂ v).1 (2 * n + 1))
  rw [← hIw] at Pq
  have eq : gen π (AutomorphicRepresentationsGL.Iw (chosenPlaceAbove₂ v).1 (2 * n + 1)) (ΛI n v) (toH (chosenPlaceAbove₂ v)) χ = gen σ (IwH n v) (ΛI n v) id χ :=
    le_antisymm (fun y hy => gen_iso' (s := id) Pq bij.2 hfin hy) fun y hy => gen_iso Pq bij.2 hfin hy
  have sK : PreservesSubmodule (fx π (SymplecticTransfer.IntegralGLSubgroup (chosenPlaceAbove₂ v).1 (Fin (2 * n + 1)))) κ := fun y hy => mem_fx_iff₂.2 fun g hg => by
    obtain ⟨s, rfl⟩ := bij.2 g
    have hs : s ∈ IntegralLevelSubgroup n v := by rw [hKH]; exact hg
    have h1 := hκ' s y
    have h2 : toH (chosenPlaceAbove₂ v) (θ s) ∈ SymplecticTransfer.IntegralGLSubgroup (chosenPlaceAbove₂ v).1 (Fin (2 * n + 1)) := by
      have : θ s ∈ IntegralLevelSubgroup n v := inv_mem (stK s hs)
      rw [hKH] at this; exact this
    have h3 : σ.π (θ s) y = y := mem_fx_iff₂.1 hy _ h2
    rw [h3] at h1
    exact h1.symm
  obtain ⟨η, n1, hη⟩ := eta_of f1 sK κκ
  have := K2 κ η (fun x => LinearMap.ext fun y => hκ x y) hη
  rw [eq] at this
  rw [this, norm_mul, n1, one_mul, Complex.norm_natCast]
end UnitaryBaseChange.TwistedHeckeTrace
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.TwistedHeckeTrace
open AdelicMatching InertHeckeOperators UnitaryDescentAscent FixedVectorTrace₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
abbrev pv (v : NonsplitPlace E) : Pl E := (chosenPlaceAbove₂ v.1).1
theorem placeAboveMap_injective : Function.Injective (pv (E := E)) := fun a b e =>
  Subtype.ext ((orb_eq a.2 (chosenPlaceAbove₂ a.1).2).symm.trans (by
    show orb (pv a) = _
    rw [e]; exact orb_eq b.2 (chosenPlaceAbove₂ b.1).2))
theorem cP_pv_eq (v : NonsplitPlace E) : cP (pv v) = pv v := conjPlace_eq_of_inert v.2 (chosenPlaceAbove₂ v.1).2
variable {R : Rp (FiniteAdelicUnits₃ E 𝔅)} {L : FrameLevel₂ Z} {k : Module.End ℂ R.Y}
theorem base (hM : InertHeckeMultiplicativity) (hL : InertPointwiseMatching) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) {T : Finset (NonsplitPlace E)}
    (hT : ∀ v : NonsplitPlace E, if v ∈ T then L.Jv v.1 = IwH n v.1 else Kind (L.Jv v.1) 1) (z : NonsplitPlace E → Fin n → ℂˣ)
    (hR : IsSmoothAdmissibleUnitarisable R) (hI : IsIrreducibleSubrepresentation R ⊤) (hk : ∀ x y, k (R.π x y) = R.π (star x)⁻¹ (k y)) (kk : ∀ y, k (k y) = y)
    (ne : fx R L.J ≠ ⊥) (u : Pl E) (ρ : ∀ w : Pl E, Rp (LocalisedAlgebra 𝔅 w)ˣ) (hρ : ∀ w, IsUnitsLocalComponent R ⊤ w (ρ w))
    (K2 : ∀ v ∈ T, ∃ π : Rp (GLv (Fin (2 * n + 1)) (chosenPlaceAbove₂ v.1).1), π.Good ∧
      AutomorphicRepresentationsGL.IsIsomorphicRep (ρ (chosenPlaceAbove₂ v.1).1) (Z.pull (Z.nS v.2 _ (chosenPlaceAbove₂ v.1).2) π) ∧ Module.finrank ℂ (fx π (SymplecticTransfer.IntegralGLSubgroup _ _)) = 1 ∧
      ∀ (k : Module.End ℂ π.Y) (η : ℂ), (∀ x : LocalInvolutionMatrixUnits n v.1, k * π.π (toH (chosenPlaceAbove₂ v.1) x) = π.π (toH (chosenPlaceAbove₂ v.1) (star x)⁻¹) * k) →
        (∀ y ∈ fx π (SymplecticTransfer.IntegralGLSubgroup _ _), k y = η • y) →
        trOn (gen π (AutomorphicRepresentationsGL.Iw _ _) (ΛI n v.1) (toH (chosenPlaceAbove₂ v.1)) (chT (uEig (z v)))) k = η * mz (z v))
    (g : (LocalisedAlgebra 𝔅 u)ˣ) (w : Pl E) :
    ∃ d : ProjectorPlaceData R L.J (eW Z w), ∃ κ b : Module.End ℂ R.Y, ∃ τ : ℂ, κ ∈ d.𝒜 ∧ b ∈ d.𝒜 ∧ κ * κ = 1 ∧ d.T (κ * b) τ ∧
      (∀ v ∈ T, w = pv v → (∀ x ∈ d.𝒜, Commute (k * κ) x) ∧ ‖τ‖ = mz (z v) ∧
        (∀ y, b y ∈ restrictedGenHeckeEigenspace R (iH Z v.2) (L.Jv v.1) (ΛI n v.1) id (chT (uEig (z v)))) ∧
        ∀ y ∈ restrictedGenHeckeEigenspace R (iH Z v.2) (L.Jv v.1) (ΛI n v.1) id (chT (uEig (z v))), b y = y) ∧
      ((¬ ∃ v ∈ T, w = pv v) → κ = 1 ∧ (Module.finrank ℂ (fx (ρ w) (L.Jw w)) = 1 → ∀ y ∈ fx R L.J, d.ε y = y) ∧
        (w = u → (∀ y ∈ fx R L.J, b y = hkL R L.J (Z.inc u g) y) ∧
          τ = trOn (fx (ρ u) (L.Jw u)) (hkL (ρ u) (L.Jw u) g)) ∧
        (w ≠ u → b = 1 ∧ τ = Module.finrank ℂ (fx (ρ w) (L.Jw w)))) := by
  by_cases hw : ∃ v ∈ T, w = pv v
  · obtain ⟨v, hv, rfl⟩ := hw
    obtain ⟨π, good, iso, f1, K⟩ := K2 v hv
    obtain ⟨-, bij, hIw, hKH, -, mul⟩ := hM E n v.1 hE v.2 hn
    have jv : L.Jv v.1 = IwH n v.1 := by simpa [hv] using hT v
    obtain ⟨t, ht⟩ := kind_ex hT v.1 v.2
    rw [jv] at ht
    have lm := hL E n v.1 hE v.2 hn _ t ht
    obtain ⟨d, κ, b, τ, a1, a2, a3, a4, a5, a6, a7, a8⟩ := place_T Z v.2 bij hIw hKH (finv hL hE hn v.2 ht).1 lm.1
      lm.2.2.1.1 (hL E n v.1 hE v.2 hn _ 1 (.inl ⟨rfl, rfl⟩)).2.2.1.1 jv hR hI ne hk kk good f1 (hρ _) iso
      (fun t ht => ⟨(mul _ t t ht ht).2.1, torusCharacter_star_inv v.2 hn _ ht⟩) K
    refine ⟨d, κ, b, τ, a1, a2, a3, a4, fun v' hv' e => ?_, fun h => absurd ⟨v, hv, rfl⟩ h⟩
    obtain rfl := placeAboveMap_injective e
    rw [jv]
    exact ⟨a5, a6, a7, a8⟩
  · obtain ⟨Λ, Lf, top, fd, nz⟩ := place_w Z hR hI ne w (hρ w)
    obtain ⟨d, h𝒜, hTd, h1⟩ := exists_placeData (placeFactor_localAlgebra L w) Lf top nz
    have t : ∀ y, y ∈ up R (Z.inc w) (⊤ : Submodule ℂ (ρ w).Y) := fun y => top ▸ trivial
    have one : Λ 1 = 1 := LinearMap.ext fun y => Lf.one y (t y)
    have c1 : (1 : Module.End ℂ R.Y) ∈ d.𝒜 := h𝒜 ▸ ⟨1, PreservesSubmodule.one, one⟩
    have c2 : ∀ A, PreservesSubmodule (fx (ρ w) (L.Jw w)) A → Λ A ∈ d.𝒜 := fun A a => h𝒜 ▸ ⟨A, a, rfl⟩
    have c3 : ∀ A, PreservesSubmodule (fx (ρ w) (L.Jw w)) A → d.T (1 * Λ A) (trOn (fx (ρ w) (L.Jw w)) A) := fun A a => by
      rw [one_mul]; exact hTd A a
    by_cases e : w = u
    · subst e
      have fv := finite_doubleCosets_localLevel Z L w
      have s := hkL_stable_fx (ρ := ρ w) fv g
      refine ⟨d, 1, Λ (hkL (ρ w) (L.Jw w) g), _, c1, c2 _ s, one_mul _, c3 _ s, fun v hv e => absurd ⟨v, hv, e⟩ hw,
        fun _ => ⟨rfl, h1, fun _ => ⟨fun y hy => ?_, rfl⟩, fun h => absurd rfl h⟩⟩
      exact (Lf.hecke_local_eq_extension (placeFactor_localAlgebra L w) (finite_dc_level (L := L)) fv g (t y) hy).symm
    · refine ⟨d, 1, Λ 1, _, c1, c2 _ PreservesSubmodule.one, one_mul _, c3 _ PreservesSubmodule.one, fun v hv e => absurd ⟨v, hv, e⟩ hw,
        fun _ => ⟨rfl, h1, fun h => absurd h e, fun _ => ⟨one, trOn_one⟩⟩⟩
end UnitaryBaseChange.TwistedHeckeTrace
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.TwistedHeckeTrace
open AdelicMatching InertHeckeOperators UnitaryDescentAscent FixedVectorTrace₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
variable {R : Rp (FiniteAdelicUnits₃ E 𝔅)} {L : FrameLevel₂ Z} {k : Module.End ℂ R.Y}
theorem HT_R (hM : InertHeckeMultiplicativity) (hL : InertPointwiseMatching) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) {W : UnitaryTraceComparison.Half E} {T : Finset (NonsplitPlace E)}
    (hT : ∀ v : NonsplitPlace E, if v ∈ T then L.Jv v.1 = IwH n v.1 else Kind (L.Jv v.1) 1) (z : NonsplitPlace E → Fin n → ℂˣ)
    (gi : ∀ y : R.Y, y ∈ gen R L.J (ΛT Z T) id (χT Z T z) ↔ y ∈ fx R L.J ∧
      ∀ v ∈ T, y ∈ restrictedGenHeckeEigenspace R (iH Z v.2) (L.Jv v.1) (ΛI n v.1) id (chT (uEig (z v))))
    (hR : IsSmoothAdmissibleUnitarisable R) (hI : IsIrreducibleSubrepresentation R ⊤) (hk : ∀ x y, k (R.π x y) = R.π (star x)⁻¹ (k y)) (kk : ∀ y, k (k y) = y)
    (ne : fx R L.J ≠ ⊥) (S : Finset (Pl E)) (u : Pl E) (ρ : ∀ w : Pl E, Rp (LocalisedAlgebra 𝔅 w)ˣ) (hρ : ∀ w, IsUnitsLocalComponent R ⊤ w (ρ w))
    (hS : ∀ w ∈ S, w ∈ W.W) (hu : u ∈ W.W) (uS : u ∉ S)
    (r1 : ∀ w, w ∉ insert u S → cP w ∉ insert u S → (∀ v ∈ T, w ∉ v.1.1) → Module.finrank ℂ (fx (ρ w) (L.Jw w)) = 1)
    (K2 : ∀ v ∈ T, ∃ π : Rp (GLv (Fin (2 * n + 1)) (chosenPlaceAbove₂ v.1).1), π.Good ∧
      AutomorphicRepresentationsGL.IsIsomorphicRep (ρ (chosenPlaceAbove₂ v.1).1) (Z.pull (Z.nS v.2 _ (chosenPlaceAbove₂ v.1).2) π) ∧ Module.finrank ℂ (fx π (SymplecticTransfer.IntegralGLSubgroup _ _)) = 1 ∧
      ∀ (k : Module.End ℂ π.Y) (η : ℂ), (∀ x : LocalInvolutionMatrixUnits n v.1, k * π.π (toH (chosenPlaceAbove₂ v.1) x) = π.π (toH (chosenPlaceAbove₂ v.1) (star x)⁻¹) * k) →
        (∀ y ∈ fx π (SymplecticTransfer.IntegralGLSubgroup _ _), k y = η • y) →
        trOn (gen π (AutomorphicRepresentationsGL.Iw _ _) (ΛI n v.1) (toH (chosenPlaceAbove₂ v.1)) (chT (uEig (z v)))) k = η * mz (z v))
    (g : (LocalisedAlgebra 𝔅 u)ˣ) : PreservesSubmodule (gen R L.J (ΛT Z T) id (χT Z T z)) (k * hkL R L.J (Z.inc u g)) ∧
    ‖trOn (gen R L.J (ΛT Z T) id (χT Z T z)) (k * hkL R L.J (Z.inc u g))‖ =
      ‖trOn (fx (ρ u) (L.Jw u)) (hkL (ρ u) (L.Jw u) g)‖ * (∏ w ∈ S, (Module.finrank ℂ (fx (ρ w) (L.Jw w)) : ℝ)) *
      ∏ v ∈ T, (mz (z v) : ℝ) := by
  have hJ : Fin' L.J := finite_dc_level (L := L)
  have hfd : FiniteDimensional ℂ (fx R L.J) := finiteDimensional_fx_of_admissible hR.2.1 (level_isOpen_and_isCompact L).1
  let θ := θM (FiniteAdelicUnits₃ E 𝔅)
  have θ2 : ∀ g, θ (θ g) = g := θθ
  have θJ : ∀ g ∈ L.J, θ g ∈ L.J := fun g hg => J_θ Z L hg
  have hk' : ∀ g y, k (R.π g y) = R.π (θ g) (k y) := hk
  have sk := (hkL_twist_automorphism hJ θ θ2 θJ hk').1
  have kk1 : k * k = 1 := LinearMap.ext kk
  have hRi : SymplecticTransfer.Irred R.π := by
    obtain ⟨y, -, y0⟩ := (Submodule.ne_bot_iff _).1 ne
    exact ⟨nontrivial_of_ne y 0 y0, fun V hV => hI.2.2 V le_top hV⟩
  have ec : ∀ p q : Pl E, p ≠ q → ∀ g g', Commute (eW Z p g) (eW Z q g') := fun p q h => commute_eW_of_ne Z h
  choose d κ b τ a1 a2 a3 a4 aT aN using base hM hL hE hn hT z hR hI hk kk ne u ρ hρ K2 g
  have key : ∀ x : FiniteAdelicUnits₃ E 𝔅, k * R.π x * k = R.π (θ x) := fun x => LinearMap.ext fun y => by
    simp only [Module.End.mul_apply]; rw [hk', kk]
  have tt : ∀ q g, θ (eW Z q (θ g)) = eW Z (cP q) g := fun q g => star_inv_placeComponent_star_inv Z q g
  set I : Finset (Pl E) := insert u S with hIdef
  have hh : ∀ w g, ∃ g', R.π (eW Z w g) = k * R.π (eW Z (cP w) g') * k := fun w g => ⟨θ g, by rw [key, tt, cPP]⟩
  have hh' : ∀ w g, ∃ g', k * R.π (eW Z (cP w) g) * k = R.π (eW Z w g') := fun w g => ⟨θ g, by
    have := tt (cP w) (θ g)
    rw [θ2, cPP] at this
    rw [key, this]⟩
  let d' : ∀ w, ProjectorPlaceData R L.J (eW Z w) := fun w =>
    if h : cP w ∈ I then (d (cP w)).conj sk kk1 (hh w) (hh' w) else d w
  have e1 : ∀ p, cP p ∉ I → d' p = d p := fun p h => dif_neg h
  have key2 : ∀ w q, q = cP w → q ∈ I → (d' w).ε = k * (d q).ε * k ∧ ∀ x ∈ (d q).𝒜, k * x * k ∈ (d' w).𝒜 := by
    rintro w _ rfl hq
    simp only [d', dif_pos hq]
    exact ⟨rfl, fun x hx => ⟨x, hx, rfl⟩⟩
  have IW : ∀ p ∈ I, p ∈ W.W := fun p hp => by
    rcases Finset.mem_insert.1 hp with rfl | h
    exacts [hu, hS p h]
  have nI : ∀ p ∈ I, cP p ∉ I := fun p hp h => W.disj p (IW p hp) (IW _ h)
  have nT : ∀ p ∈ I, ¬ ∃ v ∈ T, p = pv v := fun p hp ⟨v, _, e⟩ => W_spl (IW p hp) (by rw [e]; exact cP_pv_eq v)
  have nT' : ∀ p ∈ I, ¬ ∃ v ∈ T, cP p = pv v := fun p hp ⟨v, hv, e⟩ => nT p hp ⟨v, hv, by rw [← cP_pv_eq v, ← e, cPP]⟩
  have ml : ∀ p, p ∈ u :: (S.toList ++ T.toList.map pv) ↔ p ∈ I ∨ ∃ v ∈ T, p = pv v := fun p => by
    simp only [List.mem_cons, List.mem_append, Finset.mem_toList, List.mem_map, hIdef, Finset.mem_insert, or_assoc]
    exact or_congr_right (or_congr_right (exists_congr fun v => and_congr_right fun _ => eq_comm))
  have nd : (u :: (S.toList ++ T.toList.map pv)).Nodup := by
    refine List.nodup_cons.2 ⟨fun h => ?_, List.Nodup.append S.nodup_toList (T.nodup_toList.map placeAboveMap_injective) ?_⟩
    · rcases List.mem_append.1 h with h | h
      · exact uS (Finset.mem_toList.1 h)
      · obtain ⟨v, hv, e⟩ := List.mem_map.1 h
        exact nT u (Finset.mem_insert_self _ _) ⟨v, Finset.mem_toList.1 hv, e.symm⟩
    · intro p h1 h2
      obtain ⟨v, hv, e⟩ := List.mem_map.1 h2
      exact nT p (Finset.mem_insert_of_mem (Finset.mem_toList.1 h1)) ⟨v, Finset.mem_toList.1 hv, e.symm⟩
  have mI : ∀ p ∈ u :: (S.toList ++ T.toList.map pv), cP p ∉ I := fun p hp => by
    rcases (ml p).1 hp with h | ⟨v, hv, rfl⟩
    · exact nI p h
    · rw [cP_pv_eq]; exact fun h => nT _ h ⟨v, hv, rfl⟩
  have fv : ∀ v : NonsplitPlace E, Fin' (L.Jv v.1) := fun v => (kind_ex hT v.1 v.2).elim fun t h => (finv hL hE hn v.2 h).1
  have gs : ∀ (p : Pl E) (v : NonsplitPlace E), p ≠ pv v → ∀ x ∈ (d' p).𝒜,
      PreservesSubmodule (restrictedGenHeckeEigenspace R (iH Z v.2) (L.Jv v.1) (ΛI n v.1) id (chT (uEig (z v)))) x := by
    intro p v hne x hx y hy
    refine gen_map (ρ := rs R (iH Z v.2)) (ρ' := rs R (iH Z v.2)) (fv v) x (fun a y => ?_) hy
    have c := (d_pi d' ec hne hx (iH Z v.2 a)).eq
    have e : eW Z (pv v) (iH Z v.2 a) = iH Z v.2 a := (inertInclusion_inertProjection Z v.2 (iH Z v.2 a)).symm.trans (by rw [prI_iH_eq_self])
    rw [e] at c
    exact LinearMap.congr_fun c y
  have pp := proj_prod (fx R L.J) (fun v : NonsplitPlace E => restrictedGenHeckeEigenspace R (iH Z v.2) (L.Jv v.1) (ΛI n v.1) id (chT (uEig (z v))))
    (fun v => b (pv v)) T.toList T.nodup_toList (fun v _ => (d _).st _ (a2 _))
    (fun v hv => (aT _ v (Finset.mem_toList.1 hv) rfl).2.2.1) (fun v hv => (aT _ v (Finset.mem_toList.1 hv) rfl).2.2.2)
    (fun v hv v' hv' hne => gs (pv v) v' (fun e => hne (placeAboveMap_injective e)) _ (by
      rw [e1 _ (mI _ ((ml _).2 (.inr ⟨v, Finset.mem_toList.1 hv, rfl⟩)))]; exact a2 _))
  have eB : ((T.toList.map pv).map b).prod = (T.toList.map fun v => b (pv v)).prod := by rw [List.map_map]; rfl
  have sg := sgT hM hE hn hT z
  have sk2 : PreservesSubmodule (gen R L.J (ΛT Z T) id (χT Z T z)) k :=
    gen_tw hJ θ θ2 θJ hk' fun x hx => ⟨sg.1.st x hx, (sg.2 x hx).2.1⟩
  have uI : u ∈ I := Finset.mem_insert_self _ _
  have hbu : b u ∈ (d' u).𝒜 := by rw [e1 u (nI u uI)]; exact a2 u
  have sbu : PreservesSubmodule (gen R L.J (ΛT Z T) id (χT Z T z)) (b u) := fun y hy => (gi _).2 ⟨(d' u).st _ hbu y ((gi y).1 hy).1,
    fun v hv => gs u v (fun e => nT u uI ⟨v, hv, e⟩) _ hbu y (((gi y).1 hy).2 v hv)⟩
  have t := tr_U d' ec hRi (exists_eq_list_prod_eW_mul Z L) ne sk kk1 u S.toList (T.toList.map pv) nd cP κ b τ
    (fun p hp => by rw [e1 p (mI p hp)]; exact ⟨a1 p, a2 p, a3 p, a4 p⟩)
    (fun p hp => by
      rcases (ml p).1 hp with h | ⟨v, hv, rfl⟩
      · refine .inr ⟨(aN p (nT p h)).1, fun c => ?_, ?_, ?_⟩
        · rcases (ml _).1 c with c | c
          exacts [nI p h c, nT' p h c]
        · rw [e1 p (nI p h)]; exact (key2 (cP p) p (cPP p).symm h).1
        · rw [e1 p (nI p h)]; exact (key2 (cP p) p (cPP p).symm h).2
      · refine .inl ⟨cP_pv_eq v, ?_⟩
        rw [e1 _ (mI _ hp)]; exact (aT _ v hv rfl).1)
    (fun p => by
      by_cases c1 : p ∈ I
      · exact .inl ((ml p).2 (.inl c1))
      by_cases c2 : cP p ∈ I
      · exact .inr (.inl ⟨cP p, (ml _).2 (.inl c2), (cPP p).symm⟩)
      by_cases c3 : ∃ v ∈ T, p = pv v
      · exact .inl ((ml p).2 (.inr c3))
      refine .inr (.inr ?_)
      rw [e1 p c2]
      exact (aN p c3).2.1 (r1 p c1 c2 fun v hv hp => c3 ⟨v, hv, inert_eq v.2 hp (chosenPlaceAbove₂ v.1).2⟩))
    (fun p hp => ((aN p (nT p (Finset.mem_insert_of_mem (Finset.mem_toList.1 hp)))).2.2.2
      (fun e => uS (e ▸ Finset.mem_toList.1 hp))).1) (gen_le hJ)
    (fun y hy => by
      rw [eB]; exact (gi _).2 ⟨(pp.1 y hy).1, fun v hv => (pp.1 y hy).2 v (Finset.mem_toList.2 hv)⟩)
    (fun y hy => by rw [eB]; exact pp.2 y fun v hv => ((gi y).1 hy).2 v (Finset.mem_toList.1 hv)) (sk2.mul sbu)
  have au := (aN u (nT u uI)).2.2.1 rfl
  have ec2 : ∀ y ∈ gen R L.J (ΛT Z T) id (χT Z T z), (k * b u) y = (k * hkL R L.J (Z.inc u g)) y := fun y hy => by
    simp only [Module.End.mul_apply]; rw [au.1 y (gen_le hJ hy)]
  refine ⟨fun y hy => ec2 y hy ▸ sk2.mul sbu y hy, ?_⟩
  rw [← trOn_congr ec2, t, au.2]
  congr 1
  · congr 1
    rw [Finset.prod_map_toList, norm_prod]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [((aN w (nT w (Finset.mem_insert_of_mem hw))).2.2.2 fun e => uS (e ▸ hw)).2, Complex.norm_natCast]
  · rw [List.map_map, Finset.prod_map_toList, norm_prod]
    exact Finset.prod_congr rfl fun v hv => (aT _ v hv rfl).2.1
end UnitaryBaseChange.TwistedHeckeTrace
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
open AdelicMatching InertHeckeOperators TwistedHeckeTrace
theorem ht : TwistedTraceOnIrreducible := fun gi hK hS hL hM E _ _ n 𝔅 _ _ _ _ _ A Z W L T z hE hn hT M N k hHM hN hTh kk ne S u ρ hρ hSW hu uS r1 TT g => by
  let R : Rp (FiniteAdelicUnits₃ E 𝔅) := ⟨N, LocA.invariantSubrepresentation₂ M N hN.2.1⟩
  have hJ : Fin' L.J := finite_dc_level (L := L)
  have ad := LocA.sub_adm M N hN hHM
  have hR : IsSmoothAdmissibleUnitarisable R := by
    obtain ⟨ip, i1, i2, i3⟩ := hHM.2.2
    exact ⟨ad.1, ad, (ip.comp N.subtype).compl₂ N.subtype, fun x hx => i1 x.1 (by simpa using hx),
      fun x y => i2 x.1 y.1, fun g x y => i3 g x.1 y.1⟩
  have ir := LocA.sub_irr M N hN
  have hI : IsIrreducibleSubrepresentation R ⊤ := by
    have : Nontrivial R.Y := ir.1
    exact ⟨top_ne_bot, fun _ _ _ => trivial, fun V _ hV => ir.2 V hV⟩
  let kR : Module.End ℂ R.Y := k.restrict fun y hy => (hTh y hy).1
  have hkR : ∀ x y, kR (R.π x y) = R.π (star x)⁻¹ (kR y) := fun x y => Subtype.ext ((hTh y.1 y.2).2 x)
  have kkR : ∀ y, kR (kR y) = y := fun y => Subtype.ext (kk y.1 y.2)
  have ne' : fx R L.J ≠ ⊥ := by
    obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 ne
    exact (Submodule.ne_bot_iff _).2 ⟨⟨y, hy.1⟩, mem_fx_iff₂.2 fun g hg => Subtype.ext (mem_fx_iff₂.1 hy.2 g hg),
      fun e => y0 (congrArg Subtype.val e)⟩
  have hρ' : ∀ w, IsUnitsLocalComponent R ⊤ w (ρ w) := fun w => by
    obtain ⟨s, i, j, j0, jN, jh⟩ := hρ w
    exact ⟨s, i, LinearMap.codRestrict N j jN, fun e => j0 (LinearMap.ext fun y => by
      simpa using congrArg Subtype.val (LinearMap.congr_fun e y)), fun _ => trivial, fun x hx y => Subtype.ext (jh x hx y)⟩
  obtain ⟨h1, h2⟩ := HT_R hM hL hE hn (W := W) hT z (R := R) (k := kR) ((gi hS hL hM E n 𝔅 A Z W L T z hE hn hT).1 R) hR hI hkR kkR ne'
    S u ρ hρ' hSW hu uS r1 (fun v hv => by
      obtain ⟨π, good, ng, iso, hm, ul, f1⟩ := TT v hv
      exact ⟨π, good, iso, f1, (hK E n v.1 hE v.2 hn π good (z v) ng).2 hm ul⟩) g
  have e : (gen R L.J (ΛT Z T) id (χT Z T z)).map N.subtype = N ⊓ gen M L.J (ΛT Z T) id (χT Z T z) := by
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, gen_map hJ N.subtype (fun a y => rfl) hy⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨y, h⟩, gen_inj hJ (ρ := R) (ρ' := M) N.subtype (fun a y => rfl) N.injective_subtype h', rfl⟩
  rw [← e, trOn_map N.subtype (fun y _ h => Subtype.ext h) h1 fun y hy => ?_]
  · exact h2
  · simp only [Module.End.mul_apply]
    rw [← map_hkL_of_intertwines hJ (ρ := R) (ρ' := M) N.subtype _ fun a => rfl]
    rfl
end UnitaryBaseChange.UnitaryDescentAscent
end
end
