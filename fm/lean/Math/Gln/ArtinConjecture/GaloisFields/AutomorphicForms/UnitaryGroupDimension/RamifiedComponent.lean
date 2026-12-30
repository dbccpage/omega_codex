import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupDimension.ProductFormula
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.IntegralForms
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open scoped Classical Matrix
open NumberField
open AutomorphicComparison (Rp)
noncomputable section
namespace ArtinGaloisProofs.UnitaryFormDimension
open DefiniteUnitaryGroup UnitaryBaseChange.UnitaryDescentAscent
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)

section prod
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (AutomorphyLiftingStatement.Pl k)}
  {F : Frame N B C S}

theorem prod_sup (l : List (AutomorphyLiftingStatement.Pl k)) (nd : l.Nodup) (E : AutomorphyLiftingStatement.Pl k → FiniteAdelicUnitaryGroup₄ B C → FiniteAdelicUnitaryGroup₄ B C)
    (hE : ∀ p ∈ l, Sup p (E p)) (disj : ∀ p ∈ l, ∀ q ∈ l, p ≠ q → ∀ u, ¬ (Cov p u ∧ Cov q u))
    (g : FiniteAdelicUnitaryGroup₄ B C) (u : AutomorphyLiftingStatement.Pl k) :
    prG C u ((l.map fun p => E p g).prod) = if ∃ p ∈ l, Cov p u then prG C u g else 1 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp, nd'⟩ := List.nodup_cons.1 nd
    rw [List.map_cons, List.prod_cons, map_mul,
      ih nd' (fun q hq => hE q (List.mem_cons_of_mem _ hq))
        (fun q hq r hr => disj q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr)),
      hE p List.mem_cons_self g u]
    by_cases h : Cov p u
    · have : ¬ ∃ q ∈ l, Cov q u := fun ⟨q, hq, hc⟩ =>
        disj p List.mem_cons_self q (List.mem_cons_of_mem _ hq) (fun e => hp (e ▸ hq)) u ⟨h, hc⟩
      rw [if_pos h, if_neg this, mul_one, if_pos ⟨p, List.mem_cons_self, h⟩]
    · rw [if_neg h, one_mul]
      congr 1
      exact propext ⟨fun ⟨q, hq, hc⟩ => ⟨q, List.mem_cons_of_mem _ hq, hc⟩, fun ⟨q, hq, hc⟩ =>
        (List.mem_cons.1 hq).elim (fun e => (h (e ▸ hc)).elim) fun hq => ⟨q, hq, hc⟩⟩

end prod

theorem matrixRepOnFin_one {G : Type} [Group G] {d : ℕ} (r : G →* WeilDeligneTheory.Mat d ℂ) (x : G) (h : r x = 1) :
    (UnitaryBaseChange.matrixRepOnFin r).π x = 1 := by
  have e : ∀ y : Fin d → ℂ, r x *ᵥ y = y := fun y => by rw [h, Matrix.one_mulVec]
  exact LinearMap.ext fun y => e y

section dat
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {S : Finset (AutomorphyLiftingStatement.Pl k)} {A : UnitaryTraceComparison.Arch (2 * n + 1) (E := k) B}
  {F : Frame (2 * n + 1) B (UnitaryLift.cA k) S} {l : UnitaryBaseChange.HighestWeightDatum A} {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) → l.κ → ℂ)}
  (D : Dat F l.κ π)

def Dat.RamifiedLocalComponent (H : FrameFacts F) {p : AutomorphyLiftingStatement.Pl k} (hp : p ∈ S) (hap : rep D.w₁ p = p) : LocalComponentDatum (RightTranslationRepresentation₃ π D.hinv) (Jof F D.T₁ D.Q) :=
  Ldv H (D.hSs p hp) D.T₁ D.Q (D.ncT hap (D.hSs p hp)) π D.hinv (D.rS p) (D.riS p hp) (D.jS p) (D.jS0 p hp)
    (D.jSπ p) (D.jSh p hp) ((D.hT₁ p).2 (.inr ⟨hp, hap⟩)) (D.hQS p hp)

theorem Dat.rightTranslation_fixed_of_ramified_eq_one (H : FrameFacts F) (irr : UnitaryBaseChange.IsIrreducibleSubrepresentation (RightTranslationRepresentation₃ π D.hinv) ⊤) {p : AutomorphyLiftingStatement.Pl k} (hp : p ∈ S)
    (hap : rep D.w₁ p = p) {x : (LocalAlgebraAt B p)ˣ} (hx : D.rS p x = 1) (f : (RightTranslationRepresentation₃ π D.hinv).Y) :
    (RightTranslationRepresentation₃ π D.hinv).π (io H p (D.hSs p hp) x) f = f := by
  obtain ⟨Λ, Lf⟩ := lift (M := RightTranslationRepresentation₃ π D.hinv) (i := (D.RamifiedLocalComponent H hp hap).i) (D.RamifiedLocalComponent H hp hap).sch
  have t : f ∈ up (RightTranslationRepresentation₃ π D.hinv) (D.RamifiedLocalComponent H hp hap).i (⊤ : Submodule ℂ (D.RamifiedLocalComponent H hp hap).σ.Y) := by
    rw [(D.RamifiedLocalComponent H hp hap).top irr]; trivial
  have := Lf.act x f t
  rw [show (D.RamifiedLocalComponent H hp hap).σ.π x = 1 from matrixRepOnFin_one _ x hx, Lf.one f t] at this
  exact this.symm

theorem Dat.apply_mem_fixed_level_of_mem_homU (H : FrameFacts F) (irr : UnitaryBaseChange.IsIrreducibleSubrepresentation (RightTranslationRepresentation₃ π D.hinv) ⊤) (hSc : ∀ w ∈ S, AutomorphyLiftingStatement.conjPlace k w ∈ S) {d : ℕ}
    (Λ : FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) →* WeilDeligneTheory.Mat d ℂ) (hΛ : ∀ g, (∀ w ∈ S, prG (UnitaryLift.cA k) w g = 1) → Λ g = 1) (m : ℕ)
    (θ : AutomorphicComparison.GLv (Fin (2 * n + 1)) D.w₁ → ℂ) (hJθ : ∀ g ∈ D.Jv₁, g ∈ PrincipalCongruenceSubgroup₆ D.w₁ (2 * n + 1) m ∧ θ g = 1)
    {φ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) → l.κ → ℂ)} (hφ : φ ∈ ArtinGalois.UnitaryFormCount.LevelEquivariantHom F l Λ D.h₁ m θ π)
    (v : Fin d → ℂ) :
    (⟨φ v, hφ.1 v⟩ : (RightTranslationRepresentation₃ π D.hinv).Y) ∈ UnitaryBaseChange.fx (RightTranslationRepresentation₃ π D.hinv) (Jof F D.T₁ D.Q) := by
  refine mem_fx_iff₂.2 fun u hu => Subtype.ext ?_
  obtain ⟨hK, hT⟩ := (mem_Jof H).1 hu
  let Sf : Finset (AutomorphyLiftingStatement.Pl k) := S.filter fun p => rep D.w₁ p = p
  let E : AutomorphyLiftingStatement.Pl k → FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) → FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) := fun p g =>
    if hp : p ∈ S then io H p (D.hSs p hp) (prG (UnitaryLift.cA k) p g) else 1
  have mSf : ∀ p ∈ Sf.toList, p ∈ S ∧ rep D.w₁ p = p := fun p hp => by
    have := Finset.mem_toList.1 hp
    simp only [Sf, Finset.mem_filter] at this
    exact this
  have hE : ∀ p ∈ Sf.toList, Sup p (E p) := fun p hp g w => by
    have := sup_io_prG H p (D.hSs p (mSf p hp).1) g w
    simp only [E, dif_pos (mSf p hp).1]
    exact this
  have disj : ∀ p ∈ Sf.toList, ∀ q ∈ Sf.toList, p ≠ q → ∀ w, ¬ (Cov p w ∧ Cov q w) := fun p hp q hq ne w c =>
    ne ((rep_eq _ (mSf p hp).2 c.1).trans (rep_eq _ (mSf q hq).2 c.2).symm)
  have cov : ∀ w, (∃ p ∈ Sf.toList, Cov p w) ↔ w ∈ S := by
    intro w
    constructor
    · rintro ⟨p, hp, c⟩
      rcases c with rfl | rfl
      · exact (mSf _ hp).1
      · exact hSc _ (mSf _ hp).1
    · intro hw
      have h1 : rep D.w₁ w ∈ S := by
        rcases rep_cov D.w₁ w with e | e
        · rw [← e]; exact hw
        · have h2 : AutomorphyLiftingStatement.conjPlace k w = rep D.w₁ w := (congrArg (AutomorphyLiftingStatement.conjPlace k) e).trans (AutomorphyLiftingStatement.cPl_cPl _)
          rw [← h2]; exact hSc w hw
      have : rep D.w₁ w ∈ Sf := by simp only [Sf, Finset.mem_filter]; exact ⟨h1, rep_rep _ w⟩
      exact ⟨rep D.w₁ w, Finset.mem_toList.2 this, rep_cov _ w⟩
  set a := (Sf.toList.map fun p => E p u).prod with ha
  have ca : ∀ w, prG (UnitaryLift.cA k) w a = if w ∈ S then prG (UnitaryLift.cA k) w u else 1 := fun w => by
    rw [ha, prod_sup _ (Finset.nodup_toList _) E hE disj u w]
    exact if_congr (cov w) rfl rfl
  have cu' : ∀ w, prG (UnitaryLift.cA k) w (a⁻¹ * u) = if w ∈ S then 1 else prG (UnitaryLift.cA k) w u := fun w => by
    rw [map_mul, map_inv, ca]
    split_ifs <;> simp
  have u'K : a⁻¹ * u ∈ F.K := (H.mem_K _).2 fun w => by
    rw [cu']
    split_ifs
    · exact (F.O w).one_mem
    · exact hK w
  have Λu' : Λ (a⁻¹ * u) = 1 := hΛ _ fun w hw => by rw [cu', if_pos hw]
  have iwu : splitPlaceProjection (UnitaryLift.cA k) (F.ψ D.w₁ D.h₁) (a⁻¹ * u) = splitPlaceProjection (UnitaryLift.cA k) (F.ψ D.w₁ D.h₁) u := by
    simp only [splitPlaceProjection, MonoidHom.coe_comp, Function.comp_apply]
    rw [cu', if_neg D.h₁]
  have iwJ : splitPlaceProjection (UnitaryLift.cA k) (F.ψ D.w₁ D.h₁) u ∈ D.Jv₁ := by
    have h := hT D.w₁ D.w1T
    rw [D.hQ₁] at h
    have e : (eψ F D.h₁).symm (prG (UnitaryLift.cA k) D.w₁ u) = splitPlaceProjection (UnitaryLift.cA k) (F.ψ D.w₁ D.h₁) u := by
      ext : 1; simp [eψ, splitPlaceProjection]
    rw [← e]
    exact h
  have step1 : act UnitaryBaseChange.t1 (a⁻¹ * u) (φ v) = φ v := by
    have := hφ.2 (a⁻¹ * u) u'K (by rw [iwu]; exact (hJθ _ iwJ).1) v
    rw [this, iwu, (hJθ _ iwJ).2, one_smul, Λu', Matrix.one_mulVec]
  have step2 : ∀ L : List (AutomorphyLiftingStatement.Pl k), (∀ p ∈ L, p ∈ Sf.toList) → ∀ f : (RightTranslationRepresentation₃ π D.hinv).Y,
      (RightTranslationRepresentation₃ π D.hinv).π ((L.map fun p => E p u).prod) f = f := by
    intro L
    induction L with
    | nil => intro _ f; simp only [List.map_nil, List.prod_nil, map_one]; rfl
    | cons p L ih =>
      intro hL f
      have hp := mSf p (hL p List.mem_cons_self)
      rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply,
        ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) f]
      have hx : D.rS p (prG (UnitaryLift.cA k) p u) = 1 := by
        have := hT p ((D.hT₁ p).2 (.inr hp))
        rw [D.hQS p hp.1] at this
        exact this.2
      simp only [E, dif_pos hp.1]
      exact D.rightTranslation_fixed_of_ramified_eq_one H irr hp.1 hp.2 hx f
  have hu : u = a * (a⁻¹ * u) := (mul_inv_cancel_left a u).symm
  calc act UnitaryBaseChange.t1 u (φ v) = act UnitaryBaseChange.t1 a (act UnitaryBaseChange.t1 (a⁻¹ * u) (φ v)) := by
        conv_lhs => rw [hu]
        rw [map_mul]; rfl
    _ = act UnitaryBaseChange.t1 a (φ v) := by rw [step1]
    _ = φ v := congrArg Subtype.val (step2 _ (fun p hp => hp) ⟨φ v, hφ.1 v⟩)

theorem Dat.ramified_dim_le (H : FrameFacts F) (irr : UnitaryBaseChange.IsIrreducibleSubrepresentation (RightTranslationRepresentation₃ π D.hinv) ⊤) (Nf : ReducedNormProperties (2 * n + 1) k B)
    (c1S : AutomorphyLiftingStatement.conjPlace k D.w₁ ∉ S) {d : ℕ} (Λ : FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) →* WeilDeligneTheory.Mat d ℂ) (m : ℕ)
    (θ : AutomorphicComparison.GLv (Fin (2 * n + 1)) D.w₁ → ℂ) (hθ1 : θ 1 = 1)
    {φ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) → l.κ → ℂ)} (hφ : φ ∈ ArtinGalois.UnitaryFormCount.LevelEquivariantHom F l Λ D.h₁ m θ π)
    {v : Fin d → ℂ} (hv : φ v ≠ 0) {p : AutomorphyLiftingStatement.Pl k} (hp : p ∈ S) (hap : rep D.w₁ p = p) :
    D.dS p ≤ (2 * n + 1) * d := by
  obtain ⟨Λp, Lf⟩ := lift (M := RightTranslationRepresentation₃ π D.hinv) (i := (D.RamifiedLocalComponent H hp hap).i) (D.RamifiedLocalComponent H hp hap).sch
  let φR : (Fin d → ℂ) →ₗ[ℂ] (RightTranslationRepresentation₃ π D.hinv).Y := φ.codRestrict π hφ.1
  have hw₁ : ¬ Cov p D.w₁ := by
    rintro (e | e)
    · exact D.h₁ (e ▸ hp)
    · exact c1S (by rw [e, AutomorphyLiftingStatement.cPl_cPl]; exact hp)
  have key : ∀ x : (LocalAlgebraAt B p)ˣ, x ∈ MaximalOrderUnits₂ F p →
      act UnitaryBaseChange.t1 (io H p (D.hSs p hp) x) (φ v) = φ (Λ (io H p (D.hSs p hp) x) *ᵥ v) := fun x hx => by
    have s := placeInclusion_spec H p (D.hSs p hp)
    have hK : io H p (D.hSs p hp) x ∈ F.K := (s.2.2 x).2 hx
    have hiw : splitPlaceProjection (UnitaryLift.cA k) (F.ψ D.w₁ D.h₁) (io H p (D.hSs p hp) x) = 1 := by
      have := sup_io_prG H p (D.hSs p hp) (io H p (D.hSs p hp) x) D.w₁
      rw [if_neg hw₁] at this
      simp only [s.2.1] at this
      simp only [splitPlaceProjection, MonoidHom.coe_comp, Function.comp_apply]
      rw [this, map_one]
    have := hφ.2 _ hK (by rw [hiw]; exact one_mem _) v
    rw [hiw, hθ1, one_smul] at this
    exact this
  obtain ⟨u, u0, hu⟩ := small_vec Lf (MaximalOrderUnits₂ F p : Set (LocalAlgebraAt B p)ˣ) (y := φR v)
    (by rw [(D.RamifiedLocalComponent H hp hap).top irr]; trivial) (fun e => hv (congrArg Subtype.val e)) (LinearMap.range φR)
    (fun x hx => ⟨Λ (io H p (D.hSs p hp) x) *ᵥ v, Subtype.ext (key x hx).symm⟩)
  have fr : Module.finrank ℂ (LinearMap.range φR) ≤ d := by
    have := LinearMap.finrank_range_le φR
    simpa using this
  exact dim_le_mul_of_finrank_span_orbit_le Nf (by omega) hp (D.rS p) (D.riS p hp) u u0 (hu.trans fr)

end dat

theorem mem_up_span_eigenvectors {G Γ : Type} [Group G] [Group Γ] {R : Rp G} {σ : Rp Γ} {i : Γ →* G}
    {Λ : Module.End ℂ σ.Y →ₗ[ℂ] Module.End ℂ R.Y}
    (Lf : Lift σ R i Λ) (K : Subgroup Γ) (θ : Γ → ℂ) (y : R.Y) (hy : y ∈ up R i (⊤ : Submodule ℂ σ.Y))
    (h : ∀ g ∈ K, R.π (i g) y = θ g • y) :
    y ∈ up R i (Submodule.span ℂ {x | ∀ g ∈ K, σ.π g x = θ g • x}) := by
  obtain ⟨U, hyU, hann⟩ := Lf.ann y hy
  refine up_mono (fun u hu => Submodule.subset_span fun g hg => ?_) hyU
  have := hann (σ.π g - θ g • 1) (by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Lf.act g y hy, Lf.one y hy, h g hg,
      sub_self]) u hu
  rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at this
  exact this

section w1
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {S : Finset (AutomorphyLiftingStatement.Pl k)} {A : UnitaryTraceComparison.Arch (2 * n + 1) (E := k) B}
  {F : Frame (2 * n + 1) B (UnitaryLift.cA k) S} {l : UnitaryBaseChange.HighestWeightDatum A} {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) → l.κ → ℂ)}

theorem up_E (H : FrameFacts F) (hinv : ∀ g, ∀ f ∈ π, act UnitaryBaseChange.t1 g f ∈ π) (irr : UnitaryBaseChange.IsIrreducibleSubrepresentation (RightTranslationRepresentation₃ π hinv) ⊤)
    {w₁ : AutomorphyLiftingStatement.Pl k} (h₁ : w₁ ∉ S) (hs₁ : AutomorphyLiftingStatement.conjPlace k w₁ ≠ w₁) (σ₁ : Rp (AutomorphicComparison.GLv (Fin (2 * n + 1)) w₁))
    (hσ₁ : Comp UnitaryBaseChange.t1 π (F.ψ w₁ h₁) σ₁) (sch₁ : IsSchurIrreducible σ₁)
    (fd₁ : FiniteDimensional ℂ (UnitaryBaseChange.fx σ₁ (SymplecticTransfer.IntegralGLSubgroup w₁ (Fin (2 * n + 1)))))
    {d : ℕ} (Λ : FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) →* WeilDeligneTheory.Mat d ℂ) (Λ1 : ∀ g ∈ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w₁, Λ g = 1) (m : ℕ)
    (θ : AutomorphicComparison.GLv (Fin (2 * n + 1)) w₁ → ℂ)
    {φ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) → l.κ → ℂ)} (hφ : φ ∈ ArtinGalois.UnitaryFormCount.LevelEquivariantHom F l Λ h₁ m θ π)
    (v : Fin d → ℂ) :
    (⟨φ v, hφ.1 v⟩ : (RightTranslationRepresentation₃ π hinv).Y) ∈ up (RightTranslationRepresentation₃ π hinv) ((io H w₁ hs₁).comp (eψ F h₁).toMonoidHom)
      (Submodule.span ℂ {y | ∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, σ₁.π g y = θ g • y}) := by
  have plc := plc_of_split_place H hs₁ (eψ F h₁) ∅ (fun _ => ⊤) (by simp) (SymplecticTransfer.IntegralGLSubgroup w₁ (Fin (2 * n + 1)))
    (mem_level_iff_of_split (F := F) h₁ ∅ (fun _ => ⊤) (by simp))
  obtain ⟨φ₁, φ0, φπ, φh⟩ := hσ₁.2
  let j : σ₁.Y →ₗ[ℂ] (RightTranslationRepresentation₃ π hinv).Y := φ₁.codRestrict π φπ
  have hj : j ∈ IntertwinersAlong σ₁ (RightTranslationRepresentation₃ π hinv) ((io H w₁ hs₁).comp (eψ F h₁).toMonoidHom) := fun a y => Subtype.ext (by
    have mem : io H w₁ hs₁ (eψ F h₁ a) ∈ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w₁ := (placeInclusion_spec H w₁ hs₁).1 ▸ ⟨_, rfl⟩
    have := φh _ mem y
    rw [iw_io_eq_self H hs₁ h₁] at this
    exact this)
  have j0 : j ≠ 0 := fun e => φ0 (LinearMap.ext fun y => by
    have := congrArg Subtype.val (LinearMap.congr_fun e y)
    exact this)
  have top₁ : up (RightTranslationRepresentation₃ π hinv) ((io H w₁ hs₁).comp (eψ F h₁).toMonoidHom) (⊤ : Submodule ℂ σ₁.Y) = ⊤ :=
    top_le_iff.1 (le_up plc irr hj j0 fun _ => trivial)
  obtain ⟨Λ₁, Lf₁⟩ := lift (M := RightTranslationRepresentation₃ π hinv) (i := (io H w₁ hs₁).comp (eψ F h₁).toMonoidHom) sch₁
  have KmK : PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m ≤ SymplecticTransfer.IntegralGLSubgroup w₁ (Fin (2 * n + 1)) := (Subgroup.closure_le _).2 fun g hg => hg.1
  refine mem_up_span_eigenvectors Lf₁ (PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m) θ _ (by rw [top₁]; trivial) fun g hg => Subtype.ext ?_
  have h1 : io H w₁ hs₁ (eψ F h₁ g) ∈ F.K := ((placeInclusion_spec H w₁ hs₁).2.2 _).2 ((mem_integralGL_iff_mem_order h₁ g).1 (KmK hg))
  have h2 : io H w₁ hs₁ (eψ F h₁ g) ∈ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w₁ := (placeInclusion_spec H w₁ hs₁).1 ▸ ⟨_, rfl⟩
  have := hφ.2 (io H w₁ hs₁ (eψ F h₁ g)) h1 (by rw [iw_io_eq_self H hs₁ h₁]; exact hg) v
  rw [iw_io_eq_self H hs₁ h₁, Λ1 _ h2, Matrix.one_mulVec] at this
  exact this

end w1
end ArtinGaloisProofs.UnitaryFormDimension
