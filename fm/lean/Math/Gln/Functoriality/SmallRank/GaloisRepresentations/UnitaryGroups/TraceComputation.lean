import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.CentralOperators
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.SchurDensity
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk

section tr
variable {R V : Type} [Field R] [AddCommGroup V] [Module R V]

theorem trOn_congr {U : Submodule R V} {f g : Module.End R V} (h : ∀ x ∈ U, f x = g x) :
    trOn U f = trOn U g := by
  by_cases hf : ∀ x ∈ U, f x ∈ U
  · have hg : ∀ x ∈ U, g x ∈ U := fun x hx => by rw [← h x hx]; exact hf x hx
    rw [trOn_eq hf, trOn_eq hg]
    congr 1
    exact LinearMap.ext fun x => Subtype.ext (h x x.2)
  · have hg : ¬ ∀ x ∈ U, g x ∈ U := fun hg => hf fun x hx => by rw [h x hx]; exact hg x hx
    unfold trOn
    rw [dif_neg hf, dif_neg hg]

theorem traceOn_eq_one_of_rank_one {U : Submodule R V} [FiniteDimensional R U] {E : Module.End R V} {y : V} (hy : y ∈ U)
    (hy0 : y ≠ 0) (h1 : ∀ x ∈ U, ∃ c : R, E x = c • y) (h2 : E y = y) : trOn U E = 1 := by
  have hs : ∀ x ∈ U, E x ∈ U := fun x hx => by
    obtain ⟨c, e⟩ := h1 x hx
    rw [e]; exact U.smul_mem c hy
  rw [trOn_eq hs]
  set E' := E.restrict hs
  let y' : U := ⟨y, hy⟩
  have hy'0 : y' ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
  have hE' : ∀ x : U, ∃ c : R, E' x = c • y' := fun x => by
    obtain ⟨c, e⟩ := h1 x x.2
    exact ⟨c, Subtype.ext e⟩
  have hy1 : E' y' = y' := Subtype.ext h2
  have hEE : E' * E' = E' := LinearMap.ext fun x => by
    obtain ⟨c, e⟩ := hE' x
    rw [Module.End.mul_apply, e, map_smul, hy1]
  have hr : LinearMap.range E' = R ∙ y' := le_antisymm
    (by rintro _ ⟨x, rfl⟩; obtain ⟨c, e⟩ := hE' x; rw [e]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨y', hy1⟩)
  have := SchurDensity.tr_idem E' 1 hEE (fun x hx => hx)
  rw [mul_one] at this
  rw [this]
  have e1 : (1 : Module.End R U).restrict (p := LinearMap.range E') (q := LinearMap.range E')
      (fun x hx => hx) = LinearMap.id := LinearMap.ext fun x => rfl
  rw [e1, LinearMap.trace_id, hr, finrank_span_singleton hy'0]
  simp

end tr

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem rho_pow (X : Pack T E₀ l) (i : ℕ) {g : G} (hg : g ∈ Gal k) (r : ℕ) :
    X.ρ i (g ^ r) = (X.ρ i g) ^ r := by
  induction r with
  | zero => rw [pow_zero, pow_zero]; exact (X.hom i).2
  | succ r ih => rw [pow_succ, pow_succ, (X.hom i).1 _ (pow_mem hg r) _ hg, ih]

theorem rt_center_mem_fixK {c : UnitarySimilitudeGroupType B C} (hc : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C)) {K : Subgroup (UnitarySimilitudeGroupType B C)}
    {x : UnitarySimilitudeGroupType B C → ℂ} (hx : x ∈ subgroupFixedVectors K (rt _)) : rt _ c x ∈ subgroupFixedVectors K (rt _) :=
  mem_subgroupFixedVectors₂.2 fun a ha => by
    have e : rt (UnitarySimilitudeGroupType B C) a * rt _ c = rt _ c * rt _ a := by
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hc a]
    have := LinearMap.congr_fun e x
    simp only [Module.End.mul_apply] at this
    rw [this, mem_subgroupFixedVectors₂.1 hx a ha]

theorem const_eq {P P' : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (hP : ConstU P) (hP' : ConstU P') {y : UnitarySimilitudeGroupType B C → ℂ}
    (hy : y ∈ P) (hy' : y ∈ P') (h0 : y ≠ 0) : P' = P := by
  have hinv : ∀ g, ∀ f ∈ P ⊓ P', rt _ g f ∈ P ⊓ P' := fun g f hf =>
    ⟨hP.2.2.1 g f hf.1, hP'.2.2.1 g f hf.2⟩
  have hne : P ⊓ P' ≠ ⊥ := fun h => h0 (by
    have : y ∈ P ⊓ P' := ⟨hy, hy'⟩
    rw [h] at this
    exact (Submodule.mem_bot ℂ).1 this)
  have e1 := (hP.2.2.2 _ inf_le_left hinv).resolve_left hne
  have e2 := (hP'.2.2.2 _ inf_le_right hinv).resolve_left hne
  rw [← e2, e1]

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k}

theorem aside {K : Subgroup (UnitarySimilitudeGroupType B C)} (hfd : FiniteDimensional ℂ (DoubleCosetFunctions K (Del B C))) {n : ℕ}
    (Pj : Fin n → Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) (hPj : ∀ j, ConstU (Pj j)) (hind0 : iSupIndep Pj)
    (hAK : DoubleCosetFunctions K (Del B C) = ⨆ j, Pj j ⊓ subgroupFixedVectors K (rt _))
    {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (hP : ConstU P) {U₀ : UnitarySimilitudeGroupType B C → ℤ} (hU : HFn K U₀) (lam : ℂ)
    (hlam : ∀ y' ∈ P ⊓ subgroupFixedVectors K (rt _), hk K (rt _) U₀ y' = lam • y')
    {y₁ : UnitarySimilitudeGroupType B C → ℂ} (hy₁ : y₁ ∈ P ⊓ subgroupFixedVectors K (rt _)) (hy₁0 : y₁ ≠ 0) {EB : Module.End ℂ (UnitarySimilitudeGroupType B C → ℂ)}
    (hEBst : ∀ P' : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ), ConstU P' → ∀ x ∈ P' ⊓ subgroupFixedVectors K (rt _), EB x ∈ P' ⊓ subgroupFixedVectors K (rt _))
    (hEB1 : ∀ x ∈ DoubleCosetFunctions K (Del B C), ∃ c : ℂ, EB x = c • y₁) (hEB2 : EB y₁ = y₁)
    {Gm : Module.End ℂ (UnitarySimilitudeGroupType B C → ℂ)} (hGe : ∀ x ∈ subgroupFixedVectors K (rt _), Gm x = EB (hk K (rt _) U₀ x))
    {c' : UnitarySimilitudeGroupType B C} (hcc' : c' ∈ Subgroup.center (UnitarySimilitudeGroupType B C)) {zr : ℂ} (hzr : ∀ f ∈ P, rt _ c' f = zr • f)
    (Sj : Fin n → ℂ) (Sv : ℂ) (hS : ∀ j, Pj j = P → Sj j = Sv) :
    (∑ j, if Pj j ⊓ subgroupFixedVectors K (rt _) = ⊥ then 0 else Sj j * trOn (Pj j ⊓ subgroupFixedVectors K (rt _)) (Gm * rt _ c')) =
      Sv * (zr * lam) := by
  have key0 : ∀ j, Pj j ≠ P → ∀ x ∈ Pj j ⊓ subgroupFixedVectors K (rt _), EB x = 0 := fun j hj x hx => by
    obtain ⟨c, e⟩ := hEB1 x (inf_fixK_le_AF (hPj j) K hx)
    by_cases hc : c = 0
    · rw [e, hc, zero_smul]
    · exfalso
      have h1 := hEBst _ (hPj j) x hx
      rw [e] at h1
      have h2 : y₁ ∈ Pj j := by
        have := (Pj j).smul_mem c⁻¹ h1.1
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      exact hj (const_eq hP (hPj j) hy₁.1 h2 hy₁0)
  obtain ⟨j₀, hj₀⟩ : ∃ j, Pj j = P := by
    by_contra hno
    push Not at hno
    have hy : y₁ ∈ ⨆ j, Pj j ⊓ subgroupFixedVectors K (rt _) := by rw [← hAK]; exact inf_fixK_le_AF hP K hy₁
    have : EB y₁ = 0 := by
      refine Submodule.iSup_induction _ (motive := fun x => EB x = 0) hy (fun j x hx => key0 j (hno j) x hx) ?_ ?_
      · exact map_zero _
      · intro x y hx hy; rw [map_add, hx, hy, add_zero]
    exact hy₁0 (by rw [← hEB2, this])
  have huniq : ∀ j, Pj j = P → j = j₀ := fun j hj => by
    by_contra hne
    have h1 := hind0.pairwiseDisjoint hne
    simp only [Function.onFun, hj, hj₀, disjoint_self] at h1
    exact hP.2.1 h1
  have hY : ∀ j, ∀ x ∈ Pj j ⊓ subgroupFixedVectors K (rt _), rt _ c' x ∈ Pj j ⊓ subgroupFixedVectors K (rt _) := fun j x hx =>
    ⟨(hPj j).2.2.1 c' x hx.1, rt_center_mem_fixK hcc' hx.2⟩
  rw [Finset.sum_eq_single j₀]
  · rw [hj₀, if_neg (fun h => hy₁0 (by rw [h] at hy₁; exact (Submodule.mem_bot ℂ).1 hy₁)), hS j₀ hj₀]
    haveI : FiniteDimensional ℂ ↥(P ⊓ subgroupFixedVectors K (rt _)) := Submodule.finiteDimensional_of_le (inf_fixK_le_AF hP K)
    have hGst : ∀ x ∈ P ⊓ subgroupFixedVectors K (rt _), Gm x ∈ P ⊓ subgroupFixedVectors K (rt _) := fun x hx => by
      rw [hGe x hx.2]
      exact hEBst P hP _ (heckeOperator_mem_inf_fixedVectors hP K _ hU x hx)
    have hEst : ∀ x ∈ P ⊓ subgroupFixedVectors K (rt _), EB x ∈ P ⊓ subgroupFixedVectors K (rt _) := hEBst P hP
    rw [trOn_mul_scalar hGst (fun x hx => hzr x hx.1)]
    have e1 : trOn (P ⊓ subgroupFixedVectors K (rt _)) Gm = trOn (P ⊓ subgroupFixedVectors K (rt _)) (EB * (lam • 1)) :=
      trOn_congr fun x hx => by
        rw [hGe x hx.2, hlam x hx]; rfl
    rw [e1, trOn_mul_scalar hEst (fun x _ => rfl),
      traceOn_eq_one_of_rank_one hy₁ hy₁0 (fun x hx => hEB1 x (inf_fixK_le_AF hP K hx)) hEB2, mul_one]
  · intro j _ hne
    have hj : Pj j ≠ P := fun h => hne (huniq j h)
    split_ifs
    · rfl
    · rw [trOn_zero' fun x hx => ?_, mul_zero]
      rw [Module.End.mul_apply, hGe _ (hY j x hx).2]
      exact key0 j hj _ (heckeOperator_mem_inf_fixedVectors (hPj j) K _ hU _ (hY j x hx))
  · intro h; exact absurd (Finset.mem_univ j₀) h

end UnitarySimilitudeShimura.D
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D
open UnitarySimilitudeShimura.Hk

def EBf {Γ : Type} [Group Γ] {K : Subgroup Γ} {L : Type} [Field L] (ι : L ≃+* ℂ) (f : LevelHeckeFunctions K →₀ L)
    (sw : LevelHeckeFunctions K → LevelHeckeFunctions K) : Module.End ℂ (Γ → ℂ) := ∑ g ∈ f.support, ι (f g) • hk K (rt Γ) (sw g).1

def EVf {Γ : Type} [Group Γ] {K : Subgroup Γ} {F L V₀ : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup V₀] [Module F V₀] (R₀ : Γ →* Module.End F V₀) (f : LevelHeckeFunctions K →₀ L) (sw : LevelHeckeFunctions K → LevelHeckeFunctions K) :
    Module.End L (TensorProduct F L (subgroupFixedVectors K R₀)) := ∑ g ∈ f.support, f g • genV L R₀ (sw g)

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem core_trace [IsTopologicalGroup (UnitarySimilitudeGroupType B C)] (hB1 : FixedPointsReduceToOrdinary) (hB2 : OrdinaryFixedPointsDefiniteComparison) (hCN : ParahoricToSphericalLevelPos)
    (X : Pack T E₀ l) (ι : Ql l ≃+* ℂ) {K : Subgroup (UnitarySimilitudeGroupType B C)} (hyp : Hyp k E₀ B N C S) (hsm : T.sm K)
    (hfd : FiniteDimensional ℂ (DoubleCosetFunctions K (Del B C))) [FiniteDimensional ℚ_[l] (subgroupFixedVectors K (X.R (N - 1)))]
    {w : Pl k} {ψ : Spl B N w} (M : Model T E₀ K ψ) (v : Over k w) (hsp : SplitE E₀ w)
    (hG : GoodAt E₀ K ψ) (hl : (l : Zb) ∉ v.P) {σ : G} (hσ : IsFrob k v.P σ) {D : GLw w N → ℤ}
    (hD : IsResultantHeckeFunction w N D) {a : GLw w N →* UnitarySimilitudeGroupType B C} (hI : IsInc ψ a) (hcm : ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ)
    {n : ℕ} (Pj : Fin n → Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) (hPj : ∀ j, ConstU (Pj j)) (hind0 : iSupIndep Pj)
    (hAF : DoubleCosetFunctions (LineStabiliser K ψ) (Del B C) = ⨆ j, Pj j ⊓ subgroupFixedVectors (LineStabiliser K ψ) (rt _))
    (hAK : DoubleCosetFunctions K (Del B C) = ⨆ j, Pj j ⊓ subgroupFixedVectors K (rt _))
    [∀ j, FiniteDimensional ℂ ↥(Pj j ⊓ subgroupFixedVectors (LineStabiliser K ψ) (rt _))]
    {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (hP : ConstU P) (hDw : HFn K (upW K ψ D)) (lam : ℂ)
    (hlam : ∀ y' ∈ P ⊓ subgroupFixedVectors K (rt _), hk K (rt _) (upW K ψ D) y' = lam • y')
    {y₁ : UnitarySimilitudeGroupType B C → ℂ} (hy₁ : y₁ ∈ P ⊓ subgroupFixedVectors K (rt _)) (hy₁0 : y₁ ≠ 0)
    (f : LevelHeckeFunctions K →₀ Ql l) (sw : LevelHeckeFunctions K → LevelHeckeFunctions K)
    (hsw : ∀ g, ∀ i, i ≠ N - 1 → ∀ x ∈ subgroupFixedVectors K (X.R i), hk K (X.R i) (sw g).1 x = 0)
    (hEB1 : ∀ x ∈ DoubleCosetFunctions K (Del B C), ∃ c : ℂ, EBf ι f sw x = c • y₁) (hEB2 : EBf ι f sw y₁ = y₁)
    {y : UnitarySimilitudeGroupType B C → ℂ} {α : Fin N → ℂ} (hy : y ∈ P) (hy0 : y ≠ 0) (hE : EigV w N ((rt _).comp a) y α)
    {c : UnitarySimilitudeGroupType B C} {z : ℂ} (hcc : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C))
    (hcr : ∀ r u c', IsUOperatorElement ψ E₀ r u c' → c' = c ^ r) (hz : rt _ c y = z • y) :
    ∀ᶠ r in atTop, ι (LinearMap.trace (Ql l) _ (EVf (X.R (N - 1)) f sw *
        genV (Ql l) (X.R (N - 1)) ⟨upW K ψ D, hDw⟩ *
        galoisRestrictFixedVectorsBaseChange (Ql l) K (pack_cg X (N - 1) (inv_mem hσ.1)) ^ r)) =
      lam * z ^ r * ∑ i, ((qw w : ℂ) ^ (N - 1) / α i) ^ r := by
  obtain ⟨ho, hc⟩ := T.small_isOpen_isCompact K hsm
  obtain ⟨-, -, b3, -⟩ := hB1 k E₀ B N C S I T K w ψ M v hyp hsm hsp hG
  have hαj : ∀ j, ∃ α' : Fin N → ℂ, (Pj j ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ → ∃ y', y' ∈ Pj j ∧ y' ≠ 0 ∧
      EigV w N ((rt _).comp a) y' α') ∧ (Pj j = P → α' = α) := fun j => by
    by_cases hjP : Pj j = P
    · exact ⟨α, fun _ => ⟨y, hjP ▸ hy, hy0, hE⟩, fun _ => rfl⟩
    · by_cases hb : Pj j ⊓ subgroupFixedVectors K (rt _) = ⊥
      · exact ⟨α, fun h => absurd hb h, fun h => absurd h hjP⟩
      · obtain ⟨α', hα'⟩ := eig_const (E₀ := E₀) ho hc hG hI hcm (hPj j) hb hfd
        obtain ⟨y', hy', hy'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
        exact ⟨α', fun _ => ⟨y', hy'.1, hy'0, hα' y' hy'⟩, fun h => absurd h hjP⟩
  choose αj hαj1 hαj2 using hαj
  let Sj : Fin n → ℕ → ℂ := fun j r => ∑ i, ((qw w : ℂ) ^ (N - 1) / αj j i) ^ r
  have hS : ∀ j, Pj j ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ → ∃ y' α', y' ∈ Pj j ∧ y' ≠ 0 ∧
      EigV w N ((rt _).comp a) y' α' ∧ ∀ r, Sj j r = ∑ i, ((qw w : ℂ) ^ (N - 1) / α' i) ^ r := fun j hj => by
    obtain ⟨y', a1, a2, a3⟩ := hαj1 j hj
    exact ⟨y', αj j, a1, a2, a3, fun r => rfl⟩
  have hind : iSupIndep fun j => Pj j ⊓ subgroupFixedVectors (LineStabiliser K ψ) (rt _) := hind0.mono fun j => inf_le_left
  have hall := (Filter.eventually_all_finset f.support).2 fun g _ =>
    ti hB1 hB2 hCN X hyp hsm M v hsp hG hl hσ hD (sw g).2 (hsw g) Pj hPj hind hAF a hI Sj hS
  filter_upwards [hall] with r hr
  obtain ⟨u, c', hU⟩ := b3 r
  have hc' := hcr r u c' hU
  have hcc' : c' ∈ Subgroup.center (UnitarySimilitudeGroupType B C) := hc' ▸ pow_mem hcc r
  have hpow : ∀ (m : ℕ), ∀ f' ∈ P, (rt (UnitarySimilitudeGroupType B C) c ^ m) f' = z ^ m • f' := by
    have h1 := central_scalar hP hcc hy hy0 hz
    intro m
    induction m with
    | zero => intro f' _; simp
    | succ m ih =>
      intro f' hf'
      rw [pow_succ, Module.End.mul_apply, h1 f' hf', map_smul, ih f' hf', smul_smul, pow_succ, mul_comm]
  have hzr : ∀ f' ∈ P, rt _ c' f' = z ^ r • f' := fun f' hf' => by
    rw [hc', map_pow]; exact hpow r f' hf'
  choose! n₀ hn₁ hn₂ using fun g (hg : g ∈ f.support) => hr g hg u c' hU
  let Dw : LevelHeckeFunctions K := ⟨upW K ψ D, hDw⟩
  have hf := pack_cg X (N - 1) (inv_mem hσ.1)
  have eV : LinearMap.trace (Ql l) _ (EVf (X.R (N - 1)) f sw * genV (Ql l) (X.R (N - 1)) Dw *
      galoisRestrictFixedVectorsBaseChange (Ql l) K hf ^ r) = ∑ g ∈ f.support, f g * ((n₀ g : ℤ) : Ql l) := by
    rw [galoisRestrictFixedVectorsBaseChange_pow, EVf, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    have e0 : genV (Ql l) (X.R (N - 1)) (sw g) * genV (Ql l) (X.R (N - 1)) Dw =
        genV (Ql l) (X.R (N - 1)) (LevelHeckeFunctions.mul (sw g) Dw) :=
      LinearMap.ext fun x => ((good_heckeOperator_baseChange (X.R (N - 1))).mul (sw g) Dw x trivial).symm
    rw [smul_mul_assoc, smul_mul_assoc, e0, map_smul, trV, smul_eq_mul, ← rho_pow X (N - 1) (inv_mem hσ.1) r]
    have := hn₁ g hg
    simp only [LevelHeckeFunctions.mul]
    rw [this]
    simp
  rw [eV, map_sum]
  let Gm : Module.End ℂ (UnitarySimilitudeGroupType B C → ℂ) :=
    ∑ g ∈ f.support, ι (f g) • hk K (rt _) (conv K (sw g).1 (upW K ψ D))
  have hGe : ∀ x ∈ subgroupFixedVectors K (rt _), Gm x = EBf ι f sw (hk K (rt _) (upW K ψ D) x) := fun x hx => by
    simp only [Gm, EBf, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun g _ => by rw [heckeOperator_conv (sw g).2 hDw hx]
  have hEBst : ∀ P' : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ), ConstU P' → ∀ x ∈ P' ⊓ subgroupFixedVectors K (rt _),
      EBf ι f sw x ∈ P' ⊓ subgroupFixedVectors K (rt _) := fun P' h' x hx => by
    simp only [EBf, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (heckeOperator_mem_inf_fixedVectors h' K _ (sw g).2 x hx)
  have hA := aside hfd Pj hPj hind0 hAK hP hDw lam hlam hy₁ hy₁0 hEBst hEB1 hEB2 hGe hcc' hzr
    (fun j => Sj j r) (∑ i, ((qw w : ℂ) ^ (N - 1) / α i) ^ r)
    (fun j hj => by simp only [Sj]; rw [hαj2 j hj])
  have hst : ∀ j, ∀ g : LevelHeckeFunctions K, ∀ x ∈ Pj j ⊓ subgroupFixedVectors K (rt _),
      (hk K (rt _) (conv K (sw g).1 (upW K ψ D)) * rt _ c') x ∈ Pj j ⊓ subgroupFixedVectors K (rt _) := fun j g x hx =>
    heckeOperator_mem_inf_fixedVectors (hPj j) K _ (conv_heckeFunction (sw g).2 hDw) _
      ⟨(hPj j).2.2.1 c' x hx.1, rt_center_mem_fixK hcc' hx.2⟩
  have hsum : ∑ g ∈ f.support, ι (f g * ((n₀ g : ℤ) : Ql l)) =
      ∑ j, if Pj j ⊓ subgroupFixedVectors K (rt _) = ⊥ then 0 else
        Sj j r * trOn (Pj j ⊓ subgroupFixedVectors K (rt _)) (Gm * rt _ c') := by
    have e1 : ∀ g ∈ f.support, ι (f g * ((n₀ g : ℤ) : Ql l)) = ∑ j,
        if Pj j ⊓ subgroupFixedVectors K (rt _) = ⊥ then 0 else ι (f g) * (Sj j r *
          trOn (Pj j ⊓ subgroupFixedVectors K (rt _)) (hk K (rt _) (conv K (sw g).1 (upW K ψ D)) * rt _ c')) :=
      fun g hg => by
        rw [map_mul, map_intCast, hn₂ g hg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hb : Pj j ⊓ subgroupFixedVectors K (rt _) = ⊥
    · simp [hb]
    · simp only [if_neg hb]
      have e2 : Gm * rt _ c' = ∑ g ∈ f.support, ι (f g) •
          (hk K (rt _) (conv K (sw g).1 (upW K ψ D)) * rt _ c') := by
        simp only [Gm, Finset.sum_mul, smul_mul_assoc]
      rw [e2, trOn_sum _ _ _ (hst j), Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
  rw [hsum, hA]
  ring

end UnitarySimilitudeShimura.D
end
end
