import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.HeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.ReynoldsOperator
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E2
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} [NeZero n]
  {S : Finset (Pf F S0)} {κ : Type} (K : Finset κ) (co : κ → ℂ) (hf : κ → ∀ v : S, FnL n v.1.1)
def hS (x : LocalGLProduct₄ S n) : ℂ := ∑ m ∈ K, co m * ∏ v, hf m v (x v)
variable {hf}
theorem hS_lc (hl : ∀ m v, IsLocallyConstant (hf m v)) : IsLocallyConstant (hS K co hf) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    have : ∀ᶠ y in 𝓝 x, ∀ m ∈ K, ∀ v, hf m v (y v) = hf m v (x v) := (eventually_all_finset K).2 fun m _ =>
      eventually_all.2 fun v => ((hl m v).comp_continuous (continuous_apply v)).eventually_eq x
    filter_upwards [this] with y hy
    exact Finset.sum_congr rfl fun m hm => by simp only [hy m hm]
theorem hS_ne {x} (h : hS K co hf x ≠ 0) : ∃ m ∈ K, ∀ v, hf m v (x v) ≠ 0 :=
  let ⟨m, hm, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  ⟨m, hm, fun v => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul e) v (Finset.mem_univ v)⟩
theorem hS_cs (hc : ∀ m v, HasCompactSupport (hf m v)) : HasCompactSupport (hS K co hf) :=
  HasCompactSupport.intro (K.isCompact_biUnion fun m _ => isCompact_univ_pi fun v => (hc m v).isCompact)
    fun x hx => by
      by_contra h
      obtain ⟨m, hm, e⟩ := hS_ne K co h
      exact hx (Set.mem_biUnion hm fun v _ => subset_tsupport _ (e v))
theorem hS_int (hl : ∀ m v, IsLocallyConstant (hf m v)) (hc : ∀ m v, HasCompactSupport (hf m v))
    {f : ∀ v : S, FnL n v.1.1} (hs : ∀ v, FSmooth (f v)) (a : LocalGLProduct₄ S n) :
    ∫ x, hS K co hf x * ∏ v, f v (a v * x v) ∂νS S n = ∑ m ∈ K, co m * ∏ v, rightConvolution₂ (hf m v) (f v) (a v) := by
  simp only [hS, Finset.sum_mul, mul_assoc, ← Finset.prod_mul_distrib]
  rw [integral_finsetSum _ fun m _ => (Integrable.fintype_prod_dep fun v =>
    lc_int (hl m v) (hc m v) (hs v) (a v)).const_mul _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod fun v x => hf m v x * f v (a v * x)]; rfl
theorem rad_int {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    {f : H → ℂ} (h : Continuous f) (hc : HasCompactSupport f) {U : Subgroup H} (hU : IsClosed (U : Set H))
    (ν : Measure U) [ν.IsHaarMeasure] (x y : H) : Integrable (fun a : U => f (x * a.1 * y)) ν :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop)
    ((hc.comp_homeomorph ((Homeomorph.mulLeft x).trans (Homeomorph.mulRight y))).comp_isClosedEmbedding
      hU.isClosedEmbedding_subtypeVal)
open Classical in
theorem hS_cusp (hl : ∀ m v, IsLocallyConstant (hf m v)) (hc : ∀ m v, HasCompactSupport (hf m v)) (u : S) {wt}
    (ν : Measure (unipotentRadicalGL wt (Fv F u.1.1))) [ν.IsHaarMeasure] (h0 : ∀ m x y, ∫ a, hf m u (x * a.1 * y) ∂ν = 0)
    (x y : LocalGLProduct₄ S n) : ∫ a, hS K co hf (x * sg u a.1 * y) ∂ν = 0 := by
  have e : ∀ m (a : GL (Fin n) (Fv F u.1.1)), ∏ v, hf m v ((x * sg u a * y : LocalGLProduct₄ S n) v) =
      hf m u (x u * a * y u) * ∏ v ∈ Finset.univ.erase u, hf m v (x v * y v) := fun m a => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
    congr 1
    · simp [singlePlace_apply_self]
    · exact Finset.prod_congr rfl fun v hv => by simp [singleAtPlace_apply_of_ne (Finset.ne_of_mem_erase hv)]
  simp only [hS, e]
  rw [integral_finsetSum _ fun m _ => ?_]
  · simp [integral_const_mul, integral_mul_const, h0]
  refine (Integrable.mul_const ?_ _).const_mul _
  exact rad_int (hl m u).continuous (hc m u) (isClosed_unipotentRadicalGL wt) ν _ _
end SymplecticTransfer.E2
namespace SymplecticTransfer
open AdelicSymplecticBasics E2
theorem parameterDensityObligation_holds : ParameterDensityObligation := by
  intro F _ _ _ S0 n κ ψ m σ0 ℒ M C l ε hn P I _ S 𝔤 ho hsc ⟨u, hu⟩ Q hY
  classical
  have : NeZero n := ⟨by omega⟩
  by_contra hQ
  have hI := fun v => (P.2.2.1.2.2.2.2.2 v).2
  choose N π c J hJo hJK hcl hid hne hh using fun v : S => (I.loc v).1 (𝔤 v) (hsc v)
  obtain ⟨κ', K, co, a, d, w, ha, hw, hv, z, hz⟩ := alg (q := fun v : S => qv v.1.1) (fun _ => one_lt_residueCard₇ _)
    π c hcl hid (LocalParameterPoints ψ l S 𝔤) hQ hY
  choose hf hl hc hact hcu using fun k v => hh v (a k v) (ha k v).1 (ha k v).2.1
  have ev : ∀ (𝒱 : ∀ v : S, Submodule ℂ (FnL n v.1.1)) (y : ∀ v, (𝔤 v).Z) (f : ∀ v : S, FnL n v.1.1) (g : LocalGLProduct₄ S n),
      (∀ v, IrrAdmFn (𝒱 v)) → (∀ v, (𝔤 v).SubQ (y v) (𝒱 v)) → (∀ v, f v ∈ 𝒱 v) →
      ∫ x, hS K co hf x * ∏ v, f v (g v * x v) ∂νS S n =
        (∑ k ∈ K, co k * ∏ v, a k v (y v)) * ∏ v, eJ (J v) (f v) (g v) := fun 𝒱 y f g h1 h2 h3 => by
    rw [hS_int K co hl hc fun v => (h1 v).2.2.1 _ (h3 v), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun v _ => by rw [(hact k v _ (h1 v)).1 _ (h2 v) _ (h3 v)]; rfl
  have h0 : hS K co hf = 0 := by
    have key : ∀ x, hS K co hf x ≠ 0 → ∏ v, ‖(x v).val.det‖ = w := fun x hx => by
      obtain ⟨k, hk, e⟩ := hS_ne K co hx
      rw [← hw k hk]
      exact Finset.prod_congr rfl fun v _ => Complex.ofReal_injective
        (supp_det (I.loc v).2.1 (hJK v) (ha k v).2.2 (hl k v) (hc k v) (hact k v) _ (e v))
    refine glob P.1.bruhat I.spec I.four I.flath (hS_lc K co hl) (hS_cs K co hc)
      (fun x x' h h' => (key x h).trans (key x' h').symm) u
      (fun j h1 h2 ν hν => hS_cusp K co hl hc u ν fun k => hcu k u hu j h1 h2 ν hν)
      fun ρ 𝒰 hρ hU hs W hW g => ?_
    by_cases e : ∀ v : S, ∃ y, (𝔤 v).SubQ y (𝒰 v)
    · choose y hy using e
      rw [ev (fun v => 𝒰 v) y (fun v => W v) g (fun v => (hU.1 v).1) hy fun v => hW.1 v,
        hv y ⟨ρ, 𝒰, hρ, hU, fun v => (I.loc v).2.2.1 _ _ _ (hU.1 v).1 (hU.1 v).2 (hy v), fun v h => ?_⟩, zero_mul]
      obtain ⟨W', h1, h2, h3⟩ := hs v h
      exact sph_of_fixed (ho v h) (I.loc v).2.2.1 (I.loc v).2.2.2.1
        (fun 𝔣 => ⟨(hI v 𝔣).1, (hI v 𝔣).2.1, (hI v 𝔣).2.2.2.2.1⟩) (hU.1 v).1 (hU.1 v).2 h1 h2 h3
    · push Not at e
      obtain ⟨v, e⟩ := e
      rw [hS_int K co hl hc (f := fun v => W v) fun v => (hU.1 v).1.2.2.1 _ (hW.1 v)]
      refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ v) ?_)
      rw [(hact k v _ (hU.1 v).1).2 e _ (hW.1 v)]; rfl
  choose 𝒱 h1 h2 using fun v : S => (I.loc v).2.2.2.1.2.2.1 (𝔤 v) (z v)
  have h3 := fun v => subquotient_of_le_whittakerModel (hI v.1 (𝔤 v)).1 (h1 v).1 (h2 v)
  choose f h4 h5 using fun v => hne v (z v) (𝒱 v) (h1 v) (h3 v)
  choose g h6 using fun v => Function.ne_iff.1 (h5 v)
  have := ev 𝒱 z f g h1 h3 h4
  simp only [h0, Pi.zero_apply, zero_mul, integral_zero] at this
  exact mul_ne_zero hz (Finset.prod_ne_zero_iff.2 fun v _ => h6 v) this.symm
end SymplecticTransfer
