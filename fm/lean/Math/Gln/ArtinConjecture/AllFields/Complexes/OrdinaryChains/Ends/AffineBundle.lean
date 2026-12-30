import Gln.ArtinConjecture.AllFields.Chains.SplitFibrationTensor
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Trace
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.CompactInduction
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Cx.AffineBundleTrace
open Ch Sys Split Lc
open Kron (IsTest IsDist Site)
variable {p g : ℕ} [Fact p.Prime] {R W Γ L I J Y Q : Type} [CommRing R] [AddCommGroup W] [Module R W] [Group Γ] [Group L] [TopologicalSpace Q]

theorem projective_tests_top_of_isAdic [AddCommGroup Q] {e : Q →+ Fin g → ℚ_[p]} (h : IsAdic p e) : Module.Projective R (schwartzTensor Q (⊤ : Submodule R (Unit → R))) := by
  obtain ⟨_, _, _, _, -, -, -⟩ := h
  obtain ⟨C, hC, nh⟩ := exists_compact_mem_nhds (0 : Q)
  obtain ⟨V, hV⟩ := NonarchimedeanAddGroup.is_nonarchimedean C nh
  have : FirstCountableTopology (Multiplicative Q) := inferInstanceAs (FirstCountableTopology Q)
  have : TotallyDisconnectedSpace (Multiplicative Q) := inferInstanceAs (TotallyDisconnectedSpace Q)
  have : T1Space (Multiplicative Q) := inferInstanceAs (T1Space Q)
  obtain ⟨U, t⟩ := Ind.exists_tower (G := Multiplicative Q) V.1.toSubgroup V.isOpen (hC.of_isClosed_subset V.isClosed hV)
  obtain ⟨ι, b, ind, -, H⟩ := t.exists_basis (R := R) (H := ⊥) (χ := 1) isClosed_singleton (.const _) ∅ .univ
  obtain ⟨inj, surj⟩ := H R
  let F : (ι →₀ R) →ₗ[R] Unit × Q → R := LinearMap.funLeft R R (fun z => Multiplicative.ofAdd z.2) ∘ₗ Ind.comb b
  have sch (k) : IsSch .univ fun x : Q => b k (.ofAdd x) := by
    obtain ⟨C, hC, d⟩ := (ind k).cpt
    refine ⟨(ind k).lc, .intro (K := Multiplicative.ofAdd ⁻¹' C) hC fun x => not_imp_comm.1 fun ne => ?_, Set.subset_univ _⟩
    simpa using d _ ne
  have mem (w) : F w ∈ schwartzTensor Q (⊤ : Submodule R (Unit → R)) := by
    refine mem_schwartzTensor.2 ⟨?_, fun _ => trivial⟩
    simp only [F, LinearMap.comp_apply, LinearMap.funLeft_apply, Ind.comb_apply]
    exact (IsSch.sum fun k _ => (sch k).comp (· • w k) (zero_smul _ _)).comp (fun r (_ : Unit) => r) rfl
  refine .of_equiv (.ofBijective (F.codRestrict _ mem) ⟨(injective_iff_map_eq_zero _).2 fun w z =>
    inj w fun a _ => congrFun (congrArg Subtype.val z) ((), a.toAdd), fun f => ?_⟩)
  have s := isSch_section_of_mem_tests f.2 ()
  obtain ⟨w, hw⟩ := surj (fun a => f.1 ((), a.toAdd)) ⟨by simp, s.smooth, Multiplicative.toAdd ⁻¹' tsupport fun x => f.1 ((), x), s.compact,
    fun a ne => ⟨1, by rw [Subgroup.coe_one, mul_one]; exact subset_tsupport (fun x => f.1 ((), x)) ne⟩⟩ (by simp)
  exact ⟨w, Subtype.ext (funext fun z => hw (.ofAdd z.2) trivial)⟩

variable (act : Γ → I → I) (α : Γ → Q → Q) (wt : Γ →* R) (q : Γ →* L) (π : I → J) (Ψ : Sys R L J (Y → W)) (𝒮 : Submodule R (Y → W))

def bundle : Sys R Γ I (Y × Q → W) where
  act := act
  ρ γ k z := wt γ • Ψ.ρ (q γ) (fun y => k (y, α γ⁻¹ z.2)) z.1
  sub _ := schwartzTensor Q 𝒮
  null s := { carrier := {k | ∀ w, (fun y => k (y, w)) ∈ Ψ.null (s.map π)}
              zero_mem' := fun _ => (Ψ.null _).zero_mem
              add_mem' := fun a b w => (Ψ.null _).add_mem (a w) (b w)
              smul_mem' := fun r _ a w => (Ψ.null _).smul_mem r (a w) }

def site : Site I Q R := ⟨fun _ => True, .univ, fun _ => .univ, Set.range fun γ => (act γ, α γ, wt γ)⟩

def fibInt (tr : List I → Set Q → R) (s : List I) (k : Y × Q → W) (y : Y) : W := integ (tr s) fun w => k (y, w)

structure IsBundle : Prop where
  act_one : ∀ i, act 1 i = i
  act_mul : ∀ γ γ' i, act (γ * γ') i = act γ (act γ' i)
  free : ∀ γ i, act γ i = i → γ = 1
  one : ∀ w, α 1 w = w
  mul : ∀ γ γ' w, α (γ * γ') w = α γ (α γ' w)
  cont : ∀ γ, Continuous (α γ)
  eqv : ∀ γ i, π (act γ i) = Ψ.act (q γ) (π i)
  base : Ψ.Valid
  stable : ∀ γ, ∀ f ∈ 𝒮, Ψ.ρ γ f ∈ 𝒮
  le : ∀ s, 𝒮 ≤ Ψ.sub s
  ge : ∀ s, Ψ.sub s ≤ 𝒮 ⊔ Ψ.null s

variable {act α wt q π Ψ 𝒮} {tr : List I → Set Q → R}

theorem slice (γ k w) : (fun y => (bundle act α wt q π Ψ 𝒮).ρ γ k (y, w)) = wt γ • Ψ.ρ (q γ) fun y => k (y, α γ⁻¹ w) := rfl

theorem slice_ext {k k' : Y × Q → W} (h : ∀ w, (fun y => k (y, w)) = fun y => k' (y, w)) : k = k' := funext fun z => congrFun (h z.2) z.1

def mulFn : (Unit × Q → R) →ₗ[R] (Y → W) →ₗ[R] Y × Q → W :=
  .mk₂ R (fun a b z => a ((), z.2) • b z.1) (fun _ _ _ => funext fun _ => add_smul _ _ _) (fun _ _ _ => funext fun _ => mul_smul _ _ _)
    (fun _ _ _ => funext fun _ => smul_add _ _ _) fun _ _ _ => funext fun _ => smul_comm _ _ _

theorem mulFn_apply (a : Unit × Q → R) (b : Y → W) (z) : mulFn a b z = a ((), z.2) • b z.1 := rfl

namespace IsBundle
variable [T2Space Q] (h : IsBundle act α q π Ψ 𝒮)
include h

def homeo (γ : Γ) : Q ≃ₜ Q := ⟨⟨α γ, α γ⁻¹, fun w => by simp [← h.mul, h.one], fun w => by simp [← h.mul, h.one]⟩, h.cont _, h.cont _⟩

theorem valid : (bundle act α wt q π Ψ 𝒮).Valid where
  act_one := h.act_one
  act_mul := h.act_mul
  free := h.free
  lin γ := ⟨fun a b => slice_ext fun w => (wt γ • (h.base.lin (q γ)).mk' _).map_add (fun y => a (y, α γ⁻¹ w)) fun y => b (y, α γ⁻¹ w),
    fun r a => slice_ext fun w => (wt γ • (h.base.lin (q γ)).mk' _).map_smul r fun y => a (y, α γ⁻¹ w)⟩
  ρ_one a := slice_ext fun w => by rw [slice]; simp [h.one, h.base.ρ_one]
  ρ_mul γ γ' a := slice_ext fun w => by rw [slice, slice, slice, (h.base.lin _).map_smul]; simp [h.mul, h.base.ρ_mul, mul_smul]
  sub_anti _ _ _ _ := le_rfl
  null_anti t s ne l a m w := h.base.null_anti (by simpa) (List.map_subset _ l) (m w)
  sub_act γ s a m := mem_schwartzTensor.2 ⟨((mem_schwartzTensor.1 m).1.precomp (h.homeo γ⁻¹).isClosedEmbedding).comp (wt γ • (h.base.lin (q γ)).mk' _ :) (map_zero _),
    fun w => 𝒮.smul_mem _ (h.stable (q γ) _ ((mem_schwartzTensor.1 m).2 (α γ⁻¹ w)))⟩
  null_act γ s a m w := by
    have : (s.map (act γ)).map π = (s.map π).map (Ψ.act (q γ)) := by simp [h.eqv]
    exact (congrArg Ψ.null this).ge (Submodule.smul_mem _ _ (h.base.null_act (q γ) _ _ (m (α γ⁻¹ w))))

theorem isCocycle (k : (site act α wt).IsCocycle g tr) : (bundle act α wt q π Ψ 𝒮).IsCocycle Ψ q π g (fibInt tr) := by
  have D (s) : IsDist .univ (tr s) := k.dist s trivial
  have vec (s) {a} (m : a ∈ schwartzTensor Q 𝒮) : fibInt tr s a = integ (tr s) fun w y => a (y, w) :=
    funext fun y => integ_map (D s) (mem_schwartzTensor.1 m).1 (LinearMap.proj (φ := fun _ => W) y)
  refine ⟨⟨h.eqv, fun t _ => ⟨fun a m b n => funext fun y => integ_add (D t) (isSch_section_of_mem_tests m y) (isSch_section_of_mem_tests n y),
    fun r a m => funext fun y => integ_smul (D t) (isSch_section_of_mem_tests m y) r⟩, fun γ t _ a m => ?_,
    fun s t _ _ a m => h.le _ (integ_section_mem_of_mem_tests (D t) m fun _ _ => trivial),
    fun s t _ _ a m n => integ_section_mem_of_mem_tests (D t) (mem_schwartzTensor.2 ⟨(mem_schwartzTensor.1 m).1, n⟩) fun _ _ => trivial⟩, fun s t _ _ a m => ?_⟩
  · have S := (mem_schwartzTensor.1 m).1
    have S' : IsSch .univ fun w y => a (y, α γ⁻¹ w) := S.precomp (h.homeo γ⁻¹).isClosedEmbedding
    rw [vec _ m, vec _ (h.valid.sub_act γ t a m)]
    refine (integ_map (D _) S' (wt γ • (h.base.lin (q γ)).mk' _)).trans (((h.base.lin _).map_smul _ _).symm.trans (congrArg _ ?_))
    rw [← integ_mul_left (D _).empty S', ← integ_image (e := α γ) (h.homeo γ).surjective]
    simp only [← h.mul, inv_mul_cancel, h.one]
    exact integ_congr S fun U hU _ => k.sym _ ⟨γ, rfl⟩ t U trivial hU
  · convert (Ψ.null (s.map π)).zero_mem
    ext y
    rw [ArtinSoluble.Z.K.cob_apply]
    exact (integ_cob (fun t _ => D t) (isSch_section_of_mem_tests m y)).symm.trans
      (integ_eq_zero (isSch_section_of_mem_tests m y) fun U hU _ => k.closed t U trivial hU)

theorem scalar : IsBundle act α q π (triv Ψ (Unit → R)) ⊤ :=
  ⟨h.act_one, h.act_mul, h.free, h.one, h.mul, h.cont, h.eqv, valid_triv h.base, fun _ _ m => m, fun _ => le_rfl, fun _ => le_sup_left⟩

variable [AddCommGroup Q] {e : Q →+ Fin g → ℚ_[p]}

theorem isTens (ad : IsAdic p e) (sq : Surjective q) (sπ : Surjective π) :
    IsTens Ψ 𝒮 (bundle act α wt q π (triv Ψ (Unit → R)) ⊤) q π (schwartzTensor Q ⊤) (bundle act α wt q π Ψ 𝒮) mulFn where
  ov := ⟨h.scalar.valid, fun _ => rfl, fun s => eq_bot_iff.2 fun a m => slice_ext (k' := 0) m, projective_tests_top_of_isAdic ad, h.eqv, sq, sπ⟩
  base := h.base
  stable := h.stable
  valid := h.valid
  act := rfl
  eqv γ a b := slice_ext fun w => (congrArg (wt γ • ·) ((h.base.lin (q γ)).map_smul (a ((), α γ⁻¹ w)) b)).trans (smul_smul _ _ _)
  mem s a m b n := mem_schwartzTensor.2 ⟨(isSch_section_of_mem_tests m ()).comp (· • b) (zero_smul _ _), fun w => 𝒮.smul_mem (a ((), w)) n⟩
  null s a b n w := Submodule.smul_mem _ (a ((), w)) n
  gen s := le_sup_of_le_left <| Submodule.span_le.2 <| by
    rintro _ ⟨f, hf, U, hU, rfl⟩
    refine Set.mem_of_eq_of_mem ?_ (Submodule.apply_mem_map₂ (mulFn (R := R)) (p := schwartzTensor Q ⊤) (Submodule.subset_span ⟨1, trivial, U, hU, rfl⟩) hf)
    ext z; simp [mulFn_apply]
  ker s n a b m := by
    let F (w : Q) (i : Fin n) : R := (a i).1 ((), w)
    have S : IsSch .univ F := by
      simpa only [Finset.univ_sum_single] using
        IsSch.sum (s := .univ) fun i _ => (isSch_section_of_mem_tests (a i).2 ()).comp (Pi.single (M := fun _ => R) i) (Pi.single_zero _)
    refine ⟨_, S.finite.toFinset, fun v => ⟨fun z => if F z.2 = v ∧ v ≠ 0 then 1 else 0, mem_schwartzTensor.2
      ⟨S.comp (fun x (_ : Unit) => if x = v ∧ v ≠ 0 then 1 else 0) (funext fun _ => if_neg fun h => h.2 h.1.symm), fun _ => trivial⟩⟩,
      fun v => v, fun i => Subtype.ext (funext fun z => ?_), fun v hv => ?_⟩
    · rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem (F z.2) (by simp) fun v _ ne => by simp [ne.symm]]
      show F z.2 i = _
      by_cases e : F z.2 = 0 <;> simp [e]
    · obtain ⟨w, rfl⟩ := S.finite.mem_toFinset.1 hv
      convert m w using 1
      ext y; simp [mulFn_apply, F]

theorem isEquiv_of_surjective [IsMulCommutative q.ker] (ad : IsAdic p e) (nil : IsNilpotent (p : R)) (sq : Surjective q) (sπ : Surjective π)
    (k : (site act α wt).IsCocycle g tr) {τ : q.ker → Q} (de : IsDense p τ) (hα : ∀ γ : q.ker, α γ = (τ γ + ·)) (hw : ∀ γ : q.ker, wt γ = 1)
    (unit : ∃ (i : I) (t : Fin g → q.ker) (U : _), IsTest .univ U ∧ (∀ j, (τ (t j) + ·) '' U = U) ∧
      IsUnit (torus (fun γ : q.ker => act γ) i t (tr · U))) :
    Ch.IsEquiv R (-g) ((bundle act α wt q π Ψ 𝒮).cap Ψ π g (fibInt tr)) := by
  have : Nonempty J := unit.elim fun i _ => ⟨π i⟩
  have T := h.isTens (wt := wt) ad sq sπ
  have aff : IsAffSys p (cov (bundle act α wt q π (triv Ψ (Unit → R)) ⊤) q) ⊤ .univ (id : Unit → Unit) fun γ _ => τ γ := by
    refine ⟨nil, T.ov.vc, fun γ a z => ?_, fun _ => rfl, fun s => (T.ov.null s).trans (by ext a; simp [funext_iff])
      , isTopologicalBasis_isClopen, fun _ _ _ _ => trivial, fun _ _ => ⟨.univ, isCompact_univ, by simp⟩,
      fun _ => continuous_const, fun _ => de⟩
    have : α γ.1⁻¹ z.2 = z.2 - τ γ := eq_sub_of_add_eq' ((congrFun (hα γ) _).symm.trans ((h.homeo γ).apply_symm_apply z.2))
    show wt γ • a (z.1, α γ.1⁻¹ z.2) = _
    rw [hw, one_smul, this]
  have es : transSite R (cov (bundle act α wt q π (triv Ψ (Unit → R)) ⊤) q).act τ |>.IsCocycle g tr :=
    ⟨⟨k.nil, k.dist, k.supp, by
      rintro _ ⟨γ, rfl⟩
      exact k.sym _ ⟨γ.1, Prod.ext rfl (Prod.ext (hα γ) (hw γ))⟩⟩, k.deg, k.closed⟩
  have t := aff.isTrace ad (fun _ => tr) (fun _ => es) (fun _ _ _ => .const _) fun _ => unit
  let ε : ((Unit → R) ⧸ vanish R R (.univ : Set Unit)) →ₗ[R] R := Submodule.liftQ _ (.proj ()) fun f m => m () trivial
  have inj (x) : ε x = 0 → x = 0 := Submodule.Quotient.induction_on _ x fun f z => (Submodule.Quotient.mk_eq_zero _).2 fun _ _ => z
  have cd := LinearMap.congr_fun (t.toIsCo.comp_desc ε)
  refine T.isEquiv_cap h.le h.ge (c₀ := fun s a => fibInt tr s a ()) ⟨t.toIsCo.post ε, fun s l a m => congrArg ε (t.deg s l a m),
    fun _ _ _ => trivial, fun s a m => ?_, fun x c z => t.inj x c (inj _ ((cd x).trans z)), fun r _ => ?_⟩
    (fun γ s a m => ?_) (h.isCocycle k).toIsCap fun s a m b _ => funext fun y =>
      integ_map (k.dist s trivial) (isSch_section_of_mem_tests m ()) (LinearMap.toSpanSingleton R W (b y))
  · have := congrArg ε (t.closed s a m)
    rwa [ArtinSoluble.Z.K.map_cob] at this
  · obtain ⟨x, c, hx⟩ := t.surj _ ⟨fun _ => r, trivial, rfl⟩
    exact ⟨x, c, (cd x).symm.trans (congrArg ε hx)⟩
  · by_cases l : s.length = g + 1
    · exact congrFun ((h.scalar.isCocycle k).eqv γ s l a m) ()
    · simp [fibInt, k.deg, l, integ]

theorem isEquiv [IsMulCommutative q.ker] (ad : IsAdic p e) (nil : IsNilpotent (p : R)) (sq : Surjective q) (Le : J → J → Prop)
    (ex : ∀ j, ∃ i, Le j (π i)) (inv : ∀ γ j j', Le j j' → Le (Ψ.act γ j) (Ψ.act γ j'))
    (up : ∀ r : J → J, (∀ j, Le j (r j)) → ∀ s, Ψ.sub s ≤ Ψ.sub (s.map r ++ s) ∧ Ψ.null s ≤ Ψ.null (s.map r ++ s))
    (k : (site act α wt).IsCocycle g tr) {τ : q.ker → Q} (de : IsDense p τ) (hα : ∀ γ : q.ker, α γ = (τ γ + ·)) (hw : ∀ γ : q.ker, wt γ = 1)
    (unit : ∃ (i : I) (t : Fin g → q.ker) (U : _), IsTest .univ U ∧ (∀ j, (τ (t j) + ·) '' U = U) ∧
      IsUnit (torus (fun γ : q.ker => act γ) i t (tr · U))) :
    Ch.IsEquiv R (-g) ((bundle act α wt q π Ψ 𝒮).cap Ψ π g (fibInt tr)) := by
  have v := h.base
  have st (γ) (j : Set.range π) : Ψ.act γ j.1 ∈ Set.range π := by
    obtain ⟨γ, rfl⟩ := sq γ
    obtain ⟨_, i, rfl⟩ := j
    exact ⟨_, h.eqv γ i⟩
  let Ω : Sys R L (Set.range π) (Y → W) := ⟨fun γ j => ⟨_, st γ j⟩, Ψ.ρ, fun s => Ψ.sub (s.map Subtype.val), fun s => Ψ.null (s.map Subtype.val)⟩
  have l (γ) (s : List (Set.range π)) : (s.map (Ω.act γ)).map Subtype.val = (s.map Subtype.val).map (Ψ.act γ) := by rw [List.map_map, List.map_map]; rfl
  have w : Ω.Valid := ⟨fun _ => Subtype.ext (v.act_one _), fun _ _ _ => Subtype.ext (v.act_mul _ _ _), fun γ j e => v.free γ j (congrArg Subtype.val e),
    v.lin, v.ρ_one, v.ρ_mul, fun _ _ ne u => v.sub_anti (mt List.map_eq_nil_iff.1 ne) (List.map_subset _ u),
    fun _ _ ne u => v.null_anti (mt List.map_eq_nil_iff.1 ne) (List.map_subset _ u),
    fun γ s a m => (congrArg Ψ.sub (l γ s)).ge (v.sub_act γ _ a m), fun γ s a m => (congrArg Ψ.null (l γ s)).ge (v.null_act γ _ a m)⟩
  obtain ⟨fr, hfr⟩ := v.exists_coord
  choose i hi using ex
  let r (j : J) := Ω.act (fr j) (Set.rangeFactorization π (i (Ψ.act (fr j)⁻¹ j)))
  replace up := up (Subtype.val ∘ r) fun j => by
    have := inv (fr j) _ _ (hi (Ψ.act (fr j)⁻¹ j))
    rwa [← v.act_mul, mul_inv_cancel, v.act_one] at this
  have a : Ω.IsMap Ψ id Subtype.val id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m, fun _ _ _ _ m => m⟩
  have sb (s : List J) : (s.map r).map Subtype.val ⊆ s.map (Subtype.val ∘ r) ++ s := by rw [List.map_map]; exact List.subset_append_left _ _
  have b : Ψ.IsMap Ω id r id := ⟨fun γ j => by simp only [r, hfr, w.act_mul, ← v.act_mul, mul_inv_rev, inv_mul_cancel_right, id],
    fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun s ne _ m => v.sub_anti (by simpa) (sb s) ((up s).1 m),
    fun s ne _ _ m => v.null_anti (by simpa) (sb s) ((up s).2 m)⟩
  have E := a.isEquiv_of_inverse b w v (fun _ => rfl) (fun _ => rfl) (fun s _ x m => by
    have e : (s.map (r ∘ Subtype.val) ++ s).map Subtype.val = (s.map Subtype.val).map (Subtype.val ∘ r) ++ s.map Subtype.val := by
      rw [List.map_append, List.map_map, List.map_map]; rfl
    exact ⟨rfl, (congrArg Ψ.sub e).ge ((up _).1 m), fun m => (congrArg Ψ.null e).ge ((up _).2 m)⟩) fun s _ x m => ⟨rfl, (up s).1 m, fun m => (up s).2 m⟩
  have h' : IsBundle act α q (Set.rangeFactorization π) Ω 𝒮 :=
    ⟨h.act_one, h.act_mul, h.free, h.one, h.mul, h.cont, fun _ _ => Subtype.ext (h.eqv _ _), w, h.stable, fun _ => h.le _, fun _ => h.ge _⟩
  have E' := h'.isEquiv_of_surjective ad nil sq Set.rangeFactorization_surjective k de hα hw unit
  have c := h'.isCocycle k
  have eq : bundle act α wt q (Set.rangeFactorization π) Ω 𝒮 = bundle act α wt q π Ψ 𝒮 := by
    simp only [bundle, Ω, List.map_map]; rfl
  rw [eq] at E' c
  suffices Ω.map Ψ Subtype.val id ∘ₗ (bundle act α wt q π Ψ 𝒮).cap Ω (Set.rangeFactorization π) g (fibInt tr) = Sys.cap _ Ψ π g (fibInt tr) by
    rw [← this]; exact (E.comp E').cast (add_zero _)
  refine hom_ext fun s _ x m => ?_
  rw [LinearMap.comp_apply, Sys.map, c.desc_cap h.valid w (a.isCo (isCo_of Ψ)) m, (h.isCocycle k).cap_of h.valid v m, cup, List.map_map]; rfl
end IsBundle
end ArtinAllFields.Cx.AffineBundleTrace
