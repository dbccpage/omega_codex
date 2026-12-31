import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.TraceComputation
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.ConstantTerm
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Semisimplification
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.MaximumPrinciple
import Gln.Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.HermitianMatricesLocalRing
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.Crystallinity
section
open scoped Classical
open Filter Polynomial
open UnitarySimilitudeShimura (trOn)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.StableSubspaces
variable {L V : Type} [Field L] [AddCommGroup V] [Module L V] {U W : Submodule L V} {T T' Y : Module.End L V}

def IsStableUnder₃ (U : Submodule L V) (T : Module.End L V) : Prop := ∀ x ∈ U, T x ∈ U
def CommuteOnSubmodule (U : Submodule L V) (T T' : Module.End L V) : Prop := ∀ x ∈ U, T (T' x) = T' (T x)
def res (U : Submodule L V) (T : Module.End L V) : Module.End L U :=
  if h : ∀ x ∈ U, T x ∈ U then T.restrict h else 0

theorem IsStableUnder₃.mul (h : IsStableUnder₃ U T) (h' : IsStableUnder₃ U T') : IsStableUnder₃ U (T * T') := fun x hx => h _ (h' x hx)
theorem IsStableUnder₃.one : IsStableUnder₃ U 1 := fun _ hx => hx
theorem IsStableUnder₃.pow (h : IsStableUnder₃ U T) (n : ℕ) : IsStableUnder₃ U (T ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact IsStableUnder₃.one
  | succ n ih => rw [pow_succ]; exact ih.mul h
theorem CommuteOnSubmodule.symm (h : CommuteOnSubmodule U T T') : CommuteOnSubmodule U T' T := fun x hx => (h x hx).symm
theorem CommuteOnSubmodule.mono (h : CommuteOnSubmodule U T T') (hW : W ≤ U) : CommuteOnSubmodule W T T' := fun x hx => h x (hW hx)
theorem CommuteOnSubmodule.of (h : Commute T T') : CommuteOnSubmodule U T T' := fun x _ => LinearMap.congr_fun h.eq x
theorem CommuteOnSubmodule.mul (h : CommuteOnSubmodule U T Y) (h' : CommuteOnSubmodule U T' Y) (s : IsStableUnder₃ U T') : CommuteOnSubmodule U (T * T') Y := fun x hx => by
  simp only [Module.End.mul_apply]; rw [h' x hx, h _ (s x hx)]

theorem trOn_res : trOn U T = LinearMap.trace L U (res U T) := by
  unfold trOn res; split_ifs <;> simp
theorem res_coe (h : IsStableUnder₃ U T) (x : U) : (res U T x : V) = T x := by
  unfold res; rw [dif_pos (show ∀ x ∈ U, T x ∈ U from h)]; rfl
theorem res_mul (h : IsStableUnder₃ U T) (h' : IsStableUnder₃ U T') : res U (T * T') = res U T * res U T' :=
  LinearMap.ext fun x => Subtype.ext (by
    rw [res_coe (h.mul h'), Module.End.mul_apply, Module.End.mul_apply, res_coe h, res_coe h'])
theorem res_cm (h : IsStableUnder₃ U T) (h' : IsStableUnder₃ U T') (c : CommuteOnSubmodule U T T') : Commute (res U T) (res U T') :=
  LinearMap.ext fun x => Subtype.ext (by
    simp only [Module.End.mul_apply, res_coe h, res_coe h', c x x.2])
theorem maxGenEigenspace_res (h : IsStableUnder₃ U T) (a : L) : (res U T).maxGenEigenspace a = (T.maxGenEigenspace a).comap U.subtype := by
  unfold res; rw [dif_pos (show ∀ x ∈ U, T x ∈ U from h)]
  exact Module.End.genEigenspace_restrict T U ⊤ a h
theorem maxGenEigenspace_restrict_eq_top (h : IsStableUnder₃ U T) {a : L} (hle : U ≤ T.maxGenEigenspace a) : (res U T).maxGenEigenspace a = ⊤ := by
  rw [maxGenEigenspace_res h]; exact top_le_iff.1 fun x _ => hle x.2

theorem trOn_comap (h : IsStableUnder₃ U T) (W : Submodule L V) : trOn (W.comap U.subtype) (res U T) = trOn (U ⊓ W) T := by
  by_cases hs : ∀ x ∈ U ⊓ W, T x ∈ U ⊓ W
  · have hs' : ∀ x ∈ W.comap U.subtype, res U T x ∈ W.comap U.subtype := fun x hx => by
      show (res U T x : V) ∈ W
      rw [res_coe h]; exact (hs x ⟨x.2, hx⟩).2
    let e : ↥(W.comap U.subtype) ≃ₗ[L] ↥(U ⊓ W) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [UnitarySimilitudeShimura.D.trOn_eq hs, UnitarySimilitudeShimura.D.trOn_eq hs', ← LinearMap.trace_conj' _ e]
    congr 1
    exact LinearMap.ext fun x => Subtype.ext (res_coe h _)
  · have hs' : ¬ ∀ x ∈ W.comap U.subtype, res U T x ∈ W.comap U.subtype := fun h' => hs fun x hx =>
      ⟨h x hx.1, by have := h' ⟨x, hx.1⟩ hx.2; rwa [Submodule.mem_comap, Submodule.subtype_apply, res_coe h] at this⟩
    unfold trOn; rw [dif_neg hs, dif_neg hs']

theorem isStableUnder_inf_maxGenEigenspace (hY : IsStableUnder₃ U Y) (hT : IsStableUnder₃ U T) (c : CommuteOnSubmodule U T Y) (a : L) : IsStableUnder₃ (U ⊓ T.maxGenEigenspace a) Y :=
  fun x hx => ⟨hY x hx.1, by
    have := Module.End.mapsTo_maxGenEigenspace_of_comm (res_cm hT hY c) a
    rw [maxGenEigenspace_res hT] at this
    have h2 : (res U Y ⟨x, hx.1⟩ : V) ∈ T.maxGenEigenspace a := this (x := ⟨x, hx.1⟩) hx.2
    rwa [res_coe hY] at h2⟩

variable {Λ : Type} {τ : Λ → Module.End L V}
theorem isStableUnder_inf_jointGenEigenspace (hY : IsStableUnder₃ U Y) (hT : ∀ x, IsStableUnder₃ U (τ x)) (c : ∀ x, CommuteOnSubmodule U Y (τ x)) (lam : Λ → L) :
    IsStableUnder₃ (U ⊓ gE τ lam) Y := fun x hx => ⟨hY x hx.1, (Submodule.mem_iInf _).2 fun i =>
  (isStableUnder_inf_maxGenEigenspace hY (hT i) (c i).symm (lam i) x ⟨hx.1, (Submodule.mem_iInf _).1 hx.2 i⟩).2⟩

theorem gE_res (hT : ∀ x, IsStableUnder₃ U (τ x)) (lam : Λ → L) :
    gE (fun x => res U (τ x)) lam = (gE τ lam).comap U.subtype := by
  simp only [gE, Submodule.comap_iInf, maxGenEigenspace_res (hT _)]

theorem prod_res (hT : ∀ x, IsStableUnder₃ U (τ x)) (m : List Λ) :
    IsStableUnder₃ U (m.map τ).prod ∧ (m.map fun x => res U (τ x)).prod = res U (m.map τ).prod := by
  induction m with
  | nil => exact ⟨IsStableUnder₃.one, LinearMap.ext fun x => Subtype.ext (res_coe IsStableUnder₃.one x).symm⟩
  | cons a m ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ⟨(hT a).mul ih.1, by rw [ih.2, res_mul (hT a) ih.1]⟩

theorem tr_ev (hT : ∀ x, IsStableUnder₃ U (τ x)) (hY : IsStableUnder₃ U Y) (μ : List Λ →₀ L) :
    LinearMap.trace L U (ev (fun x => res U (τ x)) μ * res U Y) =
      μ.sum fun m c => c * trOn U ((m.map τ).prod * Y) := by
  simp only [ev, Finsupp.sum, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(prod_res hT m).2, trOn_res, res_mul (prod_res hT m).1 hY]

theorem xA (h1 : X1) [IsAlgClosed L] {L' V' : Type} [Field L'] [AddCommGroup V'] [Module L' V'] (ι : L ≃+* L')
    {U' : Submodule L' V'} [FiniteDimensional L U] [FiniteDimensional L' U'] {τ' : Λ → Module.End L' V'}
    (lam : Λ → L) (hT : ∀ x, IsStableUnder₃ U (τ x)) (hT' : ∀ x, IsStableUnder₃ U' (τ' x)) (c : ∀ x y, CommuteOnSubmodule U (τ x) (τ y))
    (c' : ∀ x y, CommuteOnSubmodule U' (τ' x) (τ' y)) {Y : ℕ → Module.End L V} {Y' : ℕ → Module.End L' V'} (hY : ∀ r, IsStableUnder₃ U (Y r))
    (hY' : ∀ r, IsStableUnder₃ U' (Y' r)) (cY : ∀ r x, CommuteOnSubmodule U (Y r) (τ x)) (cY' : ∀ r x, CommuteOnSubmodule U' (Y' r) (τ' x)) {κ : L'}
    (H : ∀ m : List Λ, ∀ᶠ r in atTop, ι (trOn U ((m.map τ).prod * Y r)) = κ * trOn U' ((m.map τ').prod * Y' r)) :
    ∀ᶠ r in atTop, ι (trOn (U ⊓ gE τ lam) (Y r)) = κ * trOn (U' ⊓ gE τ' fun x => ι (lam x)) (Y' r) := by
  obtain ⟨μ, e, e'⟩ := h1 L L' ι Λ U U' (fun x => res U (τ x)) (fun x => res U' (τ' x)) lam
    (fun x y => res_cm (hT x) (hT y) (c x y)) fun x y => res_cm (hT' x) (hT' y) (c' x y)
  filter_upwards [(eventually_all_finset μ.support).2 fun m _ => H m] with r hr
  have a := e _ fun x => res_cm (hY r) (hT x) (cY r x)
  have a' := e' _ fun x => res_cm (hY' r) (hT' x) (cY' r x)
  rw [gE_res hT, trOn_comap (hY r), tr_ev hT (hY r)] at a
  rw [gE_res hT', trOn_comap (hY' r), tr_ev hT' (hY' r), Finsupp.sum_mapRange_index (by simp)] at a'
  rw [← a, ← a', Finsupp.sum, Finsupp.sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_mul, hr m hm]; ring

theorem isStableUnder_nw_and_res_nw {S N : Module.End L V} (hS : IsStableUnder₃ U S) (hN : IsStableUnder₃ U N) :
    ∀ r, IsStableUnder₃ U (nw S N r) ∧ res U (nw S N r) = nw (res U S) (res U N) r
  | 0 => by
    have h : IsStableUnder₃ U (nw S N 0) := fun x hx => by
      simp only [nw, Module.End.ofNat_apply]; exact nsmul_mem hx _
    exact ⟨h, LinearMap.ext fun x => Subtype.ext (by rw [res_coe h]; simp [nw])⟩
  | 1 => ⟨hS, rfl⟩
  | r + 2 => by
    have a := isStableUnder_nw_and_res_nw hS hN r
    have b := isStableUnder_nw_and_res_nw hS hN (r + 1)
    have h : IsStableUnder₃ U (nw S N (r + 2)) := fun x hx => U.sub_mem (hS _ (b.1 x hx)) (hN _ (a.1 x hx))
    refine ⟨h, LinearMap.ext fun x => Subtype.ext ?_⟩
    rw [res_coe h]
    simp only [nw, LinearMap.sub_apply, Module.End.mul_apply, ← a.2, ← b.2, Submodule.coe_sub, res_coe hS,
      res_coe hN, res_coe a.1, res_coe b.1]

theorem nw_congr_on_stable {S N S' N' : Module.End L V} (hS : IsStableUnder₃ U S) (hN : IsStableUnder₃ U N) (e : ∀ x ∈ U, S' x = S x)
    (e' : ∀ x ∈ U, N' x = N x) : ∀ r, ∀ x ∈ U, nw S' N' r x = nw S N r x
  | 0, _, _ => rfl
  | 1, x, hx => e x hx
  | r + 2, x, hx => by
    simp only [nw, LinearMap.sub_apply, Module.End.mul_apply]
    rw [nw_congr_on_stable hS hN e e' r x hx, nw_congr_on_stable hS hN e e' (r + 1) x hx, e _ ((isStableUnder_nw_and_res_nw hS hN _).1 x hx),
      e' _ ((isStableUnder_nw_and_res_nw hS hN _).1 x hx)]

theorem cm_nw {S N : Module.End L V} (hS : IsStableUnder₃ U S) (hN : IsStableUnder₃ U N) (c : CommuteOnSubmodule U S Y) (c' : CommuteOnSubmodule U N Y) :
    ∀ r, CommuteOnSubmodule U (nw S N r) Y
  | 0 => fun x _ => by simp [nw]
  | 1 => c
  | r + 2 => fun x hx => by
    have a := c.mul (cm_nw hS hN c c' (r + 1)) (isStableUnder_nw_and_res_nw hS hN _).1 x hx
    have b := c'.mul (cm_nw hS hN c c' r) (isStableUnder_nw_and_res_nw hS hN _).1 x hx
    simp only [nw, LinearMap.sub_apply, map_sub, a, b]

variable [IsAlgClosed L] [CharZero L] [FiniteDimensional L U]
theorem trace_mul_eq_eigenvalue_mul (h2 : X2) (hT : IsStableUnder₃ U T) (hY : IsStableUnder₃ U Y) {a : L} (hle : U ≤ T.maxGenEigenspace a) (c : CommuteOnSubmodule U T Y) :
    trOn U (T * Y) = a * trOn U Y := by
  rw [trOn_res, trOn_res, res_mul hT hY]
  exact (h2 L U).1 _ _ a (maxGenEigenspace_restrict_eq_top hT hle) (res_cm hT hY c)

theorem xC (h2 : X2) {S N : Module.End L V} (hS : IsStableUnder₃ U S) (hN : IsStableUnder₃ U N) (hY : IsStableUnder₃ U Y) {b₁ b₂ : L}
    (e : U ≤ S.maxGenEigenspace (b₁ + b₂)) (e' : U ≤ N.maxGenEigenspace (b₁ * b₂)) (c : CommuteOnSubmodule U S N) (c₁ : CommuteOnSubmodule U S Y)
    (c₂ : CommuteOnSubmodule U N Y) (r : ℕ) : trOn U (Y * nw S N r) = (b₁ ^ r + b₂ ^ r) * trOn U Y := by
  rw [trOn_res, trOn_res, res_mul hY (isStableUnder_nw_and_res_nw hS hN r).1, (isStableUnder_nw_and_res_nw hS hN r).2]
  exact (h2 L U).2.1 _ _ _ _ _ r (maxGenEigenspace_restrict_eq_top hS e) (maxGenEigenspace_restrict_eq_top hN e') (res_cm hS hN c) (res_cm hS hY c₁)
    (res_cm hN hY c₂)

theorem xD (h2 : X2) {Θ Z : Module.End L V} (hΘ : IsStableUnder₃ U Θ) (hZ : IsStableUnder₃ U Z) (hY : IsStableUnder₃ U Y) {c z : L} (hc : c ≠ 0)
    (e : U ≤ Z.maxGenEigenspace z) (c₁ : CommuteOnSubmodule U Θ Z) (c₂ : CommuteOnSubmodule U Y Θ)
    (hi : ∀ x ∈ U, Z x = z • x → Θ (Θ x) = c • Θ x) :
    trOn U (Θ * Y) = c * trOn (U ⊓ Θ.maxGenEigenspace c) Y := by
  rw [trOn_res, res_mul hΘ hY, ← trOn_comap hY, ← maxGenEigenspace_res hΘ]
  refine ((h2 L U).2.2.1 _ _ c z hc (maxGenEigenspace_restrict_eq_top hZ e) (res_cm hΘ hZ c₁) fun x hx => Subtype.ext ?_).1 _
    (res_cm hY hΘ c₂)
  have := congrArg Subtype.val hx
  rw [res_coe hZ] at this
  simp only [res_coe hΘ, Submodule.coe_smul]
  exact hi x x.2 this

theorem pow_inj {p q : ℂ[X]} (hp : p.Monic) (hq : q.Monic) {n : ℕ} (hn : 0 < n) (h : p ^ n = q ^ n) : p = q :=
  eq_of_monic_of_associated hp hq (associated_of_dvd_dvd
    ((IsIntegrallyClosed.pow_dvd_pow_iff hn.ne').1 h.dvd) ((IsIntegrallyClosed.pow_dvd_pow_iff hn.ne').1 h.symm.dvd))
end HilbertGaloisRepresentation.StableSubspaces
end
end
section
open scoped Classical
open Filter
open UnitarySimilitudeShimura (HFn hk conv subgroupFixedVectors trOn)
open UnitarySimilitudeShimura.Hk UnitarySimilitudeShimura.D UnitarySimilitudeShimura.LocalHeckeLift
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.StableSubspaces
section ind
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {c : Γ} {n : ℤ} {φ : Γ → ℤ}
def ind (K : Subgroup Γ) (n : ℤ) (c : Γ) (g : Γ) : ℤ := if c⁻¹ * g ∈ K then n else 0
def NormalizesSubgroup₂ (K : Subgroup Γ) (c : Γ) : Prop := ∀ k, c * k * c⁻¹ ∈ K ↔ k ∈ K
theorem NormalizesSubgroup₂.of (hc : c ∈ Subgroup.center Γ) : NormalizesSubgroup₂ K c := fun k => by
  rw [← Subgroup.mem_center_iff.1 hc k, mul_inv_cancel_right]
theorem ind_out (δ : Γ ⧸ K) (h : δ ≠ (c : Γ ⧸ K)) : ind K n c δ.out = 0 := if_neg fun e => h (by
  rw [← QuotientGroup.out_eq' δ, eq_comm, QuotientGroup.eq]; exact e)
theorem ind_c : ind K n c (c : Γ ⧸ K).out = n := if_pos (by
  rw [← QuotientGroup.eq, QuotientGroup.out_eq'])
theorem heckeFunction_indicator (h : NormalizesSubgroup₂ K c) : HFn K (ind K n c) := by
  refine ⟨fun a ha g => ⟨if_congr ?_ rfl rfl, if_congr ?_ rfl rfl⟩, (Set.finite_singleton (c : Γ ⧸ K)).subset fun δ hδ => ?_⟩
  · have : c⁻¹ * a * c ∈ K := (h _).1 (by simpa [mul_assoc] using ha)
    rw [show c⁻¹ * (a * g) = c⁻¹ * a * c * (c⁻¹ * g) by group, K.mul_mem_cancel_left this]
  · rw [← mul_assoc, K.mul_mem_cancel_right ha]
  · by_contra e; exact hδ (ind_out δ e)
theorem conv_ind_l (hφ : HFn K φ) (g : Γ) : conv K (ind K n c) φ g = n * φ (c⁻¹ * g) := by
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul K c
  rw [conv, finsum_eq_single _ (c : Γ ⧸ K) fun δ h => by rw [ind_out δ h, zero_mul], ind_c, e, mul_inv_rev,
    mul_assoc, (hφ.1 _ (inv_mem a.2) _).1]
theorem conv_ind_r (h : NormalizesSubgroup₂ K c) (hφ : HFn K φ) (g : Γ) : conv K φ (ind K n c) g = n * φ (g * c⁻¹) := by
  have e : ∀ δ : Γ ⧸ K, c⁻¹ * (δ.out⁻¹ * g) ∈ K ↔ δ = ((g * c⁻¹ : Γ) : Γ ⧸ K) := fun δ => by
    rw [← h]
    conv_rhs => rw [← QuotientGroup.out_eq' δ, QuotientGroup.eq]
    rw [show c * (c⁻¹ * (δ.out⁻¹ * g)) * c⁻¹ = δ.out⁻¹ * (g * c⁻¹) by group]
  rw [conv, finsum_eq_single _ ((g * c⁻¹ : Γ) : Γ ⧸ K) fun δ h => by rw [ind, if_neg (mt (e δ).1 h), mul_zero],
    ind, if_pos ((e _).2 rfl), out_r (fun g k hk => (hφ.1 k hk g).2), mul_comm]
theorem hecke_indicator_apply {R V : Type} [Field R] [AddCommGroup V] [Module R V] {ρ : Γ →* Module.End R V} {x : V}
    (hx : x ∈ subgroupFixedVectors K ρ) : hk K ρ (ind K n c) x = n • ρ c x := by
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul K c
  rw [hk_apply_eq_sum_of_support_subset _ {(c : Γ ⧸ K)} fun δ h => ind_out δ (by simpa using h), Finset.sum_singleton, ind_c, e,
    fix_mul hx _ a.2]
theorem conj_inv (h : NormalizesSubgroup₂ K c) (hφ : HFn K φ) (hc : ∀ ψ, HFn K ψ → conv K φ ψ = conv K ψ φ) (g : Γ) :
    φ (c * g * c⁻¹) = φ g := by
  have := congrFun (hc _ (heckeFunction_indicator (n := 1) h)) (c * g)
  rwa [conv_ind_l hφ, conv_ind_r h hφ, one_mul, one_mul, inv_mul_cancel_left] at this
def centralIndicator (K : Subgroup Γ) (n : ℤ) (hc : c ∈ Subgroup.center Γ) : CF K :=
  ⟨ind K n c, heckeFunction_indicator (.of hc), fun ψ hψ => funext fun g => by
    rw [conv_ind_l hψ, conv_ind_r (.of hc) hψ, Subgroup.mem_center_iff.1 (inv_mem hc) g]⟩
def centralShift (hc : c ∈ Subgroup.center Γ) (φ : CF K) : CF K :=
  ⟨conv K (ind K 1 c) φ.1, conv_heckeFunction (heckeFunction_indicator (.of hc)) φ.2.1, fun ψ hψ => funext fun g => by
    have e : conv K (ind K 1 c) φ.1 = fun x => φ.1 (c⁻¹ * x) := funext fun x => by rw [conv_ind_l φ.2.1, one_mul]
    have h2 : conv K ψ (fun x => φ.1 (c⁻¹ * x)) g = conv K ψ φ.1 (c⁻¹ * g) := finsum_congr fun δ => by
      show _ * φ.1 (c⁻¹ * (δ.out⁻¹ * g)) = _
      rw [← mul_assoc c⁻¹, ← Subgroup.mem_center_iff.1 (inv_mem hc) δ.out⁻¹, mul_assoc]
    rw [e, h2, ← φ.2.2 ψ hψ]
    refine (fs_left (f := fun δ => φ.1 (c⁻¹ * δ) * ψ (δ⁻¹ * g)) c fun x k hk => ?_).symm.trans
      (finsum_congr fun δ => by simp [mul_assoc])
    simp only [← mul_assoc c⁻¹, (φ.2.1.1 k hk _).2, mul_inv_rev, mul_assoc k⁻¹, (hψ.1 _ (inv_mem hk) _).1]⟩
end ind
variable {H : Type} [Group H] {K : Subgroup H} {L V : Type} [Field L] [AddCommGroup V] [Module L V]
  {ρ : H →* Module.End L V} {Z Y Y' : Module.End L V} {U : Submodule L V}
def tau (K : Subgroup H) (ρ : H →* Module.End L V) (Z : Module.End L V) : Option (CF K) → Module.End L V
  | none => Z
  | some φ => hk K ρ φ.1
structure Sys (K : Subgroup H) (ρ : H →* Module.End L V) (Z : Module.End L V) (U : Submodule L V) : Prop where
  fix : U ≤ subgroupFixedVectors K ρ
  st : ∀ φ, HFn K φ → IsStableUnder₃ U (hk K ρ φ)
  sz : IsStableUnder₃ U Z
  cz : CommutesWithGroup ρ Z
def Ok (K : Subgroup H) (ρ : H →* Module.End L V) (Z : Module.End L V) (U : Submodule L V) (Y : Module.End L V) :
    Prop := IsStableUnder₃ U Y ∧ ∀ x, CommuteOnSubmodule U Y (tau K ρ Z x)
theorem Ok.mul (h : Ok K ρ Z U Y) (h' : Ok K ρ Z U Y') : Ok K ρ Z U (Y * Y') :=
  ⟨h.1.mul h'.1, fun x => (h.2 x).mul (h'.2 x) h'.1⟩
theorem Ok.of (s : IsStableUnder₃ U Y) (c : CommutesWithGroup ρ Y) (z : Commute Y Z) : Ok K ρ Z U Y :=
  ⟨s, fun x => match x with
    | none => .of z
    | some φ => .of (c.hk φ.2.1)⟩
theorem Sys.ok (S : Sys K ρ Z U) : ∀ x, Ok K ρ Z U (tau K ρ Z x)
  | none => .of S.sz S.cz (.refl _)
  | some φ => ⟨S.st _ φ.2.1, fun y => match y with
    | none => .of (Commute.symm (S.cz.hk φ.2.1))
    | some ψ => fun x hx => by
      show hk K ρ φ.1 (hk K ρ ψ.1 x) = hk K ρ ψ.1 (hk K ρ φ.1 x)
      rw [← heckeOperator_conv φ.2.1 ψ.2.1 (S.fix hx), φ.2.2 _ ψ.2.1, heckeOperator_conv ψ.2.1 φ.2.1 (S.fix hx)]⟩
theorem Ok.stable_inf_genEigenspace (S : Sys K ρ Z U) (h : Ok K ρ Z U Y) (lam : Option (CF K) → L) : IsStableUnder₃ (U ⊓ gE (tau K ρ Z) lam) Y :=
  isStableUnder_inf_jointGenEigenspace h.1 (fun x => (S.ok x).1) h.2 lam
def mφ (K : Subgroup H) : List (Option (CF K)) → H → ℤ
  | [] => heckeAlgebraUnit K
  | none :: m => mφ K m
  | some φ :: m => conv K φ.1 (mφ K m)
def mj (K : Subgroup H) : List (Option (CF K)) → ℕ
  | [] => 0
  | none :: m => mj K m + 1
  | some _ :: m => mj K m
theorem heckeFunction_monomial : ∀ m, HFn K (mφ K m)
  | [] => heckeFunction_heckeAlgebraUnit
  | none :: m => heckeFunction_monomial m
  | some φ :: m => conv_heckeFunction φ.2.1 (heckeFunction_monomial m)
theorem Sys.prod (S : Sys K ρ Z U) : ∀ m, ∀ x ∈ U,
    (List.map (tau K ρ Z) m).prod x = hk K ρ (mφ K m) ((Z ^ mj K m) x)
  | [], x, hx => (heckeOperator_heckeAlgebraUnit (S.fix hx)).symm
  | none :: m, x, hx => by
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, S.prod m x hx, mφ, mj, pow_succ', Module.End.mul_apply]
    exact LinearMap.congr_fun (S.cz.hk (heckeFunction_monomial m)) _
  | some φ :: m, x, hx => by
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, S.prod m x hx, mφ, mj,
      heckeOperator_conv φ.2.1 (heckeFunction_monomial m) (S.fix (S.sz.pow _ x hx))]
    rfl
theorem Sys.key (S : Sys K ρ Z U) (D E : CF K) (m) (hY : IsStableUnder₃ U (Y * Y')) :
    trOn U ((List.map (tau K ρ Z) m).prod * (tau K ρ Z (some D) * (tau K ρ Z (some D) * (tau K ρ Z (some E) *
      (Y * Y'))))) =
    trOn U (hk K ρ (conv K (conv K (mφ K m) (conv K D.1 D.1)) E.1) * Z ^ mj K m * Y * Y') := by
  refine trOn_congr fun x hx => ?_
  have h0 := hY x hx
  have hD := D.2.1
  have hE := E.2.1
  have h1 := S.sz.pow (mj K m) _ h0
  have c : ∀ φ, HFn K φ → ∀ y, (Z ^ mj K m) (hk K ρ φ y) = hk K ρ φ ((Z ^ mj K m) y) := fun φ h y =>
    LinearMap.congr_fun ((S.cz.pow _).hk h) y
  simp only [Module.End.mul_apply, tau] at h0 h1 ⊢
  rw [S.prod m _ (S.st _ hD _ (S.st _ hD _ (S.st _ hE _ h0))), c _ hD, c _ hD, c _ hE,
    heckeOperator_conv (conv_heckeFunction (heckeFunction_monomial m) (conv_heckeFunction hD hD)) hE (S.fix h1),
    heckeOperator_conv (heckeFunction_monomial m) (conv_heckeFunction hD hD) (S.fix (S.st _ hE _ h1)), heckeOperator_conv hD hD (S.fix (S.st _ hE _ h1))]
theorem inf_jointGenEigenspace_le_maxGenEigenspace (lam : Option (CF K) → L) (x) : U ⊓ gE (tau K ρ Z) lam ≤ (tau K ρ Z x).maxGenEigenspace (lam x) :=
  inf_le_right.trans (iInf_le _ x)
variable [IsAlgClosed L] [CharZero L] [FiniteDimensional L U]
theorem Sys.tr (S : Sys K ρ Z U) (h2 : X2) (h : Ok K ρ Z U Y) (lam : Option (CF K) → L) (x) :
    trOn (U ⊓ gE (tau K ρ Z) lam) (tau K ρ Z x * Y) = lam x * trOn (U ⊓ gE (tau K ρ Z) lam) Y :=
  haveI := Submodule.finiteDimensional_of_le (inf_le_left : U ⊓ gE (tau K ρ Z) lam ≤ U)
  trace_mul_eq_eigenvalue_mul h2 ((S.ok x).stable_inf_genEigenspace S lam) (h.stable_inf_genEigenspace S lam) (inf_jointGenEigenspace_le_maxGenEigenspace lam x) ((h.2 x).symm.mono inf_le_left)

theorem main (h1 : X1) (h2 : X2) (ι : L ≃+* ℂ) (S : Sys K ρ Z U) {V' : Type} [AddCommGroup V'] [Module ℂ V']
    {ρ' : H →* Module.End ℂ V'} {Z' P : Module.End ℂ V'} {U' : Submodule ℂ V'} [FiniteDimensional ℂ U']
    (S' : Sys K ρ' Z' U') (lam : Option (CF K) → ℂ) {Θ : Module.End L V} {c : L} (hc : c ≠ 0)
    (hΘ : Ok K ρ Z U Θ) (hi : ∀ x ∈ U, Z x = ι.symm (lam none) • x → Θ (Θ x) = c • Θ x) (hP : Ok K ρ' Z' U' P)
    (htr : trOn (U' ⊓ gE (tau K ρ' Z') lam) P ≠ 0) (D E φS φN : CF K) (hD : lam (some D) ≠ 0)
    (hE : lam (some E) ≠ 0) {b₁ b₂ κ : ℂ} (hS : lam (some φS) = b₁ + b₂) (hN : lam (some φN) = b₁ * b₂) (hκ : κ ≠ 0)
    {F : ℕ → Module.End L V} (hF : ∀ r, Ok K ρ Z U (F r)) (cF : ∀ r, CommuteOnSubmodule U (F r) Θ)
    (HH : ∀ φ, HFn K φ → ∀ j : ℕ, ∀ᶠ r in atTop,
      ι (trOn U (hk K ρ (conv K (conv K φ (conv K D.1 D.1)) E.1) * Z ^ j * Θ * F r)) =
        κ * trOn U' (hk K ρ' (conv K (conv K φ (conv K D.1 D.1)) E.1) * Z' ^ j * P *
          nw (hk K ρ' φS.1) (hk K ρ' φN.1) r)) :
    ∃ m : L, m ≠ 0 ∧ ∀ᶠ r in atTop, trOn (U ⊓ gE (tau K ρ Z) (fun x => ι.symm (lam x)) ⊓ Θ.maxGenEigenspace c)
      (F r) = m * (ι.symm b₁ ^ r + ι.symm b₂ ^ r) := by
  have oS := S'.ok (some φS)
  have oN := S'.ok (some φN)
  have on : ∀ r, Ok K ρ' Z' U' (nw (hk K ρ' φS.1) (hk K ρ' φN.1) r) := fun r =>
    ⟨(isStableUnder_nw_and_res_nw oS.1 oN.1 r).1, fun x => cm_nw oS.1 oN.1 (oS.2 x) (oN.2 x) r⟩
  have a := fun r => hΘ.mul (hF r)
  have a' := fun r => hP.mul (on r)
  have b := fun r => (S.ok (some D)).mul ((S.ok (some D)).mul ((S.ok (some E)).mul (a r)))
  have b' := fun r => (S'.ok (some D)).mul ((S'.ok (some D)).mul ((S'.ok (some E)).mul (a' r)))
  have h := xA h1 ι (fun x => ι.symm (lam x)) (fun x => (S.ok x).1) (fun x => (S'.ok x).1) (fun x => (S.ok x).2)
    (fun x => (S'.ok x).2) (fun r => (b r).1) (fun r => (b' r).1) (fun r => (b r).2) (fun r => (b' r).2) (κ := κ)
    fun m => (HH _ (heckeFunction_monomial m) (mj K m)).mono fun r hr => by rw [S.key D E m (a r).1, S'.key D E m (a' r).1, hr]
  simp only [RingEquiv.apply_symm_apply] at h
  refine ⟨ι.symm (κ * trOn (U' ⊓ gE (tau K ρ' Z') lam) P) / c,
    div_ne_zero (by simpa using ⟨hκ, htr⟩) hc, h.mono fun r hr => ?_⟩
  have := Submodule.finiteDimensional_of_le (inf_le_left : U ⊓ gE (tau K ρ Z) (fun x => ι.symm (lam x)) ≤ U)
  have := Submodule.finiteDimensional_of_le (inf_le_left : U' ⊓ gE (tau K ρ' Z') lam ≤ U')
  rw [S.tr h2 ((S.ok _).mul ((S.ok _).mul (a r))), S.tr h2 ((S.ok _).mul (a r)), S.tr h2 (a r),
    S'.tr h2 ((S'.ok _).mul ((S'.ok _).mul (a' r))), S'.tr h2 ((S'.ok _).mul (a' r)), S'.tr h2 (a' r),
    xD h2 (hΘ.stable_inf_genEigenspace S _) ((S.ok none).stable_inf_genEigenspace S _) ((hF r).stable_inf_genEigenspace S _) hc (inf_jointGenEigenspace_le_maxGenEigenspace (fun x => ι.symm (lam x)) none) ((hΘ.2 none).mono inf_le_left)
      ((cF r).mono inf_le_left) fun x hx => hi x hx.1,
    xC h2 (S := hk K ρ' φS.1) (N := hk K ρ' φN.1) (oS.stable_inf_genEigenspace S' lam) (oN.stable_inf_genEigenspace S' lam) (hP.stable_inf_genEigenspace S' lam) (hS ▸ inf_jointGenEigenspace_le_maxGenEigenspace lam (some φS)) (hN ▸ inf_jointGenEigenspace_le_maxGenEigenspace lam (some φN))
      ((oS.2 (some φN)).mono inf_le_left) ((hP.2 (some φS)).symm.mono inf_le_left)
      ((hP.2 (some φN)).symm.mono inf_le_left)] at hr
  apply ι.injective
  have hc' : ι c ≠ 0 := by simpa using hc
  simp only [map_mul, map_div₀, map_add, map_pow, RingEquiv.apply_symm_apply] at hr ⊢
  field_simp
  apply mul_left_cancel₀ (mul_ne_zero hD (mul_ne_zero hD hE))
  linear_combination hr
end HilbertGaloisRepresentation.StableSubspaces
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
open UnitarySimilitudeShimura (HFn hk conv subgroupFixedVectors trOn Over CrisBox)
open UnitarySimilitudeShimura.Hk UnitarySimilitudeShimura.D UnitarySimilitudeShimura.LocalHeckeLift
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.StableSubspaces
section bc
variable {Γ F V : Type} (L : Type) [Group Γ] [Field F] [Field L] [Algebra F L] [AddCommGroup V] [Module F V]
  {K : Subgroup Γ} {U : Submodule F V} {T T' : Module.End F V}
def bR (ρ : Γ →* Module.End F V) : Γ →* Module.End L (L ⊗[F] V) where
  toFun g := (ρ g).baseChange L
  map_one' := by rw [map_one]; exact LinearMap.baseChange_id
  map_mul' a b := by rw [map_mul]; exact LinearMap.baseChange_mul _ _
theorem hecke_baseChange (ρ : Γ →* Module.End F V) {φ : Γ → ℤ} (h : HFn K φ) :
    hk K (bR L ρ) φ = (hk K ρ φ).baseChange L := by
  rw [hk_eq h, hk_eq h]
  exact ((map_sum (Module.End.baseChangeHom F L V) _ _).trans
    (Finset.sum_congr rfl fun δ _ => map_zsmul _ _ _)).symm
theorem baseChange_subtype_eq_subtype_restrict (h : IsStableUnder₃ U T) (t : L ⊗[F] U) :
    T.baseChange L (U.subtype.baseChange L t) = U.subtype.baseChange L ((T.restrict h).baseChange L t) := by
  have h1 : T ∘ₗ U.subtype = U.subtype ∘ₗ T.restrict h := rfl
  have h2 := congrArg (LinearMap.baseChange L) h1
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h2
  exact LinearMap.congr_fun h2 t
theorem isStableUnder_baseChange (h : IsStableUnder₃ U T) : IsStableUnder₃ (U.baseChange L) (T.baseChange L) := by
  rintro _ ⟨t, rfl⟩
  exact ⟨_, (baseChange_subtype_eq_subtype_restrict L h t).symm⟩
theorem baseChange_eqOn_of_eqOn (h : ∀ x ∈ U, T x = T' x) : ∀ x ∈ U.baseChange L, T.baseChange L x = T'.baseChange L x := by
  rintro _ ⟨t, rfl⟩
  have h1 : T ∘ₗ U.subtype = T' ∘ₗ U.subtype := LinearMap.ext fun x => h x x.2
  have h2 := congrArg (LinearMap.baseChange L) h1
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h2
  exact LinearMap.congr_fun h2 t
theorem baseChange_le_fixedVectors {ρ : Γ →* Module.End F V} (h : U ≤ subgroupFixedVectors K ρ) : U.baseChange L ≤ subgroupFixedVectors K (bR L ρ) := fun x hx =>
  mem_subgroupFixedVectors₂.2 fun a ha => (baseChange_eqOn_of_eqOn L (T' := LinearMap.id) (fun y hy => mem_subgroupFixedVectors₂.1 (h hy) a ha) x hx).trans
    (by rw [LinearMap.baseChange_id]; rfl)
theorem finiteDimensional_submodule_baseChange [FiniteDimensional F U] : FiniteDimensional L (U.baseChange L) :=
  inferInstanceAs (Module.Finite L (LinearMap.range (U.subtype.baseChange L)))
theorem traceOn_baseChange [FiniteDimensional F U] (h : IsStableUnder₃ U T) :
    trOn (U.baseChange L) (T.baseChange L) = algebraMap F L (trOn U T) := by
  have hj : Function.Injective (U.subtype.baseChange L) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  let e : (L ⊗[F] U) ≃ₗ[L] U.baseChange L := LinearEquiv.ofInjective _ hj
  rw [trOn_eq (isStableUnder_baseChange L h), trOn_eq h, ← LinearMap.trace_baseChange, ← LinearMap.trace_conj' (N := U.baseChange L) _ e]
  congr 1
  refine LinearMap.ext fun x => ?_
  obtain ⟨t, rfl⟩ := e.surjective x
  refine Subtype.ext ?_
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
  exact baseChange_subtype_eq_subtype_restrict L h t
theorem commute_baseChange (h : Commute T T') : Commute (T.baseChange L) (T'.baseChange L) :=
  h.map (Module.End.baseChangeHom F L V)
end bc
section th
variable {A L V : Type} [Group A] [Field L] [AddCommGroup V] [Module L V] {K : Subgroup A}
def th (K : Subgroup A) (ρ : A →* Module.End L V) (f : A → L) : Module.End L V := ∑ᶠ δ : A ⧸ K, f δ.out • ρ δ.out
theorem th_eq (ρ : A →* Module.End L V) (f : A → L) (S : Finset (A ⧸ K)) (h : ∀ δ, f δ.out ≠ 0 → δ ∈ S) :
    th K ρ f = ∑ δ ∈ S, f δ.out • ρ δ.out :=
  finsum_eq_sum_of_support_subset _ fun δ hδ => h δ fun e => hδ (by simp only [e, zero_smul])
theorem th_idem (ι : L ≃+* ℂ) {f : A → ℂ} (hf : IsComplexHeckeFunction K f) {u : A} {z c : ℂ}
    (h : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : A →* Module.End ℂ V) (x : V),
      (∀ a ∈ K, ρ a x = x) → ρ u x = z • x → complexHeckeOperator K ρ f (complexHeckeOperator K ρ f x) = c • complexHeckeOperator K ρ f x)
    (ρ : A →* Module.End L V) {x : V} (hx : ∀ a ∈ K, ρ a x = x) (hu : ρ u x = ι.symm z • x) :
    th K ρ (fun a => ι.symm (f a)) (th K ρ (fun a => ι.symm (f a)) x) =
      ι.symm c • th K ρ (fun a => ι.symm (f a)) x := by
  let _ : Module ℂ V := Module.compHom V ι.symm.toRingHom
  let ρ' : A →* Module.End ℂ V :=
    { toFun := fun a => ⟨(ρ a).toAddHom, fun c y => (ρ a).map_smul (ι.symm c) y⟩
      map_one' := LinearMap.ext fun y => LinearMap.congr_fun (map_one ρ) y
      map_mul' := fun a b => LinearMap.ext fun y => LinearMap.congr_fun (map_mul ρ a b) y }
  have e : ∀ y, th K ρ (fun a => ι.symm (f a)) y = complexHeckeOperator K ρ' f y := fun y => by
    rw [th_eq ρ _ hf.2.toFinset fun δ e => hf.2.mem_toFinset.2 (by simpa using e)]
    refine Eq.trans ?_ (LinearMap.congr_fun (th_eq ρ' f hf.2.toFinset fun δ e => hf.2.mem_toFinset.2 e) y).symm
    rw [LinearMap.sum_apply, LinearMap.sum_apply]; rfl
  rw [e, e]
  exact h V ρ' x hx hu
theorem th_comm {ρ : A →* Module.End L V} {f : A → L} (hf : {δ : A ⧸ K | f δ.out ≠ 0}.Finite) {Y : Module.End L V}
    (h : CommutesWithGroup ρ Y) : Commute (th K ρ f) Y := by
  rw [th_eq ρ f hf.toFinset fun δ e => hf.mem_toFinset.2 e]
  exact Commute.sum_left _ _ _ fun δ _ => (Commute.symm (h δ.out)).smul_left _
theorem th_fix {ρ : A →* Module.End L V} {f : A → L} (hf : {δ : A ⧸ K | f δ.out ≠ 0}.Finite)
    (hl : ∀ a ∈ K, ∀ g, f (a * g) = f g ∧ f (g * a) = f g) {x : V} (hx : x ∈ subgroupFixedVectors K ρ) : th K ρ f x ∈ subgroupFixedVectors K ρ := by
  have e : ∀ b, ρ b (th K ρ f x) = ∑ᶠ δ : A ⧸ K, f δ.out • ρ (b * δ.out) x := fun b => by
    rw [th_eq ρ f hf.toFinset fun δ e => hf.mem_toFinset.2 e, LinearMap.sum_apply, map_sum,
      finsum_eq_sum_of_support_subset (s := hf.toFinset) _ fun δ hδ =>
        hf.mem_toFinset.2 fun e => hδ (by simp only [e, zero_smul])]
    simp
  refine mem_subgroupFixedVectors₂.2 fun a ha => ?_
  have e1 := e 1
  rw [map_one, Module.End.one_apply] at e1
  rw [e, e1, ← fs_left (f := fun g => f g • ρ (1 * g) x) a fun g k hk => by
    simp only [(hl k hk g).2, one_mul, fix_mul hx g hk]]
  simp only [(hl a ha _).1, one_mul]
end th
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B}
  {I : UnitarySimilitudeShimura.Inf k B N} {T : TwistedShimuraCohomology.Tower C I} {l : ℕ} [Fact l.Prime]
theorem build (hCr : UnitarySimilitudeShimura.CrystallineSemisimplificationTwist) (X : TwistedShimuraCohomology.Pack T E₀ l) {K : Subgroup (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)} (hsm : T.sm K)
    (W : Submodule (Ql l) (Ql l ⊗[ℚ_[l]] X.V (N - 1))) (hle : W ≤ (subgroupFixedVectors K (X.R (N - 1))).baseChange (Ql l))
    (hW₀ : ∀ g ∈ Gal k, IsStableUnder₃ W ((X.ρ (N - 1) g).baseChange (Ql l))) :
    ∃ (n : ℕ) (r : Rep n (Ol l)), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
      (∀ g ∈ Gal k, (gen r g).val.trace = trOn W ((X.ρ (N - 1) g).baseChange (Ql l))) ∧
      ∀ (w : Pl k) (ψ : Spl B N w) (_ : TwistedShimuraCohomology.Model T E₀ K ψ) (v : Over k w),
        ((l : Zb) ∈ v.P → CrisBox (N - 1) k v.P r) ∧ ((l : Zb) ∉ v.P → ∀ g ∈ Ine v.P ⊓ Gal k, r g = 1) := by
  have : FiniteDimensional ℚ_[l] (subgroupFixedVectors K (X.R (N - 1))) := X.fd (N - 1) K hsm
  have := finiteDimensional_submodule_baseChange (Ql l) (U := subgroupFixedVectors K (X.R (N - 1)))
  have := Submodule.finiteDimensional_of_le hle
  let b := Module.finBasis (Ql l) W
  let Fb : G → Module.End (Ql l) (Ql l ⊗[ℚ_[l]] X.V (N - 1)) := fun g =>
    if g ∈ Gal k then (X.ρ (N - 1) g).baseChange (Ql l) else 1
  have hF : ∀ g ∈ Gal k, Fb g = (X.ρ (N - 1) g).baseChange (Ql l) := fun g hg => if_pos hg
  have hW : ∀ g, ∀ x ∈ W, Fb g x ∈ W := fun g x hx => by
    by_cases hg : g ∈ Gal k
    · rw [hF g hg]; exact hW₀ g hg x hx
    · rw [show Fb g = 1 from if_neg hg]; exact hx
  have hcont : ∀ i j, ContinuousOn (fun g => b.repr ⟨Fb g (b j), hW g _ (b j).2⟩ i) (Gal k) := fun i j => by
    obtain ⟨u, hu⟩ := LinearMap.exists_extend (b.coord i)
    obtain ⟨t, ht⟩ := hle (b j).2
    refine (TwistedShimuraCohomology.D.continuousOn_twistedGaloisOnFixedVectors X hsm (u ∘ₗ (subgroupFixedVectors K (X.R (N - 1))).subtype.baseChange (Ql l)) t).congr fun g hg => ?_
    have e := LinearMap.congr_fun hu ⟨Fb g (b j), hW g _ (b j).2⟩
    have e2 := baseChange_subtype_eq_subtype_restrict (Ql l) (U := subgroupFixedVectors K (X.R (N - 1))) (fun x hx => (TwistedShimuraCohomology.D.pack_cg X (N - 1) hg).fix hx) t
    rw [ht, ← hF g hg] at e2
    refine e.symm.trans ?_
    beta_reduce
    rw [TwistedShimuraCohomology.D.twistedGaloisOnFixedVectors_of_mem X K hg]
    exact congrArg u e2
  obtain ⟨Rw, hRw1, hRw2⟩ := rw_build b Fb hW (by
      rw [hF 1 (one_mem _), (X.hom _).2]; exact LinearMap.baseChange_id)
    (fun a ha c hc => by
      rw [hF a ha, hF c hc, hF _ (mul_mem ha hc), (X.hom _).1 a ha c hc]; exact LinearMap.baseChange_mul _ _) hcont
  obtain ⟨r₁, hr₁, hiso⟩ := UnitarySimilitudeShimura.IdempotentLifting₂.lat hRw1
  obtain ⟨r, hr, hss, htr, htriv⟩ := gal_build hRw1
  refine ⟨_, r, hr, hss, fun g hg => ?_, fun w ψ M v => ⟨fun hl => ?_, fun hl g hg => htriv g hg.2 (Units.ext ?_)⟩⟩
  · rw [htr g hg, hRw2 g hg, ← LinearMap.trace_eq_matrix_trace, ← hF g hg, trOn_eq (hW g)]
  · have hloc : loc k v.P ≤ Gal k := inf_le_right
    have hrep : IsRep (loc k v.P) r₁ := ⟨fun a ha c hc => hr₁.1 a (hloc ha) c (hloc hc), hr₁.2.mono hloc⟩
    refine (hCr l k v.P _ (N - 1) r₁ r hr₁ hr (X.cris K w ψ M v (N - 1) _ r₁ hsm hl hrep ?_)).1 hss fun g hg => ?_
    · obtain ⟨Y, hY⟩ := hiso
      refine ⟨W, (Matrix.toLin' Y.val) ∘ₗ b.equivFun.toLinearMap, hle, fun t => ⟨b.equivFun.symm (Y⁻¹.val *ᵥ t), ?_⟩,
        fun g hg x => ⟨hW₀ g (hloc hg) x x.2, ?_⟩⟩
      · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Matrix.toLin'_apply,
          Matrix.mulVec_mulVec]
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
      · have hgk := hloc hg
        have e3 : b.equivFun ⟨_, hW₀ g hgk x x.2⟩ = (Rw g).val *ᵥ b.equivFun x := by
          rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply, hRw2 g hgk]
          refine Eq.trans ?_ (LinearMap.toMatrix_mulVec_repr b b ((Fb g).restrict (hW g)) x).symm
          congr 2
          exact Subtype.ext (LinearMap.congr_fun (hF g hgk) x).symm
        have hconj : (gen r₁ g).val * Y.val = Y.val * (Rw g).val := by
          have h : gen r₁ g * Y = Y * Rw g := by rw [hY g hgk, inv_mul_cancel_right]
          exact congrArg Units.val h
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply]
        rw [e3, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hconj]
    · apply Subtype.ext
      rw [← UnitarySimilitudeShimura.IdempotentLifting₂.tr_gen, ← UnitarySimilitudeShimura.IdempotentLifting₂.tr_gen, htr g hg, UnitarySimilitudeShimura.tr_iso hiso hg]
  · have e : (Fb g).restrict (hW g) = LinearMap.id := LinearMap.ext fun x => Subtype.ext (by
      show Fb g x = x
      rw [hF g hg.2, baseChange_eqOn_of_eqOn (Ql l) (T' := LinearMap.id) (X.unr K w ψ M v hsm hl (N - 1) g hg) _ (hle x.2),
        LinearMap.baseChange_id]
      rfl)
    rw [hRw2 g hg.2, e, LinearMap.toMatrix_id]; rfl
end HilbertGaloisRepresentation.StableSubspaces
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
open UnitarySimilitudeShimura (HFn hk conv subgroupFixedVectors trOn Over GLw KOs HeckeIndicator₂ EigV IsResultantHeckeFunction qw SplitE rt DoubleCosetFunctions)
open UnitarySimilitudeShimura.Hk UnitarySimilitudeShimura.D UnitarySimilitudeShimura.LocalHeckeLift
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.StableSubspaces
section pr
variable {Γ H A L V : Type} [Group Γ] [Group H] [Group A] [Field L] [AddCommGroup V] [Module L V]
structure IsProductDecomposition (e : Γ ≃* H × A) (iH : H →* Γ) (iA : A →* Γ) : Prop where
  hH : ∀ h, e (iH h) = (h, 1)
  hA : ∀ a, e (iA a) = (1, a)
variable {e : Γ ≃* H × A} {iH : H →* Γ} {iA : A →* Γ} (P : IsProductDecomposition e iH iA) {KH : Subgroup H} {KA : Subgroup A}
  {R : Γ →* Module.End L V}
include P
theorem IsProductDecomposition.comm (h : H) (a : A) : Commute (iH h) (iA a) := e.injective (by simp [P.hH, P.hA])
theorem IsProductDecomposition.cg (a : A) : CommutesWithGroup (R.comp iH) (R (iA a)) := fun h => ((P.comm h a).map R).symm
theorem IsProductDecomposition.cg' (h : H) : CommutesWithGroup (R.comp iA) (R (iH h)) := fun a => (P.comm h a).map R
theorem IsProductDecomposition.fix {x : V} : x ∈ subgroupFixedVectors ((KH.prod KA).comap e.toMonoidHom) R ↔
    x ∈ subgroupFixedVectors KH (R.comp iH) ∧ x ∈ subgroupFixedVectors KA (R.comp iA) := by
  simp only [mem_subgroupFixedVectors₂]
  refine ⟨fun h => ⟨fun a ha => h _ ?_, fun a ha => h _ ?_⟩, fun h g hg => ?_⟩
  · show e (iH a) ∈ KH.prod KA
    rw [P.hH]; exact ⟨ha, one_mem _⟩
  · show e (iA a) ∈ KH.prod KA
    rw [P.hA]; exact ⟨one_mem _, ha⟩
  · have : g = iH (e g).1 * iA (e g).2 := e.injective (by simp [P.hH, P.hA])
    rw [this, map_mul, Module.End.mul_apply]
    exact (congrArg _ (h.2 _ hg.2)).trans (h.1 _ hg.1)
theorem IsProductDecomposition.fixed_stable_under_hecke_first_factor {φ : H → ℤ} (hφ : HFn KH φ) :
    IsStableUnder₃ (subgroupFixedVectors ((KH.prod KA).comap e.toMonoidHom) R) (hk KH (R.comp iH) φ) := fun x hx =>
  P.fix.2 ⟨heckeOperator_mem_fixedVectors₃ hφ (P.fix.1 hx).1, mem_subgroupFixedVectors₂.2 fun a ha =>
    (LinearMap.congr_fun ((P.cg a).hk hφ) x).trans (congrArg _ (mem_subgroupFixedVectors₂.1 (P.fix.1 hx).2 a ha))⟩
theorem IsProductDecomposition.fixed_stable_under_normalizing_element {a : A} (ha : ∀ b ∈ KA, a⁻¹ * b * a ∈ KA) :
    IsStableUnder₃ (subgroupFixedVectors ((KH.prod KA).comap e.toMonoidHom) R) (R (iA a)) := fun x hx =>
  P.fix.2 ⟨(P.cg a).fix (P.fix.1 hx).1, mem_subgroupFixedVectors₂.2 fun b hb => by
    have := fix_mul (P.fix.1 hx).2 a (ha b hb)
    rw [show a * (a⁻¹ * b * a) = b * a by group, map_mul] at this
    exact this⟩
theorem IsProductDecomposition.commute_first_factor_coset_sum {f : A → L} (hf : {δ : A ⧸ KA | f δ.out ≠ 0}.Finite) : CommutesWithGroup (R.comp iH) (th KA (R.comp iA) f) :=
  fun h => th_comm hf (P.cg' h)
theorem IsProductDecomposition.fixed_stable_under_coset_sum {f : A → L} (hf : {δ : A ⧸ KA | f δ.out ≠ 0}.Finite)
    (hl : ∀ a ∈ KA, ∀ g, f (a * g) = f g ∧ f (g * a) = f g) :
    IsStableUnder₃ (subgroupFixedVectors ((KH.prod KA).comap e.toMonoidHom) R) (th KA (R.comp iA) f) := fun _ hx =>
  P.fix.2 ⟨(P.commute_first_factor_coset_sum hf).fix (P.fix.1 hx).1, th_fix hf hl (P.fix.1 hx).2⟩
omit P
theorem openCompact_comap [TopologicalSpace Γ] [TopologicalSpace H] [TopologicalSpace A]
    (he : Continuous e ∧ Continuous e.symm) (h : IsOpen (KH : Set H) ∧ IsCompact (KH : Set H))
    (h' : IsOpen (KA : Set A) ∧ IsCompact (KA : Set A)) :
    IsOpen ((KH.prod KA).comap e.toMonoidHom : Set Γ) ∧ IsCompact ((KH.prod KA).comap e.toMonoidHom : Set Γ) := by
  refine ⟨(h.1.prod h'.1).preimage he.1, ?_⟩
  convert (h.2.prod h'.2).image he.2 using 1
  ext x
  exact ⟨fun hx => ⟨e x, hx, e.symm_apply_apply x⟩, by
    rintro ⟨y, hy, rfl⟩
    show e (e.symm y) ∈ KH.prod KA
    rw [e.apply_symm_apply]; exact hy⟩
theorem stb_th {ρ : A →* Module.End L V} {f : A → L} (hf : {δ : A ⧸ KA | f δ.out ≠ 0}.Finite) {U : Submodule L V}
    (h : ∀ a, IsStableUnder₃ U (ρ a)) : IsStableUnder₃ U (th KA ρ f) := fun x hx => by
  rw [th_eq ρ f hf.toFinset fun δ e => hf.mem_toFinset.2 e, LinearMap.sum_apply]
  exact U.sum_mem fun δ _ => U.smul_mem _ (h _ x hx)
end pr
section eig
variable {H E V : Type} [Group H] [Field E] [NumberField E] {w : Pl E} [AddCommGroup V] [Module ℂ V]
  {p : H →* GLw w 2} {a : GLw w 2 →* H} {K : Subgroup H}
def centralHeckeLift (S : Sp p a K (KOs w 2)) {D : GLw w 2 → ℤ} (hD : HFn (KOs w 2) D) : CF K :=
  ⟨up p a K D, S.heckeFunction_lift hD, fun _ hψ => S.conv_comm hD hψ fun _ h => conv_comm hD h⟩
theorem scalarUniformizer_val : (IsRamificationPair.zu w).val = Matrix.scalar _ (SymplecticTransfer.unif w : Ew E w) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [IsRamificationPair.zu, IsRamificationPair.un]
theorem map_zu_mem_center (pa : ∀ g, p (a g) = g) (hc : ∀ g δ, p δ = 1 → Commute (a g) δ) :
    a (IsRamificationPair.zu w) ∈ Subgroup.center H := Subgroup.mem_center_iff.2 fun g => by
  have h1 := hc (IsRamificationPair.zu w) ((a (p g))⁻¹ * g) (by simp [pa])
  have h2 : Commute (a (IsRamificationPair.zu w)) (a (p g)) := Commute.map (IsRamificationPair.zu_mul_comm _) a
  have := h2.mul_right h1
  rw [mul_inv_cancel_left] at this
  exact this.symm
theorem act_ne {ρ : H →* Module.End ℂ V} {y : V} (hy : y ≠ 0) {c : H} {z : ℂ} (h : ρ c y = z • y) :
    z ≠ 0 ∧ ρ c⁻¹ y = z⁻¹ • y := by
  have e : y = z • ρ c⁻¹ y := by
    rw [← map_smul, ← h, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hz : z ≠ 0 := fun h0 => hy (by rw [e, h0, zero_smul])
  exact ⟨hz, by conv_rhs => rw [e, smul_smul, inv_mul_cancel₀ hz, one_smul]⟩
theorem eig {ρ : H →* Module.End ℂ V} {y : V} (hy : y ≠ 0) {α : Fin 2 → ℂ} (hE : EigV w 2 (ρ.comp a) y α)
    {c : H} {z : ℂ} (h : ρ c y = z • y) :
    (∀ i, z * (qw w : ℂ) / α i ≠ 0) ∧
    hk (KOs w 2) (ρ.comp a) (HeckeIndicator₂ w 2 1) (ρ (c * (a (IsRamificationPair.zu w))⁻¹) y) = (z * qw w / α 0 + z * qw w / α 1) • y ∧
    (qw w : ℂ) • ρ (c ^ 2 * (a (IsRamificationPair.zu w))⁻¹) y = (z * qw w / α 0 * (z * qw w / α 1)) • y := by
  obtain ⟨hf, t, ht, hp⟩ := hE
  have h0 : t 0 = 1 := by
    have := ht 0 (by norm_num)
    rw [hk_Tj_zero_apply_of_fixed hf] at this
    exact smul_left_injective ℂ hy (by simpa using this.symm)
  have h2 := ht 2 le_rfl
  rw [IsRamificationPair.hecke_T_two_eq_apply_zu hf] at h2
  obtain ⟨t2, hi⟩ := act_ne hy (c := a (IsRamificationPair.zu w)) h2
  have hz := (act_ne hy h).1
  have hq : (qw w : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (residueCard_ne_zero₆ w)
  have e0 := congrArg (eval 0) hp
  have e1 := congrArg (eval 1) hp
  simp [UnitarySimilitudeShimura.hpoly, Finset.sum_range_succ, h0] at e0 e1
  have s : α 0 + α 1 = t 1 := by linear_combination e1 - e0
  have a0 : α 0 ≠ 0 := fun e => mul_ne_zero hq t2 (by rw [e0, e, zero_mul])
  have a1 : α 1 ≠ 0 := fun e => mul_ne_zero hq t2 (by rw [e0, e, mul_zero])
  have q2 : t 2 = α 0 * α 1 / qw w := by rw [← e0]; field_simp
  refine ⟨fun i => div_ne_zero (mul_ne_zero hz hq) (by fin_cases i <;> assumption), ?_, ?_⟩
  · rw [map_mul, Module.End.mul_apply, hi, map_smul, h, map_smul, map_smul, ht 1 (by norm_num), smul_smul, smul_smul,
      ← s, q2]
    congr 1; field_simp; ring
  · rw [map_mul, Module.End.mul_apply, hi, map_smul, pow_two, map_mul, Module.End.mul_apply, h, map_smul, h, smul_smul,
      smul_smul, smul_smul, q2]
    congr 1; field_simp
theorem eig_ex {ρ : H →* Module.End ℂ V} {y : V} (S : Sp p a K (KOs w 2)) (hy : y ∈ subgroupFixedVectors K ρ)
    (h : ∀ φ : CF K, ∃ t : ℂ, hk K ρ φ.1 y = t • y) : ∃ α, EigV w 2 (ρ.comp a) y α := by
  have hf : y ∈ subgroupFixedVectors (KOs w 2) (ρ.comp a) := mem_subgroupFixedVectors₂.2 fun g hg => mem_subgroupFixedVectors₂.1 hy _ (S.aK g hg)
  choose t ht using fun j => h (centralHeckeLift S (heckeFunction_heckeIndicator j))
  let t' : ℕ → ℂ := fun j => if j = 0 then 1 else t j
  obtain ⟨m, dg⟩ := hpoly_monic (N := 2) (q := qw w) (t := t') (if_pos rfl)
  obtain ⟨α, hα⟩ := exists_roots _ m dg
  refine ⟨α, hf, t', fun j _ => ?_, hα⟩
  by_cases hj : j = 0
  · subst hj; rw [hk_Tj_zero_apply_of_fixed hf]; simp [t']
  · rw [show t' j = t j from if_neg hj, ← ht j]; exact (S.heckeOperator_lift_eq (heckeFunction_heckeIndicator j) hy).symm
end eig
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B} {S : Finset (Pl k)}
  {I : UnitarySimilitudeShimura.Inf k B N} {T : TwistedShimuraCohomology.Tower C I} {l : ℕ} [Fact l.Prime] {K K₁ : Subgroup (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)} {w : Pl k}
  {ψ ψ' : Spl B N w} {a : GLw w N →* TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C}
theorem good_tr (hle : K ≤ K₁) (h : TwistedShimuraCohomology.GoodAt E₀ K ψ) (h₁ : TwistedShimuraCohomology.GoodAt E₀ K₁ ψ) (h' : TwistedShimuraCohomology.GoodAt E₀ K₁ ψ') :
    TwistedShimuraCohomology.GoodAt E₀ K ψ' :=
  ⟨fun δ hδ => h'.1 δ (hle hδ), fun δ hA e e' => have m := h'.2.1 δ hA e e'
    h.2.1 δ hA (h₁.1 δ m) (h₁.1 _ (inv_mem m)), h.2.2⟩
theorem localExtension_eq_of_change_splitting (h : TwistedShimuraCohomology.GoodAt E₀ K ψ) (h' : TwistedShimuraCohomology.GoodAt E₀ K ψ') (hI : TwistedShimuraCohomology.IsInc ψ' a) {D : GLw w N → ℤ}
    (hD : HFn (KOs w N) D) : TwistedShimuraCohomology.upW K ψ D = TwistedShimuraCohomology.upW K ψ' D := by
  obtain ⟨y, hy⟩ := inner (ψ'.symm.trans ψ)
  have hc : ∀ δ : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C, TwistedShimuraCohomology.cwG ψ δ = y * TwistedShimuraCohomology.cwG ψ' δ * y⁻¹ := fun δ => by
    rw [eq_mul_inv_iff_mul_eq]
    ext1
    have := hy (TwistedShimuraCohomology.cw ψ' δ)
    simp only [AlgEquiv.trans_apply, TwistedShimuraCohomology.cw, AlgEquiv.symm_apply_apply] at this
    exact this
  have m : ∀ {χ : Spl B N w}, TwistedShimuraCohomology.GoodAt E₀ K χ → ∀ g, a g ∈ K ↔ TwistedShimuraCohomology.cwG χ (a g) ∈ KOs w N := fun {χ} h g => by
    rw [mem_kos]
    show _ ↔ UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (TwistedShimuraCohomology.cwG χ (a g)).val ∧ UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ ((TwistedShimuraCohomology.cwG χ (a g))⁻¹).val
    rw [← map_inv, TwistedShimuraCohomology.TwistedLocalHeckeLift.localComponent_val₂, TwistedShimuraCohomology.TwistedLocalHeckeLift.localComponent_val₂]
    exact ⟨fun e => ⟨h.1 _ e, h.1 _ (inv_mem e)⟩, fun e => h.2.1 _ (hI g).1 e.1 e.2⟩
  have nz : NormalizesSubgroup₂ (KOs w N) y := fun g => by
    have e1 := m h g
    have e2 := m h' g
    rw [hc, (hI g).2] at e1
    rw [(hI g).2] at e2
    exact e1.symm.trans e2
  funext δ
  unfold TwistedShimuraCohomology.upW
  rw [hc δ, conj_inv nz hD fun _ h => conv_comm hD h]
theorem inc_comm (hS : TwistedShimuraCohomology.StSoft) (hyp : TwistedShimuraCohomology.Hyp k E₀ B N C S) (hsp : SplitE E₀ w) (hI : TwistedShimuraCohomology.IsInc ψ a) :
    ∀ g δ, TwistedShimuraCohomology.cwG ψ δ = 1 → Commute (a g) δ := by
  obtain ⟨-, -, h3, h4, -⟩ := hS k E₀ B N C S hyp
  obtain ⟨a', h, -, -, hc⟩ := h3 w ψ (h4 w 1 hsp one_ne_zero).1
  intro g
  rw [TwistedShimuraCohomology.TwistedLocalHeckeLift.eq_of_localComponent_eq ψ (hI g).1 (h g).1 ((hI g).2.trans (h g).2.symm)]
  exact hc g
theorem van (hS : TwistedShimuraCohomology.StSoft) (hB1 : TwistedShimuraCohomology.FixedPointsViaConstantTerm) (X : TwistedShimuraCohomology.Pack T E₀ l) (hyp : TwistedShimuraCohomology.Hyp k E₀ B N C S) (hsm : T.sm K)
    (M : TwistedShimuraCohomology.Model T E₀ K ψ) (v : Over k w) (hsp : SplitE E₀ w) (h : TwistedShimuraCohomology.GoodAt E₀ K ψ) (h' : TwistedShimuraCohomology.GoodAt E₀ K ψ')
    (hl : (l : Zb) ∉ v.P) (hA : M.Aff) (hI : TwistedShimuraCohomology.IsInc ψ' a) {D : GLw w N → ℤ} (hD : IsResultantHeckeFunction w N D) :
    ∀ i, i ≠ N - 1 → ∀ x ∈ subgroupFixedVectors K (X.R i),
      hk (KOs w N) ((X.R i).comp a) D (hk (KOs w N) ((X.R i).comp a) D x) = 0 := fun i hi x hx => by
  obtain ⟨tg, -, h3, h4, -⟩ := hS k E₀ B N C S hyp
  obtain ⟨a', hI', -, -, hc⟩ := h3 w ψ (h4 w 1 hsp one_ne_zero).1
  have e := TwistedShimuraCohomology.D.heckeLift_conv_conv_eq_zero_off_middle hB1 X hyp hsm M v hsp h hl hA hI' hc hD heckeFunction_heckeAlgebraUnit i hi x hx
  have Sp := TwistedShimuraCohomology.TwistedLocalHeckeLift.splitting_of_goodAt h' hI (inc_comm hS hyp hsp hI)
  have hU := Sp.heckeFunction_lift hD.hf
  rw [localExtension_eq_of_change_splitting h h' hI hD.hf, TwistedShimuraCohomology.TwistedLocalHeckeLift.heckeLift_eq_lift_localComponent hI, heckeOperator_conv hU (conv_heckeFunction heckeFunction_heckeAlgebraUnit hU) hx, heckeOperator_conv heckeFunction_heckeAlgebraUnit hU hx,
    heckeOperator_heckeAlgebraUnit (heckeOperator_mem_fixedVectors₃ hU hx), Sp.heckeOperator_lift_eq hD.hf (heckeOperator_mem_fixedVectors₃ hU hx), Sp.heckeOperator_lift_eq hD.hf hx] at e
  exact e
end HilbertGaloisRepresentation.StableSubspaces
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
open UnitarySimilitudeShimura (HFn hk conv subgroupFixedVectors trOn Over GLw KOs HeckeIndicator₂ EigV IsResultantHeckeFunction qw SplitE rt DoubleCosetFunctions Far CrisBox HasFrobeniusCharpoly)
open UnitarySimilitudeShimura.Hk UnitarySimilitudeShimura.D UnitarySimilitudeShimura.LocalHeckeLift
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.StableSubspaces
section af
variable {Γ : Type} [Group Γ] {K Δ : Subgroup Γ}
theorem mem_automorphicForms_iff {f : Γ → ℂ} : f ∈ DoubleCosetFunctions K Δ ↔ f ∈ subgroupFixedVectors K (rt Γ) ∧ f ∈ DoubleCosetFunctions ⊥ Δ :=
  ⟨fun h => ⟨h.1, mem_subgroupFixedVectors₂.2 fun a ha => by rw [Subgroup.mem_bot.1 ha, map_one]; rfl, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
theorem stb_AF_bot_rt (g : Γ) : IsStableUnder₃ (DoubleCosetFunctions ⊥ Δ) (rt Γ g) := fun f hf =>
  ⟨mem_subgroupFixedVectors₂.2 fun a ha => by rw [Subgroup.mem_bot.1 ha, map_one]; rfl, fun γ hγ x => by
    rw [rightTranslation_apply₇, rightTranslation_apply₇, mul_assoc]; exact hf.2 γ hγ _⟩
theorem stb_AF_of_stb_fixK {T : Module.End ℂ (Γ → ℂ)} (h : IsStableUnder₃ (subgroupFixedVectors K (rt Γ)) T) (h' : IsStableUnder₃ (DoubleCosetFunctions ⊥ Δ) T) : IsStableUnder₃ (DoubleCosetFunctions K Δ) T :=
  fun f hf => mem_automorphicForms_iff.2 ⟨h f hf.1, h' f (mem_automorphicForms_iff.1 hf).2⟩
end af
variable {d : CMQuaternionData} {s : Pl d.K} {l : ℕ} [Fact l.Prime] (c : Ctx d s l) (ι : Ql l ≃+* ℂ)
abbrev U0 (i : ℕ) : Submodule ℚ_[l] (c.X.V i) := subgroupFixedVectors (c.t.K₁ c.KH c.KA) (c.X.R i)
abbrev FirstCohomologyBaseChange : Type := Ql l ⊗[ℚ_[l]] c.X.V 1
abbrev uA : c.A.LocalAlgebraUnits := scD s (LocalAlgebraAt c.A.B s) (SymplecticTransfer.unif s)
abbrev UV : Submodule (Ql l) (FirstCohomologyBaseChange c) := (U0 c 1).baseChange (Ql l)
abbrev ρV : H2 d s →* Module.End (Ql l) (FirstCohomologyBaseChange c) := bR (Ql l) ((c.X.R 1).comp c.t.iH)
abbrev ρA : c.A.LocalAlgebraUnits →* Module.End (Ql l) (FirstCohomologyBaseChange c) := bR (Ql l) ((c.X.R 1).comp c.t.iA)
abbrev Th : Module.End (Ql l) (FirstCohomologyBaseChange c) := th c.KA (ρA c) fun a => ι.symm (c.f a)
abbrev LevelAutomorphicForms : Submodule ℂ (G2 d → ℂ) := DoubleCosetFunctions (c.t.K₁' c.KH c.K') (D2 d)
abbrev UniformizerTranslation : Module.End ℂ (G2 d → ℂ) := rt _ (c.t.iA' (scG s (SymplecticTransfer.unif s)))
abbrev LocalTestHeckeOperator : Module.End ℂ (G2 d → ℂ) := complexHeckeOperator c.K' ((rt _).comp c.t.iA') c.f'
abbrev BaseChangedGaloisAction (g : G) : Module.End (Ql l) (FirstCohomologyBaseChange c) := (c.X.ρ 1 g).baseChange (Ql l)
def Wsp (lam : Option (CF c.KH) → ℂ) : Submodule (Ql l) (FirstCohomologyBaseChange c) :=
  UV c ⊓ gE (tau c.KH (ρV c) (ρA c (uA c))) (fun x => ι.symm (lam x)) ⊓
    (Th c ι).maxGenEigenspace (ι.symm c.pair.idem.choose)
theorem prA : IsProductDecomposition c.t.eG c.t.iH c.t.iA := ⟨fun _ => c.t.eG.apply_symm_apply _, fun _ => c.t.eG.apply_symm_apply _⟩
theorem prD : IsProductDecomposition c.t.eΓ (p2 d s).ker.subtype c.t.iA' := ⟨c.t.Γ_H, fun _ => c.t.eΓ.apply_symm_apply _⟩
theorem hyp : TwistedShimuraCohomology.Hyp d.K d.E₀ c.A.B 2 c.A.C {s, conjPlace d.K s} := ⟨d.base, one_lt_two, c.A.dat, d.unr⟩
theorem oc1 : IsOpen (c.t.K₁ c.KH c.KA : Set c.A.G) ∧ IsCompact (c.t.K₁ c.KH c.KA : Set c.A.G) :=
  openCompact_comap c.t.cG c.isOpenIsCompact ⟨c.pair.isOpenIsCompactNormal.1, c.pair.isOpenIsCompactNormal.2.1⟩
theorem oc2 : IsOpen (c.t.K₁' c.KH c.K' : Set (G2 d)) ∧ IsCompact (c.t.K₁' c.KH c.K' : Set (G2 d)) :=
  openCompact_comap c.t.cΓ c.isOpenIsCompact c.pair.oc'
theorem u0_le (i : ℕ) : U0 c i ≤ subgroupFixedVectors c.K (c.X.R i) := fun _ hx =>
  mem_subgroupFixedVectors₂.2 fun a ha => mem_subgroupFixedVectors₂.1 hx a (c.le ha)
instance fd0 (i : ℕ) : FiniteDimensional ℚ_[l] (U0 c i) :=
  have := c.X.fd i c.K c.sm
  Submodule.finiteDimensional_of_le (u0_le c i)
instance fdV : FiniteDimensional (Ql l) (UV c) := finiteDimensional_submodule_baseChange _
instance fdD : FiniteDimensional ℂ (LevelAutomorphicForms c) :=
  have h := (c.similitudeGroupFacts₂.fin _ (oc2 c).1 (oc2 c).2).1.f1
  automorphicForm_fd _ h.choose_spec
theorem commute_uA (a : c.A.LocalAlgebraUnits) : Commute (uA c) a := Units.ext (Algebra.commutes _ _)
theorem commute_scalar_uniformizer (a : GLw s 2) : Commute (scG s (SymplecticTransfer.unif s)) a :=
  Units.ext (Matrix.scalar_commute _ (fun _ => .all _ _) _)
theorem isStableUnder_local_action (i : ℕ) (a : c.A.LocalAlgebraUnits) : IsStableUnder₃ (U0 c i) (c.X.R i (c.t.iA a)) :=
  (prA c).fixed_stable_under_normalizing_element fun b hb => c.pair.isOpenIsCompactNormal.2.2.conj_mem' b hb a
theorem stable_under_galois_action (i : ℕ) {g : G} (hg : g ∈ Gal d.K) : IsStableUnder₃ (U0 c i) (c.X.ρ i g) := fun _ hx =>
  (TwistedShimuraCohomology.D.pack_cg c.X i hg).fix hx
theorem heckeSystem_cohomology : Sys c.KH (ρV c) (ρA c (uA c)) (UV c) where
  fix := baseChange_le_fixedVectors _ fun _ hx => ((prA c).fix.1 hx).1
  st φ h := by rw [hecke_baseChange _ _ h]; exact isStableUnder_baseChange _ ((prA c).fixed_stable_under_hecke_first_factor h)
  sz := isStableUnder_baseChange _ (isStableUnder_local_action c 1 _)
  cz h := commute_baseChange _ ((prA c).cg (R := c.X.R 1) _ h)
theorem heckeSystem_levelAutomorphicForms : Sys c.KH (ρH d s) (UniformizerTranslation c) (LevelAutomorphicForms c) where
  fix _ hx := ((prD c).fix.1 hx.1).1
  st _ h := stb_AF_of_stb_fixK ((prD c).fixed_stable_under_hecke_first_factor h) fun _ hx => hk_mem (ρ := ρH d s) h (fun g => stb_AF_bot_rt g.1) hx
  sz := stb_AF_of_stb_fixK ((prD c).fixed_stable_under_normalizing_element fun b hb => by
    rwa [mul_assoc, ← (commute_scalar_uniformizer b).eq, inv_mul_cancel_left]) (stb_AF_bot_rt _)
  cz := (prD c).cg _
theorem finite_support_testFunction : {δ : c.A.LocalAlgebraUnits ⧸ c.KA | ι.symm (c.f δ.out) ≠ 0}.Finite := by simpa using c.pair.hf.2
theorem okT : Ok c.KH (ρV c) (ρA c (uA c)) (UV c) (Th c ι) :=
  .of (stb_th (finite_support_testFunction c ι) fun a => isStableUnder_baseChange _ (isStableUnder_local_action c 1 a))
    (fun h => th_comm (finite_support_testFunction c ι) fun a => commute_baseChange _ ((prA c).cg' (R := c.X.R 1) h a))
    (th_comm (finite_support_testFunction c ι) fun a => (commute_uA c a).map (ρA c))
theorem okP : Ok c.KH (ρH d s) (UniformizerTranslation c) (LevelAutomorphicForms c) (LocalTestHeckeOperator c) :=
  .of (stb_AF_of_stb_fixK ((prD c).fixed_stable_under_coset_sum c.pair.hf'.2 c.pair.hf'.1) (stb_th c.pair.hf'.2 fun _ => stb_AF_bot_rt _))
    ((prD c).commute_first_factor_coset_sum c.pair.hf'.2) (th_comm c.pair.hf'.2 fun a => (commute_scalar_uniformizer a).map ((rt _).comp c.t.iA'))
theorem okF {g : G} (hg : g ∈ Gal d.K) : Ok c.KH (ρV c) (ρA c (uA c)) (UV c) (BaseChangedGaloisAction c g) :=
  .of (isStableUnder_baseChange _ (stable_under_galois_action c 1 hg)) (fun _ => commute_baseChange _ (c.X.comm 1 g hg _)) (commute_baseChange _ (c.X.comm 1 g hg _))
theorem cmF {g : G} (hg : g ∈ Gal d.K) : Commute (Th c ι) (BaseChangedGaloisAction c g) :=
  th_comm (finite_support_testFunction c ι) fun _ => commute_baseChange _ (c.X.comm 1 g hg _)
theorem eigenspace_stable_under_galois_operator (lam : Option (CF c.KH) → ℂ) {g : G} (hg : g ∈ Gal d.K) : IsStableUnder₃ (Wsp c ι lam) (BaseChangedGaloisAction c g) :=
  isStableUnder_inf_maxGenEigenspace ((okF c hg).stable_inf_genEigenspace (heckeSystem_cohomology c) _) ((okT c ι).stable_inf_genEigenspace (heckeSystem_cohomology c) _) (.of (cmF c ι hg)) _
theorem leW (lam : Option (CF c.KH) → ℂ) : Wsp c ι lam ≤ (subgroupFixedVectors c.K (c.X.R 1)).baseChange (Ql l) :=
  (inf_le_left.trans inf_le_left).trans (Submodule.baseChange_mono _ (u0_le c 1))
theorem tau_eq : τD c.t c.KH = tau c.KH (ρH d s) (UniformizerTranslation c) := funext fun x => by cases x <;> rfl

theorem tr_sum {φ : H2 d s → ℤ} (hφ : HFn c.KH φ)
    (hv : ∀ i, i ≠ 1 → ∀ x ∈ U0 c i, hk c.KH ((c.X.R i).comp c.t.iH) φ x = 0) (j : ℕ) {g : G} (hg : g ∈ Gal d.K)
    {n : c.A.LocalAlgebraUnits ⧸ c.KA → ℚ} (hn : ∀ δ, c.f δ.out ≠ 0 → ∑ i ∈ Finset.range 3, (-1) ^ i * trOn (U0 c i)
      (hk c.KH ((c.X.R i).comp c.t.iH) φ * c.X.R i (c.t.iA (uA c ^ j * δ.out)) * c.X.ρ i g) = (n δ : ℚ_[l])) :
    ι (trOn (UV c) (hk c.KH (ρV c) φ * ρA c (uA c) ^ j * Th c ι * BaseChangedGaloisAction c g)) = -∑ᶠ δ, c.f δ.out * (n δ : ℂ) := by
  have hf := c.pair.hf.2
  have st : ∀ δ : c.A.LocalAlgebraUnits ⧸ c.KA, IsStableUnder₃ (U0 c 1)
      (hk c.KH ((c.X.R 1).comp c.t.iH) φ * c.X.R 1 (c.t.iA (uA c ^ j * δ.out)) * c.X.ρ 1 g) := fun δ =>
    (((prA c).fixed_stable_under_hecke_first_factor hφ).mul (isStableUnder_local_action c 1 _)).mul (stable_under_galois_action c 1 hg)
  have e : hk c.KH (ρV c) φ * ρA c (uA c) ^ j * Th c ι * BaseChangedGaloisAction c g = ∑ δ ∈ hf.toFinset, ι.symm (c.f δ.out) •
      (hk c.KH ((c.X.R 1).comp c.t.iH) φ * c.X.R 1 (c.t.iA (uA c ^ j * δ.out)) * c.X.ρ 1 g).baseChange (Ql l) := by
    rw [Th, th_eq _ _ hf.toFinset fun δ e => hf.mem_toFinset.2 (by simpa using e), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, LinearMap.baseChange_mul, LinearMap.baseChange_mul, hecke_baseChange _ _ hφ, ← map_pow,
      mul_assoc _ (ρA c _) (ρA c _), ← map_mul]
    rfl
  rw [e, trOn_sum (U := UV c) _ _ _ fun δ x hx => isStableUnder_baseChange (Ql l) (st δ) x hx, map_sum,
    finsum_eq_sum_of_support_subset (s := hf.toFinset) _ fun δ hδ => hf.mem_toFinset.2 (left_ne_zero_of_mul hδ),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  have z : ∀ i, i ≠ 1 → trOn (U0 c i)
      (hk c.KH ((c.X.R i).comp c.t.iH) φ * c.X.R i (c.t.iA (uA c ^ j * δ.out)) * c.X.ρ i g) = 0 := fun i hi =>
    trOn_zero' fun x hx => hv i hi _ (isStableUnder_local_action c i _ _ (stable_under_galois_action c i hg x hx))
  have h := hn δ (hf.mem_toFinset.1 hδ)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, z 0 (by norm_num), z 2 (by norm_num), mul_zero, add_zero,
    zero_add, pow_one, neg_mul, one_mul] at h
  rw [traceOn_baseChange _ (st δ), ← neg_eq_iff_eq_neg.1 h |>.symm]
  simp
end HilbertGaloisRepresentation.StableSubspaces
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
open UnitarySimilitudeShimura (HFn hk conv subgroupFixedVectors trOn Over GLw KOs HeckeIndicator₂ EigV IsResultantHeckeFunction qw SplitE rt DoubleCosetFunctions Far CrisBox HasFrobeniusCharpoly)
open UnitarySimilitudeShimura.Hk UnitarySimilitudeShimura.D UnitarySimilitudeShimura.LocalHeckeLift
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.StableSubspaces
theorem IsProductDecomposition.cen {Γ H A : Type} [Group Γ] [Group H] [Group A] {e : Γ ≃* H × A} {iH : H →* Γ} {iA : A →* Γ}
    (P : IsProductDecomposition e iH iA) {h : H} (hh : h ∈ Subgroup.center H) : iH h ∈ Subgroup.center Γ :=
  Subgroup.mem_center_iff.2 fun g => e.injective (by
    rw [map_mul, map_mul, P.hH]
    exact Prod.ext (Subgroup.mem_center_iff.1 hh _) (by simp))
theorem cp {l n : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (h2 : X2) {k : Fld} {r : Rep n (Ol l)} (hr : IsRep (Gal k) r)
    {g : G} (hg : g ∈ Gal k) {m : Ql l} (hm : m ≠ 0) {b₁ b₂ : ℂ} (h₁ : b₁ ≠ 0) (h₂ : b₂ ≠ 0)
    (e : ∀ᶠ j in atTop, (gen r (g ^ j)).val.trace = m * (ι.symm b₁ ^ j + ι.symm b₂ ^ j)) :
    0 < n ∧ (gen r g).val.charpoly.map ι.toRingHom ^ 2 = ((X - Polynomial.C b₁) * (X - Polynomial.C b₂)) ^ n := by
  obtain ⟨e1, e2⟩ := (h2 (Ql l) (Ql l)).2.2.2 n (gen r g) m _ _ ((map_ne_zero ι.symm).2 h₁)
    ((map_ne_zero ι.symm).2 h₂) (e.mono fun j hj => by rw [UnitarySimilitudeShimura.gen_pow hr hg]; exact hj)
  refine ⟨Nat.pos_of_ne_zero fun h0 => hm (by simpa [h0] using e1), ?_⟩
  rw [← Polynomial.map_pow, e2]
  simp
variable {d : CMQuaternionData} {s : Pl d.K} {l : ℕ} [Fact l.Prime] {c : Ctx d s l} (ι : Ql l ≃+* ℂ) {y : G2 d → ℂ}
  {lam : Option (CF c.KH) → ℂ} (hy : IsEigenformNonzeroTrace c.t c.KH c.K' c.f' c.z y lam) {w : Pl d.K} {a : GLw w 2 →* H2 d s}
  {α : Fin 2 → ℂ}
include hy
theorem lam_eq (φ : CF c.KH) {μ : ℂ} (e : hk c.KH (ρH d s) φ.1 y = μ • y) : lam (some φ) = μ :=
  smul_left_injective ℂ hy.ne ((hy.eig (some φ)).symm.trans e)
theorem eigenvalue_centralHeckeLift_ne_zero (S : Sp (localProjection s w) a c.KH (KOs w 2)) {D : GLw w 2 → ℤ} (hD : IsResultantHeckeFunction w 2 D)
    (hE : EigV w 2 ((ρH d s).comp a) y α) (hg : ∀ i j, α i ≠ qw w * α j) : lam (some (centralHeckeLift S hD.hf)) ≠ 0 := by
  obtain ⟨u, hu, e⟩ := hD.eig
  rw [lam_eq hy _ ((S.heckeOperator_lift_eq hD.hf ((heckeSystem_levelAutomorphicForms c).fix hy.mem)).trans (e _ _ y α hE))]
  exact mul_ne_zero hu (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ =>
    sub_ne_zero.2 (hg j i).symm)
theorem local_operators_eq_hecke (S : Sp (localProjection s w) a c.KH (KOs w 2)) (hE : EigV w 2 ((ρH d s).comp a) y α) {cw : H2 d s}
    (hc : cw ∈ Subgroup.center _) {z : ℂ} (hz : ρH d s cw y = z • y) :
    (∀ i, z * (qw w : ℂ) / α i ≠ 0) ∧ (∃ g ∈ Subgroup.center (G2 d),
      rt _ g y = (z * qw w / α 0 * (z * qw w / α 1) / qw w) • y) ∧ ∃ φS φN : CF c.KH,
      lam (some φS) = z * qw w / α 0 + z * qw w / α 1 ∧ lam (some φN) = z * qw w / α 0 * (z * qw w / α 1) ∧
      (∀ x ∈ LevelAutomorphicForms c, (hk (KOs w 2) ((ρH d s).comp a) (HeckeIndicator₂ w 2 1) * ρH d s (cw * (a (IsRamificationPair.zu w))⁻¹)) x =
        hk c.KH (ρH d s) φS.1 x) ∧
      ∀ x ∈ LevelAutomorphicForms c, ((qw w : ℂ) • ρH d s (cw ^ 2 * (a (IsRamificationPair.zu w))⁻¹)) x = hk c.KH (ρH d s) φN.1 x := by
  obtain ⟨e0, e1, e2⟩ := eig hy.ne hE hz
  have hu := inv_mem (map_zu_mem_center S.pa S.comm)
  have c1 := mul_mem hc hu
  have c2 := mul_mem (pow_mem hc 2) hu
  have hq : (qw w : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (residueCard_ne_zero₆ w)
  have a1 : ∀ x ∈ LevelAutomorphicForms c, (hk (KOs w 2) ((ρH d s).comp a) (HeckeIndicator₂ w 2 1) * ρH d s (cw * (a (IsRamificationPair.zu w))⁻¹)) x =
      hk c.KH (ρH d s) (centralShift c1 (centralHeckeLift S (heckeFunction_heckeIndicator 1))).1 x := fun x hx => by
    have hf := (heckeSystem_levelAutomorphicForms c).fix hx
    have cg : CommutesWithGroup ((ρH d s).comp a) (ρH d s (cw * (a (IsRamificationPair.zu w))⁻¹)) := fun g =>
      Commute.map (Subgroup.mem_center_iff.1 c1 (a g)).symm (ρH d s)
    rw [← cg.hk (heckeFunction_heckeIndicator 1)]
    refine Eq.trans ?_ (heckeOperator_conv (heckeFunction_indicator (.of c1)) (S.heckeFunction_lift (heckeFunction_heckeIndicator 1)) hf).symm
    rw [hecke_indicator_apply (heckeOperator_mem_fixedVectors₃ (S.heckeFunction_lift (heckeFunction_heckeIndicator 1)) hf), S.heckeOperator_lift_eq (heckeFunction_heckeIndicator 1) hf, one_smul, Module.End.mul_apply]
  have a2 : ∀ x ∈ LevelAutomorphicForms c, ((qw w : ℂ) • ρH d s (cw ^ 2 * (a (IsRamificationPair.zu w))⁻¹)) x =
      hk c.KH (ρH d s) (centralIndicator c.KH (qw w) c2).1 x := fun x hx => by
    refine Eq.trans ?_ (hecke_indicator_apply ((heckeSystem_levelAutomorphicForms c).fix hx)).symm
    rw [natCast_zsmul, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]
  refine ⟨e0, ⟨_, (prD c).cen c2, ?_⟩, _, _, lam_eq hy _ ((a1 y hy.mem).symm.trans e1),
    lam_eq hy _ ((a2 y hy.mem).symm.trans e2), a1, a2⟩
  rw [div_eq_inv_mul, ← smul_smul, ← e2, smul_smul, inv_mul_cancel₀ hq, one_smul]; rfl

set_option maxHeartbeats 1000000 in
theorem place (hT : TraceIdentityAtPlace) (hG : GdT) (h1 : X1) (h2 : X2) (hC : UnitarySimilitudeShimura.StC) (D₁ : CF c.KH) (hD₁ : lam (some D₁) ≠ 0)
    (hv : ∀ i, i ≠ 1 → ∀ x ∈ U0 c i,
      hk c.KH ((c.X.R i).comp c.t.iH) D₁.1 (hk c.KH ((c.X.R i).comp c.t.iH) D₁.1 x) = 0)
    {n : ℕ} {r : Rep n (Ol l)} (hr : IsRep (Gal d.K) r)
    (htr : ∀ g ∈ Gal d.K, (gen r g).val.trace = trOn (Wsp c ι lam) (BaseChangedGaloisAction c g))
    {h : w ≠ s} {h' : w ≠ conjPlace d.K s} (M : TwistedShimuraCohomology.Model c.T d.E₀ c.K (c.A.ψ w h h')) (v : Over d.K w)
    (hsp : SplitE d.E₀ w) (far : Far {s} w) (gd : TwistedShimuraCohomology.GoodAt d.E₀ c.K (c.A.ψ w h h'))
    (g2 : IsGoodSimilitudeLevel d (c.t.K₁' c.KH c.K') w) (hl : (l : Zb) ∉ v.P) {σ : G} (hσ : IsFrob d.K v.P σ)
    (ha : I2 d w ((p2 d s).ker.subtype.comp a)) (hE : EigV w 2 ((ρH d s).comp a) y α)
    (hg : ∀ i j, α i ≠ qw w * α j) {cw : H2 d s} (hc : IsOppositeCentralElement d w ((qw w : ℚ)⁻¹) cw.1) {z : ℂ}
    (hz : ρH d s cw y = z • y) : 0 < n ∧ (gen r σ⁻¹).val.charpoly.map ι.toRingHom ^ 2 =
      ((X - Polynomial.C (z * qw w / α 0)) * (X - Polynomial.C (z * qw w / α 1))) ^ n := by
  obtain ⟨-, -, G3, -, G5, -⟩ := hG d s c.A c.t c.KH c.KA c.K' w h h' c.spl hsp far c.similitudeGroupFacts₂
  have S := (G3 a ha).2.2.2.2.2.2 g2
  obtain ⟨D, hD⟩ := hC d.K w 2
  obtain ⟨b0, -, φS, φN, eS, eN, aS, aN⟩ := local_operators_eq_hecke hy S hE (G5 _ cw (by simpa using residueCard_ne_zero₆ w) hc).1 hz
  obtain ⟨κ, hκ, H⟩ := hT d s l c w h h' M v σ D a (IsRamificationPair.zu w) cw hsp far gd g2 hl hσ hD ha scalarUniformizer_val hc
  have hid := c.pair.idem.choose_spec
  have hσ' := fun m => pow_mem (inv_mem hσ.1) m
  obtain ⟨m, hm, e⟩ := main h1 h2 ι (heckeSystem_cohomology c) (heckeSystem_levelAutomorphicForms c) lam (Θ := Th c ι) (c := ι.symm c.pair.idem.choose)
    (by simpa using hid.1) (okT c ι) (fun x hx hz => th_idem ι c.pair.hf hid.2 (ρA c)
      (mem_subgroupFixedVectors₂.1 (baseChange_le_fixedVectors _ (fun _ hx => ((prA c).fix.1 hx).2) hx)) (hy.cen ▸ hz)) (okP c) (tau_eq c ▸ hy.tr)
    D₁ (centralHeckeLift S hD.hf) φS φN hD₁ (eigenvalue_centralHeckeLift_ne_zero hy S hD hE hg) eS eN (neg_ne_zero.2 hκ) (F := fun m => BaseChangedGaloisAction c (σ⁻¹ ^ m))
    (fun m => okF c (hσ' m)) (fun m => .of (cmF c ι (hσ' m)).symm) fun φ hφ j => by
      have hD1 := D₁.2.1
      have hU := S.heckeFunction_lift hD.hf
      have hφ' := conv_heckeFunction hφ (conv_heckeFunction hD1 hD1)
      filter_upwards [H _ hφ' j] with m ⟨nn, n1, n2⟩
      refine (tr_sum c ι (conv_heckeFunction hφ' hU) (fun i hi x hx => ?_) j (hσ' m) n1).trans ?_
      · have hx' := (prA c).fixed_stable_under_hecke_first_factor hU x hx
        rw [heckeOperator_conv hφ' hU ((prA c).fix.1 hx).1, heckeOperator_conv hφ (conv_heckeFunction hD1 hD1) ((prA c).fix.1 hx').1,
          heckeOperator_conv hD1 hD1 ((prA c).fix.1 hx').1, hv i hi _ hx', map_zero]
      · rw [n2, neg_mul, map_pow, map_pow]
        congr 2
        refine trOn_congr fun x hx => ?_
        have en := nw_congr_on_stable ((heckeSystem_levelAutomorphicForms c).st _ φS.2.1) ((heckeSystem_levelAutomorphicForms c).st _ φN.2.1) aS aN m x hx
        rw [Module.End.mul_apply]
        first | refine (congrArg _ en).trans ?_ | rw [en]
        rfl
  exact cp ι h2 hr (inv_mem hσ.1) hm (b0 0) (b0 1) (e.mono fun m hm => (htr _ (hσ' m)).trans hm)
omit hy
theorem almost (hG : GdT) (hS : TwistedShimuraCohomology.StSoft) (c : Ctx d s l) : ∀ᶠ w in cofinite, SplitE d.E₀ w →
    ∃ h h', Far {s} w ∧ ((l : ℕ) : 𝓞 d.K) ∉ w.asIdeal ∧ TwistedShimuraCohomology.GoodAt d.E₀ c.K (c.A.ψ w h h') ∧
      IsGoodSimilitudeLevel d (c.t.K₁' c.KH c.K') w ∧ Nonempty (TwistedShimuraCohomology.Model c.T d.E₀ c.K (c.A.ψ w h h')) := by
  obtain ⟨p, hp, hps⟩ := UnitarySimilitudeShimura.FromSplitPrimes.exists_prime_mem_asIdeal s
  obtain ⟨R₁, hR₁⟩ := (c.full c.K c.sm).1
  obtain ⟨R₂, hR₂⟩ := (hS _ _ _ _ _ _ (hyp c)).2.2.2.2 c.K (c.T.small_isOpen_isCompact _ c.sm).1 (c.T.small_isOpen_isCompact _ c.sm).2 _
    (oc1 c).1 (oc1 c).2
  filter_upwards [R₁.eventually_cofinite_notMem, R₂.eventually_cofinite_notMem,
    (UnitarySimilitudeShimura.E.finite_over p hp).eventually_cofinite_notMem,
    (UnitarySimilitudeShimura.E.finite_over l Fact.out).eventually_cofinite_notMem, (c.similitudeGroupFacts₂.fin _ (oc2 c).1 (oc2 c).2).2]
    with w a1 a2 a3 a4 a5 hsp
  have h : w ≠ s := by rintro rfl; exact a3 hps
  have h' : w ≠ conjPlace d.K s := by rintro rfl; exact a3 ((UnitarySimilitudeShimura.E.nat_mem_cPl s p).2 hps)
  have far : Far {s} w := UnitarySimilitudeShimura.E.far_of (Finset.mem_singleton_self s) hp hps a3
  obtain ⟨ψ, g1, g2⟩ := hR₂ w a2 hsp
  have g := good_tr c.le g1 g2 ((hG d s c.A c.t c.KH c.KA c.K' w h h' c.spl hsp far c.similitudeGroupFacts₂).1 (a5 hsp))
  exact ⟨h, h', far, a4, g, a5 hsp, hR₁ w a1 _ hsp g⟩
include hy in
theorem dat (hG : GdT) {h : w ≠ s} {h' : w ≠ conjPlace d.K s} (hsp : SplitE d.E₀ w) (far : Far {s} w)
    (g2 : IsGoodSimilitudeLevel d (c.t.K₁' c.KH c.K') w) : ∃ (a : GLw w 2 →* H2 d s) (α : Fin 2 → ℂ) (cw : H2 d s) (z : ℂ),
    I2 d w ((p2 d s).ker.subtype.comp a) ∧ EigV w 2 ((ρH d s).comp a) y α ∧ IsOppositeCentralElement d w ((qw w : ℚ)⁻¹) cw.1 ∧
    ρH d s cw y = z • y ∧ Sp (localProjection s w) a c.KH (KOs w 2) ∧ TwistedShimuraCohomology.IsInc (c.A.ψ w h h') (c.t.iH.comp a) ∧
    cw ∈ Subgroup.center _ := by
  obtain ⟨-, ⟨a, ha⟩, G3, G4, G5, -⟩ := hG d s c.A c.t c.KH c.KA c.K' w h h' c.spl hsp far c.similitudeGroupFacts₂
  have S := (G3 a ha).2.2.2.2.2.2 g2
  have hq : (qw w : ℚ)⁻¹ ≠ 0 := by simpa using residueCard_ne_zero₆ w
  obtain ⟨cw, hc⟩ := G4 _ hq
  obtain ⟨α, hα⟩ := eig_ex S ((heckeSystem_levelAutomorphicForms c).fix hy.mem) fun φ => ⟨_, hy.eig (some φ)⟩
  obtain ⟨z, hz⟩ := hy.ctr _ ((prD c).cen (G5 _ cw hq hc).1)
  exact ⟨a, α, cw, z, ha, hα, hc, hz, S, (G3 a ha).2.2.2.1, (G5 _ cw hq hc).1⟩
end StableSubspaces
open StableSubspaces
theorem core (hT : TraceIdentityAtPlace) (hG : GdT) (h1 : X1) (h2 : X2) (h3 : X3) (h5 : X5) (hC : UnitarySimilitudeShimura.StC) (hCr : UnitarySimilitudeShimura.CrystallineSemisimplificationTwist)
    (hB1 : HilbertGaloisRepresentation.TwistedShimuraCohomology.FixedPointsViaConstantTerm) (hS : HilbertGaloisRepresentation.TwistedShimuraCohomology.StSoft) : SmallLevelRepresentation := by
  intro d s l _ ι c y lam hy
  have A := eventually_cofinite.1 ((almost hG hS c).and hy.gen)
  have hR := fun w (hw : w ∉ A.toFinset) => not_not.1 (mt A.mem_toFinset.2 hw)
  obtain ⟨w₁, hw₁, ψ, sp₁, gψ, M₁, hA⟩ := (c.full c.K c.sm).2 A.toFinset
  obtain ⟨k₁, k₁', far₁, l₁, gd₁, g₁, ⟨N₁⟩⟩ := (hR w₁ hw₁).1 sp₁
  obtain ⟨a₁, α₁, c₁, z₁, ha₁, hE₁, hc₁, hz₁, S₁, I₁, -⟩ := dat hy hG (h := k₁) (h' := k₁') sp₁ far₁ g₁
  have gen₁ := (hR w₁ hw₁).2 _ α₁ sp₁ ha₁ hE₁
  obtain ⟨Pm, hPm, hund⟩ := WeilDeligneTheory.exists_over d.K w₁
  let v₁ : Over d.K w₁ := ⟨Pm, hPm, hund.symm⟩
  have hl₁ : (l : Zb) ∉ v₁.P := fun h => l₁ (by
    rw [← hund, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact h)
  obtain ⟨σ₁, hσ₁⟩ := exists_frob d.K v₁.P
  obtain ⟨D₁, hD₁⟩ := hC d.K w₁ 2
  have hv : ∀ i, i ≠ 1 → ∀ x ∈ U0 c i, hk c.KH ((c.X.R i).comp c.t.iH) (centralHeckeLift S₁ hD₁.hf).1
      (hk c.KH ((c.X.R i).comp c.t.iH) (centralHeckeLift S₁ hD₁.hf).1 x) = 0 := fun i hi x hx => by
    have hf := ((prA c).fix.1 hx).1
    refine (S₁.heckeOperator_lift_eq hD₁.hf (heckeOperator_mem_fixedVectors₃ (S₁.heckeFunction_lift hD₁.hf) hf)).trans ?_
    refine (congrArg _ (S₁.heckeOperator_lift_eq hD₁.hf hf)).trans ?_
    exact van hS hB1 c.X (hyp c) c.sm M₁ v₁ sp₁ gψ gd₁ hl₁ hA I₁ hD₁ i hi x (u0_le c i hx)
  obtain ⟨n, r, hr, hss, htr, hloc⟩ := build hCr c.X c.sm (Wsp c ι lam) (leW c ι lam) fun g hg => eigenspace_stable_under_galois_operator c ι lam hg
  have pl := @fun w a α h h' => place ι hy (w := w) (a := a) (α := α) hT hG h1 h2 hC _ (eigenvalue_centralHeckeLift_ne_zero hy S₁ hD₁ hE₁ gen₁) hv
    hr htr (h := h) (h' := h')
  have hn := (pl _ _ _ _ _ N₁ v₁ sp₁ far₁ gd₁ g₁ hl₁ hσ₁ ha₁ hE₁ gen₁ hc₁ hz₁).1
  obtain ⟨⟨e, he, hfin⟩, hM⟩ := h5 _ _ _ y (c.similitudeGroupFacts₂.fin _ (oc2 c).1 (oc2 c).2).1 hy.mem hy.ne
  obtain ⟨Mf, hMf, hmem⟩ := hM (CF c.KH) (fun φ => hk c.KH (ρH d s) φ.1) (fun φ => lam (some φ))
    (fun φ f hf => ⟨(heckeSystem_levelAutomorphicForms c).st _ φ.2.1 f hf, fun hq g => by
      choose q hq using hq
      refine ⟨∑ δ ∈ sup φ.2.1, φ.1 δ.out * q (g * δ.out.1), ?_⟩
      rw [hk_eq φ.2.1, LinearMap.sum_apply, Finset.sum_apply, Rat.cast_sum]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [Rat.cast_mul, ← hq, Rat.cast_intCast, ← zsmul_eq_mul]; rfl⟩) fun φ => hy.eig (some φ)
  have ex : ∀ w : Pl d.K, ∃ β : Fin 2 → ℂ, w ∉ A.toFinset → SplitE d.E₀ w → β 0 + β 1 ∈ Mf ∧
      (β 0 * β 1) ^ e = (qw w : ℂ) ^ e ∧ ∀ v : Over d.K w, (l : Zb) ∉ v.P → ∀ φ, IsFrob d.K v.P φ →
        (gen r φ⁻¹).val.charpoly.map ι.toRingHom ^ 2 =
          ((X - Polynomial.C (β 0)) * (X - Polynomial.C (β 1))) ^ n := fun w => by
    by_cases hw : w ∉ A.toFinset ∧ SplitE d.E₀ w
    swap
    · exact ⟨0, fun a b => (hw ⟨a, b⟩).elim⟩
    obtain ⟨k, k', far, -, gd, g2, ⟨N⟩⟩ := (hR w hw.1).1 hw.2
    obtain ⟨a, α, cw, z, ha, hE, hc, hz, S, -, ce⟩ := dat hy hG (h := k) (h' := k') hw.2 far g2
    obtain ⟨-, ⟨g, hg, eg⟩, φS, -, eS, -⟩ := local_operators_eq_hecke hy S hE ce hz
    refine ⟨fun i => z * qw w / α i, fun _ _ => ⟨eS ▸ hmem φS, ?_, fun v hl φ hφ =>
      (pl _ _ _ _ _ N v hw.2 far gd g2 hl hφ ha hE ((hR w hw.1).2 _ α hw.2 ha hE) hc hz).2⟩⟩
    have := hfin g hg _ eg
    rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (Nat.cast_ne_zero.2 (residueCard_ne_zero₆ w)))] at this
  choose β hβ using ex
  obtain ⟨r', hr', hss', hcp, hcr⟩ := h3 d.K d.E₀ l n ι r β A.toFinset Mf e d.base hn hr hss hMf he hβ
  refine ⟨r', hr', hss', fun w h h' M v hsp far gd g2 => ⟨fun hl => hcr _ _ ((hloc w _ M v).1 hl),
    fun hl i α cw z hi hE hg hc hz => ⟨fun g hg => (hcp g hg.2).2 ((hloc w _ M v).2 hl g hg), fun φ hφ => ?_⟩⟩⟩
  obtain ⟨a, -, cw', -, ha, -, hc', -⟩ := dat hy hG (h := h) (h' := h') hsp far g2
  obtain ⟨hw, c₀, -, -, u⟩ := c.similitudeGroupFacts₂.cz w (qw w : ℚ)⁻¹ hsp (by simpa using residueCard_ne_zero₆ w)
  obtain ⟨i₀, -, -, -, -, u'⟩ := c.similitudeGroupFacts₂.inc w hw
  obtain rfl : i = (p2 d s).ker.subtype.comp a := (u' _ hi).trans (u' _ ha).symm
  obtain rfl : cw = cw'.1 := (u _ hc).trans (u _ hc').symm
  have p := (pl _ _ _ _ _ M v hsp far gd g2 hl hφ ha hE hg hc hz).2
  rw [← Polynomial.map_pow, (hcp _ (inv_mem hφ.1)).1, Polynomial.map_pow] at p
  rw [Fin.prod_univ_two]
  exact pow_inj ((Matrix.charpoly_monic _).map _) ((monic_X_sub_C _).mul (monic_X_sub_C _)) hn p
end HilbertGaloisRepresentation
end
end
