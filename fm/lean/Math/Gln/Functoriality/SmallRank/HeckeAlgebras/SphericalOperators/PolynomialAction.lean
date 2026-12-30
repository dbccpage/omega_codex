import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeOperators
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.HeckeCommutation
variable {W σ : Type} [AddCommGroup W] [Module ℂ W] [Fintype σ]

theorem poly_rep (T : σ → Module.End ℂ W) (hc : ∀ p q, Commute (T p) (T q)) :
    ∃ Ψ : MvPolynomial σ ℂ →ₐ[ℂ] Module.End ℂ W, ∀ P (y : W), Ψ P y =
      ∑ m ∈ P.support, P.coeff m • ((Finset.univ.toList).foldr (fun p ψ => (T p)^[m p] ψ) y) := by
  have hcomm : ∀ a ∈ Set.range T, ∀ b ∈ Set.range T, a * b = b * a := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩; exact (hc p q).eq
  letI : CommRing (Algebra.adjoin ℂ (Set.range T)) := Algebra.adjoinCommRingOfComm ℂ (fun a_ ha_ b_ hb_ _ => (hcomm) a_ ha_ b_ hb_)
  let T' : σ → Algebra.adjoin ℂ (Set.range T) := fun p => ⟨T p, Algebra.subset_adjoin ⟨p, rfl⟩⟩
  have key : ∀ (m : σ →₀ ℕ) (L : List σ) (y : W),
      ((L.map fun p => T' p ^ m p).prod : Algebra.adjoin ℂ (Set.range T)).1 y =
        L.foldr (fun p ψ => (T p)^[m p] ψ) y := by
    intro m L y
    induction L with
    | nil => rfl
    | cons p L ih =>
      rw [List.map_cons, List.prod_cons, List.foldr_cons, ← ih]
      show ((T' p ^ m p).1 * _) y = _
      rw [Module.End.mul_apply, SubmonoidClass.coe_pow, Module.End.pow_apply]
  refine ⟨(Algebra.adjoin ℂ (Set.range T)).val.comp (MvPolynomial.aeval T'), fun P y => ?_⟩
  rw [AlgHom.comp_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp only [map_sum, Subalgebra.val_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← key, ← Finset.prod_map_toList, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rfl
end TwistedTraceFormula.HeckeCommutation
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.HeckeCommutation
variable {G : Type} [Group G] (K : Subgroup G)

def ind (t g : G) : ℤ := if ∃ a ∈ K, ∃ b ∈ K, g = a * t * b then 1 else 0

variable {K}
theorem ind_l {t a : G} (ha : a ∈ K) (g : G) : ind K t (a * g) = ind K t g := by
  unfold ind
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro ⟨u, hu, b, hb, e⟩
    exact ⟨a⁻¹ * u, mul_mem (inv_mem ha) hu, b, hb, by simp [mul_assoc, ← e]⟩
  · rintro ⟨u, hu, b, hb, e⟩
    exact ⟨a * u, mul_mem ha hu, b, hb, by simp [mul_assoc, e]⟩
theorem ind_r {t a : G} (ha : a ∈ K) (g : G) : ind K t (g * a) = ind K t g := by
  unfold ind
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro ⟨u, hu, b, hb, e⟩
    exact ⟨u, hu, b * a⁻¹, mul_mem hb (inv_mem ha), by rw [← mul_assoc, ← e]; simp⟩
  · rintro ⟨u, hu, b, hb, e⟩
    exact ⟨u, hu, b * a, mul_mem hb ha, by rw [e]; simp [mul_assoc]⟩
theorem ind_out {t : G} (δ : G ⧸ K) : ind K t δ.out ≠ 0 ↔ δ ∈ UnitaryTraceComparison.dc K t := by
  constructor
  · intro h
    have h' : ∃ a ∈ K, ∃ b ∈ K, δ.out = a * t * b := by
      by_contra x; exact h (if_neg x)
    obtain ⟨a, ha, b, hb, e⟩ := h'
    refine ⟨a, ha, ?_⟩
    rw [← QuotientGroup.out_eq' δ, e, QuotientGroup.eq]
    simpa [mul_assoc] using hb
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K (u * t)
    rw [e, ind, if_pos ⟨u, hu, k, k.2, rfl⟩]
    exact one_ne_zero
theorem isHeckeFunction_indicator {t : G} (hf : (UnitaryTraceComparison.dc K t).Finite) : UnitarySimilitudeShimura.HFn K (ind K t) :=
  ⟨fun _ ha g => ⟨ind_l ha g, ind_r ha g⟩, hf.subset fun δ h => (ind_out δ).1 h⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V)

theorem hecke_indicator_apply_eq_sum {t : G} (hf : (UnitaryTraceComparison.dc K t).Finite) (y : V) :
    UnitarySimilitudeShimura.hk K ρ (ind K t) y = ∑ c ∈ hf.toFinset, ρ c.out y := by
  rw [UnitarySimilitudeShimura.Hk.hk_apply_eq_sum_of_support_subset _ hf.toFinset fun δ h => by
    by_contra x; exact h (hf.mem_toFinset.2 ((ind_out δ).1 x))]
  refine Finset.sum_congr rfl fun c hc => ?_
  have h := (ind_out c).2 (hf.mem_toFinset.1 hc)
  have : ind K t c.out = 1 := by
    unfold ind at h ⊢
    split_ifs at h ⊢ with x
    · rfl
    · exact absurd rfl h
  rw [this, one_smul]

theorem hk_ind_comm_of_mem_fixK (τ : G → G) (hm : ∀ x y, τ (x * y) = τ y * τ x) (hi : ∀ x, τ (τ x) = x)
    (hU : ∀ k ∈ K, τ k ∈ K) (hd : ∀ g, ∃ k ∈ K, ∃ k' ∈ K, τ g = k * g * k') {s t : G}
    (hs : (UnitaryTraceComparison.dc K s).Finite) (ht : (UnitaryTraceComparison.dc K t).Finite) {y : V} (hy : y ∈ UnitarySimilitudeShimura.subgroupFixedVectors K ρ) :
    UnitarySimilitudeShimura.hk K ρ (ind K s) (UnitarySimilitudeShimura.hk K ρ (ind K t) y) = UnitarySimilitudeShimura.hk K ρ (ind K t) (UnitarySimilitudeShimura.hk K ρ (ind K s) y) := by
  rw [← UnitarySimilitudeShimura.Hk.heckeOperator_conv (isHeckeFunction_indicator hs) (isHeckeFunction_indicator ht) hy, ← UnitarySimilitudeShimura.Hk.heckeOperator_conv (isHeckeFunction_indicator ht) (isHeckeFunction_indicator hs) hy,
    UnitarySimilitudeShimura.LocalHeckeLift.gelfand τ hm hi hU hd (isHeckeFunction_indicator hs) (isHeckeFunction_indicator ht)]

theorem hecke_commute_of_commute {B : Module.End ℂ V} (hB : ∀ g, Commute (ρ g) B) {φ : G → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) :
    Commute (UnitarySimilitudeShimura.hk K ρ φ) B := by
  rw [UnitarySimilitudeShimura.Hk.hk_eq hφ]
  exact Commute.sum_left _ _ _ fun δ _ => (hB _).smul_left _

def rr {Γ : Type} [Group Γ] (i : G →* Γ) : G →* Module.End ℂ (Γ → ℂ) where
  toFun g := { toFun := fun f x => f (x * i g), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' a b := by ext f x; simp [mul_assoc]
theorem rightRegular_apply₂ {Γ : Type} [Group Γ] (i : G →* Γ) (g : G) (f : Γ → ℂ) (x : Γ) : rr i g f x = f (x * i g) := rfl
end TwistedTraceFormula.HeckeCommutation
end
end
