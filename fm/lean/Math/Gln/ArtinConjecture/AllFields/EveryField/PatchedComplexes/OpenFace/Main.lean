import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.CellTrace
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.HeckePolynomial
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology Filter
namespace ArtinAllFields.EF.Sh.Face
open Ch _root_.ArtinAllFields.Cx Lc
variable {p n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)} {b : Bool} {E E' : Set Bool} {π : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)}
variable {W₁ W₂ : Type} [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] {μ : W₁ →ₗ[R] W₂ →ₗ[R] W}
  {π₁ : Submodule R (GA K n → W₁)} {π₂ : Submodule R (GA K n' → W₂)}

theorem isChange_sys {R' W' : Type} [CommRing R'] [AddCommGroup W'] [Module R' W'] {φ : R →+* R'} (w : W₁ →ₛₗ[φ] W') {π' : Submodule R' (GA K n → W')}
    (h : ∀ f ∈ π₁, w ∘ f ∈ π') (A) : IsChange w (X.sys (coef S (cong p K n) π₁) A) (X.sys (coef S (cong p K n) π') A) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ m => coef_pointwise m (fun _ => w) (by simp) (by simp) (by simp) fun _ => h,
    fun _ _ m y k => (congrArg w (m y k)).trans w.map_zero⟩

namespace IsStep
variable (h : IsStep X S π σ)
include h

theorem isCocycle {tr} (k : (cellSite n n' R X S b).IsCocycle (deg K * (n * n')) tr) :
    (parSys X S b π).IsCocycle (leviSys X S σ) (fun γ => (split b γ.1).2) (leviVertex b) (deg K * (n * n')) (endCap X S b tr) := Face.isCocycle h k

theorem isCo_endCo (hb : b ∈ E) : (ends X S π E).IsCo (endCo X S b (cellTr n n' R X S b) (leviSys X S σ).of) := Face.isCo_endCo h hb

theorem toLevi_comp (b) : toLevi X S b π σ {b} ∘ₗ (parSys X S b π).map _ id id =
    (parSys X S b π).cap _ (leviVertex b) (deg K * (n * n')) (endCap X S b (cellTr n n' R X S b)) := Face.toLevi_comp h b

theorem isEquiv_toLevi (b) : Ch.IsEquiv R (-(deg K * (n * n') : ℕ)) (toLevi X S b π σ {b}) := Face.isEquiv_toLevi h b

variable (k : IsProd p S σ μ π₁ π₂)
include k

theorem isEquiv (b) : Ch.IsEquiv R (-(deg K * (n * n') : ℕ)) (endMap X S b π σ μ π₁ π₂ {b}) := ((k.kunneth X).2.comp (h.isEquiv_toLevi b)).cast (add_zero _)

theorem endMap_change {R' W' W₁' W₂' : Type} [CommRing R'] [Algebra ℤ_[p] R'] [AddCommGroup W'] [Module R' W'] [AddCommGroup W₁'] [Module R' W₁']
    [AddCommGroup W₂'] [Module R' W₂'] {σ' : Submodule R' (LeviGroup n n' (Af K) → W')} {μ' : W₁' →ₗ[R'] W₂' →ₗ[R'] W'} {π' π₁' π₂'} (h' : IsStep X S π' σ')
    (k' : IsProd p S σ' μ' π₁' π₂') (hb : b ∈ E) {φ : R →+* R'} (w : W →ₛₗ[φ] W') (w₁ : W₁ →ₛₗ[φ] W₁') (w₂ : W₂ →ₛₗ[φ] W₂')
    (hμ : ∀ x y, w (μ x y) = μ' (w₁ x) (w₂ y)) (hπ : ∀ f ∈ π, w ∘ f ∈ π') (h₁ : ∀ f ∈ π₁, w₁ ∘ f ∈ π₁') (h₂ : ∀ f ∈ π₂, w₂ ∘ f ∈ π₂') (x) :
    endMap X S b π' σ' μ' π₁' π₂' E (change w _ _ x) = TensorProduct.map (change w₁ _ _) (change w₂ _ _) (endMap X S b π σ μ π₁ π₂ E x) := by
  have c₀ := isChange_sys (X := X) (S := S) w hπ
  have c : IsChange w (ends X S π E) (ends X S π' E) := ⟨rfl, fun _ _ => rfl, fun s f m => ⟨(c₀ ∅).sub s f m.1, (c₀ _).null s f m.2⟩, (c₀ _).null⟩
  have c₁ := isChange_sys (X := X) (S := S) w₁ h₁ ∅
  have c₂ := isChange_sys (X := X) (S := S) w₂ h₂ ∅
  have aw (r) : ∀ f ∈ lcoef p S σ, w ∘ f ∈ lcoef p S σ' ∧ leviAlexanderWhitney X S σ' μ' π₁' π₂' (Sys.of _ r (w ∘ f)) =
      TensorProduct.map (change w₁ _ _) (change w₂ _ _) (leviAlexanderWhitney X S σ μ π₁ π₂ (Sys.of _ r f)) := by
    refine k.induct (fun f hf g hg => ?_) fun f hf g hg a a' => ?_
    · rw [show w ∘ box μ f g = box μ' (w₁ ∘ f) (w₂ ∘ g) from funext fun _ => hμ _ _, (k.kunneth X).1 r f hf g hg,
        (k'.kunneth X).1 r _ (c₁.sub [] f hf) _ (c₂.sub [] g hg), map_sum]
      exact ⟨k'.mem (c₁.sub [] f hf) (c₂.sub [] g hg), Finset.sum_congr rfl fun i _ => by rw [TensorProduct.map_tmul, c₁.of hf, c₂.of hg]⟩
    · rw [map_comp_add, of_add hf hg, of_add a.1 a'.1]
      exact ⟨add_mem a.1 a'.1, by simp only [map_add, a.2, a'.2]⟩
  induction x using Sys.Ch.ind' with
  | zero => simp only [map_zero]
  | add x y a b => simp only [map_add, a, b]
  | of s ne f m =>
    simp only [endMap, LinearMap.comp_apply, toLevi]
    rw [c.of m, (h.isCo_endCo hb).desc_of m, (h'.isCo_endCo hb).desc_of (c.sub s f m), endCo, endCo]
    split_ifs with ex
    swap; simp only [map_zero]
    have sh := ex.choose_spec
    generalize ex.choose = γ at sh ⊢
    by_cases inn : Inner₂ ((s.map (γ • ·)).map (leviVertex b))
    swap; simp only [cup, of_take inn, map_zero]
    have m' := mem_parCoef (f := fun a => f ((X.emb γ)⁻¹ * a)) (E := E) h (by simpa) sh (X.valid_rel.sub_act γ s f m) inn
    have T : IsCellTrace X S b (cellTr n n' R X S b) := isCellTrace h.lev
    rw [cup, cup, ← (aw _ _ (endCap_mem h T.cocycle _ m')).2]
    refine congrArg _ (congrArg _ (funext fun y => ?_))
    have he : φ (cellWt R X S b y) = cellWt R' X S b y := EndMap.map_padic h'.nil φ _
    simp only [endCap, Function.comp_apply, map_smulₛₗ, he]
    rw [← integ_mapₛₗ (T.cocycle.dist _ trivial) (isSch_cell h m' y) w]
    simp only [cellTr, EndMap.map_padic h'.nil]; rfl

theorem endMap_hecke (hb : b ∈ E) {v} (hv : v ∉ S) (i : ℕ) : endMap X S b π σ μ π₁ π₂ E ∘ₗ hecke v i _ =
    (∑ j ∈ Finset.range (i + 1), (Ideal.absNorm v.asIdeal : R) ^ (n' * j) • TensorProduct.map (hecke v j _) (hecke v (i - j) _)) ∘ₗ
      endMap X S b π σ μ π₁ π₂ E := Sys.hom_ext fun s ne f m => by
  have M : (ends X S π E).IsMap (ends X S π E) id id (heckeP v i) := HeckeOperators.isMap_rel X h.lev hv (X.isSupp_allow h.lev) (X.isSupp_allow h.lev) i
  simp only [endMap, LinearMap.comp_apply, toLevi]
  rw [show hecke v i (ends X S π E) (Sys.of _ s f) = _ from M.map_of m, (h.isCo_endCo hb).desc_of m, (h.isCo_endCo hb).desc_of (M.sub s ne f m), List.map_id,
    endCo, endCo]
  split_ifs with ex
  swap; simp only [map_zero]
  have sh := ex.choose_spec
  generalize ex.choose = γ at sh ⊢
  by_cases inn : Inner₂ ((s.map (γ • ·)).map (leviVertex b))
  swap; simp only [cup, of_take inn, map_zero]
  have m' := mem_parCoef (f := fun a => f ((X.emb γ)⁻¹ * a)) (E := E) h (by simpa) sh (X.valid_rel.sub_act γ s f m) inn
  have T : IsCellTrace X S b (cellTr n n' R X S b) := isCellTrace h.lev
  rw [← HeckeOperators.heckeP_left]
  exact alexanderWhitney_endCap h.lev hv k T (k.kunneth X).1 (HeckeOperators.sph_of h.lev hv m'.1.2.1) (isSch_cell h m') (endCap_mem h T.cocycle _ m')

end ArtinAllFields.EF.Sh.Face.IsStep
