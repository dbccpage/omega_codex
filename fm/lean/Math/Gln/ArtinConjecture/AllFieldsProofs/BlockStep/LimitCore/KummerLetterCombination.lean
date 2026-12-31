import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitCore.Linearity
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitCore.ClassFunctions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassFunctionLimit
open ArtinAllFields CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh

variable {p n : ℕ} [Fact p.Prime] [NeZero n] {K R H : Type} [Group H] [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) {S T : Set (Pl K)}

theorem zeta_comb (lev : IsLev p T) (le : S ⊆ T) (nil : IsNilpotent (p : R)) (κ : X.KroneckerData R) (𝔅 : Set (GA K n × H × R)) (A : Set (Pos K)) (V) {r : ℕ}
    (c : Fin (r + 1) → ZMod p) (ψ : Fin (r + 1) → ArtinAllFields.Zeta.Chr p K) (hψ : ∀ a, IsClassFn T (ψ a)) (χ : (Af K)ˣ →* Rˣ) (hχ : IsClassFn T χ) :
    ∃ h, (Oper.nat 𝔅 (Oper.zeta X S T (ArtinAllFields.Zeta.kernel κ n n) fun z => (((∑ a, c a * (ψ a z).toAdd : ZMod p)).val : R) * (χ z⁻¹ : R)) A).app V =
      ∑ a, ((c a).val : R) • (Oper.nat 𝔅 (Oper.zeta X S T (ArtinAllFields.Zeta.kernel κ n n) fun z => ((ψ a z).toAdd.val : R) * (χ z⁻¹ : R)) A).app V + (p : R) • h := by
  classical
  let Z : ((Af K)ˣ → R) → _ := fun la => (Oper.nat 𝔅 (Oper.zeta X S T (ArtinAllFields.Zeta.kernel κ n n) la) A).app V
  let Ψ : (Af K)ˣ → (Fin (r + 1) → Multiplicative (ZMod p)) × Rˣ := fun z => (fun a => ψ a z, χ z)
  have hΨ : IsClassFn T Ψ := classFn_pair (classFn_pi hψ) hχ
  have fac : ∀ {la : (Af K)ˣ → R}, (∀ z z', (∀ a, ψ a z = ψ a z') → χ z = χ z' → la z = la z') → IsClassFn T la := fun h =>
    classFn_of_factor hΨ fun z z' e => h z z' (fun a => congrFun (congrArg Prod.fst e) a) (congrArg Prod.snd e)
  have lin : ∀ la la', IsClassFn T la → IsClassFn T la' → ∀ q : R, Z (q • la + la') = q • Z la + Z la' := fun la la' h h' q => by
    simp only [Z]
    rw [Oper.zeta_linear (Side.isStdZ lev nil (ArtinAllFields.Zeta.isKernel κ n n) h) (Side.isStdZ lev nil (ArtinAllFields.Zeta.isKernel κ n n) h') le q, nat_linear]
  have c0 : IsClassFn T (0 : (Af K)ˣ → R) := fac fun _ _ _ _ => rfl
  have z0 : Z 0 = 0 := by
    have := lin 0 0 c0 c0 (-1)
    simp only [smul_zero, add_zero, neg_smul, one_smul] at this
    have h2 : Z 0 = Z 0 + Z 0 := by simpa using lin 0 0 c0 c0 1
    simpa using h2
  let ℓ : Fin (r + 1) → (Af K)ˣ → R := fun a z => ((ψ a z).toAdd.val : R) * (χ z⁻¹ : R)
  have hℓ : ∀ a, IsClassFn T (ℓ a) := fun a => fac fun z z' e e' => by simp only [ℓ, map_inv, e a, e']
  let hf : (Af K)ˣ → R := fun z => (((∑ a, (c a).val * (ψ a z).toAdd.val) / p : ℕ) : R) * (χ z⁻¹ : R)
  have hhf : IsClassFn T hf := fac fun z z' e e' => by simp only [hf, map_inv, e, e']
  let G : Finset (Fin (r + 1)) → (Af K)ˣ → R := fun s => ∑ a ∈ s, ((c a).val : R) • ℓ a
  have hG : ∀ s, IsClassFn T (G s) := fun s => fac fun z z' e e' => by simp only [G, Finset.sum_apply, Pi.smul_apply, ℓ, map_inv, e, e']
  have ZG : ∀ s, Z (G s) = ∑ a ∈ s, ((c a).val : R) • Z (ℓ a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [G] using z0
    | insert b s hb ih =>
      have e : G (insert b s) = ((c b).val : R) • ℓ b + G s := by simp only [G, Finset.sum_insert hb]
      rw [e, lin _ _ (hℓ b) (hG s), ih, Finset.sum_insert hb]
  have key : (fun z => (((∑ a, c a * (ψ a z).toAdd : ZMod p)).val : R) * (χ z⁻¹ : R)) = (-(p : R)) • hf + G Finset.univ := by
    funext z
    simp only [hf, G, ℓ, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    set N := ∑ a, (c a).val * (ψ a z).toAdd.val with hN
    have hv : ((∑ a, c a * (ψ a z).toAdd : ZMod p)).val = N % p := by
      rw [← ZMod.val_natCast, hN]
      congr 1
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id]
    have hm : ((N % p : ℕ) : R) + (p : R) * ((N / p : ℕ) : R) = (N : R) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div N p]
    have hs : ∑ a, ((c a).val : R) * (((ψ a z).toAdd.val : R) * (χ z⁻¹ : R)) = (N : R) * (χ z⁻¹ : R) := by
      rw [hN]; push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [hv, hs]
    linear_combination (χ z⁻¹ : R) * hm
  refine ⟨-Z hf, ?_⟩
  show Z _ = _
  rw [key, lin _ _ hhf (hG _), ZG]
  simp only [neg_smul, smul_neg]
  abel

end ArtinAllFieldsProofs.ClassFunctionLimit
