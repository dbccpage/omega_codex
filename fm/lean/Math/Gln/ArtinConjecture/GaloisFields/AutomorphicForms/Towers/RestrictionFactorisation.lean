import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalLanglandsHypotheses
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.topField
open ArtinGalois.SupportRestrictionCharacters ArtinGalois.DeepPlaceCyclicExtension

def Fac {x y z : LocalCorrespondence.LF} (j1 : LocalCorrespondence.Ext x y) (j2 : LocalCorrespondence.Ext y z) (j : LocalCorrespondence.Ext x z) : Prop :=
  ∀ (w'' : z.W) (w : x.W), j.Im w'' w → ∃ w' : y.W, j2.Im w'' w' ∧ j1.Im w' w

theorem isResS_trans {x y z : LocalCorrespondence.LF} {n : ℕ} {j1 : LocalCorrespondence.Ext x y} {j2 : LocalCorrespondence.Ext y z} {j : LocalCorrespondence.Ext x z}
    (hf : Fac j1 j2 j) {V : LocalCorrespondence.WD x n} {V1 : LocalCorrespondence.WD y n} {V2 : LocalCorrespondence.WD z n}
    (h1 : IsResS j1 V V1) (h2 : IsResS j2 V1 V2) : IsResS j V V2 := by
  obtain ⟨X1, hX1⟩ := h1
  obtain ⟨X2, hX2⟩ := h2
  refine ⟨X2 * X1, fun w'' w h => ?_⟩
  obtain ⟨w', a, b⟩ := hf w'' w h
  rw [Units.val_mul, ← mul_assoc, hX2 _ _ a, mul_assoc, hX1 _ _ b, mul_assoc]

theorem fac_of_compat_ext (hS : LocalCorrespondence.LocalDataNonempty) {x y z : LocalCorrespondence.LF} {j1 : LocalCorrespondence.Ext x y} {j2 : LocalCorrespondence.Ext y z} {j : LocalCorrespondence.Ext x z}
    (h : Compat j1 j2 j) : Fac j1 j2 j := by
  intro w'' w hw
  obtain ⟨w', hw', -⟩ := hS.2.1 y z j2 w''
  obtain ⟨w0, hw0, -⟩ := hS.2.1 x y j1 w'
  have e : w0 = w := by
    obtain ⟨v, -, hv⟩ := hS.2.1 x z j w''
    exact (hv w0 (h w'' w' w0 hw' hw0)).trans (hv w hw).symm
  exact ⟨w', hw', e ▸ hw0⟩

theorem isResS_of_isRes {x y : LocalCorrespondence.LF} {n : ℕ} {j : LocalCorrespondence.Ext x y} {V : LocalCorrespondence.WD x n} {U : LocalCorrespondence.WD y n}
    (h : LocalCorrespondence.WD.IsRes j V U) : IsResS j V U := by
  obtain ⟨X, -, hX⟩ := h
  exact ⟨X, hX⟩

theorem im_mul {x y : LocalCorrespondence.LF} (j : LocalCorrespondence.Ext x y) {a' b' : y.W} {a b : x.W} (ha : j.Im a' a) (hb : j.Im b' b) :
    j.Im (a' * b') (a * b) := by
  intro z
  show j.b (a.1.1 (b.1.1 z)) = a'.1.1 (b'.1.1 (j.b z))
  rw [ha, hb]

theorem im_one {x y : LocalCorrespondence.LF} (j : LocalCorrespondence.Ext x y) : j.Im 1 1 := fun _ => rfl

end ArtinGaloisProofs.topField

namespace ArtinGaloisProofs.topField
open ArtinGalois.SupportRestrictionCharacters ArtinGalois.DeepPlaceCyclicExtension

def resHom (hS : LocalCorrespondence.LocalDataNonempty) {x y : LocalCorrespondence.LF} (j : LocalCorrespondence.Ext x y) : y.W →* x.W where
  toFun w' := (hS.2.1 x y j w').exists.choose
  map_one' := ((hS.2.1 x y j 1).unique (hS.2.1 x y j 1).exists.choose_spec (im_one j))
  map_mul' a b := (hS.2.1 x y j (a * b)).unique (hS.2.1 x y j (a * b)).exists.choose_spec
    (im_mul j (hS.2.1 x y j a).exists.choose_spec (hS.2.1 x y j b).exists.choose_spec)

theorem resHom_im (hS : LocalCorrespondence.LocalDataNonempty) {x y : LocalCorrespondence.LF} (j : LocalCorrespondence.Ext x y) (w' : y.W) : j.Im w' (resHom hS j w') :=
  (hS.2.1 x y j w').exists.choose_spec

theorem isSumOfCharacters_of_isResS (hS : LocalCorrespondence.LocalDataNonempty) {x y : LocalCorrespondence.LF} {n : ℕ} {j : LocalCorrespondence.Ext x y} {V : LocalCorrespondence.WD x n} {U : LocalCorrespondence.WD y n}
    (h : IsResS j V U) (hV : IsSumOfCharacters V) : IsSumOfCharacters U := by
  obtain ⟨χ, Xv, hXv⟩ := hV
  obtain ⟨X, hX⟩ := h
  refine ⟨fun a => (χ a).comp (resHom hS j), X * Xv, fun w' => ?_⟩
  rw [Units.val_mul, ← mul_assoc, hX _ _ (resHom_im hS j w'), mul_assoc, hXv, ← mul_assoc]
  rfl

end ArtinGaloisProofs.topField

namespace ArtinGaloisProofs.topField
open ArtinGalois.SupportRestrictionCharacters ArtinGalois.DeepPlaceCyclicExtension

def comp {x y z : LocalCorrespondence.LF} (e0 : LocalCorrespondence.Ext x y) (e1 : LocalCorrespondence.Ext y z) : LocalCorrespondence.Ext x z where
  f := e1.f.comp e0.f
  cont := e1.cont.comp e0.cont
  b := e0.b.trans e1.b
  comm a := by
    show e1.b (e0.b _) = _
    rw [e0.comm, e1.comm]
    rfl

theorem fac_comp (hS : LocalCorrespondence.LocalDataNonempty) {x y z : LocalCorrespondence.LF} (e0 : LocalCorrespondence.Ext x y) (e1 : LocalCorrespondence.Ext y z) : Fac e0 e1 (comp e0 e1) := by
  intro w'' w hw
  refine ⟨resHom hS e1 w'', resHom_im hS e1 w'', fun z => e1.b.injective ?_⟩
  have h1 := hw z
  have h2 := resHom_im hS e1 w'' (e0.b z)
  exact h1.trans h2.symm

theorem over_comp {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra F K] [Algebra K M] [Algebra F M] (h : ∀ a : F, algebraMap K M (algebraMap F K a) = algebraMap F M a)
    {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} {u : RamanujanSelberg.Pl M} (e0 : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) (e1 : LocalCorrespondence.Ext (LocalCorrespondence.lf w) (LocalCorrespondence.lf u))
    (h0 : e0.Over) (h1 : e1.Over) : (comp e0 e1).Over := by
  intro a
  show e1.f (e0.f _) = _
  rw [h0 a, h1, h]

theorem isResS_mid (hS : LocalCorrespondence.LocalDataNonempty) {x y z : LocalCorrespondence.LF} {n : ℕ} {jw : LocalCorrespondence.Ext x y} {i : LocalCorrespondence.Ext y z} {j1 : LocalCorrespondence.Ext x z}
    (hc : Compat jw i j1) {V : LocalCorrespondence.WD x n} {V0 : LocalCorrespondence.WD y n} {V1 : LocalCorrespondence.WD z n}
    (h0 : IsResS jw V V0) (h1 : IsResS j1 V V1) : IsResS i V0 V1 := by
  obtain ⟨X0, hX0⟩ := h0
  obtain ⟨X1, hX1⟩ := h1
  refine ⟨X1 * X0⁻¹, fun w' wy hw => ?_⟩
  have hw1 := hc w' wy (resHom hS jw wy) hw (resHom_im hS jw wy)
  have e0 := hX0 wy _ (resHom_im hS jw wy)
  have e0' : V.ρ (resHom hS jw wy) * (X0⁻¹ : GL (Fin n) ℂ).val = (X0⁻¹ : GL (Fin n) ℂ).val * V0.ρ wy := by
    calc V.ρ (resHom hS jw wy) * (X0⁻¹ : GL (Fin n) ℂ).val
        = (X0⁻¹ : GL (Fin n) ℂ).val * (X0.val * V.ρ (resHom hS jw wy)) * (X0⁻¹ : GL (Fin n) ℂ).val := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (X0⁻¹ : GL (Fin n) ℂ).val * V0.ρ wy := by
          rw [← e0, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  rw [Units.val_mul, ← mul_assoc, hX1 _ _ hw1, mul_assoc, e0', ← mul_assoc]

theorem isResS_iso {x y : LocalCorrespondence.LF} {n : ℕ} {j : LocalCorrespondence.Ext x y} {V : LocalCorrespondence.WD x n} {U U' : LocalCorrespondence.WD y n}
    (h : IsResS j V U) (hi : LocalCorrespondence.WD.Iso U' U) : IsResS j V U' := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨Y, -, hY⟩ := hi
  refine ⟨Y⁻¹ * X, fun w' w hw => ?_⟩
  have e : U'.ρ w' * (Y⁻¹ : GL (Fin n) ℂ).val = (Y⁻¹ : GL (Fin n) ℂ).val * U.ρ w' := by
    calc U'.ρ w' * (Y⁻¹ : GL (Fin n) ℂ).val
        = (Y⁻¹ : GL (Fin n) ℂ).val * (Y.val * U'.ρ w') * (Y⁻¹ : GL (Fin n) ℂ).val := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (Y⁻¹ : GL (Fin n) ℂ).val * U.ρ w' := by
          rw [← hY, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  rw [Units.val_mul, ← mul_assoc, e, mul_assoc, hX _ _ hw, ← mul_assoc]

theorem isSumOfCharacters_cast {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (U : LocalCorrespondence.WD x n) (hU : IsSumOfCharacters (h ▸ U : LocalCorrespondence.WD x m)) : IsSumOfCharacters U := by
  subst h
  exact hU

theorem isResS_cast {x y : LocalCorrespondence.LF} {n m : ℕ} {j : LocalCorrespondence.Ext x y} (h : n = m) (U : LocalCorrespondence.WD y n) (U' : LocalCorrespondence.WD y m)
    (V : LocalCorrespondence.WD x m) (hI : LocalCorrespondence.WD.Iso (h ▸ U : LocalCorrespondence.WD y m) U') (hR : IsResS j V U') :
    IsResS j V (h ▸ U : LocalCorrespondence.WD y m) := isResS_iso hR hI

theorem bounded_of_isRestriction (hS : LocalCorrespondence.LocalDataNonempty) {x y : LocalCorrespondence.LF} {n : ℕ} {j : LocalCorrespondence.Ext x y} {V : LocalCorrespondence.WD x n} {U : LocalCorrespondence.WD y n}
    (h : IsResS j V U) (hb : ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage V) : ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage U := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨C, hC⟩ := hb
  refine ⟨∑ i, ∑ k, ∑ l, ∑ m, ‖X.val i k‖ * C * ‖(X⁻¹ : GL (Fin n) ℂ).val l m‖, fun w' i m => ?_⟩
  have e : U.ρ w' = X.val * V.ρ (resHom hS j w') * (X⁻¹ : GL (Fin n) ℂ).val := by
    rw [← hX _ _ (resHom_im hS j w'), mul_assoc, Units.mul_inv, mul_one]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (resHom hS j w') i i)
  rw [e]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  set Y : Matrix (Fin n) (Fin n) ℂ := (X⁻¹ : GL (Fin n) ℂ).val
  calc ‖∑ l, ∑ k, X.val i k * V.ρ (resHom hS j w') k l * Y l m‖
      ≤ ∑ l, ∑ k, ‖X.val i k‖ * C * ‖Y l m‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul, norm_mul]
        gcongr
        exact hC _ _ _
    _ = ∑ k, ∑ l, ‖X.val i k‖ * C * ‖Y l m‖ := Finset.sum_comm
    _ ≤ ∑ k, ∑ l, ∑ m', ‖X.val i k‖ * C * ‖Y l m'‖ := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
        exact Finset.single_le_sum (f := fun m' => ‖X.val i k‖ * C * ‖Y l m'‖)
          (fun _ _ => by positivity) (Finset.mem_univ m)
    _ ≤ ∑ i', ∑ k, ∑ l, ∑ m', ‖X.val i' k‖ * C * ‖Y l m'‖ :=
        Finset.single_le_sum (f := fun i' => ∑ k, ∑ l, ∑ m', ‖X.val i' k‖ * C * ‖Y l m'‖)
          (fun _ _ => by positivity) (Finset.mem_univ i)

end ArtinGaloisProofs.topField

namespace ArtinGaloisProofs.topField
open NumberField IsDedekindDomain

theorem under_fld {E E' E'' : DworkFamily.St.Fld} [NumberField E] [NumberField E'] [NumberField E''] (h : E ≤ E') (h' : E' ≤ E'')
    (u : RamanujanSelberg.Pl E'') : letI := ArtinGalois.alg h; letI := ArtinGalois.alg h'; letI := ArtinGalois.alg (h.trans h');
    (u.under (𝓞 E')).under (𝓞 E) = u.under (𝓞 E) := by
  letI := ArtinGalois.alg h; letI := ArtinGalois.alg h'; letI := ArtinGalois.alg (h.trans h')
  ext1
  simp only [HeightOneSpectrum.under, Ideal.under]
  rw [Ideal.comap_comap]
  rfl

end ArtinGaloisProofs.topField
