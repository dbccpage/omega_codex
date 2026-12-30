import Gln.ArtinConjecture.GaloisFields.LieTheory.ExteriorWeightSpace.AdjointBrackets
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ExteriorPowerWeights
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam exteriorPower

theorem Wop_bracket {M : Type} [AddCommGroup M] [Module ℂ M] (m : ℕ) (A A' : M →ₗ[ℂ] M)
    (y : ⋀[ℂ]^m M × ⋀[ℂ]^(m + 1) M) :
    Wop m A (Wop m A' y) = Wop m (A ∘ₗ A' - A' ∘ₗ A) y + Wop m A' (Wop m A y) := by
  rw [Wop_comm, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, sub_add_cancel]

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (e : Fin D.β ≃ PositiveRootIndex₂ D j) (t : T0 D)

abbrev WW : Type := ⋀[ℂ]^D.β (ComplexLieAlgebraCoordinates D) × ⋀[ℂ]^(D.β + 1) (ComplexLieAlgebraCoordinates D)

def nv : Fin D.β → ComplexLieAlgebraCoordinates D := fun m => rv D j (e m)

def wv : Fin (D.β + 1) → ComplexLieAlgebraCoordinates D := Fin.append (nv D j e) (fun _ : Fin 1 => dg D t)

def w0 : WW D := (ιMulti ℂ D.β (nv D j e), ιMulti ℂ (D.β + 1) (wv D j e t))

def LoweringIndex : Type := {q : (D.K →+* ℂ) × Fin D.N × Fin D.N // Phi D j q.1 ∧ q.2.2 < q.2.1}

def mono (L : List (LoweringIndex D j)) : WW D :=
  L.foldr (fun q x => Wop D.β (adX D (gE D q.1.1 q.1.2.1 q.1.2.2)) x) (w0 D j e t)

theorem mono_nil : mono D j e t [] = w0 D j e t := rfl

theorem mono_cons (q : LoweringIndex D j) (L : List (LoweringIndex D j)) :
    mono D j e t (q :: L) = Wop D.β (adX D (gE D q.1.1 q.1.2.1 q.1.2.2)) (mono D j e t L) := rfl

def S : Submodule ℂ (WW D) := Submodule.span ℂ (Set.range (mono D j e t))

theorem mono_mem (L : List (LoweringIndex D j)) : mono D j e t L ∈ S D j e t :=
  Submodule.subset_span ⟨L, rfl⟩

theorem w0_mem : w0 D j e t ∈ S D j e t := mono_mem D j e t []

theorem S_low (q : LoweringIndex D j) (x : WW D) (hx : x ∈ S D j e t) :
    Wop D.β (adX D (gE D q.1.1 q.1.2.1 q.1.2.2)) x ∈ S D j e t := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨L, rfl⟩ := hy
    rw [← mono_cons]; exact mono_mem D j e t _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

theorem wedgeFamily_castAdd (m : Fin D.β) : wv D j e t (Fin.castAdd 1 m) = nv D j e m := by
  simp [wv]

theorem wedgeFamily_natAdd (k : Fin 1) : wv D j e t (Fin.natAdd D.β k) = dg D t := by
  simp [wv]

theorem castAdd_ne_natAdd (m : Fin D.β) (k : Fin 1) : Fin.castAdd 1 m ≠ Fin.natAdd D.β k := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem base_raise (ι0 : D.K →+* ℂ) (h0 : Phi D j ι0) (a b : Fin D.N) (hab : a < b) :
    Wop D.β (adX D (gE D ι0 a b)) (w0 D j e t) = 0 := by
  have hn : ∀ m, adX D (gE D ι0 a b) (nv D j e m) = 0 ∨
      ∃ m', m' ≠ m ∧ ∃ c : ℂ, adX D (gE D ι0 a b) (nv D j e m) = c • nv D j e m' := by
    intro m
    rcases adLie_elementary_rootVector_raise D j ι0 h0 a b hab (e m) with h | ⟨q', hq', c, hc⟩
    · left; exact h
    · right
      refine ⟨e.symm q', fun h => hq' (by rw [← h, Equiv.apply_symm_apply]), c, ?_⟩
      simp only [nv, Equiv.apply_symm_apply]; exact hc
  rw [Wop_apply]
  simp only [w0]
  rw [der_raise _ _ _ hn, der_raise]
  · rfl
  intro i
  refine Fin.addCases (fun m => ?_) (fun k => ?_) i
  · rw [wedgeFamily_castAdd]
    rcases hn m with h | ⟨m', hm', c, hc⟩
    · left; exact h
    · right
      refine ⟨Fin.castAdd 1 m', fun h => hm' (Fin.castAdd_injective _ _ h), c, ?_⟩
      rw [wedgeFamily_castAdd]; exact hc
  · rw [wedgeFamily_natAdd]
    right
    let q0 : PositiveRootIndex₂ D j := ⟨(ι0, a, b), h0, hab⟩
    refine ⟨Fin.castAdd 1 (e.symm q0), castAdd_ne_natAdd D _ k,
      (t : (D.K →+* ℂ) → Fin D.N → ℂ) ι0 b - (t : (D.K →+* ℂ) → Fin D.N → ℂ) ι0 a, ?_⟩
    rw [wedgeFamily_castAdd, adLie_elementary_diagonal]
    simp only [nv, Equiv.apply_symm_apply]
    rfl

theorem base_diag (ι0 : D.K →+* ℂ) (h0 : Phi D j ι0) (a : Fin D.N) :
    ∃ c : ℂ, Wop D.β (adX D (gE D ι0 a a)) (w0 D j e t) = c • w0 D j e t := by
  let s : Fin D.β → ℂ := fun m =>
    if (e m).1.1 = ι0 then ((if a = (e m).1.2.1 then 1 else 0) - (if (e m).1.2.2 = a then 1 else 0) : ℂ) else 0
  have hs : ∀ m, adX D (gE D ι0 a a) (nv D j e m) = s m • nv D j e m := fun m =>
    adLie_elementary_rootVector_diag D j ι0 h0 a (e m)
  refine ⟨∑ m, s m, ?_⟩
  rw [Wop_apply]
  simp only [w0]
  rw [der_eig _ _ _ _ hs, der_eig _ _ _ (Fin.append s (fun _ : Fin 1 => (0 : ℂ)))]
  · rw [Fin.sum_univ_add]
    simp
  intro i
  refine Fin.addCases (fun m => ?_) (fun k => ?_) i
  · rw [wedgeFamily_castAdd, Fin.append_left]; exact hs m
  · rw [wedgeFamily_natAdd, Fin.append_right, adLie_elementary_diagonal, sub_self, zero_smul, zero_smul]

theorem exteriorPairDerivation_adLie_zero (y : WW D) : Wop D.β (adX D 0) y = 0 := by
  rw [adLie_zero, Wop_zero]; rfl

theorem ad_zero_mem (T : Submodule ℂ (WW D)) (y : WW D) : Wop D.β (adX D 0) y ∈ T := by
  rw [exteriorPairDerivation_adLie_zero]; exact T.zero_mem

theorem ad_sub_mem (T : Submodule ℂ (WW D)) (y : WW D) (Z1 Z2 : ComplexLieAlgebraCoordinates D) (h1 : Wop D.β (adX D Z1) y ∈ T)
    (h2 : Wop D.β (adX D Z2) y ∈ T) : Wop D.β (adX D (Z1 - Z2)) y ∈ T := by
  rw [adLie_sub, Wop_sub, LinearMap.sub_apply]; exact T.sub_mem h1 h2

theorem S_gen_mono (L : List (LoweringIndex D j)) : ∀ (ι0 : D.K →+* ℂ) (_ : Phi D j ι0) (a b : Fin D.N),
    Wop D.β (adX D (gE D ι0 a b)) (mono D j e t L) ∈ S D j e t := by
  induction L with
  | nil =>
    intro ι0 h0 a b
    rw [mono_nil]
    rcases lt_trichotomy a b with hab | hab | hab
    · rw [base_raise D j e t ι0 h0 a b hab]; exact Submodule.zero_mem _
    · subst hab
      obtain ⟨c, hc⟩ := base_diag D j e t ι0 h0 a
      rw [hc]; exact Submodule.smul_mem _ c (w0_mem D j e t)
    · have := mono_mem D j e t [⟨(ι0, a, b), h0, hab⟩]
      exact this
  | cons q L ih =>
    intro ι0 h0 a b
    rw [mono_cons]
    rw [Wop_bracket, ← adLie_bracket]
    refine Submodule.add_mem _ ?_ (S_low D j e t q _ (ih ι0 h0 a b))
    rw [gE_bracket D j ι0 q.1.1 h0 q.2.1]
    split_ifs
    · rw [adLie_sub, Wop_sub, LinearMap.sub_apply]
      exact Submodule.sub_mem _ (ih _ h0 _ _) (ih _ h0 _ _)
    · exact ad_sub_mem D _ _ _ _ (ih _ h0 _ _) (ad_zero_mem D _ _)
    · exact ad_sub_mem D _ _ _ _ (ad_zero_mem D _ _) (ih _ h0 _ _)
    · exact ad_sub_mem D _ _ _ _ (ad_zero_mem D _ _) (ad_zero_mem D _ _)
    · exact ad_zero_mem D _ _

theorem S_gen (ι0 : D.K →+* ℂ) (h0 : Phi D j ι0) (a b : Fin D.N) (x : WW D) (hx : x ∈ S D j e t) :
    Wop D.β (adX D (gE D ι0 a b)) x ∈ S D j e t := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨L, rfl⟩ := hy
    exact S_gen_mono D j e t L ι0 h0 a b
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

end ArtinGaloisProofs.ExteriorPowerWeights
