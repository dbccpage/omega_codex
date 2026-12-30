import Gln.GaussianModel.FormsAsCovers.GenericFibre.Descent.Defs

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits RamanujanBound FormsAsCovers.Shear.Good

variable {M M' : Type*} [Category M] [Abelian M] [SemiLength M] [Category M'] [Abelian M'] [SemiLength M'] {t u : M' → ℝ} {X Y Z : M'} {b c L L' : ℝ}

namespace IsWild

theorem of_additive (add : IsAdditive t) (p : 0 ≤ L) (h : ∀ X, |t X| ≤ L * len X) : IsWild t L :=
  ⟨p, fun s => (s.add add).ge, add.biprod, fun f => by
    rw [isoError, mul_add]
    exact .trans (by rw [add.kernel, add.cokernel, sub_sub_sub_cancel_right]) ((abs_sub ..).trans (add_le_add (h _) (h _)))⟩

variable (h : IsWild t L)
include h

theorem add (k : IsWild u L') : IsWild (fun X => t X + u X) (L + L') :=
  ⟨add_nonneg h.1 k.1, fun s => by linarith [h.super s, k.super s], fun X Y => by rw [h.sum, k.sum]; ring, fun f => by
    rw [add_sub_add_comm, add_mul]; exact (abs_add_le ..).trans (add_le_add (h.near f) (k.near f))⟩

theorem const_mul (p : 0 ≤ c) (l : c ≤ 1) : IsWild (fun X => c * t X) L :=
  ⟨h.1, fun s => by linear_combination c * h.super s, fun X Y => by rw [h.sum, mul_add], fun f => by
    rw [← mul_sub, abs_mul, abs_of_nonneg p]; exact (mul_le_of_le_one_left (abs_nonneg _) l).trans (h.near f)⟩

theorem congr (e : X ≅ Y) : t X = t Y := by simpa [sub_eq_zero] using h.near e.hom

theorem zero (z : IsZero X) : t X = 0 := by linarith [h.congr (isoBiprodZero (X := X) z), h.sum X X]

theorem floor_len (X : M') : Floor t (L * len X) X := fun A i _ => by
  have := neg_le_of_abs_le (h.near ((isZero_zero M').from_ A))
  rw [h.zero (isZero_zero M'), isoError_eq, len_zero] at this
  linarith [mul_le_mul_of_nonneg_left (len_le_of_mono i) h.1, mul_nonneg h.1 (rank_nonneg ((isZero_zero M').from_ A))]

theorem floor_ext (s : Short X Y Z) (x : Floor t b X) (z : Floor t c Z) : Floor t (b + c) Y := fun A i _ => by
  obtain ⟨f, g, w, s⟩ := s
  have := s.mono_f
  obtain ⟨l, e⟩ := s.exact.lift' (kernel.ι (i ≫ g) ≫ i) (by simp)
  linarith [x l (mono_of_mono_fac e), z (Abelian.factorThruCoimage (i ≫ g)) inferInstance, h.super (.of_mono (kernel.ι (i ≫ g)))]

theorem floor_biprod (f : Floor t c (X ⊞ Y)) : ∃ b, Floor t b X ∧ Floor t (c - b) Y := by
  have k {A B} (i : A ⟶ X) (j : B ⟶ Y) (_ : Mono i) (_ : Mono j) : -t A ≤ c + t B := by
    linarith [f (biprod.map i j) inferInstance, h.sum A B]
  let S := {x | ∃ (A : M') (i : A ⟶ X), Mono i ∧ -t A = x}
  refine ⟨sSup S, fun A i m => neg_le.1 (le_csSup ⟨_, fun _ ⟨_, i, m, e⟩ => e ▸ k i (𝟙 Y) m inferInstance⟩ ⟨A, i, m, rfl⟩), fun B j n => ?_⟩
  have : sSup S ≤ c + t B := csSup_le ⟨_, X, 𝟙 X, inferInstance, rfl⟩ fun _ ⟨_, i, m, e⟩ => e ▸ k i j m n
  linarith

theorem floor_near (f : X ⟶ Y) (x : Floor t b X) : Floor t (b + L * isoError f) Y := fun A i _ => by
  have : isoError (pullback.snd f i) ≤ isoError f := by
    have s := shortExact_pullback f i
    have l := len_add _ s
    rw [isoError_eq, @rank_eq_len _ _ _ _ _ _ _ _ _ _ s.epi_g _ (kernel.lift_ι ..), isoError]
    dsimp at l ⊢; linarith [len_kernel (i ≫ cokernel.π f), rank_le_tgt (i ≫ cokernel.π f)]
  linarith [x (pullback.fst f i) inferInstance, le_of_abs_le (h.near (pullback.snd f i)), mul_le_mul_of_nonneg_left this h.1]

theorem floor_chain (Φ : M ⥤ M') [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] {ι : Type*} {G V : M} {a : ι → (G ⟶ G)} {ξ S θ}
    (C : Chain a ξ S θ V) (v : Floor t b (Φ.obj V)) : Floor t (b + L * len (Φ.obj (C.Y C.n))) (Φ.obj (C.Y 0)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts Φ
  suffices ∀ l {b c}, Floor t b (Φ.obj (sumTo C.layer l)) → Floor t c (Φ.obj (C.Y l)) → Floor t (b + c) (Φ.obj (C.Y 0)) from
    this _ (v.sub (Φ.map C.iso.inv)) (h.floor_len _)
  intro l b c v x
  induction l generalizing b c with
  | zero => exact x.mono (by linarith [(v (𝟙 _) inferInstance).trans_eq (h.zero (Φ.map_isZero (isZero_zero M)))])
  | succ l ih =>
    obtain ⟨a, v₁, v₂⟩ := h.floor_biprod (Floor.sub (Y := Φ.obj (_ ⊞ _)) v (Φ.mapBiprod _ _).inv)
    exact (ih v₁ (h.floor_ext (Short.map Φ ⟨_, _, C.exact l⟩) x v₂)).mono

end IsWild
end FormsAsCovers.GenericFibreTheory
