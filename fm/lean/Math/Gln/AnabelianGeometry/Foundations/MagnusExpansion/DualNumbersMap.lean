import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FreeGroupSymbols
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.LevelProjection

namespace PadicSections
namespace MagnusFiltration

open TrivSqZeroExt

theorem zmod_natCast_pow_eq_zero_of_le (p N k : ℕ) (hk : N ≤ k) : (p : ZMod (p ^ N)) ^ k = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p hk

theorem lift_inr_eq_of_truncRel (p N : ℕ) (s : Bool → ZMod (p ^ N)) (a b : FreeAlgebra ℤ Bool)
    (h : TruncRel p (fun _ => 1) (N + 1) a b) :
    FreeAlgebra.lift ℤ (fun j => (inr (s j) : TrivSqZeroExt (ZMod (p ^ N)) (ZMod (p ^ N)))) a =
      FreeAlgebra.lift ℤ (fun j => (inr (s j) : TrivSqZeroExt (ZMod (p ^ N)) (ZMod (p ^ N)))) b := by
  obtain ⟨rfl, k, l, hkl, rfl⟩ := h
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at hkl
  rw [map_zero, map_mul, map_pow, map_natCast, map_list_prod, List.map_map]
  have hc : (FreeAlgebra.lift ℤ fun j => (inr (s j) : TrivSqZeroExt (ZMod (p ^ N)) (ZMod (p ^ N))))
      ∘ FreeAlgebra.ι ℤ = fun j => inr (s j) := by
    funext j; simp
  rw [hc]
  rcases l with _ | ⟨a, l⟩
  · simp only [List.length_nil, add_zero] at hkl
    rw [List.map_nil, List.prod_nil, mul_one, ← inl_natCast, inl_pow,
      zmod_natCast_pow_eq_zero_of_le p N k (by omega), inl_zero]
  · rw [prod_map_inr_cons, ← inl_natCast, inl_pow, inl_mul_inr]
    split_ifs with hl
    · subst hl
      simp only [List.length_cons, List.length_nil] at hkl
      rw [zmod_natCast_pow_eq_zero_of_le p N k (by omega), zero_smul, inr_zero]
    · rw [smul_zero, inr_zero]

noncomputable def TruncToDualNumbers (p N : ℕ) (s : Bool → ZMod (p ^ N)) :
    Trunc p (fun _ : Bool => 1) (N + 1) →+* TrivSqZeroExt (ZMod (p ^ N)) (ZMod (p ^ N)) :=
  RingQuot.lift ⟨(FreeAlgebra.lift ℤ
    (fun j => (inr (s j) : TrivSqZeroExt (ZMod (p ^ N)) (ZMod (p ^ N))))).toRingHom,
    fun a b h => lift_inr_eq_of_truncRel p N s a b h⟩

theorem truncToDualNumbers_mk (p N : ℕ) (s : Bool → ZMod (p ^ N)) (P : FreeAlgebra ℤ Bool) :
    TruncToDualNumbers p N s (RingQuot.mkRingHom _ P) =
      FreeAlgebra.lift ℤ (fun j => (inr (s j) : TrivSqZeroExt (ZMod (p ^ N)) (ZMod (p ^ N)))) P :=
  RingQuot.lift_mkRingHom_apply _ _ _

noncomputable def CharacterToDualNumbers {F : Type} [Group F] (q : ℕ) (ψ : F →* Multiplicative (ZMod q)) :
    F →* TrivSqZeroExt (ZMod q) (ZMod q) where
  toFun f := 1 + inr (Multiplicative.toAdd (ψ f))
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul, toAdd_mul, inr_add, add_mul, one_mul, mul_add, mul_one, inr_mul_inr,
      add_zero]
    abel

theorem character_eq_linear_coef_sum {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (x : Bool → F) (hd : Dense ((Subgroup.closure (Set.range x) : Subgroup F) : Set F))
    (p N : ℕ) (φ : F →* (Trunc p (fun _ : Bool => 1) (N + 1))ˣ)
    (hφ : IsMagnusMap p (fun _ => 1) x (N + 1) φ) (ψ : F →* Multiplicative (ZMod (p ^ N)))
    (hψ : IsOpen (ψ.ker : Set F)) (f : F) (P : FreeAlgebra ℤ Bool)
    (hP : RingQuot.mkRingHom (TruncRel p (fun _ => 1) (N + 1)) P =
      ((φ f : (Trunc p (fun _ : Bool => 1) (N + 1))ˣ) : Trunc p (fun _ : Bool => 1) (N + 1)) - 1) :
    Multiplicative.toAdd (ψ f) =
      (coef P (FreeMonoid.of true) : ZMod (p ^ N)) * Multiplicative.toAdd (ψ (x true)) +
      (coef P (FreeMonoid.of false) : ZMod (p ^ N)) * Multiplicative.toAdd (ψ (x false)) := by
  set s : Bool → ZMod (p ^ N) := fun j => Multiplicative.toAdd (ψ (x j)) with hs
  have heq := monoidHom_ext_of_isOpen_ker x hd ((Units.map (TruncToDualNumbers p N s).toMonoidHom).comp φ)
    (CharacterToDualNumbers (p ^ N) ψ).toHomUnits
    (Subgroup.isOpen_mono (fun k hk => by
      rw [MonoidHom.mem_ker] at hk ⊢
      rw [MonoidHom.comp_apply, hk, map_one]) hφ.1)
    (Subgroup.isOpen_mono (fun k hk => by
      rw [MonoidHom.mem_ker] at hk ⊢
      apply Units.ext
      simp [CharacterToDualNumbers, hk]) hψ)
    (fun i => by
      apply Units.ext
      rw [MonoidHom.comp_apply, Units.coe_map, hφ.2 i, MonoidHom.coe_toHomUnits]
      simp [Trunc.X, truncToDualNumbers_mk, CharacterToDualNumbers, hs])
  have h := congrArg (fun u : (TrivSqZeroExt (ZMod (p ^ N)) (ZMod (p ^ N)))ˣ =>
      (u : TrivSqZeroExt (ZMod (p ^ N)) (ZMod (p ^ N))))
    (DFunLike.congr_fun heq f)
  simp only [MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_toHomUnits] at h
  have h2 : TruncToDualNumbers p N s (RingQuot.mkRingHom _ P) = inr (Multiplicative.toAdd (ψ f)) := by
    rw [hP, map_sub, map_one]
    have h' : TruncToDualNumbers p N s ((φ f : (Trunc p (fun _ : Bool => 1) (N + 1))ˣ) :
        Trunc p (fun _ : Bool => 1) (N + 1)) = 1 + inr (Multiplicative.toAdd (ψ f)) := by
      simpa [CharacterToDualNumbers] using h
    rw [h', add_sub_cancel_left]
  rw [truncToDualNumbers_mk] at h2
  have h3 := congrArg TrivSqZeroExt.snd h2
  rw [snd_freeAlgebra_lift_inr, snd_inr] at h3
  exact h3.symm

end MagnusFiltration
end PadicSections
