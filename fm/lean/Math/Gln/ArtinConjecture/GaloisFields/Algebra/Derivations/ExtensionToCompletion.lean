import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.PowerSeriesSurjective
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.FrameExistenceUniqueness
open ArtinGalois.ReciprocityTheoremAssembly

theorem O_complete (hB : HatBasic) (hF : HatFinite) (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O]
    [IsO p O] : IsAdicComplete (maximalIdeal O) O :=
  complete_of_finite (S := ℤ_[p]) hB hF

theorem S_complete (hB : HatBasic) (hF : HatFinite) (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O]
    [IsO p O] (m : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin m) O)) (MvPowerSeries (Fin m) O) := by
  have := O_complete hB hF p O
  exact complete_of_surj (toHat_mvPowerSeries_surjective hB m)

theorem cnl_mvPowerSeries (hB : HatBasic) (hF : HatFinite) (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O]
    [IsO p O] (m : ℕ) : IsCompleteNoetherianLocal₆ (MvPowerSeries (Fin m) O) :=
  ⟨inferInstance, inferInstance, S_complete hB hF p O m⟩

theorem cnl_of_cover (hB : HatBasic) (hF : HatFinite) (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O]
    [IsO p O] (m : ℕ) (T : Type) [CommRing T] [Algebra (MvPowerSeries (Fin m) O) T] (hT : Cover O m T) :
    IsCompleteNoetherianLocal₆ T := by
  obtain ⟨-, -, hl, hfin, -⟩ := hT
  have hN : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing (MvPowerSeries (Fin m) O) T
  have := S_complete hB hF p O m
  exact ⟨hN, hl, complete_of_finite (S := MvPowerSeries (Fin m) O) hB hF⟩

theorem dual_local {A : Type} [CommRing A] [IsLocalRing A] : IsLocalRing (DualNumber A) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one]
    exact IsLocalRing.isUnit_or_isUnit_one_sub_self _

theorem dual_finite {A : Type} [CommRing A] : Module.Finite A (DualNumber A) := by
  classical
  refine ⟨⟨{1, DualNumber.eps}, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  have e : x = x.fst • (1 : DualNumber A) + x.snd • DualNumber.eps := by
    ext <;> simp
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem cnl_dualNumber (hB : HatBasic) (hF : HatFinite) {A : Type} [CommRing A] (hA : IsCompleteNoetherianLocal₆ A) :
    IsCompleteNoetherianLocal₆ (DualNumber A) := by
  obtain ⟨hn, hl, hc⟩ := hA
  have := dual_local (A := A)
  have := dual_finite (A := A)
  have : IsNoetherianRing (DualNumber A) := Algebra.FiniteType.isNoetherianRing A (DualNumber A)
  exact ⟨this, dual_local, complete_of_finite (S := A) hB hF⟩

def dh {R R' : Type} [CommRing R] [CommRing R'] (j : R →+* R') (d : R → R')
    (hadd : ∀ x y, d (x + y) = d x + d y) (hmul : ∀ x y, d (x * y) = j x * d y + d x * j y) :
    R →+* DualNumber R' where
  toFun x := TrivSqZeroExt.inl (j x) + TrivSqZeroExt.inr (d x)
  map_one' := by
    have h1 := hmul 1 1
    simp only [mul_one, map_one, one_mul] at h1
    have : d 1 = 0 := by linear_combination -h1
    ext <;> simp [this]
  map_mul' x y := by ext <;> simp [hmul]
  map_zero' := by
    have h0 := hadd 0 0
    simp only [add_zero] at h0
    have : d 0 = 0 := by linear_combination -h0
    ext <;> simp [this]
  map_add' x y := by ext <;> simp [hadd]

@[simp] theorem fst_dh_apply {R R' : Type} [CommRing R] [CommRing R'] (j : R →+* R') (d : R → R') (ha hm) (x : R) :
    (dh j d ha hm x).fst = j x := by simp [dh]

@[simp] theorem snd_dh_apply {R R' : Type} [CommRing R] [CommRing R'] (j : R →+* R') (d : R → R') (ha hm) (x : R) :
    (dh j d ha hm x).snd = d x := by simp [dh]

theorem hatDer (hB : HatBasic) (hF : HatFinite) {S : Type} [CommRing S] [IsNoetherianRing S] (𝔮 : Ideal S)
    [𝔮.IsPrime] (d : S → S) (hadd : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = x * d y + d x * y) :
    ∃ δ : Hat 𝔮 → Hat 𝔮, (∀ x y, δ (x + y) = δ x + δ y) ∧ (∀ x y, δ (x * y) = x * δ y + δ x * y) ∧
      (∀ s, δ (toHat 𝔮 s) = toHat 𝔮 (d s)) ∧
      ∀ δ' : Hat 𝔮 → Hat 𝔮, (∀ x y, δ' (x + y) = δ' x + δ' y) → (∀ x y, δ' (x * y) = x * δ' y + δ' x * y) →
        (∀ s, δ' (toHat 𝔮 s) = toHat 𝔮 (d s)) → δ' = δ := by
  obtain ⟨hA, -, hu, -, huniv, -⟩ := hB S 𝔮
  have hB' := cnl_dualNumber hB hF hA
  let g : S →+* DualNumber (Hat 𝔮) := dh (toHat 𝔮) (fun s => toHat 𝔮 (d s))
    (fun x y => by simp [hadd]) (fun x y => by simp [hmul])
  have hg : ∀ a, IsUnit (g a) ↔ a ∉ 𝔮 := fun a => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_dh_apply, hu]
  obtain ⟨G, ⟨hGl, hG⟩, hGu⟩ := huniv _ hB' g hg
  obtain ⟨G0, -, hG0u⟩ := huniv _ hA (toHat 𝔮) hu
  have hfst : ∀ x, (G x).fst = x := by
    let H : Hat 𝔮 →+* Hat 𝔮 := (TrivSqZeroExt.fstHom (Hat 𝔮) (Hat 𝔮) (Hat 𝔮)).toRingHom.comp G
    have hH : IsLocalHom H := ⟨fun a ha => hGl.map_nonunit a (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 ha)⟩
    have e1 : H = G0 := hG0u H ⟨hH, fun a => by simp [H, hG, g]⟩
    have e2 : RingHom.id _ = G0 := hG0u _ ⟨inferInstance, fun a => rfl⟩
    intro x
    have := congrArg (fun F : Hat 𝔮 →+* Hat 𝔮 => F x) (e1.trans e2.symm)
    simpa [H] using this
  refine ⟨fun x => (G x).snd, fun x y => ?_, fun x y => ?_, fun s => by simp [hG, g], ?_⟩
  · show (G (x + y)).snd = (G x).snd + (G y).snd
    rw [G.map_add]; rfl
  · show (G (x * y)).snd = x * (G y).snd + (G x).snd * y
    rw [G.map_mul, DualNumber.snd_mul, hfst, hfst]
  · intro δ' ha hm hs
    have hloc : IsLocalHom (dh (RingHom.id _) δ' ha hm) :=
      ⟨fun a h => by simpa using TrivSqZeroExt.isUnit_iff_isUnit_fst.1 h⟩
    have := hGu (dh (RingHom.id _) δ' ha hm) ⟨hloc, fun a => by ext <;> simp [g, hs]⟩
    funext x
    have := congrArg (fun F : Hat 𝔮 →+* DualNumber (Hat 𝔮) => (F x).snd) this
    simpa using this

end ArtinGaloisProofs.FrameExistenceUniqueness
