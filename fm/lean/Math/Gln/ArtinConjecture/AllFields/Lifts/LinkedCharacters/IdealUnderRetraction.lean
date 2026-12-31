import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.RankStep
noncomputable section
namespace ArtinAllFields.GaloisLifts.LinkedCharacters
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing CyclicPatchedModules MovedPoints

section
variable {A R ι : Type} [CommRing A] [CommRing R] {X Y : CyclicPatchedModules.Cx A} {𝔟 : Ideal A} {α : Mat X Y} {β : Mat Y X} {c : A} {j : ℤ}

theorem ideal_le {x : A →+* R} (le : 𝔟 ≤ RingHom.ker x) (a : IsChainMapMod 𝔟 0 α) (b : IsChainMapMod 𝔟 0 β) (ba : Null 𝔟 0 (β ∘[0] α - c • mat (𝟙 X))) (u : IsUnit (x c))
    {z : End X} {w : End Y} (i : Inter 𝔟 0 α z w) : OperatorCalculus.ideal x w j ≤ OperatorCalculus.ideal x z j := Ideal.span_mono fun r ⟨n, h⟩ => ⟨n, fun y cy => by
  let _ := x.toAlgebra
  have sm {M N : ModuleCat.{0} A} {f : M →ₗ[A] N} (m : f ∈ 𝔟 • (⊤ : Submodule A _)) (y) : f.baseChange R y = 0 :=
    Submodule.smul_induction_on (p := fun f : M →ₗ[A] N => f.baseChange R y = 0) m (fun r k f _ => by
      rw [LinearMap.baseChange_smul, LinearMap.smul_apply, ← algebraMap_smul R]; exact smul_eq_zero_of_left (le k) _) (by simp +contextual)
  have ch {X Y : CyclicPatchedModules.Cx A} {f : Mat X Y} (h : IsChainMapMod 𝔟 0 f) {i k} (e : i + 1 = k) (y) :
      (f k k).baseChange R ((X.d i k).hom.baseChange R y) = (Y.d i k).hom.baseChange R ((f i i).baseChange R y) := by
    simpa [LinearMap.baseChange_comp, sub_eq_zero, dif] using sm (h.entry i k i k) y
  have nl {Y : CyclicPatchedModules.Cx A} {f} (m : f ∈ nulls X Y 𝔟 j j) {y} (cy : (X.d j (j + 1)).hom.baseChange R y = 0) :
      f.baseChange R y ∈ LinearMap.range ((Y.d (j - 1) j).hom.baseChange R) := by
    obtain ⟨a, b, k⟩ := m
    exact ⟨a.baseChange R y, .symm (by simpa [LinearMap.baseChange_comp, sub_eq_zero, dif, cy] using sm k y)⟩
  have k (n : ℕ) : Inter 𝔟 0 α (z ^ n : End X) (w ^ n : End Y) := by induction n; exacts [.one, i.mul ‹_›]
  have z0 (X : CyclicPatchedModules.Cx A) : ((0 : End X).f j).hom = 0 := rfl
  simp only [mul_zero, zero_mul, z0, LinearMap.baseChange_zero, LinearMap.zero_apply, zero_sub, neg_mem_iff, ← pow_add] at h ⊢
  specialize k (n + n)
  generalize z ^ (n + n) = z at k ⊢
  obtain ⟨t, e⟩ := add_mem (Submodule.smul_mem _ r (nl (k.entry j j) cy)) (h ((α j j).baseChange R y) (by rw [← ch a rfl, cy, map_zero]))
  have cz := ch (isCh_zero_mat z) rfl y
  rw [cy, map_zero, mat_same] at cz
  have e₁ := ba.entry j j
  rw [Pi.sub_apply, Pi.sub_apply, CyclicPatchedModules.comp, add_zero] at e₁
  have := Submodule.sub_mem _ (LinearMap.mem_range.2 ⟨_, (ch b (sub_add_cancel j 1) t).symm⟩) (Submodule.smul_mem _ r (nl e₁ cz.symm))
  rw [← Submodule.smul_mem_iff_of_isUnit _ (show IsUnit (algebraMap A R c) from u), smul_comm]
  simpa [e, LinearMap.baseChange_comp, smul_sub] using this⟩

theorem seq_le [IsNoetherianRing A] {x : (ℕ → A) →+* R} (le : 𝔟 ≤ RingHom.ker (x.comp (Pi.constRingHom ℕ A))) (a : IsChainMapMod 𝔟 0 α) (b : IsChainMapMod 𝔟 0 β)
    (ba : Null 𝔟 0 (β ∘[0] α - c • mat (𝟙 X))) (u : IsUnit (x fun _ => c)) (Z : ι → (X ⟶ X)) (Z' : ι → (Y ⟶ Y)) {w : ℕ → List ι}
    (i : ∀ m, ∀ l ∈ w m, Inter 𝔟 0 α (Z l) (Z' l)) : OperatorCalculus.ideal x (OperatorCalculus.seq fun m => PolarWords.wd Z' (w m)) j ≤ OperatorCalculus.ideal x (OperatorCalculus.seq fun m => PolarWords.wd Z (w m)) j := by
  have k (s : List ι) (h : ∀ l ∈ s, Inter 𝔟 0 α (Z l) (Z' l)) : Inter 𝔟 0 α (PolarWords.wd Z s) (PolarWords.wd Z' s) := by
    induction s with
    | nil => exact .one
    | cons l s ih => rw [List.forall_mem_cons] at h; exact (ih h.2).mul h.1
  exact ideal_le (z := ph _) (w := ph _) (Ideal.map_le_iff_le_comap.2 le) (isChainMapMod_power rfl fun _ => a) (isChainMapMod_power rfl fun _ => b) (null rfl (fun _ => ba) (by rw [MovedPoints.mat_id]; rfl)) u
    (null rfl (fun m => k _ (i m)) (by rw [mat_powerHom, mat_powerHom]; rfl))

theorem htpy_entry {f g : X ⟶ Y} (h : OperatorCalculus.Htpy f g) (i) : (f.f i).hom - (g.f i).hom ∈ nulls X Y 𝔟 i i := h.elim fun h => ⟨(h.hom _ _).hom, (h.hom _ _).hom, by
  rw [h.comm i, dNext_eq _ (i' := i + 1) rfl, prevD_eq _ (j' := i - 1) (by simp)]; simp [dif]⟩

theorem defines_congr [IsCNL R] {x : A →+* R} {z w : End X} {I v} (d : OperatorCalculus.Defines x (maximalIdeal R) z j I v) (ne : I ≠ ⊤)
    (e : OperatorCalculus.Null ((residue R).comp x) (z - w : End X)) : ∃ v', OperatorCalculus.Defines x (maximalIdeal R) w j I v' := by
  obtain ⟨c, b, val⟩ := defines_ne d (residue R)
  obtain ⟨I', v', d'⟩ := OperatorCalculus.exists_defines (J := maximalIdeal R) (c.congr e)
  refine ⟨v', ideal_unique d d' ne (fun n => ?_) ▸ d'⟩
  have k : OperatorCalculus.Val ((residue R).comp x) z j (z ^ n) (residue R (v z) ^ n) := by
    induction n with
    | zero => simpa using OperatorCalculus.val_one
    | succ n ih => simpa only [pow_succ] using ih.mul (val z) (.inr null_self)
  rw [OperatorCalculus.RankOneValues.val_iff, map_pow, OperatorCalculus.RankOneValues.rho_congr (z := z) (f := w) _ (e j), ← map_pow, ← OperatorCalculus.RankOneValues.rho_congr (z := z) (f := w) _ (e j), ← OperatorCalculus.RankOneValues.val_iff, (val _).iff, b.2 ne, Ideal.mem_bot, sub_eq_zero] at k
  rw [← residue_ne_zero_iff_isUnit, k]
  refine pow_ne_zero _ fun h => ?_
  have := c.isUnit (val z)
  rw [b.2 ne, h] at this; simp at this

end
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] {Pa : Patched E O} {δ : S.Tor (n + 1) →ₜ* Γ} {𝒮 𝒮' : Set (S.Fam (n + 1))}

theorem support_le (H : Pa.Imports) (hS : S.Ample) (h : S.IsSupport 𝒮) (h' : S.IsSupport 𝒮') {b} (hb : ∀ I, S.IsFamily I → ¬ (I ∈ 𝒮 ↔ I ∈ 𝒮') → b ∈ S.famIdeal O I)
    {x : (ℕ → Iwasawa O Γ) →+* R} (u : IsUnit (base x (push O δ b))) {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} (hw : ∀ m, AllLetters (w m)) {j} :
    OperatorCalculus.ideal x (OperatorCalculus.seq fun m => (Pa.ch δ).word 𝒮' (w m)) j ≤ OperatorCalculus.ideal x (OperatorCalculus.seq fun m => (Pa.ch δ).word 𝒮 (w m)) j := by
  obtain ⟨k, f, g, fg, -, c⟩ := H.equiv_off hS (δ := δ) h h' hb
  refine seq_le (c := push O δ b ^ k) bot_le (isCh_zero_mat f) (isCh_zero_mat g) (null_iff.2 fun i j e => ?_) (show IsUnit (base x (push O δ b ^ k)) by rw [map_pow]; exact u.pow k)
    ((Pa.ch δ).Z _ S) ((Pa.ch δ).Z _ S) fun m l k => inter_iff.2 fun i j e => ?_ 
  all_goals obtain rfl : i = j := by omega
  · rw [Pi.sub_apply, Pi.sub_apply, CyclicPatchedModules.comp, add_zero]; simpa using htpy_entry fg i
  · rw [mat_same]; exact htpy_entry (c (.zeta S le_rfl l (hw m l k))).1 i

end ArtinAllFields.GaloisLifts.LinkedCharacters
