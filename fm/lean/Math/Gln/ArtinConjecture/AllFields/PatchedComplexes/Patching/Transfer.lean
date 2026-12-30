import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitMap
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.FrameProduct
noncomputable section
namespace ArtinAllFields.Pat
open CategoryTheory ArtinAllFields.CyclicPatchedModules IsLocalRing
variable {I Λ : Type} {A : I → Type} [∀ i, CommRing (A i)] [CommRing Λ] {𝒰 : Ultrafilter I} {x : (∀ i, A i) →+* Λ}
  {X Y Z : ∀ i, Cx (A i)} {𝔞 : ∀ i, Ideal (A i)} {𝔟 : Ideal Λ} {n : ℤ}

theorem patchedMap_id : patchedMap x (fun i => 𝟙 (X i)) = 𝟙 _ := (OperatorCalculus.tens x).cx.map_id (OperatorCalculus.pi X)

theorem patchedMap_zero : patchedMap x (fun i => (0 : X i ⟶ Y i)) = 0 := (OperatorCalculus.tens x).cx.map_zero (OperatorCalculus.pi X) (OperatorCalculus.pi Y)

theorem patchedMap_comp₂ (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) : patchedMap x (fun i => f i ≫ g i) = patchedMap x f ≫ patchedMap x g :=
  (OperatorCalculus.tens x).cx.map_comp (OperatorCalculus.piMap f) (OperatorCalculus.piMap g)

theorem patchedMap_add (f g : ∀ i, X i ⟶ Y i) : patchedMap x (fun i => f i + g i) = patchedMap x f + patchedMap x g :=
  (OperatorCalculus.tens x).cx.map_add (f := OperatorCalculus.piMap f) (g := OperatorCalculus.piMap g)

variable (x X Y) in
def patchedHom : (∀ i, X i ⟶ Y i) →+ (pat x X ⟶ pat x Y) := .mk' (patchedMap x) fun f g => patchedMap_add f g

theorem patchedMap_sub (f g : ∀ i, X i ⟶ Y i) : patchedMap x (fun i => f i - g i) = patchedMap x f - patchedMap x g :=
  map_sub (patchedHom x X Y) f g

theorem patchedMap_smul (a : ∀ i, A i) (f : ∀ i, X i ⟶ Y i) : patchedMap x (fun i => a i • f i) = x a • patchedMap x f :=
  cx_smul (OperatorCalculus.tens x) a (OperatorCalculus.piMap f)

theorem patchedMap_sum {ι : Type} (s : Finset ι) (f : ι → ∀ i, X i ⟶ Y i) : patchedMap x (fun i => ∑ k ∈ s, f k i) = ∑ k ∈ s, patchedMap x (f k) := by
  rw [← Finset.sum_fn]; exact map_sum (patchedHom x X Y) f s

theorem patchedGradedMap_eq (f : ∀ i, Mat (X i) (Y i)) : patchedGradedMap x f = coefficientGradedMap (OperatorCalculus.tens x) (FrameProduct.pm f) := rfl

theorem patchedGradedMap_mat (f : ∀ i, X i ⟶ Y i) : patchedGradedMap x (fun i => mat (f i)) = mat (patchedMap x f) := by
  rw [patchedGradedMap_eq, ← FrameProduct.mat_piMap, cmat_mat_eq_mat_map]; rfl

theorem patchedGradedMap_comp (g : ∀ i, Mat (Y i) (Z i)) (f : ∀ i, Mat (X i) (Y i)) :
    patchedGradedMap x (fun i => g i ∘[n] f i) = patchedGradedMap x g ∘[n] patchedGradedMap x f := cmat_map_comp (OperatorCalculus.tens x) (FrameProduct.pm g) (FrameProduct.pm f)

theorem patchedGradedMap_sub (f g : ∀ i, Mat (X i) (Y i)) : patchedGradedMap x (fun i => f i - g i) = patchedGradedMap x f - patchedGradedMap x g :=
  map_sub (coefficientGradedMap (OperatorCalculus.tens x)) (FrameProduct.pm f) (FrameProduct.pm g)

theorem patchedGradedMap_smul (a : ∀ i, A i) (f : ∀ i, Mat (X i) (Y i)) : patchedGradedMap x (fun i => a i • f i) = x a • patchedGradedMap x f :=
  cmat_map_smul (OperatorCalculus.tens x) a (FrameProduct.pm f)

theorem isSplit_patchedMap {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i} (h : ∀ i, IsSplit (f i) (g i)) : IsSplit (patchedMap x f) (patchedMap x g) :=
  (FrameProduct.isSplit h).coeff (OperatorCalculus.tens x)

theorem into_bot : Into x (fun _ => ⊥) 𝔟 := fun a h => by rw [show a = 0 from funext h]; simp

theorem Into.sup_natCast (h : Into x 𝔞 𝔟) (p : ℕ) : Into x (fun i => .span {(p : A i)} ⊔ 𝔞 i) (.span {(p : Λ)} ⊔ 𝔟) := fun a m => by
  choose c b hb e using fun i => Ideal.mem_span_singleton_sup.1 (m i)
  exact Ideal.mem_span_singleton_sup.2 ⟨x c, _, h b hb, by simpa using congrArg x (show c * p + b = a from funext e)⟩

namespace IsLim
variable [IsLocalRing Λ] [IsNoetherianRing Λ] (h : IsLim 𝒰 x) {f : ∀ i, Mat (X i) (Y i)}
include h

theorem exists_prod (le : Into x 𝔞 𝔟) {P : ∀ i, Ideal (A i) → Prop} (mono : ∀ i J K, P i J → J ≤ K → P i K) (top : ∀ i, P i ⊤)
    (e : ∀ᶠ i in 𝒰, P i (𝔞 i)) : ∃ 𝔡 𝔠, FrameProduct.IsProd (A := A) 𝔡 𝔠 ∧ 𝔠.map x ≤ 𝔟 ∧ ∀ i, P i (𝔡 i) := by
  classical
  let J (i) := if P i (𝔞 i) then 𝔞 i else ⊤
  obtain ⟨r, g, hg, k⟩ := h.exists_gen (𝔟 := 𝔟) (X := fun i => J i) (f := fun _ y => y.1) fun y => by
    rw [← h.congr (a := fun i => if P i (𝔞 i) then (y i).1 else 0) (e.mono fun _ k => if_pos k)]
    exact le _ fun i => by split_ifs with k; exacts [(if_pos k : J i = _).le (y i).2, zero_mem _]
  exact ⟨_, .span (.range g), ⟨Submodule.fg_span (Set.finite_range g), map_eval_span g⟩,
    Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (Set.forall_mem_range.2 hg)),
    fun i => mono i (J i) _ (by dsimp only [J]; split_ifs with k; exacts [k, top i]) fun y m => k i ⟨y, m⟩⟩

theorem small (le : Into x 𝔞 𝔟) {a b : ℤ} (e : ∀ᶠ i in 𝒰, f i a b ∈ 𝔞 i • (⊤ : Submodule (A i) ((X i).X a →ₗ[A i] (Y i).X b))) :
    patchedGradedMap x f a b ∈ 𝔟 • (⊤ : Submodule Λ ((pat x X).X a →ₗ[Λ] (pat x Y).X b)) := by
  obtain ⟨_, _, k, le, e⟩ := h.exists_prod le (P := fun i J => f i a b ∈ J • (⊤ : Submodule (A i) _))
    (fun _ _ _ m l => Submodule.smul_mono_left l m) (by simp) e
  exact cent_mem_smul_top (OperatorCalculus.tens x) le (FrameProduct.piLinearMap_mem_smul_top k e)

theorem entry_congr {g : ∀ i, Mat (X i) (Y i)} {a b : ℤ} (e : ∀ᶠ i in 𝒰, f i a b = g i a b) : patchedGradedMap x f a b = patchedGradedMap x g a b := by
  have := h.small (f := fun i => f i - g i) (into_bot (𝔟 := ⊥)) (a := a) (b := b) (e.mono fun i e => by simp [e])
  rw [Submodule.bot_smul, Submodule.mem_bot, patchedGradedMap_sub] at this
  exact sub_eq_zero.1 this

theorem map_congr {f g : ∀ i, X i ⟶ Y i} (e : ∀ᶠ i in 𝒰, f i = g i) : patchedMap x f = patchedMap x g := by
  ext n : 2
  simpa only [patchedGradedMap_mat, mat_same] using
    h.entry_congr (f := fun i => mat (f i)) (g := fun i => mat (g i)) (a := n) (b := n) (e.mono fun i e => by rw [e])

theorem htpy {f g : ∀ i, X i ⟶ Y i} (e : ∀ᶠ i in 𝒰, OperatorCalculus.Htpy (f i) (g i)) : OperatorCalculus.Htpy (patchedMap x f) (patchedMap x g) := by
  classical
  rw [← h.map_congr (f := fun i => if OperatorCalculus.Htpy (f i) (g i) then f i else g i) (g := f) (e.mono fun _ k => if_pos k)]
  exact (OperatorCalculus.htpy_piMap fun i => by split_ifs with k; exacts [k, ⟨.refl _⟩]).map (OperatorCalculus.tens x).F.mapHomotopy

theorem isChainMapMod_patched (le : Into x 𝔞 𝔟) (e : ∀ᶠ i in 𝒰, IsChainMapMod (𝔞 i) n (f i)) : IsChainMapMod 𝔟 n (patchedGradedMap x f) := by
  obtain ⟨_, _, k, le, e⟩ := h.exists_prod le (P := fun i J => IsChainMapMod J n (f i)) (fun _ _ _ m l => m.mono l) (by simp [IsChainMapMod]) e
  exact (FrameProduct.isChainMapMod_product k e).coeff (OperatorCalculus.tens x) le

theorem null (le : Into x 𝔞 𝔟) (e : ∀ᶠ i in 𝒰, Null (𝔞 i) n (f i)) : Null 𝔟 n (patchedGradedMap x f) := by
  obtain ⟨_, _, k, le, e⟩ := h.exists_prod le (P := fun i J => Null J n (f i)) (fun _ _ _ m l => m.mono l) (by simp [Null]) e
  exact (FrameProduct.null k e rfl).coeff (OperatorCalculus.tens x) le

theorem inter (le : Into x 𝔞 𝔟) {a : ∀ i, X i ⟶ X i} {b : ∀ i, Y i ⟶ Y i} (e : ∀ᶠ i in 𝒰, Inter (𝔞 i) n (f i) (a i) (b i)) :
    Inter 𝔟 n (patchedGradedMap x f) (patchedMap x a) (patchedMap x b) := by
  have := h.null le e
  rwa [patchedGradedMap_sub, patchedGradedMap_comp, patchedGradedMap_comp, patchedGradedMap_mat, patchedGradedMap_mat] at this

theorem equiv {P : ∀ i, (X i ⟶ Y i) → Prop} (e : ∀ᶠ i in 𝒰, ∃ f : HomotopyEquiv (X i) (Y i), P i f.hom) :
    ∃ (f : ∀ i, X i ⟶ Y i) (k : HomotopyEquiv (pat x X) (pat x Y)), k.hom = patchedMap x f ∧ ∀ᶠ i in 𝒰, P i (f i) := by
  obtain ⟨f, e⟩ := (e.mono (q := fun i => ∃ f : (X i ⟶ Y i) × (Y i ⟶ X i), P i f.1 ∧ OperatorCalculus.Htpy (f.1 ≫ f.2) (𝟙 _) ∧ OperatorCalculus.Htpy (f.2 ≫ f.1) (𝟙 _))
    fun _ ⟨f, k⟩ => ⟨(f.hom, f.inv), k, ⟨f.homotopyHomInvId⟩, ⟨f.homotopyInvHomId⟩⟩) |> Filter.skolem.1
  have a := h.htpy (e.mono fun _ k => k.2.1)
  have b := h.htpy (e.mono fun _ k => k.2.2)
  rw [patchedMap_comp₂, patchedMap_id] at a b
  exact ⟨fun i => (f i).1, ⟨_, _, a.some, b.some⟩, rfl, e.mono fun _ k => k.1⟩

end IsLim
end ArtinAllFields.Pat
