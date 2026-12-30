import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.ChangeOfCoefficients
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.NullEntries
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory IsLocalRing Compression₂
variable {A : Type} [CommRing A] [IsLocalRing A] {X Y Z T U : Cx A} {𝔟 𝔠 : Ideal A} {n n' k : ℤ} {r : ℕ}
  {x : X ⟶ X} {y : Y ⟶ Y} {z : Z ⟶ Z} {t : T ⟶ T} {u : U ⟶ U} (mX : OperatorCalculus.Model (maximalIdeal A) x) (mY : OperatorCalculus.Model (maximalIdeal A) y)
  {mZ : OperatorCalculus.Model (maximalIdeal A) z} {mT : OperatorCalculus.Model (maximalIdeal A) t} {mU : OperatorCalculus.Model (maximalIdeal A) u}

def cp (f : Mat X Y) : Mat mX.P mY.P := fun i j => (mY.π.f j).hom ∘ₗ f i j ∘ₗ (mX.ι.f i).hom

structure Eqv (𝔟 : Ideal A) (n : ℤ) (f : Mat X Y) : Prop where
  ch : IsChainMapMod 𝔟 n f
  inter : ∀ k : ℕ, Inter (𝔟 ⊔ maximalIdeal A ^ k) n f (mX.π ≫ mX.ι) (mY.π ≫ mY.ι)

structure IsCompressionUpToNull (𝔟 : Ideal A) (n : ℤ) (f : Mat X Y) (f' : Mat mX.P mY.P) : Prop where
  big : IsChainMapMod 𝔟 n f
  ch : IsChainMapMod 𝔟 n f'
  eq : Null 𝔟 n (f' - cp mX mY f)

variable {f f₁ : Mat X Y} {g : Mat Y Z}

theorem Inter.eqv' {c c' : A} (h : Inter 𝔟 n f (c • x) (c' • y)) (ch : IsChainMapMod 𝔟 n f) (u : IsUnit c) (u' : IsUnit c') : Eqv mX mY 𝔟 n f := by
  refine ⟨ch, fun k => inter_iff.2 fun i j e => ?_⟩
  obtain ⟨N, a, b⟩ := ((eventually_fit_pow mX u (le_sup_right : _ ^ k ≤ 𝔟 ⊔ _) i).and (eventually_fit_pow mY u' (le_sup_right : _ ^ k ≤ 𝔟 ⊔ _) j)).exists
  exact a.natural b (ch.mono le_sup_left) (inter_pow (a := c • End.of x) (b := c' • End.of y) (h.mono le_sup_left) N) e

theorem Inter.eqv (h : Inter 𝔟 n f x y) (ch : IsChainMapMod 𝔟 n f) : Eqv mX mY 𝔟 n f := (h.smul 1).eqv' mX mY ch isUnit_one isUnit_one

theorem IsChainMapMod.cp (h : IsChainMapMod 𝔟 n f) : IsCompressionUpToNull mX mY 𝔟 n f (cp mX mY f) :=
  ⟨h, ((isCh_zero_mat mY.π).comp (h.comp (isCh_zero_mat mX.ι) (zero_add n)) (add_zero n)).congr fun i j e => by
    rw [mat_comp_at _ _ e, comp_mat_at]; rfl, .refl _⟩

theorem cp_mat_mat_comp (f : X ⟶ Y) : IsCompressionUpToNull mX mY 𝔟 0 (mat f) (mat (mX.ι ≫ f ≫ mY.π)) :=
  ⟨isCh_zero_mat _, isCh_zero_mat _, Null.zero.congr fun i j e => by
    obtain rfl : i = j := by omega
    simp [cp, LinearMap.comp_assoc]⟩

theorem compression_id : IsCompressionUpToNull mX mX 𝔟 0 (mat (𝟙 X)) (mat (𝟙 _)) := by simpa [mX.ι_π] using cp_mat_mat_comp (𝔟 := 𝔟) mX mX (𝟙 X)

variable {mX mY} {f' f₁' : Mat mX.P mY.P} {g' : Mat mY.P mZ.P}

namespace Eqv

theorem cp (h : Eqv mX mY 𝔟 n f) : IsCompressionUpToNull mX mY 𝔟 n f (CyclicPatchedModules.cp mX mY f) := h.ch.cp _ _

theorem mono (h : Eqv mX mY 𝔟 n f) (le : 𝔟 ≤ 𝔠) : Eqv mX mY 𝔠 n f := ⟨h.ch.mono le, fun k => (h.inter k).mono (sup_le_sup_right le _)⟩

theorem comp (hg : Eqv mY mZ 𝔟 n' g) (hf : Eqv mX mY 𝔟 n f) (e : n + n' = k) : Eqv mX mZ 𝔟 k (g ∘[n] f) :=
  ⟨hg.ch.comp hf.ch e, fun k => (hg.inter k).comp (hf.inter k) (hg.ch.mono le_sup_left) (hf.ch.mono le_sup_left) e⟩

theorem congr (h : Eqv mX mY 𝔟 n f) (ch : IsChainMapMod 𝔟 n f₁) (c : Null 𝔟 n (f₁ - f)) : Eqv mX mY 𝔟 n f₁ := by
  refine ⟨ch, fun k => inter_iff.2 fun i j e => ?_⟩
  have c := mem_nulls_of_le (c.entry i j) (le_sup_left (b := maximalIdeal A ^ k))
  ent add_mem ((h.inter k).entry i j) (sub_mem (pre (mX.π ≫ mX.ι) c) (post (mY.π ≫ mY.ι) c))

theorem word {κ : Cap r → Mat X X} (h : ∀ c, Eqv mX mX 𝔟 (capDeg c) (κ c)) : ∀ η, Eqv mX mX 𝔟 (deg η) (CyclicPatchedModules.word κ η)
  | [] => ⟨isCh_zero_mat _, fun _ => inter_mat rfl⟩
  | c :: η => (h c).comp (word h η) (add_comm _ _)

end Eqv

theorem Compression₂.π_ι (m : OperatorCalculus.Model (maximalIdeal A) x) (i v) : m.π.f i (m.ι.f i v) = v := congr($(m.ι_π).f i v)

namespace IsCompressionUpToNull

theorem null (h : IsCompressionUpToNull mX mY 𝔟 n f f') (z : Null 𝔟 n f) : Null 𝔟 n f' := null_iff.2 fun i j e => by
  ent add_mem (h.eq.entry i j) (post mY.π (pre mX.ι (z.entry i j))) with [cp]

theorem add (h : IsCompressionUpToNull mX mY 𝔟 n f f') (k : IsCompressionUpToNull mX mY 𝔟 n f₁ f₁') : IsCompressionUpToNull mX mY 𝔟 n (f + f₁) (f' + f₁') :=
  ⟨h.big.add k.big, h.ch.add k.ch, null_iff.2 fun i j e => by ent add_mem (h.eq.entry i j) (k.eq.entry i j) with [cp, Pi.add_apply]⟩

theorem smul (h : IsCompressionUpToNull mX mY 𝔟 n f f') (a : A) : IsCompressionUpToNull mX mY 𝔟 n (a • f) (a • f') :=
  ⟨h.big.smul a, h.ch.smul a, null_iff.2 fun i j e => by ent Submodule.smul_mem _ a (h.eq.entry i j) with [cp, Pi.smul_apply]⟩

theorem sub (h : IsCompressionUpToNull mX mY 𝔟 n f f') (k : IsCompressionUpToNull mX mY 𝔟 n f₁ f₁') : IsCompressionUpToNull mX mY 𝔟 n (f - f₁) (f' - f₁') := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem zsmul (h : IsCompressionUpToNull mX mY 𝔟 n f f') (a : ℤ) : IsCompressionUpToNull mX mY 𝔟 n (a • f) (a • f') := by simpa only [Int.cast_smul_eq_zsmul] using h.smul a

theorem sum {α : Type} (s : Finset α) {f : α → Mat X Y} {f' : α → Mat mX.P mY.P} (h : ∀ a, IsCompressionUpToNull mX mY 𝔟 n (f a) (f' a)) :
    IsCompressionUpToNull mX mY 𝔟 n (∑ a ∈ s, f a) (∑ a ∈ s, f' a) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨.zero, .zero, Null.zero.congr (by simp [cp])⟩
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (h a).add ih

variable [IsNoetherianRing A]

theorem comp_of (hg : IsCompressionUpToNull mY mZ 𝔟 n' g g') (hf : IsCompressionUpToNull mX mY 𝔟 n f f') (e : n + n' = k)
    (h : ∀ (N : ℕ) i j l, i + n = j → j + n' = l → (mZ.π.f l).hom ∘ₗ g j l ∘ₗ ((mY.π ≫ mY.ι - 𝟙 Y).f j).hom ∘ₗ f i j ∘ₗ (mX.ι.f i).hom ∈
      nulls mX.P mZ.P (𝔟 ⊔ maximalIdeal A ^ N) i l) : IsCompressionUpToNull mX mZ 𝔟 k (g ∘[n] f) (g' ∘[n] f') := by
  refine ⟨hg.big.comp hf.big e, hg.ch.comp hf.ch e, null_iff.2 fun i l e' => ?_⟩
  ent add_mem (closed fun N => h N i (i + n) l rfl (by omega))
    (((hg.eq.comp hf.ch e).add ((hg.big.cp mY mZ).ch.comp_null hf.eq e)).entry i l) with [cp, CyclicPatchedModules.comp, Pi.add_apply]

theorem comp (hg : IsCompressionUpToNull mY mZ 𝔟 n' g g') (hf : IsCompressionUpToNull mX mY 𝔟 n f f') (h : Eqv mY mZ 𝔟 n' g ∨ Eqv mX mY 𝔟 n f) (e : n + n' = k) :
    IsCompressionUpToNull mX mZ 𝔟 k (g ∘[n] f) (g' ∘[n] f') := hg.comp_of hf e fun N i j l a b => by
  obtain h | h := h
  · ent post mZ.π (pre mX.ι ((hf.big.mono le_sup_left).pre_nulls ((h.inter N).entry j l) i)) with [π_ι]
  · ent post mZ.π (pre mX.ι ((hg.big.mono le_sup_left).post_nulls (neg_mem ((h.inter N).entry i j)) l)) with [π_ι]

theorem comp_split (hg : IsCompressionUpToNull mY mZ 𝔟 n' g g') (hf : IsCompressionUpToNull mX mY 𝔟 n f f') {a : T ⟶ Y} {b : Y ⟶ U} (sp : IsSplit a b)
    (hb : Eqv mY mU 𝔟 0 (mat b)) (bf : Eqv mX mU 𝔟 n (mat b ∘[n] f)) (ga : Null 𝔟 n' (g ∘[0] mat a)) (e : n + n' = k) :
    IsCompressionUpToNull mX mZ 𝔟 k (g ∘[n] f) (g' ∘[n] f') := hg.comp_of hf e fun N i j l p q => by
  have le : 𝔟 ≤ 𝔟 ⊔ maximalIdeal A ^ N := le_sup_left
  have := middle sp ((isCh_zero_mat (mY.π ≫ mY.ι - 𝟙 Y)).comp ((hf.big.mono le).comp (isCh_zero_mat mX.ι) (zero_add n)) (add_zero n)) (hg.big.mono le) p q
    (by ent pre mX.ι (sub_mem ((hf.big.mono le).pre_nulls ((hb.inter N).entry j j) i) ((bf.inter N).entry i j))
          with [mat_comp_at _ _ p, comp_mat_at, π_ι]) (by simpa using (ga.mono le).entry j l)
  ent post mZ.π this with [mat_comp_at _ _ p, comp_mat_at]

theorem word {κ : Cap r → Mat X X} (h : ∀ c, Eqv mX mX 𝔟 (capDeg c) (κ c)) :
    ∀ η, IsCompressionUpToNull mX mX 𝔟 (deg η) (CyclicPatchedModules.word κ η) (CyclicPatchedModules.word (fun c => cp mX mX (κ c)) η)
  | [] => compression_id mX
  | c :: η => (h c).cp.comp (word h η) (.inl (h c)) (add_comm _ _)

end IsCompressionUpToNull
end ArtinAllFields.CyclicPatchedModules
