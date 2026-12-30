import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.TensorComplex
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.PatchedElements
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.Kunneth₂
open CategoryTheory MonoidalCategory Filter
open ArtinAllFields.OperatorCalculus (Htpy RankAt)
variable {A : Type} [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)] {x : StageRingProduct R →+* A} {P Q : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {t : ℤ} {u : StageRingProduct R}

theorem exists_picks [IsNoetherianRing A] {Y : ArtinAllFields.OperatorCalculus.Cx A} (ab : Above t Y) {φ : Y ⟶ Y} {J} (fin : ∀ j ≥ J, ∃ r, Fac r (φ.f j)) {σ : Type} (T : σ → (Y ⟶ Y)) :
    ∃ (r : ℕ) (s : Fin r → σ), ∀ a, ∃ c : Fin r → A, ∀ j ≥ J, (φ ≫ (T a - ∑ k, c k • T (s k)) ≫ φ).f j = 0 := by
  choose! r s y e using fin
  obtain ⟨m, hm⟩ : ∃ m : (Y ⟶ Y) →ₗ[A] ∀ j : Finset.Icc J t, Fin (r j) → Fin (r j) → A, ∀ (f : Y ⟶ Y) (j : Finset.Icc J t) a b, s j.1 a ((f.f j.1).hom (y j.1 b)) = m f j a b :=
    ⟨⟨⟨fun f j a b => s j a ((f.f j).hom (y j b)), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩, fun _ _ _ _ => rfl⟩
  obtain ⟨G, le, sp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A) (.range fun a => m (T a))).1 (IsNoetherian.noetherian _)
  obtain ⟨n, g, hg⟩ := G.finite_toSet.fin_embedding
  rw [← hg] at le sp
  choose p hp using Set.range_subset_iff.1 le
  refine ⟨n, p, fun a => ((Submodule.mem_span_range_iff_exists_fun A).1 (sp.le (Submodule.subset_span ⟨a, rfl⟩))).imp fun c k j l => ?_⟩
  have z : m (T a - ∑ k, c k • T (p k)) = 0 := by simp [hp, k]
  generalize T a - _ = f at z
  ext v
  obtain h | h := lt_or_ge t j
  · exact ab j h _
  have := hm f ⟨j, Finset.mem_Icc.2 ⟨l, h⟩⟩
  change (φ.f j).hom ((f.f j).hom ((φ.f j).hom v)) = 0
  rw [e j l, e j l]; simp [this, z]

theorem low_of {Y : ArtinAllFields.OperatorCalculus.Cx A} {φ f : Y ⟶ Y} {u : A} {k : ℕ} {J} (h : Htpy (u ^ k • 𝟙 _) φ) (z : ∀ j ≥ J, (φ ≫ f ≫ φ).f j = 0) : f ∈ low u J :=
  ⟨k + k, _, by simp [ho_eq, ← ho_eq.1 h, pow_add, mul_smul], z⟩

variable (len : StageIndex₂ → ℕ) (U : ℕ → ∀ i, P i ⟶ P i) (T : ℕ → ∀ i, Q i ⟶ Q i) {r : ℕ}

def pk (s : StageIndex₂ → ℕ) (i : StageIndex₂) : Q i ⟶ Q i := T (s i) i
def err (c : Fin r → ℕ → StageRingProduct R) (s : Fin r → StageIndex₂ → ℕ) (a : ℕ) (i : StageIndex₂) : Q i ⟶ Q i := T a i - ∑ k, c k a i • T (s k i) i
def bi (i : StageIndex₂) : P i ⊗ Q i ⟶ P i ⊗ Q i := ∑ a ∈ Finset.range (len i), U a i ⊗ₘ T a i
def cb (c : ℕ → StageRingProduct R) (i : StageIndex₂) : P i ⟶ P i := ∑ a ∈ Finset.range (len i), c a i • U a i

theorem pt_pk_err_eq_sub_sum (c : Fin r → _) (s σ) : pt x (pk (err T c s) σ) = pt x (pk T σ) - ∑ k, (x fun i => c k (σ i) i) • pt x (pk T (s k)) := by
  simp only [← LinearMap.map_smulₛₗ, ← map_sum, ← map_sub]
  exact congrArg _ (funext fun i => by simp [pk, err])

theorem bi_err (c : Fin r → _) (s) : bi len U (err T c s) = bi len U T - ∑ k, fun i => cb len U (c k) i ⊗ₘ pk T (s k) i := funext fun i => by
  simp [bi, err, cb, pk, ← tensorHomBilinear_apply, Finset.sum_comm (s := .range _)]

variable [IsNoetherianRing A] {G : ∀ i : StageIndex₂, Ideal (R i.1)} (ad : IsAdic x G) (aP : ∀ i, Above t (P i)) (aQ : ∀ i, Above t (Q i)) (fQ : IsFin u Q)
include ad aP aQ fQ

theorem expand_at (J) : ∃ (r : ℕ) (c : Fin r → _) (s : _), (∀ σ, pt x (pk (err T c s) σ) ∈ low (x u) J) ∧ pt x (bi len U (err T c s)) ∈ low (x u) (J + t) := by
  obtain ⟨k, φ, hφ, fin⟩ := fQ J
  obtain ⟨r, s, ex⟩ := exists_picks (above_patF ad.surj aQ) (fun j l => (fin j l).imp fun _ => fac_pt_of_surjective ad.surj) fun σ => pt x (pk T σ)
  obtain ⟨c, sm⟩ := uniform (C := fun i => Fin r → R i.1)
    (fun n i a c => ∀ j ≥ J, ∀ v, ((φ i ≫ (T a i - ∑ k, c k • T (s k i) i) ≫ φ i).f j).hom v ∈ G i ^ n • (⊤ : Submodule (R i.1) ((Q i).X j)))
    (fun _ _ le i a c h j l v => Submodule.smul_mono_left (Ideal.pow_le_pow_right le) (h j l v)) fun σ => by
    obtain ⟨c, z⟩ := ex σ
    obtain ⟨c, rfl⟩ := ad.surj.comp_left c
    simp only [Function.comp_apply] at z
    rw [← pt_pk_err_eq_sub_sum T (fun k _ => c k), ← pt_comp, ← pt_comp] at z
    refine ⟨fun i k => c k i, fun n => ((Set.finite_Icc J t).eventually_all.2 fun j m => (ad.map _).1 (z j m.1) n).mono fun i h j l v => ?_⟩
    exact (lt_or_ge t j).elim (fun k => Set.mem_of_eq_of_mem (aQ i j k _) (Submodule.zero_mem _)) fun k => h j ⟨l, k⟩ v
  refine ⟨r, fun k a i => c i a k, s, fun σ => low_of (htpy_pt_of_eventually ad.ae hφ) fun j l => ?_,
    low_of (htpy_pt_of_eventually (k := k) (φ := fun i => 𝟙 (P i) ⊗ₘ φ i) ad.ae (hφ.mono fun i h => ?_)) fun j l => ?_⟩
  · rw [← pt_comp, ← pt_comp, ad.map]; exact fun n => (sm n).mono fun i h => h (σ i) j l
  · simpa only [one_mul] using htpy_scalar ⟨.ofEq (one_smul (R i.1) (𝟙 (P i)))⟩ h
  rw [← pt_comp, ← pt_comp, ad.map]
  refine fun n => (sm n).mono fun i h z => ?_
  simp only [bi, Preadditive.sum_comp, Preadditive.comp_sum, tensorHom_comp_tensorHom]
  refine Finset.sum_induction _ (fun f : P i ⊗ Q i ⟶ P i ⊗ Q i => (f.f j).hom z ∈ G i ^ n • (⊤ : Submodule (R i.1) ((P i ⊗ Q i).X j)))
    (fun _ _ => Submodule.add_mem _) (Submodule.zero_mem _) fun a _ => tensorObj_map_mem_of_tmul _ _ (fun b v w => ?_) z
  by_cases k : b ≥ J
  · rw [tensorHom_apply_tmul]; exact Submodule.smul_top_le_comap_smul_top _ _ (h a b k w)
  · simp [aP i _ (by omega) v]

theorem expand {ρ J} (B : Betti (x u) ((patchingFunctor x).obj Q) ρ) (z : ∀ j ≤ J, ρ j = 0) {κ}
    (nat : ∀ (f : ∀ i, P i ⟶ P i) (g : ∀ i, Q i ⟶ Q i), κ ≫ pt x (fun i => f i ⊗ₘ g i) = (pt x f ⊗ₘ pt x g) ≫ κ) :
    ∃ (r : ℕ) (c : Fin r → _) (s : _), (∀ σ, pt x (pk (err T c s) σ) ∈ low (x u) J) ∧
      ∀ J, κ ≫ pt x (bi len U T) - (∑ k, pt x (cb len U (c k)) ⊗ₘ pt x (pk T (s k))) ≫ κ ∈ low (x u) J := by
  have e (T) {r} (c : Fin r → _) (s) : κ ≫ pt x (bi len U (err T c s)) = κ ≫ pt x (bi len U T) - (∑ k, pt x (cb len U (c k)) ⊗ₘ pt x (pk T (s k))) ≫ κ := by
    simp only [bi_err, map_sub, map_sum, Preadditive.comp_sub, Preadditive.comp_sum, Preadditive.sum_comp, nat]
  obtain ⟨r, c, s, h, -⟩ := expand_at len U T ad aP aQ fQ J
  refine ⟨r, c, s, h, fun J' => ?_⟩
  obtain ⟨r', c', s', -, k⟩ := expand_at len U (err T c s) ad aP aQ fQ (J' - t)
  replace k := low_pre k κ
  rw [e, sub_add_cancel] at k
  rw [← e]
  exact (Submodule.sub_mem_iff_left _ (low_post (sum_mem fun _ _ => low_tensor (above_patF ad.surj aP) (low_all B z (h _) _) _) κ)).1 k

end ArtinAllFields.EF.Sh.Kunneth₂
