import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LinearIdentities
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.HomologyClasses
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.DiagramsOfComplexes
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
namespace Word
open Tate SmithTheory Finset

scoped instance dg_pi_fin {M : Type} [AddCommGroup M] [DifferentialGrading M] {r : ℕ} : DifferentialGrading (Fin r → M) :=
  ⟨(d : M →+ M).compLeft _, fun n => ⟨⟨⟨{x | ∀ m, x m ∈ DifferentialGrading.X n}, fun a b i => add_mem (a i) (b i)⟩, fun _ => zero_mem _⟩, fun a i => neg_mem (a i)⟩⟩

section
variable {p : ℕ} {R α : Type} [CommRing R] {L M N M₀ N₀ : DGModule R} (w : List α)

@[scoped simp] theorem d_apply {r} (x : Fin r → M) (m) : d x m = d (x m) := rfl

theorem isDifferentialGraded_pi (M : DGModule R) (r) : IsDifferentialGraded R (Fin r → M) := by
  have h := M.isDG
  refine ⟨fun c x => funext fun m => h.d_smul c _, fun c _ _ a m => h.smul_mem c (a m), fun x => funext fun m => h.dd _, fun a m => h.d_mem (a m),
    internal_of_part (fun n => ⟨(h.part n).toAddMonoidHom.compLeft _, fun i x a => funext fun m => (h.part_apply n (a m)).trans (by split_ifs <;> rfl)⟩)
      fun S le x => ?_, fun n l => (AddSubgroup.eq_bot_iff_forall _).2 fun x a => funext fun m => by simpa [h.neg n l] using a m⟩
  rw [← univ_sum_single x]
  refine sum_mem fun m _ => h.induct (p := (Pi.single m · ∈ S)) (fun n y a => le n fun k => ?_) (fun x y a b => by rw [Pi.single_add]; exact add_mem a b) _
  obtain rfl | e := eq_or_ne k m <;> simp [*]

abbrev pw (M : DGModule R) : DGModule R := .of (isDifferentialGraded_pi M (w.length + 1))

variable (f : M →ₗ[R] N) (Z : α → M →ₗ[R] N) (z : α → Module.End R M)

def blockDiagonalMap : pw w M →ₗ[R] pw w N := f.compLeft _
def auxiliaryComponent₄ : pw w M →ₗ[R] pw w N := .pi fun m => f ∘ₗ .proj m - w[m.1]?.elim 0 Z ∘ₗ .proj (m + 1)
def inn : M →ₗ[R] pw w N := .pi fun m => w[m.1]?.elim f fun _ => 0
def out : pw w M →ₗ[R] N := f ∘ₗ .proj 0
def tails : M →ₗ[R] pw w M := .pi fun m => ((w.drop m).map z).prod

@[scoped simp] theorem blockDiagonalMap_apply (x m) : DFunLike.coe (F := no_index _) (α := no_index _) (β := fun _ => Fin (w.length + 1) → N) (blockDiagonalMap w f) x m =
  f (x m) := rfl
@[scoped simp] theorem bidiagonal_apply (x m) : DFunLike.coe (F := no_index _) (α := no_index _) (β := fun _ => Fin (w.length + 1) → N) (auxiliaryComponent₄ w f Z) x m =
  f (x m) - w[m.1]?.elim 0 Z (x (m + 1)) := rfl
@[scoped simp] theorem blockInclusion_apply (x m) : DFunLike.coe (F := no_index _) (α := no_index _) (β := fun _ => Fin (w.length + 1) → N) (inn w f) x m =
  (w[m.1]?.elim f fun _ => 0) x := rfl

variable {w} in
theorem val_succ {m : Fin (w.length + 1)} {a} (e : w[m.1]? = some a) : (m + 1).1 = m + 1 :=
  Fin.val_add_one_of_lt (List.getElem?_eq_some_iff.1 e).1

theorem bidiagonal_tails (x) : auxiliaryComponent₄ w f (f ∘ₗ z ·) (tails w z x) = inn w f x := funext fun m => by
  rcases e : w[m.1]? with _ | a
  · simp only [bidiagonal_apply, blockInclusion_apply, e, tails, LinearMap.pi_apply, List.drop_of_length_le (List.getElem?_eq_none_iff.1 e)]; simp
  · obtain ⟨l, k⟩ := List.getElem?_eq_some_iff.1 e
    simp only [bidiagonal_apply, blockInclusion_apply, e, tails, LinearMap.pi_apply, val_succ e, List.drop_eq_getElem_cons l, k]; simp

variable {f Z z}

theorem isHom_word (h : ∀ a, IsHom 0 (z a)) : IsHom 0 (w.map z).prod := by
  induction w with
  | nil => exact .id
  | cons a w ih => exact (h a).comp ih

theorem isHom_pi {r} {f : M → Fin r → N} (h : ∀ m, IsHom 0 (f · m)) : IsHom 0 f := ⟨fun _ _ a m => (h m).deg a, fun x => funext fun m => (h m).comm x⟩

theorem isHom_at (h : IsHom 0 f) (m) : IsHom 0 fun x : pw w M => f (x m) := ⟨fun _ _ a => h.deg (a m), fun _ => h.comm _⟩
theorem isHom_out (h : IsHom 0 f) : IsHom 0 (out w f) := isHom_at w h 0
theorem isHom_diagonal (h : IsHom 0 f) : IsHom 0 (blockDiagonalMap w f) := isHom_pi (isHom_at w h)
theorem isHom_tails (h : ∀ a, IsHom 0 (z a)) : IsHom 0 (tails w z) := isHom_pi fun _ => isHom_word _ h

theorem isHom_inn_of_isHom (h : IsHom 0 f) : IsHom 0 (inn w f) := isHom_pi fun m => by
  simp only [blockInclusion_apply]; cases w[m.1]?; exacts [h, .zero]

theorem isHom_bidiagonal (h : IsHom 0 f) (k : ∀ a, IsHom 0 (Z a)) : IsHom 0 (auxiliaryComponent₄ w f Z) :=
  isHom_pi fun m => (isHom_at w h m).sub (isHom_at w (f := w[m.1]?.elim 0 Z) (by cases w[m.1]?; exacts [.zero, k _]) (m + 1))

theorem homotopy_diagonal {f g : M → N} : Htpy R 0 f g → Htpy R 0 (fun (x : pw w M) m => f (x m)) fun x m => g (x m) :=
  fun ⟨h, deg, e⟩ => ⟨blockDiagonalMap w h, fun _ _ a m => deg (a m), fun _ => funext fun _ => e _⟩

theorem isog_diagonal {c : R} : Isog c f → Isog c (blockDiagonalMap w f) := fun ⟨g, h, a, b⟩ => ⟨blockDiagonalMap w g, isHom_diagonal w h, homotopy_diagonal w a, homotopy_diagonal w b⟩

theorem isEquiv_diagonal : Ch.IsEquiv R 0 f → Ch.IsEquiv R 0 (blockDiagonalMap w f) := fun ⟨k, g, h, a, b⟩ => ⟨isHom_diagonal w k, blockDiagonalMap w g, isHom_diagonal w h, homotopy_diagonal w a, homotopy_diagonal w b⟩

theorem isEquiv_bidiagonal (h : ∀ a, IsHom 0 (z a)) : Ch.IsEquiv R 0 (auxiliaryComponent₄ w .id z) := by
  have hU := isHom_bidiagonal w (f := .id) .id h
  let ν : Module.End R (pw w M) := 1 - auxiliaryComponent₄ w .id z
  have nil (k : ℕ) (x) : ∀ m : Fin (w.length + 1), w.length < m + k → (ν ^ k) x m = 0 := by
    induction k with
    | zero => intro m l; omega
    | succ k ih =>
      intro m l
      rw [pow_succ', Module.End.mul_apply]
      generalize (ν ^ k) x = y at *
      rcases e : w[m.1]? with _ | a
      exacts [by simp [ν, e], by simp [ν, e, ih (m + 1) (by rw [val_succ e]; omega)]]
  have nil : ν ^ (w.length + 1) = 0 := LinearMap.ext fun x => funext fun m => nil _ x m (by omega)
  have hom (k : ℕ) : IsHom 0 ⇑(ν ^ k) := by
    induction k with
    | zero => exact .id
    | succ k ih => rw [pow_succ]; exact ih.comp (IsHom.id.sub hU)
  have l := geom_sum_mul_neg ν (w.length + 1)
  have r := mul_neg_geom_sum ν (w.length + 1)
  rw [nil, sub_zero, show 1 - ν = auxiliaryComponent₄ w .id z from sub_sub_cancel _ _] at l r
  refine ⟨hU, ∑ k ∈ range (w.length + 1), ν ^ k, ?_, .of_eq (LinearMap.congr_fun l), .of_eq (LinearMap.congr_fun r)⟩
  rw [LinearMap.coe_sum, Finset.sum_fn]; exact .sum fun k _ => hom k

theorem equivariant_homotopy_bidiagonal {σ : Module.End R L} {τ : Module.End R N} {π : L →ₗ[R] M} {Z' : α → L →ₗ[R] N} (f : M →ₗ[R] N) (h : ∀ a, EqHtpy R σ τ (Z' a) (Z a ∘ π)) :
    EqHtpy R (blockDiagonalMap w σ) (blockDiagonalMap w τ) (auxiliaryComponent₄ w (f ∘ₗ π) Z') (auxiliaryComponent₄ w f Z ∘ₗ blockDiagonalMap w π) := by
  choose h deg eqv k using h
  refine ⟨auxiliaryComponent₄ w 0 h, fun n x a m => ?_, fun x => ⟨funext fun m => ?_, funext fun m => ?_⟩⟩ <;> rcases e : w[m.1]? with _ | b <;> simp [e, eqv]
  · exact deg b (a _)
  · rw [← neg_add, ← k, neg_sub]; rfl

theorem homotopy_bidiagonal {π : L →ₗ[R] M} {Z' : α → L →ₗ[R] N} (f : M →ₗ[R] N) (h : ∀ a, Htpy R 0 (Z' a) (Z a ∘ π)) :
    Htpy R 0 (auxiliaryComponent₄ w (f ∘ₗ π) Z') (auxiliaryComponent₄ w f Z ∘ₗ blockDiagonalMap w π) :=
  (equivariant_homotopy_bidiagonal w (σ := 1) (τ := 1) f fun a => (h a).imp fun _ k => ⟨k.1, fun x => ⟨rfl, k.2 x⟩⟩).imp fun _ k => ⟨k.1, fun x => (k.2 x).2⟩

variable {σ : Module.End R M} {τ : Module.End R N} {r : M →ₗ[R] M₀} {r' : N →ₗ[R] N₀} {f₀ : M₀ →ₗ[R] N₀} {Z₀ : α → M₀ →ₗ[R] N₀}

theorem blockDiagonalMap_pow (k : ℕ) : blockDiagonalMap w σ ^ k = blockDiagonalMap w (σ ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, ih]; rfl

theorem isPerm_diagonal (h : IsPerm p σ r) : IsPerm p (blockDiagonalMap w σ) (blockDiagonalMap w r) := by
  obtain ⟨j, u, a, b, c⟩ := h.split
  exact ⟨⟨h.char, by rw [blockDiagonalMap_pow, h.pow]; rfl, congrArg (blockDiagonalMap w) h.inv, blockDiagonalMap w j, blockDiagonalMap w u, congrArg (blockDiagonalMap w) a, congrArg (blockDiagonalMap w) b,
    LinearMap.ext fun x => funext fun m => by simpa [show ∀ k : ℕ, (no_index (blockDiagonalMap w σ ^ k)) = _ from blockDiagonalMap_pow w] using LinearMap.congr_fun c (x m)⟩,
    DGModule.isDG _, DGModule.isDG _, isHom_diagonal w h.hom, fun _ _ a m => h.deg (a m), fun x e => funext fun m => h.comm _ (congrFun e m)⟩

theorem equivariant_hom_bidiagonal (h : EqHom σ τ f) (k : ∀ a, EqHom σ τ (Z a)) : EqHom (blockDiagonalMap w σ) (blockDiagonalMap w τ) (auxiliaryComponent₄ w f Z) :=
  ⟨isHom_bidiagonal w h.1 fun a => (k a).1, fun x => funext fun m => by cases e : w[m.1]? <;> simp [e, h.eqv, fun a => (k a).eqv]⟩

theorem eqHom_diagonal_inn (h : EqHom σ τ f) : EqHom σ (blockDiagonalMap w τ) (inn w f) := ⟨isHom_inn_of_isHom w h.1, fun x => funext fun m => by cases e : w[m.1]? <;> simp [e, h.eqv]⟩

theorem induces_bidiagonal (h : Induces σ r r' f f₀) (k : ∀ a, Induces σ r r' (Z a) (Z₀ a)) : Induces (blockDiagonalMap w σ) (blockDiagonalMap w r) (blockDiagonalMap w r') (auxiliaryComponent₄ w f Z) (auxiliaryComponent₄ w f₀ Z₀) :=
  fun x c => funext fun m => by cases e : w[m.1]? <;> simp [e, h (x m) (congrFun c m), fun a => k a (x (m + 1)) (congrFun c _)]

theorem induces_blockInclusion (h : Induces σ r r' f f₀) : Induces σ r (blockDiagonalMap w r') (inn w f) (inn w f₀) :=
  fun x c => funext fun m => by cases e : w[m.1]? <;> simp [e, h x c]

theorem quasiIso_of_isog_of_isUnit {c : R} (u : IsUnit c) (h : IsHom 0 f) : Isog c f → IsQuasiIsomorphism f := by
  rintro ⟨g, k, a, b⟩
  obtain ⟨v, e⟩ := u.exists_left_inv
  exact IsEquiv.qis ⟨h, v • g, k.smul M.isDG v, (a.smul M.isDG v).congr (by simp [smul_smul, e]), (b.smul N.isDG v).congr (by simp [smul_smul, e])⟩
end

open ArtinAllFields.SphereSpectrum.Pat.pat in
theorem corner {ι κ : Type} {A α : ι → Type} [∀ i, CommRing (A i)] [CommRing κ] (ξ : (∀ i, A i) →+* κ) {L M N : ∀ i, DGModule (A i)} (w : ∀ i, List (α i))
    {π : ∀ i, L i →ₗ[A i] M i} {f : ∀ i, M i →ₗ[A i] N i} {Z : ∀ i, α i → L i →ₗ[A i] N i} {z : ∀ i, α i → Module.End (A i) (M i)}
    (hπ : ∀ i, Ch.IsEquiv (A i) 0 (π i)) (hf : ∀ i, IsHom 0 (f i)) (hz : ∀ i a, IsHom 0 (z i a)) {c} (u : IsUnit (ξ c)) (int : ∀ i, Isog (c i) (f i))
    (h : ∀ i a, Htpy (A i) 0 (Z i a) fun x => f i (z i a (π i x))) :
    IsQuasiIsomorphism (pat.map ξ 0 fun i => auxiliaryComponent₄ (w i) (f i ∘ₗ π i) (Z i)) ∧ ∀ y x, d y = 0 → d x = 0 →
      cl (pat.map ξ 0 (fun i => auxiliaryComponent₄ (w i) (f i ∘ₗ π i) (Z i)) y) = cl (pat.map ξ 0 (fun i => inn (w i) (f i)) x) →
      cl (pat.map ξ 0 (fun i => out (w i) (π i)) y) = cl (pat.map ξ 0 (fun i => ((w i).map (z i)).prod) x) := by
  have hF i := isHom_diagonal (w i) (hf i)
  have hU i := isEquiv_bidiagonal (w i) (hz i)
  have hP i := isEquiv_diagonal (w i) (hπ i)
  have hT i := isHom_tails (w i) (hz i)
  have hB := isHom_map (ξ := ξ) fun i => isHom_bidiagonal (w i) (Z := (f i ∘ₗ z i ·)) (hf i) fun a => (hf i).comp (hz i a)
  have qB : IsQuasiIsomorphism (pat.map ξ 0 fun i => auxiliaryComponent₄ (w i) (f i) (f i ∘ₗ z i ·)) :=
    ((quasiIso_of_isog_of_isUnit (M := pat ξ _) (N := pat ξ _) u (isHom_map hF) (isog ξ (fun i => (hF i).deg) fun i => isog_diagonal (w i) (int i))).comp (isEquiv ξ hU).qis
      (isHom_map hF) (isEquiv ξ hU).1).htpy (R := κ) (e := 0)
      (.of_eq (triangle ξ (fun i => (hU i).deg) fun i x => funext fun m => by cases e : (w i)[m.1]? <;> simp [e]))
  have H := htpy ξ fun i => homotopy_bidiagonal (w i) (Z := (f i ∘ₗ z i ·)) (π := π i) (f i) (h i)
  rw [funext (map₀_comp ξ (fun i => (hP i).deg) fun i => auxiliaryComponent₄ (w i) (f i) (f i ∘ₗ z i ·))] at H
  refine ⟨(qB.comp (isEquiv ξ hP).qis hB (isEquiv ξ hP).1).htpy H.symm, fun y x cy cx e => ?_⟩
  rw [cl_eq.2 (H.cycle cy), ← triangle ξ (fun i => (hT i).deg) (fun i => bidiagonal_tails (w i) (f i) (z i)) x] at e
  have := (IsAdditiveChainMap.of (isHom_map (ξ := ξ) fun i => isHom_out (w i) (f := (.id : M i →ₗ[A i] M i)) .id)).congr
    ((IsAdditiveChainMap.of hB).inj qB ((IsAdditiveChainMap.of (isEquiv ξ hP).1).cyc cy) ((IsAdditiveChainMap.of (isHom_map hT)).cyc cx) e)
  rwa [← map₀_comp ξ fun i => (hP i).deg, ← map₀_comp ξ fun i => (hT i).deg] at this

end Word

end ArtinAllFields.SphereSpectrum.Pat
