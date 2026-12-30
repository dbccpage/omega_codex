import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CoefficientsPole
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.Boundary
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Twist
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Op.Bd.BoundaryCoefficients
open Ch ArtinAllFields.Cx Finset
open Sh (Oper)
open Sh.Face (low ends high pair)
variable {p n n' N : ℕ} [Fact p.Prime] [NeZero n] [NeZero n'] [NeZero N] {K R B W : Type} [Field K] [NumberField K] [CommRing R] [CommRing B] [Algebra ℤ_[p] R]
  [Algebra ℤ_[p] B] [AddCommGroup W] [Module R W] (X : Side p K) (S S' : Set (Pl K)) {χ χ₁ χ₂ : Kˣ →* B}

abbrev coeffOp (c : Ker N N K B) (la : (Af K)ˣ → B) (ℓ : B →+ R) : Oper N R X S := Oper.of X S fun _ => coeff X S' c la ℓ _

variable {X S S'} {la : (Af K)ˣ → B}

theorem lin_eq_ch_of_isSupp (T : Oper N R X S) (π : Submodule R (GA K N → W)) {A} (a : X.IsSupp S A) : T.lin π A = T.ch ⟨W, π, A, a⟩ := by apply DualOperator.lin_eq

section
variable {c : Ker N N K B} (z : IsZeta X S' χ c la) (le : S ⊆ S')
include z le

theorem lin_coeff (ℓ : B →+ R) (π : Submodule R (GA K N → W)) {A} (a : X.IsSupp S A) : (coeffOp X S S' c la ℓ).lin π A = coeff X S' c la ℓ _ := by
  have o := Sh.ExactFreeChains.isOrd (X := X) (N := N) (R := R) le z.lev
  exact (lin_eq_ch_of_isSupp _ π a).trans (congrFun (Oper.chainMap_of (fun C => z.isHom ℓ (o C)) fun C C' _ => by intros; exact z.natural ℓ (o C) (o C') le ‹_›) ⟨W, π, A, a⟩)

theorem zeta_eq : Oper.zeta X S S' c la = coeffOp X S S' c la (.id B) :=
  congrArg (Oper.of X S) (funext fun C => (z.coeff_ringHom (Sh.ExactFreeChains.isOrd le z.lev C) (.id B)).symm)
end

variable {c : Ker (n + n') (n + n') K B} (z : IsZeta X S' χ c la) (le : S ⊆ S') {b : Bool}
include z le

theorem isOrd_ends (lev : IsLev p S) (π : Submodule R (GA K (n + n') → W)) : X.IsOrd S' (ends X S π {b}) :=
  (Side.IsPair.rel π _ _ (X.isSupp_allow lev) (X.isSupp_allow lev)).mono le z.lev.finite z.toZ'.lv₂

theorem on_ends (lev : IsLev p S) (ℓ : B →+ R) (π : Submodule R (GA K (n + n') → W)) (F) :
    (ends X S π {b}).map (high X S π {b}) id id ∘ₗ F = (coeffOp X S S' c la ℓ).lin π _ ∘ₗ (ends X S π {b}).map (high X S π {b}) id id ↔ F = coeff X S' c la ℓ _ := by
  have e : locOp S (fun f : GA K (n + n') → W => f 1) = id := by ext; simp [locOp]
  have := z.natural ℓ (Ψ' := high X S π {b}) (isOrd_ends (b := b) z le lev π) (Sh.ExactFreeChains.isOrd le z.lev ⟨W, π, _, X.isSupp_allow lev⟩) le (φ := (· 1))
  rw [e] at this
  rw [lin_coeff z le ℓ π (X.isSupp_allow lev),
    this ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ h => h.1, fun _ _ _ _ h => by rwa [List.map_id]⟩]
  exact LinearMap.cancel_left (X.exact_rel (Sh.Face.allow_mono (Set.empty_subset _))).2.2.1

theorem hasBdAt_coeff [Algebra R B] {δ : Fin (n + n') → (Af K)ˣ →* Rˣ} {δ' : Fin (n + n') → (Af K)ˣ →* Bˣ} (ch : IsChar p S δ) (e : ∀ i x, δ' i x = algebraMap R B (δ i x))
    {c₁ : Ker n n K B} {c₂ : Ker n' n' K B} {la₁ la₂ : ℕ → (Af K)ˣ → B} (z₁ : ∀ i, IsZeta X S' χ₁ c₁ (la₁ i)) (z₂ : ∀ i, IsZeta X S' χ₂ c₂ (la₂ i)) {r : ℕ → B} {len m : ℕ}
    (H : (Oper.zeta X S S' c la).HasBdAt b δ' (δ' ∘ Fin.castAdd n') (δ' ∘ Fin.natAdd n) len (fun i => r i • Oper.zeta X S S' c₁ (la₁ i))
      fun i => Oper.zeta X S S' c₂ (la₂ i)) {t : B →+ B}
    (p₁ : ∀ i < len, Htpy B 0 (coeff X S' c₁ (la₁ i) t (low X S (X.principalSeriesAt B S (δ' ∘ Fin.castAdd n')))) 0)
    (p₂ : ∀ i < len, Htpy B 0 (coeff X S' c₂ (la₂ i) t (low X S (X.principalSeriesAt B S (δ' ∘ Fin.natAdd n)))) 0) {ℓ : B →ₗ[R] R} {ℓ₁ ℓ₂ : ℕ → ℕ → B →ₗ[R] R}
    (eq : ∀ i < len, ∀ x y, ℓ (r i * ((x - t x) * (y - t y))) = ∑ j ∈ range m, ℓ₁ i j x * ℓ₂ i j y) :
    (coeffOp X S S' c la ℓ.toAddMonoidHom).HasBdAt b δ (δ ∘ Fin.castAdd n') (δ ∘ Fin.natAdd n) (len * m)
      (fun a => coeffOp X S S' c₁ (la₁ (a / m)) (ℓ₁ (a / m) (a % m)).toAddMonoidHom) fun a => coeffOp X S S' c₂ (la₂ (a / m)) (ℓ₂ (a / m) (a % m)).toAddMonoidHom := by
  have ch' := isChar_map ch e
  have sub {R : Type} [CommRing R] {δ : Fin (n + n') → (Af K)ˣ →* Rˣ} (ch : IsChar p S δ) {k} (f : Fin k → _) : IsChar p S (δ ∘ f) := ⟨ch.lev, ch.nil, fun _ => ch.smooth _⟩
  have bij {R : Type} [CommRing R] [Algebra ℤ_[p] R] {δ : Fin (n + n') → (Af K)ˣ →* Rˣ} (ch : IsChar p S δ) :=
    Sh.Face.bijOn_twSub (X := X) (n' := n') (π₀ := X.principalSeriesAt R S (δ ∘ Fin.castAdd n')) ch.lev ch.nil
  simp only [Sh.Face.twSub_flagged_eq_flagged_eps_pow] at bij
  have em : X.IsSupp S ∅ := fun _ h => h.elim
  have up {k} [NeZero k] (f : Fin k → _) : IsUp X S' (algebraMap R B).toSemilinearMap (low X S (X.principalSeriesAt R S (δ ∘ f))) (low X S (X.principalSeriesAt B S (δ' ∘ f))) :=
    ⟨Sh.ExactFreeChains.isOrd le z.lev ⟨R, _, _, em⟩, Sh.ExactFreeChains.isOrd le z.lev ⟨B, _, _, em⟩, isChange_sys X S (algebraMap_comp_mem_flagged X (sub ch f) fun _ => e _) ∅⟩
  have lz {k} [NeZero k] {χ} {c : Ker k k K B} {la} (z : IsZeta X S' χ c la) (π : Submodule B (GA K k → B)) : (Oper.zeta X S S' c la).lin π ∅ = X.zeta S' c la _ := by
    rw [zeta_eq z le, lin_coeff z le _ _ em]; exact z.coeff_ringHom (Sh.ExactFreeChains.isOrd le z.lev ⟨B, _, _, em⟩) (.id B)
  have sm (r : B) (T : Oper n B X S) (π : Submodule B (GA K n → B)) : (r • T).lin π ∅ = r • T.lin π ∅ := by rw [lin_eq_ch_of_isSupp _ _ em, lin_eq_ch_of_isSupp _ _ em, map_smul]; rfl
  rw [zeta_eq z le] at H
  replace H := H (X.zeta S' c la _) ((on_ends z le ch.lev _ _ _).2 (z.coeff_ringHom (isOrd_ends z le ch.lev _) (.id B)).symm)
  simp only [sm, lz (z₁ _), lz (z₂ _), TensorProduct.map_smul_left, sum_range] at H eq
  have st := Sh.Face.isStep_flagged_pair (X := X) (W := B) ch'
  have pr := Sh.Face.isProd_left (X := X) (X.principalSeriesAt B S (Sh.Face.fstChar p δ')) (sub ch' (Fin.natAdd n))
  have comm := (Sh.Face.isStep_flagged_pair (X := X) (W := R) ch).faceMap_change (Sh.Face.isProd_left _ (sub ch _)) (bij ch) st pr (bij ch') (Set.mem_singleton b)
    (algebraMap R B).toSemilinearMap (algebraMap R B).toSemilinearMap (algebraMap R B).toSemilinearMap (fun x y => (algebraMap R B).map_mul y x) (algebraMap_comp_mem_flagged X ch e)
    (algebraMap_comp_mem_flagged X (Sh.Face.isChar_factors ch).1 fun i x => by
      simp [Sh.Face.fstChar, e, show algebraMap R B (eps p .univ R x) = eps p .univ B x from map_padic ch.nil _ _]) (algebraMap_comp_mem_flagged X (sub ch _) fun _ => e _)
  have u : IsUp X S' (algebraMap R B).toSemilinearMap (ends X S (X.principalSeriesAt R S δ) {b}) (ends X S (X.principalSeriesAt B S δ') {b}) :=
    ⟨isOrd_ends z le ch.lev _, isOrd_ends z le ch.lev _, isChange_rel X S (algebraMap_comp_mem_flagged X ch e) _ _⟩
  have := htpy_of_pole (ι := Fin len) (J := Fin m) u (up (Fin.castAdd n')) (up (Fin.natAdd n)) (u.ch.isHom X.valid_rel X.valid_rel)
    (isExt_change_low_flagged X (sub ch _) fun _ => e _) (isExt_change_low_flagged X (sub ch _) fun _ => e _) (st.isEquiv_faceMap pr (bij ch') b).1 comm z (z₁ ·) (z₂ ·) H
    (fun i => p₁ i i.2) (fun i => p₂ i i.2) fun i => eq i i.2
  intro F h
  obtain rfl := (on_ends z le ch.lev _ _ _).1 h
  simp only [lin_coeff (z₁ _) le (R := R) (W := R) _ _ em, lin_coeff (z₂ _) le (R := R) (W := R) _ _ em, sum_range]
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.symm.sum_comp] at this
  exact this

end ArtinAllFields.EF.Op.Bd.BoundaryCoefficients
