import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y T : SmallScheme₂}
namespace Loc
theorem asc {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ T} {n : ℤ} {J : D Λ W} {K : D Λ X} {L : D Λ Y} {M : D Λ T}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g n L M) {ef fg efg} (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg)
    (h₃ : ef ≫ g = efg) (h₄ : e ≫ fg = efg) :
    (α.comp φ ef 0).comp ψ efg n = α.comp (φ.comp ψ fg n) efg n :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ _ _ _
theorem sub_zero_src {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (h : IsZero ((derivedEtalePullback Λ f).obj L)) (φ : DerivedArrowOver f n K L) :
    φ = 0 := h.eq_of_src _ _
theorem isZero_of_id {K : D Λ X} (h : DerivedArrowOver.id K = 0) : IsZero K := by
  rw [IsZero.iff_id_eq_zero]
  have : (DerivedArrowOver.ofDEquiv K K 0) (ShiftedHom.mk₀ 0 rfl (𝟙 K)) = 0 := h
  have h2 := (DerivedArrowOver.ofDEquiv K K 0).map_eq_zero_iff.1 this
  exact (ShiftedHom.homEquiv 0 rfl).injective (h2.trans (ShiftedHom.mk₀_zero _ _ 0 rfl).symm)
theorem isZero_of_cartesian_of_isZero_pullback {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (h : φ.IsCartesianOfDegree)
    (hz : IsZero ((derivedEtalePullback Λ f).obj L)) : IsZero K :=
  isZero_of_id ((h.bij (𝟙 X) f (by simp) 0 0 rfl K).1 (sub_zero_src hz _ |>.trans (sub_zero_src hz _).symm))
theorem isZero_pullback_comp {K : D Λ Y} (f : X ⟶ Y) (g : W ⟶ X) (fg : W ⟶ Y) (h : g ≫ f = fg)
    (hz : IsZero ((derivedEtalePullback Λ f).obj K)) : IsZero ((derivedEtalePullback Λ fg).obj K) :=
  isZero_of_cartesian_of_isZero_pullback (DerivedArrowOver.tr_isCartesianOfDegree K g f fg h) ((derivedEtalePullback Λ g).map_isZero hz)
theorem isZero_pb' {K : D Λ Y} (f : X ⟶ Y) (g : W ⟶ X) (fg : W ⟶ Y) (h : g ≫ f = fg)
    (hz : IsZero ((derivedEtalePullback Λ fg).obj K)) : IsZero ((derivedEtalePullback Λ g).obj ((derivedEtalePullback Λ f).obj K)) :=
  isZero_of_cartesian_of_isZero_pullback ((DerivedArrowOver.cart_isCartesianOfDegree g _).comp (DerivedArrowOver.cart_isCartesianOfDegree f K) (fg := fg) (k := 0) h rfl) hz
theorem isZero_of_van {K : D Λ Y} {Z : Set Y} (hv : VanOn K Z) (f : X ⟶ Y) (h : ∀ x, f x ∈ Z) :
    IsZero ((derivedEtalePullback Λ f).obj K) :=
  isZero_of_small _ fun x _ => isZero_pb' f x.x _ rfl (hv (x.map f) (h _))
theorem vanOn_preimage_of_isCartesianOfDegree {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (h : φ.IsCartesianOfDegree) {Z : Set Y} (hv : VanOn L Z) :
    VanOn K (f ⁻¹' Z) := fun x hx =>
  isZero_of_cartesian_of_isZero_pullback ((DerivedArrowOver.cart_isCartesianOfDegree x.x _).comp h (fg := x.x ≫ f) (k := 0) rfl rfl) (hv (x.map f) hx)
structure RS (Z : Set X) (K : D Λ X) where
  U : SmallScheme₂
  j : U ⟶ X
  [op : IsOpenImmersion j]
  rj : Set.range j = Zᶜ
  KU : D Λ U
  L : D Λ X
  ψ : DerivedArrowOver j 0 KU L
  push : ψ.IsPush
  R : D Λ X
  T : Tri R K L
  cart : (ψ.comp T.b j 0).IsCartesianOfDegree
  bK : Bdd K
attribute [instance] RS.op
theorem RS.nonempty {Z : Set X} (hZ : IsClosed Z) {K : D Λ X} (hK : Bdd K) : Nonempty (RS Z K) := by
  let U : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  obtain ⟨a, ha⟩ := (DerivedArrowOver.cart_isCartesianOfDegree U.ι K).bdd hK
  obtain ⟨L, ψ, -, hψ⟩ := DerivedArrowOver.exists_push U.ι ((derivedEtalePullback Λ U.ι).obj K) a
  obtain ⟨b, hb⟩ := (hψ 0 0 rfl K).2 (DerivedArrowOver.cartesianArrow U.ι K)
  obtain ⟨R, T, rfl⟩ := Tri.exists_fiber b
  exact ⟨⟨U, U.ι, by simp [U], _, L, ψ, hψ, R, T, by rw [show ψ.comp T.b U.ι 0 = _ from hb]; exact DerivedArrowOver.cart_isCartesianOfDegree _ _, hK⟩⟩
namespace RS
variable {Z : Set X} {K : D Λ X} (S : RS Z K) {Z' : Set Y} {K' : D Λ Y} (S' : RS Z' K')
theorem bKU : Bdd S.KU := S.cart.bdd S.bK
theorem bR : Bdd S.R := S.T.bdd₁ S.bK (S.push.bdd S.bKU)
theorem psi_isCartesianOfDegree : S.ψ.IsCartesianOfDegree := by
  have sq : IsPullback (𝟙 S.U) (𝟙 S.U) S.j S.j := IsPullback.of_horiz_isIso_mono ⟨rfl⟩
  obtain ⟨φ', h⟩ := exists_isBC sq S.ψ (DerivedArrowOver.id _) (DerivedArrowOver.cartesianArrow S.j S.L) (DerivedArrowOver.id_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h1 := (DerivedArrowOver.isPush_iff_isCartesianOfDegree φ').1 (baseChangeAlong_etale _ _ _ _ _ _ h S.bKU S.push)
  have h2 := h1.comp (DerivedArrowOver.cart_isCartesianOfDegree S.j S.L) (fg := 𝟙 _ ≫ S.j) (k := 0) rfl rfl
  rw [h.w] at h2
  have h3 : ∀ (g) (e : 𝟙 _ ≫ S.j = g), ((DerivedArrowOver.id S.KU).comp S.ψ (𝟙 _ ≫ S.j) 0).IsCartesianOfDegree →
      ((DerivedArrowOver.id S.KU).comp S.ψ g 0).IsCartesianOfDegree := by rintro _ rfl h; exact h
  simpa using h3 S.j (by simp) h2
theorem van : VanOn S.R Zᶜ := by
  obtain ⟨T, A⟩ := Tri.exists_pull S.T S.j (DerivedArrowOver.cartesianArrow S.j S.R) _ _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) S.cart S.psi_isCartesianOfDegree
  have h : T.b.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [A.b]; exact S.cart) S.cart
  intro x hx
  rw [← S.rj] at hx
  have hr : Set.range x.x ⊆ Set.range S.j := by
    rintro _ ⟨p, rfl⟩; rwa [Subsingleton.elim p (IsLocalRing.closedPoint x.Ω)]
  exact isZero_pullback_comp S.j (IsOpenImmersion.lift S.j x.x hr) _ (IsOpenImmersion.lift_fac _ _ _) (T.isCartesianOfDegree_b_iff.1 h)
theorem up (a : Y ⟶ X) {M : D Λ X} (hM : VanOn M Zᶜ) (h : a ⁻¹' Z ⊆ Z') (n : ℤ) :
    Function.Bijective fun ψ : DerivedArrowOver a n S'.R M => S'.T.a.comp ψ a n := by
  have z : ∀ (k) (ρ : DerivedArrowOver a k S'.L M), ρ = 0 := fun k ρ =>
    (S'.push.bij a (S'.j ≫ a) rfl k k (zero_add k) M).1 (by
      have hz := isZero_of_van hM (S'.j ≫ a) fun x hx => by
        have : S'.j x ∈ Z'ᶜ := S'.rj ▸ ⟨x, rfl⟩
        exact this (h (by simpa using hx))
      exact (sub_zero_src hz _).trans (sub_zero_src hz _).symm)
  constructor
  · intro x y hxy
    obtain ⟨w, hw⟩ := S'.T.ex₁ (n - 1) n (by omega) M (x + (-1 : Λ) • y) (by
      rw [DerivedArrowOver.comp_add, DerivedArrowOver.comp_smul, show S'.T.a.comp x a n = _ from hxy]; simp)
    rw [z _ w, DerivedArrowOver.comp_zero] at hw
    simpa [← sub_eq_add_neg, eq_comm, sub_eq_zero] using hw
  · intro x; exact S'.T.ex₂ n M x (z _ _)
end RS
end Loc
end EtaleCohomologyTheory
