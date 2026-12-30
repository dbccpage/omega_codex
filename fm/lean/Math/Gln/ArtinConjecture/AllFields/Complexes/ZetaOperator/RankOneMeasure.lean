import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.TopClass
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.GroupRingBaseChange
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DerivedInvariantsMain
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.RankOneChains
open Matrix Ch ArtinAllFields.Cx
variable {p n q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  (X : Side p K) {S : Set (Pl K)} {la : (Af K)ˣ → R} (lev : IsLev p S) (ch : (p : R) = 0)
open scoped TensorProduct RankOneCoordinates
attribute [local irreducible] Side.wt Side.zeta kernel Sys.desc Cx.change zetaOne massAt mass
set_option maxHeartbeats 500000
include lev ch

section
variable {τ : Chr q K} (hτ : IsRetr p S τ)
include hτ

theorem exact_above : ∀ m > (rk S : ℤ), ExactAt (X.one S (univ R τ)).Ch m := by
  obtain ⟨_⟩ := RankOneCoordinates.nonempty_algebra ch
  exact RankOneCoordinates.exact_above X lev hτ

theorem exists_coord : ∃ ε : (X.one S (univ R τ)).Ch →ₛₗ[(Cyc.aug R q).toRingHom] Pic X S → R, (∀ x, ε (d x) = 0) ∧
    (∀ x ∈ DifferentialGrading.X (rk S), d x = 0 → ε x = 0 → ∃ y, d y = x) ∧ (∀ f, ∃ x ∈ DifferentialGrading.X (rk S), d x = 0 ∧ ε x = f) ∧
    (∀ g c x, d x = 0 → ε (tr X S _ g x) c = ε x (g • c)) ∧ ∀ ω : Fix R q _, ω ∈ DifferentialGrading.X (rk S) → d ω = 0 →
      (IsInv X S τ ω ↔ ∃ a : R, ε (ω 0) = fun _ => a) ∧ (IsTop X S τ ω ↔ ∃ a : Rˣ, ε (ω 0) = fun _ => a.val) := by
  obtain ⟨_⟩ := RankOneCoordinates.nonempty_algebra ch
  obtain ⟨u, t, du⟩ := exists_dual lev.finite hτ
  exact ⟨⟨(RankOneCoordinates.top X t).toAddHom, fun a x => by simp [RankOneCoordinates.top, RankOneCoordinates.red_smul]⟩, RankOneCoordinates.top_d X lev hτ du, RankOneCoordinates.top_inj X lev hτ du, RankOneCoordinates.top_surj X lev hτ du,
    fun g c x _ => RankOneCoordinates.top_tr X lev hτ g c x, fun ω m c => ⟨RankOneCoordinates.isInv_iff X lev hτ du m c, RankOneCoordinates.isTop_iff X lev hτ du m c⟩⟩

theorem exists_top : ∃ ω, IsTop (R := R) X S τ ω := by
  obtain ⟨_⟩ := RankOneCoordinates.nonempty_algebra ch
  obtain ⟨u, t, du⟩ := exists_dual lev.finite hτ
  obtain ⟨x, mx, cx, e⟩ := RankOneCoordinates.top_surj X lev hτ du fun _ => (1 : R)
  obtain ⟨ω, m, c, rfl⟩ := RankOneCoordinates.exists_fix X lev hτ mx cx
  exact ⟨ω, (RankOneCoordinates.isTop_iff X lev hτ du m c).2 ⟨1, e⟩⟩
end

variable {u : Fin (r + 1) → Kˣ} {σ : Fin (r + 1)} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K} (hτ : IsBasis S u σ τ ψ)
include hτ

theorem zeta_inv (κ : X.KroneckerData (Cyc R q)) {la : (Af K)ˣ → Cyc R q} (cl : IsClassFn S la) {ω} (h : IsInv (R := R) X S (τ σ) ω) :
    ∃ y, Fix.map (X.zeta S (kernel κ 1 1) la _) ω = Cyc.aug R q (zetaOne κ S la) • ω + d y := by
  obtain ⟨_⟩ := RankOneCoordinates.nonempty_algebra ch
  obtain rfl := hτ.card
  exact RankOneCoordinates.zeta_inv X lev hτ κ cl h

theorem isInv_zeta (κ : X.KroneckerData (Cyc R q)) {la : (Af K)ˣ → Cyc R q} (po : IsPolar p S la) {ω} (m : ω ∈ DifferentialGrading.X (rk S)) (cy : d ω = 0) :
    IsInv (R := R) X S (τ σ) (Fix.map (X.zeta S (kernel κ 1 1) la _) ω) := by
  obtain ⟨_⟩ := RankOneCoordinates.nonempty_algebra ch
  obtain rfl := hτ.card
  exact RankOneCoordinates.isInv_zeta X lev hτ κ po m cy

theorem zeta_polar (κ : X.KroneckerData R) (po : IsPolar p S la) {cap : CyclicPatchedModules.Cap r → Module.End R (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch}
    (hc : ∀ i, IsCap X S 1 (τ (i.getD σ)) (if i = none then 2 else 1) (cap i)) :
    ∃ (e : List (CyclicPatchedModules.Cap r) → (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch) (F : Module.End R _), (∀ η, e η ∈ DifferentialGrading.X (CyclicPatchedModules.deg η) ∧ d (e η) = 0) ∧
      Htpy R 0 (X.zeta S (kernel κ 1 1) la (X.one S 1)) F ∧
      ∀ (b : ℕ), ∀ i ≤ (b : ℤ), ∀ x ∈ DifferentialGrading.X i, F x = ∑ η ∈ CyclicPatchedModules.words r b, mass R X S ((η.map cap).prod x) • e η := by
  obtain ⟨_⟩ := RankOneCoordinates.nonempty_algebra ch
  obtain rfl := hτ.card
  obtain ⟨e, F, a, h, k⟩ := RankOneCoordinates.zeta_polar X lev hτ hc κ po
  have l (η : List (CyclicPatchedModules.Cap (rk S))) : η.length ≤ CyclicPatchedModules.deg η := by
    induction η with
    | nil => rfl
    | cons a η ih => rw [CyclicPatchedModules.deg, List.map_cons, List.sum_cons, ← CyclicPatchedModules.deg, CyclicPatchedModules.capDeg, List.length_cons]; split_ifs <;> omega
  exact ⟨e, F, a, h, fun b i hi => k _ i fun η e => (Set.Finite.mem_toFinset _).2 (show η.length ≤ b by have := l η; omega)⟩

theorem expand (H : Hyp n R X S) (ok : H.Ok 1) {cap : Fin (r + 1) → Module.End (Cyc R q) (X.one S (univ R (τ σ))).Ch}
    (hc : ∀ a, IsCap X S _ (τ a) 1 (cap a)) {e : ℤ} {B : ℕ} (ex : ∀ m ≥ e - r + B, ExactAt H.low.Ch m)
    {P : Type} [AddCommGroup P] [DifferentialGrading P] [Module R P] [Module.Projective R P] (hP : IsDifferentialGraded R P)
    {f : P →ₗ[R] Fix R q ((H.ext q).low.Ch ⊗[Cyc R q] (X.one S (univ R (τ σ))).Ch)} (hf : IsHom e f) :
    ∃ (J : Type) (_ : Fintype J) (k : J → ℕ) (η : J → List (Fin (r + 1))) (ω : J → Fix R q (X.one S (univ R (τ σ))).Ch) (g : J → P →ₗ[R] H.low.Ch),
      (∀ j, k j < B ∧ (η j).length ≤ r ∧ ω j ∈ DifferentialGrading.X (rk S) ∧ d (ω j) = 0 ∧ IsHom (e - r + (η j).length + k j) (g j)) ∧
      Htpy R e f fun x => ∑ j, Fix.act (k j) (H.times (τ σ) (Fix.map ((η j).map cap).prod (ω j)) (g j x)) := by
  obtain ⟨_⟩ := RankOneCoordinates.nonempty_algebra ch
  obtain rfl := hτ.card
  have rt := RankOneCoordinates.retr hτ
  have := neZero rt
  have := finite_pic X S
  have ok := RankOneCoordinates.ok_univ_of_isLocallyConstant R lev rt.smooth
  have : Module.Projective R (X.one S (univ R (τ σ))).Ch := by
    obtain ⟨s, hs⟩ := (projective X ok).out
    exact .of_split (s.restrictScalars R) ((Finsupp.linearCombination (Cyc R q) id).restrictScalars R) (LinearMap.ext hs)
  have C : Caps (fun η => RankOneCoordinates.eval R X S (Wang.cl RankOneCoordinates.fr (RankOneCoordinates.chars hτ) η) ∘ₗ RankOneCoordinates.red R X S (τ σ)) fun a => cap (σ.succAbove a) :=
    ⟨fun a => RankOneCoordinates.isHom_cap X ok (RankOneCoordinates.isCyc _ rt) (hτ.smooth _) (hc _), fun _ => map_zero _, fun a =>
      RankOneCoordinates.cl_cap X lev ok (RankOneCoordinates.isCyc _ rt) (Cyc.aug R q).toRingHom RankOneCoordinates.aug_univ (hτ.smooth (σ.succAbove a)) (RankOneCoordinates.reductionModP₂ hτ) (fun _ => rfl) (hc _)⟩
  have two := (Ring.two_ne_zero (R := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact X.odd)).isUnit.map (algebraMap _ R)
  obtain ⟨J, _, ξ, x, φ, h, sp⟩ := (RankOneCoordinates.coords R X lev rt (RankOneCoordinates.dual lev hτ)).split C (by rwa [map_ofNat] at two) (List.nodup_finRange _)
  simp only [List.length_finRange] at h
  choose l mx cx φd φ0 φs using h
  choose ω m c ω0 using fun j => RankOneCoordinates.exists_fix X lev rt (mx j) (cx j)
  obtain ⟨Φ, G, hΦ, Gd, Gs, sp⟩ := split_tensor H (RankOneCoordinates.isDifferentialGraded_one X (χ := univ R (τ σ)))
    (fun j a x => (φs j _ (Cyc.aug R q a • x) (by simp [RankOneCoordinates.red_smul])).trans ((φ j).map_smul _ _)) φd φ0 sp
  have w (j) : ⇑(((ξ j).map σ.succAbove).map cap).prod = ((ξ j).foldr (fun a => cap (σ.succAbove a)) ·) := funext fun _ => by rw [RankOneCoordinates.word_eq, List.foldr_map]
  have hw (j) := Fix.isHom_map (F := (((ξ j).map σ.succAbove).map cap).prod) (e := -(ξ j).length) (by rw [w]; exact C.isHom _)
  obtain ⟨g, hg, eq⟩ := Fix.expand ((isDifferentialGraded_low_chains _).tensor (RankOneCoordinates.isDifferentialGraded_one X)) (RankOneCoordinates.isCyc R rt) (isDifferentialGraded_low_chains H) hP (n := fun j => rk S - (ξ j).length)
    (i := fun j => (linear_times H (Fix.map (((ξ j).map σ.succAbove).map cap).prod (ω j))).mk')
    (fun j => isHom_times H ((hw j).deg (m j)) (by rw [(hw j).comm, c, map_zero])) hΦ Gd Gs (fun y => by
      rw [← sp]; refine congrArg (y - ·) (Finset.sum_congr rfl fun j _ => (times_zero H _).trans (congrArg _ ?_))
      rw [← ω0]; exact congrFun (w j) _) (B := B) (fun j m h => ex m (by beta_reduce at h; omega)) hf
  refine ⟨Fin B × J, inferInstance, (·.1), fun j => (ξ j.2).map σ.succAbove, (ω ·.2), fun j => g j.1 j.2,
    fun j => ⟨j.1.2, by simpa using l _, m _, c _, (hg _ _).cast (by simp only [List.length_map]; ring)⟩, eq.trans (.of_eq fun x => ?_)⟩
  rw [Fintype.sum_prod_type, Finset.sum_range]; rfl

end ArtinAllFields.Zeta.RankOneChains
