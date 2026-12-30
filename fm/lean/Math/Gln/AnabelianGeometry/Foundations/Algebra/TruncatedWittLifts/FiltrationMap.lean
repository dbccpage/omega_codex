import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.BaseChange
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.PowerBasis

noncomputable section

namespace PadicSections
namespace G
namespace RedFiltD

open Polynomial StableImageTrace RedFiltB RedFiltC

variable {R R' : Type} [CommRing R] [CommRing R'] [DecidableEq R']

def FmG (R : Type) [CommRing R] (Y : Finset R) (F : (A0 R Y)[X]) (d m : ℕ) :
    Submodule R (AdjoinRoot F) :=
  Submodule.span R (Set.image2 (fun c (l : ℕ) => AdjoinRoot.of F c * AdjoinRoot.root F ^ l)
    (PoleOrderFiltrationStep R Y m : Set (A0 R Y)) (Set.Iio d))

omit [DecidableEq R'] in
theorem alg_eq (Y : Finset R) (F : (A0 R Y)[X]) (c : R) :
    algebraMap R (AdjoinRoot F) c = AdjoinRoot.of F (algebraMap R[X] (A0 R Y) (C c)) := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
    IsScalarTower.algebraMap_apply R R[X] (A0 R Y), Polynomial.algebraMap_eq]

omit [DecidableEq R'] in
theorem exists_eq_sum_mul_root_pow_of_mem_filtration (Y : Finset R) (F : (A0 R Y)[X]) (d m : ℕ) (a : AdjoinRoot F)
    (ha : a ∈ FmG R Y F d m) :
    ∃ c : ℕ → A0 R Y, (∀ l, c l ∈ PoleOrderFiltrationStep R Y m) ∧
      a = ∑ l ∈ Finset.range d, AdjoinRoot.of F (c l) * AdjoinRoot.root F ^ l := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, l, hl, rfl⟩ := hx
    refine ⟨fun j => if j = l then c else 0,
      fun j => by dsimp only; split_ifs; exacts [hc, Submodule.zero_mem _], ?_⟩
    have hl' : l ∈ Finset.range d := Finset.mem_range.mpr hl
    rw [Finset.sum_eq_single l (fun j _ hj => by dsimp only; rw [if_neg hj, map_zero, zero_mul])
      (fun h => absurd hl' h)]
    dsimp only
    rw [if_pos rfl]
  | zero => exact ⟨0, fun _ => Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c1, h1, e1⟩ := hx
    obtain ⟨c2, h2, e2⟩ := hy
    refine ⟨c1 + c2, fun l => Submodule.add_mem _ (h1 l) (h2 l), ?_⟩
    rw [e1, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Pi.add_apply, map_add, add_mul]
  | smul s x _ hx =>
    obtain ⟨c1, h1, e1⟩ := hx
    refine ⟨fun l => s • c1 l, fun l => Submodule.smul_mem _ _ (h1 l), ?_⟩
    rw [e1, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    dsimp only
    rw [Algebra.smul_def, Algebra.smul_def s (c1 l), map_mul, AdjoinRoot.algebraMap_eq',
      RingHom.comp_apply, mul_assoc]

theorem main (φ : R →+* R') (hsurj : Function.Surjective φ) (π : R) (hπ : φ π = 0)
    (hker : ∀ x, φ x = 0 → ∃ y, x = π * y) (Y : Finset R) (Y' : Finset R') (hY : Y.image φ = Y')
    (hinj : Set.InjOn φ Y) (F : (A0 R Y)[X]) (F' : (A0 R' Y')[X]) (d : ℕ) (P : ℕ → R[X])
    (hP : ∀ n, F.coeff n = algebraMap R[X] (A0 R Y) (P n))
    (hP' : ∀ n, F'.coeff n = algebraMap R'[X] (A0 R' Y') ((P n).map φ))
    (hd : P d = 1) (hlarge : ∀ n, d < n → P n = 0)
    (r : AdjoinRoot F →+* AdjoinRoot F')
    (hr1 : ∀ c, r (algebraMap R (AdjoinRoot F) c) = algebraMap R' (AdjoinRoot F') (φ c))
    (hr2 : r (AdjoinRoot.of F (yA R Y)) = AdjoinRoot.of F' (yA R' Y'))
    (hr3 : r (AdjoinRoot.root F) = AdjoinRoot.root F') :
    (∀ a, r a = 0 ↔ ∃ b, a = algebraMap R (AdjoinRoot F) π * b) ∧
    (∀ m, (FmG R Y F d m).toAddSubgroup.map r.toAddMonoidHom = (FmG R' Y' F' d m).toAddSubgroup) ∧
    (∀ m, ∀ a ∈ FmG R Y F d m, r a = 0 →
      ∃ b ∈ FmG R Y F d m, a = algebraMap R (AdjoinRoot F) π * b) := by
  subst hY
  have hF1 : F.coeff d = 1 := by rw [hP, hd, map_one]
  have hF0 : ∀ n, d < n → F.coeff n = 0 := fun n hn => by rw [hP, hlarge n hn, map_zero]
  have hF1' : F'.coeff d = 1 := by rw [hP', hd, Polynomial.map_one, map_one]
  have hF0' : ∀ n, d < n → F'.coeff n = 0 := fun n hn => by
    rw [hP', hlarge n hn, Polynomial.map_zero, map_zero]
  have hof : ∀ c, r (AdjoinRoot.of F c) = AdjoinRoot.of F' (rho φ Y hinj c) := by
    have : r.comp (AdjoinRoot.of F) = (AdjoinRoot.of F').comp (rho φ Y hinj) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (PuncturePolynomial R Y))
      apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply]
        rw [rho_C]
        have h := hr1 c
        rw [alg_eq, alg_eq] at h
        exact h
      · simp only [RingHom.comp_apply]
        rw [show algebraMap R[X] (A0 R Y) X = yA R Y from rfl, rho_y, hr2]
    exact fun c => RingHom.congr_fun this c
  have hsum : ∀ c : ℕ → A0 R Y,
      r (∑ l ∈ Finset.range d, AdjoinRoot.of F (c l) * AdjoinRoot.root F ^ l) =
      ∑ l ∈ Finset.range d, AdjoinRoot.of F' (rho φ Y hinj (c l)) * AdjoinRoot.root F' ^ l := by
    intro c
    rw [map_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [map_mul, map_pow, hof, hr3]
  have hπ' : algebraMap R (AdjoinRoot F) π = AdjoinRoot.of F (algebraMap R[X] (A0 R Y) (C π)) :=
    alg_eq Y F π
  refine ⟨?_, ?_, ?_⟩
  · intro a
    constructor
    · intro ha
      obtain ⟨c, rfl⟩ := expand F d hF1 hF0 a
      rw [hsum] at ha
      have hz := unique F' d hF1' hF0' (fun l => rho φ Y hinj (c l)) ha
      have hex : ∀ l, ∃ c', l < d → c l = algebraMap R[X] (A0 R Y) (C π) * c' := fun l =>
        if hl : l < d then
          (rho_ker φ Y hinj π hker (c l) (hz l hl)).elim (fun c' h => ⟨c', fun _ => h⟩)
        else ⟨0, fun h => absurd h hl⟩
      choose c' hc' using hex
      refine ⟨∑ l ∈ Finset.range d, AdjoinRoot.of F (c' l) * AdjoinRoot.root F ^ l, ?_⟩
      rw [hπ', Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l hl => ?_)
      rw [hc' l (Finset.mem_range.mp hl), map_mul, mul_assoc]
    · rintro ⟨b, rfl⟩
      rw [map_mul, hr1, hπ, map_zero, zero_mul]
  · intro m
    apply le_antisymm
    · rintro _ ⟨a, ha, rfl⟩
      change a ∈ FmG R Y F d m at ha
      show r a ∈ FmG R' (Y.image φ) F' d m
      induction ha using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, hc, l, hl, rfl⟩ := hx
        rw [map_mul, map_pow, hof, hr3]
        exact Submodule.subset_span ⟨rho φ Y hinj c, rho_mem_filtration φ Y hinj m c hc, l, hl, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul s x _ hx =>
        rw [Algebra.smul_def, map_mul, hr1, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ hx
    · intro x hx
      change x ∈ FmG R' (Y.image φ) F' d m at hx
      rw [AddSubgroup.mem_map]
      suffices h : ∃ a ∈ FmG R Y F d m, r a = x by
        obtain ⟨a, ha, e⟩ := h
        exact ⟨a, ha, e⟩
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨z', hz', l, hl, rfl⟩ := hx
        obtain ⟨z, hz, e⟩ := exists_mem_filtration_rho_eq φ hsurj Y hinj m z' hz'
        exact ⟨_, Submodule.subset_span ⟨z, hz, l, hl, rfl⟩, by rw [map_mul, map_pow, hof, hr3, e]⟩
      | zero => exact ⟨0, Submodule.zero_mem _, map_zero r⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact ⟨a + b, Submodule.add_mem _ ha hb, map_add r a b⟩
      | smul s x _ hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨s0, rfl⟩ := hsurj s
        exact ⟨s0 • a, Submodule.smul_mem _ _ ha, by
          rw [Algebra.smul_def, map_mul, hr1, ← Algebra.smul_def]⟩
  · intro m a ha hra
    obtain ⟨c, hcF, rfl⟩ := exists_eq_sum_mul_root_pow_of_mem_filtration Y F d m a ha
    rw [hsum] at hra
    have hz := unique F' d hF1' hF0' (fun l => rho φ Y hinj (c l)) hra
    have hex : ∀ l, ∃ c', c' ∈ PoleOrderFiltrationStep R Y m ∧ (l < d → c l = algebraMap R[X] (A0 R Y) (C π) * c') :=
      fun l =>
        if hl : l < d then
          (exists_eq_C_mul_of_mem_filtration_of_rho_eq_zero φ Y hinj π hker m (c l) (hcF l) (hz l hl)).elim
            (fun c' h => ⟨c', h.1, fun _ => h.2⟩)
        else ⟨0, Submodule.zero_mem _, fun h => absurd h hl⟩
    choose c' hc'F hc' using hex
    refine ⟨∑ l ∈ Finset.range d, AdjoinRoot.of F (c' l) * AdjoinRoot.root F ^ l,
      Submodule.sum_mem _ (fun l hl =>
        Submodule.subset_span ⟨c' l, hc'F l, l, Finset.mem_range.mp hl, rfl⟩), ?_⟩
    rw [hπ', Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [hc' l (Finset.mem_range.mp hl), map_mul, mul_assoc]

end RedFiltD
end G
end PadicSections
