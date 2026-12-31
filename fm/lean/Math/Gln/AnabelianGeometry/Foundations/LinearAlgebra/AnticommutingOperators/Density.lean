import Gln.AnabelianGeometry.Foundations.LinearAlgebra.AnticommutingOperators.Commutant
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers

namespace PadicSections.G.LocalCurveModels

namespace AnticommutingDensity

open Module

variable {F L : Type} [Field F] [AddCommGroup L] [Module F L] [FiniteDimensional F L]

theorem dense (A : Subalgebra F (Module.End F L)) [Nontrivial L]
    (hsim : ∀ N : Submodule F L, (∀ f ∈ A, ∀ x ∈ N, f x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hcom : ∀ η : Module.End F L, (∀ f ∈ A, f * η = η * f) → ∃ c : F, η = c • 1) : A = ⊤ := by
  have hs : ∀ (f : A) (x : L), f • x = f.1 x := fun _ _ => rfl
  have _ : IsSimpleModule A L := by
    rw [isSimpleModule_iff]
    refine { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := fun N' => ?_ }
    rcases hsim (N'.restrictScalars F) (fun f hf x hx => by
        have := N'.smul_mem (⟨f, hf⟩ : A) hx
        exact this) with h | h
    · left; exact (Submodule.restrictScalars_eq_bot_iff F A L).mp h
    · right; exact (Submodule.restrictScalars_eq_top_iff F A L).mp h
  let scal : F → Module.End A L := fun c =>
    { toFun := fun y => c • y
      map_add' := smul_add c
      map_smul' := fun f y => by
        show c • f.1 y = f.1 (c • y)
        exact (f.1.map_smul c y).symm }
  have _ : Module.Finite (Module.End A L) L := by
    classical
    let bs := Module.finBasis F L
    refine ⟨⟨Finset.univ.image bs, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    rw [← bs.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hmem : bs i ∈ Submodule.span (Module.End A L) (↑(Finset.univ.image bs) : Set L) :=
      Submodule.subset_span (by simp)
    have := Submodule.smul_mem _ (scal (bs.repr x i)) hmem
    exact this
  rw [eq_top_iff]
  intro f _
  have hφ : ∀ φ : Module.End A L, ∃ c : F, ∀ x, φ x = c • x := by
    intro φ
    have e : ∀ (c : F) (y : L), c • y = (algebraMap F A c) • y := fun c y => by
      rw [hs]; simp [Algebra.algebraMap_eq_smul_one]
    let φF : Module.End F L :=
      { toFun := φ
        map_add' := φ.map_add
        map_smul' := fun c x => by
          show φ (c • x) = c • φ x
          rw [e, φ.map_smul, ← e] }
    obtain ⟨c, hc⟩ := hcom φF (fun g hg => LinearMap.ext fun x => by
      show g (φ x) = φ (g x)
      exact (φ.map_smul (⟨g, hg⟩ : A) x).symm)
    exact ⟨c, fun x => by
      have := congrArg (fun ψ : Module.End F L => ψ x) hc
      simp only [LinearMap.smul_apply, Module.End.one_apply] at this
      exact this⟩
  let g : L →ₗ[Module.End A L] L :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun φ x => by
        obtain ⟨c, hc⟩ := hφ φ
        show f (φ x) = φ (f x)
        rw [hc, hc, f.map_smul] }
  obtain ⟨r, hr⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := L) g
  have hrf : r.1 = f := LinearMap.ext fun x => by
    have := congrArg (fun ψ : Module.End (Module.End A L) L => ψ x) hr
    exact this
  rw [← hrf]; exact r.2

end AnticommutingDensity

theorem anticommutingDensity_holds : BU := by
  intro F L _ _ _ _ _ T m n hL hanti h0 h1 hcomm hC
  have hnt : Nontrivial L := by
    by_contra hs
    rw [not_nontrivial_iff_subsingleton] at hs
    apply hC; ext x; exact Subsingleton.elim _ _
  have ha : (T 0).1 * (T 0).1 = m • 1 := by rw [← h0, Units.val_pow_eq_pow_val, pow_two]
  have hb : (T 1).1 * (T 1).1 = n • 1 := by rw [← h1, Units.val_pow_eq_pow_val, pow_two]
  have hab : (T 0).1 * (T 1).1 = -((T 1).1 * (T 0).1) := by
    have := congrArg Units.val hanti
    simpa using this
  have hc : ∀ i j : Fin 4, i < 2 → 2 ≤ j → (T i).1 * (T j).1 = (T j).1 * (T i).1 :=
    fun i j hi hj => (Commute.units_val (hcomm i hi j hj)).eq
  have hm : m ≠ 0 := by
    intro hm0
    have e : ((T 0) ^ 2).1 = 0 := by rw [h0, hm0, zero_smul]
    have hu := ((T 0) ^ 2).isUnit
    rw [e] at hu
    exact zero_ne_one (isUnit_zero_iff.mp hu)
  have hn : n ≠ 0 := by
    intro hn0
    have e : ((T 1) ^ 2).1 = 0 := by rw [h1, hn0, zero_smul]
    have hu := ((T 1) ^ 2).isUnit
    rw [e] at hu
    exact zero_ne_one (isUnit_zero_iff.mp hu)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hua := hc 0 2 (by decide) (by decide)
  have hub := hc 1 2 (by decide) (by decide)
  have hva := hc 0 3 (by decide) (by decide)
  have hvb := hc 1 3 (by decide) (by decide)
  obtain ⟨h4, hsim⟩ := AnticommutingSimpleDimensionFour.four_simple h2 (T 0).1 (T 1).1 (T 2) (T 3) m n hm hn ha hb hab
    hua hub hva hvb hL hC
  refine ⟨h4, ?_⟩
  have mem : ∀ i, (T i).1 ∈ Algebra.adjoin F (Set.range fun i => (T i).1) :=
    fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  apply AnticommutingDensity.dense
  · intro N hN
    exact hsim N (hN _ (mem 0)) (hN _ (mem 1)) (hN _ (mem 2)) (hN _ (mem 3))
  · intro η hη
    exact AnticommutingCommutant.commutant (T 0).1 (T 1).1 (T 2) (T 3) m n hm hn ha hb hab hua hub hva hvb h4 hsim
      hC η (hη _ (mem 0)) (hη _ (mem 1)) (hη _ (mem 2)) (hη _ (mem 3))

end PadicSections.G.LocalCurveModels
