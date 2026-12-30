import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.StrictCohomology
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Presentations
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisForms.Defs
namespace ArtinSoluble.L.Rep.Patch
open Matrix IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A R k ν κ : Type} [CommRing A] [IsNoetherianRing A] [CommRing R] [IsLocalRing R]
  [IsNoetherianRing R] [Field k] [Algebra A R] [Algebra R k] [Algebra A k] [IsScalarTower A R k] [IsLocalHom (algebraMap R k)]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ] {W : MatRep K.toSubgroup ν R} {T Z Z₁ : Set (Place p)}
  {E : Type} [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower A R E] {c : κ → Chain K R ν} {τ : K.toSubgroup} {z₀ : Place p}

theorem sum_smul_mvec_eq_sum_vecMul_smul {n : Type} [Fintype n] (c : Chain K R ν) (U : K.toSubgroup → Matrix ν n R) (x : n → E) :
    (c.sum fun g a => ∑ i, a i • mvec (U g) x i) = ∑ j, (c.sum fun g a => a ᵥ* U g) j • x j := by
  simp only [Finsupp.sum, Finset.sum_apply, Finset.sum_smul, mvec, vecMul, dotProduct, Finset.smul_sum, mul_smul]
  rw [eq_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable (hz₁ : z₀ ∈ Z₁) (hreg : ∀ z ∈ Z₁, ∃ g : K.toSubgroup, g • z = z ∧ IsUnit (W g - 1))
  (hτ : ∃ S, (W τ - 1) * S * (W τ - 1) = W τ - 1)
  (hsel : ∀ h ∈ (W.base k).selmerCocyclesTrivialOn A T Z₁, (∃ x, h τ = W.base k τ *ᵥ x - x) →
    (∀ i, ((c i).sum fun g a => ∑ j, a j • h g j) = 0) → ∃ x, ∀ g, h g = W.base k g *ᵥ x - x)
include hz₁ hreg hτ hsel

theorem cocycle_eq_zero [Module.Finite R E] {h} (hh : IsContCocycle A (W.tensor E) (inertiaOff K T) h)
    (ha : ∀ z ∈ Z₁, ∃ a, ∀ g : K.toSubgroup, g • z = z → h g = mvec (W g - 1) a) (ha₀ : ∀ g : K.toSubgroup, g • z₀ = z₀ → h g = 0)
    (haτ : ∃ a, h τ = mvec (W τ - 1) a) (hc : ∀ i, ((c i).sum fun g a => ∑ j, a j • h g j) = 0) (g) : h g = 0 := by
  let N : Submodule R E := Submodule.span R (⋃ i, Set.range fun g => h g i)
  let m : K.toSubgroup → ν → N := fun g i => ⟨h g i, Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, g, rfl⟩)⟩
  suffices Subsingleton N from funext fun i => congrArg Subtype.val (Subsingleton.elim (m g i) 0)
  by_contra! hN
  obtain ⟨l, hl⟩ := ArtinSoluble.R.Nine.exists_linear_ne_zero R k N
  let f : K.toSubgroup → ν → k := fun g i => l (m g i)
  let π := (algebraMap R k).mapMatrix (m := ν)
  have tr : ∀ (S S' : Matrix ν ν R) g g' g'', h g = mvec S (h g') + mvec S' (h g'') →
      f g = π S *ᵥ f g' + π S' *ᵥ f g'' := fun S S' g g' g'' e => by
    ext i
    have : m g i = ∑ j, S i j • m g' j + ∑ j, S' i j • m g'' j := Subtype.ext (by simpa [m, mvec] using congrFun e i)
    simp only [f, this, map_add, map_sum, map_smul]
    simp [π, mulVec, dotProduct, Algebra.smul_def]
  have tr' : ∀ (S : Matrix ν ν R) g g', h g = mvec (W g - 1) (mvec S (h g')) →
      f g = W.base k g *ᵥ (π S *ᵥ f g') - π S *ᵥ f g' := fun S g g' e => by
    rw [tr ((W g - 1) * S) 0 g g' g' (by rw [matVec_mul, ← e]; ext; simp [mvec]), map_zero, zero_mulVec, add_zero,
      map_mul, ← mulVec_mulVec, map_sub, map_one, sub_mulVec, one_mulVec]
    rfl
  have tr0 : ∀ g, h g = 0 → f g = 0 := fun g e => funext fun i => by
    simp only [f, show m g i = 0 from Subtype.ext (congrFun e i), map_zero, Pi.zero_apply]
  obtain ⟨x, hx⟩ := hsel f
    ⟨⟨fun g g' => by rw [tr 1 (W g) (g * g') g g' (by rw [matVec_one, hh.mul]; rfl), map_one, one_mulVec]; rfl,
      IsCont.pi fun i => IsCont.map (h := fun g => m g i)
        (IsCont.of_injective (N.subtype.restrictScalars A) Subtype.val_injective (hh.cont.apply i)) (l.restrictScalars A),
      fun g hg => tr0 g (hh.unr g hg)⟩, fun z hz => by
      obtain ⟨g', hg', hu⟩ := hreg z hz
      obtain ⟨S, hS⟩ := hu.exists_left_inv
      obtain ⟨a, ha⟩ := ha z hz
      exact ⟨_, fun g hg => tr' S g g' (by rw [ha g hg, ha g' hg', ← matVec_mul S, hS, matVec_one])⟩⟩
    (by
      obtain ⟨S, hS⟩ := hτ
      obtain ⟨a, ha⟩ := haτ
      exact ⟨_, tr' S τ τ (by rw [ha, ← matVec_mul, ← matVec_mul, hS])⟩)
    (fun i => by
      have : ((c i).sum fun g a => ∑ j, a j • m g j) = 0 := Subtype.ext (by simpa [Finsupp.sum, m] using hc i)
      simpa [Finsupp.sum, f] using congrArg l this)
  have hx0 : x = 0 := by
    obtain ⟨g, hg, hu⟩ := hreg z₀ hz₁
    refine mulVec_injective_iff_isUnit.mpr (hu.map π) ?_
    rw [mulVec_zero, ← tr0 g (ha₀ g hg), hx, map_sub, map_one, sub_mulVec, one_mulVec]
    rfl
  refine hl (LinearMap.ext_on Submodule.span_span_coe_preimage ?_)
  rintro ⟨y, hy⟩ hy'
  obtain ⟨i, g, rfl⟩ : ∃ i g, h g i = y := Set.mem_iUnion.mp hy'
  simpa [hx0, f, m] using congrFun (hx g) i

variable (hZ : ∀ g : K.toSubgroup, ∀ z ∈ Z, g • z ∈ Z) (h₁ : Z₁ ⊆ Z) {w : Place p} (hw : w ∈ Z) (hτw : τ • w = w)
  (hcov : ∀ z ∈ Z, z ∈ Z₁ ∨ ∃ g : K.toSubgroup, g • w = z) (hc : ∀ i, ((c i).sum fun g a => a ᵥ* (W g - 1)) = 0)
  {N : Matrix ν ν R} (hN : N ∈ Ideal.span {m | ∃ g : K.toSubgroup, g • w = w ∧ W g - 1 = m})
include hZ h₁ hw hτw hcov hc hN

theorem det_mem [Module.Finite R E] {b} (hb : IsSymbol A (W.tensor E) (inertiaOff K T) Z b)
    (hspan : Submodule.span R {m | ∃ t i, b t i = m} = ⊤) {o} (ho : o ∈ Z)
    (hbc : ∀ i, ((c i).sum fun g a => ∑ j, a j • b (o, g • o) j) = 0) : N.det ∈ fitt R E := by
  have hz₀ := h₁ hz₁
  have ha : ∀ z ∈ Z, ∀ g : K.toSubgroup, b (z₀, g • z₀) = mvec (W g) (b (z, z₀)) - b (g • z, z₀) := fun z hz => hb.cocycle_eq hZ hz₀ hz
  have ha' : ∀ z ∈ Z, ∀ g : K.toSubgroup, g • z = z → b (z₀, g • z₀) = mvec (W g - 1) (b (z, z₀)) := fun z hz g hg => by
    rw [ha z hz, hg, ArtinSoluble.R.Nine.mulVec_sub_one_module]
  have m0 : ∀ S : Matrix ν ν R, mvec S (0 : ν → E) = 0 := fun S => (matVecLin E S).map_zero
  have h0 : ∀ g : K.toSubgroup, b (z₀, g • z₀) = 0 := cocycle_eq_zero hz₁ hreg hτ hsel (hb.cocycle hZ hz₀) (fun z hz => ⟨_, ha' z (h₁ hz)⟩)
    (fun g hg => by rw [hg, hb.self]) ⟨_, ha' w hw τ hτw⟩ fun i => by
      have e : ∀ g : K.toSubgroup, b (z₀, g • z₀) = b (o, g • o) + mvec (W g - 1) (b (o, z₀)) := fun g => by
        rw [ha o ho, ArtinSoluble.R.Nine.mulVec_sub_one_module, hb.eq_sub hz₀ ho (hZ g o ho)]; abel
      simp only [e, Pi.add_apply, smul_add, Finset.sum_add_distrib, Finsupp.sum_add, hbc, sum_smul_mvec_eq_sum_vecMul_smul, hc]
      simp
  refine det_mem_fitt (x := b (w, z₀)) ?_ _ fun j => ?_
  · rw [eq_top_iff, ← hspan, Submodule.span_le]
    have key : ∀ z ∈ Z, ∀ j, b (z, z₀) j ∈ Submodule.span R (Set.range (b (w, z₀))) := by
      intro z hz j
      rcases hcov z hz with hz' | ⟨g, rfl⟩
      · obtain ⟨g, hg, hu⟩ := hreg z hz'
        obtain ⟨S, hS⟩ := hu.exists_left_inv
        rw [← matVec_one (R := R) (b (z, z₀)), ← hS, matVec_mul, ← ha' z hz g hg, h0, m0]; exact zero_mem _
      · rw [← sub_eq_zero.mp ((ha _ hw g).symm.trans (h0 g))]
        exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    rintro _ ⟨⟨z, z'⟩, j, rfl⟩
    by_cases hz : z ∈ Z ∧ z' ∈ Z
    · rw [hb.eq_sub hz₀ hz.1 hz.2]
      exact sub_mem (key z hz.1 j) (key z' hz.2 j)
    · rw [hb.zero z z' hz]; exact zero_mem _
  · have : mvec N (b (w, z₀)) = 0 := by
      refine Submodule.span_induction (p := fun m _ => mvec m (b (w, z₀)) = 0) ?_ ?_ ?_ ?_ hN
      · rintro _ ⟨g, hg, rfl⟩; rw [← ha' _ hw g hg, h0]
      · ext; simp [mvec]
      · intro x y _ _ hx hy
        ext j
        simpa [mvec, add_smul, Finset.sum_add_distrib] using congrFun (congrArg₂ (· + ·) hx hy) j
      · intro S x _ hx; rw [smul_eq_mul, matVec_mul, hx, m0]
    exact congrFun this j

theorem det_dvd (M : GModel A W T Z κ) : M.det c ∣ N.det := by
  rw [← Ideal.mem_span_singleton, GModel.det, ← RowCoker.fitt_eq]
  set C := fromRows M.B (.of fun k => (c k).sum fun g a => a ᵥ* M.u (M.z, g • M.z))
  have le : Submodule.span R (Set.range M.B.row) ≤ .span R (.range C.row) := Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)
  refine det_mem hz₁ hreg hτ hsel hZ h₁ hw hτw hcov hc hN (b := fun t => mvec (M.u t) (RowCoker.gen C))
    ((M.presents (RowCoker C)).mapsTo (funext fun i => congrFun (RowCoker.rel C) (.inl i))) ?_ M.mem
    fun i => (sum_smul_mvec_eq_sum_vecMul_smul _ _ _).trans (congrFun (RowCoker.rel C) (.inr i))
  rw [eq_top_iff, ← LinearMap.range_eq_top.2 (Submodule.factor_surjective le), LinearMap.range_eq_map, ← M.presents.span_univ,
    Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨t, i, rfl⟩, rfl⟩
  exact ⟨t, i, RowCoker.matVec_gen ..⟩

end ArtinSoluble.L.Rep.Patch
