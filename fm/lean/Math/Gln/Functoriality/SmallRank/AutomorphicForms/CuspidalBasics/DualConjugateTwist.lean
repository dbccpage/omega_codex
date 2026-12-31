import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.LFunctions.Unfolding.ContragredientInvolution
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Main
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem adelicOuterInvolution_involutive (g : GA K (Fin n)) : adelicOuterInvolution (adelicOuterInvolution g) = g := by simp [adelicOuterInvolution]
theorem adelicOuterInvolution_mul (a b : GA K (Fin n)) : adelicOuterInvolution (a * b) = adelicOuterInvolution a * adelicOuterInvolution b :=
  Prod.ext (Prod.ext (funext fun _ => SymplecticTransfer.starGL_mul _ _) (funext fun _ => SymplecticTransfer.starGL_mul _ _)) (SymplecticTransfer.starGL_mul _ _)
theorem continuous_adelicOuterInvolution : Continuous (adelicOuterInvolution : GA K (Fin n) → _) :=
  ((continuous_pi fun w => SymplecticTransfer.starGL_cont.comp ((continuous_apply w).comp continuous_fst.fst)).prodMk
    (continuous_pi fun w => SymplecticTransfer.starGL_cont.comp ((continuous_apply w).comp continuous_fst.snd))).prodMk
    (SymplecticTransfer.starGL_cont.comp continuous_snd)
def adelicOuterInvolutionEquiv : GA K (Fin n) ≃ₜ* GA K (Fin n) where
  toFun := adelicOuterInvolution
  invFun := adelicOuterInvolution
  left_inv := adelicOuterInvolution_involutive
  right_inv := adelicOuterInvolution_involutive
  map_mul' := adelicOuterInvolution_mul
  continuous_toFun := continuous_adelicOuterInvolution
  continuous_invFun := continuous_adelicOuterInvolution
theorem det_star {A : Type} [CommRing A] (g : GL (Fin n) A) :
    GeneralLinearGroup.det (SymplecticTransfer.starGL g) = (GeneralLinearGroup.det g)⁻¹ := by
  rw [← map_inv]; exact Units.ext (SymplecticTransfer.starGL_det g)
theorem adelicDet_adelicOuterInvolution (g : GA K (Fin n)) : adelicDet (adelicOuterInvolution g) = (adelicDet g)⁻¹ :=
  Prod.ext (Prod.ext (funext fun _ => det_star _) (funext fun _ => det_star _)) (det_star _)
theorem star_scalar {A : Type} [CommRing A] (z : Aˣ) :
    SymplecticTransfer.starGL (GeneralLinearGroup.scalar (Fin n) z) = GeneralLinearGroup.scalar (Fin n) z⁻¹ := Units.ext (by
  ext i j
  rw [SymplecticTransfer.starGL_val, ← map_inv]
  simp [GeneralLinearGroup.scalar, diagonal_apply, eq_comm])
theorem adelicOuterInvolution_adelicScalar (z : IdeleGroup₃ K) : adelicOuterInvolution (scA z : GA K (Fin n)) = scA z⁻¹ :=
  Prod.ext (Prod.ext (funext fun _ => star_scalar _) (funext fun _ => star_scalar _)) (star_scalar _)
theorem adelicOuterInvolution_rational (γ : GL (Fin n) K) : adelicOuterInvolution (rationalToAdelicGL₄ K _ γ) = rationalToAdelicGL₄ K _ (SymplecticTransfer.starGL γ) :=
  Prod.ext (Prod.ext (funext fun w => (SymplecticTransfer.map_starGL (reE w) γ).symm)
    (funext fun w => (SymplecticTransfer.map_starGL (coE w) γ).symm)) (SymplecticTransfer.map_starGL (algebraMap K (FiniteAdeles₄ K)) γ).symm
theorem adelicOuterInvolution_mem_unipotentRadical_iff (c : Fin n) (hc : ∃ b, c < b) : ∃ c' : Fin n, (∃ b, c' < b) ∧ ∀ u : GA K (Fin n),
    (u ∈ (adelicUnipotentRadical K _ fun a => if a ≤ c then 1 else 0) ↔ adelicOuterInvolution u ∈ adelicUnipotentRadical K _ fun a => if a ≤ c' then 1 else 0) ∧
    (u ∈ (adelicUnipotentRadical K _ fun a => if a ≤ c' then 1 else 0) ↔ adelicOuterInvolution u ∈ adelicUnipotentRadical K _ fun a => if a ≤ c then 1 else 0) := by
  obtain ⟨b, hb⟩ := hc
  have hb' : (c : ℕ) < b := hb
  have := b.2
  let c' : Fin n := ⟨n - 2 - c, by omega⟩
  have k : ∀ c c' : Fin n, (c : ℕ) + c' + 2 = n → ∀ u : GA K (Fin n),
      u ∈ adelicUnipotentRadical K _ (fun a => if a ≤ c then 1 else 0) →
      adelicOuterInvolution u ∈ adelicUnipotentRadical K _ (fun a => if a ≤ c' then 1 else 0) := fun c c' e u hu => by
    have h : ∀ i j : Fin n, (if i ≤ c' then 1 else 0 : ℤ) ≤ (if j ≤ c' then 1 else 0) →
        (if j.rev ≤ c then 1 else 0 : ℤ) ≤ (if i.rev ≤ c then 1 else 0) := fun i j => by
      have := i.2; have := j.2
      simp only [Fin.le_def, Fin.val_rev]
      split_ifs <;> omega
    obtain ⟨h1, h2, h3⟩ := mem_adelicUnipotentRadical.1 hu
    exact mem_adelicUnipotentRadical.2 ⟨fun w => SymplecticTransfer.E6.rad_star h (h1 w), fun w => SymplecticTransfer.E6.rad_star h (h2 w), SymplecticTransfer.E6.rad_star h h3⟩
  have e1 := k c c' (by simp only [c']; omega)
  have e2 := k c' c (by simp only [c']; omega)
  exact ⟨c', ⟨⟨n - 1, by omega⟩, by simp only [Fin.lt_def, c']; omega⟩, fun u =>
    ⟨⟨e1 u, fun h => adelicOuterInvolution_involutive u ▸ e2 _ h⟩, e2 u, fun h => adelicOuterInvolution_involutive u ▸ e1 _ h⟩⟩
theorem isCusp_star {V : Submodule ℂ (GA K (Fin n) → ℂ)} (h : IsCusp V) :
    IsCusp (V.map (LinearMap.funLeft ℂ ℂ adelicOuterInvolution)) := by
  have r : ∀ g : GA K (Fin n), g ∈ (rationalToAdelicGL₄ K _).range → adelicOuterInvolution g ∈ (rationalToAdelicGL₄ K _).range := by
    rintro _ ⟨γ, rfl⟩; exact ⟨_, (adelicOuterInvolution_rational γ).symm⟩
  refine isCusp_iso adelicOuterInvolutionEquiv (fun g => ?_) (fun g => ⟨r g, fun h => adelicOuterInvolution_involutive g ▸ r _ h⟩)
    (fun c hc => (adelicOuterInvolution_mem_unipotentRadical_iff c hc).imp fun _ h => ⟨h.1, fun u => (h.2 u).1⟩)
    (fun c hc => (adelicOuterInvolution_mem_unipotentRadical_iff c hc).imp fun _ h => ⟨h.1, fun u => (h.2 u).2⟩) (-1) (fun t => ?_) h
  · change _ ↔ adelicOuterInvolution g ∈ _
    rw [mem_normOneSubgroup, mem_normOneSubgroup, adelicDet_adelicOuterInvolution, ideleNorm_inv, inv_eq_one]
  · change adelicOuterInvolution _ = _
    rw [adelicOuterInvolution_adelicScalar, neg_one_mul, aI_neg_eq_inv]
theorem Cusp.orElse_val {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (π : Cusp K ι) {V}
    (h : IsCusp V) : (π.orElse V).1 = V := congrArg Subtype.val (dif_pos h : π.orElse V = ⟨V, h⟩)
theorem Cusp.dual_val (π : Cusp K (Fin n)) : π.dual.1 = π.1.map (LinearMap.funLeft ℂ ℂ adelicOuterInvolution) :=
  π.orElse_val (isCusp_star π.2)
theorem Cusp.dual_dual (π : Cusp K (Fin n)) : π.dual.dual = π := Subtype.ext (by
  rw [dual_val, dual_val, ← Submodule.map_comp, ← LinearMap.funLeft_comp,
    show adelicOuterInvolution ∘ adelicOuterInvolution = id from funext adelicOuterInvolution_involutive]
  exact Submodule.map_id _)
theorem Cusp.cen_dual (π : Cusp K (Fin n)) {s} (h : Cen π.1 s) : Cen π.dual.1 (-s) := by
  rw [dual_val]
  rintro _ ⟨φ, hφ, rfl⟩ t g
  simp only [LinearMap.funLeft_apply, adelicOuterInvolution_mul, adelicOuterInvolution_adelicScalar, ← aI_neg_eq_inv, h φ hφ]
  simp
section gen
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
theorem conjSubmodule_eq {X : Type} [Group X] [TopologicalSpace X] [MeasurableSpace X] (V : Submodule ℂ (X → ℂ)) :
    T.conjFunctionSubmodule V = SymplecticTransfer.AbstractUnfolding.cj V := by
  rw [T.conjFunctionSubmodule, ← (SymplecticTransfer.AbstractUnfolding.cj V).span_eq]
  congr 1
  ext φ
  exact ⟨by rintro ⟨ψ, h, rfl⟩; simpa [SymplecticTransfer.AbstractUnfolding.mem_conjSubmodule₃] using h, fun h => ⟨_, h, star_star φ⟩⟩
theorem mem_conjSubmodule {X : Type} {V : Submodule ℂ (X → ℂ)} {φ} : φ ∈ T.conjFunctionSubmodule V ↔ star φ ∈ V := by
  refine ⟨fun h => Submodule.span_induction ?_ (by simp) (fun a b _ _ h h' => ?_) (fun c a _ h => ?_) h,
    fun h => Submodule.subset_span ⟨_, h, star_star φ⟩⟩
  · rintro _ ⟨ψ, h, rfl⟩; simpa using h
  · rw [star_add]; exact V.add_mem h h'
  · rw [star_smul]; exact V.smul_mem _ h
theorem cen_bar {V : Submodule ℂ (GA K ι → ℂ)} {s} (h : Cen V s) : Cen (T.conjFunctionSubmodule V) (star s) := fun φ hφ t g => by
  have := congrArg star (h _ (mem_conjSubmodule.1 hφ) t g)
  simpa [← Complex.exp_conj] using this
theorem isCusp_bar {V : Submodule ℂ (GA K ι → ℂ)} (h : IsCusp V) : IsCusp (T.conjFunctionSubmodule V) := by
  obtain ⟨⟨s, hs⟩, μ, D, hμ, hD, h⟩ := h
  refine ⟨⟨_, cen_bar hs⟩, μ, D, hμ, hD, ?_⟩
  convert SymplecticTransfer.AbstractUnfolding.cuspRep_cj h using 1
  ext φ
  rw [SymplecticTransfer.AbstractUnfolding.mem_conjSubmodule₃]
  constructor
  · rintro ⟨ψ, h, rfl⟩; exact ⟨_, mem_conjSubmodule.1 h, rfl⟩
  · rintro ⟨ψ, h, e⟩
    exact ⟨star ψ, mem_conjSubmodule.2 (by simpa using h), by rw [← star_star φ, ← e]; rfl⟩
variable (π : Cusp K ι)
theorem Cusp.isCusp_tw (χ : Hecke K) : IsCusp (π.1.map (mulFn fun g => χ.χ (adelicDet g))) := by
  obtain ⟨s, hs⟩ := π.2.1
  obtain ⟨s', h⟩ := χ.exp
  exact (isCusp_mul (fun x => χ.χ x) (Units.continuous_val.comp χ.cont) (by simp) (fun _ => χ.unit)
    (fun a => by simp [χ.triv]) h hs π.2).1
theorem Cusp.tw_val (χ : Hecke K) : (π.tw χ).1 = π.1.map (mulFn fun g => χ.χ (adelicDet g)) :=
  π.orElse_val (π.isCusp_tw χ)
theorem Cusp.twAbs_eq (z : ℂ) : π.twAbs z = π.tw (Hecke.abs K z) := rfl
theorem Cusp.twAbs_val (z : ℂ) : (π.twAbs z).1 = π.1.map (mulFn fun g => (abI (adelicDet g) : ℂ) ^ z) :=
  π.tw_val (Hecke.abs K z)
theorem Cusp.cen_tw (χ : Hecke K) {s s' : ℂ} (hs : Cen π.1 s)
    (h : ∀ t : ℝ, (χ.χ (aI t) : ℂ) = Complex.exp (s' * t)) : Cen (π.tw χ).1 (s + Fintype.card ι * s') := by
  rw [tw_val]
  exact (isCusp_mul (fun x => χ.χ x) (Units.continuous_val.comp χ.cont) (by simp) (fun _ => χ.unit)
    (fun a => by simp [χ.triv]) h hs π.2).2
theorem Cusp.cen_twAbs (z : ℂ) {s : ℂ} (hs : Cen π.1 s) :
    Cen (π.twAbs z).1 (s + Fintype.card ι * (z * dK K)) := π.cen_tw (Hecke.abs K z) hs (abI_aI_cpow_eq_exp z)
theorem Cusp.exists_unitary [Nonempty ι] : ∃ x : ℝ, (π.twAbs x).Unitary := by
  obtain ⟨s, hs⟩ := π.2.1
  refine ⟨-s.re / (Fintype.card ι * dK K), _, ?_, π.cen_twAbs _ hs⟩
  have := (dK_pos (K := K)).ne'
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.add_re, Complex.ofReal_re]
  field_simp; ring
end gen
theorem cusps : T.Cusps := fun K _ _ n π => ⟨isCusp_star π.2, π.dual_dual, isCusp_bar π.2, π.isCusp_tw,
  fun z => π.isCusp_tw (Hecke.abs K z), fun ⟨s, h, hs⟩ => ⟨-s, by simp [h], π.cen_dual hs⟩, fun h =>
    haveI : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
    π.exists_unitary⟩
end AutomorphicRepresentationsGL
