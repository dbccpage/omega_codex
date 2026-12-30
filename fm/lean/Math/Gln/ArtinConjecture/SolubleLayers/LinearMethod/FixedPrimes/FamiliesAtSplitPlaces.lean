import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.DescentAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.InertPivot
namespace ArtinSoluble.L.Fix.FixedPrimeDescent
open Polynomial IsLocalRing
open ArtinGalois.ReciprocityTheoremAssembly (FamilySystem Cyc AxOn PadicCoefficientRing₂ WeightAlgebra Spl)
variable {p : ℕ} [Fact p.Prime] {D₀ D D' : ArtinSoluble.R.Setting p} {w : Place p}

section
variable {k : PadicCoefficientRing₂ p} {m : ℕ} (Y : ArtinGalois.ReciprocityTheoremAssembly.Fam D k m)
scoped instance instIsDomainT : IsDomain Y.T := Y.cover.1
scoped instance instIsLocalRingT : IsLocalRing Y.T := Y.cover.2.2.1
scoped instance instIsNoetherianRingT : IsNoetherianRing Y.T := have := Y.cover.2.2.2.1; .of_finite (WeightAlgebra k m) _
scoped instance instHasIwahoriTypePlacesTW_aRT : Module.Flat Y.T Y.TW := Y.flat
scoped instance instIsLocalHomTTWRingHomAlgebraMap : IsLocalHom (algebraMap Y.T Y.TW) := Y.loc
theorem oT_injective : Function.Injective Y.coefficientToHeckeAlgebra := Y.cover.2.2.2.2.comp MvPowerSeries.C_injective
scoped instance instCharZeroT : CharZero Y.T := (RingHom.charZero_iff (oT_injective Y)).1 inferInstance

variable {Y} {ρ : Det D.GK (ZMod p) Y.T} (a : AxOn D₀ Y ρ) {φ : D.GK} {κ : Type} [Field κ] (hw : Spl D₀ w) (hφ : w.IsFrob D.K φ)
  (j : Y.T →+* κ)

theorem p_mem : (p : Y.T) ∈ a.P := by
  rw [AxOn.P, RingHom.mem_ker, map_natCast, ← map_natCast MvPowerSeries.C, CharP.cast_eq_zero, map_zero]

theorem chr_const (x) : MvPowerSeries.constantCoeff (InertPivot.chr a x) = 1 := by
  obtain ⟨_, rfl, h⟩ := a.univ.2 x 1
  rw [pow_one, pow_one, ringJacobson_eq_maximalIdeal] at h
  have := (residue_eq_zero_iff _).2 fun u => h (MvPowerSeries.isUnit_iff_constantCoeff.2 u)
  rw [map_sub, map_sub, map_one, map_one, sub_eq_zero] at this
  refine frobenius_inj _ p ?_
  rw [frobenius_def, ← map_pow, ← map_pow, map_one]
  exact this

include a hw hφ
theorem frob_K1 : ↑φ ∈ D₀.K1 := hw.2 ⟨hφ.mem_D, D₀.K_le_F (a.hK φ.2)⟩

theorem residual [IsLocalHom j] : (ρ.poly φ).map j = (1 - X) ^ p ∧ (Y.H w).map j = (1 - X) ^ p := by
  suffices ∀ P : Y.T[X], P.map a.ax = (ρ.poly φ).map a.ax → P.map j = (1 - X) ^ p from
    ⟨this _ rfl, this _ (by rw [a.rho, a.F2 w hw.1 φ hφ])⟩
  intro P h
  have h : P.map a.red = (ρ.poly φ).map a.red := by rw [AxOn.red, ← Polynomial.map_map, h, Polynomial.map_map]
  have h : ((P - (1 - X) ^ p).map a.red).map MvPowerSeries.constantCoeff = 0 := by
    simp [h, InertPivot.red_poly a (frob_K1 a hw hφ), Polynomial.map_prod, chr_const]
  have : (P - (1 - X) ^ p).map j = 0 := Polynomial.ext fun n => by_contra fun c => by
    have h := congrArg (coeff · n) h
    simp only [coeff_map, coeff_zero] at h c
    exact (((IsUnit.of_map j _ (Ne.isUnit c)).map a.red).map _).ne_zero h
  simpa [sub_eq_zero] using this

theorem separable (h : RingHom.ker j = a.P) : ((ρ.poly φ).map j).Separable := by
  have : IsDomain (MvPowerSeries (Fin D₀.d) (ResidueField k.O)) := NoZeroDivisors.to_isDomain _
  obtain ⟨L, _, _, i, hi⟩ := Z.exists_algClosed (MvPowerSeries (Fin D₀.d) (ResidueField k.O))
  refine separable_congr (i.comp a.red) j (h.trans (RingHom.ker_comp_of_injective _ hi).symm) ?_
  have s : w.Split D.K (D.K ⊓ D₀.K1 : LimitField p) := fun g hg => ⟨hg.2, hw.2 ⟨hg.1, D₀.K_le_F (a.hK hg.2)⟩⟩
  rw [← Polynomial.map_map, InertPivot.red_poly a (frob_K1 a hw hφ), Polynomial.map_prod]
  simpa using separable_prod (hi.comp (((injective_iff_map_eq_one (InertPivot.chr a)).2 fun _ => InertPivot.chr_eq_one a).comp
    (a.dist w φ (D.K ⊓ D₀.K1) hw inf_le_right ((s.isFrob_iff fun _ h => h.1).2 hφ))))
end

theorem spl_smul (hw : Spl D w) {g : 𝔾 p} (hg : g ∈ D.F) : Spl D (g • w) :=
  ⟨by simpa [ArtinGalois.ReciprocityTheoremAssembly.Tame, Place.IsFixed] using hw.1, fun x hx => by
    simpa [mul_assoc] using D.conj_mem_K1 hg (hw.2 ⟨Place.mem_D_smul.1 hx.1, D.F.mul_mem (D.F.mul_mem (D.F.inv_mem hg) hx.2) hg⟩)⟩

theorem exists_frob {f : ℕ} [NeZero f] (le : D'.K ≤ D.K) (π : D.GK →* Ups f) (hπ : ∀ g, π g = 1 → ↑g ∈ D'.K) {τ : D.GK} (τI : ↑τ ∈ w.I)
    (πτ : π τ = .ofAdd 1) : ∃ φ : D.GK, w.IsFrob D.K φ ∧ w.IsFrob D'.K φ := by
  obtain ⟨φ, h⟩ := w.exists_isFrob D.K
  obtain ⟨n, e⟩ := gen_pow (π ⟨φ, h.1⟩)⁻¹
  have m := hπ (⟨φ, h.1⟩ * τ ^ n) (by rw [map_mul, map_pow, πτ, ← e, mul_inv_cancel])
  have h' : w.IsFrob D.K (φ * τ ^ n) := h.isFrob_iff.2 (by rw [inv_mul_cancel_left]; exact ⟨w.I.pow_mem τI n, (τ ^ n).2⟩)
  obtain ⟨φ₀, a, b⟩ := h'.2
  refine ⟨⟨_, h'.1⟩, h', m, φ₀, a, ?_⟩
  rwa [Nat.dvd_antisymm ((Place.Aux.resDeg_dvd_iff a D'.K _).2 ⟨_, m, b⟩) (w.resDeg_dvd le)]

theorem like_mono {K : LimitField p} {S₀ S T : Set (Place p)} {γ : K.toSubgroup} {q} (h : Like K S₀ T γ q) (s : S ⊆ T) : Like K S₀ S γ q :=
  ⟨h.deep, h.le, fun m => h.notMem (m.imp_right (s ·)), h.frob, by
    rw [← Cl.map_cl le_rfl s h.deep.isFrob.1, h.cl, Cl.map_cl le_rfl s γ.2]⟩

theorem like_good {S₀} {S : Lev D.K} {γ : D.GK} {q} (h : Like D.K S₀ S.S γ q) (g : D.IsNontrivialInGamma γ) : D.Good q.w := by
  refine ⟨h.deep.moving.not_mem_pPlaces, _, h.deep.isFrob.mem_D, h.deep.isFrob.1, ?_⟩
  rw [← D.clToΓ_toCl S.level.2, ← cl_coe, h.cl, cl_coe, D.clToΓ_toCl]
  exact g.2

theorem line_roots_of_pivot_pow {𝓦 : FamilySystem p} (hL : 𝓦.Laws) (hM : MoreLaws 𝓦) {i' i} {h : 𝓦.le i' i} {k j β} (bc : 𝓦.isBC h k j β) {f Z γ}
    (C : Cyclic (𝓦.D i) (𝓦.D i') f Z γ) (g : (𝓦.D i).IsNontrivialInGamma γ) (S : Lev (𝓦.D i).K) {q} (hq : Like (𝓦.D i).K ((𝓦.D i).pR ∪ Z) S.S γ q) :
    HasPowerRoots f ((𝓦.X i k j).H q.w) (((𝓦.ρ i' k).poly ⟨γ ^ f, C.pow_mem γ.2⟩).map β.b) := by
  obtain ⟨d, -, e, r⟩ := C.inert hq
  have R : q.w ∉ (𝓦.D i).R := fun m => hq.notMem (.inl (.inl (.inr m)))
  rw [← (hL.r01 i' k).rho.lev _ (⟨_, C.pow_mem γ.2⟩⁻¹ * ⟨_, d.isFrob.1⟩) (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right e)),
    mul_inv_cancel_left, (hL.r01 i' k).rho.deep q.w (C.good (like_good hq g)) d.deep (C.R ▸ R) ⟨_, d.isFrob.1⟩ d.isFrob]
  exact .of (hM.pow h k j β bc _ R hq.deep.moving f r)

end ArtinSoluble.L.Fix.FixedPrimeDescent
