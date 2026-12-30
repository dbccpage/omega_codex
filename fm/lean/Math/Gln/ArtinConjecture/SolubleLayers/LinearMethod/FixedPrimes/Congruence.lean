import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.InertPivot
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.CongruenceAbstractRings
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ArcExistence
namespace ArtinSoluble.L.Fix
open Polynomial IsLocalRing
open ArtinGalois.ReciprocityTheoremAssembly (FamilySystem AxOn PadicCoefficientRing₂ WeightAlgebra Cyc toHat)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} {𝓦 : FamilySystem p} [∀ i, B.Over (𝓦.D i).K.toSubgroup]

namespace FixedPrimeCongruence
variable {D₀ D : ArtinSoluble.R.Setting p} {k : PadicCoefficientRing₂ p} {m n : ℕ} {Y : ArtinGalois.ReciprocityTheoremAssembly.Fam D k m} {ρ : Det D.GK (ZMod p) Y.T}

scoped instance instIsLocalRingT : IsLocalRing Y.T := Y.cover.2.2.1
scoped instance instIsNoetherianRingT : IsNoetherianRing Y.T := have := Y.cover.2.2.2.1; Algebra.FiniteType.isNoetherianRing (WeightAlgebra k m) Y.T

theorem reg : (p : Y.TW) ∈ nonZeroDivisors Y.TW := by
  obtain ⟨_, -, -, -, inj⟩ := Y.cover
  have := Y.flat
  have : CharZero (WeightAlgebra k m) := MvPowerSeries.constantCoeff.charZero
  have := charZero_of_injective_algebraMap inj
  exact mem_nonZeroDivisors_iff_left.2 fun y hy => (Module.Flat.isSMulRegular_of_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (NeZero.ne (p : Y.T)))).right_eq_zero_of_smul (by rwa [Algebra.smul_def, map_natCast])

theorem res (a : AxOn D₀ Y ρ) {g : D.GK} (h : (g : 𝔾 p) ∈ D₀.K1) : (ρ.poly g).map (residue Y.T) = (1 - X) ^ p := by
  have := a.loc
  have pm : (p : WeightAlgebra k D₀.d) ∈ maximalIdeal _ := fun u => PComplete.mem_maximalIdeal p Y.TW <| by
    rw [← map_natCast a.ax, isUnit_map_iff] at u; simpa using u.map (algebraMap _ Y.TW)
  have θ (x) : residue (WeightAlgebra k D₀.d) (a.θ x) = 1 := by
    obtain ⟨_, rfl, e⟩ := a.univ.2 x 1
    exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 (sub_one_mem (n := 1) pm (by simpa [ringJacobson_eq_maximalIdeal] using e))
  have ψ (j) : residue (WeightAlgebra k D₀.d) (.C (a.ψ j g : k.O)) = 1 :=
    (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 fun u => a.ψ_one j g (a.hK g.2) (by simpa using u.map MvPowerSeries.constantCoeff)
  have e : (a.r ⟨g, a.hK g.2⟩).map (residue _) = 1 := by
    ext x y; simp only [Matrix.map_apply, a.hr, D₀.act_K1 h, apply_ite (residue _), map_mul, θ, ψ, mul_one, map_zero, Matrix.one_apply]
  refine map_injective _ (ResidueField.map a.ax).injective ?_
  rw [map_map, ResidueField.map_comp_residue, ← map_map, a.rho]
  refine ((congrArg (·.poly ⟨g, a.hK g.2⟩) (Det.map_of a.r (residue _))).trans (congrArg Matrix.charpolyRev e)).trans ?_
  rw [Matrix.charpolyRev, Matrix.map_one _ C_0 C_1, Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  simp

theorem irr (alg : ArtinGalois.ReciprocityTheoremAssembly.Alg) (rep : ArtinGalois.ReciprocityTheoremAssembly.CompletedRepresentationExists) (a : AxOn D₀ Y ρ) (lev : Y.lev = ∅) (h : ArtinGalois.ReciprocityTheoremAssembly.DeterminantProperties Y ρ) : ρ.IrreducibleAt ⊤ a.P := by
  obtain ⟨r, hr⟩ := rep alg p _ _ _ _ _ _ a lev h
  obtain ⟨⟨-, _, -⟩, -, un, -⟩ := alg.2.2.1 _ a.P
  exact irreducibleAt un hr.det hr.spans

set_option maxHeartbeats 800000 in
theorem root_of (hL : 𝓦.Laws) (hM : MoreLaws 𝓦) (I : Imports B 𝓦) {i' i k} (h : 𝓦.le i' i) (C : Cyc (𝓦.D i).F (p ^ n))
    (cuts : C.Cuts (𝓦.D i').F) (spl : ∀ v ∈ pPlaces p, C.Split v) (a : AxOn D₀ (𝓦.Y i k) (𝓦.ρ i k)) {w} (hw : ArtinGalois.ReciprocityTheoremAssembly.Spl D₀ w)
    (tot : C.TotRam w) {φ : (𝓦.D i).GK} (hφ : w.IsFrob (𝓦.D i).K φ) (irr : (𝓦.ρ i' k).IrreducibleAt ⊤ (a.P.comap (𝓦.bc h k).b))
    (sep : (((𝓦.ρ i k).poly φ).map (algebraMap _ a.P.ResidueField)).Separable)
    {A : Type} [CommRing A] [IsLocalRing A] (y : (𝓦.Y i k).T →+* A) (hy : ∀ x, IsUnit (y x) ↔ x ∉ a.P) (tors : (p : A) ^ n = 0) {s : A}
    (hs : ((𝓦.ρ i k).poly φ).eval₂ y s = 0) : ((𝓦.Y i k).H w).eval₂ y s = 0 := by
  have := (𝓦.Y i k).flat
  have := (𝓦.Y i k).loc
  have : Module.FaithfullyFlat (𝓦.Y i k).T (𝓦.Y i k).TW := .of_flat_of_isLocalHom
  obtain ⟨𝒪, _, _, e, _, o, inj, eo⟩ := exists_over (𝓦.Y i k).TW y
  have : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow (by rintro rfl; simp at tors) hp.1.one_lt⟩
  obtain ⟨τ, τI, πτ⟩ := tot (.ofAdd 1)
  have wZ : w ∈ C.Z := ⟨hw.1, fun u => by simpa [πτ] using u τ τI⟩
  obtain ⟨γ₀, hγ⟩ := exists_pivot (B := B) hL hM h k C cuts spl a hw tot
  have c₀ := (hγ γ₀ (by simp)).1
  obtain ⟨γ, near, arc⟩ := exists_arc (I.normRel i k) (I.through i k) c₀.primeSet c₀.tame γ₀
  obtain ⟨c, -, piv, piv', simple, -⟩ := hγ γ near
  obtain ⟨S, α, hS, unit, others⟩ := arc w wZ φ hφ
  obtain ⟨t, seed⟩ := I.seed h c.le k n C cuts spl
  have wS : w ∉ S.S := fun m => (hS.deep w m hw.1.2).1 hw.1.1
  have h0 (v) (hv : v ∈ C.Z) : (LimitHeckePolynomial (𝓦.Y i k) v).coeff 0 = 1 := by
    rw [LimitHeckePolynomial, coeff_map, ((𝓦.Y i k).H_deg v hv.1 (by simp [hL.lev])).1, map_one]
  obtain ⟨u, hu, eu⟩ := α.eul_eq c.primeSet wZ wS hφ others h0 fun g hg => congrArg (Polynomial.map _) <|
    (𝓦.Y i k).H_smul w (by rw [hL.lev, Set.union_empty]; exact fun m => m.elim hw.1.2 fun m => wS (hS.R_subset m)) g hg
  have seed := seed S hS
  rw [eu, ← mul_assoc] at seed
  have eρ : (𝓦.ρ i' k).map (𝓦.bc h k).b = (𝓦.ρ i k).comp (Subgroup.inclusion c.le) := Det.ext (funext fun g => hL.rho h k g _ rfl)
  obtain ⟨v, -, hv⟩ := irr
  rw [Ideal.mem_comap, ← Det.det_gram_map, eρ] at hv
  obtain ⟨r, hr, -, er⟩ := (hL.r01 i k).rep a.P ⟨fun x => Subgroup.inclusion c.le (v x), fun _ => trivial, hv⟩
  refine inj ?_
  rw [hom_eval₂, ← eo, ← eval₂_map, map_zero]
  refine root (algebraMap _ (𝓦.Y i k).TW) c piv (I.normRel i' k) (I.kolyvaginClassOriginOfIsPivot i' k _ piv') t (fun g hg => (cuts.2 _).1 ((𝓦.D i').K_le_F hg)) reg hS wZ hφ
    ⟨⟨τ, (𝓦.D i).K1_le_K ((𝓦.D i).K1_unram w ⟨τI, τ.2⟩)⟩, τI, πτ⟩ α seed (by rw [AddValuation.map_mul, unit, hu, add_zero]) (h0 w wZ) hr er
    ?_ ⟨v, fun _ => trivial, hv⟩ simple (fun q hq => congrArg (Polynomial.map _) ?_) sep (res a (hw.2 ⟨hφ.mem_D, a.ext.F ((𝓦.D i).K_le_F φ.2)⟩)) o
    (fun x => by rw [← o.comp_apply, eo, e.comp_apply, isUnit_map_iff e, hy]) (by simpa using congrArg e tors)
    (by rw [eo, ← hom_eval₂, hs, map_zero])
  · rw [← eρ, Det.map_map, Det.map_map]; exact congrArg _ (RingHom.ext (𝓦.bc h k).hW)
  have fr := hq.deep.isFrob
  rw [← (hL.r01 i k).rho.deep q.w ⟨hq.deep.moving.not_mem_pPlaces, _, fr.mem_D, Slope.good_of_cl piv.good fr.1 hq.cl⟩ hq.deep.deep
    (fun m => hq.notMem (.inl (.inl (.inr m)))) ⟨q.φ, fr.1⟩ fr, ← mul_inv_cancel_left γ ⟨q.φ, fr.1⟩]
  exact (hL.r01 i k).rho.lev _ _ (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (ramKer_mono le_rfl Set.subset_union_left hq.frob)))

end FixedPrimeCongruence

open FixedPrimeCongruence in
theorem cong (alg : ArtinGalois.ReciprocityTheoremAssembly.Alg) (gw : ArtinGalois.ReciprocityTheoremAssembly.GrunwaldWangSplitAboveP) (rep : ArtinGalois.ReciprocityTheoremAssembly.CompletedRepresentationExists) (pull : ArtinGalois.ReciprocityTheoremAssembly.AxisBaseChange)
    (hL : 𝓦.Laws) (hM : MoreLaws 𝓦) (I : Imports B 𝓦) : 𝓦.Cong := by
  intro i k D₀ a w hw φ hφ α β rt n dv l
  have eD : w.D ⊓ (𝓦.D i).K.toSubgroup = w.D ⊓ (𝓦.D i).F.toSubgroup := le_antisymm (inf_le_inf_left _ (𝓦.D i).K_le_F) fun g m =>
    ⟨m.1, a.ext.K.ge ⟨D₀.K1_le_K (hw.2 ⟨m.1, a.ext.F m.2⟩), m.2⟩⟩
  rw [Place.norm, Place.resDeg, eD] at dv
  obtain ⟨C, tot, spl⟩ := gw alg.1 p D₀.p_ne_two (𝓦.D i).F (fun g h => (𝓦.D i).K_le_F ((𝓦.D i).K_fixed g h)) w hw.1 n dv
  obtain ⟨i', h, cuts⟩ := hL.cyc i n C
  obtain ⟨a', e, -⟩ := pull alg.1 p 𝓦 hL i' i h k D₀ a
  have ir := irr alg rep a' (hL.lev _ _) (hL.r01 _ _)
  rw [AxOn.P, AxOn.red, e] at ir
  obtain ⟨⟨-, _, -⟩, -, un, -⟩ := alg.2.2.1 _ a.P
  refine FixedPrimeCongruence.dvd_sub (rt.unit l).2 (fun j h => (rt.dist j l h).1) (rt.cong l) fun A _ _ y _ s tors hs => ?_
  rw [← rt.P, eval₂_map] at hs
  rw [← rt.H, eval₂_map]
  exact root_of hL hM I h C cuts spl a hw tot hφ ir
    ((separable_iff un).1 (.map (rt.P ▸ FixedPrimeCongruence.separable_prod (fun j => (rt.unit j).2) fun j l h => (rt.dist j l h).2))) _
    (fun x => (isUnit_map_iff y _).trans (un x)) (by rwa [map_pow, map_natCast] at tors) hs

end ArtinSoluble.L.Fix
