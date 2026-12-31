import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.FromEigenvalues
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.HeckeData
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
section
open NumberField IsDedekindDomain Matrix MeasureTheory Finset
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open LocalHarmonicAnalysis.Sph
variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E} {N : ℕ}

def FirstIndices₂ (N j : ℕ) : Finset (Fin N) := univ.filter fun i => i.val < j

theorem card_Fj {N j : ℕ} (hj : j ≤ N) : (FirstIndices₂ N j).card = j := by
  rw [← card_map Fin.valEmbedding, show (FirstIndices₂ N j).map Fin.valEmbedding = range j by
    ext x; simp only [FirstIndices₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    exact ⟨by rintro ⟨a, h, rfl⟩; exact h, fun h => ⟨⟨x, by omega⟩, h, rfl⟩⟩, card_range]

theorem val_unif : Valued.v (SymplecticTransfer.unif w).val = WithZero.exp (-1 : ℤ) := by
  have h0 : (SymplecticTransfer.unif w).val ≠ 0 := (SymplecticTransfer.unif w).ne_zero
  have e : Valued.v (SymplecticTransfer.unif w).val = WithZero.exp (WithZero.log (Valued.v (SymplecticTransfer.unif w).val)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff _).2 h0)).symm
  have n1 := SymplecticTransfer.norm_of_val w e
  have n2 := SymplecticTransfer.norm_unif_zpow w (1 : ℤ)
  rw [zpow_one] at n2
  rw [n2] at n1
  have h1 : WithZero.log (Valued.v (SymplecticTransfer.unif w).val) = -1 :=
    (_root_.zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ w) (SymplecticTransfer.one_lt_residueCard₇ w).ne' n1).symm
  rw [e, h1]

theorem torus_firstIndices_mem_heckeDoubleCoset {j : ℕ} : SymplecticTransfer.tμ N w (ind (FirstIndices₂ N j)) ∈ HeckeDoubleCoset₂ w N j := by
  refine ⟨1, (LocalHeckeLift.mem_kos _).1 (one_mem _), 1, (LocalHeckeLift.mem_kos _).1 (one_mem _), (SymplecticTransfer.unif w).val, val_unif, ?_⟩
  simp only [Units.val_one, Matrix.one_mul, Matrix.mul_one, SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val]
  congr 1; funext i
  simp only [ind, FirstIndices₂, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp

theorem exists_ind_Fj_eq_mul_ind_Lj_mul {j : ℕ} (hj : j ≤ N) : ∃ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), ∃ k' ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N),
    SymplecticTransfer.tμ N w (ind (FirstIndices₂ N j)) = k * SymplecticTransfer.tμ N w (ind (Lj N j)) * k' := by
  have := compactSpace_integralGL₃ (v := w) (n := N)
  obtain ⟨C, C0, hC⟩ := hecke (v := w) (n := N) (FirstIndices₂ N j)
  rw [card_Fj hj] at hC
  have b := hC (integralCosetIndicator (SymplecticTransfer.tμ N w (ind (Lj N j)))) (fun k hk g => integralCosetIndicator_mul_right _ g hk) (fun u hu S => integralCosetIndicator_unipotent_mul hu S)
  rw [sum_eq_single (Lj N j) (fun S hS ne => by
      simp only [integralCosetIndicator]; rw [if_neg fun h => ne (eq_lastIndices_of_mem_integralGL (v := w) (u := 1) unitriangular_one (by simpa using h)), mul_zero])
    (fun h => (h (mem_powersetCard.2 ⟨subset_univ _, card_Lj hj⟩)).elim)] at b
  simp only [integralCosetIndicator, inv_mul_cancel, one_mem, if_true, mul_one] at b
  by_contra hne
  have z : ∀ k : SymplecticTransfer.IntegralGLSubgroup w (Fin N), (if (SymplecticTransfer.tμ N w (ind (Lj N j)))⁻¹ * (k * SymplecticTransfer.tμ N w (ind (FirstIndices₂ N j))) ∈
      SymplecticTransfer.IntegralGLSubgroup w (Fin N) then (1 : ℂ) else 0) = 0 :=
    fun k => by
      refine if_neg fun h => hne ⟨k⁻¹, inv_mem k.2, _, h, ?_⟩
      group
  simp only [z, integral_zero] at b
  have : (C : ℂ) * ((SymplecticTransfer.δnh w (ind (Lj N j)))⁻¹ : ℝ) ≠ 0 := mul_ne_zero (by exact_mod_cast C0.ne')
    (by exact_mod_cast (inv_pos.2 (δnh_pos _)).ne')
  exact this b.symm

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField IsDedekindDomain Matrix Finset
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open LocalHarmonicAnalysis.Sph
variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E} {N : ℕ}

theorem mem_integralGLSet_iff_mem_integralGL (g : GLw w N) : g ∈ IntegralGLSet w N ↔ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) := by
  rw [← LocalHeckeLift.mem_kos, LocalHeckeLift.kos_eq]

theorem mem_Tset_iff_doubleCoset_Lj {j : ℕ} (hj : j ≤ N) (g : GLw w N) : g ∈ HeckeDoubleCoset₂ w N j ↔
    ∃ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), ∃ v ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), g = u * SymplecticTransfer.tμ N w (ind (Lj N j)) * v := by
  obtain ⟨k, hk, k', hk', e⟩ := exists_ind_Fj_eq_mul_ind_Lj_mul (w := w) hj
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, rfl⟩ := LocalHeckeLift.exists_eq_mul_mul_of_mem_Tset h torus_firstIndices_mem_heckeDoubleCoset
    rw [LocalHeckeLift.kos_eq] at hu hv
    exact ⟨u * k, mul_mem hu hk, k' * v, mul_mem hk' hv, by rw [e]; group⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    have : u * SymplecticTransfer.tμ N w (ind (Lj N j)) * v = (u * k⁻¹) * SymplecticTransfer.tμ N w (ind (FirstIndices₂ N j)) * (k'⁻¹ * v) := by
      rw [e]; group
    rw [this]
    refine LocalHeckeLift.mul_mem_Tset_right ?_ (LocalHeckeLift.mul_mem_Tset_left ?_ torus_firstIndices_mem_heckeDoubleCoset) <;> rw [LocalHeckeLift.kos_eq]
    · exact mul_mem (inv_mem hk') hv
    · exact mul_mem hu (inv_mem hk)

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField IsDedekindDomain Matrix Finset Polynomial
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open LocalHarmonicAnalysis.Sph AutomorphyLiftingStatement
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {N : ℕ}
  {C : AdConj E} {S : Finset (Pl E)} {F : DefiniteUnitaryGroup.Frame N B C S} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem residueCard_cast_eq₂ (w : Pl E) : (qw w : ℂ) = ((SymplecticTransfer.qv w : ℝ) : ℂ) := by
  simp [qw, SymplecticTransfer.qv, Ideal.absNorm_apply, Submodule.cardQuot_apply]

def cT (w : Pl E) (N : ℕ) (α : Fin N → ℂ) (j : ℕ) : ℂ :=
  (SymplecticTransfer.δnh w (ind (Lj N j)) : ℂ) * ∑ S ∈ powersetCard j univ, ∏ i ∈ S, α i

theorem hpoly_cT_eq_prod (w : Pl E) (hN : Odd N) (α : Fin N → ℂ) :
    hpoly N (qw w) (cT w N α) = (univ.val.map fun i => X - Polynomial.C ((qw w : ℂ) ^ ((N - 1) / 2) * α i)).prod :=
  hpoly_eq N (qw w) α (fun j => (SymplecticTransfer.δnh w (ind (Lj N j)) : ℂ)) _
    (fun j hj => by rw [residueCard_cast_eq₂]; exact pow_mul_modulusChar_lastIndices hN hj) fun _ _ => rfl

theorem heckeEigenvector_of_sum_representatives (H : DefiniteUnitaryGroup.FrameFacts F) {w : Pl E} (hw : conjPlace E w ≠ w) (ψ : DefiniteUnitaryGroup.Spl B N w)
    {σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)} {φ : σ.Y →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)}
    (hφ : ∀ g ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w, ∀ y, φ (σ.π (DefiniteUnitaryGroup.splitPlaceProjection C ψ g) y) = DefiniteUnitaryGroup.act (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) g (φ y))
    {α : Fin N → ℂ} (hα : AutomorphicRepresentationsGL.HeckeM σ α) {y : σ.Y} (hy : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), σ.π k y = y)
    {j : ℕ} (hj : j ≤ N) : IsHeckeEigenvectorAt C (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) ψ j (φ y) (cT w N α j) := by
  obtain ⟨J0, hJ0⟩ := DefiniteUnitaryGroup.exists_isReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact (SymplecticTransfer.tμ N w (ind (Lj N j)))
  choose lift hl1 hl2 using DefiniteUnitaryGroup.exists_mem_Gv_iw_eq H hw ψ
  have inj : Set.InjOn lift J0 := fun x _ x' _ e => by rw [← hl2 x, ← hl2 x', e]
  refine ⟨J0.image lift, fun a ha => ?_, fun g hg hT => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨hl1 x, by rw [hl2, mem_Tset_iff_doubleCoset_Lj hj]; exact hJ0.1 x hx⟩
  · obtain ⟨u, hu, v, hv, e⟩ := (mem_Tset_iff_doubleCoset_Lj hj _).1 hT
    obtain ⟨x, ⟨hx, h1⟩, h2⟩ := hJ0.2 u hu v hv
    refine ⟨lift x, ⟨Finset.mem_image_of_mem _ hx, mul_mem (inv_mem (hl1 x)) hg, ?_⟩, ?_⟩
    · rw [map_mul, map_inv, hl2, e, mem_integralGLSet_iff_mem_integralGL]; exact h1
    · rintro a ⟨ha, ha1, ha2⟩
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 ha
      rw [map_mul, map_inv, hl2, e, mem_integralGLSet_iff_mem_integralGL] at ha2
      rw [h2 x' ⟨hx', ha2⟩]
  · rw [Finset.sum_image inj, cT, ← map_smul, ← sat_rep hα hj hJ0 y hy, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hφ _ (hl1 x), hl2]

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField IsDedekindDomain Matrix Finset
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open LocalHarmonicAnalysis.Sph AutomorphyLiftingStatement
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {N : ℕ}
  {C : AdConj E} {S : Finset (Pl E)} {F : DefiniteUnitaryGroup.Frame N B C S} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem sum_J' (H : DefiniteUnitaryGroup.FrameFacts F) {w : Pl E} (hw : conjPlace E w ≠ w) (ψ : DefiniteUnitaryGroup.Spl B N w)
    {σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)} {φ : σ.Y →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)}
    (hφ : ∀ g ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w, ∀ y, φ (σ.π (DefiniteUnitaryGroup.splitPlaceProjection C ψ g) y) = DefiniteUnitaryGroup.act (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) g (φ y))
    {α : Fin N → ℂ} (hα : AutomorphicRepresentationsGL.HeckeM σ α) {y : σ.Y} (hy : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), σ.π k y = y)
    {j : ℕ} (hj : j ≤ N) {J : Finset (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C)}
    (hJ1 : ∀ a ∈ J, a ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w ∧ DefiniteUnitaryGroup.splitPlaceProjection C ψ a ∈ HeckeDoubleCoset₂ w N j)
    (hJ2 : ∀ g ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w, DefiniteUnitaryGroup.splitPlaceProjection C ψ g ∈ HeckeDoubleCoset₂ w N j → ∃! a, a ∈ J ∧ a⁻¹ * g ∈ Kw C ψ) :
    ∑ a ∈ J, DefiniteUnitaryGroup.act (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) a (φ y) = cT w N α j • φ y := by
  have inj : Set.InjOn (DefiniteUnitaryGroup.splitPlaceProjection C ψ) J := fun a ha a' ha' e => by
    obtain ⟨b, -, hb⟩ := hJ2 a (hJ1 a ha).1 (hJ1 a ha).2
    have k1 : (1 : GLw w N) ∈ IntegralGLSet w N := (mem_integralGLSet_iff_mem_integralGL _).2 (one_mem _)
    rw [hb a ⟨ha, by rw [inv_mul_cancel]; exact ⟨one_mem _, by rw [map_one]; exact k1⟩⟩,
      hb a' ⟨ha', mul_mem (inv_mem (hJ1 a' ha').1) (hJ1 a ha).1, by rw [map_mul, map_inv, e, inv_mul_cancel]; exact k1⟩]
  have reps : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (SymplecticTransfer.tμ N w (ind (Lj N j))) (J.image (DefiniteUnitaryGroup.splitPlaceProjection C ψ)) := by
    refine ⟨fun x hx => ?_, fun u hu v hv => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact (mem_Tset_iff_doubleCoset_Lj hj _).1 (hJ1 a ha).2
    · obtain ⟨g, hg, e⟩ := DefiniteUnitaryGroup.exists_mem_Gv_iw_eq H hw ψ (u * SymplecticTransfer.tμ N w (ind (Lj N j)) * v)
      obtain ⟨a, ⟨ha, ha1, ha2⟩, h2⟩ := hJ2 g hg ((mem_Tset_iff_doubleCoset_Lj hj _).2 ⟨u, hu, v, hv, e⟩)
      refine ⟨DefiniteUnitaryGroup.splitPlaceProjection C ψ a, ⟨Finset.mem_image_of_mem _ ha, ?_⟩, ?_⟩
      · rw [← e, ← map_inv, ← map_mul, ← mem_integralGLSet_iff_mem_integralGL]; exact ha2
      · rintro x ⟨hx, hx1⟩
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hx
        rw [h2 a' ⟨ha', mul_mem (inv_mem (hJ1 a' ha').1) hg, by
          rw [map_mul, map_inv, e, mem_integralGLSet_iff_mem_integralGL]; exact hx1⟩]
  rw [cT, ← map_smul, ← sat_rep hα hj reps y hy, map_sum, Finset.sum_image inj]
  exact Finset.sum_congr rfl fun a ha => (hφ a (hJ1 a ha).1 y).symm

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField IsDedekindDomain Matrix Finset
set_option linter.unusedSectionVars false
open scoped Classical DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open LocalHarmonicAnalysis.Sph AutomorphyLiftingStatement
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {N : ℕ}
  {C : AdConj E} {S : Finset (Pl E)} {F : DefiniteUnitaryGroup.Frame N B C S} {κ : Type} [Fintype κ] [DecidableEq κ]
  {π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)}

variable (C) in
def KwS {w : Pl E} (ψ : DefiniteUnitaryGroup.Spl B N w) : Subgroup (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) :=
  DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w ⊓ (SymplecticTransfer.IntegralGLSubgroup w (Fin N)).comap (DefiniteUnitaryGroup.splitPlaceProjection C ψ)

theorem mem_localIntegralSubgroup_iff {w : Pl E} (ψ : DefiniteUnitaryGroup.Spl B N w) (g : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) : g ∈ KwS C ψ ↔ g ∈ Kw C ψ := by
  simp only [KwS, Subgroup.mem_inf, Subgroup.mem_comap, Kw, Set.mem_ofPred_eq, mem_integralGLSet_iff_mem_integralGL]

theorem isCompact_localIntegralSubgroup (H : DefiniteUnitaryGroup.FrameFacts F) {w : Pl E} (hw : conjPlace E w ≠ w) (ψ : DefiniteUnitaryGroup.Spl B N w) :
    IsCompact (KwS C ψ : Set (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C)) := by
  obtain ⟨ι, hιc, hιr, hι1, -⟩ := H.iota w hw
  have : IsModuleTopology (DefiniteUnitaryGroup.Ew E w) (DefiniteUnitaryGroup.LocalAlgebraAt B w) := ⟨rfl⟩
  have : IsModuleTopology (DefiniteUnitaryGroup.Ew E w) (Matrix (Fin N) (Fin N) (DefiniteUnitaryGroup.Ew E w)) :=
    inferInstanceAs (IsModuleTopology (DefiniteUnitaryGroup.Ew E w) (Fin N → Fin N → DefiniteUnitaryGroup.Ew E w))
  let m' : GL (Fin N) (DefiniteUnitaryGroup.Ew E w) →* (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ := Units.map ψ.symm.toRingEquiv.toRingHom.toMonoidHom
  have hm' : Continuous m' := Units.continuous_map (IsModuleTopology.continuous_of_linearMap ψ.symm.toLinearMap)
  have key : ∀ x, m' (DefiniteUnitaryGroup.splitPlaceProjection C ψ (ι x)) = x := fun x => Units.ext (by
    change ψ.symm ((DefiniteUnitaryGroup.splitPlaceProjection C ψ (ι x)).val) = x.val
    change ψ.symm (ψ ((DefiniteUnitaryGroup.prG C w (ι x)).val)) = x.val
    rw [hι1]; exact ψ.symm_apply_apply _)
  have key2 : ∀ k, DefiniteUnitaryGroup.splitPlaceProjection C ψ (ι (m' k)) = k := fun k => Units.ext (by
    change ψ ((DefiniteUnitaryGroup.prG C w (ι (m' k))).val) = k.val
    rw [hι1]; exact ψ.apply_symm_apply _)
  have e : (KwS C ψ : Set (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C)) = (fun k => ι (m' k)) '' (SymplecticTransfer.IntegralGLSubgroup w (Fin N) : Set _) := by
    ext g; constructor
    · rintro ⟨hg, hk⟩
      rw [← hιr] at hg
      obtain ⟨x, rfl⟩ := hg
      exact ⟨DefiniteUnitaryGroup.splitPlaceProjection C ψ (ι x), hk, by simp only [key]⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨hιr ▸ ⟨_, rfl⟩, ?_⟩
      change ι (m' k) ∈ Subgroup.comap (DefiniteUnitaryGroup.splitPlaceProjection C ψ) (SymplecticTransfer.IntegralGLSubgroup w (Fin N))
      rw [Subgroup.mem_comap, key2]; exact hk
  rw [e]; exact SymplecticTransfer.integralGLSubgroup_compact.image (hιc.comp hm')

theorem eig_unique (H : DefiniteUnitaryGroup.FrameFacts F) (hπ : DefiniteUnitaryGroup.Irr (DefiniteUnitaryGroup.act (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ)) π)
    {w : Pl E} (hw : conjPlace E w ≠ w) (ψ : DefiniteUnitaryGroup.Spl B N w) {σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)}
    (hσ : DefiniteUnitaryGroup.Comp (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) π ψ σ) {α : Fin N → ℂ} (hα : AutomorphicRepresentationsGL.HeckeM σ α) {f}
    (hf : f ∈ π) (hK : ∀ u ∈ Kw C ψ, DefiniteUnitaryGroup.act (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) u f = f) {j : ℕ} (hj : j ≤ N)
    {J : Finset (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C)} (hJ1 : ∀ a ∈ J, a ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w ∧ DefiniteUnitaryGroup.splitPlaceProjection C ψ a ∈ HeckeDoubleCoset₂ w N j)
    (hJ2 : ∀ g ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w, DefiniteUnitaryGroup.splitPlaceProjection C ψ g ∈ HeckeDoubleCoset₂ w N j → ∃! a, a ∈ J ∧ a⁻¹ * g ∈ Kw C ψ) :
    ∑ a ∈ J, DefiniteUnitaryGroup.act (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) a f = cT w N α j • f := by
  have := H.top
  obtain ⟨g, φ, φ0, hφπ, hφ⟩ := hσ
  have hsp := DefiniteUnitaryGroup.transfer hπ (DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w) (DefiniteUnitaryGroup.TrivialComponentsSubgroup B C {w, conjPlace E w}) (H.exists_trivialComponents_mul_localUnitary w) (H.cm w) σ g.1 (DefiniteUnitaryGroup.splitPlaceProjection C ψ)
    (H.continuous_splitMatrixComponent ψ) φ φ0 hφπ hφ (KwS C ψ) inf_le_left (isCompact_localIntegralSubgroup H hw ψ) 1 (by simp) hf
    (fun k => by simp [hK k.1 ((mem_localIntegralSubgroup_iff ψ _).1 k.2)])
  clear hK hf
  induction hsp using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a', ha', y, hy, rfl⟩ := hu
    have hy' : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), σ.π k y = y := fun k hk => by
      obtain ⟨g, hg, rfl⟩ := DefiniteUnitaryGroup.exists_mem_Gv_iw_eq H hw ψ k
      simpa using hy ⟨g, hg, hk⟩
    have := sum_J' H hw ψ hφ hα hy' hj hJ1 hJ2
    rw [← map_smul, ← this, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Module.End.mul_apply, ← map_mul, H.cm _ a (hJ1 a ha).1 a' ha', map_mul, Module.End.mul_apply]
  | zero => simp
  | add a b _ _ ha hb => simp [Finset.sum_add_distrib, ha, hb]
  | smul c a _ ha => simp only [map_smul, ← Finset.smul_sum, ha, smul_comm c]

theorem hpoly_of_comp (H : DefiniteUnitaryGroup.FrameFacts F) {w : Pl E} (hw : conjPlace E w ≠ w) (ψ : DefiniteUnitaryGroup.Spl B N w)
    {σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)} (hσ : DefiniteUnitaryGroup.Comp (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) π ψ σ) {α : Fin N → ℂ}
    (hα : AutomorphicRepresentationsGL.HeckeM σ α) : HasHeckePolynomialAt C (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) π ψ (hpoly N (qw w) (cT w N α)) := by
  obtain ⟨g, φ, φ0, hφπ, hφ⟩ := hσ
  obtain ⟨y, y0, hy⟩ := hα.1
  refine ⟨φ y, hφπ y, fun e => ?_, fun u hu => ?_, cT w N α, fun j hj => heckeEigenvector_of_sum_representatives H hw ψ hφ hα hy hj, rfl⟩
  · rcases g.2.2 (LinearMap.ker φ) (fun k x hx => by
      obtain ⟨a, ha, rfl⟩ := DefiniteUnitaryGroup.exists_mem_Gv_iw_eq H hw ψ k
      rw [LinearMap.mem_ker, hφ a ha, LinearMap.mem_ker.1 hx, map_zero]) with e' | e'
    · exact y0 ((Submodule.eq_bot_iff _).1 e' y e)
    · exact φ0 (LinearMap.ker_eq_top.1 e')
  · rw [← hφ u hu.1, hy _ ((mem_integralGLSet_iff_mem_integralGL _).1 hu.2)]

theorem hpoly_uniq (H : DefiniteUnitaryGroup.FrameFacts F) (hπ : DefiniteUnitaryGroup.Irr (DefiniteUnitaryGroup.act (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ)) π)
    {w : Pl E} (hw : conjPlace E w ≠ w) (ψ : DefiniteUnitaryGroup.Spl B N w) {σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)}
    (hσ : DefiniteUnitaryGroup.Comp (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) π ψ σ) {α : Fin N → ℂ} (hα : AutomorphicRepresentationsGL.HeckeM σ α) {P : Polynomial ℂ}
    (h : HasHeckePolynomialAt C (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) π ψ P) : P = hpoly N (qw w) (cT w N α) := by
  obtain ⟨f, hf, f0, hK, t, ht, rfl⟩ := h
  simp only [hpoly]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  obtain ⟨J, hJ1, hJ2, hs⟩ := ht j hj
  rw [eig_unique H hπ hw ψ hσ hα hf hK hj hJ1 hJ2] at hs
  rw [smul_left_injective ℂ f0 hs]

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
