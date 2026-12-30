import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.FourierCoefficients
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.HeckeCosets
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.DeligneSerreLifting
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.H
namespace MatrixExponentialEntries
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (Unif q)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
section grp
variable {G : Type} [Group G] {U : Subgroup G}
theorem out_mul (x : G) : x⁻¹ * (x : G ⧸ U).out ∈ U := QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
theorem val_out {ψ : G → ℂ} (hψ : ∀ u ∈ U, ∀ g, ψ (g * u) = ψ g) (x : G) : ψ (x : G ⧸ U).out = ψ x := by
  have e : (x : G ⧸ U).out = x * (x⁻¹ * (x : G ⧸ U).out) := by group
  rw [e, hψ _ (out_mul x)]
theorem sm (k : U) (x : G) : k • (QuotientGroup.mk x : G ⧸ U) = QuotientGroup.mk (k.1 * x) := rfl
theorem orbit_reps {ι : Type} [Fintype ι] {t : G} {r : ι → G}
    (h1 : ∀ g, (∃ k ∈ U, ∃ k' ∈ U, g = k * t * k') ↔ ∃ i, (r i)⁻¹ * g ∈ U)
    (h2 : ∀ i j, (r i)⁻¹ * r j ∈ U → i = j) (ψ : G → ℂ) (hψ : ∀ u ∈ U, ∀ g, ψ (g * u) = ψ g) :
    ∑ᶠ h ∈ MulAction.orbit U (t : G ⧸ U), ψ h.out = ∑ i, ψ (r i) := by
  have e : MulAction.orbit U (t : G ⧸ U) = ↑(Finset.univ.image fun i => (QuotientGroup.mk (r i) : G ⧸ U)) := by
    ext c
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨i, hi⟩ := (h1 (k.1 * t)).1 ⟨k.1, k.2, 1, U.one_mem, by simp⟩
      exact ⟨i, by rw [sm]; exact QuotientGroup.eq.2 hi⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨k, hk, k', hk', e⟩ := (h1 (r i)).2 ⟨i, by simp [U.one_mem]⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      rw [sm, e]
      refine QuotientGroup.eq.2 ?_
      simpa [mul_assoc] using hk'
  have inj : Function.Injective fun i => (QuotientGroup.mk (r i) : G ⧸ U) := fun i j h => h2 i j (QuotientGroup.eq.1 h)
  rw [e, finsum_mem_coe_finset, Finset.sum_image inj.injOn]
  exact Finset.sum_congr rfl fun i _ => val_out hψ _
theorem orbit_central {t : G} (h : ∀ k ∈ U, k * t = t * k) (ψ : G → ℂ) (hψ : ∀ u ∈ U, ∀ g, ψ (g * u) = ψ g) :
    ∑ᶠ x ∈ MulAction.orbit U (t : G ⧸ U), ψ x.out = ψ t := by
  have := orbit_reps (U := U) (t := t) (r := fun _ : Unit => t) (fun g => ⟨?_, ?_⟩) (fun _ _ _ => rfl) ψ hψ
  · simpa using this
  · rintro ⟨k, hk, k', hk', rfl⟩
    refine ⟨(), ?_⟩
    rw [h k hk, mul_assoc t, ← mul_assoc, inv_mul_cancel, one_mul]
    exact U.mul_mem hk hk'
  · rintro ⟨-, hi⟩
    exact ⟨1, U.one_mem, _, hi, by group⟩
theorem orbit_left {t u : G} (hu : u ∈ U) (ψ : G → ℂ) (hψ : ∀ u ∈ U, ∀ g, ψ (g * u) = ψ g) :
    ∑ᶠ x ∈ MulAction.orbit U (t : G ⧸ U), ψ (u * x.out) = ∑ᶠ x ∈ MulAction.orbit U (t : G ⧸ U), ψ x.out := by
  let k : U := ⟨u, hu⟩
  refine finsum_mem_eq_of_bijOn (fun x => k • x) ⟨?_, ?_, ?_⟩ ?_
  · rintro _ ⟨a, rfl⟩
    exact ⟨k * a, mul_smul _ _ _⟩
  · intro a _ b _ e
    exact smul_left_cancel k e
  · rintro _ ⟨a, rfl⟩
    refine ⟨k⁻¹ • (a • (t : G ⧸ U)), ⟨k⁻¹ * a, mul_smul _ _ _⟩, ?_⟩
    simp
  · intro x _
    have e : k • x = ((u * x.out : G) : G ⧸ U) := by
      conv_lhs => rw [← QuotientGroup.out_eq' x]
      rfl
    show _ = ψ (k • x).out
    rw [e, val_out hψ]
end grp
variable {F : Type} [Field F] [NumberField F]
theorem heckeDiagonal_one_eq {v : RamanujanSelberg.Pl F} (ϖ : (Fv F v)ˣ) : (RamanujanSelberg.blockScalarDiagonal 1 ϖ : GLv (Fin 2) v) = GT.diag ϖ 1 := Units.ext (by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RamanujanSelberg.blockScalarDiagonal, GT.diag])
theorem heckeDiagonal_two_eq {v : RamanujanSelberg.Pl F} (ϖ : (Fv F v)ˣ) : (RamanujanSelberg.blockScalarDiagonal 2 ϖ : GLv (Fin 2) v) = dd ϖ ϖ := Units.ext (by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RamanujanSelberg.blockScalarDiagonal, dd])
theorem dia_zero_eq_one {v : RamanujanSelberg.Pl F} (ϖ : (Fv F v)ˣ) : (RamanujanSelberg.blockScalarDiagonal 0 ϖ : GLv (Fin 2) v) = 1 := Units.ext (by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RamanujanSelberg.blockScalarDiagonal])
theorem local_mul_scalar_diagonal_comm {v : RamanujanSelberg.Pl F} (ϖ : (Fv F v)ˣ) (k : GLv (Fin 2) v) : k * dd ϖ ϖ = dd ϖ ϖ * k := Units.ext (by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dd, Matrix.mul_apply, Fin.sum_univ_two, mul_comm])
theorem tt_sum {v : RamanujanSelberg.Pl F} {ϖ : (Fv F v)ˣ} (hϖ : Unif v ϖ) (ψ : GLv (Fin 2) v → ℂ) (hψ : ∀ u ∈ RamanujanSelberg.KO v 2, ∀ g, ψ (g * u) = ψ g) :
    (∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v 2) ((RamanujanSelberg.blockScalarDiagonal 1 ϖ : GLv (Fin 2) v) : _ ⧸ RamanujanSelberg.KO v 2), ψ h.out) = TT v ϖ (MonoidHom.id _) ψ 1 := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  have : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  have h := (GT.sanCoset F v).2 ϖ hϖ
  have e := orbit_reps (U := RamanujanSelberg.KO v 2) (t := GT.diag ϖ 1) (r := fun i : Option (𝓞 F ⧸ v.asIdeal) =>
    i.elim (GT.diag 1 ϖ) fun b => GT.n (algebraMap (𝓞 F) (Fv F v) b.out) * GT.diag ϖ 1) (fun g => (h g).1) (fun i j => (h 1).2 i j) ψ hψ
  rw [heckeDiagonal_one_eq]
  refine e.trans ?_
  rw [Fintype.sum_option, TT, finsum_eq_sum_of_fintype, add_comm]
  simp only [Option.elim, one_mul, MonoidHom.id_apply]
  rfl
end MatrixExponentialEntries
theorem MatrixExponentialEntries.heckeCosets_holds : HkE := fun F _ _ v ϖ ψ hϖ hψ => by
  refine ⟨MatrixExponentialEntries.tt_sum hϖ ψ hψ, ?_, ?_, fun u hu => ?_⟩
  · rw [MatrixExponentialEntries.heckeDiagonal_two_eq]; exact MatrixExponentialEntries.orbit_central (fun k _ => MatrixExponentialEntries.local_mul_scalar_diagonal_comm ϖ k) ψ hψ
  · rw [MatrixExponentialEntries.dia_zero_eq_one]; exact MatrixExponentialEntries.orbit_central (fun k _ => by simp) ψ hψ
  · have h1 := MatrixExponentialEntries.tt_sum hϖ (fun x => ψ (u * x)) (fun k hk g => by rw [← mul_assoc, hψ k hk]) 
    have h2 := MatrixExponentialEntries.orbit_left (t := (RamanujanSelberg.blockScalarDiagonal 1 ϖ : AutomorphicComparison.GLv (Fin 2) v)) hu ψ hψ
    rw [← MatrixExponentialEntries.tt_sum hϖ ψ hψ, ← h2, h1]
    simp [TT]
end SolubleTowers.H
end
end
section
open NumberField
namespace SolubleTowers.H
theorem hkE : HkE := MatrixExponentialEntries.heckeCosets_holds
theorem infH : HolomorphicInfinitesimalCharacter := fun F _ _ _ k φ cb hol τ => by
  have h : (InfinitePlace.mk τ).IsReal := IsTotallyReal.isReal _
  rw [RamanujanSelberg.HasInfCharProductModel, dif_pos h]
  exact MatrixExponentialEntries.infAt hol cb _
end SolubleTowers.H
end
