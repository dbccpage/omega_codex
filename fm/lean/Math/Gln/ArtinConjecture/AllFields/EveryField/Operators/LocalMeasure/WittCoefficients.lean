import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalDefs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.HahnBanachIngleton
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel.Dual
noncomputable section
open IsLocalRing
namespace ArtinAllFields.EF.Op.WittRing
open ArtinSoluble.L.Loc
variable {p : ℕ} [Fact p.Prime]

instance dvr : IsDiscreteValuationRing (Witt p) := inferInstanceAs (IsDiscreteValuationRing (ArtinSoluble.Z.WittSubring p))
instance loc : IsLocalRing (Witt p) := inferInstance
instance noeth : IsNoetherianRing (Witt p) := inferInstance
instance completeSpace : CompleteSpace (Witt p) := inferInstanceAs (CompleteSpace (ArtinSoluble.Z.WittSubring p))

theorem irreducible : Irreducible (p : Witt p) := ArtinSoluble.Z.WittSubring.irreducible
theorem max_eq : maximalIdeal (Witt p) = .span {(p : Witt p)} := irreducible.maximalIdeal_eq
theorem norm_le (x : Witt p) : ‖x.1‖ ≤ 1 := ArtinSoluble.Z.K.Witt.norm_le x
theorem dvd_iff {x : Witt p} : (p : Witt p) ∣ x ↔ ‖x.1‖ < 1 := ArtinSoluble.Z.WittSubring.dvd_iff
theorem mem_max {x : Witt p} : x ∈ maximalIdeal (Witt p) ↔ ‖x.1‖ < 1 := by rw [max_eq, Ideal.mem_span_singleton, dvd_iff]

theorem pow_dvd_iff {n : ℕ} {x : Witt p} : (p : Witt p) ^ n ∣ x ↔ ‖x.1‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  have lt := ArtinSoluble.Z.WittSubring.norm_p (p := p)
  refine ⟨fun h => (ArtinSoluble.Z.WittSubring.norm_le_of_dvd h).trans (norm_pow (p : ℂ_[p]) n).le, fun h => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨y, rfl⟩ := ih (h.trans (pow_le_pow_of_le_one (norm_nonneg _) lt.le n.le_succ))
    refine mul_dvd_mul_left _ (dvd_iff.2 (lt_of_le_of_lt ?_ lt))
    exact le_of_mul_le_mul_left (by simpa [pow_succ] using h) (pow_pos (norm_pos_iff.2 (NeZero.ne (p : ℂ_[p]))) n)

instance complete : IsAdicComplete (maximalIdeal (Witt p)) (Witt p) := by
  refine @IsAdicComplete.mk _ _ _ _ _ _ inferInstance ⟨fun f hf => ?_⟩
  simp only [SModEq.sub_mem, max_eq, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hf ⊢
  refine (ArtinSoluble.Z.K.Witt.spherical (p := p) (.range fun n => ((p : Witt p) ^ n, f n)) ?_).imp fun w h n => h _ ⟨n, rfl⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
  have i := irreducible (p := p)
  exact hf ((pow_dvd_pow_iff i.ne_zero i.1).1 h)

instance pComplete : ArtinSoluble.PComplete p (Witt p) := ⟨max_eq (p := p) ▸ complete⟩

instance alg : Algebra (Z2 p) (Witt p) :=
  (((algebraMap (PadicAlgCl p) ℂ_[p]).comp (Z2 p).subtype).codRestrict (Witt p) fun x => ArtinSoluble.L.Op.Ker.W2_le_witt ⟨x, x.2, rfl⟩).toAlgebra

@[simp] theorem coe_alg (x : Z2 p) : ((algebraMap (Z2 p) (Witt p) x : Witt p) : ℂ_[p]) = ((x : PadicAlgCl p) : ℂ_[p]) := rfl

instance agree : Agree p (Witt p) := ⟨fun _ _ e => Subtype.ext e⟩

theorem isPoint : ArtinSoluble.L.IsPoint (Witt p).subtype := ⟨1, ‖(p : ℂ_[p])‖, norm_nonneg _, ArtinSoluble.Z.WittSubring.norm_p, fun k a h => by
  rw [max_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_dvd_iff] at h
  rwa [one_mul]⟩

variable (Λ : Type) [CommRing Λ] [Algebra (Witt p) Λ]

theorem alg_alg [Algebra (Z2 p) Λ] [h : Agree p Λ] (z : Z2 p) : algebraMap (Witt p) Λ (algebraMap _ _ z) = algebraMap _ Λ z := (h.out _ _ rfl).symm

instance isLocalHom [IsLocalRing Λ] [ArtinSoluble.PComplete p Λ] : IsLocalHom (algebraMap (Witt p) Λ) := ⟨fun a u => notMem_maximalIdeal.1 fun h => by
  rw [max_eq, Ideal.mem_span_singleton] at h
  exact ArtinSoluble.PComplete.mem_maximalIdeal p Λ (isUnit_of_dvd_unit (map_natCast (algebraMap (Witt p) Λ) p ▸ map_dvd _ h) u)⟩

end ArtinAllFields.EF.Op.WittRing
