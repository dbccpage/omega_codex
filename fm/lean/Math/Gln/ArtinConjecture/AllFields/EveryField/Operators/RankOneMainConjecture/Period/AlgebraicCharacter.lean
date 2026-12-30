import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Places
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.WildCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.AlgebraicCharacterPeriod
open ArtinSoluble ArtinSoluble.L Filter Topology
open ArtinSoluble.C.Mix (fixedGrp)
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 600000 in
open ArtinSoluble.C.Rec.ClassFieldTheory₂ in
theorem hasWt_of {K : PField p} [FiniteDimensional ℚ_[p] K] (φ : K.fixingSubgroup →ₜ* ℂ_[p]ˣ) {μ : PadicAbsoluteGaloisGroup₂ p → (PadicHodge.Qp p)ˣ}
    (e : ∀ s : K.fixingSubgroup, algebraMap (PadicHodge.Qp p) ℂ_[p] (μ s) = φ s) {l : Emb p K → ℤ} (w : ∀ σ, ArtinSoluble.L.wt (onUnits φ) σ = (l σ : ℂ_[p])) (s : PadicAbsoluteGaloisGroup₂ p) :
    P.HasWt (P.logOf μ) s (l (s.toAlgHom.comp K.val)) := by
  obtain ⟨h, ψ, hψ⟩ := Fam.Hecke.isChar_of (f := fun s => φ s) (Units.continuous_val.comp φ.continuous) (by simp) e
  obtain ⟨X⟩ : Nonempty (ArtinSoluble.C.Rec.Model K) := inferInstance
  have := (X.eventually_eq_algebraicCharacterUnits_iff h (r := onUnits ψ) (k := fun τ => l (toEmb.symm τ)) fun g a m =>
    (onUnits_eq ψ ((ClassFieldTheory₃.Model.artin_eq_iff ⟨X.x, X.e, X.emb, X.eq⟩).2 (X.mem_R.1 m))).trans (hψ g)).1
    (((wt_eq_int_iff (onUnits φ) l).1 w).mono fun u q => Units.ext ((algebraMap (PadicHodge.Qp p) ℂ_[p]).injective (by
      rw [algebraicCharacterUnits_val, onUnits_apply, hψ, e]; simp only [Equiv.symm_apply_apply]; exact q))) s
  have q : ArtinSoluble.C.Rec.emb K s = toEmb (embeddingOfGalois K s) := rfl
  rw [q, Equiv.symm_apply_apply] at this
  exact (congrArg _ this).mp (h.hasWt K.fixingSubgroup_isOpen s)

variable {E : ImagQuad p} {F : Fld E} {S : F.Lev} (χ : Chars S.LevelClassGroup ℂ_[p]) {B : L.Base p}

def av (g : GQ) : ℂ_[p] := χ (cl F.G S.set (ofAbsGaloisRat p g))

variable (fixed : IsFixedField F.G) (fx : ∀ w ∈ S, w.IsFixed)
include fixed fx

theorem av_toGQ_eq_apply_cl (g : 𝔾 p) : av χ (toAbsoluteGalois p g) = χ (cl F.G S.set g) := by
  refine congrArg (fun c => (χ c).1) ?_
  by_cases m : g ∈ F.G
  · exact ((DeterminantLimit.fseq fixed (DeterminantLimit.stages_const fixed fx)).proPClassGroup_ofAbsGaloisRat (m := 0) ⟨g, m⟩).trans (cl_of_mem m).symm
  · exact (dif_neg (mt (FixedSeq.ofAbsGaloisRat_mem fixed).1 m)).trans (Eq.symm (dif_neg m))

theorem setSeq : Z.IsSetSeq S.set fun _ => {v | Place.ofQ p v ∈ S} := (DeterminantLimit.stages_const fixed fx).set

theorem isChar : Z.IsChar (fixedGrp F.K) {v | Place.ofQ p v ∈ S} (av χ) where
  cont := by
    rw [((toAbsoluteGalois p).continuous.isClosedMap.isQuotientMap (toAbsoluteGalois p).continuous toAbsGaloisRat_surjective).continuousOn_isOpen_iff (FixedSeq.isOpen_comap fixed)]
    refine ContinuousOn.mono (s := F.G) ?_ fun g => (FixedSeq.ofAbsGaloisRat_mem fixed).1
    exact continuousOn_iff_continuous_restrict.2 ((Units.continuous_val.comp (map_continuous (χ.comp S.toCl))).congr fun g =>
      ((av_toGQ_eq_apply_cl χ fixed fx g).trans (congrArg (fun c => (χ c).1) (cl_coe g))).symm)
  one := by rw [av, map_one, show cl F.G S.set 1 = 1 from (cl_coe 1).trans (map_one _), map_one, Units.val_one]
  mul a x b y := by rw [av, map_mul, cl_mul (K := F.G) x y, map_mul]; rfl
  unr v n i _ m := by rw [av, cl_eq_one_of_mem_I (S := S.set) (w := .ofQ p v) n (Place.ofAbsGaloisRat_mem_I_ofQ.2 m), map_one, Units.val_one]

theorem isAlg [ov : B.Over F.G] (int : ∀ c, IsIntegral (PadicAlgCl p) (χ c).1) {w : Bool → ℤ} {κ : GQ → ℤ} (hκ : ∀ g, κ (toAbsoluteGalois p g) = w (B.side g))
    (hw : ∀ (v : B.PrimesAboveP F.K) (σ : Emb p v.K), ArtinSoluble.L.wt (B.comp v.emb (χ.comp S.toCl)) σ = (w (side σ) : ℂ_[p])) : C.IsAlg B.toZ (fixedGrp F.K) (av χ) κ := by
  have (g : GQ) : ∃ u : (PadicHodge.Qp p)ˣ, algebraMap (PadicHodge.Qp p) ℂ_[p] u = av χ g := by
    obtain ⟨a, q⟩ := Z.PadicHeckeCharacter.exists_coe (int (cl F.G S.set (ofAbsGaloisRat p g)))
    exact ⟨.mk0 a fun z => (χ _).ne_zero (q.symm.trans (by rw [z, map_zero])), q⟩
  choose ν e using this
  have c := Z.PadicHeckeCharacter.char_coe (ν := fun g => (ν g).1) |>.1 (Z.PadicHeckeCharacter.char_congr (isChar χ fixed fx) fun g _ => (e g).symm)
  refine Z.PadicHeckeCharacter.isAlg_iff.2 ⟨FixedSeq.isOpen_comap fixed, fun g => ν g, { c with unr := by simp }, (toAbsGaloisRat_surjective (p := p)).forall.2 fun g => ?_, fun g _ => e g⟩
  obtain ⟨v, s, x, m, rfl⟩ : ∃ (v : B.PrimesAboveP F.K) (s : _), ∃ x ∈ F.K, g = B.dec₀ s * v.emb * x := ⟨_, B.pr_eq_iff_exists_mul.1 (B.pr F.K g).prime_of_embedding_eq⟩
  have := (hasWt_of ((χ.comp S.toCl).comp (B.loc F.K v.emb)) (μ := fun t => ν (toAbsoluteGalois p (B.dec v.emb t)))
    (fun t => (e _).trans ((av_toGQ_eq_apply_cl χ fixed fx _).trans (congrArg (fun c => (χ c).1) (cl_coe (B.loc F.K v.emb t))))) (l := fun σ => w (side σ)) (hw v) s).conj s
  have sd : B.side (B.dec₀ s * v.emb * x) = B.side (B.dec₀ s * v.emb) := decide_eq_decide.2 (B.E₀.toSubgroup.mul_mem_cancel_right (ov.le_E₀ m))
  rw [mul_inv_cancel, B.side_eq v.emb_mem] at this
  have cj (y : 𝔾 p) : cl F.G S.set (x * y * x⁻¹) = cl F.G S.set y := by
    by_cases h : y ∈ F.G
    · refine (cl_coe (K := F.G) (⟨x, m⟩ * ⟨y, h⟩ * ⟨x, m⟩⁻¹)).trans ?_
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, cl_of_mem]
    · exact (dif_neg (by rwa [F.G.mul_mem_cancel_right (F.G.inv_mem m), F.G.mul_mem_cancel_left m])).trans (Eq.symm (dif_neg h))
  rw [hκ, sd]
  refine this.congr (.of_forall fun t => congrArg P.padicLogarithm ((algebraMap (PadicHodge.Qp p) ℂ_[p]).injective ?_))
  rw [e, e, ← Fam.Hecke.toAbsoluteGalois_dec, av_toGQ_eq_apply_cl χ fixed fx, av_toGQ_eq_apply_cl χ fixed fx, ← cj (B.dec _ t)]
  exact congrArg (fun g => (χ (cl F.G S.set g)).1) (by simp [B.dec_apply, mul_assoc])

end ArtinAllFields.EF.MC.RankOneMainConjecture.AlgebraicCharacterPeriod
