import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.MatrixValuationTorsion
import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped WithZero
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.ExtendedLevelNeat
open ArtinGalois.Fam

def iF {B : Base} (D : Datum B) : 𝓞 D.F →+* D.K :=
  (IntermediateField.inclusion D.hFK).toRingHom.comp (algebraMap (𝓞 D.F) D.F)

theorem val_compl {K : DworkFamily.St.Fld} [NumberField K] (w : RamanujanSelberg.Pl K) (a : K) :
    Valued.v (algebraMap K (w.adicCompletion K) a) = w.valuation K a :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w a

theorem valued_toKw_eq_valuation {B : Base} (D : Datum B) (w : RamanujanSelberg.Pl D.K) (x : 𝓞 D.F) :
    Valued.v (baseToCompletion w (x : D.F)) = w.valuation D.K (iF D x) := val_compl w _

theorem nn_small {B : Base} (D : Datum B) (w : RamanujanSelberg.Pl D.K)
    (hw : ∀ k ∈ Ucg (D := D) w, ∀ m : ℕ, 0 < m → k ^ m = 1 → k = 1)
    {ζ : D.K} (hζ : IsPrimitiveRoot ζ B.p) :
    ∀ x ∈ D.nn, w.valuation D.K (iF D x) < w.valuation D.K (ζ - 1) := by
  intro x hx
  by_contra hlt
  push Not at hlt
  have hp0 : B.p ≠ 0 := B.fp.out.ne_zero
  have inj := (algebraMap D.K (w.adicCompletion D.K)).injective
  obtain ⟨z, hzdef⟩ : ∃ z, z = algebraMap D.K (w.adicCompletion D.K) ζ := ⟨_, rfl⟩
  have hzp : z ^ B.p = 1 := by rw [hzdef, ← map_pow, hζ.pow_eq_one, map_one]
  have hz1 : z ≠ 1 := by
    rw [hzdef, Ne, ← map_one (algebraMap D.K (w.adicCompletion D.K)), inj.eq_iff]
    exact hζ.ne_one B.fp.out.one_lt
  have hz0 : z ≠ 0 := by rintro h; rw [h, zero_pow hp0] at hzp; exact zero_ne_one hzp
  have hvz : Valued.v z = 1 := v_root_one Valued.v hp0 hzp
  have hvz' : Valued.v z⁻¹ = 1 := by rw [map_inv₀, hvz, inv_one]
  let k : GL (Fin D.N) (w.adicCompletion D.K) :=
    Units.map (Matrix.scalar (Fin D.N) : _ →+* Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)).toMonoidHom
      (Units.mk0 z hz0)
  have hke : ∀ i j, (k : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) i j = if i = j then z else 0 :=
    fun i j => by
      show (Matrix.scalar (Fin D.N) z) i j = _
      rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  have hke' : ∀ i j, ((k⁻¹ : GL (Fin D.N) (w.adicCompletion D.K)) : Matrix (Fin D.N) (Fin D.N) _) i j =
      if i = j then z⁻¹ else 0 := fun i j => by
    show (Matrix.scalar (Fin D.N) z⁻¹) i j = _
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  have hkp : k ^ B.p = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    show (Matrix.scalar (Fin D.N) z) ^ B.p = 1
    rw [← map_pow, hzp, map_one]
  have hN : 0 < D.N := B.fp.out.pos
  have hk1 : k ≠ 1 := by
    intro h
    have h2 : (k : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) ⟨0, hN⟩ ⟨0, hN⟩ =
        ((1 : GL (Fin D.N) (w.adicCompletion D.K)) : Matrix (Fin D.N) (Fin D.N) _) ⟨0, hN⟩ ⟨0, hN⟩ := by rw [h]
    rw [hke, if_pos rfl, Units.val_one, Matrix.one_apply_eq] at h2
    have this := h2
    exact hz1 this
  refine hk1 (hw k ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ B.p B.fp.out.pos hkp)
  · rw [hke]; split_ifs
    · exact hvz.le
    · simp
  · rw [hke']; split_ifs
    · exact hvz'.le
    · simp
  · by_cases hij : i = j
    · refine ⟨x, hx, ?_⟩
      rw [hke, if_pos hij, if_pos hij, valued_toKw_eq_valuation, hzdef, ← map_one (algebraMap D.K (w.adicCompletion D.K)), ← map_sub,
        val_compl]
      exact hlt
    · refine ⟨0, D.nn.zero_mem, ?_⟩
      rw [hke, if_neg hij, if_neg hij, sub_zero, map_zero]
      exact zero_le


theorem val_lt_up {K K' : DworkFamily.St.Fld} [NumberField K] [NumberField K'] (h : K ≤ K') (w' : RamanujanSelberg.Pl K') {a b : K}
    (hab : (AutomorphicTensorProduct.und h w').valuation K a < (AutomorphicTensorProduct.und h w').valuation K b) :
    w'.valuation K' (AutomorphicRepresentationsGL.incl h a) < w'.valuation K' (AutomorphicRepresentationsGL.incl h b) := by
  let _ := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have : w'.asIdeal.LiesOver (AutomorphicTensorProduct.und h w').asIdeal := ⟨((AutomorphicTensorProduct.placeBelow_eq_iff₃ h w' _).1 rfl).symm⟩
  have ea := HeightOneSpectrum.valuation_liesOver K' (AutomorphicTensorProduct.und h w') w' a
  have eb := HeightOneSpectrum.valuation_liesOver K' (AutomorphicTensorProduct.und h w') w' b
  have he : (AutomorphicTensorProduct.und h w').asIdeal.ramificationIdx' w'.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal (AutomorphicTensorProduct.und h w').ne_bot
  obtain ⟨e, he'⟩ : ∃ e, (AutomorphicTensorProduct.und h w').asIdeal.ramificationIdx' w'.asIdeal = e + 1 :=
    ⟨(AutomorphicTensorProduct.und h w').asIdeal.ramificationIdx' w'.asIdeal - 1, by omega⟩
  show w'.valuation K' (algebraMap K K' a) < w'.valuation K' (algebraMap K K' b)
  rw [← ea, ← eb, he']
  exact pow_lt_pow_s hab e

theorem nn_up {B : Base} (D D' : Datum B) (hF : D.F ≤ D'.F) (hK : D.K ≤ D'.K)
    (hnn : D'.nn = D.nn.map (RingOfIntegers.mapRingHom (IntermediateField.inclusion hF).toRingHom))
    (w' : RamanujanSelberg.Pl D'.K) {c : D.K}
    (hs : ∀ x ∈ D.nn, (AutomorphicTensorProduct.und hK w').valuation D.K (iF D x) < (AutomorphicTensorProduct.und hK w').valuation D.K c) :
    ∀ x ∈ D'.nn, w'.valuation D'.K (iF D' x) < w'.valuation D'.K (AutomorphicRepresentationsGL.incl hK c) := by
  have hc0 : 0 < w'.valuation D'.K (AutomorphicRepresentationsGL.incl hK c) :=
    lt_of_le_of_lt zero_le (val_lt_up hK w' (hs 0 D.nn.zero_mem))
  intro x hx
  rw [hnn] at hx
  change x ∈ Submodule.span _ _ at hx
  refine Submodule.span_induction (p := fun y _ => w'.valuation D'.K (iF D' y) < w'.valuation D'.K (AutomorphicRepresentationsGL.incl hK c))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y, hy, rfl⟩
    have e : iF D' (RingOfIntegers.mapRingHom (IntermediateField.inclusion hF).toRingHom y) = AutomorphicRepresentationsGL.incl hK (iF D y) :=
      rfl
    rw [e]; exact val_lt_up hK w' (hs y hy)
  · simpa using hc0
  · intro a b _ _ ha hb
    rw [map_add]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  · intro a y _ hy
    rw [smul_eq_mul, map_mul, Valuation.map_mul]
    have ha : w'.valuation D'.K (iF D' a) ≤ 1 := by
      have e : iF D' a = algebraMap (𝓞 D'.K) D'.K
        (RingOfIntegers.mapRingHom (IntermediateField.inclusion D'.hFK).toRingHom a) := rfl
      rw [e]; exact HeightOneSpectrum.valuation_le_one w' _
    exact lt_of_le_of_lt (mul_le_mul' ha le_rfl) (by rwa [one_mul])

theorem tors_free {B : Base} (D : Datum B) (w : RamanujanSelberg.Pl D.K) {ζ : D.K} (hζ : IsPrimitiveRoot ζ B.p)
    (hpw : (B.p : 𝓞 D.K) ∈ w.asIdeal)
    (hs : ∀ x ∈ D.nn, w.valuation D.K (iF D x) < w.valuation D.K (ζ - 1)) :
    ∀ k ∈ Ucg (D := D) w, ∀ m : ℕ, 0 < m → k ^ m = 1 → k = 1 := by
  intro k hk m hm hkm
  have : Fact B.p.Prime := B.fp
  have inj := (algebraMap D.K (w.adicCompletion D.K)).injective
  have hζ' : IsPrimitiveRoot (algebraMap D.K (w.adicCompletion D.K) ζ) B.p := hζ.map_of_injective inj
  have hc : Valued.v (algebraMap D.K (w.adicCompletion D.K) ζ - 1) = w.valuation D.K (ζ - 1) := by
    rw [← map_one (algebraMap D.K (w.adicCompletion D.K)), ← map_sub, val_compl]
  have hch : ∀ n : ℕ, n ≠ 0 → (n : w.adicCompletion D.K) ≠ 0 := fun n hn => by
    rw [← map_natCast (algebraMap D.K (w.adicCompletion D.K))]
    exact (map_ne_zero_iff _ inj).2 (Nat.cast_ne_zero.2 hn)
  have hp1 : Valued.v (B.p : w.adicCompletion D.K) < 1 := by
    rw [← map_natCast (algebraMap D.K (w.adicCompletion D.K)), val_compl,
      ← map_natCast (algebraMap (𝓞 D.K) D.K), HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hpw
  have hc1 : Valued.v (algebraMap D.K (w.adicCompletion D.K) ζ - 1) ≤ 1 :=
    (Valuation.map_sub _ _ _).trans (max_le (le_of_eq (v_root_one _ B.fp.out.ne_zero hζ'.pow_eq_one))
      (le_of_eq (map_one _)))
  have hcp := zeta_bound Valued.v hζ'
  have hc0 : 0 < Valued.v (algebraMap D.K (w.adicCompletion D.K) ζ - 1) := by
    rw [hc]; exact lt_of_le_of_lt zero_le (hs 0 D.nn.zero_mem)
  have hX : nrm Valued.v ((k : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) - 1) <
      Valued.v (algebraMap D.K (w.adicCompletion D.K) ζ - 1) := by
    refine nrm_lt _ hc0 fun i j => ?_
    obtain ⟨x, hx, hle⟩ := hk.2.2 i j
    rw [Matrix.sub_apply, Matrix.one_apply]
    refine lt_of_le_of_lt hle ?_
    rw [hc, valued_toKw_eq_valuation]; exact hs x hx
  have hX0 := no_tors Valued.v B.fp.out hch hp1 hc1 hcp m _ hX hm
    (by rw [add_sub_cancel, ← Units.val_pow_eq_pow_val, hkm, Units.val_one])
  apply Units.ext; rw [Units.val_one]; exact sub_eq_zero.1 hX0

end ArtinGaloisProofs.ExtendedLevelNeat
