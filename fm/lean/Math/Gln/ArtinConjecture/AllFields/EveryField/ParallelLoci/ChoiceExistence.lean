import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.BlockChoiceDefs
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.PeriodRings
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.GaussPoints
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta
namespace ArtinAllFields.EF.ParallelLoci
open MC IsLocalRing
open Pat (OO)
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K}

theorem exists_coefficientField {W O : Type} [CommRing W] [IsScal p W] [I : Ints p W] [CommRing O] [s : IsScal p O] (c : W →+* O)
    (zp : ∀ a : ℤ_[p], ∃ w, I.e w = algebraMap ℚ_[p] _ a) : ∃ (C : Companions₂.CompleteFieldOverPadicComplex p) (_ : CharZero C) (_ : Algebra O C), (∀ a, ‖algebraMap O C a‖ ≤ 1) ∧
      (∀ a, algebraMap O C (c a) = algebraMap ℂ_[p] C (I.e a)) ∧
      ∀ N : LocalAtP.Num O C, ∃ ι : 𝕆 N.Λ →+* C, ArtinSoluble.L.IsPoint ι ∧ ∀ a : N.Λ, ι (algebraMap _ _ a) = a := by
  have : CharZero (𝕆 O) := charZero_of_injective_algebraMap (R := O) fun a b e => by
    have := congrArg (𝕆.coeff 0) e
    rw [← 𝕆.of_C, ← 𝕆.of_C, 𝕆.coeff_of, 𝕆.coeff_of] at this; simpa using this
  have m : (p : 𝕆 O) ∈ maximalIdeal _ := by rw [𝕆.maximalIdeal_eq, ← map_natCast (algebraMap O _)]; exact Ideal.mem_map_of_mem _ s.p_mem
  have pr : (maximalIdeal (𝕆 O)).IsPrincipal := by rw [𝕆.maximalIdeal_eq]; exact .map_ringHom _ inferInstance
  have : IsPrincipalIdealRing (𝕆 O) := (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (𝕆 O) _ (.head _) _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).2 pr
  have : IsDiscreteValuationRing (𝕆 O) := { not_a_field' := (Submodule.ne_bot_iff _).2 ⟨_, m, NeZero.ne _⟩ }
  obtain ⟨C, _, _, _, ι, _, _, _, _, le, e⟩ := exists_field I.e I.inj Ints.norm_le zp ((algebraMap O (𝕆 O)).comp c) m
  have ch : CharZero C := charZero_of_injective_algebraMap (algebraMap ℂ_[p] C).injective
  let al := (ι.comp (algebraMap O _)).toAlgebra
  have : FaithfulSMul O C := (faithfulSMul_iff_algebraMap_injective _ _).2 <| (injective_iff_map_eq_zero _).2 fun a z => by_contra fun ne => by
    obtain ⟨n, d⟩ := Ints.dvd_pow ne s.p_mem
    simpa [z, hp.out.ne_zero] using map_dvd (algebraMap O C) d
  have g (N : LocalAtP.Num O C) := exists_gauss (⟨ι, fun _ => rfl⟩ : 𝕆 O →ₐ[O] C) le N.Λ.val (NeZero.ne _) s.p_mem
    (by rw [map_natCast, ← map_natCast (algebraMap ℂ_[p] C), norm_algebraMap']; exact norm_p_lt)
  exact ⟨⟨C⟩, ch, al, fun _ => le _, e, g⟩

attribute [local instance] Zeta.ZetaKatzMeasure.wittAlg Zeta.ZetaKatzMeasure.witt_coef in
theorem Choice.nonempty (ord : Ordinary) (V : An.Block D 𝔫) : Nonempty (Choice V) := by
  obtain ⟨E, _, le⟩ : ∃ E : ArtinSoluble.L.PField p, FiniteDimensional ℚ_[p] E ∧ ∀ u : D.B.PrimesAboveP D.K.K, IntermediateField.normalClosure ℚ_[p] u.K (PadicAlgCl p) ≤ E :=
    ⟨⨆ u : D.B.PrimesAboveP D.K.K, IntermediateField.normalClosure ℚ_[p] u.K (PadicAlgCl p), inferInstance, fun u => le_iSup_of_le u le_rfl⟩
  obtain ⟨X, I, ew, ej⟩ := exists_scalars E
  obtain ⟨𝔱, rfl, hV, hj⟩ := exists_compatible_scalar_data X.j V fun u => (V.eqCompletion u).elim fun v h => by rw [h.2.1]; exact le v
  obtain rfl := eq_of_heq hV
  choose j h using fun u : D.B.PrimesAboveP D.K.K => exists_ringHom_periodRing (fun w => ⟨_, ew w⟩) (fun a => ⟨_, ej a⟩) (u.K.le_normalClosure.trans (le u))
  have := D.B.seven_le
  choose 𝔨 side _ using fun s => exists_globalChoices (B := D.B) s ⟨Nat.prime_two, Nat.prime_three⟩ (by simp; omega)
  obtain ⟨C, _, _, bd, const, gauss⟩ := exists_coefficientField (MC.const X.W (OO X.W)) fun a => ⟨_, ew (algebraMap _ _ a)⟩
  refine ⟨{
    W := X.W, witt := X.alg₀, fits := @Fits.mk _ _ _ _ _ _ X.alg₀ ew, fin := X.finite, big := ⟨j, h⟩, 𝔱, Φ_eq := rfl, j := fun u a => ?_, κ := id, side, C, le := bd, const, gauss
    𝔷 := ⟨ArtinSoluble.Z.K.Witt p, (ord p D.E D.K.odd).some, Bool, 𝔨, fun _ => Classical.arbitrary _⟩ }⟩
  obtain ⟨v, -, e, -⟩ := 𝔱.V.eqCompletion u
  have l := le v
  rw [← e] at l
  rw [hj u a ⟨a, E.le_normalClosure (l a.2.1), a.2.2⟩ rfl, ej]

end ArtinAllFields.EF.ParallelLoci
