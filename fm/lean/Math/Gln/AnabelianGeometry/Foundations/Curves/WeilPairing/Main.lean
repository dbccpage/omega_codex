import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilPairing.SkewSymmetric

noncomputable section
open Classical

namespace PadicSections.G.ArtinSchreierPicard
open PadicSections.B PadicSections.G.ProLSectionsOverRationals PadicSections.G.WeilPairingTateCoordinates PadicSections.G.WeilPairingPart01 Matrix

theorem weilPairing_exists_tateMod_lift_of_torsion {l : ℕ} [hl : Fact l.Prime] {K F : Type} [Field K] [Field F] [Algebra K F]
    (hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}) [IsAlgClosed K] (hF : IsFunField K F) (T : PicardTorsionBasis l K F)
    (y : PicardZero K F) (hy : (l ^ 1) • y = 0) : ∃ t : TateMod K F l, t.1 1 = y := by
  have h1 : (l ^ 1) • io y = 0 := by rw [← map_nsmul, hy, map_zero]
  obtain ⟨v, hv⟩ := T.rng (io y) 1 h1
  have hi : ∀ i, ‖(l : ℚ_[l]) * v i‖ ≤ 1 := by
    intro i
    have h0 : T.b ((l ^ 1) • v) = 0 := by rw [map_nsmul, hv, h1]
    have h := (T.ker _).1 h0 i
    rwa [coe_smul, Nat.cast_pow, pow_one] at h
  obtain ⟨u, hu⟩ : ∃ u : Fin T.w → ℤ_[l], ∀ i, (u i : ℚ_[l]) = l * v i := ⟨fun i => ⟨_, hi i⟩, fun i => rfl⟩
  refine ⟨ps hDeg hF T u, io_injective₅ ?_⟩
  rw [ps_apply, ← hv]
  congr 1
  funext i
  rw [q, hu, pow_one, mul_div_cancel_left₀ _ lne]

theorem WP_of (hTM : TM) (hPairStatement : PadicSections.V.WeilPairingExists₂.{0}) (hLev : PadicSections.V.WeilPairingLevelCompat.{0})
    (hPerf : PadicSections.V.PairingPerfectCharZeroOrAlgOverFinite) (hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}) : WeilPairingOnPicardTorsion := by
  intro l _ k F _ _ _ _ T hsc hF hlk
  have hl : Fact l.Prime := inferInstance
  have hpos : ∀ n, 0 < l ^ n := fun n => pow_pos hl.out.pos n
  have hpnK : ∀ n, ((l ^ n : ℕ) : k) ≠ 0 := fun n => by rw [Nat.cast_pow]; exact pow_ne_zero _ hlk
  choose e he using fun n => hPairStatement k F hF (l ^ n) (hpos n) (hpnK n)
  obtain ⟨ζ, hζ, hζs⟩ := PadicSections.V.exists_compatible_primitiveRoots_prime_pow₂ hlk
  have hcomp := PadicSections.V.weilPairing_succ_pow_eq_on_tateMod hLev hF hlk e (fun n => (he n).1) (fun n => (he n).2)
  obtain ⟨Bz, hB⟩ := PadicSections.V.weilPairing_tateModule_matrix (phi hDeg hF T) (phi_basis hDeg hF T) e (fun n => (he n).2) ζ hζ hζs hcomp
  have hperf := hPerf k F hsc hF (l ^ 1) (hpos 1) (hpnK 1) (e 1) (he 1).1
  have hdet := PadicSections.V.isUnit_det_weilPairing_matrix (phi hDeg hF T) (phi_basis hDeg hF T) (e 1) (ζ 1) (hζ 1) Bz
    (fun x y => hB x y 1) hperf (weilPairing_exists_tateMod_lift_of_torsion hDeg hF T)
  have hsk := PadicSections.G.WeilPairingSkew.skew (phi hDeg hF T) e (fun n => (he n).2) ζ hζ Bz hB
  have hzi : Function.Injective (PadicSections.G.SectionDatumSenTheory.zc (l := l)) := by
    intro a b h
    exact Subtype.ext ((algebraMap ℚ_[l] ℂ_[l]).injective h)
  refine ⟨Bz.map PadicSections.G.SectionDatumSenTheory.zc, ?_, ?_, ?_⟩
  · rw [← Matrix.transpose_map, hsk, Matrix.map_neg _ (fun a => map_neg _ a)]
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff _ hzi).2 hdet.ne_zero
  · intro s g hs
    obtain ⟨M1, hM1, -⟩ := (hTM l k F T).1 T.w ((Pic.push s).comp T.b) (fun v hv => by
      rw [AddMonoidHom.comp_apply, (T.ker v).2 hv, map_zero])
    set P : Matrix (Fin T.w) (Fin T.w) ℚ_[l] → Prop := fun M => ∀ v, Pic.push s (T.b v) = T.b (M *ᵥ v)
      with hPdef
    have hex : ∃ M, P M := ⟨M1, fun v => hM1 v⟩
    have hM0 : P (epsilon P) := epsilon_spec hex
    have hint : ∀ i j, ‖epsilon P i j‖ ≤ 1 := by
      intro i j
      have h0 := hM0 (Pi.single j 1)
      rw [(T.ker _).2 (fun a => by by_cases h : a = j <;> simp [h]), map_zero] at h0
      have h := (T.ker _).1 h0.symm i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
    let Mz : Matrix (Fin T.w) (Fin T.w) ℤ_[l] := fun i j => ⟨epsilon P i j, hint i j⟩
    have hMz : Mz.map (fun x => (x : ℚ_[l])) = epsilon P := Matrix.ext fun _ _ => rfl
    have hacts := phi_acts hDeg hF T s Mz (by rw [hMz]; exact hM0)
    have : ∀ i, HasEnoughRootsOfUnity k (l ^ i) := fun i => ⟨⟨ζ i, hζ i⟩, rootsOfUnity.isCyclic _ _⟩
    set c : ℤ_[l] := ((cyclotomicCharacter k l g : ℤ_[l]ˣ) : ℤ_[l]) with hcdef
    have hc : ∀ n, ∃ cn : ℕ, ((cn : ℤ_[l]) - c) ∈ Ideal.span {(l : ℤ_[l]) ^ n} ∧ g (ζ n) = ζ n ^ cn := by
      intro n
      have : NeZero (l ^ n) := ⟨(hpos n).ne'⟩
      refine ⟨(PadicInt.toZModPow n c).val, ?_, cyclotomicCharacter.spec l g (ζ n) (hζ n).pow_eq_one⟩
      rw [PadicSections.V.mem_span_pow_iff_toZModPow_eq_zero, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    have heqv := PadicSections.V.weilPairing_matrix_galois_equivariant (phi hDeg hF T) e (fun n => (he n).2) ζ hζ Bz hB s g hs Mz hacts c hc
    have hmat := PadicSections.V.weil_transpose_mul_mul_eq_smul_of_dotProduct Mz Bz c heqv
    have hTm : T.m s = Mz.map PadicSections.G.SectionDatumSenTheory.zc := by
      show (epsilon P).map (algebraMap ℚ_[l] ℂ_[l]) = _
      exact Matrix.ext fun _ _ => rfl
    rw [hTm, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hmat]
    ext i j
    simp [ch, hcdef, map_mul]

end PadicSections.G.ArtinSchreierPicard
