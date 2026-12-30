import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Selmer.SplittingDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.SelmerLift.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Freeness.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.BlockMinors
noncomputable section
namespace ArtinSoluble.L.Rep.Rows
open R hiding Setting
open IsLocalRing Iwasawa R.Divides
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_gauss {A B : Type} [CommRing A] [CommRing B] [IsDomain B] (r : Reduction A B) (m : ℕ) (G : Type) [CommGroup G]
    [Finite G] : ∃ (C : Type) (_ : CommRing C) (f : MonoidAlgebra A G →+* C), f (algebraMap _ _ (r.u ^ m)) = 0 ∧
      (∀ t, r.π t ∉ (⊥ : PrimeSpectrum B).asIdeal → IsUnit (f (algebraMap _ _ t))) ∧
      ∀ z, f z = 0 → algebraMap _ _ (r.u ^ m) ∣ z := by
  obtain ⟨O, _, φ, h1, h2⟩ : ∃ (O : Type) (_ : CommRing O) (φ : A →+* O), (∀ a, φ a = 0 ↔ r.u ^ m ∣ a) ∧
      ∀ t, r.π t ∉ (⊥ : PrimeSpectrum B).asIdeal → IsUnit (φ t) :=
    ⟨_, _, (Ideal.Quotient.mk (.span {r.uO ⊥ ^ m})).comp (algebraMap _ _),
      fun a => (Ideal.Quotient.eq_zero_iff_dvd _ _).trans (r.pow_dvd_algebraMap_iff' ⊥ m a),
      fun t h => (r.isUnit_algebraMap ⊥ h).map (Ideal.Quotient.mk _)⟩
  have e (a) : MonoidAlgebra.mapRingHom G φ (algebraMap _ _ a) = algebraMap _ _ (φ a) := by simp
  refine ⟨_, inferInstance, MonoidAlgebra.mapRingHom G φ, by rw [e, (h1 _).2 dvd_rfl, map_zero],
    fun t h => e t ▸ (h2 t h).map _, fun z hz => ?_⟩
  choose w hw using fun g => (h1 (z.coeff g)).1 (by simpa using congr(($hz).coeff g))
  refine ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm w), ?_⟩
  rw [← Algebra.smul_def]
  exact MonoidAlgebra.ext (Finsupp.ext hw)

section
variable {D : R.Setting p} {S : Set (Place p)} [IsFiniteZpModule p (Cl D.K.toSubgroup S)] {U : OpenSubgroup (Cl D.K.toSubgroup S)}
  {A C : Type} [CommRing A] [CommRing C] {L : D.Layer} {Q : Finset D.Probe} {b : Bool}

theorem rk_pos (D : R.Setting p) : 0 < rk D := by
  have h : D.K.toSubgroup.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have : 2 ∣ D.K.toSubgroup.index := Selmer.two_dvd_index D.K_complex
  exact Nat.mul_pos hp.out.pos (by omega)

theorem isNilpotent_eta (f : Level A U →+* C) (h : IsNilpotent (p : C)) (g) :
    IsNilpotent (f (eta A b U g) - D.branch C b g) := by
  rw [eta_apply, map_mul, D.map_branch, ← sub_one_mul]
  refine (Commute.all _ _).isNilpotent_mul_right ?_
  obtain ⟨k, hk⟩ := IsFiniteZpModule.isPGroup U (toCl _ S g : Cl D.K.toSubgroup S)
  have e : f (levelChar A U (toCl _ S g)) ^ p ^ k = 1 := by
    rw [← map_pow, coe_levelChar]; simp [hk, ← MonoidAlgebra.one_def]
  generalize f _ = a at e
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out (a - 1) 1 k
  rw [sub_add_cancel, e, one_pow] at hr
  refine .of_pow (m := p ^ k) ?_
  convert (Commute.all _ (-((a - 1) * r))).isNilpotent_mul_right h using 1
  linear_combination -hr

theorem minor_eq [Fintype (D.GK ⧸ L.sub)] (hU : ∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) (z : Q → Q ⊕ Q → D.GK ⧸ L.sub → A) (J) :
    minor b U (ofRows (L := L) z) J = complementaryMinor (.of fun q => Free.blk (eta A b U) (z q)) (Charts.sel J) := by
  refine congrArg (complementaryMinor · _) (funext₂ fun i j => (Fintype.sum_equiv (ι := D.GK ⧸ L.sub) (κ := L.Gal) (Equiv.refl _) _ _ fun g => ?_).symm)
  rw [Algebra.smul_def, eta_congr hU (g := g.out) (h := L.lift g) (g.out_eq.trans (L.toGal_lift g).symm)]
  cases j <;> rfl

theorem exists_allowed {Al} (hA : Cube.Allowed D Al) (hQ : L.Splits Q) (hU : ∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U)
    (h : ∀ w ∈ S, w ∉ Al → ∀ g ∈ w.I, cl D.K S g ∈ U) (hS : D.IsGoodModulus S) (hc : D.CStable S) :
    ∃ L₀ ∈ Cube.layers ⊤ Q Al, L ≤ L₀ ∧ ∀ g : D.GK, ↑g ∈ L₀.U → toCl _ S g ∈ U := by
  obtain ⟨M, -, hM⟩ := exists_layer (D := D) (toCl _ S) U fun w hw hb g hg =>
    have n : w ∉ S := fun h => hb (hS.good w h hw)
    ⟨toCl_inertia n hg, toCl_inertia (w := D.c • w)
      (fun k => n ((hS.stable.smul_mem_iff (D.N_le_K D.c_sq)).1 (mul_smul D.c D.c w ▸ hc _ k))) (by simpa using hg)⟩
  have le : L ≤ M := fun g hg => (hM ⟨g, L.le_K hg⟩).2 ⟨L.le_Kω hg, hU _ hg, hU _ (L.conj_mem _ D.conjugation_mem_conjugationFixedField g hg)⟩
  have k (w) (hw : w ∉ Al) (g : D.GK) (hg : ↑g ∈ w.I) : toCl _ S g ∈ U := by
    by_cases m : w ∈ S
    · exact cl_coe (S := S) g ▸ h w m hw g hg
    · exact toCl_inertia m hg ▸ one_mem _
  exact ⟨M, ⟨le_top, Layers.splits_of_le hQ le subset_rfl, fun w hw g hg => (hM ⟨g, D.Kω_le_K hg.2⟩).2
    ⟨hg.2, k w hw _ hg.1, k (D.c • w) (mt (hA.stable.smul_mem_iff D.conjugation_mem_conjugationFixedField).1 hw) _ (by simpa using hg.1)⟩⟩,
    le, fun g hg => ((hM g).1 hg).2.1⟩
end

end ArtinSoluble.L.Rep.Rows
