import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.Statement
import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.BaseMap
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.FiniteOrderPointSelection
open ArtinGalois.Fam ArtinSoluble ArtinSoluble.Iwasawa
open DworkFamily.St (Fld Qb Zb Ql)

set_option maxHeartbeats 800000

theorem iwasawaAlgebraMap_push {O G H : Type} [CommRing O] [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]
    (φ : G →* H) (hφ : Continuous φ) (x : Iwasawa O G) :
    iwasawaAlgebraMap (RingHom.id O) φ hφ x = push O ⟨φ, hφ⟩ x := by
  simp only [iwasawaAlgebraMap, RingHom.comp_apply, mapCoeff_id]
  rfl

theorem diag_surj (O : Type) [CommRing O] (m f : ℕ) [NeZero f] : Function.Surjective (ArtinGalois.FA.diag O m f) := by
  intro x
  refine ⟨MvPowerSeries.rename (fun i : Fin m => (i, (0 : ZMod f))) x, ?_⟩
  simp only [ArtinGalois.FA.diag]
  rw [MvPowerSeries.rename_rename]
  exact MvPowerSeries.rename_id_apply x

variable {B : ArtinGalois.Fam.Base} {D : Datum B} {c : Coef B}

theorem aug_ker [PComplete B.p c.O] {m N : ℕ} (e : Iwasawa c.O (Multiplicative (Fin m → ℤ_[B.p])) →+* Ql B.p)
    (hz : ∀ z : Multiplicative (Fin m → ℤ_[B.p]), e (of c.O z) ^ (B.p ^ N) = 1) :
    ∃ V0 : OpenSubgroup (Multiplicative (Fin m → ℤ_[B.p])), ∀ x, proj V0 x = 0 → e x = 0 := by
  let S0 : Subgroup (Multiplicative (Fin m → ℤ_[B.p])) := ((powMonoidHom (B.p ^ N) : (Multiplicative (Fin m → ℤ_[B.p])) →* (Multiplicative (Fin m → ℤ_[B.p])))).range
  have hopen : IsOpen (S0 : Set (Multiplicative (Fin m → ℤ_[B.p]))) := by
    have : (S0 : Set (Multiplicative (Fin m → ℤ_[B.p]))) = Multiplicative.toAdd ⁻¹' ⋂ i, {v | ‖v i‖ ≤ (B.p : ℝ) ^ (-(N : ℤ))} := by
      ext g
      simp only [S0, MonoidHom.coe_range, Set.mem_range, powMonoidHom_apply, Set.mem_preimage, Set.mem_iInter,
        Set.mem_ofPred_eq]
      simp only [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨y, rfl⟩ i
        exact ⟨Multiplicative.toAdd y i, by simp [nsmul_eq_mul]⟩
      · intro hg
        choose u hu using hg
        refine ⟨Multiplicative.ofAdd u, Multiplicative.toAdd.injective (funext fun i => ?_)⟩
        simp [nsmul_eq_mul, hu i]
    rw [this]
    refine IsOpen.preimage continuous_toAdd (isOpen_iInter_of_finite fun i => ?_)
    show IsOpen ((fun v : Fin m → ℤ_[B.p] => v i) ⁻¹' {x : ℤ_[B.p] | ‖x‖ ≤ (B.p : ℝ) ^ (-(N : ℤ))})
    refine IsOpen.preimage (continuous_apply i) ?_
    have := IsUltrametricDist.isOpen_closedBall (0 : ℤ_[B.p]) (r := (B.p : ℝ) ^ (-(N : ℤ)))
      (zpow_ne_zero _ (Nat.cast_ne_zero.2 B.fp.out.ne_zero))
    simpa [Metric.closedBall, dist_zero_right] using this
  let V0 : OpenSubgroup (Multiplicative (Fin m → ℤ_[B.p])) := ⟨S0, hopen⟩
  have hker : augIdeal c.O (V0 : Set (Multiplicative (Fin m → ℤ_[B.p]))) ≤ RingHom.ker e := augIdeal_le.2 (by
    rintro _ ⟨v, rfl⟩
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero, powMonoidHom_apply, map_pow, map_pow]
    exact hz v)
  refine ⟨V0, fun x hx => hker (mem_augIdeal_iff.2 fun V hV => by
    rw [← transition_proj (U := V0) (V := V) hV, hx, map_zero])⟩


theorem dense_fin (hO : CoefficientRingProperties) (hd : FinOrderCharsZariskiDense) (m : ℕ) (h : Iwasawa c.O (Multiplicative (Fin m → ℤ_[B.p])))
    (hh : h ≠ 0) : ∃ (e : Iwasawa c.O (Multiplicative (Fin m → ℤ_[B.p])) →+* Ql B.p) (N : ℕ),
      (∀ o : c.O, e (algebraMap c.O _ o) = o) ∧ e h ≠ 0 ∧
      (∀ z : Multiplicative (Fin m → ℤ_[B.p]), e (of c.O z) ^ (B.p ^ N) = 1) ∧
      ∃ V0 : OpenSubgroup (Multiplicative (Fin m → ℤ_[B.p])), ∀ x, proj V0 x = 0 → e x = 0 := by
  haveI := ArtinGaloisProofs.F9_germ.coefficientRing_padicComplete hO c
  unfold FinOrderCharsZariskiDense at hd
  obtain ⟨e, heO, heg, heh⟩ := (hd B c m).1 h hh
  have hfo : ∀ g : Multiplicative (Fin m → ℤ_[B.p]), ∃ k : ℕ, 0 < k ∧ e (ArtinSoluble.Iwasawa.of c.O g) ^ k = 1 :=
    fun g => isOfFinOrder_iff_pow_eq_one.1 (heg g)
  have hk := ArtinGaloisProofs.F9_germ.ker_open (p := B.p) (O := c.O) (r := m) (L := Ql B.p) (ArtinGaloisProofs.F9_germ.isUnit_natCast_coef_of_not_dvd hO c) e hfo
  obtain ⟨N, hN⟩ := hk
  have hz : ∀ z : Multiplicative (Fin m → ℤ_[B.p]), e (of c.O z) ^ (B.p ^ N) = 1 := fun g => by
    rw [← map_pow, ← map_pow, show g ^ B.p ^ N = Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ N • Multiplicative.toAdd g) by
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ofAdd_nsmul]; rfl]
    exact hN _
  exact ⟨e, N, heO, heh, hz, aug_ker e hz⟩

theorem char_G (hO : CoefficientRingProperties) (hd : FinOrderCharsZariskiDense) {G : Type} [CommGroup G] [TopologicalSpace G] {m : ℕ}
    (φ : G ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) {h : Iwasawa c.O G} (hh : h ≠ 0) :
    ∃ (ε : Iwasawa c.O G →+* Ql B.p) (N : ℕ), (∀ o : c.O, ε (algebraMap c.O _ o) = o) ∧ ε h ≠ 0 ∧
      (∀ w : G, ε (of c.O w) ^ (B.p ^ N) = 1) ∧
      ∃ U0 : OpenSubgroup G, ∀ x : Iwasawa c.O G, proj U0 x = 0 → ε x = 0 := by
  obtain ⟨φc, hφc⟩ : ∃ φc : G →ₜ* Multiplicative (Fin m → ℤ_[B.p]), ∀ g, φc g = φ g :=
    ⟨{ toMonoidHom := φ.toMulEquiv.toMonoidHom, continuous_toFun := φ.continuous }, fun _ => rfl⟩
  obtain ⟨ψc, hψc⟩ : ∃ ψc : Multiplicative (Fin m → ℤ_[B.p]) →ₜ* G, ∀ g, ψc g = φ.symm g :=
    ⟨{ toMonoidHom := φ.symm.toMulEquiv.toMonoidHom, continuous_toFun := φ.symm.continuous }, fun _ => rfl⟩
  have hinv : ∀ x : Iwasawa c.O G, push c.O ψc (push c.O φc x) = x := fun x => by
    rw [push_push]
    convert push_id x
    ext g
    show ψc (φc g) = g
    rw [hφc, hψc]
    exact φ.symm_apply_apply g
  have hh' : push c.O φc h ≠ 0 := fun h0 => hh (by rw [← hinv h, h0, map_zero])
  obtain ⟨e, N, heO, heh, hz, V0, hV0⟩ := dense_fin hO hd m _ hh'
  refine ⟨e.comp (push c.O φc).toRingHom, N, fun o => ?_, heh, fun w => ?_, ?_⟩
  · show e (push c.O φc (algebraMap c.O _ o)) = o
    rw [AlgHom.commutes]
    exact heO o
  · show e (push c.O φc (of c.O w)) ^ _ = 1
    rw [push_of]
    exact hz (φc w)
  · obtain ⟨U, hU⟩ := exists_level φc V0
    refine ⟨U, fun x hx => hV0 _ ?_⟩
    show proj V0 (push c.O φc x) = 0
    rw [proj_push φc U V0 hU, hx, map_zero]

theorem char_W (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hd : FinOrderCharsZariskiDense) {h : WeightIwasawaAlgebra D c} (hh : h ≠ 0) :
    ∃ (ε : WeightIwasawaAlgebra D c →+* Ql B.p) (N : ℕ), (∀ o : c.O, ε (algebraMap c.O _ o) = o) ∧ ε h ≠ 0 ∧
      (∀ w : WeightGroup D, ε (of c.O w) ^ (B.p ^ N) = 1) ∧
      ∃ U0 : OpenSubgroup (WeightGroup D), ∀ x : WeightIwasawaAlgebra D c, proj U0 x = 0 → ε x = 0 := by
  obtain ⟨⟨m, ⟨φ⟩⟩, -⟩ := hS B D c
  exact char_G hO hd φ hh

end ArtinGaloisProofs.FiniteOrderPointSelection
