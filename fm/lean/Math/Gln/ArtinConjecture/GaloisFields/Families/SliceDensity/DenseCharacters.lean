import Gln.ArtinConjecture.GaloisFields.Families.SliceDensity.Specialisation
import Gln.ArtinConjecture.GaloisFields.Families.SliceDensity.RootsOfUnity
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.FiniteOrderCharacters
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.TensorProducts
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.ExtensionOfPoints
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinSoluble ArtinGalois.Fam ArtinGaloisProofs.F8R_O
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.SliceExistenceAndDensity
variable {B : Base}

theorem pcO (hO : CoefficientRingProperties) (c : Coef B) : PComplete B.p c.O ∧ IsPrincipalIdealRing c.O ∧ PComplete B.p c.WW := by
  obtain ⟨⟨_, hdO, hcO, -, huO, -, ⟨_, hdW, hcW, hmW, -, -⟩⟩, -⟩ := hO B c
  have hp : ¬ IsUnit (B.p : c.O) := fun hu => (ArtinGaloisProofs.F8_zero.norm_p_lt c).ne ((huO _).1 hu)
  have := hcO
  have := hcW
  refine ⟨PComplete.of_mem (IsLocalRing.maximalIdeal c.O) ((IsLocalRing.mem_maximalIdeal _).2 hp), inferInstance,
    PComplete.of_mem (IsLocalRing.maximalIdeal c.WW) ?_⟩
  rw [← hmW, show (B.p : c.WW) = oW c (B.p : c.O) from (map_natCast _ _).symm]
  exact Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 hp)

theorem compactO (c : Coef B) : CompactSpace c.O := by
  have := c.fin
  exact isCompact_iff_compactSpace.1 (compact_Oof c.Ep)

theorem inc_inj {c c' : Coef B} (h : c.Ep ≤ c'.Ep) : Function.Injective (Coef.inc h) := fun _ _ e =>
  Subtype.ext (congrArg (Subtype.val : c'.O → Ql B.p) e)

theorem inc_finite (hO : CoefficientRingProperties) {c c' : Coef B} (h : c.Ep ≤ c'.Ep) : (Coef.inc h).Finite := by
  classical
  have := c.fin
  obtain ⟨⟨_, hdO, hcO, -, huO, -⟩, -⟩ := hO B c
  have := hcO
  obtain ⟨π, hπ⟩ := exists_good c.Ep
  let I : Ideal c.O := Ideal.span {⟨π, hπ.mem⟩}
  have hI : IsAdicComplete I c.O := hπ.adic
  let _ := (Coef.inc h).toAlgebra
  show Module.Finite c.O c'.O
  have := compactO c'
  have hπ' : π ∈ c'.Ep := h (mem_Oof.1 hπ.mem).1
  obtain ⟨t, -, htf, ht⟩ := finite_cover_balls_of_compact (isCompact_univ (X := c'.O)) (norm_pos_iff.2 hπ.ne)
  have hH : IsHausdorff I c'.O := ⟨fun x hx => Subtype.ext (norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε hε => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hπ.lt_one
    refine le_trans ?_ hn.le
    obtain ⟨y, hy⟩ : ∃ y, Coef.inc h ((⟨π, hπ.mem⟩ : c.O) ^ n) * y = x := by
      have := SModEq.zero.1 (hx n)
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists] at this
      obtain ⟨y, -, hy⟩ := this
      exact ⟨y, (Algebra.smul_def _ _).symm.trans hy⟩
    rw [← hy, Subring.coe_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (mem_Oof.1 y.2).2).trans_eq ?_
    show ‖π ^ n‖ = _
    rw [norm_pow]))⟩
  refine ⟨?_⟩
  rw [← ArtinSoluble.CA.eq_top_of_complete I (Submodule.fg_span (R := c.O) htf) (eq_top_iff.2 fun x _ => ?_)]
  · exact Submodule.fg_span htf
  obtain ⟨o, ho, hxo⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  rw [← add_sub_cancel o x]
  refine Submodule.add_mem_sup (Submodule.subset_span ho) ?_
  have hn : ‖((x - o : c'.O) : Ql B.p)‖ ≤ ‖π‖ := by
    rw [Metric.mem_ball, dist_eq_norm] at hxo
    exact hxo.le
  have hy : ((x - o : c'.O) : Ql B.p) / π ∈ Oof B c'.Ep := mem_Oof.2 ⟨div_mem (mem_Oof.1 (x - o).2).1 hπ',
    by rw [norm_div]; exact div_le_one_of_le₀ hn (norm_nonneg _)⟩
  have e : x - o = (⟨π, hπ.mem⟩ : c.O) • (⟨_, hy⟩ : c'.O) := Subtype.ext (by
    show _ = π * _
    rw [mul_div_cancel₀ _ hπ.ne])
  rw [e]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial

section
variable {G1 G2 : Type} [CommGroup G1] [TopologicalSpace G1] [CommGroup G2] [TopologicalSpace G2]

def pr (μ : G1 →* (Ql B.p)ˣ) (ν : G2 →* (Ql B.p)ˣ) : (G1 × G2) →* (Ql B.p)ˣ :=
  μ.comp (MonoidHom.fst _ _) * ν.comp (MonoidHom.snd _ _)

omit [TopologicalSpace G1] [TopologicalSpace G2] in
theorem isOfFinOrder_prod_character {μ : G1 →* (Ql B.p)ˣ} {ν : G2 →* (Ql B.p)ˣ} (hμ : IsOfFinOrder μ) (hν : IsOfFinOrder ν) :
    IsOfFinOrder (pr μ ν) := by
  obtain ⟨a, ha, ha'⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
  obtain ⟨b, hb, hb'⟩ := isOfFinOrder_iff_pow_eq_one.1 hν
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨a * b, Nat.mul_pos ha hb, MonoidHom.ext fun g => ?_⟩
  show (μ g.1 * ν g.2) ^ (a * b) = 1
  have x1 : μ g.1 ^ a = 1 := DFunLike.congr_fun ha' g.1
  have x2 : ν g.2 ^ b = 1 := DFunLike.congr_fun hb' g.2
  rw [mul_pow, pow_mul, x1, one_pow, one_mul, mul_comm a, pow_mul, x2, one_pow]

theorem exists_spec_ne (hO : CoefficientRingProperties) (hd : FinOrderCharsZariskiDense) {c : Coef B} {d1 d2 : ℕ}
    (e1 : G1 ≃ₜ* Multiplicative (Fin d1 → ℤ_[B.p])) (e2 : G2 ≃ₜ* Multiplicative (Fin d2 → ℤ_[B.p]))
    {d : ℕ} (e : (G1 × G2) ≃ₜ* Multiplicative (Fin d → ℤ_[B.p])) {x : Iwasawa c.O (G1 × G2)} (hx : x ≠ 0) :
    ∃ h : Iwasawa c.O G2, h ≠ 0 ∧ ∀ ν : G2 →* (Ql B.p)ˣ, IsOfFinOrder ν → ∀ f : Iwasawa c.O G2 →+* Ql B.p,
      (∀ o : c.O, f (algebraMap c.O _ o) = o) → (∀ g, f (Iwasawa.of c.O g) = ν g) → f h ≠ 0 →
      ∃ μ : G1 →* (Ql B.p)ˣ, IsOfFinOrder μ ∧ ∀ F : Iwasawa c.O (G1 × G2) →+* Ql B.p,
        (∀ o : c.O, F (algebraMap c.O _ o) = o) → (∀ g, F (Iwasawa.of c.O g) = pr μ ν g) → F x ≠ 0 := by
  classical
  have := c.fin
  have : CharZero c.O := ⟨fun a b h => by simpa using congrArg Subtype.val h⟩
  obtain ⟨hpc, -, -⟩ := pcO hO c
  have := ArtinGaloisProofs.F8_zero.zpFinite e
  have := ArtinGaloisProofs.F8_zero.zpFinite e1
  have := ArtinGaloisProofs.F8_zero.zpFinite e2
  let P := Iwasawa.pushEquiv (A := c.O) e
  obtain ⟨ev, hev, hevg, hevx⟩ := (hd B c d).1 (P x) ((map_ne_zero_iff _ P.injective).2 hx)
  let F0 : Iwasawa c.O (G1 × G2) →+* Ql B.p := ev.comp P.toRingEquiv.toRingHom
  have hF0A : ∀ o : c.O, F0 (algebraMap c.O _ o) = o := fun o => (congrArg ev (P.commutes o)).trans (hev o)
  have hF0f : ∀ g, IsOfFinOrder (F0 (Iwasawa.of c.O g)) := fun g => by
    have : P (Iwasawa.of c.O g) = Iwasawa.of c.O (e g) := Iwasawa.push_of _ g
    show IsOfFinOrder (ev (P _))
    rw [this]; exact hevg _
  obtain ⟨θ, hθ, hθe⟩ := ArtinGaloisProofs.F8_zero.exists_fin_char (RingHom.id (Ql B.p)) e F0 hF0f
  obtain ⟨M, hM, hθM⟩ := isOfFinOrder_iff_pow_eq_one.1 hθ
  let μ : G1 →* (Ql B.p)ˣ := θ.comp (MonoidHom.inl G1 G2)
  have hμM : μ ^ M = 1 := MonoidHom.ext fun g => DFunLike.congr_fun hθM (g, 1)
  let S : Finset (Ql B.p) := (Polynomial.nthRoots M (1 : Ql B.p)).toFinset
  have : FiniteDimensional ℚ_[B.p] (IntermediateField.adjoin ℚ_[B.p] (S : Set (Ql B.p))) :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  let c2 : Coef B := ⟨c.Ep ⊔ IntermediateField.adjoin ℚ_[B.p] (S : Set (Ql B.p)), inferInstance⟩
  have hle : c.Ep ≤ c2.Ep := le_sup_left
  obtain ⟨hpc2, -, -⟩ := pcO hO c2
  have hval : ∀ g, ((μ g : Ql B.p)) ∈ Oof B c2.Ep := fun g => by
    have h1 : (μ g : Ql B.p) ^ M = 1 := by
      rw [← Units.val_pow_eq_pow_val, show μ g ^ M = 1 from DFunLike.congr_fun hμM g, Units.val_one]
    refine mem_Oof.2 ⟨(le_sup_right : IntermediateField.adjoin ℚ_[B.p] (S : Set (Ql B.p)) ≤ c2.Ep)
      (IntermediateField.subset_adjoin _ _ ?_), ?_⟩
    · simp [S, Polynomial.mem_nthRoots hM, h1]
    · exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hM.ne').1 (by rw [← norm_pow, h1, norm_one]))
  let μm : G1 →* c2.O :=
    { toFun := fun g => ⟨(μ g : Ql B.p), hval g⟩
      map_one' := Subtype.ext (by
        show ((μ 1 : (Ql B.p)ˣ) : Ql B.p) = (1 : Ql B.p)
        rw [map_one, Units.val_one])
      map_mul' := fun a b => Subtype.ext (by
        show ((μ (a * b) : (Ql B.p)ˣ) : Ql B.p) = (μ a : Ql B.p) * (μ b : Ql B.p)
        rw [map_mul, Units.val_mul]) }
  let μ2 : G1 →* c2.Oˣ := μm.toHomUnits
  have hμ2 : μ2 ^ M = 1 := MonoidHom.ext fun g => Units.ext (Subtype.ext (by
    show ((μ g : Ql B.p)) ^ M = 1
    rw [← Units.val_pow_eq_pow_val, show μ g ^ M = 1 from DFunLike.congr_fun hμM g, Units.val_one]))
  obtain ⟨Fs, hFsA, hFsG⟩ := exists_spec (H := G2) (Coef.inc hle) μ2 (ArtinGaloisProofs.F8_zero.isOpen_ker_of_pow e1 hM μ2 hμ2)
  let sw : (G1 × G2) →ₜ* (G2 × G1) := (ContinuousMonoidHom.snd G1 G2).prod (ContinuousMonoidHom.fst G1 G2)
  let Hc : Iwasawa c.O (G1 × G2) →+* Iwasawa c2.O G2 := Fs.comp (Iwasawa.push c.O sw).toRingHom
  have agree : ∀ (ν : G2 →* (Ql B.p)ˣ), IsOfFinOrder ν → ∀ f2 : Iwasawa c2.O G2 →+* Ql B.p,
      (∀ o : c2.O, f2 (algebraMap c2.O _ o) = o) → (∀ g, f2 (Iwasawa.of c2.O g) = ν g) →
      ∀ F : Iwasawa c.O (G1 × G2) →+* Ql B.p,
      (∀ o : c.O, F (algebraMap c.O _ o) = o) → (∀ g, F (Iwasawa.of c.O g) = pr μ ν g) → f2.comp Hc = F := by
    intro ν hν f2 hA hG F hFA hFG
    obtain ⟨N, hN, hNp⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_prod_character (isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM, hμM⟩) hν)
    have hcA : ∀ o : c.O, f2 (Hc (algebraMap c.O _ o)) = o := fun o => by
      show f2 (Fs (Iwasawa.push c.O sw (algebraMap c.O _ o))) = _
      rw [AlgHom.commutes, hFsA, hA]
      rfl
    have hcG : ∀ g : G1 × G2, f2 (Hc (Iwasawa.of c.O g)) = pr μ ν g := fun g => by
      show f2 (Fs (Iwasawa.push c.O sw (Iwasawa.of c.O g))) = _
      rw [Iwasawa.push_of, show sw g = (g.2, g.1) from rfl, hFsG, map_mul, hA, hG]
      show (ν g.2 : Ql B.p) * (μ g.1 : Ql B.p) = ((μ g.1 * ν g.2 : (Ql B.p)ˣ) : Ql B.p)
      rw [Units.val_mul, mul_comm]
    refine ArtinGaloisProofs.F8_zero.ringHom_ext_open (ArtinGaloisProofs.F8_zero.kerOpenSubgroup (pr μ ν) (ArtinGaloisProofs.F8_zero.isOpen_ker_of_pow e hN _ hNp))
      (fun g hg => ?_) (fun o => (hcA o).trans (hFA o).symm) fun g => (hcG g).trans (hFG g).symm
    show f2 (Hc (Iwasawa.of c.O g)) = 1
    rw [hcG, show pr μ ν g = 1 from hg, Units.val_one]
  let ν0 : G2 →* (Ql B.p)ˣ := θ.comp (MonoidHom.inr G1 G2)
  have hν0 : IsOfFinOrder ν0 :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM, MonoidHom.ext fun g => DFunLike.congr_fun hθM (1, g)⟩
  obtain ⟨f20, hf20A, hf20G⟩ := ArtinGaloisProofs.F8_zero.exists_char_hom (A' := c2.O) e2 ν0 hν0 (RingHom.id (Ql B.p))
    ((Oof B c2.Ep).subtype)
  have hg : Hc x ≠ 0 := fun hz => hevx (by
    have := agree ν0 hν0 f20 hf20A hf20G F0 hF0A fun g => by
      refine (hθe g).symm.trans ?_
      show (θ g : Ql B.p) = ((θ (g.1, 1) * θ (1, g.2) : (Ql B.p)ˣ) : Ql B.p)
      rw [← map_mul]
      congr 2
      simp
    show F0 x = 0
    rw [← this, RingHom.comp_apply, hz, map_zero])
  have : IsDomain (Iwasawa c2.O G2) := (Iwasawa.coords c2.O e2).toRingEquiv.toMulEquiv.isDomain _
  obtain ⟨h, hh, b, hb⟩ := ArtinGaloisProofs.F8_zero.exists_mul_eq (Iwasawa.mapCoeff G2 (Coef.inc hle))
    (finite_mapCoeff e2 (inc_finite hO hle)) (Hc x) hg
  refine ⟨h, fun h0 => hh (by rw [h0, map_zero]), fun ν hν f hfA hfG hfh => ?_⟩
  refine ⟨μ, isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM, hμM⟩, fun F hFA hFG hFx => hfh ?_⟩
  obtain ⟨f2, hf2A, hf2G⟩ := ArtinGaloisProofs.F8_zero.exists_char_hom (A' := c2.O) e2 ν hν (RingHom.id (Ql B.p))
    ((Oof B c2.Ep).subtype)
  have hf : f2.comp (Iwasawa.mapCoeff G2 (Coef.inc hle)) = (RingHom.id (Ql B.p)).comp f :=
    (ArtinGaloisProofs.F8_zero.char_key e2 ν hν (Coef.inc hle) (RingHom.id _) ((Oof B c.Ep).subtype) ((Oof B c2.Ep).subtype)
      (fun _ => rfl) f hfA hfG f2 hf2A hf2G).1
  refine (RingHom.congr_fun hf h).symm.trans ?_
  rw [RingHom.comp_apply, ← hb, map_mul, show f2 (Hc x) = F x from RingHom.congr_fun (agree ν hν f2 hf2A hf2G F hFA hFG) x,
    hFx, zero_mul]

end
end ArtinGaloisProofs.SliceExistenceAndDensity
