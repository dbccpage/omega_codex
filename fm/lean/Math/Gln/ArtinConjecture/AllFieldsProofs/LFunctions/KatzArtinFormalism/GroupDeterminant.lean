import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.TwistProductStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.MeasureValues
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.TwistGroupDeterminant
open ArtinAllFieldsProofs.Z

theorem group_det {Q : Type} [CommGroup Q] [Fintype Q] [DecidableEq Q] {F : Type} [Field F]
    [HasEnoughRootsOfUnity F (Monoid.exponent Q)] (v : Q → F) :
    Matrix.det (Matrix.of fun a b : Q => v (a / b)) = ∏ᶠ φ : Q →* Fˣ, ∑ q, (φ q : F) * v q := by
  let e : Q ≃ (Q →* Fˣ) := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Q F).some.symm.toEquiv
  let M : Matrix Q Q F := Matrix.of fun a q => (e a q : F)
  let d : Q → F := fun a => ∑ q, (e a q : F) * v q
  have hM : M * Matrix.of (fun a b : Q => v (a / b)) = Matrix.diagonal d * M := by
    ext a b
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    show ∑ q, (e a q : F) * v (q / b) = d a * (e a b : F)
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.divRight b) _ _ fun q => ?_
    rw [Equiv.divRight_apply, mul_right_comm, ← Units.val_mul, ← map_mul, div_mul_cancel]
  have hli : LinearIndependent F M.row := by
    refine (linearIndependent_monoidHom Q F).comp (fun a : Q => (Units.coeHom F).comp (e a)) ?_
    intro a b h
    exact e.injective (MonoidHom.ext fun q => Units.ext (DFunLike.congr_fun h q))
  have hu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hli)
  have hd := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm (∏ a, d a)] at hd
  rw [hu.mul_left_cancel hd, ← finprod_eq_prod_of_fintype]
  exact finprod_comp_equiv e (f := fun φ : Q →* Fˣ => ∑ q, (φ q : F) * v q)

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G]
  (A : Type) [CommRing A] (H : OpenSubgroup G)

def part (U : OpenSubgroup G) (q : G ⧸ H.toSubgroup) (x : ArtinSoluble.Iwasawa.Level A U) : ArtinSoluble.Iwasawa.Level A U :=
  .ofCoeff (x.coeff.filter fun g => ((g.out : G) : G ⧸ H.toSubgroup) = q)

theorem part_add (U : OpenSubgroup G) (q) (x y : ArtinSoluble.Iwasawa.Level A U) :
    part A H U q (x + y) = part A H U q x + part A H U q y := by
  simp only [part, MonoidAlgebra.coeff_add, Finsupp.filter_add, MonoidAlgebra.ofCoeff_add]

theorem part_single {U : OpenSubgroup G} (h : U ≤ H) (q : G ⧸ H.toSubgroup) (g : G) (a : A) :
    part A H U q (MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a) =
      if (g : G ⧸ H.toSubgroup) = q then MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a else 0 := by
  have e : (((g : G ⧸ U.toSubgroup).out : G) : G ⧸ H.toSubgroup) = g :=
    QuotientGroup.eq.2 (h (QuotientGroup.eq.1 (out_mk U g)))
  simp only [part, MonoidAlgebra.coeff_single]
  split_ifs with hq
  · rw [Finsupp.filter_single_of_pos, MonoidAlgebra.ofCoeff_single]; rw [e, hq]
  · rw [Finsupp.filter_single_of_neg, MonoidAlgebra.ofCoeff_zero]; rw [e]; exact hq

theorem transition_part {U V : OpenSubgroup G} (h : U ≤ V) (hV : V ≤ H) (q) (x : ArtinSoluble.Iwasawa.Level A U) :
    ArtinSoluble.Iwasawa.transition A h (part A H U q x) = part A H V q (ArtinSoluble.Iwasawa.transition A h x) := by
  induction x using ArtinSoluble.Iwasawa.Level.induction with
  | single g a =>
    rw [part_single A H (h.trans hV), ArtinSoluble.Iwasawa.transition_single, part_single A H hV]
    split_ifs
    · exact ArtinSoluble.Iwasawa.transition_single ..
    · exact map_zero _
  | add x y hx hy => rw [part_add, map_add, map_add, part_add, hx, hy]

theorem transition_comp {U V W : OpenSubgroup G} (h : U ≤ V) (h' : V ≤ W) (x : ArtinSoluble.Iwasawa.Level A U) :
    ArtinSoluble.Iwasawa.transition A h' (ArtinSoluble.Iwasawa.transition A h x) = ArtinSoluble.Iwasawa.transition A (h.trans h') x := by
  induction x using ArtinSoluble.Iwasawa.Level.induction with
  | single g a => simp only [ArtinSoluble.Iwasawa.transition_single]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {A}

def restr (q : G ⧸ H.toSubgroup) (θ : ArtinSoluble.Iwasawa A G) : ArtinSoluble.Iwasawa A G :=
  ArtinSoluble.Iwasawa.mk (fun U => ArtinSoluble.Iwasawa.transition A (inf_le_left : U ⊓ H ≤ U)
      (part A H (U ⊓ H) q (ArtinSoluble.Iwasawa.proj (U ⊓ H) θ))) fun U V h => by
    have h' : U ⊓ H ≤ V ⊓ H := inf_le_inf_right H h
    rw [transition_comp, ← ArtinSoluble.Iwasawa.transition_proj h' θ, ← transition_part A H h' inf_le_right, transition_comp]

theorem proj_restr {U : OpenSubgroup G} (h : U ≤ H) (q : G ⧸ H.toSubgroup) (θ : ArtinSoluble.Iwasawa A G) :
    ArtinSoluble.Iwasawa.proj U (restr H q θ) = part A H U q (ArtinSoluble.Iwasawa.proj U θ) := by
  rw [restr, ArtinSoluble.Iwasawa.proj_mk, transition_part A H _ h, ArtinSoluble.Iwasawa.transition_proj]

theorem out_coset {U : OpenSubgroup G} (h : U ≤ H) (g : G) :
    (((g : G ⧸ U.toSubgroup).out : G) : G ⧸ H.toSubgroup) = g :=
  QuotientGroup.eq.2 (h (QuotientGroup.eq.1 (out_mk U g)))

theorem rs_twist_eq_sum [Fintype (G ⧸ H.toSubgroup)] {U : OpenSubgroup G} (h : U ≤ H) (χ : G →* ℂ_[p]ˣ)
    (φ : G ⧸ H.toSubgroup →* ℂ_[p]ˣ) (x : ArtinSoluble.Iwasawa.Level (ArtinSoluble.Z.K.Witt p) U) :
    rs (χ * φ.comp (QuotientGroup.mk' H.toSubgroup)) U x =
      ∑ q, (φ q : ℂ_[p]) * rs χ U (part (ArtinSoluble.Z.K.Witt p) H U q x) := by
  induction x using ArtinSoluble.Iwasawa.Level.induction with
  | single g a =>
    rw [Finset.sum_eq_single (g : G ⧸ H.toSubgroup) (fun q _ hq => ?_) (fun hh => absurd (Finset.mem_univ _) hh)]
    · rw [part_single _ H h, if_pos rfl, characterRiemannSum_single, characterRiemannSum_single, MonoidHom.mul_apply, MonoidHom.comp_apply,
        QuotientGroup.mk'_apply, out_coset H h, Units.val_mul]
      ring
    · rw [part_single _ H h, if_neg (Ne.symm hq), characterRiemannSum_zero, mul_zero]
  | add x y hx hy => simp only [part_add, characterRiemannSum_add, mul_add, Finset.sum_add_distrib, hx, hy]

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem val_twist [Fintype (G ⧸ H.toSubgroup)] {χ : G →* ℂ_[p]ˣ} (hχ : Cont χ)
    (φ : G ⧸ H.toSubgroup →* ℂ_[p]ˣ) (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) :
    val θ (χ * φ.comp (QuotientGroup.mk' H.toSubgroup)) = ∑ q, (φ q : ℂ_[p]) * val (restr H q θ) χ := by
  have hφ : Cont (φ.comp (QuotientGroup.mk' H.toSubgroup)) := by
    have := QuotientGroup.discreteTopology (N := H.toSubgroup) H.isOpen'
    exact (continuous_of_discreteTopology (f := fun q : G ⧸ H.toSubgroup => (φ q : ℂ_[p]))).comp
      QuotientGroup.continuous_mk
  have hm : Cont (χ * φ.comp (QuotientGroup.mk' H.toSubgroup)) :=
    Continuous.mul (f := fun g => (χ g : ℂ_[p])) (g := fun g => (φ.comp (QuotientGroup.mk' H.toSubgroup) g : ℂ_[p])) hχ hφ
  refine eq_of_near fun n => ?_
  obtain ⟨U₀, hU₀⟩ := exists_nr hχ n
  have hU : IsCloseToOneOn χ n (U₀ ⊓ H) := hU₀.mono inf_le_left
  have hH : U₀ ⊓ H ≤ H := inf_le_right
  have hU' : IsCloseToOneOn (χ * φ.comp (QuotientGroup.mk' H.toSubgroup)) n (U₀ ⊓ H) := fun g hg => by
    have e : (g : G ⧸ H.toSubgroup) = 1 := (QuotientGroup.eq_one_iff g).2 (hH hg)
    simpa [e] using hU g hg
  refine sub_le_via ((norm_sub_rev _ _).trans_le (val_near hm hU' θ)) ?_
  rw [rs_twist_eq_sum H hH, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q _ => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hn : ‖(φ (g : G ⧸ H.toSubgroup) : ℂ_[p])‖ = 1 := norm_chi hφ g
  rw [← mul_sub, norm_mul, hn, one_mul, ← proj_restr H hH]
  exact val_near hχ hU _

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem finprod_chars (f : (G →* ℂ_[p]ˣ) → ℂ_[p]) :
    ∏ᶠ α : {α : G →* ℂ_[p]ˣ // ∀ g ∈ H.toSubgroup, α g = 1}, f α.1 =
      ∏ᶠ φ : G ⧸ H.toSubgroup →* ℂ_[p]ˣ, f (φ.comp (QuotientGroup.mk' H.toSubgroup)) := by
  let e : (G ⧸ H.toSubgroup →* ℂ_[p]ˣ) ≃ {α : G →* ℂ_[p]ˣ // ∀ g ∈ H.toSubgroup, α g = 1} :=
    { toFun := fun φ => ⟨φ.comp (QuotientGroup.mk' H.toSubgroup), fun g hg => by
        simp [(QuotientGroup.eq_one_iff g).2 hg]⟩
      invFun := fun α => QuotientGroup.lift H.toSubgroup α.1 α.2
      left_inv := fun φ => MonoidHom.ext fun q => QuotientGroup.induction_on q fun g => rfl
      right_inv := fun α => Subtype.ext (MonoidHom.ext fun g => rfl) }
  exact (finprod_comp_equiv e (f := fun α => f α.1)).symm

theorem main : ArtinAllFieldsProofs.Z.B.HeadTwistProd := by
  unfold ArtinAllFieldsProofs.Z.B.HeadTwistProd
  intro p _ G _ _ _ _ _ H hH Θ
  let Ho : OpenSubgroup G := ⟨H, hH⟩
  have : Finite (G ⧸ Ho.toSubgroup) := Subgroup.quotient_finite_of_isOpen Ho.toSubgroup hH
  let _ : Fintype (G ⧸ Ho.toSubgroup) := Fintype.ofFinite _
  have : NeZero (Monoid.exponent (G ⧸ Ho.toSubgroup)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  refine ⟨Matrix.det (Matrix.of fun a b : G ⧸ Ho.toSubgroup => restr Ho (a / b) Θ), fun χ hχ => ?_⟩
  rw [← valHom_apply hχ, RingHom.map_det]
  have key := group_det (F := ℂ_[p]) fun q : G ⧸ Ho.toSubgroup => val (restr Ho q Θ) χ
  refine Eq.trans key ?_
  refine Eq.trans ?_ (finprod_chars Ho fun α => val Θ (χ * α)).symm
  exact finprod_congr fun φ => (val_twist Ho hχ φ Θ).symm

end ArtinAllFieldsLemmas.TwistGroupDeterminant

theorem ArtinAllFieldsProofs.Z.B.headTwistProd_holds : ArtinAllFieldsProofs.Z.B.HeadTwistProd :=
  ArtinAllFieldsLemmas.TwistGroupDeterminant.main
