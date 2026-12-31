import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.Statement
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main

namespace ArtinSoluble.R.Main

open IsLocalRing Iwasawa Topology

variable {p : ℕ} [Fact p.Prime] (D : Setting p) {A B ι G : Type} [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι]
  [CommGroup G] [TopologicalSpace G] {S Z : Set (Place p)} {ρ : MatRep D.GK ι A}

theorem zpFinite_proPClassGroup {K : LimitField p} (hS : IsPrimeSet K S) : IsFiniteZpModule p (Cl K.toSubgroup S) :=
  ⟨Fact.out, inferInstance, inferInstance, inferInstance, fun U g => (Cl.exists_pow_mem U).imp fun _ h => h g,
    (Cl.fg hS).imp fun _ h => dense_iff_closure_eq.2 (congrArg SetLike.coe h)⟩

theorem univ_map (f : A →+* B) (b : Bool) : (D.univ ρ b S).map (mapCoeff _ f) = D.univ (ρ.map f) b S := by
  refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
  simp [MatRep.twistBy_apply]

theorem permutationModuleBar_map (f : A →+* B) : (D.PermutationModuleBar A).map f = D.PermutationModuleBar B := by
  rw [Setting.PermutationModuleBar, D.V_map, MonoidHom.comp_one]; rfl

theorem map_twist_of_eq_one (f : A →+* B) {χ : D.GK →* Aˣ} (h : ∀ g, f (χ g) = 1) : (ρ.twist χ).map f = ρ.map f :=
  MonoidHom.ext fun g => Matrix.ext fun i j => by simp [h]

theorem branch_eq_one (b : Bool) {g : D.GK} (h : (g : 𝔾 p) ∈ D.Kω) : D.branch A b g = 1 := by
  cases b
  · rfl
  · ext; simp [(D.mem_Kω.1 h).2]

theorem side_le (t : Bool) : D.K ≤ (D.side t).E := D.side_E t ▸ D.K_le_E

variable [IsLocalRing A]

theorem isRep_branch (h : ρ.IsRep A S) (b : Bool) : (ρ.twist (D.branch A b)).IsRep A S := by
  refine h.twist (isCont_char_iff.2 fun n => ?_) fun g ⟨w, _, hg⟩ =>
    branch_eq_one D b (D.K1_le_Kω (D.K1_unram w ⟨hg, D.K_le_F g.2⟩))
  filter_upwards [(D.Kω.isOpen.preimage (continuous_subtype_val (p := (· ∈ D.K.toSubgroup)))).mem_nhds
    (x := (1 : D.GK)) D.Kω.one_mem] with g hg
  simp [branch_eq_one D b hg]

theorem isCont_univChar [IsFiniteZpModule p G] [PComplete p A] :
    IsCont (Iwasawa A G) fun g => (univChar A G g : Iwasawa A G) := by
  refine isCont_char_iff.2 fun n => ?_
  obtain ⟨U, hU⟩ := adicCont_univChar G (maximalIdeal A) (PComplete.mem_maximalIdeal p A) n
  rw [Iwasawa.maximalIdeal_eq]
  exact Filter.mem_of_superset U.mem_nhds_one hU

theorem isPrimitive_det [PComplete p A] (hS : IsLevel D.K S) (b : Bool) {g : D.GK} (hg : D.IsNontrivialInGamma g) :
    IsPrimitive (1 - D.univ ρ b S g).det := by
  have := zpFinite_proPClassGroup hS.toIsPrimeSet
  have h1 : ¬ IsOfFinOrder (toCl D.K.toSubgroup S g) := fun h => hg.2 (by
    simpa using ((D.clToΓ hS.pPlaces_subset).toMonoidHom.isOfFinOrder h).eq_one')
  have h2 := isPrimitive_aeval (P := (ρ.twist (D.branch A b) g).charpolyRev) h1 (fun h => by
    simpa [Polynomial.eval_zero_map] using congrArg (Polynomial.eval 0) h)
  rw [Matrix.charpolyRev, AlgHom.map_det, map_sub, map_one] at h2
  convert h2 using 3
  refine Matrix.ext fun i j => ?_
  rw [MatRep.twistBy_apply]
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Polynomial.aeval_X,
    Polynomial.aeval_C]

variable [IsAdicComplete (maximalIdeal A) A]

theorem isRep_univ (h : ρ.IsRep A S) (hS : IsPrimeSet D.K S) (b : Bool) :
    (D.univ ρ b S).IsRep (Iwasawa A (Cl D.K.toSubgroup S)) S :=
  have := zpFinite_proPClassGroup hS
  have : PComplete p A := .of_mem (maximalIdeal A) h.p_mem
  ((isRep_branch D h b).localHom (algebraMap A (Iwasawa A (Cl D.K.toSubgroup S)))).twist_cl isCont_univChar

variable [IsNoetherianRing A]

theorem selDet_univ_map [IsLocalRing B] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] (h : ρ.IsRep A S)
    {E : ImagQuad p} (hZ : IsBalanced E D.K S Z) (f : A →+* B) [IsLocalHom f] (b : Bool) :
    Associated ((D.univ (ρ.map f) b S).selmerDetGenerator (Iwasawa B (Cl D.K.toSubgroup S)) S Z)
      (mapCoeff _ f ((D.univ ρ b S).selmerDetGenerator (Iwasawa A (Cl D.K.toSubgroup S)) S Z)) := by
  have := zpFinite_proPClassGroup hZ.level.toIsPrimeSet
  have : PComplete p A := .of_mem (maximalIdeal A) h.p_mem
  have : PComplete p B := .of_mem (maximalIdeal B) (h.localHom f).p_mem
  rw [← univ_map]
  exact (isRep_univ D h hZ.level.toIsPrimeSet b).selmerDetGenerator_localHom hZ _

theorem _root_.ArtinSoluble.R.Setting.XiTilde_univ (h : ρ.IsRep A S) (hS : D.IsGoodModulus S) (t b : Bool) :
    (D.univ ρ b S).XiTilde (Iwasawa A (Cl D.K.toSubgroup S)) (D.side t) S =
      (D.univ ρ b S).SelmerDeterminant (Iwasawa A (Cl D.K.toSubgroup S)) (D.side t) S := by
  have := zpFinite_proPClassGroup hS.toIsPrimeSet
  have : PComplete p A := .of_mem (maximalIdeal A) h.p_mem
  have : CA.IsCNL (Iwasawa A (Cl D.K.toSubgroup S)) := {}
  refine Selmer.XiTilde_eq_Xi D.p_ne_two (side_le D t) hS.toIsLevel (isRep_univ D h hS.toIsPrimeSet b) fun w hw => ?_
  have hφ := D.isFrob_someFrob D.K le_rfl w
  exact ⟨hS.deep w hw.1 hw.2, _, hφ,
    (isPrimitive_det D hS.toIsLevel b ((D.good_iff hw.2 hφ).1 (hS.good w hw.1 hw.2))).mem_nonZeroDivisors⟩

end ArtinSoluble.R.Main
