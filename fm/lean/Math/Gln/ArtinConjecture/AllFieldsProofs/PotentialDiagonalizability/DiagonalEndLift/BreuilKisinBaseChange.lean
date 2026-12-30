import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalDatumLift
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem exists_subring_eq_breuilKisinRing₂ (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {v : Fl p} (h0 : v ≠ 0) (h1 : nF v < 1) :
    ∃ S : Subring (Ainf p), (S : Set (Ainf p)) = Sfr K v := by
  obtain ⟨W, hW⟩ := BreuilKisin.PowerSeriesFiltrations.exists_isWittRingOfResidueField BreuilKisin.wkR K inferInstance
  exact ⟨BreuilKisin.PowerSeriesFiltrations.BreuilKisinRingClosure W v, BreuilKisin.PowerSeriesFiltrations.closedAdjoin_eq_breuilKisinRing hW ⟨h0, h1⟩⟩

theorem exists_subalgebra_breuilKisin (K E : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {v : Fl p} (h0 : v ≠ 0) (h1 : nF v < 1) :
    ∃ S : Subalgebra (OE E) (IntegersTensorAinf E), ∀ r, r ∈ S ↔ r ∈ BreuilKisinCoeffSubmodule K E v := by
  obtain ⟨S, hS⟩ := exists_subring_eq_breuilKisinRing₂ K h0 h1
  have h1' : (1 : IntegersTensorAinf E) ∈ BreuilKisinCoeffSubmodule K E v :=
    Submodule.subset_span ⟨1, by rw [← hS]; exact S.one_mem, rfl⟩
  refine ⟨(BreuilKisinCoeffSubmodule K E v).toSubalgebra h1' fun a b ha hb => ?_, fun r => Iff.rfl⟩
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    refine Submodule.subset_span ⟨x * y, ?_, by simp⟩
    rw [← hS] at hx hy ⊢
    exact S.mul_mem hx hy
  | zero_left y hy => simp
  | zero_right x hx => simp
  | add_left x y z hx hy hz k1 k2 => rw [add_mul]; exact add_mem k1 k2
  | add_right x y z hx hy hz k1 k2 => rw [mul_add]; exact add_mem k1 k2
  | smul_left r x y hx hy k => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r k
  | smul_right r x y hx hy k => rw [mul_smul_comm]; exact Submodule.smul_mem _ r k

theorem wittSubring_mono {K K' : PadicCoeffField p} (h : K ≤ K') : WittResidueFieldSet K ⊆ WittResidueFieldSet K' := fun _ ha i =>
  ⟨(ha i).1, fun g hg => (ha i).2 g (IntermediateField.fixingSubgroup_antitone h hg)⟩

theorem breuilKisinRing_mono {K K' : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] K'] (h : K ≤ K') {v v' : Fl p}
    (h0 : v ≠ 0) (h1 : nF v < 1) (h0' : v' ≠ 0) (h1' : nF v' < 1) {e : ℕ} (he : v' ^ e = v) :
    Sfr K v ⊆ Sfr K' v' := fun x hx => by
  obtain ⟨W, hW⟩ := BreuilKisin.PowerSeriesFiltrations.exists_isWittRingOfResidueField BreuilKisin.wkR K inferInstance
  obtain ⟨W', hW'⟩ := BreuilKisin.PowerSeriesFiltrations.exists_isWittRingOfResidueField BreuilKisin.wkR K' inferInstance
  refine (BreuilKisin.PowerSeriesFiltrations.mem_SS_iff_mem_Sfr hW' ⟨h0', h1'⟩).1 (BreuilKisin.PowerSeriesFiltrations.closedAdjoin_le ?_ ?_ (fun _ => BreuilKisin.PowerSeriesFiltrations.mem_SS_of_mem_Cl)
    ((BreuilKisin.PowerSeriesFiltrations.mem_SS_iff_mem_Sfr hW ⟨h0, h1⟩).2 hx))
  · exact fun w hw => BreuilKisin.PowerSeriesFiltrations.mem_closedAdjoin_of_mem ((hW'.eq _).2 (wittSubring_mono h ((hW.eq _).1 hw)))
  · rw [← he, tiltTeichmuller_pow]; exact pow_mem BreuilKisin.PowerSeriesFiltrations.teichmuller_mem_closedAdjoin _

theorem inclusion_mem_breuilKisinCoeffSubmodule {K K' E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] K'] (hK : K ≤ K')
    (hE : E ≤ E') {v v' : Fl p} (h0 : v ≠ 0) (h1 : nF v < 1) (h0' : v' ≠ 0) (h1' : nF v' < 1) {e : ℕ}
    (he : v' ^ e = v) {r : IntegersTensorAinf E} (hr : r ∈ BreuilKisinCoeffSubmodule K E v) : tensorAinfInclusion hE r ∈ BreuilKisinCoeffSubmodule K' E' v' := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact Submodule.subset_span ⟨x, breuilKisinRing_mono hK h0 h1 h0' h1' he hx, by simp [tensorAinfInclusion]⟩
  | zero => simp
  | add x y hx hy k1 k2 => rw [map_add]; exact add_mem k1 k2
  | smul a x hx k =>
    have : tensorAinfInclusion hE (a • x) = inc hE a • tensorAinfInclusion hE x := by
      clear hx k
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => simp [tensorAinfInclusion, TensorProduct.smul_tmul', map_mul]
      | add b c hb hc => simp only [smul_add, map_add, hb, hc]
    rw [this]; exact Submodule.smul_mem _ _ k

end ArtinAllFieldsProofs.DiagonalDatumLift
