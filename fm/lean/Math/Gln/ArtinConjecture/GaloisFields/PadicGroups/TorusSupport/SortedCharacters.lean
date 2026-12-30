import Gln.ArtinConjecture.GaloisFields.PadicGroups.TorusSupport.LanglandsQuotient
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.UnramifiedCharacterSums
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.UnlinkedSegments
open NumberField Matrix DworkFamily.St
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl cl_eq_of_rIso class_reindex iso_of_class_eq₂ dm_class_eq_card good_cl supp dm)
open BaseChangeAndInduction (Chr ch)
open RegularReciprocity.WeilDeligneComparison₂ (underlyingRep₂ irred_of)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.TorusCuspidalSupport
open ArtinGaloisProofs.l3b

theorem inv_conj {n : ℕ} {M D : Matrix (Fin n) (Fin n) ℂ} (u : (Matrix (Fin n) (Fin n) ℂ)ˣ) (h : M * u.val = u.val * D) :
    u⁻¹.val * M = D * u⁻¹.val :=
  calc u⁻¹.val * M = u⁻¹.val * M * (u.val * u⁻¹.val) := by rw [Units.mul_inv, Matrix.mul_one]
  _ = u⁻¹.val * (M * u.val) * u⁻¹.val := by simp only [Matrix.mul_assoc]
  _ = u⁻¹.val * (u.val * D) * u⁻¹.val := by rw [h]
  _ = D * u⁻¹.val := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem sum_iso {x : LocalCorrespondence.LF} {n : ℕ} {W : Fin n → LocalCorrespondence.WD x 1} {A B : LocalCorrespondence.WD x n}
    (hA : LocalCorrespondence.WD.IsSum W 0 A) (hB : LocalCorrespondence.WD.IsSum W 0 B) : LocalCorrespondence.WD.Iso A B := by
  obtain ⟨J, ⟨u, rfl⟩, hN, hρ⟩ := ArtinGaloisProofs.F13_zero.sum_mat hA
  obtain ⟨J', ⟨u', rfl⟩, hN', hρ'⟩ := ArtinGaloisProofs.F13_zero.sum_mat hB
  refine ⟨u' * u⁻¹, ?_, fun w => ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, hN']
    simp only [Matrix.mul_assoc]
    rw [inv_conj u hN]
  · rw [Units.val_mul, ← Matrix.mul_assoc, hρ' w]
    simp only [Matrix.mul_assoc]
    rw [inv_conj u (hρ w)]

theorem cl_iso {k : Fld} [NumberField k] {v : RamanujanSelberg.Pl k} {n : ℕ} {τ τ' : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} (h : τ.Iso τ') :
    cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ τ) = cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ τ') := by
  obtain ⟨e, he⟩ := h
  exact cl_eq_of_rIso ⟨τ.smooth, irred_of τ⟩ ⟨e, fun g y => by have := he g y; simp at this; exact this.symm⟩

theorem exists_lq {k : Fld} [NumberField k] {v : RamanujanSelberg.Pl k} {n : ℕ} (L : List (Cl (WeilDeligneTheory.ptV k v)))
    (hpos : ∀ c ∈ L, 0 < dm c) (hn : (L.map dm).sum = n) :
    ∃ τ' : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n, LocalHarmonicAnalysis.LinkedSegments.IsQuotientOfProduct₂ (cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ τ')) L := by
  obtain ⟨β, π, d⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_dat hpos hn
  obtain ⟨ρ, g, q⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.ex_quo (z := 0) d.1
  exact ⟨⟨ρ.Y, ρ.π, g.1, RegularReciprocity.WeilDeligneComparison₂.irr_of' g.2⟩, n, ρ, β, π, g, rfl, d, q⟩

theorem irreducible_of_exponents_close {x : WeilDeligneTheory.Pt} (l : List (Cl x)) (hcu : ∀ c ∈ l, LocalHarmonicAnalysis.ClassTwistDual.Cu c)
    (hclose : ∀ c ∈ l, ∀ d ∈ l, |LocalHarmonicAnalysis.GeometricLemma.nx c - LocalHarmonicAnalysis.GeometricLemma.nx d| < 1) : LocalHarmonicAnalysis.ClassTwistDual.IsIrreducibleProduct l := by
  have e : (l.map fun c => (c, 0)).map AutomorphicTensorProduct.qs = l := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun c hc => AutomorphicTensorProduct.segmentClass_zero (hcu c hc)
  rw [← e]
  refine AutomorphicTensorProduct.ir_map_qs_of_unlinked (fun p hp => ?_) fun p hp q hq => ?_
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hp)
    exact hcu c hc
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hp)
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hq)
    exact AutomorphicTensorProduct.not_linked_of_abs_centre_sub_lt_one (hcu c hc) (hcu d hd) (hclose c hc d hd)

theorem sorted_chars {x : WeilDeligneTheory.Pt} {n : ℕ} (μ : Fin n → Chr x) (hc : ∀ i, Continuous (μ i)) :
    ∃ L : List (Cl x), (L.Pairwise fun a b => LocalHarmonicAnalysis.ClassTwistDual.ex b ≤ LocalHarmonicAnalysis.ClassTwistDual.ex a) ∧
      (L : Multiset (Cl x)) = (Finset.univ : Finset (Fin n)).val.map (fun i => ch (μ i)) ∧
      (∀ c ∈ L, ∃ i, c = ch (μ i)) ∧ (∀ c ∈ L, 0 < dm c) ∧ (L.map dm).sum = n := by
  obtain ⟨L, hp, hs⟩ := LocalHarmonicAnalysis.ClassTwistDual.ex_sorted (List.ofFn fun i => ch (μ i))
  have hm : ∀ c ∈ L, ∃ i, c = ch (μ i) := fun c hcL => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hp.mem_iff.2 hcL)
    exact ⟨i, rfl⟩
  refine ⟨L, hs, ?_, hm, fun c hcL => ?_, ?_⟩
  · rw [Fin.univ_val_map]; exact (Multiset.coe_eq_coe.2 hp).symm
  · obtain ⟨i, rfl⟩ := hm c hcL
    rw [BaseChangeAndInduction.dim_charClass (hc i)]; exact one_pos
  · rw [← (hp.map dm).sum_eq, List.map_ofFn]
    simp [Function.comp_def, BaseChangeAndInduction.dim_charClass (hc _)]

end ArtinGaloisProofs.TorusCuspidalSupport
