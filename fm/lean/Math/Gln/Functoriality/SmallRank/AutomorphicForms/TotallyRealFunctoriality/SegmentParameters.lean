import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.IsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentSupports
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IrreducibleProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {x : Pt}
theorem exists_segments_reciprocity_eq_sum (S : SupercuspidalCorrespondenceExists) {a : Cl x} {M : Multiset (Cl x × ℕ)} (hM : IsUnlinkedSegmentProduct a M) {n : ℕ} (ρ' : Rp (GLv (Fin n) x.v))
    (hc : cl ρ' = a) : ∃ (r : ℕ) (b : Fin r → IrrF x × ℝ) (c : Fin r → Cl x), rec' x _ ρ' = ∑ i, ({b i} : Par x) ∧
      M = Finset.univ.val.map (fun i => (c i, (b i).1.2)) ∧ ∀ i, Ex (c i) (b i).2 := by
  obtain ⟨n0, ρ, β, π, Δ, g, c, q, u, ⟨f, hf⟩, rfl⟩ := hM
  have H := LocalCoefficients.ht S
  have W := LocalCoefficients.wlf
  have R := (LocalCoefficients.recs S).1 x
  have P := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.rc_of W (AutomorphicRepresentationsGL.Lc.isRec H x)
  obtain ⟨b, h1, h2⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.seg_par P q
  have uN := (AutomorphicRepresentationsGL.Lt.not_linked_iff_unlinked W H h2).1 u
  have e0 : rec' x _ ρ = ∑ i, ({b i} : Par x) := R.lang n0 β π b ρ h1
    (fun i j _ => uN _ (AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩) _ (AutomorphicComparison.mem_sum_sing.2 ⟨j, rfl⟩)) g
    (AutomorphicComparison.quo_of _ f.toLinearMap f.surjective hf)
  obtain ⟨e, he⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 (c.trans hc.symm)
  refine ⟨β.r, b, fun i => cl (Δ i).σ, (R.iso _ _ e ρ ρ' g he).symm.trans e0, ?_, fun i => ?_⟩
  · exact Multiset.map_congr rfl fun i _ => by rw [(h2 i).1]
  · exact (ex_cl (Δ i).sc.2.1).2 (AutomorphicRepresentationsGL.Lt.expo W H (Δ i).sc.2.1 (h2 i).2)
theorem len_eq (a : IrrF x) : (((locOf x).len a : ℕ) : ℝ) = (a.2 : ℝ) + 1 := by
  show ((a.2 + 1 : ℕ) : ℝ) = _
  push_cast; rfl
theorem sup_zero_iff {a : Cl x} {M : Multiset (Cl x × ℕ)} (hM : IsUnlinkedSegmentProduct a M) {r : ℕ} {b : Fin r → IrrF x × ℝ} {c : Fin r → Cl x}
    (eM : M = Finset.univ.val.map (fun i => (c i, (b i).1.2))) (hX : ∀ i, Ex (c i) (b i).2) :
    (∀ p ∈ sup (∑ i, ({b i} : Par x)), p.2 = 0) ↔ ∀ d ∈ supp a, Ex d 0 := by
  have cu : ∀ i, Cu (c i) := fun i => hM.cu (c i, (b i).1.2) (eM ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  have tw_ex : ∀ i (s : ℝ), Ex (LocalHarmonicAnalysis.GeometricLemma.unramifiedTwistClass (c i) s) ((b i).2 + s) := fun i s => by
    rw [← tw_re]; exact ex_tw_nu (cu i).pos (hX i) s
  have mem : ∀ i (j : ℕ), j ≤ (b i).1.2 → LocalHarmonicAnalysis.GeometricLemma.unramifiedTwistClass (c i) ((j : ℝ) - ((b i).1.2 : ℝ) / 2) ∈ supp a := fun i j hj => by
    rw [hM.supp, eM]
    exact Multiset.mem_bind.2 ⟨(c i, (b i).1.2), Multiset.mem_map_of_mem _ (Finset.mem_univ_val i), mem_str.2 ⟨j, hj, rfl⟩⟩
  constructor
  · intro h d hd
    rw [hM.supp, eM] at hd
    obtain ⟨p, hp, hd⟩ := Multiset.mem_bind.1 hd
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨j, hj, rfl⟩ := mem_str.1 hd
    have E := tw_ex i ((j : ℝ) - ((b i).1.2 : ℝ) / 2)
    have z := h _ (mem_sup (l := locOf x).2 ⟨b i, AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩, (b i).1.2 - j, by
      show _ < (b i).1.2 + 1
      omega, rfl⟩)
    rw [len_eq, Nat.cast_sub hj] at z
    simp only at z
    rwa [show (b i).2 + ((j : ℝ) - ((b i).1.2 : ℝ) / 2) = 0 by linarith] at E
  · intro h p hp
    obtain ⟨a', m, j, hj, rfl⟩ := mem_sup (l := locOf x).1 hp
    obtain ⟨i, rfl⟩ := AutomorphicComparison.mem_sum_sing.1 m
    have hj' : j ≤ (b i).1.2 := Nat.lt_succ_iff.1 hj
    have m' := mem i ((b i).1.2 - j) (Nat.sub_le _ _)
    have E := tw_ex i ((((b i).1.2 - j : ℕ) : ℝ) - ((b i).1.2 : ℝ) / 2)
    have z := ex_uniq (LocalHarmonicAnalysis.LinkedSegments.Cu.pos (LocalHarmonicAnalysis.ClassTwistDual.Cu.tw _ (cu i))) E (h _ m')
    rw [Nat.cast_sub hj'] at z
    simp only [len_eq]
    linarith
theorem tempered_iff_exponents_eq_zero {a : Cl x} {M : Multiset (Cl x × ℕ)} (hM : IsUnlinkedSegmentProduct a M) {r : ℕ} {b : Fin r → IrrF x × ℝ} {c : Fin r → Cl x}
    (eM : M = Finset.univ.val.map (fun i => (c i, (b i).1.2))) (hX : ∀ i, Ex (c i) (b i).2) :
    (∃ M', IsUnlinkedSegmentProduct a M' ∧ ∀ p ∈ M', Ex p.1 0) ↔ ∀ i, (b i).2 = 0 := by
  have inM : ∀ i, (c i, (b i).1.2) ∈ M := fun i => eM ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  constructor
  · rintro ⟨M', s', z⟩ i
    obtain rfl : M' = M := hM.uniq s'
    exact ex_uniq (hM.cu _ (inM i)).pos (hX i) (z _ (inM i))
  · intro h
    refine ⟨M, hM, fun p hp => ?_⟩
    rw [eM] at hp
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
    simpa [h i] using hX i
end TotallyRealFunctoriality
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem smf (hIn : AutomorphicTensorProduct.In) : SmallExponentRigidity := fun S => by
  have hG := hIn.glob
  have hE := hIn.exp
  refine ⟨fun x φ ψ s s' e => sup_inj (l := locOf x) (fun a b h1 h2 => ?_) (fun a => ?_) _ φ ψ rfl s s' e, fun k _ π v hu => ?_⟩
  · have h1' : ((a.1, 0) : IrrF x) = (b.1, 0) := h1
    have h2' : a.2 + 1 = b.2 + 1 := h2
    exact Prod.ext (Prod.mk.inj h1').1 (by omega)
  · exact Nat.succ_pos _
  obtain ⟨g, -, -, -, -, -, -, -, -, hs, -⟩ := hG k _ π.f v π.2
  obtain ⟨M, sg, sm⟩ := unitaryCuspSmallCentres_of_global hG hE k π v hu
  obtain ⟨r, b, c, e, eM, hX⟩ := exists_segments_reciprocity_eq_sum S sg (π.f.loc v) rfl
  have hpar : π.f.par (ptV k v) = ∑ i, ({b i} : Par (ptV k v)) := e
  have inM : ∀ i, (c i, (b i).1.2) ∈ M := fun i => eM ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  have cpos : ∀ i, 0 < dm (c i) := fun i => (sg.cu _ (inM i)).pos
  have tempered_of_iso₃ : IsTemperedParameter₂ (π.f.par (ptV k v)) ↔ ∀ i, (b i).2 = 0 := by
    rw [hpar]
    exact ⟨fun h i => h _ (AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩), fun h a m => by
      obtain ⟨i, rfl⟩ := AutomorphicComparison.mem_sum_sing.1 m; exact h i⟩
  refine ⟨?_, ?_, ?_, fun sph => ?_⟩
  · rw [hpar]
    intro a m
    obtain ⟨i, rfl⟩ := AutomorphicComparison.mem_sum_sing.1 m
    obtain ⟨-, t, et, lt⟩ := sm _ (inM i)
    rwa [← ex_uniq (cpos i) et (hX i)]
  · rw [tempered_of_iso₃]
    exact tempered_iff_exponents_eq_zero sg eM hX
  · rw [hpar]
    exact sup_zero_iff sg eM hX
  · have un := ((LocalCoefficients.Det.parOps S _ (ptV k v) π.f).2.2.2.2.2.1).1 sph
    have k0 : ∀ i, (b i).1.2 = 0 := fun i => (un (b i) (hpar ▸ AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩)).1
    have step : (∀ i, (b i).2 = 0) ↔ ∀ p ∈ sup (∑ i, ({b i} : Par (ptV k v))), p.2 = 0 := by
      constructor
      · intro h p hp
        obtain ⟨a', m, j, hj, rfl⟩ := mem_sup (l := locOf (ptV k v)).1 hp
        obtain ⟨i, rfl⟩ := AutomorphicComparison.mem_sum_sing.1 m
        have j0 : j = 0 := by
          have : j < (b i).1.2 + 1 := hj
          have := k0 i
          omega
        simp [len_eq, k0 i, h i, j0]
      · intro h i
        have z := h _ (mem_sup (l := locOf (ptV k v)).2 ⟨b i, AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩, 0, Nat.succ_pos _, rfl⟩)
        simpa [len_eq, k0 i] using z
    have sI : SphI {π} v := fun ρ m => by rw [Multiset.mem_singleton.1 m]; exact sph
    have st : satI {π} v = sat (π.f.loc v) := by simp [satI]
    obtain ⟨-, Z, hZ, hp⟩ := hs sph
    rw [tempered_of_iso₃, step, sup_zero_iff sg eM hX]
    constructor
    · intro h
      refine ⟨sI, fun α m => ?_⟩
      rw [st, hZ] at m
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 m
      have := (hasCentralExponent_char_zero_iff (nu_cont z)).1 (h _ (hp ▸ Multiset.mem_map_of_mem _ hz)) (SymplecticTransfer.unif _)
      rw [TensorLocalData.nu_unif] at this
      exact this
    · rintro ⟨-, h⟩ d hd
      obtain ⟨χ, kχ, nχ, rfl⟩ := unitarySupport_of_satake_norm_one hG π.2 sph (st ▸ h) d hd
      exact (hasCentralExponent_char_zero_iff kχ).2 nχ
end TotallyRealFunctoriality
end
end
