import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CountabilityOfCuspForms.TrivialOnLattice

set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.sm2_count
open AutomorphicRepresentationsGL

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem sph_tw (π : Cusp K (Fin n)) (z : ℂ) (v : AdelicSymplecticBasics.Pl K) (h : (π.loc v).Sph) : ((π.twAbs z).loc v).Sph := by
  obtain ⟨e, he⟩ := (LocalCoefficients.locF_holds K n (π.twAbs z) v).2.2.1 _ ((LocalCoefficients.locF_holds K n π v).2.2.2.2.1 z)
  obtain ⟨y, a, b⟩ := h
  refine ⟨e y, fun z => a (e.injective (z.trans e.map_zero.symm)), fun κ hκ => (he κ y).symm.trans (congrArg e ?_)⟩
  show ((‖κ.val.det‖ : ℂ) ^ z • (π.loc v).π κ) y = y
  rw [SymplecticTransfer.norm_det_integralGLSubgroup hκ]; simpa using b κ hκ

theorem satake_eq_map_satake_twistAbs (π : Cusp K (Fin n)) (z : ℂ) (v : AdelicSymplecticBasics.Pl K) (h : (π.loc v).Sph) :
    RamanujanSelberg.satR π v = (RamanujanSelberg.satR (π.twAbs z) v).map fun x => x * (SymplecticTransfer.qv v : ℂ) ^ z := by
  obtain ⟨-, -, i1, e1⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨-, -, i2, e2⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n (π.twAbs z) v
  obtain ⟨α, hα⟩ := i1.1 h
  obtain ⟨β, hβ⟩ := i2.1 (sph_tw π z v h)
  rw [e1 α hα, e2 β hβ, RankinSelbergTheory.GammaVerticalStrips.satake_multiset_twAbs hα hβ]
  exact (Multiset.map_map (fun x : ℂ => x * (SymplecticTransfer.qv v : ℂ) ^ z) β Finset.univ.val).symm

theorem exists_triv (π : Cusp K (Fin n)) (hn : 0 < n) (u : π.Unitary) (c : ℝ) :
    ∃ t : ℝ, SimpleTraceFormula.Triv c (π.twAbs (t * Complex.I)) := by
  obtain ⟨s, h, hs⟩ := u
  refine ⟨-s.im / (n * AutomorphicRepresentationsGL.dK K), _, π.cen_twAbs _ hs, ?_⟩
  have hd : (AutomorphicRepresentationsGL.dK K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (AutomorphicRepresentationsGL.dK_pos (K := K)).ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have es : s = s.im * Complex.I := Complex.ext (by simp [h]) (by simp)
  rw [Fintype.card_fin]
  convert Complex.exp_zero using 2
  rw [es]
  push_cast
  simp
  field_simp
  simp

theorem count : ∃ C : Set (RamanujanSelberg.Form K), C.Countable ∧ ∀ ρ : RamanujanSelberg.Form K, ∃ ρ' ∈ C, ∃ t : ℝ,
    ρ'.n = ρ.n ∧ ∀ᶠ w in cofinite, ∀ a : Multiset ℂ, RamanujanSelberg.Sat w ρ.φ a → (∃ b, RamanujanSelberg.Sat w ρ'.φ b) ∧
      ∀ b, RamanujanSelberg.Sat w ρ'.φ b → a = b.map (· * (RamanujanSelberg.q w : ℂ) ^ (-(t * Complex.I))) := by
  let c : ℝ := 1
  let I := Σ m : {m : ℕ // 0 < m}, {π : Cusp K (Fin m.1) // SimpleTraceFormula.Triv c π}
  have : ∀ m : {m : ℕ // 0 < m}, Countable {π : Cusp K (Fin m.1) // SimpleTraceFormula.Triv c π} := fun m =>
    countable_triv K m.1 m.2 one_pos
  choose f hf hs _ using fun i : I =>
    RamanujanSelberg.up K (⟨⟨i.1.1, i.2.1⟩, i.1.2, unitary_of K i.1.1 one_pos i.2.2⟩ : AutomorphicRepresentationsGL.UC K)
  refine ⟨Set.range f, Set.countable_range f, fun ρ => ?_⟩
  obtain ⟨π, en, hπ, -⟩ := RamanujanSelberg.dnF K ρ
  obtain ⟨⟨n, π⟩, hn, u⟩ := π
  obtain ⟨t, ht⟩ := exists_triv π hn u c
  refine ⟨f ⟨⟨n, hn⟩, ⟨_, ht⟩⟩, ⟨_, rfl⟩, -t, (hf _).trans en, Filter.Eventually.of_forall fun w a ha => ?_⟩
  obtain ⟨hsp, hsat⟩ := hπ w a ha
  have hb := hs ⟨⟨n, hn⟩, ⟨_, ht⟩⟩ w (sph_tw π _ w hsp)
  refine ⟨⟨_, hb⟩, fun b hb' => ?_⟩
  rw [SchurFunctorLifts.satUq K _ w b _ hb' hb, ← hsat]
  refine (satake_eq_map_satake_twistAbs π (t * Complex.I) w hsp).trans (Multiset.map_congr rfl fun x _ => ?_)
  push_cast
  rw [neg_mul, neg_neg]
  rfl

end ArtinGaloisProofs.sm2_count

theorem ArtinGalois.SmallHeckeFormCount.countFormsN_holds : ArtinGalois.SmallHeckeFormCount.CountFormsN := by
  unfold ArtinGalois.SmallHeckeFormCount.CountFormsN
  intro K _ _
  exact ArtinGaloisProofs.sm2_count.count
