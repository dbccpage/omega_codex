import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.NoetherianUniformity

namespace PadicSections
namespace G
namespace GenusZeroMaximalIdealLemmas

open PadicSections.G.HE

noncomputable section

open Classical

variable {K : Type} [Field K]

namespace In

variable (I : In K)

def unionResidueLift (x : I.UnionResidueField) : I.UnionSubring := Classical.choose (Ideal.Quotient.mk_surjective x)

theorem mk_unionResidueLift (x : I.UnionResidueField) : Ideal.Quotient.mk I.mm (I.unionResidueLift x) = x :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective x)

section

variable (h3 : I.O3) {l : ℕ} {Km : ℕ → IntermediateField K (Cl K)} (hk : I.IsFixingGaloisTower l Km)
  (xs : ℕ → I.UnionResidueField) (s0 : Finset I.UnionResidueField)

def unionTransportOrbit (a : I.UnionSubring) : Finset I.UnionSubring := (I.finite_range_unionTransport h3 hk a).toFinset

theorem mem_unionTransportOrbit {a b : I.UnionSubring} : b ∈ I.unionTransportOrbit h3 hk a ↔ ∃ g, I.unionTransport h3 g a = b := by
  simp [unionTransportOrbit]

theorem self_mem_unionTransportOrbit (a : I.UnionSubring) : a ∈ I.unionTransportOrbit h3 hk a :=
  (I.mem_unionTransportOrbit h3 hk).2 ⟨1, I.unionTransport_one h3 a⟩

theorem unionTransport_mem_unionTransportOrbit {a b : I.UnionSubring} (g : GK K) (hb : b ∈ I.unionTransportOrbit h3 hk a) :
    I.unionTransport h3 g b ∈ I.unionTransportOrbit h3 hk a := by
  obtain ⟨h, rfl⟩ := (I.mem_unionTransportOrbit h3 hk).1 hb
  exact (I.mem_unionTransportOrbit h3 hk).2 ⟨g * h, I.unionTransport_mul h3 g h a⟩

def stableOrbitFinset (i : ℕ) : Finset I.UnionSubring :=
  (s0.biUnion fun x => I.unionTransportOrbit h3 hk (I.unionResidueLift x)) ∪
    (Finset.range (i + 1)).biUnion fun k => I.unionTransportOrbit h3 hk (I.unionResidueLift (xs k))

theorem stableOrbitFinset_mono {i j : ℕ} (hij : i ≤ j) : I.stableOrbitFinset h3 hk xs s0 i ⊆ I.stableOrbitFinset h3 hk xs s0 j := by
  intro a ha
  simp only [stableOrbitFinset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at ha ⊢
  rcases ha with ha | ⟨k, hk', ha⟩
  · exact Or.inl ha
  · exact Or.inr ⟨k, by omega, ha⟩

theorem unionTransport_mem_stableOrbitFinset {i : ℕ} (g : GK K) {a : I.UnionSubring} (ha : a ∈ I.stableOrbitFinset h3 hk xs s0 i) :
    I.unionTransport h3 g a ∈ I.stableOrbitFinset h3 hk xs s0 i := by
  simp only [stableOrbitFinset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at ha ⊢
  rcases ha with ⟨x, hx, ha⟩ | ⟨k, hk', ha⟩
  · exact Or.inl ⟨x, hx, I.unionTransport_mem_unionTransportOrbit h3 hk g ha⟩
  · exact Or.inr ⟨k, hk', I.unionTransport_mem_unionTransportOrbit h3 hk g ha⟩

theorem unionResidueLift_seq_mem_stableOrbitFinset (k : ℕ) : I.unionResidueLift (xs k) ∈ I.stableOrbitFinset h3 hk xs s0 k := by
  simp only [stableOrbitFinset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  exact Or.inr ⟨k, by omega, I.self_mem_unionTransportOrbit h3 hk _⟩

theorem unionResidueLift_mem_stableOrbitFinset_of_mem {x : I.UnionResidueField} (hx : x ∈ s0) (i : ℕ) : I.unionResidueLift x ∈ I.stableOrbitFinset h3 hk xs s0 i := by
  simp only [stableOrbitFinset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  exact Or.inl ⟨x, hx, I.self_mem_unionTransportOrbit h3 hk _⟩

def stageGenerators (i : ℕ) : Set I.UnionResidueField := (fun a => Ideal.Quotient.mk I.mm a) '' (I.stableOrbitFinset h3 hk xs s0 i : Set I.UnionSubring)

def stageSubring (i : ℕ) : Subring I.UnionResidueField := Subring.closure (I.stageGenerators h3 hk xs s0 i)

def orbitPolynomialEval (i : ℕ) : MvPolynomial (I.stableOrbitFinset h3 hk xs s0 i) ℤ →+* I.UnionSubring :=
  MvPolynomial.eval₂Hom (Int.castRingHom I.UnionSubring) (fun v => (v : I.UnionSubring))

theorem exists_mk_orbitPolynomialEval_eq (i : ℕ) {x : I.UnionResidueField} (hx : x ∈ I.stageSubring h3 hk xs s0 i) :
    ∃ Q, Ideal.Quotient.mk I.mm (I.orbitPolynomialEval h3 hk xs s0 i Q) = x := by
  have : I.stageSubring h3 hk xs s0 i ≤ ((Ideal.Quotient.mk I.mm).comp (I.orbitPolynomialEval h3 hk xs s0 i)).range := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨MvPolynomial.X ⟨a, ha⟩, by simp [orbitPolynomialEval]⟩
  obtain ⟨Q, hQ⟩ := this hx
  exact ⟨Q, hQ⟩

end

end In
end
end GenusZeroMaximalIdealLemmas
end G
end PadicSections

namespace PadicSections
namespace G
namespace GenusZeroMaximalIdealLemmas

open PadicSections.G.HE

noncomputable section

open Classical

variable {K : Type} [Field K]

namespace In

variable (I : In K)

section

variable (h3 : I.O3) {l : ℕ} {Km : ℕ → IntermediateField K (Cl K)} (hk : I.IsFixingGaloisTower l Km)
  (xs : ℕ → I.UnionResidueField) (s0 : Finset I.UnionResidueField)

theorem stageGenerators_mono {i j : ℕ} (hij : i ≤ j) : I.stageGenerators h3 hk xs s0 i ⊆ I.stageGenerators h3 hk xs s0 j :=
  Set.image_mono (by exact_mod_cast I.stableOrbitFinset_mono h3 hk xs s0 hij)

theorem stageSubring_monotone : Monotone (I.stageSubring h3 hk xs s0) := fun _ _ hij =>
  Subring.closure_mono (I.stageGenerators_mono h3 hk xs s0 hij)

theorem seq_mem_stageGenerators (k : ℕ) : xs k ∈ I.stageGenerators h3 hk xs s0 k :=
  ⟨_, I.unionResidueLift_seq_mem_stableOrbitFinset h3 hk xs s0 k, I.mk_unionResidueLift _⟩

theorem exists_mem_stage_of_surjective (hxs : Function.Surjective xs) (x : I.UnionResidueField) : ∃ i, x ∈ I.stageSubring h3 hk xs s0 i := by
  obtain ⟨k, rfl⟩ := hxs x
  exact ⟨k, Subring.subset_closure (I.seq_mem_stageGenerators h3 hk xs s0 k)⟩

def stageIndex (hxs : Function.Surjective xs) (x : I.UnionResidueField) : ℕ := Nat.find (I.exists_mem_stage_of_surjective h3 hk xs s0 hxs x)

theorem mem_stageSubring_stageIndex (hxs : Function.Surjective xs) (x : I.UnionResidueField) :
    x ∈ I.stageSubring h3 hk xs s0 (I.stageIndex h3 hk xs s0 hxs x) :=
  Nat.find_spec (I.exists_mem_stage_of_surjective h3 hk xs s0 hxs x)

theorem stageIndex_le (hxs : Function.Surjective xs) {x : I.UnionResidueField} {i : ℕ}
    (hx : x ∈ I.stageSubring h3 hk xs s0 i) : I.stageIndex h3 hk xs s0 hxs x ≤ i :=
  Nat.find_min' _ hx

def chosenStagePolynomial (hxs : Function.Surjective xs) (x : I.UnionResidueField) :
    MvPolynomial (I.stableOrbitFinset h3 hk xs s0 (I.stageIndex h3 hk xs s0 hxs x)) ℤ :=
  Classical.choose (I.exists_mk_orbitPolynomialEval_eq h3 hk xs s0 _ (I.mem_stageSubring_stageIndex h3 hk xs s0 hxs x))

def coherentLift (hxs : Function.Surjective xs) (x : I.UnionResidueField) : I.UnionSubring :=
  I.orbitPolynomialEval h3 hk xs s0 _ (I.chosenStagePolynomial h3 hk xs s0 hxs x)

theorem mk_coherentLift (hxs : Function.Surjective xs) (x : I.UnionResidueField) :
    Ideal.Quotient.mk I.mm (I.coherentLift h3 hk xs s0 hxs x) = x :=
  Classical.choose_spec (I.exists_mk_orbitPolynomialEval_eq h3 hk xs s0 _ (I.mem_stageSubring_stageIndex h3 hk xs s0 hxs x))

def coherentLiftEvalAtPlace (hxs : Function.Surjective xs) (_ : ℕ) (v : ValuationSubring (Cl K)) (x : I.UnionResidueField) : Cl K :=
  if h : ∃ u, I.pl u = v then (I.coherentLift h3 hk xs s0 hxs x : I.U → Cl K) (Classical.choose h) else 0

theorem coherentLiftEvalAtPlace_place (hxs : Function.Surjective xs) (j : ℕ) (u : I.U) (x : I.UnionResidueField) :
    I.coherentLiftEvalAtPlace h3 hk xs s0 hxs j (I.pl u) x = (I.coherentLift h3 hk xs s0 hxs x : I.U → Cl K) u := by
  have h : ∃ u', I.pl u' = I.pl u := ⟨u, rfl⟩
  rw [coherentLiftEvalAtPlace, dif_pos h, I.placeInjective₂ (Classical.choose_spec h)]

theorem orbitPolynomialEval_rename_inclusion {i j : ℕ} (hij : i ≤ j) (Q : MvPolynomial (I.stableOrbitFinset h3 hk xs s0 i) ℤ) :
    I.orbitPolynomialEval h3 hk xs s0 j
      (MvPolynomial.rename (fun v => ⟨v.1, I.stableOrbitFinset_mono h3 hk xs s0 hij v.2⟩) Q) =
    I.orbitPolynomialEval h3 hk xs s0 i Q := by
  simp only [orbitPolynomialEval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
  rfl

theorem mk_orbitPolynomialEval_mem_stageSubring (i : ℕ) (Q : MvPolynomial (I.stableOrbitFinset h3 hk xs s0 i) ℤ) :
    Ideal.Quotient.mk I.mm (I.orbitPolynomialEval h3 hk xs s0 i Q) ∈ I.stageSubring h3 hk xs s0 i := by
  induction Q using MvPolynomial.induction_on with
  | C r => simpa [orbitPolynomialEval] using (I.stageSubring h3 hk xs s0 i).intCast_mem r
  | add p q hp hq => rw [map_add, map_add]; exact (I.stageSubring h3 hk xs s0 i).add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul, map_mul]
    refine (I.stageSubring h3 hk xs s0 i).mul_mem hp (Subring.subset_closure ⟨v.1, v.2, ?_⟩)
    simp [orbitPolynomialEval]

theorem coherentLift_eq_orbitPolynomialEval_off_finite (hxs : Function.Surjective xs) (i : ℕ) :
    ∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ x, ∀ Q : MvPolynomial (I.stableOrbitFinset h3 hk xs s0 i) ℤ,
      Ideal.Quotient.mk I.mm (I.orbitPolynomialEval h3 hk xs s0 i Q) = x → ∀ u, below (I.pl u) ∉ S →
      (I.coherentLift h3 hk xs s0 hxs x : I.U → Cl K) u = (I.orbitPolynomialEval h3 hk xs s0 i Q : I.U → Cl K) u := by
  obtain ⟨S, hS, hv⟩ := I.exists_finite_forall_kernel_vanishes_off (I.orbitPolynomialEval h3 hk xs s0 i)
  refine ⟨S, hS, fun x Q hQ u hu => ?_⟩
  have hxR : x ∈ I.stageSubring h3 hk xs s0 i := hQ ▸ I.mk_orbitPolynomialEval_mem_stageSubring h3 hk xs s0 i Q
  have hle := I.stageIndex_le h3 hk xs s0 hxs hxR
  have hL : I.coherentLift h3 hk xs s0 hxs x = I.orbitPolynomialEval h3 hk xs s0 i
      (MvPolynomial.rename (fun v => ⟨v.1, I.stableOrbitFinset_mono h3 hk xs s0 hle v.2⟩)
        (I.chosenStagePolynomial h3 hk xs s0 hxs x)) := (I.orbitPolynomialEval_rename_inclusion h3 hk xs s0 hle _).symm
  have h0 := hv (MvPolynomial.rename (fun v => ⟨v.1, I.stableOrbitFinset_mono h3 hk xs s0 hle v.2⟩)
        (I.chosenStagePolynomial h3 hk xs s0 hxs x) - Q) (by
      rw [map_sub, map_sub, ← hL, I.mk_coherentLift, hQ, sub_self]) u hu
  rw [map_sub, ← hL] at h0
  simpa [sub_eq_zero] using h0

end

end In
end
end GenusZeroMaximalIdealLemmas
end G
end PadicSections
