import Gln.ForMathlib.NumberTheory.Buildings.Apartment
import Gln.ForMathlib.NumberTheory.Buildings.Decomposition
import Gln.ForMathlib.NumberTheory.Buildings.MoyPrasad

open Module

namespace Science.Buildings

section Building

variable {R K V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V]
  [IsScalarTower R K V]

theorem mem_building_iff_isChain (s : Finset (LatticeClass R K V)) :
    s ∈ building R K V ↔
      s.Nonempty ∧ IsChain (fun L L' : Lattice R K V => L.1 ≤ L'.1) {L | L.toClass ∈ s} :=
  letI := normedField R K
  haveI := isUltrametricDist_normedField R K
  haveI := integers_normedField R K
  mem_building_iff_isChain' s

theorem exists_apartment {ι : Type*} [Finite ι] (b₀ : Basis ι K V)
    {s t : Finset (LatticeClass R K V)} (hs : s ∈ building R K V) (ht : t ∈ building R K V) :
    ∃ b : Basis ι K V, s ∈ apartment R b ∧ t ∈ apartment R b :=
  letI := normedField R K
  haveI := isUltrametricDist_normedField R K
  haveI := integers_normedField R K
  exists_apartment' b₀ hs ht

theorem exists_isSimplicialIso_apartment {ι : Type*} [Finite ι] (b b' : Basis ι K V) :
    ∃ g : V ≃ₗ[K] V, IsSimplicialIso (apartment R b) (apartment R b') (g • ·) ∧
      ∀ Λ ∈ SimpleHomotopy.verts (apartment R b).faces ∩ SimpleHomotopy.verts (apartment R b').faces, g • Λ = Λ :=
  letI := normedField R K
  haveI := isUltrametricDist_normedField R K
  haveI := integers_normedField R K
  exists_isSimplicialIso_apartment' b b'

theorem isBuilding {n : ℕ} (hn : 0 < n) (hV : finrank K V = n + 1) {W : Type*} [Group W]
    (cs : CoxeterSystem (affineA n) W) :
    IsBuilding cs (building R K V)
      (Set.range fun b : Basis (Fin (n + 1)) K V => apartment R b) := by
  have := Module.finite_of_finrank_eq_succ hV
  let b₀ := finBasisOfFinrankEq K V hV
  refine ⟨⟨_, b₀, rfl⟩, ?_, ?_, fun s hs t ht => ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩ s hs
    exact hs.1
  · rintro _ ⟨b, rfl⟩
    let _ := normedField R K
    have := isUltrametricDist_normedField R K
    have := integers_normedField R K
    exact exists_isSimplicialIso_coxeterComplex (R := R) (n := n) b hn cs
  · obtain ⟨b, hb⟩ := exists_apartment b₀ hs ht
    exact ⟨_, ⟨b, rfl⟩, hb⟩
  · rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ s t hs ht hs' ht'
    obtain ⟨g, hg, h⟩ := exists_isSimplicialIso_apartment (R := R) b b'
    have key {c : Basis (Fin (n + 1)) K V} {s} (hs : s ∈ apartment R c) (v) (hv : v ∈ s) :
        v ∈ SimpleHomotopy.verts (apartment R c).faces := ((apartment R c).isRelLowerSet_faces hs).2
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    exact ⟨_, hg, fun v hv => h v ⟨key hs v hv, key hs' v hv⟩,
      fun v hv => h v ⟨key ht v hv, key ht' v hv⟩⟩


theorem cartan_decomposition {π : R} (hπ : Irreducible π) {n : ℕ} (g : GL (Fin n) K) :
    ∃! a : Fin n → ℤ, Antitone a ∧ ∃ k₁ k₂ : GL (Fin n) R,
      g.1 = k₁.1.map (algebraMap R K) * Matrix.diagonal (fun i => algebraMap R K π ^ a i) *
        k₂.1.map (algebraMap R K) :=
  letI := normedField R K
  haveI := isUltrametricDist_normedField R K
  haveI := integers_normedField R K
  cartan_decomposition' hπ g

theorem iwahori_bruhat_decomposition {π : R} (hπ : Irreducible π) {n : ℕ} (g : GL (Fin n) K) :
    ∃! w : Equiv.Perm (Fin n) × (Fin n → ℤ), ∃ k₁ ∈ iwahori R n, ∃ k₂ ∈ iwahori R n,
      g.1 = k₁.1.map (algebraMap R K) *
        (w.1.permMatrix K * Matrix.diagonal fun i => algebraMap R K π ^ w.2 i) *
        k₂.1.map (algebraMap R K) :=
  letI := normedField R K
  haveI := isUltrametricDist_normedField R K
  haveI := integers_normedField R K
  iwahori_bruhat_decomposition' hπ g

end Building

section Norms

variable {K V : Type*} [NormedField K] [IsUltrametricDist K] [AddCommGroup V] [Module K V]
  {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K]
  [Module R V] [IsScalarTower R K V]

theorem exists_face_of_ultraNorm [CompleteSpace K] [Module.Finite K V]
    (hR : (NormedField.valuation (K := K)).Integers R) (x : UltraNorm K V) :
    (∀ t > 0, ∃ L : Lattice R K V, (L.1 : Set V) = {v | x v ≤ t}) ∧
      ∃ s ∈ building R K V, ∀ L : Lattice R K V,
        L.toClass ∈ s ↔ ∃ t > 0, (L.1 : Set V) = {v | x v ≤ t} := by
  have := Fact.mk hR
  have := hR.isFractionRing
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ := generates_of_irreducible (K := K) hπ
  have hx := x.formsBounded_of_completeSpace hϖ
  obtain ⟨b, hb, -⟩ := UltraNorm.exists_isOrthogonal_pair_of_formsBounded hϖ (finBasis K V) hx hx
  simp only [Set.ext_iff]
  exact ⟨fun t ht => let ⟨_, h⟩ := Lattice.exists_ball (R := R) hb ht; ⟨_, h⟩,
    exists_face_of_isOrthogonal hb⟩

theorem exists_ultraNorm_of_face (hR : (NormedField.valuation (K := K)).Integers R)
    {s : Finset (LatticeClass R K V)} (hs : s ∈ building R K V) :
    ∃ x : UltraNorm K V, ∀ L : Lattice R K V,
      L.toClass ∈ s ↔ ∃ t > 0, (L.1 : Set V) = {v | x v ≤ t} := by
  have := Fact.mk hR
  have := hR.isFractionRing
  simp only [Set.ext_iff]
  exact exists_ultraNorm_of_face' hs

end Norms

end Science.Buildings
