import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic

namespace ArtinSoluble

variable {A R G X Ω κ : Type} [CommRing A] [CommRing R] [Group G] [TopologicalSpace G]
  [AddCommGroup X] [Module R X] [Module A X] [MulAction G Ω] {π : Representation R G X} {J : Set G} {Z Z' : Set Ω}
  {h : G → X} {b : Ω × Ω → X} {z : Ω}

namespace SymbolUnion

omit [TopologicalSpace G] in
theorem smul_mem_iff (hZ : ∀ g : G, ∀ z ∈ Z, g • z ∈ Z) (g : G) (z : Ω) : g • z ∈ Z ↔ z ∈ Z :=
  ⟨fun h => by simpa using hZ g⁻¹ _ h, hZ g z⟩

theorem restrict (a : IsSymbol A π J Z' b) (hZ : ∀ g : G, ∀ z ∈ Z, g • z ∈ Z) (hle : Z ⊆ Z') :
    IsSymbol A π J Z ((Z ×ˢ Z).indicator b) where
  zero _ _ h := Set.indicator_of_notMem (s := Z ×ˢ Z) (a := (_, _)) h _
  add z h z' h' z'' h'' := by simpa [h, h', h''] using a.add z (hle h) z' (hle h') z'' (hle h'')
  equiv g z z' := by by_cases h : z ∈ Z <;> by_cases h' : z' ∈ Z <;> simp [smul_mem_iff hZ, h, h', a.equiv]
  unr z h g hg := by simp [a.unr z (hle h) g hg]
  cont z h := (a.cont z (hle h)).congr fun g => by simp [h, hZ g z h]

theorem of_family (a : IsContCocycle A π J h) (hπ : ∀ x, IsContCocycle A π J (cobd π x))
    (hZ : ∀ g : G, ∀ z ∈ Z, g • z ∈ Z) {y : Ω → X} (hy : ∀ g : G, ∀ z ∈ Z, y (g • z) = π g (y z) - h g) :
    IsSymbol A π J Z ((Z ×ˢ Z).indicator fun t => y t.1 - y t.2) := by
  have key : ∀ z ∈ Z, ∀ g : G, h g - cobd π (y z) g = (Z ×ˢ Z).indicator (fun t => y t.1 - y t.2) (z, g • z) :=
    fun z hz g => by simp [hz, hZ g z hz, hy]; abel
  refine ⟨fun _ _ h => Set.indicator_of_notMem (s := Z ×ˢ Z) (a := (_, _)) h _, fun z h z' h' z'' h'' => by simp [h, h', h''], fun g z z' => ?_,
    fun z hz g hg => by rw [← key z hz, a.unr g hg, (hπ _).unr g hg, sub_self],
    fun z hz => (a.cont.sub (hπ _).cont).congr (key z hz)⟩
  by_cases h : z ∈ Z <;> by_cases h' : z' ∈ Z <;> simp [smul_mem_iff hZ, h, h', hy]

theorem bijOn (hπ : ∀ x, IsContCocycle A π J (cobd π x)) (hZ : ∀ g : G, ∀ z ∈ Z, g • z ∈ Z) (hz : z ∈ Z) {v : κ → Ω}
    (hZ' : ∀ w, w ∈ Z' ↔ w ∈ Z ∨ ∃ i, ∃ g : G, g • v i = w) (hvZ : ∀ i, v i ∉ Z)
    (hv : ∀ i j (g : G), g • v i = v j → i = j) :
    Set.BijOn (fun b : Ω × Ω → X => ((Z ×ˢ Z).indicator b, fun i => b (v i, z))) {b | IsSymbol A π J Z' b}
      {x | IsSymbol A π J Z x.1 ∧ ∀ i (g : G), g • v i = v i → x.1 (z, g • z) = π g (x.2 i) - x.2 i} := by
  classical
  have hle : Z ⊆ Z' := fun w h => (hZ' w).2 (.inl h)
  have hvi : ∀ i, v i ∈ Z' := fun i => (hZ' _).2 (.inr ⟨i, 1, one_smul _ _⟩)
  have st : ∀ g : G, ∀ z ∈ Z', g • z ∈ Z' := fun g w h =>
    (hZ' _).2 (((hZ' w).1 h).imp (hZ g w) fun ⟨i, k, e⟩ => ⟨i, g * k, by rw [mul_smul, e]⟩)
  refine ⟨fun b (a : IsSymbol ..) => ⟨restrict a hZ hle, fun i g hg => ?_⟩,
    fun b (a : IsSymbol ..) b' a' e => a.ext a' st (hle hz) (fun g => ?_) fun w hw => ?_, ?_⟩
  · simpa [hz, hZ g z hz, hg] using a.cocycle_eq st (hle hz) (hvi i) g
  · simpa [hz, hZ g z hz] using congrArg (·.1 (z, g • z)) e
  · rcases (hZ' w).1 hw with h | ⟨i, g, rfl⟩
    · exact ⟨1, by simpa [hz, h] using congrArg (·.1 (w, z)) e⟩
    · exact ⟨g⁻¹, by simpa using congrArg (·.2 i) e⟩
  · rintro ⟨b, x⟩ ⟨a : IsSymbol A π J Z b, hx⟩
    obtain ⟨y, hy⟩ := (a.cocycle hZ hz).exists_family hv x hx
    refine ⟨_, of_family (a.cocycle hZ hz) hπ st (y := fun w => if w ∈ Z then b (w, z) else y w) fun g w hw => ?_,
      Prod.ext (funext fun ⟨w, w'⟩ => ?_) (funext fun i => ?_)⟩
    · rcases (hZ' w).1 hw with h | ⟨i, k, rfl⟩
      · simp [h, hZ g w h, a.cocycle_eq hZ hz h g]
      · simp only [smul_mem_iff hZ, hvZ, if_false, ← mul_smul, hy, (a.cocycle hZ hz).mul g k, map_sub,
          map_mul, Module.End.mul_apply]; abel
    · by_cases h : w ∈ Z ∧ w' ∈ Z
      · simp [h.1, h.2, hle h.1, hle h.2, a.eq_sub hz h.1 h.2]
      · exact (Set.indicator_of_notMem (s := Z ×ˢ Z) (a := (_, _)) h _).trans (a.zero _ _ h).symm
    · simpa [hvi, hle hz, hz, hvZ, a.self] using hy i 1

end SymbolUnion
end ArtinSoluble
