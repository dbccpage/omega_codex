import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.RankAndTraces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.CommonDenominator

noncomputable section
namespace ProPGrothendieck.IR
open Module
variable {P K V U : Type} [CommRing P] [IsDomain P] [TopologicalSpace P] [IsTopologicalRing P] [Field K] [Algebra P K] [IsFractionRing P K] [Group V] [TopologicalSpace V] [Group U] [TopologicalSpace U]
def g3p {V R : Type} [Group V] [CommRing R] (ω χ : V →* R) (v c s : V → R) : Prop := ∀ x y, s (x * y) = s x + ω x * s y + v x * χ x * c y
def g3π (R : Type) [CommRing R] {U : Type} (k : U → U) : End R (U × U → R) := LinearMap.funLeft R R (Prod.map k k)
theorem action_commutatorValues {R V U : Type} [CommRing R] [Group V] [Group U] {j : U →* V} (k : MulAut U) {k' : V → V} (e : ∀ y, j (k y) = k' (j y)) (f : V → R) : g3π R k (commutatorValues R j f) = commutatorValues R j (f ∘ k') :=
  funext fun q => congrArg f (by rw [← e]; simp)
theorem mem_cocycleImageSpan_algebraMap_iff {ψ : V →* P} {f : V → K} : f ∈ cocycleImageSpan (algebraMap P K) ψ ↔ f ∈ continuousWithDenominator P K V ∧ g3c ((algebraMap P K).toMonoidHom.comp ψ) f := by
  refine ⟨fun m => ⟨Submodule.span_le.2 (by rintro _ ⟨b, m, rfl⟩; exact algebraMap_comp_mem_continuousWithDenominator (mem_Zc_iff_continuous_cocycle.1 m).1) m, twisted_cocycle_of_mem_cocycleImageSpan m⟩, ?_⟩
  rintro ⟨⟨d, n, g, c, e⟩, m⟩
  have t : algebraMap P K d ≠ 0 := by simpa using n
  refine (Submodule.smul_mem_iff _ t).1 (Submodule.subset_span ⟨g, mem_Zc_iff_continuous_cocycle.2 ⟨c, fun u v => IsFractionRing.injective P K ?_⟩, funext e⟩)
  simp only [e, m u v, map_add, map_mul]
  simp
  ring
section
variable (P) (j : U →* V) (θ : U →* K) (E : Submodule K (V → K)) (C : Submodule K (U × U → K)) (D : Set (End K (U × U → K)))
def splitsDeformation (v : U → K) (T : End K (U × U → K)) : Prop := (∀ c ∈ E, ∃ s ∈ continuousWithDenominator P K U, g3p θ θ v (c ∘ j) s ∧ T (commutatorValues K j c) = commutatorValues K (.id U) s) ∧ ∀ π ∈ D, ∀ c ∈ E, T (π (commutatorValues K j c)) - π (T (commutatorValues K j c)) ∈ C
variable {P j θ E C D}
omit [TopologicalSpace V] in
theorem splitsDeformation_add_smul {v v' T T'} (h : splitsDeformation P j θ E C D v T) (h' : splitsDeformation P j θ E C D v' T') (a : K) : splitsDeformation P j θ E C D (v + a • v') (T + a • T') := by
  refine ⟨fun c m => ?_, fun π n c m => ?_⟩
  · obtain ⟨s, a1, a2, a3⟩ := h.1 c m
    obtain ⟨s', b1, b2, b3⟩ := h'.1 c m
    exact ⟨s + a • s', add_mem a1 (Submodule.smul_mem _ _ b1), fun x y => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a2 x y, b2 x y]; ring, by simp [a3, b3]⟩
  · convert add_mem (h.2 π n c m) (Submodule.smul_mem _ a (h'.2 π n c m)) using 1
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_sub]
    abel
omit [TopologicalSpace V] in
theorem splitsDeformation_zero : splitsDeformation P j θ E C D 0 0 := ⟨fun _ _ => ⟨0, zero_mem _, fun _ _ => by simp, by simp⟩, fun _ _ _ _ => by simp⟩
variable (P j θ E C D) in
def splitDirections : Submodule K (U → K) where
  carrier := {v | ∃ T, splitsDeformation P j θ E C D v T}
  zero_mem' := ⟨0, splitsDeformation_zero⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by simpa only [one_smul] using splitsDeformation_add_smul a b 1⟩
  smul_mem' := fun r _ ⟨_, b⟩ => ⟨_, by simpa only [zero_add] using splitsDeformation_add_smul splitsDeformation_zero b r⟩
end
theorem hasInvariantCupProductPrimitives_of_split {Γ : Type} [Group Γ] (N : Subgroup Γ) [hN : N.Normal] (a : Γ →* MulAut V) (a' : Γ →* MulAut U) {j : U →* V} (cj : Continuous j) (nj : j.range.Normal) (e : ∀ g y, j (a' g y) = a g (j y))
    (ca : ∀ g, Continuous (a g)) (ca' : ∀ g, Continuous (a' g)) {χ ψ : V →* P} {θ : U →* P} (cχ : Continuous χ) (cψ : Continuous ψ) (hθ : ∀ y, χ (j y) = θ y) (hψ : ∀ y, ψ (j y) = 1)
    (aχ : ∀ g y, χ (a g y) = χ y) (aψ : ∀ g y, ψ (a g y) = ψ y) {y0 : U} (h0 : θ y0 ≠ 1) [Module.Finite P (ContinuousTwistedCocycles χ)] [Module.Finite P (ContinuousTwistedCocycles ψ)] (C : Submodule K (U × U → K))
    (c1 : ∀ g, ∀ f ∈ C, g3π K (a' g) f ∈ C) (c2 : ∀ s ∈ cocycleImageSpan (algebraMap P K) θ, ∃ b ∈ cocycleImageSpan (algebraMap P K) (ψ * χ), commutatorValues K (.id U) s - commutatorValues K j b ∈ C)
    (c3 : ∀ b ∈ cocycleImageSpan (algebraMap P K) (ψ * χ), commutatorValues K j b ∈ C → commutatorValues K j b = 0) (D : Set (End K (U × U → K))) (hD : D = (fun g => g3π K (a' g)) '' N)
    (hη : ∃ η ∈ Submodule.span K D, (∀ c ∈ cocycleImageSpan (algebraMap P K) χ, η (commutatorValues K j c) = commutatorValues K j c) ∧ ∀ b ∈ cocycleImageSpan (algebraMap P K) (ψ * χ), η (commutatorValues K j b) = 0)
    (pr : ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, ∃ d : P, d ≠ 0 ∧ ∃ b, Continuous b ∧ g3p (ψ * χ) χ (d • v) c b)
    (sp : ∀ v ∈ ContinuousTwistedCocycles ψ, (algebraMap P K ∘ v) ∘ j ∈ splitDirections P j ((algebraMap P K).toMonoidHom.comp θ) (cocycleImageSpan (algebraMap P K) χ) C D) {M : Set (V → V)} (hM : ∀ k ∈ M, ∃ g, k = a g) : HasInvariantCupProductPrimitives χ ψ M := by
  set A := algebraMap P K
  set r := commutatorValues K j
  set S := splitsDeformation P j (A.toMonoidHom.comp θ) (cocycleImageSpan A χ) C D
  set ω := A.toMonoidHom.comp (ψ * χ)
  have hω : ∀ y, ω (j y) = A (θ y) := fun y => by simp [ω, hθ, hψ]
  have i := IsFractionRing.injective P K
  have y1 : ω (j y0) ≠ 1 := fun z => h0 (i ((hω _).symm.trans (z.trans (map_one A).symm)))
  have mz : ∀ c : ContinuousTwistedCocycles χ, A ∘ c.1 ∈ cocycleImageSpan A χ := fun c => Submodule.subset_span ⟨_, c.2, rfl⟩
  have uq : ∀ {v T T'}, S v T → S v T' → ∀ c ∈ cocycleImageSpan A χ, T (r c) - T' (r c) ∈ C := fun {v T T'} s s' c m => by
    have t := splitsDeformation_add_smul s s' (-1)
    obtain ⟨η, η1, η2, η3⟩ := hη
    have k : (∀ f ∈ C, η f ∈ C) ∧ (T + (-1 : K) • T') (η (r c)) - η ((T + (-1 : K) • T') (r c)) ∈ C := by
      clear η2 η3
      induction η1 using Submodule.span_induction with
      | mem π n => exact ⟨by obtain ⟨g, -, rfl⟩ := hD.le n; exact c1 g, t.2 π n c m⟩
      | zero => simp
      | add _ _ _ _ a b => exact ⟨fun f n => add_mem (a.1 f n) (b.1 f n), by convert add_mem a.2 b.2 using 1; simp only [LinearMap.add_apply, map_add]; abel⟩
      | smul q _ _ a => exact ⟨fun f n => C.smul_mem q (a.1 f n), by convert C.smul_mem q a.2 using 1; simp only [LinearMap.smul_apply, map_smul, smul_sub]⟩
    obtain ⟨u, u1, u2, u3⟩ := t.1 c m
    obtain ⟨b, b1, b2⟩ := c2 u (mem_cocycleImageSpan_algebraMap_iff.2 ⟨u1, fun x y => by simpa using u2 x y⟩)
    have := add_mem k.2 (k.1 _ b2)
    rw [η2 c m, map_sub, η3 b b1, ← u3] at this
    simpa only [r, sub_zero, sub_add_cancel, LinearMap.add_apply, LinearMap.smul_apply, neg_one_smul, ← sub_eq_add_neg, LinearMap.sub_apply] using this
  have pi := fun g => action_commutatorValues (R := K) (a' g) (e g)
  have pm : ∀ g g' f, g3π K (a' (g * g')) f = g3π K (a' g') (g3π K (a' g) f) := fun g g' f => by rw [map_mul]; rfl
  have az : ∀ g, ∀ c ∈ cocycleImageSpan A χ, c ∘ a g ∈ cocycleImageSpan A χ := fun g c m => comp_mem_cocycleImageSpan (a g).toMonoidHom (ca g) (aχ g) m
  have cg : ∀ g {v T}, S v T → S (v ∘ a' g) (g3π K (a' g) * T * g3π K (a' g⁻¹)) := fun g v T s => ⟨fun c m => by
    obtain ⟨u, u1, u2, u3⟩ := s.1 _ (az g⁻¹ c m)
    refine ⟨u ∘ a' g, comp_mem_continuousWithDenominator (ca' g) u1, fun x y => ?_, ?_⟩
    · simp [u2 _ _, ← hθ, e, aχ]
    · rw [End.mul_apply, End.mul_apply, pi, u3]
      exact action_commutatorValues (a' g) (fun _ => rfl) _, fun π n' c m => by
    obtain ⟨q, n, rfl⟩ := hD.le n'
    have := c1 g _ (s.2 _ (hD.ge ⟨_, hN.conj_mem q n g, rfl⟩) _ (az g⁻¹ c m))
    simp only [← pi, map_sub, End.mul_apply, ← pm] at this ⊢
    simpa [mul_assoc] using this⟩
  let Rl : (V → K) → (V → K) → (V → K) → Prop := fun v c s => s ∈ continuousWithDenominator P K V ∧ g3p ω (A.toMonoidHom.comp χ) v c s ∧ ∃ T, S (v ∘ j) T ∧ r s - T (r c) ∈ C
  have U1 : ∀ {v c s s'}, c ∈ cocycleImageSpan A χ → Rl v c s → Rl v c s' → ∃ q : K, s - s' = q • fun u => ω u - 1 := fun {v c s s'} m ⟨a1, a2, T, a3, a4⟩ ⟨b1, b2, T', b3, b4⟩ => by
    have z : s - s' ∈ cocycleImageSpan A (ψ * χ) := mem_cocycleImageSpan_algebraMap_iff.2 ⟨sub_mem a1 b1, fun x y => by simp only [Pi.sub_apply, a2 x y, b2 x y]; ring⟩
    refine (commutatorValues_eq_zero_iff_coboundary (twisted_cocycle_of_mem_cocycleImageSpan z) nj y1).1 (c3 _ z ?_)
    convert add_mem (sub_mem a4 b4) (uq a3 b3 c m) using 1
    rw [map_sub]
    abel
  have U2 : ∀ {v c s s'}, c ∈ cocycleImageSpan A χ → Rl v c s → Rl v c s' → s (j y0) = s' (j y0) → s = s' := fun m a b t => by
    obtain ⟨q, z⟩ := U1 m a b
    have := congrFun z (j y0)
    rw [Pi.sub_apply, t, sub_self] at this
    rw [← sub_eq_zero, z, (mul_eq_zero.1 this.symm).resolve_right (sub_ne_zero.2 y1), zero_smul]
  have U3 : ∀ {v c s s'}, c ∈ cocycleImageSpan A χ → Rl v c s → Rl v c s' → ∀ y ∈ commutator V, s y = s' y := fun m a b y t => by
    obtain ⟨q, z⟩ := U1 m a b
    have : ω y = 1 := congrArg Units.val (Abelianization.commutator_subset_ker ω.toHomUnits t)
    simpa [this, sub_eq_zero] using congrFun z y
  have L1 : ∀ {v v' c s s'} (q : K), Rl v c s → Rl v' c s' → Rl (v + q • v') c (s + q • s') := fun q ⟨a1, a2, T, a3, a4⟩ ⟨b1, b2, T', b3, b4⟩ =>
    ⟨add_mem a1 (Submodule.smul_mem _ _ b1), fun x y => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a2 x y, b2 x y]; ring, _, splitsDeformation_add_smul a3 b3 q, by
      convert add_mem a4 (C.smul_mem q b4) using 1; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_sub]; abel⟩
  have L2 : ∀ {v c c' s s'} (q : K), c' ∈ cocycleImageSpan A χ → Rl v c s → Rl v c' s' → Rl v (c + q • c') (s + q • s') := fun q m ⟨a1, a2, T, a3, a4⟩ ⟨b1, b2, T', b3, b4⟩ =>
    ⟨add_mem a1 (Submodule.smul_mem _ _ b1), fun x y => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a2 x y, b2 x y]; ring, _, a3, by
      convert add_mem a4 (C.smul_mem q (add_mem b4 (uq b3 a3 _ m))) using 1; simp only [map_add, map_smul, smul_sub, smul_add]; abel⟩
  have ex : ∀ (v : ContinuousTwistedCocycles ψ) (c : ContinuousTwistedCocycles χ), ∃ s, Rl (A ∘ v.1) (A ∘ c.1) s ∧ s (j y0) = 0 := fun v c => by
    obtain ⟨T, t⟩ := sp _ v.2
    obtain ⟨d, n, b, b1, b2⟩ := pr _ v.2 _ c.2
    have n' : A d ≠ 0 := by simpa [A] using n
    have s1 := Submodule.smul_mem _ (A d)⁻¹ (algebraMap_comp_mem_continuousWithDenominator (K := K) b1)
    have s2 : g3p ω (A.toMonoidHom.comp χ) (A ∘ v.1) (A ∘ c.1) ((A d)⁻¹ • A ∘ b) := fun x y => by simp [b2 x y, ω]; field_simp
    generalize (A d)⁻¹ • A ∘ b = s at s1 s2
    obtain ⟨u, u1, u2, u3⟩ := t.1 _ (mz c)
    obtain ⟨f, f1, f2⟩ := c2 (s ∘ j - u) (mem_cocycleImageSpan_algebraMap_iff.2 ⟨sub_mem (comp_mem_continuousWithDenominator cj s1) u1, fun x y => by simp [s2 _ _, u2 x y, hω, hθ]; ring⟩)
    have o : (fun u => ω u - 1) ∈ cocycleImageSpan A (ψ * χ) := Submodule.subset_span ⟨_, character_sub_one_mem_Zc (ψ := ψ * χ) (cψ.mul cχ), funext fun _ => by simp [ω]⟩
    have o' := add_mem f1 (Submodule.smul_mem _ ((s (j y0) - f (j y0)) / (ω (j y0) - 1)) o)
    refine ⟨_, ⟨sub_mem s1 (mem_cocycleImageSpan_algebraMap_iff.1 o').1, fun x y => by simp only [Pi.sub_apply, s2 x y, twisted_cocycle_of_mem_cocycleImageSpan o' x y]; ring, T, t, ?_⟩, ?_⟩
    · rw [map_sub, map_add, (commutatorValues_eq_zero_iff_coboundary (twisted_cocycle_of_mem_cocycleImageSpan (Submodule.smul_mem _ _ o)) nj y1).2 ⟨_, rfl⟩, u3]
      convert f2 using 1
      rw [map_sub, show commutatorValues K (.id U) (s ∘ j) = r s from rfl]
      abel
    · simp [sub_ne_zero.2 y1]
  choose s s1 s2 using ex
  have e1 : ∀ (q : P) v v' c, s (v + q • v') c = s v c + q • s v' c := fun q v v' c => U2 (mz c) (s1 _ _) (by
    convert L1 (A q) (s1 v c) (s1 v' c) using 1 <;> funext y <;> simp [Algebra.smul_def (A := K), A]) (by simp [s2])
  have e2 : ∀ (q : P) v c c', s v (c + q • c') = s v c + q • s v c' := fun q v c c' => U2 (mz _) (s1 _ _) (by
    convert L2 (A q) (mz c') (s1 v c) (s1 v c') using 1 <;> funext y <;> simp [Algebra.smul_def (A := K), A]) (by simp [s2])
  obtain ⟨d, T, d0, t⟩ := exists_common_denominator_bilinear (LinearMap.mk₂ P s (fun v v' c => by simpa using e1 1 v v' c) (fun q v c => by simpa [show s 0 c = 0 by simpa using e1 1 0 0 c] using e1 q 0 v c)
    (fun v c c' => by simpa using e2 1 v c c') fun q v c => by simpa [show s v 0 = 0 by simpa using e2 1 v 0 0] using e2 q v 0 c) fun v c => (s1 v c).1
  simp only [LinearMap.mk₂_apply] at t
  refine ⟨d, T, d0, fun v c => ⟨(t v c).1, fun x y => i ?_, fun y m => ⟨fun z => i ?_, fun k n v' c' z z' => i ?_⟩⟩⟩
  · simp [(t v c).2, (s1 v c).2.1 x y, ω, A]
    ring
  · obtain ⟨T, u⟩ := sp _ v.2
    have vz := mem_Zc_iff_continuous_cocycle.1 v.2
    rw [(t v c).2, U3 (s' := A ∘ (v.1 * χ)) (mz c) (s1 v c) ⟨algebraMap_comp_mem_continuousWithDenominator (vz.1.mul cχ), fun x y => by simp [z, vz.2, ω]; ring, T, u, ?_⟩ y m]
    · simp [A, show χ y = 1 from congrArg Units.val (Abelianization.commutator_subset_ker χ.toHomUnits m)]
    · rw [(commutatorValues_eq_zero_iff_coboundary (twisted_cocycle_of_mem_cocycleImageSpan (mz c)) nj (y := y0) (by simpa [hθ, hω] using y1)).2 ⟨1, funext fun _ => by simp [z]⟩, map_zero, sub_zero]
      convert C.zero_mem
      funext q
      change A (v.1 (j _) * _) = 0
      simp only [map_mul j, map_inv j, twisted_cocycle_commutator vz.2, hψ]
      simp
  · obtain ⟨g, rfl⟩ := hM k n
    obtain ⟨a1, a2, T, a3, a4⟩ := s1 v c
    rw [(t _ _).2, (t _ _).2, U3 (s' := s v c ∘ a g) (mz c') (s1 v' c') ⟨comp_mem_continuousWithDenominator (ca g) a1, fun x y => by simp [z, z', a2 _ _, ω, aχ, aψ], _,
      by convert cg g a3 using 1; funext y; simp [z, e], ?_⟩ y m]
    · rfl
    · convert c1 g _ a4 using 1
      rw [map_sub, pi, End.mul_apply, End.mul_apply, pi]
      congr 4
      funext y
      simp [z']
end ProPGrothendieck.IR
