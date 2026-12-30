import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Statement

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.Gl
theorem split_inf (E : Type) [Field E] [NumberField E] [IsCMField E] : {w : Pl E | conjPlace E w ≠ w}.Infinite := by
  intro hT
  let cc := IsCMField.ringOfIntegersComplexConj E
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 E, cc a ≠ a := by
    by_contra! h
    refine IsCMField.complexConj_ne_one E (AlgEquiv.ext fun x => ?_)
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
    have : ∀ a : 𝓞 E, IsCMField.complexConj E (algebraMap _ E a) = algebraMap _ E a :=
      fun a => congrArg (algebraMap _ E) (h a)
    rw [map_div₀, this, this]; rfl
  have c2 : cc (cc a) = a := RingOfIntegers.ext (IsCMField.complexConj_apply_apply E _)
  let N : ℕ := 2 * ∏ w ∈ hT.toFinset, Ideal.absNorm w.asIdeal
  have N0 : N ≠ 0 := mul_ne_zero two_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ =>
    Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  let x : 𝓞 E := N * (a - cc a)
  have x0 : x ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 N0) (sub_ne_zero.2 ha.symm)
  have cx : cc x = -x := by simp only [x, map_mul, map_natCast, map_sub, c2]; ring
  have nu : ¬ IsUnit (1 + x) := by
    rintro ⟨u, hu⟩
    have lt : ∀ v : InfinitePlace E, v ((u⁻¹ : (𝓞 E)ˣ) : 𝓞 E) < 1 := fun v => by
      have h1 : v ((u⁻¹ : (𝓞 E)ˣ) : 𝓞 E) * v ((1 + x : 𝓞 E) : E) = 1 := by
        rw [← map_mul, ← hu]
        change v (algebraMap _ E _ * algebraMap _ E _) = 1
        rw [← map_mul, u.inv_mul, map_one, map_one]
      have h2 : conj (v.embedding x) = -v.embedding x := by
        rw [← IsCMField.complexEmbedding_complexConj, ← map_neg]
        exact congrArg (fun z : 𝓞 E => v.embedding z) cx
      have h3 : (v.embedding x).re = 0 := by have := congrArg Complex.re h2; simp at this; linarith
      have h4 : v.embedding x ≠ 0 := by simpa using x0
      have h5 : (v.embedding x).im ≠ 0 := fun e => h4 (Complex.ext h3 e)
      have h6 : 1 < v ((1 + x : 𝓞 E) : E) := by
        rw [← v.norm_embedding_eq]
        refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [h3, h5]
      have h7 : 0 ≤ v ((u⁻¹ : (𝓞 E)ˣ) : 𝓞 E) := apply_nonneg _ _
      nlinarith
    obtain ⟨v⟩ : Nonempty (InfinitePlace E) := inferInstance
    exact (InfinitePlace.one_le_of_lt_one (w := v) (u⁻¹).ne_zero fun z _ => lt z).not_gt (lt v)
  obtain ⟨P, hP, m⟩ := exists_max_ideal_of_mem_nonunits nu
  let w : Pl E := ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField E)⟩
  have hN : (N : 𝓞 E) ∈ P := by
    by_cases h : conjPlace E w = w
    · have : 1 + x ∈ (conjPlace E w).asIdeal := h.symm ▸ m
      have : cc (1 + x) ∈ P := this
      rw [map_add, map_one, cx] at this
      have := add_mem m this
      simp only [N, Nat.cast_mul]
      exact P.mul_mem_right _ (by convert this using 1; push_cast; ring)
    · obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun w : Pl E => Ideal.absNorm w.asIdeal) (hT.mem_toFinset.2 h)
      simp only [N, hd, Nat.cast_mul]
      exact P.mul_mem_left _ (P.mul_mem_right _ (Ideal.absNorm_mem P))
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa [x] using sub_mem m (P.mul_mem_right (a - cc a) hN)))

variable {k : Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)}

theorem half_ex : Nonempty (Half k) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Pl k)
  refine ⟨⟨{w | f w < f (conjPlace k w)}, fun w => ?_, fun w h h' => ?_⟩⟩
  · simp only [Set.mem_ofPred_eq, cPl_cPl]
    rw [← ne_iff_lt_or_gt, hf.ne_iff, ne_comm]
  · simp only [Set.mem_ofPred_eq, cPl_cPl] at h h'; omega
theorem W_inf (hf : Half k) : hf.W.Infinite := fun h => split_inf k ((h.union (h.image (conjPlace k))).subset
  fun w hw => ((hf.spec w).1 hw).imp id fun h => ⟨_, h, cPl_cPl w⟩)
theorem W_spl {hf : Half k} {w} (h : w ∈ hf.W) : conjPlace k w ≠ w := (hf.spec w).2 (.inl h)
theorem c_tend : Tendsto (conjPlace k) cofinite cofinite :=
  (Function.LeftInverse.injective cPl_cPl).tendsto_cofinite
theorem sph_ae (hA : AutomorphicRepresentationsGL.All) (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)) : ∀ᶠ u in cofinite, (Pi.loc u).Sph :=
  (hA.G.flath k n Pi).unr.mono fun u h => h _ (hA.B.locF k n Pi u).1
theorem ev_ex (hA : AutomorphicRepresentationsGL.All) (hS : SphericalVectorMultiplicityOne) {w : Pl k} {ρ : Rp (AutomorphicComparison.GLv (Fin n) w)} (h : ρ.Good) (g) :
    ∃ t, HeckeActsByScalar ρ (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) g t := by
  by_cases s : ρ.Sph
  · obtain ⟨y, y0, hy⟩ := s
    have f := finite_doubleCoset_of_compact_open SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact g
    obtain ⟨t, ht⟩ := (hS hA k n w ρ h).2 y _ y0 hy fun u hu => doubleCosetAverage_fixed f hy hu
    refine ⟨t, fun z hz => ?_⟩
    obtain ⟨a, rfl⟩ := (hS hA k n w ρ h).2 y z y0 hy hz
    rw [smul_comm, ← ht]
    exact (congrArg _ (funext fun x => map_smul _ _ _)).trans 
      (linearMap_doubleCosetAverage f (a • LinearMap.id : ρ.Y →ₗ[ℂ] ρ.Y) fun x => ρ.π x y).symm
  · refine ⟨0, fun y hy => ?_⟩
    obtain rfl : y = 0 := by_contra fun e => s ⟨y, e, hy⟩
    simp [av]
variable (Z : Setup n B C S)
theorem mem_level_iff_mem_integralGL {w} (h : w ∉ S) (h' : conjPlace k w ≠ w) {x} (hx : x ∈ LocalUnitarySubgroup₂ B C w) :
    x ∈ Z.F.K ↔ splitPlaceProjection C (Z.F.ψ w h) x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := Z.Q.KL (Z.idx w h h') x hx
theorem splitPlaceEmbedding_injOn {w} (h : w ∉ S) (h' : conjPlace k w ≠ w) : Set.InjOn (splitPlaceProjection C (Z.F.ψ w h)) (LocalUnitarySubgroup₂ B C w) :=
  Z.Q.inj (Z.idx w h h')
theorem good_ae (hA : AutomorphicRepresentationsGL.All) (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)) (L : Lev k) : ∀ᶠ u in cofinite,
    u ∉ S ∧ L.M u = 1 ∧ (Pi.loc u).Sph ∧ (Pi.loc (conjPlace k u)).Sph :=
  S.eventually_cofinite_notMem.and ((L.fin.eventually_cofinite_notMem.mono fun _ h => not_not.1 h).and
    ((sph_ae hA Pi).and (c_tend.eventually (sph_ae hA Pi))))
theorem enum {u} (h : u ∉ S) (h' : conjPlace k u ≠ u) : ∃ g : ℕ → FiniteAdelicUnitaryGroup₄ B C, (∀ j, g j ∈ LocalUnitarySubgroup₂ B C u) ∧
    ∀ x ∈ LocalUnitarySubgroup₂ B C u, ∃ j, (g j)⁻¹ * x ∈ Z.F.K := by
  have : Countable (AutomorphicComparison.GLv (Fin n) u ⧸ SymplecticTransfer.IntegralGLSubgroup u (Fin n)) :=
    have := QuotientGroup.discreteTopology (SymplecticTransfer.integralGLSubgroup_open (v := u) (ι := Fin n))
    have := QuotientGroup.mk_surjective.denseRange.separableSpace
      (QuotientGroup.continuous_mk (N := SymplecticTransfer.IntegralGLSubgroup u (Fin n)))
    TopologicalSpace.separableSpace_iff_countable.1 this
  obtain ⟨e, he⟩ := exists_surjective_nat (AutomorphicComparison.GLv (Fin n) u ⧸ SymplecticTransfer.IntegralGLSubgroup u (Fin n))
  choose g g1 g2 using fun i => exists_mem_Gv_iw_eq Z.H h' (Z.F.ψ _ h) (e i).out
  refine ⟨g, g1, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := he (QuotientGroup.mk (splitPlaceProjection C (Z.F.ψ u h) x))
  refine ⟨j, ?_⟩
  rw [mem_level_iff_mem_integralGL Z h h' (mul_mem (inv_mem (g1 j)) hx), map_mul, map_inv, g2, hj]
  exact QuotientGroup.eq.1 (Quotient.out_eq _)
end UnitaryTraceComparison.Gl
namespace UnitaryTraceComparison
open Gl
theorem tSeq (hS : SphericalVectorMultiplicityOne) : SplitPlaceSequenceHolds := by
  intro hA n l _ k _ _ B _ _ _ _ _ C S Z c ι _ _ _
  refine ⟨half_ex, fun Pi L hf => ?_⟩
  have ae := good_ae (S := S) hA Pi L
  let P := {u // u ∈ hf.W ∧ u ∉ S ∧ L.M u = 1 ∧ (Pi.loc u).Sph ∧ (Pi.loc (conjPlace k u)).Sph}
  have : Nonempty P := let ⟨u, h⟩ := ((W_inf hf).frequently_cofinite.and_eventually ae).exists; ⟨⟨u, h⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (P × ℕ)
  choose g g1 g2 using fun u : P => enum Z u.2.2.1 (W_spl u.2.1)
  choose t ht using fun (u : P) j => ev_ex hA hS (hA.B.locF k n Pi u.1).1.1 (splitPlaceProjection C (Z.F.ψ _ u.2.2.1) (g u j))
  refine ⟨fun i => (e i).1.1, ⟨fun i => g (e i).1 (e i).2, fun i => t (e i).1 (e i).2⟩,
    fun i => ⟨(e i).1.2.1, (e i).1.2.2.1, (e i).1.2.2.2.1, g1 _ _⟩,
    fun i hi => ⟨(e i).1.2.2.2.2.1, (e i).1.2.2.2.2.2, ht _ _⟩, ae.mono fun u hu hW => ?_⟩
  have key : ∀ x ∈ LocalUnitarySubgroup₂ B C u, ∃ i, (e i).1.1 = u ∧ ∃ a ∈ Z.F.K, ∃ a' ∈ Z.F.K,
      x = a * g (e i).1 (e i).2 * a' := fun x hx => by
    obtain ⟨j, hj⟩ := g2 ⟨u, hW, hu⟩ x hx
    obtain ⟨i, hi⟩ := he (⟨u, hW, hu⟩, j)
    exact ⟨i, by rw [hi], 1, one_mem _, _, hj, by simp [hi]⟩
  exact ⟨let ⟨i, h, _⟩ := key 1 (one_mem _); ⟨i, h⟩, key⟩
end UnitaryTraceComparison
