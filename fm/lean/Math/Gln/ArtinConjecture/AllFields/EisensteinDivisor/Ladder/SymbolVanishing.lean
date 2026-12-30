import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Site
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolVanishing.Thickening
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolVanishing.CentralTwistLift
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S T : F.Lev}

theorem SymbolVanishing.kills [IsLocalRing R] [IsArtinianRing R] [Algebra O R] (σ : Site Th n A S) {s} (bl : σ.IsBlindFlagInvariantSymbol 0 s)
    (sym : ∀ ξ β, IsSymmetry σ.𝒜.P ξ β → ξ s - m * β * s ∈ σ.ideal 0) {y : σ.𝒜.A →ₐ[O] R} (pt : σ.IsPoint 0 y) {Δ : R} {a}
    (h : ∀ g, algebraCommutator (σ.𝒜.P.map y).t a ((σ.𝒜.P.map y).x g).y = Δ • edge true ((σ.𝒜.P.map y).x g).y)
    (one : ∀ v, Wild v → ∀ g ∈ Dec v, ((σ.𝒜.P.map y).x g).y = 1) : m * Δ * y s = 0 := by
  let Q (c : R) (M : F.G → Mat (n + 1) R) := ∃ d ∈ Der y.toRingHom ∅, d s = c ∧ (∀ j, d (σ.𝒜.P.t j) = 0) ∧ (∀ w i, d (σ.𝒜.P.η w i) = 0) ∧
    ∀ g i k, d ((σ.𝒜.P.x g).y i k) = M g i k
  have add {c c' M M'} : Q c M → Q c' M' → Q (c + c') fun g => M g + M' g := fun ⟨_, a, b, c, d, e⟩ ⟨_, a', b', c', d', e'⟩ =>
    ⟨_, add_mem a a', by simp [b, b', c, c', d, d', e, e']⟩
  have of {ξ β} (h : IsSymmetry σ.𝒜.P ξ β) (r : R) : Q (r * y (m * β * s)) fun g => r • ((σ.𝒜.P.x g).y.map ξ).map y.toRingHom := by
    obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.1 (sym _ _ h)
    refine ⟨r • fun x => y (ξ x), Submodule.smul_mem _ r ⟨by simp, by simp, by simp⟩, congrArg (r * ·) ?_, by simp +contextual [h.t, apply_ite y, pt.t, -GPt.map_t], by simp [h.η], fun _ _ _ => rfl⟩
    rw [← sub_eq_zero, ← map_sub, ← e]; simp [pt.t]
  have inn (a) : Q 0 fun g => algebraCommutator (σ.𝒜.P.map y).t a ((σ.𝒜.P.map y).x g).y := by
    induction a using Matrix.induction_on with
    | h_add _ _ a b => simpa only [algebraCommutator, add_orderMul, orderMul_add, add_sub_add_comm, add_zero] using add a b
    | h_std_basis i k r =>
      obtain ⟨ξ, h, e, -⟩ := σ.exists_inner (Matrix.single i k 1)
      refine (congrArg₂ Q (by simp) (funext fun g => ?_)).mp (of h r)
      rw [e, algebraCommutator, Matrix.map_sub _ (map_sub _), map_orderMul, map_orderMul, Matrix.map_single, map_one, smul_sub, ← smul_orderMul, ← orderMul_smul, Matrix.smul_single,
        smul_eq_mul, mul_one]
      rfl
  obtain ⟨ξ, k, e, -⟩ := σ.exists_euler true
  obtain ⟨d, der, ds, dt, dη, dy⟩ := add (inn a) (of k (-Δ))
  rw [bl y pt d der ⟨funext dt, fun g => Matrix.ext fun i k => (dy g i k).trans ?_, funext₂ dη, fun v => (em (Wild v)).symm.imp (fun n => ?_) (one v)⟩,
    mul_one, map_mul, map_natCast] at ds
  · linear_combination ds
  · beta_reduce
    rw [h, e]
    simp only [edge, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  · rw [GPt.map_k, σ.isLocPt.k_tame v n]
    have z : d 0 = 0 := by simpa using der.1 0 0
    have o : d 1 = 0 := by simpa using der.2.1 1 1
    ext i k; simp [Matrix.one_apply, apply_ite d, z, o]

variable (Th) in
theorem exists_end [IsLocalRing R] [IsArtinianRing R] [Algebra O R] (res : Function.Surjective ((residue R).comp (algebraMap O R)))
    (t : Fin (n + 1) → R) (y₀ : Mat (n + 1) R) (hm : 0 < m) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {F : Fld E} {A} {S : F.Lev} (σ : Site Th n A S) (s : σ.𝒜.A), σ.IsBlindFlagInvariantSymbol 0 s →
      (∀ ξ β, IsSymmetry σ.𝒜.P ξ β → ξ s - m * β * s ∈ σ.ideal 0) → ∀ γ ∈ S.homs ℤ_[p], (∃ g, γ g = 1) →
      (∀ w ∈ pPlaces p, ∀ g : F.G, ↑g ∈ w.D → (p : ℤ_[p]) ^ k ∣ γ g) → (∀ (w : Place p) (g : F.G), ↑g ∈ w.I → (p : ℤ_[p]) ^ k ∣ γ g) →
      ∀ y : σ.𝒜.A →ₐ[O] R, σ.IsPoint 0 y → (σ.𝒜.P.map y).t = t → (σ.𝒜.P.map y).η = 0 →
        (∀ g (a : ℕ), (p : ℤ_[p]) ^ k ∣ γ g - a → Ot.of t ((σ.𝒜.P.map y).x g).y = Ot.of t y₀ ^ a) → y s = 0 := by
  by_cases t0 : t (.last n) = 0
  swap; · exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ y pt e => (t0 (e ▸ pt.t)).elim⟩
  by_cases hp : IsUnit (p : R)
  · exact ⟨0, fun _ _ _ _ _ σ _ _ _ _ _ _ _ _ y pt => (σ.isLocPt.p_mem (pt.1.1 _ (by rwa [map_natCast]))).elim⟩
  obtain ⟨B, _, _, _, _, f, t', y', Δ, a, su, et, ey, t0', br, ann⟩ := SymbolVanishing.exists_ring t0 res y₀ hm
  have lf := IsLocalHom.of_surjective f.toRingHom su
  obtain ⟨k₀, ex⟩ := Pres.Nil.exists_pow_eq_one_of_residually_trivial (p := p) (𝔪 := maximalIdeal B)
    ⟨(isArtinianRing_iff_isNilpotent_maximalIdeal B).1 ‹_›, fun u => hp (map_natCast f p ▸ u.map f)⟩ t'
  refine ⟨k₀, fun k le F A S σ s bl sym γ hγ g1 wild ram y pt ht hη pw => ?_⟩
  have := pt.1
  have hP := σ.isLocPt.map y.toRingHom
  obtain ⟨P, h, e, rfl, hy, one⟩ := SymbolVanishing.exists_point σ.Γ.ready.large.1 σ.Γ.ready.deep f.toRingHom su (t := t') (y := y') (k := k)
    (fun g m => by rw [← pow_mul_pow_sub p le, pow_mul, ex g m, one_pow]) hP (et.trans ht.symm) hη hγ g1 wild ram
    fun g a d => by rw [map_opow]; exact (pw g a d).trans (congrArg₂ (opow · · a) et ey).symm
  have : CA.IsCNL B := {}
  have : CA.IsCNL R := {}
  obtain ⟨z, lz, rfl⟩ := (σ.existsUnique_hom h).exists
  rw [(σ.existsUnique_hom hP).unique (y₁ := y) (y₂ := f.comp z) ⟨pt.1, rfl⟩ ⟨RingHom.isLocalHom_comp f.toRingHom z.toRingHom, e⟩]
  exact ann _ (SymbolVanishing.kills σ bl sym ⟨lz, Nat.cast_zero, t0'⟩ (a := a) (fun g => (hy g).elim fun i e => by rw [e]; exact SymbolVanishing.algebraCommutator_opow t0' br i) one)

end ArtinAllFields.EisensteinLadder
