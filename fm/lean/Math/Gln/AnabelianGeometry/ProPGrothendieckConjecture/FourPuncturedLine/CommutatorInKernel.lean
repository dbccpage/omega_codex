import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CocycleExistence

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open Multiplicative Module ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension ProPGrothendieck.IR
section
variable {p : ℕ} [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] {χ : B →* ℤ_[p]ˣ} (X : MovingFourthPointWithInvolution χ) {ψ : X.Q →* ℂ_[p]}
theorem p0_mem {l : ψ.ker → ℂ_[p]} : l ∈ X.KernelEigenHomomorphismSpan ψ ↔ Continuous l ∧ (∀ y z, l (y * z) = l y + l z) ∧ ∀ (q : X.Q) y, l (MulAut.conjNormal q y) = ψ q * l y := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨continuous_const, by simp, by simp⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun u v => by simp only [Pi.add_apply, a.2.1, b.2.1]; ring, fun u v => by simp only [Pi.add_apply, a.2.2, b.2.2]; ring⟩
  | smul r _ _ a => exact ⟨continuous_const.mul a.1, fun u v => by simp only [Pi.smul_apply, smul_eq_mul, a.2.1]; ring, fun u v => by simp only [Pi.smul_apply, smul_eq_mul, a.2.2]; ring⟩
theorem character_mul_character_inv_eq_one (q : X.Q) : ψ q * ψ q⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem p0_res {c : X.Q → ℂ_[p]} (cc : Continuous c) (h : ∀ u v, c (u * v) = c u + ψ u * c v) : (fun y : ψ.ker => c y) ∈ X.KernelEigenHomomorphismSpan ψ := by
  refine (p0_mem X).2 ⟨cc.comp continuous_subtype_val, fun y z => by rw [Subgroup.coe_mul, h, y.2, one_mul], fun q y => ?_⟩
  rw [MulAut.conjNormal_apply, h, h, twistedCocycle_inv h, map_mul, y.2]
  linear_combination (-c q) * character_mul_character_inv_eq_one X (ψ := ψ) q
variable (ψ) in
def commutatorInKernel (a q : X.Q) : ψ.ker := ⟨a * q * a⁻¹ * q⁻¹, by
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul]
  linear_combination ψ q * ψ q⁻¹ * character_mul_character_inv_eq_one X (ψ := ψ) a + character_mul_character_inv_eq_one X (ψ := ψ) q⟩
theorem p0_up {l : ψ.ker → ℂ_[p]} (hl : l ∈ X.KernelEigenHomomorphismSpan ψ) (a : X.Q) : Continuous (fun q => l (commutatorInKernel X ψ a q)) ∧ (∀ u v, l (commutatorInKernel X ψ a (u * v)) = l (commutatorInKernel X ψ a u) + ψ u * l (commutatorInKernel X ψ a v)) ∧
    l (commutatorInKernel X ψ a a) = 0 ∧ ∀ y : ψ.ker, l (commutatorInKernel X ψ a y) = (ψ a - 1) * l y := by
  obtain ⟨h1, h2, h3⟩ := (p0_mem X).1 hl
  refine ⟨h1.comp (Continuous.subtype_mk (by fun_prop) _), fun u v => ?_, ?_, fun y => ?_⟩
  · rw [← h3, ← h2]
    exact congrArg l (Subtype.ext (by simp [commutatorInKernel, mul_assoc]))
  · rw [show commutatorInKernel X ψ a a = 1 from Subtype.ext (by simp [commutatorInKernel])]
    simpa using h2 1 1
  · rw [sub_mul, one_mul, ← h3, eq_sub_iff_add_eq, ← h2]
    exact congrArg l (Subtype.ext (by simp [commutatorInKernel]))
theorem cocycle_commutatorInKernel {c : X.Q → ℂ_[p]} (h : ∀ u v, c (u * v) = c u + ψ u * c v) {a : X.Q} (ha : c a = 0) (q : X.Q) : c (commutatorInKernel X ψ a q) = (ψ a - 1) * c q := by
  simp only [commutatorInKernel, h, twistedCocycle_inv h, ha, map_mul]
  linear_combination (-(ψ q * ψ q⁻¹ * c q)) * character_mul_character_inv_eq_one X (ψ := ψ) a - c q * character_mul_character_inv_eq_one X (ψ := ψ) q
theorem p0_rk (lc : IsLocallyConstant ψ) (h : ψ (X.A.N.S.c 0 (ofAdd 1)) ≠ 1) : finrank ℂ_[p] (X.KernelEigenHomomorphismSpan ψ) = 2 := by
  have n := sub_ne_zero.2 h
  let a := X.A.N.S.c 0 (ofAdd 1)
  let E := (LinearMap.funLeft ℂ_[p] ℂ_[p] ![commutatorInKernel X ψ a (X.A.N.S.c 1 (ofAdd 1)), commutatorInKernel X ψ a (X.A.N.S.c 3 (ofAdd 1))]).domRestrict (X.KernelEigenHomomorphismSpan ψ)
  refine (LinearEquiv.ofBijective E ⟨(injective_iff_map_eq_zero _).2 fun l e => Subtype.ext (funext fun y => ?_), fun w => ?_⟩).finrank_eq.trans (by simp)
  · obtain ⟨h1, h2, h3, h4⟩ := p0_up X l.2 a
    exact (mul_eq_zero.1 ((h4 y).symm.trans (cocycle_eq_zero_of_cusps_eq_zero X.A.N.S h1 h2 h3 (congrFun e 0) (congrFun e 1) y))).resolve_left n
  · obtain ⟨c, h1, h2, h3, h4, h5⟩ := exists_cocycle_cusp_values_of_finite_character X.A.N.S lc 0 (w 0 / (ψ a - 1)) (w 1 / (ψ a - 1))
    refine ⟨⟨_, p0_res X h1 h2⟩, funext fun i => ?_⟩
    fin_cases i
    · exact (cocycle_commutatorInKernel X h2 h3 _).trans (by rw [h4]; exact mul_div_cancel₀ _ n)
    · exact (cocycle_commutatorInKernel X h2 h3 _).trans (by rw [h5]; exact mul_div_cancel₀ _ n)
theorem exists_continuous_conj_hom_on_fibre (d : X.D) : ∃ σ : X.Q →* X.Q, Continuous σ ∧ ∀ q, X.A.N.j (σ q) = d * X.A.N.j q * d⁻¹ := by
  choose σ h using fun q => (X.A.N.ex (d * X.A.N.j q * d⁻¹)).1 (by simp [(X.A.N.ex _).2 ⟨q, rfl⟩])
  refine ⟨.mk' σ fun a b => X.A.N.inj (by simp [h]), ?_, h⟩
  refine (X.A.N.j.continuous_toFun.isClosedEmbedding X.A.N.inj).isInducing.continuous_iff.2 ?_
  exact Continuous.congr (f := fun q => d * X.A.N.j q * d⁻¹) (by fun_prop) fun q => (h q).symm
theorem character_pow_prime_pow_eq_one {β m : ℕ} (h : X.IsCharacterOfSlopeAndLevel ψ β m) (q : X.Q) : ψ q ^ p ^ m = 1 := by
  obtain ⟨lc, θ, h0, h1, h2, h3⟩ := h
  refine p0_ext X.A.N.S (f := (powMonoidHom (p ^ m)).comp ψ) (g := 1) (lc.continuous.pow _) continuous_const ?_ ?_ ?_ q
  · exact (congrArg (· ^ p ^ m) h3).trans (by simp only [pow_right_comm θ β, h0.pow_eq_one, one_pow]; rfl)
  · exact (congrArg (· ^ p ^ m) h2).trans h0.inv.pow_eq_one
  · exact (congrArg (· ^ p ^ m) h1).trans h0.pow_eq_one
theorem character_conj_eq_of_prime_pow_dvd {β m : ℕ} (h : X.IsCharacterOfSlopeAndLevel ψ β m) {d : X.D} (hd : (p : ℤ_[p]) ^ m ∣ χ (X.M.π (X.A.N.π d)) - 1) {σ : X.Q →* X.Q} (c : Continuous σ)
    (e : ∀ q, X.A.N.j (σ q) = d * X.A.N.j q * d⁻¹) (q : X.Q) : ψ (σ q) = ψ q := by
  have k : ∀ i, ψ (σ (X.A.N.S.c i (ofAdd 1))) = ψ (X.A.N.S.c i (ofAdd 1)) := fun i => by
    obtain ⟨r, hr⟩ := X.fix d i
    obtain ⟨t, ht⟩ := hd
    have : ofAdd (χ (X.M.π (X.A.N.π d)) : ℤ_[p]) = ofAdd t ^ p ^ m * ofAdd 1 := by rw [sub_eq_iff_eq_add.1 ht, ofAdd_add, ← ofAdd_nsmul]; simp
    rw [X.A.N.inj ((e _).trans hr), this, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, character_pow_prime_pow_eq_one X h, one_mul, mul_right_comm, character_mul_character_inv_eq_one, one_mul]
  exact p0_ext X.A.N.S (f := ψ.comp σ) (h.1.continuous.comp c) h.1.continuous (k 0) (k 1) (k 3) q
theorem p0_on {β m : ℕ} (h : X.IsCharacterOfSlopeAndLevel ψ β m) (d : X.D) (hd : (p : ℤ_[p]) ^ m ∣ χ (X.M.π (X.A.N.π d)) - 1) :
    ∃ T : End ℂ_[p] (X.KernelEigenHomomorphismSpan ψ), ∀ l (y z : ψ.ker), X.A.N.j z = d * X.A.N.j y * d⁻¹ → (T l).1 z = l.1 y := by
  obtain ⟨σ, c, e⟩ := exists_continuous_conj_hom_on_fibre X d⁻¹
  have k := character_conj_eq_of_prime_pow_dvd X h (d := d⁻¹) (by
    rw [map_inv, map_inv, map_inv]
    convert hd.mul_left (-((χ (X.M.π (X.A.N.π d)))⁻¹ : ℤ_[p]ˣ)) using 1
    simp [mul_sub, neg_add_eq_sub]) c e
  let s : ψ.ker → ψ.ker := fun z => ⟨σ z, (k z).trans z.2⟩
  refine ⟨(LinearMap.funLeft ℂ_[p] ℂ_[p] s).restrict fun l hl => ?_, fun l y z hz => congrArg l.1 (Subtype.ext (X.A.N.inj ((e z).trans (by rw [hz]; group))))⟩
  obtain ⟨h1, h2, h3⟩ := (p0_mem X).1 hl
  refine (p0_mem X).2 ⟨h1.comp ((c.comp continuous_subtype_val).subtype_mk _), fun y z => (congrArg l (Subtype.ext (map_mul σ y.1 z.1))).trans (h2 (s y) (s z)), fun q y => ?_⟩
  rw [← k q]
  exact (congrArg l (Subtype.ext (by simp [s]))).trans (h3 (σ q) (s y))
theorem p0_ps (β m : ℕ) {θ : ℂ_[p]} (h : IsPrimitiveRoot θ (p ^ m)) : ∃ ψ, X.IsCharacterOfSlopeAndLevel ψ β m ∧ ψ (X.A.N.S.c 3 (ofAdd 1)) = θ := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let z := h.toRootsOfUnity
  obtain ⟨t, lc, -, -, e⟩ := (X.A.N.S.univ (rootsOfUnity (p ^ m) ℂ_[p]) (fun g => ⟨m, Subtype.ext g.2⟩) Fin.elim0 Fin.elim0 ![z ^ β, z⁻¹, (z ^ β)⁻¹, z] (by
    rw [p0_rel]; simp)).exists
  let f := (Units.coeHom ℂ_[p]).comp (rootsOfUnity (p ^ m) ℂ_[p]).subtype
  have a : f z = θ := rfl
  exact ⟨f.comp t, ⟨lc.comp f, θ, h, (congrArg f (e 3)).trans a, (congrArg f (e 1)).trans (a ▸ map_inv f z), (congrArg f (e 0)).trans (a ▸ map_pow f z β)⟩, (congrArg f (e 3)).trans a⟩
end
theorem p0_holds : P0 := by
  intro p _ B _ _ _ χ X _ β m
  refine ⟨?_, fun ψ h n => ⟨?_, fun e he => ?_⟩⟩
  · have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    obtain ⟨θ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ m)
    exact (p0_ps X β m h).imp fun _ => And.left
  · obtain ⟨lc, θ, h0, -, -, h3⟩ := h
    exact p0_rk X lc fun e => n (h0.dvd_of_pow_eq_one _ (h3.symm.trans e))
  · obtain ⟨d, rfl⟩ := X.A.N.surj e
    exact (p0_on X h d he).imp fun T hT => ⟨d, rfl, hT⟩
end ProPGrothendieck.FourPuncturedLine
