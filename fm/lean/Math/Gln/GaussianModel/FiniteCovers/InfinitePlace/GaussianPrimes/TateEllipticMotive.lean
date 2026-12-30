import Gln.GaussianModel.Foundations.Motives.EllipticExample.Main
import Gln.GaussianModel.Foundations.Motives.EllipticExample.RiemannHypothesis
import Gln.GaussianModel.Foundations.MotivesFromCodes
import Gln.GaussianModel.QuaternionForms.Statement.Modularity

noncomputable section
namespace FiniteCoverTheory.LemniscatePointCount
open GaussianFoundations Integers Set Function Filter Topology
open GaussianFoundations.Motives (GalQ Qbar IsFrobenius)
open GaussianFoundations.SlidingFunctions (Motive IsFrobAt normOf)
open QuaternionForms (frobTrace)

theorem root_iff (g : Matrix.unitaryGroup (Fin 2) ℂ) {z} (m : z ∈ g.1.charpoly.roots) : z + z⁻¹ = g.1.trace ↔ g.1.det = 1 := by
  have := (Matrix.UnitaryGroup.det_isUnit g).ne_zero
  replace m := Polynomial.isRoot_of_mem_roots m
  simp [Matrix.charpoly_fin_two] at m; grind

theorem hasse {W : WeierstrassCurve ℤ} (n : W.Δ ≠ 0) : ∀ᶠ p : ℕ in atTop, p.Prime → frobTrace W p = Motives.frobeniusTrace W p ∧ |frobTrace W p| < p - 1 := by
  filter_upwards [eventually_gt_atTop W.Δ.natAbs, eventually_gt_atTop 6] with p l b hp
  have := Fact.mk hp
  have d := Int.natCast_dvd.not.2 (Nat.not_dvd_of_pos_of_lt (by simpa) l)
  have e : frobTrace W p = Motives.frobeniusTrace W p := (Motives.Series.trace_eq W d).symm
  exact ⟨e, e ▸ abs_lt_of_sq_lt_sq ((Motives.hasse hp (by omega) d).trans_lt (by nlinarith)) (by omega)⟩

theorem trace_sq {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : (A * A).trace = A.trace ^ 2 - 2 * A.det := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply]; ring

theorem of_traces {m n : ℕ} {a q : ℂ} (dim : m + n = 2) (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (one : A.trace + B.trace = a)
    (two : (A * A).trace + (B * B).trace = a ^ 2 - 2 * q) : (∀ z ∈ A.charpoly.roots, z ^ 2 - a * z + q = 0) ∧ (m = 2 → A.trace = a) := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : m = 0 ∧ n = 2 ∨ m = 1 ∧ n = 1 ∨ m = 2 ∧ n = 0 := by omega
  · simp
  · simp [Matrix.charpoly, Matrix.trace, Matrix.mul_apply] at one two ⊢; grind
  · simp [trace_sq, Matrix.charpoly_fin_two] at one two ⊢; grind

open SlidingFunctions SlidingFunctions.Systems Matrix in
theorem exists_motive {W : WeierstrassCurve ℤ} (n : W.Δ ≠ 0) : ∃ (S : SlidingFunctions.System ⊥ 2) (ι : _) (U : Motive S ι), U.d ≤ 2 ∧ ∀ᶠ 𝔮 in cofinite, ∀ σ, IsFrobAt 𝔮 σ →
    (∀ z ∈ (U.ρ σ).charpoly.roots, z ^ 2 - frobTrace W (normOf 𝔮) * z + normOf 𝔮 = 0) ∧ (U.d = 2 → (U.ρ σ).trace = frobTrace W (normOf 𝔮)) := by
  obtain ⟨S, t⟩ := Motives.exists_isTate 2 W n
  have good : ∀ᶠ p : ℕ in atTop, p ≠ 2 ∧ (p.Prime → |frobTrace W p| < p - 1 ∧ (∀ g, Motives.InInertia p g → S.ρ g = 1) ∧
      ∀ g, IsFrobenius p g → (S.ρ g).trace = frobTrace W p ∧ (S.ρ g).det = p) := by
    filter_upwards [eventually_ne_atTop 2, S.pure, hasse n] with p ne k e using ⟨ne, fun hp => ⟨(e hp).2, fun _ => (k hp).unramified, fun g f => by
      simp [trace_eq_neg_charpoly_coeff, det_eq_sign_charpoly_coeff, (k hp).charpoly f, t.χ, (e hp).1]⟩⟩
  obtain ⟨ι⟩ : Nonempty (ℚ_[2] →+* ℂ) := inferInstance
  let H := (⊥ : IntermediateField ℚ Qbar).fixingSubgroup
  have all (g) : g ∈ H := by simp [H]
  let f (g) := (S.ρ g).trace
  have cf : IsChar H f := isChar_of (S.ρ ·.1) (by simp) (by simp) (by simp [all]) fun _ => rfl
  have c : Continuous f := S.ρ.2.matrix_trace
  obtain ⟨S', e⟩ := (isSystem_iff (ι := ι) (H := H) |>.2 ⟨_, ⟨IntermediateField.fixingSubgroup_isOpen _, cf, c,
    good.mono fun p k q => ⟨q, k.1, (inertia_le_kernel c).2 fun g i _ => by simp [f, (k.2 q).2.1 g i]⟩, 1,
    usual_of_eventually (good.mono fun p k q g i => ⟨_, ((k.2 q).2.2 g i).1, by linarith [(k.2 q).1]⟩)⟩, rfl⟩).exists_system (k := ⊥) rfl
  have sum := (cf.map ι).sum_pieces
  obtain ⟨u, m⟩ := Multiset.exists_mem_of_ne_zero (s := pieces H (along ι f)) fun z => by simpa [f, map_ofNat] using congr($((congrArg Multiset.sum z).symm.trans sum) 1)
  obtain ⟨s, cons⟩ := Multiset.exists_cons_of_mem m
  obtain ⟨d, R, rest⟩ := IsChar.multiset_sum (H := H) (s := s) fun _ m => (isIrr_of_mem (cons ▸ Multiset.mem_cons_of_mem m)).imp fun _ => .imp fun _ => And.right
  obtain ⟨U, rfl⟩ := (Links.mem_pieces (S := S') (ι := ι) (u := u)).1 (by rwa [e])
  replace sum (σ : H) : (U.ρ σ).trace + (R σ).trace = ι (S.ρ σ).trace := by
    simpa [← rest, Systems.char, Motive.char, all, f] using congr($((congrArg Multiset.sum cons).symm.trans sum) σ)
  have dim : U.d + d = 2 := Nat.cast_injective (R := ℂ) (by simpa [map_ofNat] using sum 1)
  refine ⟨S', ι, U, by omega, (tendsto_primeOf.eventually good).mono fun 𝔮 h σ ⟨𝔓, i, o, e⟩ => ?_⟩
  have := Calculus.ideals ⊥
  have q : (primeOf 𝔮).Prime := Ideals.prime_primeOf 𝔮
  have n : normOf 𝔮 = primeOf 𝔮 := by
    have := (Finset.single_le_sum (f := degOf) (by simp) ((Ideals.mem_idealsOver (𝔭 := 𝔮)).2 rfl)).trans (Ideals.sum_degOf_le _)
    rw [Ideals.normOf_eq, (this.trans IntermediateField.finrank_bot.le).antisymm (Ideals.degOf_pos 𝔮), pow_one]
  obtain ⟨tr, det⟩ := (h.2 q).2.2 σ ⟨𝔓, i, by simpa using (Ideal.mem_of_liesOver 𝔓 𝔮.asIdeal _).1 ((Ideals.natCast_mem q).2 rfl), n ▸ e⟩
  refine n ▸ of_traces dim (U.ρ σ) (R σ) (by simp [sum, tr]) ?_
  rw [← map_mul, ← map_mul, sum, Subgroup.coe_mul, map_mul, trace_sq, tr, det]; simp [map_ofNat]

end FiniteCoverTheory.LemniscatePointCount
