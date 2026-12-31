import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.MassDefs
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
open scoped Classical
namespace ArtinAllFields.EisensteinLadder.TriplePole
open ArtinSoluble Iwasawa DualNumber
variable {p : ℕ} [Fact p.Prime] {O R R' Γ Δ : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing R'] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
  [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ]

theorem nil_span {a : R} : IsNilpotent a → IsNilpotent (Ideal.span {a}) := fun ⟨m, e⟩ => ⟨m, by simp [Ideal.span_singleton_pow, e]⟩

theorem pc (h : IsNilpotent (p : R)) (g : R →+* R') : PComplete p R' := ⟨complete_of_nilpotent (nil_span (by simpa using h.map g))⟩

theorem exists_approx (c : Γ →ₜ* Multiplicative ℤ_[p]) (m : ℕ) : ∃ V : OpenSubgroup Γ, CommGroup.torsion Γ ≤ V.toSubgroup ∧
    ∃ ν : Γ → ℤ, (∀ a, ∀ b ∈ V, ν (a * b) = ν a) ∧ ∀ a, (p : ℤ_[p]) ^ m ∣ (c a).toAdd - ν a := by
  have k (a : ℤ_[p]) : a ∈ Ideal.span {(p : ℤ_[p]) ^ m} ↔ a.toZModPow m = 0 := by rw [← PadicInt.ker_toZModPow]; rfl
  have o : IsOpen {a : ℤ_[p] | a.toZModPow m = 0} := by
    simp only [← k, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← mem_closedBall_zero_iff]
    exact IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (NeZero.ne _))
  refine ⟨⟨((PadicInt.toZModPow m).toAddMonoidHom.toMultiplicative.comp c.toMonoidHom).ker, o.preimage (continuous_toAdd.comp c.continuous)⟩, fun a t => ?_,
    fun a => ((c a).toAdd.toZModPow m).cast, fun a b (h : (c b).toAdd.toZModPow m = 0) => by simp [h], fun a => by simp [← Ideal.mem_span_singleton, k]⟩
  exact (congrArg (PadicInt.toZModPow m).toAddMonoidHom.toMultiplicative (c.toMonoidHom.isOfFinOrder t).eq_one').trans (map_one _)

variable [PComplete p R] [PComplete p R'] (y : Pt O Γ R) (c : Γ →ₜ* Multiplicative ℤ_[p])

theorem cont : Continuous fun a => (c a).toAdd := continuous_toAdd.comp c.continuous

def jet : Pt O Γ R[ε] := y.taylor.map <| .mk'
  { toFun μ := .inl (aug R Γ μ) + .inr (measureIntegral μ fun a => (c a).toAdd)
    map_one' := by have := measureIntegral_of (R := R) (cont c) 1; simp_all
    map_mul' μ ν := by
      have := dvd_moment_mul_sub_sum μ ν (u := ![1, fun a => (c a).toAdd]) (v := ![fun a => (c a).toAdd, 1]) (c := 0) (cont c)
        (Fin.forall_fin_two.2 ⟨continuous_const, cont c⟩) (Fin.forall_fin_two.2 ⟨cont c, continuous_const⟩) (by simp [add_comm])
      exact TrivSqZeroExt.ext (by simp) (by simpa [sub_eq_zero] using this) }
  fun μ ν => by ext <;> simp [moment_add_left _ _ (cont c)]

@[simp] theorem jet_fst (μ) : (jet y c μ).fst = y μ := (add_zero _).trans (y.aug_taylor μ)

theorem jet_snd (μ) : (jet y c μ).snd = measureIntegral (y.taylor μ) fun a => (c a).toAdd := zero_add _

attribute [irreducible] jet

theorem jet_of (a) : (jet y c (of O a)).snd = y (of O a) * padicIntHom p R (c a).toAdd := by
  rw [jet_snd, Pt.taylor_of, ← Algebra.smul_def, moment_smul_left _ (cont c), measureIntegral_of (cont c), Pt.coe_chr]

theorem jet_pull (φ : Δ →ₜ* Γ) : (jet y c).pull φ = jet (y.pull φ) (c.comp φ) := RingHom.ext fun μ => TrivSqZeroExt.ext (by simp [Pt.pull_apply]) <| by
  rw [Pt.pull_apply, jet_snd, jet_snd, ← Pt.pull_apply, Pt.taylor_pull]
  exact moment_push (cont c) φ _

theorem jet_one (h : ∀ a, c a = 1) : jet y c = y.map (algebraMap R _) := RingHom.ext fun μ => TrivSqZeroExt.ext (jet_fst ..) <| by
  show _ = 0
  simpa [jet_snd, h, Pi.zero_def] using moment_smul_right (y.taylor μ) (cont c) 0

def dmap (g : R →+* R') : R[ε] →+* R'[ε] := .mk' ⟨⟨fun a => .inl (g a.fst) + .inr (g a.snd), by simp⟩, fun a b => by ext <;> simp⟩ fun a b => by ext <;> simp

@[simp] theorem dualNumberMap_apply (g : R →+* R') (a) : (dmap g a).fst = g a.fst ∧ (dmap g a).snd = g a.snd := ⟨add_zero _, zero_add _⟩

theorem jet_map (g : R →+* R') : jet (y.map g) c = (jet y c).map (dmap g) := RingHom.ext fun μ => by
  ext <;> simp only [Pt.map_apply, dualNumberMap_apply, jet_fst, jet_snd, Pt.taylor_map, map_moment _ (cont c)]

theorem eq_jet (nil : IsNilpotent (p : R)) {z : Pt O Γ R[ε]} (h : ∀ μ, (z μ).fst = y μ) (k : ∀ a, (z (of O a)).snd = y (of O a) * padicIntHom p R (c a).toAdd) : z = jet y c := by
  have := complete_of_nilpotent ((Commute.all _ _).isNilpotent_add (nil_span (a := (p : R[ε])) (by simpa using nil.map (algebraMap R R[ε]))) (nil_span isNilpotent_eps))
  refine Pt.ext_of_sub_mem (Ideal.span {(p : R[ε])} + Ideal.span {ε}) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    (fun μ => Ideal.mem_sup_right (Ideal.mem_span_singleton.2 (fst_eq_zero_iff_eps_dvd.1 (by simp [h])))) ?_
  ext a <;> simp only [Pt.coe_chr, h, k, jet_fst, jet_of]

theorem fin_of (U : OpenSubgroup Δ) (a) : y.fin U (of O a) = y (of O a.1) • MonoidAlgebra.single (a.2 : Δ ⧸ U.toSubgroup) (1 : R) := by
  simp [Pt.fin, Pt.map_apply, Pt.germ_of, Pt.coe_chr]

theorem jet_fin (nil : IsNilpotent (p : R)) (c : Δ →ₜ* Multiplicative ℤ_[p]) {U V : OpenSubgroup Δ} [PComplete p (MonoidAlgebra R (Δ ⧸ U.toSubgroup))] (le : V ≤ U)
    {ν : Δ → ℤ} (inv : ∀ a, ∀ b ∈ V, ν (a * b) = ν a) (e : ∀ a, padicIntHom p R (c a).toAdd = ν a) :
    ∃ φ : _ →+* _, (y.fin V).map φ = jet (y.fin U) (c.comp (.snd _ _)) ∧
      ∀ μ b, (φ μ).snd.coeff b = μ.coeff.sum fun a m => (if (a.out : Δ ⧸ U.toSubgroup) = b then ν a.out else 0) • m := by
  have e' a : padicIntHom p (MonoidAlgebra R (Δ ⧸ U.toSubgroup)) (c a).toAdd = ν a := by rw [← map_padicIntHom₂ (algebraMap R _), e, map_intCast]
  obtain ⟨κ, hκ⟩ : ∃ κ : Δ →* (MonoidAlgebra R (Δ ⧸ U.toSubgroup))[ε], ∀ a, (κ a).fst = .single ↑a 1 ∧ (κ a).snd = .single ↑a 1 * (ν a : MonoidAlgebra R (Δ ⧸ U.toSubgroup)) :=
    ⟨(Units.coeHom _).comp ((jet (y.fin U) (c.comp (.snd _ _))).chr.comp (.inr _ _)), fun a => by simp [Pt.coe_chr, jet_of, fin_of, e']⟩
  have ker : V.toSubgroup ≤ κ.ker := fun a m => TrivSqZeroExt.ext (by rw [(hκ a).1, (QuotientGroup.eq_one_iff a).2 (le m)]; rfl)
    (by rw [(hκ a).2, ← one_mul a, inv 1 a m, ← e']; simp)
  obtain ⟨φ, hφ⟩ : ∃ φ : MonoidAlgebra R (Δ ⧸ V.toSubgroup) →+* _, ∀ (a : Δ) r, φ (.single ↑a r) = r • κ a :=
    ⟨(MonoidAlgebra.lift R _ _ (QuotientGroup.lift _ κ ker)).toRingHom, by simp⟩
  refine ⟨φ, eq_jet _ _ (by simpa only [map_natCast] using nil.map (algebraMap R (MonoidAlgebra R (Δ ⧸ U.toSubgroup)))) (fun μ => ?_) fun a => ?_, fun μ b => ?_⟩
  · suffices ∀ μ, (φ μ).fst = transition R le μ from (this _).trans (transition_proj le (y.germ Δ μ))
    intro μ
    induction μ using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp [a, b]
    | single a r =>
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      have := transition_proj le (r • of R a)
      simp only [map_smul (proj _), proj_of, MonoidAlgebra.smul_single', mul_one] at this
      rw [this]; simp [hφ, hκ]
  · rw [Pt.map_apply, fin_of, MonoidAlgebra.smul_single', mul_one, hφ, fin_of, TrivSqZeroExt.snd_smul, (hκ _).2, smul_mul_assoc, ← e']; rfl
  · induction μ using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ x y => simp [-ite_smul, -zsmul_eq_mul, x, y, Finsupp.sum_add_index']
    | single a r =>
      conv_lhs => rw [← QuotientGroup.out_eq' a, hφ, TrivSqZeroExt.snd_smul, (hκ _).2, ← zsmul_eq_mul', MonoidAlgebra.smul_single]
      simp +contextual [Finsupp.single_apply, mul_comm]

end ArtinAllFields.EisensteinLadder.TriplePole
