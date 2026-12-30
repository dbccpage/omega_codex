import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
open NumberField IsDedekindDomain Matrix
open SymplecticTransfer (qv unif)
noncomputable section
namespace GT
open AdelicSymplecticBasics (Pl Fv toV)
namespace Loc
variable {K : Type} [Field K] [NumberField K] {v : Pl K}
theorem sub_lt {x y : Fv K v} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x - y‖ < r := by
  rw [sub_eq_add_neg]; exact SymplecticTransfer.norm_add_lt_of_lt_local hx (by rwa [norm_neg])
theorem reps_card {ι : Type} [Fintype ι] {b : ι → Fv K v} (h : Reps b) :
    Fintype.card ι = Ideal.absNorm v.asIdeal := by
  classical
  obtain ⟨R, hc, h1, h2, h3⟩ := SymplecticTransfer.exists_reps v
  have ex : ∀ r : R, ∃ i, ‖(r : Fv K v) - b i‖ < 1 := fun r => (h.2 _ (h1 _ r.2)).exists
  choose g hg using ex
  have bij : Function.Bijective g := by
    constructor
    · intro r r' e
      have := hg r'
      rw [← e] at this
      refine Subtype.ext (h2 _ r.2 _ r'.2 ?_)
      have e2 : (r : Fv K v) - r' = ((r : Fv K v) - b (g r)) - ((r' : Fv K v) - b (g r)) := by ring
      rw [e2]
      exact sub_lt (hg r) this
    · intro i
      obtain ⟨r, hr, e⟩ := h3 _ (h.1 i)
      have a1 : ‖r - b (g ⟨r, hr⟩)‖ < 1 := hg ⟨r, hr⟩
      have a2 : ‖r - b i‖ < 1 := by rw [norm_sub_rev]; exact e
      exact ⟨⟨r, hr⟩, ExistsUnique.unique (h.2 r (h1 _ hr)) a1 a2⟩
  have e := Fintype.card_of_bijective bij
  have : ((R.card : ℕ) : ℝ) = (Ideal.absNorm v.asIdeal : ℕ) := hc
  rw [← e, Fintype.card_coe]
  exact_mod_cast this
theorem unif_iff (ϖ : (Fv K v)ˣ) : Unif ϖ ↔ ‖(ϖ : Fv K v)‖ = (qv v)⁻¹ := by
  have q1 : (qv v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v)
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm ((SymplecticTransfer.norm_lt_one_iff _).1 h1) ?_
    have := h2 (SymplecticTransfer.unif v).val (by rw [SymplecticTransfer.norm_unif]; exact q1)
    rwa [SymplecticTransfer.norm_unif] at this
  · intro h
    exact ⟨h ▸ q1, fun x hx => h ▸ (SymplecticTransfer.norm_lt_one_iff _).1 hx⟩
theorem unif_iff' (ϖ : (Fv K v)ˣ) : Unif ϖ ↔ Valued.v ϖ.val = WithZero.exp (-1 : ℤ) := by
  rw [unif_iff]
  constructor
  · intro h
    have e := (WithZero.exp_log ((Valuation.ne_zero_iff (Valued.v)).2 ϖ.ne_zero)).symm
    have h2 := SymplecticTransfer.norm_of_val v e
    rw [h, ← _root_.zpow_neg_one] at h2
    have := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ v) (SymplecticTransfer.one_lt_residueCard₇ v).ne' h2
    rw [e, ← this]
  · intro h
    simpa using SymplecticTransfer.norm_of_val v h
theorem quot_reps [Fintype (𝓞 K ⧸ v.asIdeal)] :
    Reps fun b : 𝓞 K ⧸ v.asIdeal => algebraMap (𝓞 K) (Fv K v) b.out := by
  have e : ∀ a : 𝓞 K, algebraMap (𝓞 K) (Fv K v) a = toV v (a : K) := fun a => rfl
  have key : ∀ (a : 𝓞 K) (c : 𝓞 K ⧸ v.asIdeal),
      ‖toV v (a : K) - toV v ((Quotient.out c : 𝓞 K) : K)‖ < 1 ↔ Ideal.Quotient.mk _ a = c := fun a c => by
    have e : ((a - Quotient.out c : 𝓞 K) : K) = (a : K) - ((Quotient.out c : 𝓞 K) : K) := by simp
    rw [← map_sub, ← e, SymplecticTransfer.norm_toCompletion_lt_one_iff₂, ← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
  refine ⟨fun c => SymplecticTransfer.norm_toCompletion_integer_le_one _, fun x hx => ?_⟩
  simp only [e]
  obtain ⟨a, ha⟩ := SymplecticTransfer.exists_int_approx hx one_pos
  refine ⟨Ideal.Quotient.mk _ a, ?_, fun c hc => ?_⟩
  · have e2 : x - toV v ((Quotient.out (Ideal.Quotient.mk v.asIdeal a) : 𝓞 K) : K) =
        (x - toV v (a : K)) + (toV v (a : K) - toV v ((Quotient.out (Ideal.Quotient.mk v.asIdeal a) : 𝓞 K) : K)) := by ring
    show ‖_‖ < 1
    rw [e2]
    exact SymplecticTransfer.norm_add_lt_of_lt_local ha ((key _ _).2 rfl)
  · refine ((key a c).1 ?_).symm
    have e2 : toV v (a : K) - toV v ((Quotient.out c : 𝓞 K) : K) =
        (x - toV v ((Quotient.out c : 𝓞 K) : K)) - (x - toV v (a : K)) := by ring
    rw [e2]
    exact sub_lt hc ha
theorem mem_K (k : AutomorphicComparison.GLv (Fin 2) v) : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) ↔ ∃ k' : G2 (v.adicCompletionIntegers K),
    GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype k' = k := by
  rw [SymplecticTransfer.mem_integralGLSubgroup]
  constructor
  · rintro ⟨h1, h2⟩
    have i1 : ∀ i j, k.val i j ∈ v.adicCompletionIntegers K := fun i j => (SymplecticTransfer.mem_int_iff _).2 (h1 i j)
    have i2 : ∀ i j, (k⁻¹).val i j ∈ v.adicCompletionIntegers K := fun i j => (SymplecticTransfer.mem_int_iff _).2 (h2 i j)
    let A : M2 (v.adicCompletionIntegers K) := Matrix.of fun i j => ⟨_, i1 i j⟩
    let B : M2 (v.adicCompletionIntegers K) := Matrix.of fun i j => ⟨_, i2 i j⟩
    let φ := (v.adicCompletionIntegers K).subtype.mapMatrix (m := Fin 2)
    have inj : Function.Injective φ := Matrix.map_injective Subtype.val_injective
    have hA : φ A = k.val := Matrix.ext fun i j => rfl
    have hB : φ B = (k⁻¹).val := Matrix.ext fun i j => rfl
    refine ⟨⟨A, B, inj ?_, inj ?_⟩, Units.ext (Matrix.ext fun i j => rfl)⟩
    · rw [map_mul, hA, hB, map_one, Units.mul_inv]
    · rw [map_mul, hA, hB, map_one, Units.inv_mul]
  · rintro ⟨k', rfl⟩
    refine ⟨fun i j => (SymplecticTransfer.mem_int_iff _).1 (k'.val i j).2, fun i j => ?_⟩
    rw [← map_inv]
    exact (SymplecticTransfer.mem_int_iff _).1 (((k'⁻¹).val i j).2)
end Loc
theorem locF : LocF := fun K _ _ v => ⟨fun _ _ _ h => Loc.reps_card h, fun ϖ => ⟨Loc.unif_iff ϖ, Loc.unif_iff' ϖ⟩,
  fun x => ⟨(SymplecticTransfer.mem_int_iff x).symm, Valued.toNormedField.norm_lt_one_iff⟩,
  ⟨v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot, Loc.quot_reps⟩, Loc.mem_K⟩
end GT
