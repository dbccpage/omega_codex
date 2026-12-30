import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.FrobeniusStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.Nullstellensatz

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem inL_nsmul_pow {D : HDiv k F} {x : F} (hx : InL D x) (i : ℕ) : InL (i • D) (x ^ i) := by
  induction i with
  | zero =>
    rw [pow_zero, zero_smul]
    have := PadicSections.O.inL_const (k := k) (F := F) 1
    rwa [map_one] at this
  | succ i ih =>
    rw [pow_succ, succ_nsmul]
    exact PadicSections.O.inL_add_mul₃ ih hx

theorem nsmul_apply_le_nsmul_apply {D : HDiv k F} (hD : 0 ≤ D) {i n : ℕ} (h : i ≤ n) (V : HPlace k F) :
    (i • D) V ≤ (n • D) V := by
  simp only [Finsupp.smul_apply, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hD V)

end

theorem castelnuovoGenusBound_holds (hRR : PadicSections.V.RiemannRochAlgClosed.{0}) : CastelnuovoGenusBound := by
  intro k F _ _ _ hk hF g l x u D E hg hl hD hE hDd hEd hx hu hind
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  obtain ⟨K, hK⟩ := hRR k F hF g hg
  have hxL : InL D x := (PadicSections.V.CPMove_mem D x).1 hx
  have huL : InL E u := (PadicSections.V.CPMove_mem E u).1 hu
  set n : ℕ := (HDiv.deg K).toNat + 1 with hn
  set G : HDiv k F := n • D + m • E with hG
  have hdegG : HDiv.deg G = (n : ℤ) * (m + 1) + (m : ℤ) * (m + 1) := by
    have h1 : HDiv.deg G = degHom k F G := rfl
    rw [h1, hG, map_add, map_nsmul, map_nsmul]
    change (n : ℕ) • HDiv.deg D + m • HDiv.deg E = _
    rw [hDd, hEd]; simp
  have hmem : ∀ a : Fin (n + 1) × Fin (m + 1), x ^ (a.1 : ℕ) * u ^ (a.2 : ℕ) ∈ LSp G := by
    intro a
    refine (PadicSections.V.CPMove_mem G _).2 (PadicSections.O.inL_add_mul₃
      (PadicSections.O.inL_mono_of_forall_le₃ (nsmul_apply_le_nsmul_apply hD (Nat.lt_succ_iff.1 a.1.2)) (inL_nsmul_pow hxL _))
      (PadicSections.O.inL_mono_of_forall_le₃ (nsmul_apply_le_nsmul_apply hE (Nat.lt_succ_iff.1 a.2.2)) (inL_nsmul_pow huL _)))
  let f : Fin (n + 1) × Fin (m + 1) → LSp G := fun a => ⟨_, hmem a⟩
  have hinj : Function.Injective (fun a : Fin (n + 1) × Fin (m + 1) => ((a.1 : ℕ), a.2)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) h.2
  have hf : LinearIndependent k f := by
    have h2 := hind.comp _ hinj
    have e : ((LSp G).subtype ∘ f) =
        ((fun a : ℕ × Fin (m + 1) => x ^ a.1 * u ^ (a.2 : ℕ)) ∘
          (fun a : Fin (n + 1) × Fin (m + 1) => ((a.1 : ℕ), a.2))) := by
      funext a; rfl
    apply LinearIndependent.of_comp (LSp G).subtype
    rw [e]; exact h2
  have := (hg.1 G).1
  have hcard := hf.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hvan : Module.finrank k (LSp (K - G)) = 0 := by
    have : LSp (K - G) = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf' =>
      PadicSections.V.CPMove_vanish hg hK (by
        rw [PadicSections.V.CPMove_deg_sub, hdegG]
        have : HDiv.deg K < n := by rw [hn]; push_cast; omega
        nlinarith) ((PadicSections.V.CPMove_mem _ _).1 hf')
    rw [this, finrank_bot]
  have hRRG := hK G
  rw [hvan, hdegG] at hRRG
  have hc : ((n + 1) * (m + 1) : ℤ) ≤ Module.finrank k (LSp G) := by exact_mod_cast hcard
  simp only [Nat.add_sub_cancel]
  simp only [Nat.cast_zero, sub_zero] at hRRG
  have : (g : ℤ) ≤ (m : ℤ) ^ 2 := by nlinarith
  exact_mod_cast this

end PadicSections.G.Mv
