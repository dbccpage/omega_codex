import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem norm_eq_one_of_residue_ne_zero {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (y : b.O)
    (hy : b.r y ≠ 0) : ‖b.j y‖ = 1 := by
  obtain ⟨hRd, -, hO, -⟩ := b.ok
  obtain ⟨-, -, hloc⟩ := hRd
  have hu : IsUnit y := hloc.map_nonunit y (isUnit_iff_ne_zero.mpr hy)
  obtain ⟨u, rfl⟩ := hu
  have h1 : ((u : b.O) : Ω) * ((u⁻¹ : b.Oˣ) : b.O) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv]; rfl
  have h2 : ‖b.j (u : b.O)‖ * ‖b.j ((u⁻¹ : b.Oˣ) : b.O)‖ = 1 := by
    rw [← norm_mul, ← map_mul, h1, map_one, norm_one]
  have h3 := (hO (u : b.O)).mp (u : b.O).2
  have h4 := (hO ((u⁻¹ : b.Oˣ) : b.O)).mp ((u⁻¹ : b.Oˣ) : b.O).2
  have h5 : 0 ≤ ‖b.j ((u⁻¹ : b.Oˣ) : b.O)‖ := norm_nonneg _
  nlinarith [norm_nonneg (b.j (u : b.O))]

theorem norm_embedding_lt_one_of_residue_eq_zero {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (y : b.O)
    (hy : b.r y = 0) : ‖b.j y‖ < 1 := by
  obtain ⟨-, -, hO, -⟩ := b.ok
  have hle := (hO y).mp y.2
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  exfalso
  have hy0 : (y : Ω) ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at h; exact zero_ne_one h
  have hinv : (y : Ω)⁻¹ ∈ b.O := by
    rw [hO, map_inv₀, norm_inv, h, inv_one]
  have hu : IsUnit y := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, ?_⟩
    apply Subtype.ext; simp [hy0]
  have := hu.map b.r
  rw [hy] at this; exact not_isUnit_zero this

theorem exists_teichmuller_lift {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (a : κ)
    (ha : a ^ l ^ 2 = a) : ∃ c : b.O, b.j c ^ l ^ 2 = b.j c ∧ b.r c = a := by
  obtain ⟨hRd, hsurj, hO, -⟩ := b.ok
  obtain ⟨hΩ, -, -⟩ := hRd
  obtain ⟨x, rfl⟩ := hsurj a
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hq : 2 ≤ l ^ 2 := by nlinarith
  set p : Polynomial Ω := X ^ (l ^ 2) - X with hp
  have hmon : p.Monic := by
    apply Polynomial.monic_X_pow_sub; rw [degree_X]; exact_mod_cast (by omega : 1 < l ^ 2)
  have hprod : (p.roots.map fun c => X - C c).prod = p :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon IsAlgClosed.card_roots_eq_natDegree
  have hev : ((x : Ω) ^ (l ^ 2) - x) = (p.roots.map fun c => (x : Ω) - c).prod := by
    have := congrArg (Polynomial.eval (x : Ω)) hprod
    rw [Polynomial.eval_multiset_prod, Multiset.map_map] at this
    simp only [Function.comp_def, eval_sub, eval_X, eval_C] at this
    rw [this, hp]; simp
  have hroot : ∀ c ∈ p.roots, c ^ (l ^ 2) = c := by
    intro c hc
    have := (mem_roots hmon.ne_zero).mp hc
    simp [hp, IsRoot, sub_eq_zero] at this; exact this
  have hin : ∀ c ∈ p.roots, c ∈ b.O := by
    intro c hc
    rw [hO]; by_contra h; push Not at h
    have h1 : ‖b.j c‖ ^ (l ^ 2) = ‖b.j c‖ := by rw [← norm_pow, ← map_pow, hroot c hc]
    have h2 : ‖b.j c‖ ^ 2 ≤ ‖b.j c‖ ^ (l ^ 2) := pow_le_pow_right₀ h.le hq
    nlinarith
  by_contra H
  push Not at H
  have hall : ∀ c ∈ p.roots, ‖b.j ((x : Ω) - c)‖ = 1 := by
    intro c hc
    have := norm_eq_one_of_residue_ne_zero b (x - ⟨c, hin c hc⟩) (by
      rw [map_sub, sub_ne_zero]; exact fun h => H ⟨c, hin c hc⟩
        (by rw [← map_pow]; exact congrArg b.j (hroot c hc)) h.symm)
    simpa using this
  have hnorm : ∀ s : Multiset Ω, (∀ c ∈ s, ‖b.j ((x : Ω) - c)‖ = 1) → ‖b.j (s.map fun c => (x : Ω) - c).prod‖ = 1 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons c s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, norm_mul, h c (Multiset.mem_cons_self _ _),
        ih (fun c' hc' => h c' (Multiset.mem_cons_of_mem hc')), one_mul]
  have h1 := hnorm _ hall
  rw [← hev] at h1
  have h2 := norm_embedding_lt_one_of_residue_eq_zero b (x ^ (l ^ 2) - x) (by rw [map_sub, map_pow, ha, sub_self])
  rw [map_sub, map_pow] at h1
  have h3 : ((x ^ l ^ 2 - x : b.O) : Ω) = (x : Ω) ^ l ^ 2 - x := by push_cast; rfl
  rw [h3, map_sub, map_pow] at h2
  linarith
end PadicSections.G.LocalCurveModels
