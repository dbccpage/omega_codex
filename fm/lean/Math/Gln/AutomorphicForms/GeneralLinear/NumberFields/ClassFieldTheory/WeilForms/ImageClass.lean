import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.WeilGroupLimit
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.LGroup

open NumberField Filter RamanujanSelberg Topology
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted Pre
open GaussianFoundations.Motives.Fields (layer)
open SemidirectProduct (inl)
namespace Cls
section
open Function WreathCycleRepresentatives
variable {Γ : Type} [Group Γ] {ι : Type} {X : ι → Type} [∀ i, MulAction Γ (X i)] {n : ι → ℕ}
theorem conj_inl [∀ i, Fintype (X i)] (G G' : CompactLGroup Γ X n) (e : G.right = G'.right)
    (h : ∀ i (x : X i) (k : ℕ), G.right ^ k • x = x → cycleEntryTrace G i x k = cycleEntryTrace G' i x k) : ∃ U, inl U * G * (inl U)⁻¹ = G' := by
  have key : ∀ i, ∃ U : X i → UnitaryMatrixGroup₂ (n i), ∀ x, U (G.right • x) * c G 1 x = c G' 1 x * U x := fun i => by
    obtain ⟨T, hT⟩ := reps (X := X i) G.right
    obtain ⟨ρ, κ, h1, -, h2⟩ := maps hT
    have : ∀ y : X i, ∃ W, c G' (minimalPeriod (G.right • ·) y) y = W * c G (minimalPeriod (G.right • ·) y) y * W⁻¹ := fun y => by
      refine uni_conj _ _ (Local.Rules.ps_inj fun j => ?_)
      have f := fix G.right y
      rw [FunctorialLifts₂.ps, FunctorialLifts₂.ps, uni_pow, uni_pow, c, c, ← e, f, ← pow _ _ _ _ (by rw [pr, f]), ← pow _ _ _ _ (by rw [pr, ← e, f]), ← pow_mul, ← pow_mul]
      exact h i y _ (MulAction.pow_smul_eq_iff_minimalPeriod_dvd.2 (dvd_mul_right ..))
    choose W hW using this
    let H : X i → ℕ → UnitaryMatrixGroup₂ (n i) := fun y k => c G' k y * W y * (c G k y)⁻¹
    have per : ∀ y, Periodic (H y) (minimalPeriod (G.right • ·) y) := fun y k => by
      simp only [H, c_add, ← e, fix, hW]
      group
    refine ⟨fun x => H (ρ x) (κ x), fun x => ?_⟩
    have : H (ρ (G.right • x)) (κ (G.right • x)) = H (ρ x) (1 + κ x) := by
      have a := (h1 (G.right • x)).2
      rw [h2] at a ⊢
      rw [← (per _).map_mod_nat, ← (per _).map_mod_nat (1 + κ x), mod (l := 1 + κ x) G.right (a.trans _)]
      rw [pow_add, pow_one, mul_smul, (h1 x).2]
    simp only [this]
    simp only [H, c_add, ← e, (h1 x).2]
    group
  choose U hU using key
  refine ⟨U, mul_inv_eq_iff_eq_mul.2 (SemidirectProduct.ext (funext₂ fun i x => ?_) (by simp [e]))⟩
  have := hU i (G.right⁻¹ • x)
  simp only [c, pow_one, ← e, smul_inv_smul] at this
  simpa [ml, ← e] using this
end

variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] {F : Pre} {i : N →+* Qbar} {D : Datum K N} {m : ℕ}

variable (F D i) in
def one : F.H i →* F.WeilFormLGroup D i := .mk' (fun u => ⟨(1, u), (over_one (K := K)).2 u.2⟩) fun _ _ => Subtype.ext (Prod.ext (one_mul _).symm rfl)

theorem level (h : F.IsWeil) (r : Param (F.WeilFormLGroup D i) m) : ∃ (n : ℕ) (f : N →+* layer n), (Lim.l n).comp f = i ∧ ∀ u : F.H i, F.Kills (Lim.l n) u → r (one F i D u) = 1 := by
  obtain ⟨V, hV, s⟩ : GaussianFoundations.Galois.NoSmallSubgroups (Matrix.unitaryGroup (Fin m) ℂ) := by
    open scoped Matrix.Norms.Operator in
    exact GaussianFoundations.Galois.noSmallSubgroups_of_injective (Matrix.unitaryGroup (Fin m) ℂ).subtype continuous_subtype_val Subtype.val_injective
  let ρ := r.toMonoidHom.comp (one F i D)
  have c : Continuous ρ := r.continuous.comp (continuous_weilFormLGroup_iff.2 ⟨continuous_const, continuous_subtype_val⟩)
  have : ∀ n, ∃ u : F.H i, F.Kills (Lim.l n) u ∧ (ρ u ∈ V → ∀ u : F.H i, F.Kills (Lim.l n) u → ρ u ∈ V) := fun n => by
    by_cases a : ∀ u : F.H i, F.Kills (Lim.l n) u → ρ u ∈ V
    · exact ⟨1, ⟨one_mem _, (h.1.basic.2 _ _).one⟩, fun _ => a⟩
    · push Not at a
      exact a.imp fun u b => ⟨b.1, fun d => (b.2 d).elim⟩
  choose κ a b using this
  have t : Tendsto κ atTop (𝓝 1) := tendsto_subtype_rng.2 (Lim.tendsto_kills h a)
  obtain ⟨n, v, f, e⟩ := ((((c.tendsto' _ _ (map_one ρ)).comp t).eventually_mem hV).and (GaussianFoundations.Motives.Fields.NumberFieldEmbedding.eventually_factors i)).exists
  have A := h.1.basic.2 _ (Lim.l n)
  refine ⟨n, f, e, fun u k => Subgroup.mem_bot.1 (s (((F.J (Lim.l n)).subgroupOf _).map ρ) ?_ ▸ ⟨u, A.mem_J.2 k, rfl⟩)⟩
  rintro _ ⟨u, k, rfl⟩
  exact b n v u (A.mem_J.1 k)

theorem fixed [IsGalois ℚ N] (w : F.W) : ∃ (E : IntermediateField ℚ N) (σ : Gal(N/E)), F.Over i w σ ∧ Subgroup.zpowers σ = ⊤ := by
  obtain ⟨σ₀, o⟩ := exists_over (K := ℚ) (i := i) (mem_H_rat _ w)
  let S := Subgroup.zpowers σ₀
  let e := IntermediateField.subgroupEquivAlgEquiv S
  refine ⟨IntermediateField.fixedField S, e ⟨σ₀, Subgroup.mem_zpowers _⟩, o, eq_top_iff.2 fun τ _ => ?_⟩
  obtain ⟨⟨_, k, rfl⟩, rfl⟩ := e.surjective τ
  exact ⟨k, (map_zpow e _ k).symm⟩
end Cls

open Cls in
theorem s_class (h1 : St_ideles) (h7 : St_rules) : St_class := fun F h K N _ _ _ _ _ _ D i m r G => by
  obtain ⟨n, f, rfl, k⟩ := level h r
  obtain ⟨E, σ, o, g⟩ := fixed (i := Lim.l n) G.1.2
  refine ⟨E, inferInstance, inferInstance, _, o.mem, fun w hw e => ?_⟩
  obtain ⟨cj, R⟩ := (h7 F h.1 E _ (Lim.l n)).2 _ σ o
  have A := h.1.basic.2 _ (Lim.l n)
  have A' := h.1.basic.2 _ ((Lim.l n).comp (algebraMap E _))
  obtain ⟨a, c, b⟩ := (R g).2 (w * G.1.2⁻¹) ⟨mul_mem hw (inv_mem o.mem), by rw [A'.mul _ hw _ (inv_mem o.mem), A'.inv o.mem, e, mul_inv_cancel]⟩
  have ov : F.Over ((Lim.l n).comp f) w G.1.1.right := by simpa using ((over_one (K := K)).2 (H_le f a)).mul G.2
  refine ⟨ov, fun G' e' hc => ?_⟩
  obtain ⟨U, hU⟩ := conj_inl G.1.1 G'.1.1 (ov.unique (e' ▸ G'.2)) hc
  obtain ⟨y, hy, rfl⟩ := A.onto c
  have p : G.1.2 * y * G.1.2⁻¹ ∈ F.H (Lim.l n) := (over_one (K := E)).1 (by simpa using (o.mul (over_one.2 hy)).mul o.inv)
  have κ : F.Kills (Lim.l n) (w * G.1.2⁻¹ * (G.1.2 * y * G.1.2⁻¹) * y⁻¹) :=
    ⟨mul_mem (mul_mem a p) (inv_mem hy), by rw [A.mul _ (mul_mem a p) _ (inv_mem hy), A.mul _ a _ p, A.inv hy, b, cj y hy, div_mul_cancel, mul_inv_cancel]⟩
  let Y : F.WeilFormLGroup D ((Lim.l n).comp f) := ⟨(inl U, y), (over_one (K := K)).2 (H_le f hy)⟩
  have : G' = one F _ D ⟨_, H_le f κ.1⟩ * (Y * G * Y⁻¹) := Subtype.ext (Prod.ext (hU.symm.trans (one_mul _).symm) (e'.trans (by
    show w = w * G.1.2⁻¹ * (G.1.2 * y * G.1.2⁻¹) * y⁻¹ * (y * G.1.2 * y⁻¹)
    group)))
  rw [this, map_mul, k _ κ, one_mul, map_mul, map_mul, map_inv]
  exact isConj_iff.2 ⟨_, rfl⟩

end GeneralLinearForms.WeilForms
