import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.IntegralRows

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR TruncatedCornerCharacter)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
namespace Least
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}
open NewformFunctionalEquation NewformZetaDegree
variable [AdeleTopologyProperties k] {F : CuspEigenformOfRank k m} (L : Loc F v)

theorem le (O : L.Ops) (D : L.Deg) {l φ} (hφ : F.V φ) (hf : Fix v l φ) (h0 : φ ≠ 0) : L.a ≤ l := by
  obtain ⟨-, -, -, w, w0, hw⟩ := O.ft l
  by_contra h
  have := (D l).1 φ hφ hf 0 (by omega)
  rw [(O.poly l φ hφ).2.1, (O.proj l φ).2 hf, hw] at this
  exact smul_ne_zero (by exact_mod_cast w0.ne') h0 this

theorem eul_ne {X : ℂ} (h : q v * ‖X‖ ^ 2 ≤ 1) : eulerFactorPolynomial L.β X ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h0
  have e : ‖z‖ ^ 2 * ‖X‖ ^ 2 = 1 := by rw [← mul_pow, ← norm_mul, ← sub_eq_zero.1 e]; simp
  have p : 0 < ‖X‖ ^ 2 := pos_of_mul_pos_right (e.symm ▸ one_pos : 0 < ‖z‖ ^ 2 * ‖X‖ ^ 2) (by positivity)
  have := mul_lt_mul_of_pos_right (L.roots.2 z hz).2 p
  linarith

theorem ge (B : L.Base) (O : L.Ops) (T : L.TamagawaFormula) (D : L.Deg) (hd : St_det) {l E} (hE : F.Simple v E) (h0 : ∀ l' < l, ∀ φ ∈ E, Fix v l' φ → φ = 0)
    {φ} (hφ : φ ∈ E) (hf : Fix v l φ) (φ0 : φ ≠ 0) : L.a = l := by
  obtain ⟨-, hS, -, fd⟩ := B.simple E hE
  have al := le L O D (hS φ hφ).1 hf φ0
  obtain ⟨U, hU⟩ := B.fix_sub l
  obtain ⟨b, hb⟩ := B.inner
  obtain ⟨ν, hν, h⟩ := (D l).2 E hE
  obtain ⟨hI, -, -, w, w0, hw⟩ := O.ft l
  have q0 := one_pos.trans B.q1
  have fd := fd l
  rw [show {ψ | ψ ∈ E ∧ Fix v l ψ} = (E ⊓ U : Submodule ℂ _) from Set.ext fun ψ => and_congr_right fun _ => (hU ψ).symm, Submodule.span_eq] at fd
  have : Nontrivial (E ⊓ U : Submodule ℂ _) := ⟨⟨φ, hφ, (hU φ).2 hf⟩, 0, fun h => φ0 (congrArg Subtype.val h)⟩
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℂ) (M := (E ⊓ U : Submodule ℂ _))).ne'
  have u := Module.finBasisOfFinrankEq ℂ _ hN
  have xV : ∀ x : (E ⊓ U : Submodule ℂ _), F.V x.1 := fun x => (hS _ x.2.1).1
  have rep : ∀ x : (E ⊓ U : Submodule ℂ _), ∑ i, u.repr x i • (u i).1 = x.1 := fun x => by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (u.sum_repr x)
  have yW : ∀ X (x : (E ⊓ U : Submodule ℂ _)), L.Y (L.LevelIndicator₂ l) X x.1 ∈ E ⊓ U := fun X x => by
    obtain ⟨S, hs⟩ := exS L O hI (xV x)
    rw [Y_sum L S fun e => (hs e).1]
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ⟨B.spanLeOfStable E hS _ x.2.1 ((O.poly l _ (xV x)).1 e).1, (hU _).2 ((O.poly l _ (xV x)).1 e).2⟩
  choose M hM using fun i j => Y_poly L B O hI (fun x hx => by_contra fun h => hx (ite_eq_right fun h' => h h'.1)) (xV (u j)) (xV (u i))
  have bY : ∀ X (c : Fin (N + 1) → ℂ) i, b (L.Y (L.LevelIndicator₂ l) X (∑ j, c j • (u j).1)) (u i).1 = ∑ j, (M i j).eval X * c j := fun X c i => by
    rw [Y_add L B O hI X _ _ _ fun j => xV (u j), map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, LinearMap.smul_apply, hb _ _ (xV ⟨_, yW X _⟩) (xV _), hM, smul_eq_mul, mul_comm]
  choose ψ m1 f1 hψ using fun (j : Fin (N + 1)) (r : ν.support) => factor L B O hS h0 (hν r r.2) ((hS _ (u j).2.1).2 (L.g₀ l))
  have := hd (q v) N (l - L.a).toNat (of M) (of fun i j => ∑ r : ν.support, w * ν r * u.repr ⟨ψ j r, m1 j r, (hU _).2 (f1 j r)⟩ i) q0 (fun X hX hd => ?_) fun X hX => ?_
  · omega
  · rw [← Polynomial.coe_evalRingHom, RingHom.map_det] at hd
    obtain ⟨c, c0, hc⟩ := exists_mulVec_eq_zero_iff.2 hd
    obtain ⟨x, hx⟩ := u.equivFun.surjective c
    have e : ∀ i, b (L.Y (L.LevelIndicator₂ l) X x.1) (u i).1 = 0 := fun i => by
      rw [← rep x, bY]; subst hx; exact congrFun hc i
    have y0 : L.Y (L.LevelIndicator₂ l) X x.1 = 0 := by
      by_contra hn
      obtain ⟨ρ, ρ0, hρ⟩ := B.pos _ (xV ⟨_, yW X x⟩) hn
      rw [← hb _ _ (xV _) (xV _)] at hρ
      nth_rewrite 2 [← rep ⟨_, yW X x⟩] at hρ
      exact ρ0.ne' (by simpa [e] using hρ.symm)
    have := (T l x.1 X (xV x) ((hU _).1 x.2.2)).1 (by rw [Loc.NormalizedLevelZetaSeries, y0, smul_zero])
    rw [smul_eq_zero_iff_right (eul_ne L hX), ZeroMemClass.coe_eq_zero] at this
    exact c0 (by rw [← hx, this, map_zero])
  · ext i j
    have h := h _ (u j).2.1 _ (u i).2.1 ((hU _).1 (u j).2.2) ((hU _).1 (u i).2.2) X hX
    have a := (hS _ (yW (refl (q v) X) (u i)).1).1
    rw [Loc.NormalizedLevelZetaSeries, ← hb _ _ (xV _) (hS _ (E.smul_mem _ (yW _ _).1)).1, LinearMap.map_smulₛₗ, hb _ _ (xV _) a, ← (B.herm _ _ a (xV _)).1, hM, hw,
      Finsupp.sum, ← Finset.sum_coe_sort, ← Int.toNat_of_nonneg (sub_nonneg.2 al), zpow_natCast] at h
    have e : ∀ r : ν.support, TranslatedInnerProduct (L.Y (Psi v (L.ϖ.val ^ l) r) X (R v (L.g₀ l) (u j).1)) (u i).1 1 =
        ∑ h, (M i h).eval X * u.repr ⟨_, m1 j r, (hU _).2 (f1 j r)⟩ h := fun r => by
      rw [hψ j r X hX, ← bY, rep]
      exact (hb _ _ (xV ⟨_, yW X ⟨_, m1 j r, (hU _).2 (f1 j r)⟩⟩) (xV _)).symm
    have : (w : ℂ) ≠ 0 := by exact_mod_cast w0.ne'
    simp only [e, map_inv₀, conj_ofReal, smul_eq_mul] at h
    rw [mul_left_comm, inv_mul_eq_iff_eq_mul₀ this] at h
    refine h.trans ?_
    simp only [mul_apply, map_apply, of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Least
open Least in
theorem s_least (hb : St_base) (ho : St_ops) (hs : St_simple) (ht : TamagawaFormulaForAll) (hg : St_deg) (hd : St_det) : St_least := by
  intro k _ _ _ m F v L
  have B := hb k m F v L
  have O := ho k m F v L
  have D := hg k m F v L
  obtain ⟨s1, s2⟩ := (hs k m F v L).1
  have key : ∀ U, F.Stable v U → U ≠ ⊥ → ∃ l : ℕ, L.a = l ∧ ∃ φ ∈ U, φ ≠ 0 ∧ Fix v l φ := fun U hU h0 => by
    obtain ⟨φ, hφ, φ0⟩ := U.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨E, hE, s⟩ : ∃ E ≤ U, F.Simple v E := by_contra fun h =>
      φ0 (Submodule.span_le (p := ⊥).2 (by rintro ψ ⟨E, a, a', -⟩; exact absurd ⟨E, a, a'⟩ h) (s1 U hU φ hφ))
    obtain ⟨ψ, a1, a2, a3⟩ := Nat.find_spec (s2 E s).2
    exact ⟨_, ge L B O (ht k m F v L) D hd s (fun l hl x hx f => by_contra fun h => Nat.find_min (s2 E s).2 hl ⟨x, hx, h, f⟩) a1 a3 a2, ψ, hE a1, a2, a3⟩
  refine ⟨?_, fun U hU h0 l => ⟨fun ⟨φ, a, a', f⟩ => le L O D (hU φ a).1 f a', fun h => ?_⟩⟩
  · obtain ⟨U, hU, hV⟩ := B.sub
    obtain ⟨φ, φ0, hφ⟩ := B.ne
    obtain ⟨l, e, -⟩ := key U hU (U.ne_bot_iff.2 ⟨φ, (hV φ).2 hφ, φ0⟩)
    omega
  · obtain ⟨l', e, φ, a, a', f⟩ := key U hU h0
    exact ⟨φ, a, a', B.fix_mono l' l φ (by omega) f⟩

end GeneralLinearForms.Newforms
