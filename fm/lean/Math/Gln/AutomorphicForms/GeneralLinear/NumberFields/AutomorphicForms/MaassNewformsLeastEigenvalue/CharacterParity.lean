import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.ClassicalBijection
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Lemmas

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Least.SphericalCharacterParity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke GeneralLinearForms.Main.Top
open LaplaceEigenvalues (sy ep)
open GeneralLinearForms.Newforms (CuspEigenformOfRank Fix)
open GeneralLinearForms.MainTheorems₃.MaassForms₂ (int_le)
open Proofs₂.RotationFixedEigenforms (scalar_mul_comm₂)
variable {n m N : ℕ} {χ χ' : DirichletCharacter ℂ N} {M : (Ad ℚ)ˣ} {v : Pl ℚ} {Φ : G ℚ (m + 1) → ℂ}

theorem row_scalar {u : (v.adicCompletion ℚ)ˣ} {c : ℤ} (e : u.val = c) (hu : ‖u.val‖ = 1) : IsIntegralWithLastRowModN (n := m) v N (blockScalarDiagonal (m + 1) u) c := by
  refine ⟨((adelicAnalysis_aux_three_holds ℚ _).ko v _).2 fun a b => ?_, fun b => ?_⟩
  · simp only [blockScalarDiagonal, diagonal_apply]
    split_ifs <;> simp [hu]
  · simp [blockScalarDiagonal, diagonal_apply, Matrix.one_apply, e]

theorem scalar {c : ℤ} (hc : IsCoprime c (N : ℤ)) : ∃ z : (Ad ℚ)ˣ, glInfiniteComponent (blockScalarDiagonal (m + 1) z : G ℚ (m + 1)) = 1 ∧ ∀ v, IsIntegralWithLastRowModN (n := m) v N (gv v (blockScalarDiagonal (m + 1) z)) c := by
  have B := adelic_analysis_basis_statement ℚ
  have u : ∀ v : Pl ℚ, ‖if ‖(N : v.adicCompletion ℚ)‖ = 1 then 1 else (c : v.adicCompletion ℚ)‖ = 1 := fun v => by
    obtain ⟨p, hp, hq⟩ := s_ClassicalHecke_St_q3a.2.1 v
    split_ifs with h
    · simp
    · exact ((s_ClassicalHecke_St_q3 v p hp hq).2.2.1 c).2.2 fun d => (Nat.prime_iff_prime_int.1 hp).not_isUnit
        (hc.isUnit_of_dvd' d (Int.natCast_dvd_natCast.2 (not_not.1 (mt (nrm_nat hq).2 h))))
  obtain ⟨x, x1, x2⟩ := B.ex 1 _ (.of_forall fun v => (u v).le)
  obtain ⟨y, y1, y2⟩ := B.ex 1 (fun v => (pv v x)⁻¹) (.of_forall fun v => by rw [norm_inv, x2, u, inv_one])
  refine ⟨.mkOfMulEqOne x y (B.ext _ _ (by simp [x1, y1]) fun v => by rw [map_mul, y2, map_one, mul_inv_cancel₀ (norm_ne_zero_iff.1 (by rw [x2, u]; simp))]),
    by rw [glInfiniteComponent, map_partialScalar, ← partialScalar_unit_one (m + 1)]; exact congrArg _ (Units.ext x1), fun v => ?_⟩
  rw [gv, map_partialScalar]
  by_cases h : ‖(N : v.adicCompletion ℚ)‖ = 1
  · convert row_unit h c
    rw [← partialScalar_unit_one (m + 1)]; exact congrArg _ (Units.ext ((x2 v).trans (ite_eq_left h)))
  · exact row_scalar ((x2 v).trans (ite_eq_right h)) ((congrArg _ (x2 v)).trans (u v))

theorem exists_char (hN : N ≠ 0) (h : IsCuspForm Φ) (l : HasNewformLevel N Φ) : ∃ χ : DirichletCharacter ℂ N, HasNebentypusLevel χ Φ := by
  have R := fun v c d => (s_ClassicalHecke_St_row m N v c d).1
  obtain ⟨g₀, h0⟩ := Function.ne_iff.1 h.ne
  have ex : ∀ u : (ZMod N)ˣ, ∃ (c : ℤ) (z : (Ad ℚ)ˣ), (c : ZMod N) = u ∧ glInfiniteComponent (blockScalarDiagonal (m + 1) z : G ℚ (m + 1)) = 1 ∧ ∀ v, IsIntegralWithLastRowModN (n := m) v N (gv v (blockScalarDiagonal (m + 1) z)) c := fun u => by
    obtain ⟨c, hc⟩ := ZMod.intCast_surjective u.val
    exact ⟨c, (scalar ((ZMod.coe_int_isUnit_iff_isCoprime c N).1 (hc ▸ u.isUnit)).symm).imp fun z x => ⟨hc, x⟩⟩
  have : ∀ u : (ZMod N)ˣ, ∃ a : ℂ, ∀ (κ) (c : ℤ), (c : ZMod N) = u → glInfiniteComponent κ = 1 → (∀ v, IsIntegralWithLastRowModN v N (gv v κ) c) → ∀ g, a * Φ (g * κ) = Φ g := fun u => by
    obtain ⟨d, z, hd, z1, z2⟩ := ex u⁻¹
    refine (h.cen z).imp fun a ha κ c hc k1 k2 g => ?_
    rw [← ha, scalar_mul_comm₂, ← apply_mul_eq_of_natLevel hN h.cont l (κ := (κ * blockScalarDiagonal (m + 1) z)⁻¹) (by simp [k1, z1]) fun w => ?_, mul_assoc g, mul_inv_cancel_right]
    rw [map_inv, map_mul]
    exact (R w _ 1 _ 1 ((R w c d _ _ (k2 w)).1 (z2 w))).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 (by simp [hc, hd]))
  choose a ha using this
  refine ⟨MulChar.ofUnitHom (MonoidHom.toHomUnits ⟨⟨a, mul_right_cancel₀ h0 ?_⟩, fun u w => mul_right_cancel₀ h0 ?_⟩), fun κ c k g => ?_⟩
  · simpa using ha 1 1 1 (by simp) (map_one _) (fun v => by rw [map_one]; exact row_one) g₀
  · obtain ⟨c, y, hc, y1, y2⟩ := ex u
    obtain ⟨d, z, hd, z1, z2⟩ := ex w
    dsimp only
    rw [← inv_mul_cancel_right g₀ (blockScalarDiagonal (m + 1) y * blockScalarDiagonal (m + 1) z), ha _ _ (c * d) (by simp [hc, hd]) (by simp [y1, z1]) fun v => by rw [map_mul]; exact (R v c d _ _ (y2 v)).1 (z2 v),
      ← mul_assoc, mul_assoc (a u), ha _ _ d hd z1 z2, ha _ _ c hc y1 y2]
  · obtain ⟨u, hu⟩ := (ZMod.coe_int_isUnit_iff_isCoprime c N).2 k.1.symm
    rw [← hu, MulChar.ofUnitHom_coe]
    exact ha u κ c hu.symm k.2.1 (fun v => (k.2.2 v).1) g

theorem det_uniq (hN : N ≠ 0) {β} (h : HasDeterminantCharacter χ β) (h' : HasDeterminantCharacter χ' β) : χ = χ' := MulChar.ext fun u => by
  have : NeZero N := ⟨hN⟩
  obtain ⟨n, hn⟩ := eventually_atTop.1 (h.and h')
  obtain ⟨p, a, b, c⟩ := Nat.forall_exists_prime_gt_and_eq_mod u.isUnit n
  rw [← c, ← (hn p a.le).1 b, (hn p a.le).2 b]

theorem exists_M (hN : N ≠ 0) : ∃ M : (Ad ℚ)ˣ, ∀ v, pv v M.val = N :=
  ⟨Units.map (algebraMap ℚ (Ad ℚ)).toMonoidHom (.mk0 (N : ℚ) (Nat.cast_ne_zero.2 hN)), fun v => by simp⟩

theorem natLevel_mono {f : ℕ} (hN : N ≠ 0) (d : f ∣ N) (h : HasNewformLevel f Φ) : HasNewformLevel N Φ := (natLevel_iff_row hN).2 fun v x hx => (natLevel_iff_row (ne_zero_of_dvd_ne_zero hN d)).1 h v x ⟨hx.1, fun b => (hx.2 b).trans (by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using int_le v c))⟩

variable [AdeleTopologyProperties ℚ] {F : CuspEigenformOfRank ℚ m} (X : Setup F)
theorem new_at (hN : N ≠ 0) (d : X.f ∣ N) {p : ℕ} (hq : q v = p) (hp : ¬ p ∣ N / X.f) : N.factorization p = X.𝔠 v := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.mul_div_cancel_left _ X.names.1] at hp
  rw [Nat.factorization_mul X.names.1.ne' (right_ne_zero_of_mul hN), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hp, add_zero, (X.names.2.2 p v hq).1]

theorem sat (hN : N ≠ 0) (d : X.f ∣ N) {p : ℕ} (hq : q v = p) (hp : ¬ p ∣ N) (h : Φ ∈ X.V N) (h0 : Φ ≠ 0) : Sat v Φ (X.β p) := by
  have e := new_at X hN d hq fun x => hp (x.trans (Nat.div_dvd_of_dvd d))
  rw [(X.names.2.2 p v hq).2]
  exact ((X.full.choose_spec.place v).hecke Φ (h.1.resolve_left h0) (e ▸ h.2.2 p v hq)).1 (e.symm.trans (Nat.factorization_eq_zero_of_not_dvd hp))

theorem zi {τ} (e : CompletionRealEquiv τ) (h : IsPositiveScalarInvariant Φ) {t : ℝˣ} (ht : 0 < t.val) (x) : Φ (infinitePlaceEmbedding _ e (blockScalarDiagonal (m + 1) t * x)) = Φ (infinitePlaceEmbedding _ e x) := by
  obtain ⟨y, hy⟩ := s_LaplaceEigenvalues_St_qz2 (m + 1) τ e t ht
  rw [map_mul, ← hy, h]

theorem prod_eq (hm : 0 < m) {τ} (e : CompletionRealEquiv τ) (c : Continuous Φ) (z : IsPositiveScalarInvariant Φ) (L : IsLevelFunctionWithCharacter χ M Φ) (h0 : Φ ≠ 0) {p : ℕ} (hq : q v = p) (hp : ¬ p ∣ N) {b} (s : Sat v Φ b) : b.prod = χ p := by
  have pp := q_prime hq
  obtain ⟨⟨ϖ, e1, u⟩, o, -⟩ := s_ClassicalHecke_St_q3 v p pp hq
  obtain ⟨x, hx⟩ : ∃ x, Φ (infinitePlaceEmbedding _ e x) ≠ 0 := by_contra fun k => h0 ((s_sa m hm N χ M τ e Φ L).2 c ((congrArg syLinearMap (funext (by simpa using k))).trans syLinearMap.map_zero))
  have := move (v := v) L (c := p) (Nat.isCoprime_iff_coprime.2 (pp.coprime_iff_not_dvd.2 hp)) e (blockScalarDiagonal (m + 1) (.mk0 p (Nat.cast_ne_zero.2 pp.ne_zero))) (row_unit ((nrm_nat hq).2 hp) _)
    (fun w hw => by rw [gv, rat, map_partialScalar, map_partialScalar]; exact row_scalar (by simp) (by simpa using o w hw)) x
  rw [gv, rat, map_partialScalar, map_partialScalar, map_partialScalar, show Units.map _ (Units.map _ _) = ϖ from Units.ext (by simp [e1]), ← Proofs₂.BandIdentityComparison.hecke_cen v ϖ Φ s.2.1,
    s.2.2 ϖ u _ le_rfl, zi e z (by simpa using pp.pos)] at this
  simpa [hx, ← s.1, Multiset.esymm] using this

omit [AdeleTopologyProperties ℚ] in
theorem _root_.GeneralLinearForms.Least.characterParityCorrespondence_of (one : St_one) : CharacterParityCorrespondence := by
  refine ⟨fun m hm N hN χ M τ e l => bij e hm hN, fun m F X hm S s N hN d => ?_⟩
  obtain ⟨p, o⟩ := one.2 m F X hm
  obtain ⟨e, he⟩ := p S
  have A : ∀ Φ ∈ X.V N, ∀ M : (Ad ℚ)ˣ, (∀ v, pv v M.val = N) → IsAdelicMaassFunction (infinitePlaceEmbedding _ X.er) M X.l Φ := fun Φ h M hM => by
    obtain ⟨-, i, t⟩ := ((o e he).2 S N hN).2 Φ h
    rcases h.1 with rfl | ⟨c, -⟩
    · exact (space X.er (1 : DirichletCharacter ℂ N) M X.card).elim fun E x => ((x.2 0).1 E.zero_mem).1
    refine ⟨c.cont, c.bdd, (adelicAnalysis_cusp_holds ℚ _ Φ).1 c, fun x g => ?_, fun y g ⟨a, _, b⟩ => apply_mul_eq_of_natLevel hN c.cont h.2.2 (Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 a)))
      (fun w => ⟨(b w).1, fun j => by simpa [hM] using (b w).2 _ j⟩) g, h.2.1, i⟩
    obtain ⟨r, r0, hr⟩ := rational_scalar_is_positive_real (m + 1) _ X.er x
    rw [scalar_mul_comm₂, hr]
    simpa [s] using t r 1 g r0 (by simp [ArchimedeanWhittaker.IsUnitaryGL])
  obtain ⟨M, hM⟩ := exists_M hN
  have L := fun Φ h (χ : DirichletCharacter ℂ N) (P : HasNebentypusLevel χ Φ) => (⟨hN, hM, (A Φ h M hM).cu.1, (A Φ h M hM).lev, P⟩ : IsLevelFunctionWithCharacter χ M Φ)
  have B : ∀ Φ ∈ X.V N, Φ ≠ 0 → ∀ χ : DirichletCharacter ℂ N, HasNebentypusLevel χ Φ → (∀ p : ℕ, p.Prime → ¬ p ∣ N → (X.β p).prod = χ p) ∧ HasDeterminantCharacter χ X.β := fun Φ h h0 χ P =>
    have := fun p hp n => (s_ClassicalHecke_St_q3a.1 p hp).elim fun v hq => prod_eq hm X.er (A Φ h M hM).cont (A Φ h M hM).zi (L Φ h χ P) h0 hq n (sat X hN d hq n h h0)
    ⟨this, (eventually_gt_atTop N).mono fun p l hp => this p hp (Nat.not_dvd_of_pos_of_lt hN.pos l)⟩
  have C := fun Φ (h : Φ ∈ X.V N) h0 => exists_char hN (h.1.resolve_left h0).1 h.2.2
  obtain ⟨Ψ, k, k0⟩ : ∃ Ψ ∈ X.V N, Ψ ≠ 0 := by_contra fun z => by
    have := ((o e he).2 S _ X.names.1.ne').1 dvd_rfl
    rw [Nat.div_self X.names.1, (classical_hecke_aux_three.2.2.2 _).1, Set.finrank, Submodule.span_eq_bot.2 fun Ψ h => by_contra fun n => z ⟨Ψ, ⟨h.1, h.2.1, natLevel_mono hN d h.2.2⟩, n⟩] at this
    simp at this
  obtain ⟨χ₀, P₀⟩ := C Ψ k k0
  refine ⟨⟨χ₀, (B Ψ k k0 _ P₀).2⟩, fun χ D => det_uniq hN (B Ψ k k0 _ P₀).2 D ▸ (B Ψ k k0 _ P₀).1, fun Φ h => ⟨A Φ h, fun h0 χ => ⟨fun P => (B Φ h h0 χ P).2, fun D =>
    (C Φ h h0).elim fun χ' P => det_uniq hN (B Φ h h0 _ P).2 D ▸ P⟩, fun e g he => ?_⟩⟩
  rcases eq_or_ne Φ 0 with rfl | h0
  · simp [← classicalFunctionLinearMap_apply]
  obtain ⟨χ, P⟩ := C Φ h h0
  have l : ∀ x, Φ (infinitePlaceEmbedding _ X.er (blockScalarDiagonal 1 (-1) * x)) = Φ (infinitePlaceEmbedding _ X.er x) := fun x => by
    simpa [map_partialScalar] using left X.er (L Φ h χ P) isCoprime_one_left (blockScalarDiagonal 1 (-1)) (fun w => by rw [gv, rat, map_partialScalar, map_partialScalar]; exact rowV_dia_of_norm_eq_one hm (by simp)) x
  have r : ∀ x, Φ (infinitePlaceEmbedding _ X.er (x * ep)) = (-1) ^ e * Φ (infinitePlaceEmbedding _ X.er x) := fun x => by
    simpa [partialScalar_unit_one, reflection_eq_partialScalar, det_partialScalar_one] using (((o e he).2 S N hN).2 Φ h).2.2 1 ep (infinitePlaceEmbedding _ X.er x) one_pos ((congrArg _ (by simp [ep])).trans ep.val_inv)
  have t : (blockScalarDiagonal 1 (-1) * g).val.det = -g.val.det := by simp [det_partialScalar_one]
  rcases (GeneralLinearGroup.det g).ne_zero.lt_or_gt with u | u
  · rw [cl, signExtension_of_det_pos m.succ_pos _ (t ▸ neg_pos.2 u), signExtension_of_det_neg m.succ_pos _ u, l, r, ← mul_assoc, ← mul_pow]
    simp
  · rw [cl, signExtension_of_det_neg m.succ_pos _ (t ▸ neg_neg_of_pos u), signExtension_of_det_pos m.succ_pos _ u, r, l]

end GeneralLinearForms.Least.SphericalCharacterParity
