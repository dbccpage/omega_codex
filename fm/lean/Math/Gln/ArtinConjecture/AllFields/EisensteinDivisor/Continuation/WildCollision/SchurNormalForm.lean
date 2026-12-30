import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.JetMatrices
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.Main
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision
open Matrix IsLocalRing ConeAux TrivSqZeroExt
variable {Λ D K U n : Type} [CommRing Λ] [CommRing D] [CommRing K] [Fintype n] [DecidableEq n] {S : Eis Λ U} {h m : ℕ} {y : Fin h → Λ}
  {Z : Set U} {σ : U} {C C' : Matrix (Fin 2) (Fin 2) Λ} {B B' : Matrix n n Λ} {ψ : Λ →+* D} {γ : U → D} {𝔶 I : Ideal Λ}

open ContinuationLaws Eis in
theorem positive_carry (h : S.PositiveFor 𝔶 ψ B B' γ) (pres : S.Presents 𝔶 C C') (c : Carry 𝔶 B (B + S.q • B') C (C + S.q • C')) :
    S.PositiveFor 𝔶 ψ C C' γ := by
  have h𝔶 := h.presents.smooth.1
  obtain ⟨E, F, s, hs, H⟩ := c
  replace H (D : Type) [CommRing D] (ψ : Λ →+* D) (b c : n → D) (hb : B.map ψ *ᵥ b = 0)
      (hc : c ᵥ* (B + S.q • B').map ψ = 0) : ∃ b' c', C.map ψ *ᵥ b' = 0 ∧ c' ᵥ* (C + S.q • C').map ψ = 0 ∧
      ∀ P : Matrix n n Λ, c' ⬝ᵥ ((F * P * E).map ψ *ᵥ b') = ψ s * ψ s * (c ⬝ᵥ (P.map ψ *ᵥ b)) := by
    obtain ⟨b', hb', eb⟩ := (H D ψ).1 b hb
    obtain ⟨c', hc', ec⟩ := (H D ψ).2 c hc
    refine ⟨b', c', hb', hc', fun P => ?_⟩
    rw [Matrix.map_mul, Matrix.map_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, eb, ec, mulVec_smul]
    simp [mul_assoc]
  obtain ⟨b, c, P, hb, hc, hγ, hP⟩ := h.form
  obtain ⟨b', c', hb', hc', e⟩ := H D ψ b c hb hc
  refine ⟨h.toModP, pres, b', c', fun a => F * P a * E, hb', hc', fun a => ?_, fun 𝔤 le g => ?_⟩
  · obtain ⟨t, ht, e'⟩ := hγ a
    exact ⟨_, h𝔶.mul_notMem (h𝔶.mul_notMem hs hs) ht, by rw [e, ← e']; simp [mul_assoc]⟩
  have := g.prime
  obtain ⟨a, ha⟩ := hP 𝔤 le g
  obtain ⟨i, j, hij⟩ := exists_adj h.presents le g
  obtain ⟨i', j', hij'⟩ := exists_adj pres le g
  have hs' : s ∉ 𝔤 := fun e => hs (le e)
  have hp := p_mem g.le
  have det : B.det ∈ 𝔤 := by
    obtain ⟨t, ht, t', -, e⟩ := h.presents.det₂
    exact (this.mem_or_mem (e ▸ 𝔤.mul_mem_left t' (g.le (Ideal.subset_span (by simp))))).resolve_left
      fun e => ht (le e)
  refine ⟨a, fun bad => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem] at ha hij hij' hs' hp det bad
  generalize Ideal.Quotient.mk 𝔤 = π at ha hij hij' hs' hp det bad
  have hb : B.map π *ᵥ (fun k => π (B.adjugate k j)) = 0 := funext fun l => by
    simpa [mul_apply, det, mulVec, dotProduct] using congrArg π (congrFun₂ (mul_adjugate B) l j)
  have hc : (fun k => π (B.adjugate i k)) ᵥ* B.map π = 0 := funext fun l => by
    simpa [mul_apply, det, vecMul, dotProduct] using congrArg π (congrFun₂ (adjugate_mul B) i l)
  obtain ⟨b', c', hb', hc', e⟩ := H _ π _ _ hb ((congrArg _ (map_twist hp)).trans hc)
  rw [map_twist hp] at hc'
  have e₁ := adj_form hb hc (P a) i j
  have e₂ := adj_form hb' hc' (F * P a * E) i' j'
  rw [bad, mul_zero, e] at e₂
  exact mul_ne_zero hij' (mul_ne_zero (mul_ne_zero hs' hs')
    (right_ne_zero_of_mul (e₁.trans_ne (mul_ne_zero (mul_ne_zero hij hij) ha)))) e₂

theorem vers_of_vers_mix {i j : Fin (m + 1)} {B : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {Z : K → Prop} {D : U → _} (u : IsUnit (B i j))
    (h : IsVersalPair Z (mix i j B B) fun a => mix i j B (D a) + mix i j (D a) B) : IsVersalPair Z B D := by
  intro C h1 h2 h3
  obtain ⟨t, ht⟩ := u.exists_left_inv
  obtain ⟨X, rfl⟩ : ∃ X : Matrix (Fin m) (Fin m) K, colE i j B * (X * pivotEliminationMatrix i j B) = C := by
    refine ⟨t • t • ((incl K j)ᵀ * C * incl K i), ?_⟩
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, incl_mul_pivotEliminationMatrix]
    rw [← Matrix.mul_assoc, colE_incl, Matrix.mul_sub, ← Matrix.mul_assoc C, h1]
    simp [Matrix.sub_mul, Matrix.mul_assoc, h2, smul_smul, ← mul_assoc t (B i j), ht]
  have e1 : X * pivotEliminationMatrix i j B * B = 0 := by simpa [← Matrix.mul_assoc, incl_colE, u.smul_eq_zero] using congrArg ((incl K j)ᵀ * ·) h1
  have e2 : B * (colE i j B * X) = 0 := by simpa [Matrix.mul_assoc, pivotEliminationMatrix_mul_incl, u.smul_eq_zero] using congrArg (· * incl K i) h2
  have e : B i j • mix i j B B = pivotEliminationMatrix i j B * B * colE i j B := by rw [pivotEliminationMatrix_mul, Matrix.mul_assoc, incl_colE]; simp
  have := h (B i j • X) (by rw [Matrix.smul_mul, ← Matrix.mul_smul, e]; simp [← Matrix.mul_assoc, e1])
    (by rw [Matrix.mul_smul, ← Matrix.smul_mul, e]; simp [Matrix.mul_assoc, e2]) fun a => by
      have := h3 a
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, eq_sub_of_add_eq (mul_colE' i j B (D a)), Matrix.mul_sub, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, e1, Matrix.mul_assoc X, pivotEliminationMatrix_mul_incl] at this
      simpa using this
  simp [u.smul_eq_zero.1 this]

omit [DecidableEq n] in
theorem not_three {k : Type} [Field k] (M : Matrix n n k) (rk : Module.finrank k (LinearMap.ker M.mulVecLin) ≤ 2) (v : Fin 3 → n → k)
    (hv : ∀ i, M *ᵥ v i = 0) : ¬ LinearIndependent k v := fun li => by
  let w (i : Fin 3) : LinearMap.ker M.mulVecLin := ⟨v i, hv i⟩
  simpa using (LinearIndependent.of_comp (v := w) (LinearMap.ker M.mulVecLin).subtype li).fintype_card_le_finrank.trans rk

variable [IsLocalRing Λ]
local notation "z" => residue Λ
local notation "𝔪" => maximalIdeal Λ
attribute [-simp] residue_eq_zero_iff

def Null (I : Ideal Λ) (B : Matrix n n Λ) : Prop := ∃ x : n → Λ, (∀ i, (B *ᵥ x) i ∈ I) ∧ ∃ i, z (x i) ≠ 0

omit [DecidableEq n] in
theorem Null.carry (h : Null I B) (le : I ≤ 𝔪) (c : Carry 𝔪 B B' C C') : Null I C := by
  obtain ⟨x, hx, i, ne⟩ := h
  obtain ⟨E, F, s, hs, H⟩ := c
  obtain ⟨b, hb, e⟩ := (H _ (Ideal.Quotient.mk I)).1 (Ideal.Quotient.mk I ∘ x) (funext fun i => by
    rw [← RingHom.map_mulVec]; exact Ideal.Quotient.eq_zero_iff_mem.2 (hx i))
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left b
  refine ⟨b, fun i => Ideal.Quotient.eq_zero_iff_mem.1 ((RingHom.map_mulVec ..).trans (congrFun hb i)), ?_⟩
  have : z ((E *ᵥ b) i - s * x i) = 0 := (residue_eq_zero_iff _).2 (le (Ideal.Quotient.eq.1 ((RingHom.map_mulVec ..).trans (congrFun e i))))
  rw [← residue_eq_zero_iff] at hs
  by_contra! c
  simp [mulVec, dotProduct, c, ne, hs] at this

theorem reduce (hq : (S.q : ResidueField Λ) = 0) {B B' : Matrix (Fin m) (Fin m) Λ} (d₂ : Associated B.det S.L) (d₁ : Associated (B + S.q • B').det S.L₁)
    (rk : Module.finrank (ResidueField Λ) (LinearMap.ker (B.map z).mulVecLin) = 2) :
    ∃ C C', Two S C C' ∧ Carry 𝔪 B (B + S.q • B') C (C + S.q • C') ∧ (Versal z S.der C C' → Versal z S.der B B') := by
  induction m using Nat.strong_induction_on with | _ m ih
  by_cases! c : ∀ i j, z (B i j) = 0
  · rw [show B.map z = 0 from Matrix.ext c, mulVecLin_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun] at rk
    subst rk
    exact ⟨B, B', ⟨d₂, d₁, c⟩, carry_equiv _ _ (.refl _), id⟩
  obtain ⟨i, j, u⟩ := c
  obtain _ | m := m; · exact i.elim0
  have u₁ : z ((B + S.q • B') i j) ≠ 0 := by rw [Matrix.add_apply, Matrix.smul_apply]; simpa [hq]
  have e : mix i j B B + S.q • (mix i j B B' + mix i j B' B + (S.q : Λ) • mix i j B' B') = mix i j (B + S.q • B') (B + S.q • B') := by
    ext; simp only [mix, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]; ring
  have det {A : Matrix _ _ Λ} (u : z (A i j) ≠ 0) : Associated (mix i j A A).det A.det := by
    rw [residue_ne_zero_iff_isUnit] at u
    exact (associated_unit_mul_right _ _ ((isUnit_neg_one.pow _).mul u)).trans ((Associated.of_eq (det_mix i j A)).trans (associated_unit_mul_left _ _ (u.pow _)))
  obtain ⟨C, C', T, ca, V⟩ := ih m (by omega) ((det u).trans d₂) (e ▸ (det u₁).trans d₁) (by
    rw [← rk, map_mix]
    replace u : B.map z i j ≠ 0 := u
    generalize B.map z = A at u
    have inj : Function.Injective (colE i j A).mulVecLin := (injective_iff_map_eq_zero _).2 fun w hw => by
      simpa [incl_colE, smul_mulVec, u] using congrArg ((incl _ j)ᵀ *ᵥ ·) hw
    have ker : LinearMap.ker (mix i j A A).mulVecLin = (LinearMap.ker A.mulVecLin).comap (colE i j A).mulVecLin := by
      rw [← LinearMap.ker_comp, ← mulVecLin_mul, mul_colE, mulVecLin_mul, LinearMap.ker_comp_of_ker_eq_bot]
      exact ker_mulVecLin_eq_bot_iff.2 fun w hw => by simpa [pivotEliminationMatrix_mul_incl, smul_mulVec, u] using congrArg (pivotEliminationMatrix i j A *ᵥ ·) hw
    rw [(Submodule.equivMapOfInjective _ inj _).finrank_eq, ker, Submodule.map_comap_eq_of_le]
    refine fun x (hx : A *ᵥ x = 0) => ⟨(A i j)⁻¹ • (incl _ j)ᵀ *ᵥ x, ?_⟩
    rw [map_smul, mulVecLin_apply, mulVec_mulVec, colE_incl, sub_mulVec, ← mulVec_mulVec, hx]; simp [smul_mulVec, u])
  refine ⟨C, C', T, (carry_mix (mt (residue_eq_zero_iff _).2 u) (mt (residue_eq_zero_iff _).2 u₁)).trans (e ▸ ca), fun v => ?_⟩
  refine versal_iff.2 (vers_of_vers_mix (i := i) (j := j) (by simpa [isUnit_iff_isUnit_fst, dual, -isUnit_map_iff] using u) ?_)
  convert versal_iff.1 (V v) using 1
  · ext <;> simp [dual, mix, hq]; ring
  · ext <;> simp [dual, mix, hq] <;> ring

theorem Two.mul (T : Two S C C') {g k : Matrix (Fin 2) (Fin 2) Λ} (hg : g.det = 1) (hk : k.det = 1) :
    Two S (g * C * k) (g * C' * k) ∧ Carry 𝔪 C (C + S.q • C') (g * C * k) (g * C * k + S.q • (g * C' * k)) := by
  have e : g * C * k + S.q • (g * C' * k) = g * (C + S.q • C') * k := by simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  refine ⟨⟨by simpa [hg, hk] using T.det₂, by rw [e]; simpa [hg, hk] using T.det₁, by simp [mul_apply, T.mem]⟩, k, g, 1, by simp, fun D _ ψ => ?_⟩
  have a (b) : k.map ψ *ᵥ k.adjugate.map ψ *ᵥ b = b := by rw [mulVec_mulVec, ← Matrix.map_mul, mul_adjugate]; simp [hk]
  have a' (c) : c ᵥ* g.adjugate.map ψ ᵥ* g.map ψ = c := by rw [vecMul_vecMul, ← Matrix.map_mul, adjugate_mul]; simp [hg]
  simp only [e, Matrix.map_mul, ← mulVec_mulVec, ← vecMul_vecMul, map_one, one_smul]
  exact ⟨fun b h => ⟨_, by rw [a, h, mulVec_zero], a b⟩, fun c h => ⟨_, by rw [a', h, zero_vecMul], a' c⟩⟩

theorem coprime {x : Fin 2 → Λ} (h : ∃ i, z (x i) ≠ 0) : IsCoprime (x 0) (x 1) := by
  simp only [Fin.exists_fin_two, residue_ne_zero_iff_isUnit, isUnit_iff_exists_inv'] at h
  obtain ⟨a, h⟩ | ⟨a, h⟩ := h
  exacts [⟨a, 0, by simpa⟩, ⟨0, a, by simpa⟩]

namespace Shape
variable (H : Shape S y Z σ)
include H

theorem versal (T : Two S C C') (F : Free S ![C 0 0, C 1 0, C 0 1, C 1 1, S.der σ (S.dL σ)]) (ne : ∃ i j, z (C' i j) ≠ 0) : Versal z S.der C C' := by
  obtain ⟨u, hu⟩ := H.exists_mul T F
  have ω := (hu _ z H.p_eq T.mem).2.2 H.two
  replace F := F.of_mem (x' := ![C 0 0, C 1 0, C 0 1, C 1 1, C'.det]) H.p_eq (by simp [Fin.forall_fin_succ, T.mem, ω]) rfl fun K hp m => by
    have := fun h => (hu _ (Ideal.Quotient.mk K) (Ideal.Quotient.eq_zero_iff_mem.2 hp) h).2
    simp only [Ideal.Quotient.eq_zero_iff_mem] at this
    simp [Fin.forall_fin_succ] at m this ⊢; tauto
  intro R R' _ _ h1 h2 h3
  obtain ⟨i, j, ne⟩ := ne
  obtain ⟨c, e⟩ : ∃ c, R' 0 0 = c * z (C' 1 1) ∧ R' 1 1 = c * z (C' 0 0) ∧ R' 0 1 = -c * z (C' 0 1) ∧ R' 1 0 = -c * z (C' 1 0) := by
    simp [← Matrix.ext_iff, Fin.forall_fin_two, mul_apply, T.mem] at h1 h2
    use R'.adjugate i j / z (C' i j)
    clear * - h1 h2 ne
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two] at ne ⊢ <;> field_simp <;> grind
  have := F ![R 0 0, R 0 1, R 1 0, R 1 1, c] fun a => by
    rw [← h3 a]; simp [Fin.sum_univ_five, trace, mul_apply, e, det_fin_two]; ring
  simp [Fin.forall_fin_succ] at this
  simp [← Matrix.ext_iff, Fin.forall_fin_two, e, this]

theorem presents (T : Two S C C') (d₂ : Associated B.det S.L) (d₁ : Associated (B + S.q • B').det S.L₁)
    (rk : Module.finrank (ResidueField Λ) (LinearMap.ker (B.map z).mulVecLin) ≤ 2) (v : Versal z S.der B B') : S.Presents 𝔪 B B' := by
  have := H.smooth.1
  have as {x y : Λ} : Associated x y → ∃ s ∉ 𝔪, ∃ s' ∉ 𝔪, s * x = s' * y := fun ⟨u, e⟩ => ⟨u, by simp, 1, by simp, by rw [← e]; ring⟩
  refine ⟨inferInstance, ⟨inferInstance, ?_⟩, ?_, as d₂, as d₁, v, fun v hv li => ?_⟩
  · have b : Function.Bijective (algebraMap Λ (Localization.AtPrime 𝔪)) := (IsLocalization.atUnits Λ (𝔪).primeCompl fun _ h => not_not.1 h).bijective
    refine FlagBlowupChart.coord_quot (τ := ![]) (FlagBlowupChart.coord_congr H.smooth rfl (by simp)) _ b.2 ?_
    rw [ideal_nil]; exact (RingHom.injective_iff_ker_eq_bot _).1 b.1
  · simp only [J_le, ← residue_eq_zero_iff, map_natCast]; exact ⟨H.p_eq, T.map_L_eq_zero_and_map_dL_eq_zero.1, H.L'_mem T⟩
  · exact not_three (B.map z) rk v hv li

theorem normal {B B' : Matrix (Fin m) (Fin m) Λ} (d₂ : Associated B.det S.L) (d₁ : Associated (B + S.q • B').det S.L₁)
    (rk : Module.finrank (ResidueField Λ) (LinearMap.ker (B.map z).mulVecLin) = 2) (null : Null (ideal y) B) :
    S.Presents 𝔪 B B' ∧ ∃ C C', Two S C C' ∧ (∀ i, C i 0 ∈ ideal y) ∧ IsUnit (C' 0 0) ∧ (S.PositiveFor 𝔪 ψ B B' γ → S.PositiveFor 𝔪 ψ C C' γ) := by
  obtain ⟨C, C', T, ca, V⟩ := reduce (let ⟨e, h⟩ := S.pow; by simp [h, H.p_eq]) d₂ d₁ rk
  obtain ⟨x, hx, ne⟩ := null.carry (ideal_le.2 fun i => (residue_eq_zero_iff _).1 (H.mem i)) ca
  obtain ⟨⟨k, hk⟩, k0, k1⟩ := (coprime ne).exists_SL2_col 0
  have col (g : Matrix (Fin 2) (Fin 2) Λ) (i) : (g * C * k) i 0 ∈ ideal y := by
    rw [mul_assoc, mul_apply]
    exact sum_mem fun l _ => Ideal.mul_mem_left _ _ (by simpa [mul_apply, mulVec, dotProduct, ← k0, ← k1] using hx l)
  obtain ⟨g, hg, u⟩ : ∃ g : Matrix (Fin 2) (Fin 2) Λ, g.det = 1 ∧ (g * C' * k) 0 0 = 1 := by
    obtain ⟨a, b, e⟩ := coprime (H.exists_unit (T.mul det_one hk).1 (col 1))
    simp only [mul_assoc, one_mul] at e ⊢
    generalize C' * k = M at e
    exact ⟨!![a, b; -M 1 0, M 0 0], by simpa, by simpa [mul_apply]⟩
  obtain ⟨T', ca'⟩ := T.mul hg hk
  have F := H.five T' (col g)
  refine ⟨H.presents T d₂ d₁ rk.le (V (H.versal T (F.of_mem H.p_eq ?_ rfl fun K _ m => ?_) ?_)), _, _, T', col g, u ▸ isUnit_one, fun h =>
    positive_carry h (H.presents T T'.det₂ T'.det₁ ((Submodule.finrank_le _).trans (by simp)) (H.versal T' F ⟨0, 0, by simp [u]⟩)) (ca.trans ca')⟩
  · simp [Fin.forall_fin_succ, T.mem, H.two]
  · simp [Fin.forall_fin_succ, ← Ideal.Quotient.eq_zero_iff_mem] at m ⊢; simp [mul_apply, m]
  · by_contra! c; simpa [mul_apply, c] using congrArg z u

end Shape
end ArtinAllFields.EisensteinContinuation₃.WildCollision
