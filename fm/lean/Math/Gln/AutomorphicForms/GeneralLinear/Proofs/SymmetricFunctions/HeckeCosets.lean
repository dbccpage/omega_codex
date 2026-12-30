import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.IwasawaDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.FinitePlaces.ResidueField
import Gln.AutomorphicForms.GeneralLinear.Proofs.IntegralMatrices.MaximalCompactMembership

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SymmetricHeckeCosets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition GeneralLinearForms.Proofs₂.CompletedIntegersResidueField GeneralLinearForms.Proofs₂.MaximalCompactMembership₂

variable {n : ℕ}
theorem sq0 {R : Type} [CommRing R] {I : Finset (Fin n)} {N N' : Matrix (Fin n) (Fin n) R} (h : ∀ a, ∀ b ∈ I, N a b = 0)
    (h' : ∀ a ∉ I, ∀ b, N' a b = 0) : N * N' = 0 := Matrix.ext fun a b => Matrix.mul_apply.trans (Finset.sum_eq_zero fun c _ => by
  by_cases e : c ∈ I <;> simp [h, h', e])

variable {k : Type} [Field k] [NumberField k] {v : Pl k} (ϖ : (v.adicCompletion k)ˣ)
def tI (I : Finset (Fin n)) : GL (Fin n) (v.adicCompletion k) := dg fun j => if j ∈ I then ϖ else 1
theorem te (I : Finset (Fin n)) : tI ϖ I = dg fun j => ϖ ^ (if j ∈ I then 1 else 0 : ℤ) :=
  congrArg dg (funext fun j => by split_ifs <;> simp)
theorem ud {y : GL (Fin n) (v.adicCompletion k)} (h : Uni y) : y.val.det = 1 := by
  simp [det_of_upperTriangular (uni_iff.1 h).1, (uni_iff.1 h).2]
theorem d1 {a b : GL (Fin n) (v.adicCompletion k)} (ha : Uni a) (hb : Uni b) (t) : Valued.v ((a * t)⁻¹ * (b * t)).val.det = 1 := by
  simp [ud ha, ud hb, t.det_ne_zero]
theorem herm (hϖ : Unif v ϖ) (J : Finset (Fin n)) {κ} (κ1 : κ ∈ KO v n) : ∃ (I : Finset (Fin n)) (A : Matrix _ _ _)
    (A1 : ∀ a ∉ I, ∀ b, A a b = 0) (A2 : ∀ a, ∀ b ∈ I, A a b = 0), I.card = J.card ∧ A.BlockTriangular id ∧
    (∀ a b, Valued.v (A a b) ≤ 1) ∧ Uni (un _ (sq0 A2 A1)) ∧ (un _ (sq0 A2 A1) * tI ϖ I)⁻¹ * (κ * tI ϖ J) ∈ KO v n := by
  set t := tI (n := n) ϖ with ht
  obtain ⟨l, y, x, y1, x1, e⟩ := (LocalIwasawaDecomposition.main k v n ϖ hϖ (κ * t J)).exists
  have im : ∀ {A B : Matrix (Fin n) (Fin n) (v.adicCompletion k)}, (∀ a b, Valued.v (A a b) ≤ 1) → (∀ a b, Valued.v (B a b) ≤ 1) →
      ∀ a b, Valued.v ((A * B) a b) ≤ 1 := fun h h' a b => Valuation.map_sum_le _ fun c _ =>
    (map_mul Valued.v _ _).trans_le (mul_le_one' (h a c) (h' c b))
  have it : ∀ I a b, Valued.v ((t I).val a b) ≤ 1 := fun I a b => by
    simp only [ht, tI, dg, diagonal_apply]; split_ifs <;> simp [show Valued.v ϖ.val ≤ 1 from hϖ.le.trans exp_neg_one_lt.le]
  have b1 := im (im (valued_entry_le_one_and_det_of_mem_maximalCompact v κ1).1 (it J)) (valued_entry_le_one_and_det_of_mem_maximalCompact v (inv_mem x1)).1
  have b2 := im (im (valued_entry_le_one_and_det_of_mem_maximalCompact v x1).1 (it Jᶜ)) (valued_entry_le_one_and_det_of_mem_maximalCompact v (inv_mem κ1)).1
  have tc : ∀ g, t Finset.univ * g = g * t Finset.univ := fun g => Units.ext (by simp [ht, tI, dg, ← smul_one_eq_diagonal])
  rw [← Units.val_mul, ← Units.val_mul, e, mul_inv_cancel_right] at b1
  rw [← Units.val_mul, ← Units.val_mul, show x * t Jᶜ * κ⁻¹ = (dg fun j => ϖ ^ l j)⁻¹ * y⁻¹ * t Finset.univ by
    rw [← _root_.mul_inv_rev, eq_mul_inv_of_mul_eq e.symm, show t Jᶜ = (t J)⁻¹ * t Finset.univ from eq_inv_mul_of_mul_eq
      ((diagonalGL_map_mul _ _).symm.trans (congrArg dg (funext fun j => by by_cases a : j ∈ J <;> simp [a]))), mul_assoc, mul_assoc, tc]
    group] at b2
  let I := Finset.univ.filter fun j => l j = 1
  have lI : (dg fun j => ϖ ^ l j) = t I := (congrArg dg (funext fun j => congrArg (ϖ ^ ·) (by
    have c1 := (congrArg Valued.v (mul_diagonal _ _ _ _)).ge.trans (b1 j j)
    have c2 := b2 j j
    rw [(uni_iff.1 y1).2, one_mul, v_zpow hϖ, ← WithZero.exp_zero, WithZero.exp_le_exp] at c1
    rw [ht, tI, diagonal_inv_mul_mul_diagonal_apply, (uni_iff.1 (uni_inv y1)).2, mul_one, if_pos (Finset.mem_univ _), ← _root_.zpow_neg, ← _root_.zpow_add_one,
      v_zpow hϖ, ← WithZero.exp_zero, WithZero.exp_le_exp] at c2
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    omega))).trans (te ϖ I).symm
  rw [lI] at e b1 b2
  have vd : ∀ I, Valued.v (t I).val.det = WithZero.exp (-(I.card : ℤ)) := fun I => by
    rw [← v_zpow hϖ]; simp [ht, tI, dg, apply_ite Units.val]
  have Ic : I.card = J.card := by
    have := congrArg (Valued.v ·.val.det) e
    simp only [Units.val_mul, det_mul, map_mul, (valued_entry_le_one_and_det_of_mem_maximalCompact v κ1).2, (valued_entry_le_one_and_det_of_mem_maximalCompact v x1).2, vd, ud y1, map_one, one_mul, mul_one,
      WithZero.exp_inj] at this
    omega
  have yi : ∀ a, ∀ b ∉ I, Valued.v (y.val a b) ≤ 1 := fun a b d => by simpa [ht, tI, dg, d] using b1 a b
  let Y : Matrix _ _ _ := of fun a b => if a ∉ I ∧ b ∉ I then y.val a b else if a = b then 1 else 0
  have Yu : ∀ a b, b ≤ a → Y a b = if a = b then 1 else 0 := fun a b d => by simp [Y, y1 a b d]
  let z : GL (Fin n) _ := .mkOfDetNeZero Y (by
    rw [det_of_upperTriangular fun a b d => (Yu a b d.le).trans (if_neg d.ne')]; simp [Yu])
  have zu : Uni z := Yu
  have z1 : z ∈ KO v n := mem_maximalCompact_of_valued_entry_le_one v (fun a b => by
    show Valued.v (ite _ _ _) ≤ 1
    split_ifs with d; exacts [yi a b d.2, by simp, by simp]) (by rw [ud zu, map_one])
  let A₀ : Matrix _ _ _ := of fun a b => if a ∈ I ∧ b ∉ I then y.val a b else 0
  have zi : ∀ a, ∀ b ∈ I, (z⁻¹).val a b = (1 : Matrix _ _ _) a b := fun a b d => by
    rw [← z.inv_mul, Matrix.mul_apply]; simp [z, Y, d, -coe_units_inv]
  have A1 : ∀ a ∉ I, ∀ b, (A₀ * (z⁻¹).val) a b = 0 := fun a d b => by simp [Matrix.mul_apply, A₀, d]
  have A2 : ∀ a, ∀ b ∈ I, (A₀ * (z⁻¹).val) a b = 0 := fun a b d => by
    simp [Matrix.mul_apply, zi _ b d, Matrix.one_apply, A₀, d, -coe_units_inv]
  have A3 : (A₀ * (z⁻¹).val).BlockTriangular id := BlockTriangular.mul (fun a b d => by simp [A₀, (uni_iff.1 y1).1 d])
    (uni_iff.1 (uni_inv zu)).1
  have A4 := im (A := A₀) (fun a b => by
    show Valued.v (ite _ _ _) ≤ 1
    split_ifs with d; exacts [yi a b d.2, by simp]) (valued_entry_le_one_and_det_of_mem_maximalCompact v (inv_mem z1)).1
  have A5 : (un _ (sq0 A2 A1) * z).val = of fun a b => if b ∈ I then (1 : Matrix _ _ _) a b else y.val a b := by
    show (1 + _) * z.val = _
    rw [add_mul, one_mul, Units.inv_mul_cancel_right]
    ext1 a b
    by_cases c : a ∈ I <;> by_cases d : b ∈ I <;> simp [z, Y, A₀, c, d, Matrix.one_apply]
    exact fun f => d (f ▸ c)
  generalize A₀ * (z⁻¹).val = A at *
  have Au : Uni (un _ (sq0 A2 A1)) := uni_iff.2 ⟨blockTriangular_one.add A3, fun a => by
    by_cases c : a ∈ I <;> simp [un, A1, A2, c]⟩
  refine ⟨I, A, A1, A2, Ic, A3, A4, Au, ?_⟩
  rw [e, show (un _ (sq0 A2 A1) * t I)⁻¹ * (y * t I * x) = z * ((y * t I)⁻¹ * (un _ (sq0 A2 A1) * z * t I))⁻¹ * x by
    rw [mul_assoc _ z (t I), show z * t I = t I * z from Units.ext (Matrix.ext fun a b => by
      by_cases f : a = b
      · simp [ht, tI, dg, f, mul_comm]
      by_cases c : a ∈ I <;> by_cases d : b ∈ I <;> simp [z, Y, ht, tI, dg, c, d, f])]
    group]
  refine mul_mem (mul_mem z1 (inv_mem (mem_maximalCompact_of_valued_entry_le_one v (fun a b => ?_) (d1 y1 (uni_mul Au zu) _)))) x1
  rw [ht, tI, _root_.mul_inv_rev, mul_assoc, ← mul_assoc y⁻¹, ← mul_assoc, diagonal_inv_mul_mul_diagonal_apply, Units.val_mul y⁻¹, A5, Matrix.mul_apply]
  by_cases d : b ∈ I
  · simpa [diagonal_inv_mul_mul_diagonal_apply, ht, tI, d, Matrix.one_apply, -coe_units_inv, -Units.val_mul] using b2 a b
  · simp only [Matrix.of_apply, if_neg d, ← Matrix.mul_apply, Units.inv_mul, Matrix.one_apply]
    by_cases f : a = b <;> simp [f, d]

theorem cs {I : Finset (Fin n)} {N A : Matrix (Fin n) (Fin n) (v.adicCompletion k)} (N1 : ∀ a, ∀ b ∈ I, N a b = 0)
    (N2 : ∀ a ∉ I, ∀ b, N a b = 0) (a2 : ∀ a, ∀ b ∈ I, A a b = 0) (a1 : ∀ a ∉ I, ∀ b, A a b = 0) :
    ((un N (sq0 N1 N2) * tI ϖ I)⁻¹ * (un A (sq0 a2 a1) * tI ϖ I)).val = 1 + (ϖ⁻¹).val • (A - N) := Matrix.ext fun a b => by
  rw [_root_.mul_inv_rev, mul_assoc, ← mul_assoc (un N _)⁻¹, ← mul_assoc, tI, diagonal_inv_mul_mul_diagonal_apply,
    show ((un N _)⁻¹ * un A _).val = 1 + (A - N) from show (1 - N) * (1 + A) = _ by
      rw [sub_mul, one_mul, mul_add, mul_one, sq0 N1 a1, add_zero, add_sub_assoc]]
  by_cases e : a ∈ I <;> by_cases f : b ∈ I <;> simp [e, f, a1, a2, N1, N2]
  · rw [one_apply_ne fun x : a = b => f (x ▸ e), zero_add, zero_add]
  · rw [one_apply_ne fun x : a = b => e (x ▸ f), mul_zero]
theorem near (x : v.adicCompletionIntegers k) : Valued.v ((x : v.adicCompletion k) - rep v (IsLocalRing.residue _ x)) < 1 := by
  simpa using (res_zero v (x - rep v (IsLocalRing.residue _ x))).1 (by rw [map_sub, res_rep, sub_self])
theorem perm {I J : Finset (Fin n)} (h : I.card = J.card) : ∃ w ∈ KO v n, w * tI ϖ J = tI ϖ I * w := by
  let e : {x // x ∈ I} ≃ {x // x ∈ J} := Finset.equivOfCardEq h
  have s : ∀ x, e.extendSubtype x ∈ J ↔ x ∈ I := fun x =>
    ⟨fun h => by_contra fun d => e.extendSubtype_not_mem x d h, e.extendSubtype_mem x⟩
  generalize e.extendSubtype = σ at s
  let w : GL (Fin n) (v.adicCompletion k) := ⟨submatrix 1 σ id, submatrix 1 id σ, by
    simpa using submatrix_mul_equiv (1 : Matrix _ _ (v.adicCompletion k)) (1 : Matrix _ _ _) σ (.refl (Fin n)) σ, by simp⟩
  have w1 : w ∈ KO v n := mem_integralGL_iff₅.2 fun a b => by simp only [w, submatrix_apply, Matrix.one_apply]; split_ifs <;> simp
  refine ⟨w, w1, Units.ext (Matrix.ext fun a b => ?_)⟩
  simp only [Units.val_mul, tI, dg, mul_diagonal, diagonal_mul, w, submatrix_apply, Matrix.one_apply, id, ← s]
  by_cases f : σ a = b <;> simp [f]

theorem main : St_cos := by
  intro k _ _ v n i ϖ hϖ hi
  let F := IsLocalRing.ResidueField (v.adicCompletionIntegers k)
  have : Finite F := have := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot; .of_equiv _ (resEquiv v).toEquiv
  have := Fintype.ofFinite F
  let P := fun I : Finset (Fin n) => {x : Fin n × Fin n // x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∉ I}
  let N : ∀ I, (P I → F) → Matrix (Fin n) (Fin n) (v.adicCompletion k) := fun I c =>
    of fun a b => if h : a < b ∧ a ∈ I ∧ b ∉ I then (rep v (c ⟨(a, b), h⟩) : v.adicCompletion k) else 0
  have N1 : ∀ I c a, ∀ b ∈ I, N I c a b = 0 := fun I c a b e => dif_neg fun h => h.2.2 e
  have N2 : ∀ I c, ∀ a ∉ I, ∀ b, N I c a b = 0 := fun I c a e b => dif_neg fun h => e h.2.1
  let u := fun I c => un (N I c) (sq0 (N1 I c) (N2 I c))
  have u1 : ∀ I c, u I c ∈ KO v n ∧ Uni (u I c) := fun I c => ⟨unipotent_mem_integralGL _ fun a b => by
    simp only [N, Matrix.of_apply]; split_ifs; exacts [(rep v _).2, by simp], fun a b d => by simp [u, un, N, d.not_gt, Matrix.one_apply]⟩
  let t := tI (n := n) ϖ
  have te : ∀ I, t I = _ := te ϖ
  have cs := fun I c A => cs ϖ (A := A) (N1 I c) (N2 I c)
  have vi : ∀ x, Valued.v ((ϖ⁻¹).val * x) ≤ 1 ↔ Valued.v x < 1 := fun x => by
    rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, hϖ, inv_mul_le_one₀ (by simp)]
    exact ⟨fun h => h.trans_lt exp_neg_one_lt, le_exp_neg_one⟩
  have inj : ∀ I c c', (u I c * t I)⁻¹ * (u I c' * t I) ∈ KO v n → c = c' := fun I c c' h => funext fun p => by
    have := (mem_integralGL_iff₅.1 h p.1.1 p.1.2).1
    rw [cs I c _ (N1 I c') (N2 I c'), Matrix.add_apply, one_apply_ne p.2.1.ne, zero_add, Matrix.smul_apply, smul_eq_mul, vi, Matrix.sub_apply] at this
    simp only [N, Matrix.of_apply, dif_pos p.2] at this
    have := (res_zero v (rep v (c' p) - rep v (c p))).2 this
    rwa [map_sub, res_rep, res_rep, sub_eq_zero, eq_comm] at this
  let J := Finset.univ.filter fun j : Fin n => j.val < i
  have Jc : J.card = i := by simp [J, Fin.card_filter_val_lt, hi]
  have tJ : blockScalarDiagonal i ϖ = t J := Units.ext (by simp [blockScalarDiagonal, t, tI, dg, J, apply_ite Units.val])
  rw [tJ]
  refine ⟨fun I => Finset.univ.image (u I), fun I => ⟨?_, by simpa using u1 I⟩, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ fun c c' e => inj I c c' (by simp [e]), Finset.card_univ, Fintype.card_fun,
      Fintype.card_subtype, Nat.cast_pow, ← card_res, Nat.card_eq_fintype_card]
  · rintro ⟨I, _⟩ ⟨a, b⟩
    obtain ⟨c, -, rfl⟩ := (Finset.mem_image (f := u I)).1 b
    obtain ⟨w, w1, e⟩ := perm ϖ (a.trans Jc.symm)
    exact ⟨⟨_, mul_mem (u1 I c).1 w1⟩, Eq.trans (congrArg QuotientGroup.mk ((mul_assoc _ _ _).trans ((congrArg _ e).trans
      (mul_assoc _ _ _).symm))) (QuotientGroup.mk_mul_of_mem (u I c * t I) w1)⟩
  · rintro ⟨I, _⟩ ⟨-, b⟩ ⟨I', _⟩ ⟨-, b'⟩ e
    obtain ⟨c, -, rfl⟩ := (Finset.mem_image (f := u I)).1 b
    obtain ⟨c', -, rfl⟩ := (Finset.mem_image (f := u I')).1 b'
    replace e : (u I c * t I)⁻¹ * (u I' c' * t I') ∈ KO v n := QuotientGroup.eq.1 e
    obtain rfl : I = I' := Finset.ext fun j => by
      have := congrFun ((LocalIwasawaDecomposition.main k v n ϖ hϖ (u I' c' * t I')).unique ⟨_, _, (u1 I c).2, e, by
        rw [← te, mul_inv_cancel_left]⟩ ⟨_, _, (u1 I' c').2, one_mem _, by rw [← te, mul_one]⟩) j
      by_cases a : j ∈ I <;> by_cases b : j ∈ I' <;> simp [a, b] at this ⊢
    rw [inj I c c' e]
  rintro _ ⟨⟨κ, κ1⟩, rfl⟩
  obtain ⟨I, A, A1, A2, Ic, A3, A4, Au, e⟩ := herm ϖ hϖ J κ1
  let c : P I → F := fun p => IsLocalRing.residue _ ⟨_, A4 p.1.1 p.1.2⟩
  refine ⟨(I, u I c), ⟨Ic.trans Jc, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩, QuotientGroup.eq.2 ?_⟩
  show (u I c * t I)⁻¹ * (κ * t J) ∈ _
  rw [← mul_inv_cancel_left (un _ (sq0 A2 A1) * t I) (κ * t J), ← mul_assoc]
  refine mul_mem (mem_maximalCompact_of_valued_entry_le_one v (fun a b => ?_) (d1 (u1 I c).2 Au _)) e
  rw [cs I c _ A2 A1]
  refine Valuation.map_add_le _ ((valued_entry_le_one_and_det_of_mem_maximalCompact v (one_mem _)).1 a b) ((vi _).2 ?_)
  simp only [N, Matrix.sub_apply, Matrix.of_apply]
  split_ifs with d
  · exact near ⟨_, A4 a b⟩
  · rw [sub_zero, show A a b = 0 from if e : a ∈ I then if f : b ∈ I then A2 a b f else
      A3 ((not_lt.1 fun x => d ⟨x, e, f⟩).lt_of_ne fun x : b = a => f (x ▸ e)) else A1 a e b, map_zero]
    exact zero_lt_one

end GeneralLinearForms.Proofs₂.SymmetricHeckeCosets
