import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part18
import Mathlib.GroupTheory.RegularWreathProduct

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.A.P
variable {p : ℕ} [hp : Fact p.Prime] {P D : Type} [Group P] [TopologicalSpace P]
theorem Fe_exchange {O : Subgroup P} {n : ℕ} {y : Fin (n + 2) → O} (h : A.IsFreeProPOn₂ p y) {B : Type} [CommGroup B] [Finite B] (pB : IsPGroup p B) (χ : O →* B) (lc : IsLocallyConstant χ) (ex : ∀ g, χ g ^ p = 1)
    (s : Set (Fin (n + 2))) (hs : ∀ j ∈ s, χ (y j) = 1) (d : O) (hd : χ d ≠ 1) (k) (hk : k ∉ s) : ∃ z : Fin (n + 2) → O, A.IsFreeProPOn₂ p z ∧ z k = d ∧ ∀ j ∈ s, z j = y j := by
  classical
  have un : ∀ t : O →* Multiplicative (ZMod p), IsLocallyConstant t → (∀ j, t (y j) = 1) → t = 1 := fun t l a =>
    (h.2 _ (.of_card (n := 1) (by simp)) 1).unique ⟨l, funext a⟩ ⟨IsLocallyConstant.const 1, rfl⟩
  by_contra no
  have : ∀ i, ∃ t : O →* B, IsLocallyConstant t ∧ t d = 1 ∧ t (y i) = χ (y i) ∧ ∀ j ≠ i, t (y j) = 1 := fun i => by
    by_cases m : i ∈ s
    · exact ⟨1, IsLocallyConstant.const 1, rfl, (hs i m).symm, fun _ _ => rfl⟩
    obtain ⟨t, l, a, b⟩ : ∃ t : O →* Multiplicative (ZMod p), IsLocallyConstant t ∧ (∀ j, t ((Function.update y i d ∘ Equiv.swap i k) j) = 1) ∧ t ≠ 1 := by
      by_contra! k'
      refine no ⟨_, Fe_of_forall_character_mod_p_eq_one h k', by simp, fun j o => ?_⟩
      have j1 : j ≠ i := fun e => m (e ▸ o)
      have j2 : j ≠ k := fun e => hk (e ▸ o)
      simp [Equiv.swap_apply_of_ne_of_ne j1 j2, j1]
    have a' : ∀ j, t (Function.update y i d j) = 1 := (Equiv.swap i k).surjective.forall.2 a
    have a1 : t d = 1 := by simpa using a' i
    have a2 : ∀ j ≠ i, t (y j) = 1 := fun j o => by simpa [o] using a' j
    have a3 : (t (y i)).toAdd ≠ 0 := fun e => b (un t l fun j => if o : j = i then o ▸ toAdd.injective e else a2 j o)
    have := hp.out.one_lt
    refine ⟨MonoidHom.mk' (fun g => χ (y i) ^ ((t g).toAdd * (t (y i)).toAdd⁻¹).val) fun u v => by
      rw [map_mul, toAdd_mul, add_mul, ZMod.val_add, ← pow_eq_pow_mod _ (ex _), pow_add], l.comp fun g => χ (y i) ^ (g.toAdd * (t (y i)).toAdd⁻¹).val, by simp [a1], by simp [a3, ZMod.val_one], fun j o => by simp [a2 j o]⟩
  choose t t1 t2 t3 t4 using this
  have : χ = ∏ i, t i := (h.2 B pB (χ ∘ y)).unique ⟨lc, rfl⟩ ⟨Finset.prod_induction t (fun f : O →* B => IsLocallyConstant f) (fun _ _ a b => a.mul b) (IsLocallyConstant.const 1) fun i _ => t1 i, funext fun j => by
    rw [Function.comp_apply, MonoidHom.finsetProd_apply, Finset.prod_eq_single j (fun i _ o => t4 i j o.symm) (by simp), t3]; rfl⟩
  exact hd (by rw [this, MonoidHom.finsetProd_apply]; simp [t2])
theorem exists_Fe_extending_pair {ν : ℕ} {x : Fin (ν + 2) → P} (h : A.IsFreeProPOn₂ p x) (p2 : p ≠ 2) (m : Fin ν) (j : ℕ) : ∃ (W : Type) (_ : Group W) (ρ : P →* W) (B : Subgroup W) (u : Fin 2 → P), IsLocallyConstant ρ ∧ ρ (x 1) = 1 ∧
    (∀ i : Fin ν, ρ (x i.succ.succ) ^ p = 1 ∧ (i ≠ m → ρ (x i.succ.succ) = 1)) ∧ (∀ i, ρ (u i ^ p ^ j) ∈ B ∧ ∀ f : P →* Multiplicative ℤ_[p], f (u i) = 1) ∧
      ∀ (D : Type) [Group D] [TopologicalSpace D] (O : Subgroup D) n (y : Fin (n + 2) → O) (σ : O →* W) (d : Fin 2 → O), A.IsFreeProPOn₂ p y → IsLocallyConstant σ → (∀ g, σ g ∈ B) → (∀ i, σ (d i) = ρ (u i ^ p ^ j)) →
        ∃ z : Fin (n + 2) → O, A.IsFreeProPOn₂ p z ∧ z 0 = d 0 ∧ z 1 = d 1 := by
  classical
  let E := Multiplicative (ZMod (p ^ (j + 1)))
  let Γ := Multiplicative (ZMod p)
  have pE : IsPGroup p E := .of_card (n := j + 1) (by simp [E])
  let β : (Γ → E) →* E ≀ᵣ Γ := MonoidHom.mk' (fun f => ⟨f, 1⟩) fun _ _ => by ext <;> simp
  obtain ⟨ρ, r1, r2⟩ := (h.2 (E ≀ᵣ Γ) (.of_card (n := (j + 1) * p + 1) (by simp [RegularWreathProduct.card, E, Γ, pow_add, pow_mul])) (Fin.cons (β (Pi.mulSingle 1 (ofAdd 1)))
    (Fin.cons 1 fun i => if i = m then RegularWreathProduct.inl (ofAdd 1) else 1))).exists
  have r3 : ρ (x 0) = β (Pi.mulSingle 1 (ofAdd 1)) := congrFun r2 0
  have r4 : ∀ i : Fin ν, ρ (x i.succ.succ) = if i = m then RegularWreathProduct.inl (ofAdd 1) else 1 := fun i => congrFun r2 _
  let B := (powMonoidHom p : (Γ → E) →* _).ker.map β
  let c : Fin 2 → P := ![x m.succ.succ, (x m.succ.succ)⁻¹]
  let γ : Fin 2 → Γ := ![ofAdd 1, (ofAdd 1)⁻¹]
  have hc : ∀ i, ρ (c i) = RegularWreathProduct.inl (γ i) := Fin.forall_fin_two.2 ⟨by simp [c, γ, r4], by simp [c, γ, r4]⟩
  have hu : ∀ i, ρ ((c i * x 0 * (c i)⁻¹ * (x 0)⁻¹) ^ p ^ j) = β ((Pi.mulSingle (M := fun _ => E) (γ i) (ofAdd 1) / Pi.mulSingle (M := fun _ => E) (1 : Γ) (ofAdd 1)) ^ p ^ j) := fun i => by
    rw [map_pow, map_pow]
    congr 1
    simp only [map_mul, map_inv, hc, r3]
    ext q
    · simp [β, Pi.mulSingle_apply, inv_mul_eq_one, eq_comm (a := γ i), div_eq_mul_inv]
    · simp [β]
  have g0 : γ 0 ≠ 1 := by simp [γ, Γ]
  have g1 : γ 1 ≠ 1 := by simp [γ, Γ]
  have g2 : γ 1 ≠ γ 0 := fun e => by
    have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.out.two_le p2.symm⟩
    exact ZMod.neg_one_ne_one (n := p) (congrArg toAdd e)
  have e0 : (ofAdd 1 : E) ^ p ^ j ≠ 1 := fun e => by
    have : ((p ^ j : ℕ) : ZMod (p ^ (j + 1))) = 0 := by simpa using congrArg toAdd e
    have := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).1 ((ZMod.natCast_eq_zero_iff _ _).1 this)
    omega
  refine ⟨_, _, ρ, B, fun i => c i * x 0 * (c i)⁻¹ * (x 0)⁻¹, r1, congrFun r2 1, fun i => ⟨?_, fun o => by simp [r4, o]⟩, fun i => ⟨⟨_, ?_, (hu i).symm⟩, fun f => by simp⟩, fun D _ _ O n y σ d fy lc sB sd => ?_⟩
  · rw [r4]
    split_ifs
    · rw [← map_pow, show (ofAdd 1 : Γ) ^ p = 1 by simpa [Γ] using pow_card_eq_one' (x := (ofAdd 1 : Γ)), map_one]
    · simp
  · funext q
    change (_ ^ _) ^ p = (1 : E)
    rw [← pow_mul, ← pow_succ]
    convert pow_card_eq_one' (G := E)
    simp [E]
  have s1 : ∀ g, (σ g).right = 1 ∧ (σ g).left ^ p = 1 := fun g => by
    obtain ⟨f, a, b⟩ := sB g
    exact b ▸ ⟨rfl, a⟩
  let χ : Γ → O →* E := fun q => MonoidHom.mk' (fun g => (σ g).left q) fun a b => by simp [s1]
  have k : ∀ q i, χ q (d i) = (Pi.mulSingle (M := fun _ => E) (γ i) (ofAdd 1) q / Pi.mulSingle (M := fun _ => E) 1 (ofAdd 1) q) ^ p ^ j := fun q i => congrArg (fun w => w.left q) ((sd i).trans (hu i))
  obtain ⟨z, z1, z2, -⟩ := Fe_exchange fy pE (χ (γ 0)) (lc.comp fun w => w.left _) (fun g => congrFun (s1 g).2 _) ∅ (by simp) (d 0) (by simpa [k, g0] using e0) 0 (by simp)
  obtain ⟨w, w1, w2, w3⟩ := Fe_exchange z1 pE (χ (γ 1)) (lc.comp fun w => w.left _) (fun g => congrFun (s1 g).2 _) {0} (by simp [z2, k, g1, g2]) (d 1) (by simpa [k, g1] using e0) 1 (by simp)
  exact ⟨w, w1, (w3 0 rfl).trans z2, w2⟩
variable [Pf P] [Group D] [TopologicalSpace D] [Pf D]
theorem exists_openSubgroup_marks_totally_ramified {r : ℕ} {a : Fin r → ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) P} {φ : P →ₜ* D} (p2 : p ≠ 2) (h : OrbifoldSurfaceGroup.IsCuspPowerQuotient S φ (Fin.cons 0 fun i => p ^ a i)) (U : Subgroup D) (hU : IsOpen (U : Set D))
    (mk : ∀ (i : Fin r) x t, φ (x * S.c i.succ (ofAdd t) * x⁻¹) ∈ U → (p : ℤ_[p]) ^ a i ∣ t) (l : P →* Multiplicative (ZMod p)) (ls : Function.Surjective l) (lU : ∀ x, φ x ∈ U → l x = 1) (l0 : ∀ t, l (S.c 0 t) = 1)
    (n0 : φ (S.c 0 (ofAdd 1)) ∉ U) : ∃ (γ m : ℕ) (T : CuspidalExtension.ProPSurfaceGroup p (γ + 2) (m + 3) U), (∃ κ : Fin r → ℕ, (∀ i, κ i * p ^ a i = U.index) ∧ 2 * γ + m + 5 + ∑ i, κ i = r * U.index + U.index) ∧
      ∀ i x t (d : U), d = φ (x * S.c i (ofAdd t) * x⁻¹) → ∃ b v s, d = v * T.c b (ofAdd s) * v⁻¹ := by
  classical
  have := profinite_of_isOpen_subgroup_torsion U hU
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  obtain ⟨V, _, γ, k, T, ψ, a', j, q, ε, hT, f0, f4, f1, f2, f3, q₀, e, cs, hγ⟩ := openSubgroup_surfaceGroup_genus_formula h (by omega) (by omega) U hU
  obtain ⟨m, s, hs⟩ := exists_fin_embedding_mem_range_iff fun b => j b = 0
  obtain ⟨T', -, -, hc⟩ := orbifoldQuotientLemma1_holds p γ k V U T ψ a' _ s hT (fun b => (mul_eq_zero.1 ((f0 _).trans (by rw [(hs _).1 ⟨b, rfl⟩]; rfl))).resolve_left (f4 _)) fun b hb => Subtype.ext (by
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 (mt (hs b).2 hb)
    obtain ⟨x, hx⟩ := h.1 (q b)
    have := (ψ (T.c b (ofAdd 1))).2
    rw [f1, ← hi, ← hx] at this ⊢
    rw [to_one _ _ (to_kill h i.succ) (mk i x _ (by simpa using this))]; simp)
  have ix := U.index_comap_of_surjective (f := φ.toMonoidHom) h.1
  have c0 : m = Fintype.card {b // j b = 0} := by
    rw [← Fintype.card_congr (Equiv.subtypeEquivRight hs), Fintype.card_range, Fintype.card_fin]
  have c1 : ∀ i : Fin r, Fintype.card {b // j b = i.succ} * p ^ a i = U.index := fun i => by
    rw [← ix, ← sum_cusp_degrees_eq_index cs i.succ, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun b _ => congrArg _ (le_antisymm ((pow_dvd_pow_iff p0 PadicInt.prime_p.not_isUnit).1 (mk i (q₀ b) _ ((congrArg (fun c => φ (q₀ b * S.c c (ofAdd (p ^ e b)) * (q₀ b)⁻¹) ∈ U) b.2).mp ((cs.1 b _).2 dvd_rfl))))
      ((pow_dvd_pow_iff p0 PadicInt.prime_p.not_isUnit).1 ((cs.1 b _).1 (show φ _ ∈ U from ?_))))
    rw [b.2, map_mul, map_mul, show φ (S.c i.succ (ofAdd (p ^ a i))) = 1 from to_kill h i.succ]; simp
  have c2 : k = m + ∑ i : Fin r, Fintype.card {b // j b = i.succ} := by
    rw [c0, ← Fin.sum_univ_succ fun c => Fintype.card {b // j b = c}, ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv j), Fintype.card_fin]
  have c3 : m < U.index := by
    obtain ⟨b, ⟨x, v, o, t, y⟩, -⟩ := cs.2 0 1
    rw [← ix, ← sum_cusp_degrees_eq_index cs 0, c0, ← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_lt_sum (fun _ _ => Nat.one_le_pow _ _ hp.out.pos) ⟨⟨b, x⟩, Finset.mem_univ _, Nat.one_lt_pow (fun z => n0 ?_) hp.out.one_lt⟩
    have := mul_mem (mul_mem o ((cs.1 b 1).2 (by rw [show e b = 0 from z, pow_zero]))) (inv_mem o)
    rwa [x, show v * (q₀ b * S.c 0 (ofAdd 1) * (q₀ b)⁻¹) * v⁻¹ = v * q₀ b * S.c 0 (ofAdd 1) * (v * q₀ b)⁻¹ by group, ← conj_mul_padicHom_eq_conj _ _ t, ← y, one_mul, inv_one, mul_one] at this
  have c4 : p ≤ m := by
    have := Fintype.card_le_of_surjective (fun b : {b // j b = 0} => l (q₀ b)) (ls.forall.2 fun x => by
      obtain ⟨b, ⟨y, v, o, t, rfl⟩, -⟩ := cs.2 0 x
      exact ⟨⟨b, y⟩, by simp [lU v o, l0]⟩)
    simpa [c0] using this
  have c5 : ∑ i : Fin r, Fintype.card {b // j b = i.succ} ≤ r * U.index := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos (a i))).trans_eq (c1 i)
  have := hp.out.two_le
  rw [ix, c2, show 2 * 1 + (r + 1) - 2 = r + 1 by omega, mul_add, mul_comm _ r] at hγ
  obtain ⟨γ, rfl⟩ : ∃ x, γ = x + 2 := ⟨γ - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ x, m = x + 3 := ⟨m - 3, by omega⟩
  choose w hw using fun b => isConj_iff.1 (hc b)
  refine ⟨γ, m, T', ⟨_, c1, by omega⟩, Fin.cases (fun x t d o => ?_) fun i x t d o => ⟨0, 1, 0, Subtype.ext ?_⟩⟩
  swap
  · have := to_one _ _ (to_kill h i.succ) (mk i x t (o ▸ d.2))
    rw [o, map_mul, map_mul, this]; simp
  obtain ⟨b, y, v, z, u, o'⟩ := f3 0 (φ x)
  have k1 : q b * φ (S.c (j b) (ofAdd t)) * (q b)⁻¹ = v⁻¹ * d * v := by
    rw [o, y, map_mul, map_mul, map_inv, o', show v * q b * φ (S.c 0 u) * φ (S.c 0 (ofAdd t)) * (v * q b * φ (S.c 0 u))⁻¹ = v * q b * φ (S.c 0 (ofAdd t)) * (v * q b)⁻¹ from conj_mul_padicHom_eq_conj (φ.comp (S.c 0)) _ _ _]; group
  obtain ⟨c, rfl⟩ := f2 b t (k1 ▸ mul_mem (mul_mem (inv_mem z) d.2) z)
  obtain ⟨b, rfl⟩ := (hs b).2 y
  have k2 := congrArg Subtype.val (map_apply_ofAdd_eq_conj_of_one (T.c (s b)) (T'.c b) ψ.toMonoidHom ψ.continuous 1 _ (hw b).symm c)
  refine ⟨b, ⟨v, z⟩ * w b, c, Subtype.ext ?_⟩
  have k3 := k1.symm.trans ((f1 _ _).symm.trans k2)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, one_mul] at k3 ⊢
  rw [mul_inv_rev, ← mul_assoc, mul_assoc v, mul_assoc v, ← k3]; group
end ProPGrothendieck.CurveTowers.T.B
