import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.CharacterProjection

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (HasEigenvalue Whittaker Rapid ex)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace Main
open Level Module
section
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

lemma exists_mean (R : Subgroup (End ℂ W)ˣ) [Finite R] {x y : (End ℂ W)ˣ} (hx : x ∈ R) (hy : y ∈ R) : ∃ P : End ℂ W,
    x.1 * P = P ∧ y.1 * P = P ∧ (∀ v, x.1 v = v → y.1 v = v → P v = v) ∧ ∀ z, Commute z x.1 → Commute z y.1 → Commute z P := by
  let K := Subgroup.closure {x, y}
  have : Finite K := .of_injective _ (Subgroup.inclusion_injective ((Subgroup.closure_le R).2 (by rintro _ (rfl | rfl) <;> assumption)))
  have := Fintype.ofFinite K
  have h (a : K) : a.1.1 * ((Fintype.card K : ℂ)⁻¹ • ∑ k : K, k.1.1) = (Fintype.card K : ℂ)⁻¹ • ∑ k : K, k.1.1 := by
    rw [mul_smul_comm, Finset.mul_sum]
    exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft a) fun k => k.1.1)
  refine ⟨_, h ⟨x, Subgroup.subset_closure (by simp)⟩, h ⟨y, Subgroup.subset_closure (by simp)⟩, fun v h1 h2 => ?_, fun z h1 h2 => ?_⟩
  · have : K ≤ MulAction.stabilizer _ v := (Subgroup.closure_le _).2 (by rintro _ (rfl | rfl) <;> assumption)
    have (k : K) : k.1.1 v = v := this k.2
    simp [this, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  · refine (Commute.sum_right _ _ _ fun ⟨k, hk⟩ _ => ?_).smul_right _
    induction hk using Subgroup.closure_induction with
    | mem k hk => rcases hk with rfl | rfl <;> assumption
    | one => exact Commute.one_right _
    | mul a b _ _ ha hb => exact (ha (Finset.mem_univ _)).mul_right (hb (Finset.mem_univ _))
    | inv a _ ha => exact (ha (Finset.mem_univ _)).units_inv_right

lemma telescope (R : Subgroup (End ℂ W)ˣ) [Finite R] {x y : ℕ → (End ℂ W)ˣ} (hx : ∀ p, x p ∈ R) (hy : ∀ p, y p ∈ R) (s : Finset ℕ)
    (xx : ∀ p q, Commute (x p).1 (x q).1) (yy : ∀ p q, Commute (y p).1 (y q).1)
    (xy : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Commute (x p).1 (y q).1) (T : Submodule ℂ W)
    (hT : ∀ p ∈ s, ∀ v, (x p).1 v = v → (∀ q ∈ s, (y q).1 v = v) → v ∈ T) (l : List ℕ) (hl : l.Nodup) (hs : ∀ p ∈ l, p ∈ s)
    (h : W) (h1 : ∀ q ∈ s, (y q).1 h = h) (h2 : (l.map fun p => 1 - (x p).1).prod h = 0) : h ∈ T := by
  induction l generalizing h with
  | nil => rw [show h = 0 from h2]; exact zero_mem _
  | cons p l ih =>
    obtain ⟨P, a1, a2, a3, a4⟩ := exists_mean R (hx p) (hy p)
    rw [List.nodup_cons] at hl
    have hp := hs p (by simp)
    have hs' (q) (hq : q ∈ l) : q ∈ s := hs q (by simp [hq])
    have c (z : End ℂ W) (hz : ∀ q ∈ l, Commute (x q).1 z) (v) : z ((l.map fun p => 1 - (x p).1).prod v) = (l.map fun p => 1 - (x p).1).prod (z v) :=
      LinearMap.congr_fun (Commute.list_prod_right _ z (by
        simp only [List.mem_map]; rintro _ ⟨q, hq, rfl⟩; exact (Commute.one_right _).sub_right (hz q hq).symm)).eq v
    have d (q) (hq : q ∈ l) := xy q (hs' q hq) p hp (by rintro rfl; exact hl.1 hq)
    have e (q) (hq : q ∈ s) : (y q).1 (P h) = P h := by
      rcases eq_or_ne p q with rfl | n
      · exact LinearMap.congr_fun a2 h
      · exact (LinearMap.congr_fun (a4 _ (xy p hp q hq n).symm (yy q p)).eq h).trans (congrArg P (h1 q hq))
    rw [← sub_add_cancel h (P h)]
    refine add_mem (ih hl.2 hs' _ (fun q hq => by rw [map_sub, h1 q hq, e q hq]) ?_) (hT p hp _ (LinearMap.congr_fun a1 h) e)
    rw [map_sub, ← c P fun q hq => a4 _ (xx q p) (d q hq), a3, sub_self]
    · exact (sub_eq_zero.1 h2).symm
    · rw [c _ d, h1 p hp]
end

variable (κ : ArchimedeanType) (N : ℕ) {f g : ℍ → ℂ}
def PrincipalCongruenceFixedSpace : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | f ∈ V κ ∧ Fix κ Γ(N) f}
  zero_mem' := ⟨zero_mem _, fun _ _ => by simp⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun γ hγ => by rw [SlashAction.add_slash, ha.2 γ hγ, hb.2 γ hγ]⟩
  smul_mem' c _ ha := ⟨Submodule.smul_mem _ _ ha.1, fun γ hγ => by rw [ModularForm.SL_smul_slash, ha.2 γ hγ]⟩
lemma slash_mem (γ : SL(2, ℤ)) (h : f ∈ PrincipalCongruenceFixedSpace κ N) : f ∣[κ.k] γ ∈ PrincipalCongruenceFixedSpace κ N := ⟨Space.slash_mem κ γ h.1, fun δ hδ => by
  rw [← SlashAction.slash_mul, ← inv_mul_cancel_right (γ * δ) γ, SlashAction.slash_mul, h.2 _ ((Gamma_normal N).conj_mem δ hδ γ)]⟩
def rho : SL(2, ℤ) →* End ℂ (PrincipalCongruenceFixedSpace κ N) where
  toFun γ := ⟨⟨fun f => ⟨f.1 ∣[κ.k] γ⁻¹, slash_mem κ N _ f.2⟩, fun _ _ => Subtype.ext (SlashAction.add_slash ..)⟩,
    fun _ _ => Subtype.ext (ModularForm.SL_smul_slash ..)⟩
  map_one' := by ext1 f; exact Subtype.ext (by simp)
  map_mul' γ δ := by ext1 f; exact Subtype.ext (by simp [SlashAction.slash_mul])
lemma rho_apply (γ : SL(2, ℤ)) (v : PrincipalCongruenceFixedSpace κ N) : (rho κ N γ v).1 = v.1 ∣[κ.k] γ⁻¹ := rfl
lemma rho_fix {γ : SL(2, ℤ)} {v : PrincipalCongruenceFixedSpace κ N} : rho κ N γ v = v ↔ γ ∈ stab κ v.1 := by
  rw [← inv_mem_iff, Subtype.ext_iff]; rfl
lemma le_ker : Γ(N) ≤ (rho κ N).toHomUnits.ker := fun γ hγ =>
  Units.ext (LinearMap.ext fun v => (rho_fix κ N).2 (v.2.2 γ hγ))
instance [NeZero N] : Finite (rho κ N).toHomUnits.range :=
  have := Subgroup.finiteIndex_of_le (le_ker κ N)
  .of_equiv _ (QuotientGroup.quotientKerEquivRange _).toEquiv
lemma commute_upper_lower_of_dvd {a b : ℤ} (h : (N : ℤ) ∣ a * b) : Commute (rho κ N (U a)) (rho κ N (L b)) := by
  have : U a * L b * (L b * U a)⁻¹ ∈ Γ(N) := by
    rw [Gamma_mem', map_mul, map_inv, mul_inv_eq_one]
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
    push_cast at e
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, e, mul_comm (b : ZMod N)]
  have := le_ker κ N this
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul] at this
  exact congrArg Units.val this

lemma L_one {H : Subgroup SL(2, ℤ)} (hN : 0 < N) (h : L N ∈ H) (h' : ∀ q ∈ N.primeFactors, L (ordCompl[q] N : ℕ) ∈ H) : L 1 ∈ H := by
  have h1 : L (∑ q ∈ N.primeFactors, ordCompl[q] N : ℕ) ∈ H :=
    Finset.sum_induction _ (fun n : ℕ => L n ∈ H) (fun a b ha hb => by rw [Nat.cast_add, L_add]; exact mul_mem ha hb)
      (by simpa using mul_mem' L_add h 0) h'
  have h2 : N.Coprime (∑ q ∈ N.primeFactors, ordCompl[q] N) := Nat.coprime_of_dvd fun p pp hp hd => by
    rw [← Finset.add_sum_erase _ _ (Nat.mem_primeFactors.2 ⟨pp, hp, hN.ne'⟩), Nat.dvd_add_left] at hd
    · exact Nat.not_dvd_ordCompl pp hN.ne' hd
    · refine Finset.dvd_sum fun q hq => Nat.dvd_ordCompl_of_dvd_not_dvd hp ?_
      rw [Finset.mem_erase] at hq
      rw [Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq.2) pp]; exact hq.1
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h2
  rw [← e, L_add, mul_comm a, mul_comm b]
  exact mul_mem (mul_mem' L_add h a) (mul_mem' L_add h1 b)

variable {κ N}
lemma exp_sub {c c' : ℤ → ℂ} (h : Expands κ f c) (h' : Expands κ g c') : Expands κ (f - g) (c - c') := by
  obtain ⟨h0, ⟨C, h1⟩, h2⟩ := h
  obtain ⟨h0', ⟨C', h1'⟩, h2'⟩ := h'
  refine ⟨by simp [h0, h0'], ⟨C + C', fun n => (norm_sub_le _ _).trans (add_le_add (h1 n) (h1' n))⟩, fun z => ?_⟩
  simpa only [Pi.sub_apply, sub_mul, mul_sub] using (h2 z).sub (h2' z)
lemma exp_zero {c : ℤ → ℂ} (h : Expands κ f c) (hc : ∀ n, c n = 0) : f = 0 := by
  ext z
  have := h.2.2 z
  simp only [hc, zero_mul] at this
  exact (mul_eq_zero.1 (this.unique hasSum_zero)).resolve_left
    (zpow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 z.im_pos).ne'))

lemma fix_A {χ : DirichletCharacter ℂ N} (hN : 0 < N) (H : IsForm κ χ f) {γ : SL(2, ℤ)} (h1 : (γ 0 1 : ZMod N) = 0) (h2 : (γ 1 1 : ZMod N) = 1) :
    act κ f (dg 1 N) ∣[κ.k] γ = act κ f (dg 1 N) := by
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  have D := det' γ
  rw [act_slash κ f (by simpa using hN.ne') (δ := sl (γ 0 0) b (N * γ 1 0) (γ 1 1) (by rw [hb] at D; linear_combination D)),
    H.slash (by rw [Gamma0_mem]; simp)]
  · simp [h2]
  · rw [zq_sl_eq_matrix, ratCastSL_eq, hb]; simp [dg]; constructor <;> ring

lemma sieve (h4 : St_four κ) (hN : 0 < N) {c : ℤ → ℂ} (hc : Expands κ f c) (h : PrincipalCongruenceFixedSpace κ N) (hh : h.1 = act κ f (dg 1 N)) (l : List ℕ)
    (hl : ∀ p ∈ l, p ∣ N) : ∃ f' c', Expands κ f' c' ∧ (∀ n, (c n = 0 ∨ ∃ p ∈ l, (p : ℤ) ∣ n) → c' n = 0) ∧
      ((l.map fun p => 1 - rho κ N (U (N / p : ℕ))).prod h).1 = act κ f' (dg 1 N) := by
  induction l with
  | nil => exact ⟨f, c, hc, by simp, hh⟩
  | cons p l ih =>
    obtain ⟨f', c', a1, a2, a3⟩ := ih fun q hq => hl q (by simp [hq])
    obtain ⟨M, rfl⟩ := hl p (by simp)
    have hp : 0 < p := Nat.pos_of_mul_pos_right hN
    have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have hd : (dg 1 (p * M : ℕ)).det ≠ 0 := by rw [det_diagMatrix, one_mul]; exact_mod_cast hN.ne'
    refine ⟨_, _, exp_sub a1 ((h4.1 f' c' a1).2.1 (-1 / p)), fun n hn => ?_, ?_⟩
    · by_cases e : (p : ℤ) ∣ n
      · obtain ⟨m, rfl⟩ := e
        have : ((p * m : ℤ) : ℝ) * ((-1 / p : ℚ) : ℝ) = (-m : ℤ) := by
          have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
          push_cast; field_simp
        simp only [Pi.sub_apply, this]
        rw [ex, mul_comm (2 * π * I : ℂ), ofReal_intCast, exp_int_mul_two_pi_mul_I, one_mul, sub_self]
      · simp [a2 n (by simpa [e] using hn)]
    · have : (U M)⁻¹ = U (-M) := by rw [inv_eq_iff_mul_eq_one]; exact Subtype.ext (by simp [Matrix.one_fin_two])
      rw [List.map_cons, List.prod_cons, End.mul_apply, LinearMap.sub_apply, Submodule.coe_sub, rho_apply, End.one_apply, a3, act_sub,
        Nat.mul_div_cancel_left _ hp, this, ← act_ratCastSL_eq_slash, zq_U_eq_up, ← act_mul _ _ hd (by simp), ← act_mul _ _ (by simp) hd]
      congr 2
      simp [dg, up]; field_simp

lemma act_diagMatrix_mem_span_oldForms (hl : All St_level) {p M : ℕ} (pp : p.Prime) (hM : 0 < M) (hf : f ∈ V κ) (h1 : U M ∈ stab κ f) (h2 : L 1 ∈ stab κ f) :
    act κ f (dg (p * M : ℕ) 1) ∈ Submodule.span ℂ (oldForms κ (p * M)) := by
  have hd : (dg M 1).det ≠ 0 := by simpa using hM.ne'
  have hp : 0 < (dg p 1).det := by simpa using pp.pos
  have := (hl κ M 1 hM).1 _ (Space.act_mem κ hd hf)
    (by rw [← Int.cast_one, ← zq_U_eq_up, act_ratCastSL_eq_slash, Int.cast_one, act_slash κ f hd (δ := U M) (by simp [zq_U_eq_up, dg, up]), h1])
    (by rw [← Int.cast_natCast, ← ratCastSL_lowerUnipotent, act_ratCastSL_eq_slash, Int.cast_natCast, act_slash κ f hd (δ := L 1) (by simp [ratCastSL_lowerUnipotent, dg]), h2])
  rw [show dg (p * M : ℕ) 1 = dg M 1 * dg p 1 by simp [dg, mul_comm], act_mul κ f hd hp.ne']
  refine (Submodule.span_le (p := .comap (actLinearMap₅ κ hp) (.span ℂ (oldForms κ (p * M))))).2 ?_ this
  rintro g ⟨ψ, hg⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, actLinearMap_apply₂, act_dil κ g pp.pos]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨M, p, ψ, g, lt_mul_of_one_lt_left hM pp.one_lt, by rw [mul_comm], hg, rfl⟩)

end Main
open GeneralLinearForms.ClassicalNewforms.Main Level

theorem s_main (h4 : ∀ κ, St_four κ) (hd : ∀ κ, FormSpaceCharacterization₂ κ) (hl : All St_level) : All St_main := fun κ N χ hN f hf hc => by
  have : NeZero N := ⟨hN.ne'⟩
  have hV := (((hd κ N hN).1 χ f).1 hf).1
  have d1 : (dg 1 N).det ≠ 0 := by simpa using hN.ne'
  have d2 : 0 < (dg N 1).det := by simpa using hN
  obtain ⟨A, hA⟩ := (h4 κ).2
  let h : PrincipalCongruenceFixedSpace κ N := ⟨act κ f (dg 1 N), Space.act_mem κ d1 hV, fun γ hγ => fix_A hN hf (Gamma_mem.1 hγ).2.1 (Gamma_mem.1 hγ).2.2.2⟩
  obtain ⟨f', c', a1, a2, a3⟩ := sieve (h4 κ) hN (hA f hV hf.act_up_one).1 h rfl N.primeFactors.toList
    fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_toList.1 hp)
  rw [exp_zero a1 fun n => a2 n ?_, act_zero] at a3
  swap
  · by_cases e : IsCoprime n N
    · exact .inl (hc n e)
    · rw [Int.isCoprime_iff_nat_coprime, Nat.Prime.not_coprime_iff_dvd] at e
      obtain ⟨p, pp, e1, e2⟩ := e
      exact .inr ⟨p, Finset.mem_toList.2 (Nat.mem_primeFactors.2 ⟨pp, by simpa using e2, hN.ne'⟩), Int.natCast_dvd.2 e1⟩
  have := telescope (rho κ N).toHomUnits.range (x := fun p => (rho κ N).toHomUnits (U (N / p : ℕ)))
    (y := fun q => (rho κ N).toHomUnits (L (ordCompl[q] N : ℕ))) (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) N.primeFactors
    (fun p q => Commute.map (show _ = _ by rw [← U_add, ← U_add, add_comm]) (rho κ N))
    (fun p q => Commute.map (show _ = _ by rw [← L_add, ← L_add, add_comm]) (rho κ N)) (fun p hp q hq n => commute_upper_lower_of_dvd κ N ?_)
    ((Submodule.span ℂ (oldForms κ N)).comap ((actLinearMap₅ κ d2).comp (PrincipalCongruenceFixedSpace κ N).subtype)) (fun p hp v h1 h2 => ?_) _ (Finset.nodup_toList _)
    (fun p => Finset.mem_toList.1) h (fun q _ => (rho_fix κ N).2 (fix_A hN hf (by simp) (by simp))) (Subtype.ext a3)
  · refine ((hl κ N χ hN).2.2 f hf).2.2.2.1.1 ?_
    rwa [← act_scalar κ f (x := N) (by exact_mod_cast hN), show dg N N = dg 1 N * dg N 1 by simp [dg], act_mul κ f d1 d2.ne']
  · rw [Nat.mem_primeFactors] at hp hq
    have : p ∣ ordCompl[q] N := Nat.dvd_ordCompl_of_dvd_not_dvd hp.2.1 (by rw [Nat.prime_dvd_prime_iff_eq hq.1 hp.1]; exact n.symm)
    rw [← Nat.cast_mul, Int.natCast_dvd_natCast]
    exact (Nat.div_mul_cancel hp.2.1).symm.dvd.trans (mul_dvd_mul_left _ this)
  · have h3 := L_one N hN (H := stab κ v.1) (v.2.2 _ (by simp [Gamma_mem])) fun q hq => (rho_fix κ N).1 (h2 q hq)
    have h1 := (rho_fix κ N).1 h1
    rw [Nat.mem_primeFactors] at hp
    have := act_diagMatrix_mem_span_oldForms hl hp.1 (Nat.div_pos (Nat.le_of_dvd hN hp.2.1) hp.1.pos) v.2.1 h1 h3
    rwa [Nat.mul_div_cancel' hp.2.1] at this
end GeneralLinearForms.ClassicalNewforms
