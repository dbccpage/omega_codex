import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniformLevel
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.NewtonLifting
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]

def GenB.Val {D : Setting p} (A : D.Cls) (𝔟 J : Ideal R) (S : A.Level) {I₁ : Ideal R} {ρ : D.K.G → Mat n R}
    (hρ : IsAdm I₁ 𝔟 J ρ) (k : ℕ) (gen : Fin k → D.K.G) (N : ℕ) (g : D.K.G) (Λ : Mat n R →ₗ[R] (Fin k → Mat n R)) :
    Prop :=
  (∀ x, red (lvl J N) x ∈ slB n 𝔟 (lvl J N) → ∀ c, red (lvl J N) (Λ x c) ∈ slB n 𝔟 (lvl J N)) ∧
  ∀ (a : ℕ) (ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))),
    Dual.IsDual (adB hρ N) ρ' AddMonoidHom.eval → ∀ y ∈ Dual.Z1S ρ' S.1.set,
    ∀ x (hx : red (lvl J N) x ∈ slB n 𝔟 (lvl J N)) (hc : ∀ c, red (lvl J N) (Λ x c) ∈ slB n 𝔟 (lvl J N)),
      y g ⟨red (lvl J N) x, hx⟩ = ∑ c, y (gen c) ⟨red (lvl J N) (Λ x c), hc c⟩

theorem GenB.red_add (I : Ideal R) (x y : Mat n R) : red I (x + y) = red I x + red I y := by
  ext i k; simp [red]

theorem GenB.red_neg (I : Ideal R) (x : Mat n R) : red I (-x) = -red I x := by
  ext i k; simp [red]

theorem GenB.red_zero (I : Ideal R) : red I (0 : Mat n R) = 0 := by
  ext i k; simp [red]

theorem GenB.red_zsmul (I : Ideal R) (z : ℤ) (x : Mat n R) : red I (z • x) = z • red I x := by
  ext i k; simp only [red, Matrix.map_apply, Matrix.smul_apply, map_zsmul]

omit [Fact p.Prime] in
theorem GenB.pow_smul_eq_zero [IsLocalRing R] (hp : ¬ IsUnit (p : R)) (𝔟 J : Ideal R) (M : ℕ)
    (m : slB n 𝔟 (lvl J M)) : p ^ M • m = 0 := by
  have hj : (p : R) ∈ Ring.jacobson R := by
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]; exact hp
  have hM : ((p : R)) ^ M ∈ lvl J M := Ideal.mem_sup_right (Ideal.pow_mem_pow hj M)
  apply Subtype.ext
  ext i k
  show (p ^ M • (m : Mat n (R ⧸ lvl J M))) i k = (0 : R ⧸ lvl J M)
  rw [Matrix.smul_apply, nsmul_eq_mul]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((m : Mat n (R ⧸ lvl J M)) i k)
  rw [← hr, show ((p ^ M : ℕ) : R ⧸ lvl J M) = Ideal.Quotient.mk (lvl J M) ((p : R) ^ M) by simp, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ hM

theorem GenB.pmul_eq {a M N : ℕ} (hMN : M ≤ N) (x : ℤ_[p]) (v : ZMod (p ^ a)) (hv : p ^ M • v = 0) :
    pmul x v = (((PadicInt.toZModPow N x).val : ℕ) : ℤ) • v := by
  have hne : ({k | ∀ b : ZMod (p ^ a), p ^ k • b = 0} : Set ℕ).Nonempty :=
    ⟨a, fun b => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  have he : p ^ sInf {k | ∀ b : ZMod (p ^ a), p ^ k • b = 0} • v = 0 := Nat.sInf_mem hne v
  set e := sInf {k | ∀ b : ZMod (p ^ a), p ^ k • b = 0} with he_def
  have hpm : pmul x v = (PadicInt.toZModPow e x).val • v := rfl
  rw [hpm]
  have hd : p ^ (min e M) • v = 0 := by
    rcases min_choice e M with h | h <;> rw [h] <;> assumption
  have h1 : ((((PadicInt.toZModPow e x).val : ℕ) : ℤ) : ZMod (p ^ min e M)) =
      ((((PadicInt.toZModPow N x).val : ℕ) : ℤ) : ZMod (p ^ min e M)) := by
    have b1 := congrArg (fun f => f x) (PadicInt.zmod_cast_comp_toZModPow (p := p) (min e M) e (min_le_left _ _))
    have b2 := congrArg (fun f => f x)
      (PadicInt.zmod_cast_comp_toZModPow (p := p) (min e M) N ((min_le_right _ _).trans hMN))
    simp only [RingHom.comp_apply, ZMod.castHom_apply] at b1 b2
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_val, ZMod.natCast_val, b1, b2]
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  rw [← natCast_zsmul, ← sub_eq_zero, ← sub_smul, ← neg_sub, neg_smul, neg_eq_zero, ht, mul_comm, mul_smul,
    natCast_zsmul, hd, smul_zero]

def GenB.tw {D : Setting p} (N : ℕ) (ρ : D.K.G → Mat n R) (u : D.K.G) : Mat n R →ₗ[R] Mat n R where
  toFun x := (((PadicInt.toZModPow N ((eps p (u : 𝔾 p) : ℤ_[p]))).val : ℕ) : ℤ) • (ρ u⁻¹ * x * ρ u)
  map_add' x y := by simp only [mul_add, add_mul, smul_add]
  map_smul' c x := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
    exact smul_comm _ _ _

section
variable {D : Setting p} {I₁ 𝔟 J : Ideal R} {ρ : D.K.G → Mat n R}

theorem GenB.tw_red (hρ : IsAdm I₁ 𝔟 J ρ) (N M : ℕ) (u : D.K.G) (x : Mat n R) (hx : red (lvl J M) x ∈ slB n 𝔟 (lvl J M)) :
    red (lvl J M) (GenB.tw N ρ u x) =
      ((((PadicInt.toZModPow N ((eps p (u : 𝔾 p) : ℤ_[p]))).val : ℕ) : ℤ) •
        adB hρ M u⁻¹ ⟨red (lvl J M) x, hx⟩ : slB n 𝔟 (lvl J M)) := by
  rw [Submodule.coe_smul_of_tower, adjointAction_apply₂, inv_inv, ← red_mul, ← red_mul]
  exact GenB.red_zsmul _ _ _

theorem GenB.tw_mem (hρ : IsAdm I₁ 𝔟 J ρ) (N M : ℕ) (u : D.K.G) (x : Mat n R)
    (hx : red (lvl J M) x ∈ slB n 𝔟 (lvl J M)) : red (lvl J M) (GenB.tw N ρ u x) ∈ slB n 𝔟 (lvl J M) := by
  rw [GenB.tw_red hρ N M u x hx]; exact Submodule.coe_mem _

theorem GenB.dual_apply (hρ : IsAdm I₁ 𝔟 J ρ) (M a : ℕ) (ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J M) →+ ZMod (p ^ a)))
    (hD : Dual.IsDual (adB hρ M) ρ' AddMonoidHom.eval) (u : D.K.G) (f : slB n 𝔟 (lvl J M) →+ ZMod (p ^ a))
    (m : slB n 𝔟 (lvl J M)) : ρ' u f m = pmul ((eps p (u : 𝔾 p) : ℤ_[p])) (f (adB hρ M u⁻¹ m)) := by
  have h := hD.equiv u (adB hρ M u⁻¹ m) f
  rw [AddMonoidHom.eval_apply_apply, AddMonoidHom.eval_apply_apply] at h
  have hm : adB hρ M u (adB hρ M u⁻¹ m) = m := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rwa [hm] at h

theorem GenB.dual_tw [IsLocalRing R] (hp : ¬ IsUnit (p : R)) (hρ : IsAdm I₁ 𝔟 J ρ) {M N : ℕ} (hMN : M ≤ N) (a : ℕ)
    (ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J M) →+ ZMod (p ^ a)))
    (hD : Dual.IsDual (adB hρ M) ρ' AddMonoidHom.eval) (u : D.K.G) (f : slB n 𝔟 (lvl J M) →+ ZMod (p ^ a))
    (x : Mat n R) (hx : red (lvl J M) x ∈ slB n 𝔟 (lvl J M)) (h2 : red (lvl J M) (GenB.tw N ρ u x) ∈ slB n 𝔟 (lvl J M)) :
    ρ' u f ⟨red (lvl J M) x, hx⟩ = f ⟨red (lvl J M) (GenB.tw N ρ u x), h2⟩ := by
  rw [GenB.dual_apply hρ M a ρ' hD u f, GenB.pmul_eq hMN _ _ (by
      rw [← map_nsmul, GenB.pow_smul_eq_zero hp 𝔟 J M, map_zero]), ← map_zsmul]
  congr 1
  exact Subtype.ext (GenB.tw_red hρ N M u x hx).symm

theorem GenB.cocycle {M a : ℕ} {ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J M) →+ ZMod (p ^ a))} {T : Set (Place p)}
    {y : D.K.G → (slB n 𝔟 (lvl J M) →+ ZMod (p ^ a))} (hy : y ∈ Dual.Z1S ρ' T) (g h : D.K.G) :
    y (g * h) = y g + ρ' g (y h) :=
  hy.1.2 g h trivial trivial

theorem GenB.cocycle_one {M a : ℕ} {ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J M) →+ ZMod (p ^ a))}
    {T : Set (Place p)} {y : D.K.G → (slB n 𝔟 (lvl J M) →+ ZMod (p ^ a))} (hy : y ∈ Dual.Z1S ρ' T) : y 1 = 0 := by
  have h := GenB.cocycle hy 1 1
  rw [mul_one, map_one, Module.End.one_apply] at h
  simpa using h

theorem GenB.cocycle_inv {M a : ℕ} {ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J M) →+ ZMod (p ^ a))}
    {T : Set (Place p)} {y : D.K.G → (slB n 𝔟 (lvl J M) →+ ZMod (p ^ a))} (hy : y ∈ Dual.Z1S ρ' T) (g : D.K.G) :
    y g⁻¹ = -ρ' g⁻¹ (y g) := by
  have h := GenB.cocycle hy g⁻¹ g
  rw [inv_mul_cancel, GenB.cocycle_one hy] at h
  exact eq_neg_of_add_eq_zero_left h.symm
end

theorem GenB.fox_expansion {D : Setting p} (A : D.Cls) [IsLocalRing R] (hp : ¬ IsUnit (p : R)) {I₁ 𝔟 J : Ideal R}
    (S : A.Level) {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) (k : ℕ) (gen : Fin k → D.K.G) (N : ℕ) :
    ∀ w ∈ Subgroup.closure (Set.range gen), ∃ Λ : Mat n R →ₗ[R] (Fin k → Mat n R),
      ∀ M ≤ N, GenB.Val A 𝔟 J S hρ k gen M w Λ := by
  intro w hw
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨c, rfl⟩ := hw
    refine ⟨LinearMap.single R (fun _ : Fin k => Mat n R) c, fun M _ => ⟨fun x hx c' => ?_, ?_⟩⟩
    · by_cases h : c' = c
      · subst h; simpa using hx
      · simp only [LinearMap.coe_single, Pi.single_apply, h, if_false, GenB.red_zero]; exact Submodule.zero_mem _
    · intro a ρ' hD y hy x hx hc
      rw [Fintype.sum_eq_single c]
      · congr 2; simp
      · intro c' h'
        have h0 : (⟨red (lvl J M) ((LinearMap.single R (fun _ : Fin k => Mat n R) c) x c'), hc c'⟩ :
            slB n 𝔟 (lvl J M)) = 0 := Subtype.ext (by simp [h', GenB.red_zero])
        rw [h0, map_zero]
  | one =>
    refine ⟨0, fun M _ => ⟨fun x _ c => ?_, ?_⟩⟩
    · simp only [LinearMap.zero_apply, Pi.zero_apply, GenB.red_zero]; exact Submodule.zero_mem _
    · intro a ρ' hD y hy x hx hc
      rw [GenB.cocycle_one hy]
      refine (Finset.sum_eq_zero fun c _ => ?_).symm
      have h0 : (⟨red (lvl J M) ((0 : Mat n R →ₗ[R] (Fin k → Mat n R)) x c), hc c⟩ : slB n 𝔟 (lvl J M)) = 0 :=
        Subtype.ext (by simp [GenB.red_zero])
      rw [h0, map_zero]
  | mul g h _ _ ihg ihh =>
    obtain ⟨Λg, hg⟩ := ihg
    obtain ⟨Λh, hh⟩ := ihh
    refine ⟨Λg + Λh ∘ₗ GenB.tw N ρ g, fun M hM => ⟨fun x hx c => ?_, ?_⟩⟩
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, GenB.red_add]
      exact add_mem ((hg M hM).1 x hx c) ((hh M hM).1 _ (GenB.tw_mem hρ N M g x hx) c)
    · intro a ρ' hD y hy x hx hc
      have hx2 := GenB.tw_mem hρ N M g x hx
      rw [GenB.cocycle hy, AddMonoidHom.add_apply, GenB.dual_tw hp hρ hM a ρ' hD g (y h) x hx hx2,
        (hg M hM).2 a ρ' hD y hy x hx ((hg M hM).1 x hx),
        (hh M hM).2 a ρ' hD y hy _ hx2 ((hh M hM).1 _ hx2), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← map_add]
      congr 1
  | inv g _ ihg =>
    obtain ⟨Λg, hg⟩ := ihg
    refine ⟨-(Λg ∘ₗ GenB.tw N ρ g⁻¹), fun M hM => ⟨fun x hx c => ?_, ?_⟩⟩
    · simp only [LinearMap.neg_apply, LinearMap.comp_apply, Pi.neg_apply, GenB.red_neg]
      exact neg_mem ((hg M hM).1 _ (GenB.tw_mem hρ N M g⁻¹ x hx) c)
    · intro a ρ' hD y hy x hx hc
      have hx2 := GenB.tw_mem hρ N M g⁻¹ x hx
      rw [GenB.cocycle_inv hy, AddMonoidHom.neg_apply, GenB.dual_tw hp hρ hM a ρ' hD g⁻¹ (y g) x hx hx2,
        (hg M hM).2 a ρ' hD y hy _ hx2 ((hg M hM).1 _ hx2), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← map_neg]
      congr 1

end ArtinAllFieldsProofs.UniformLevel
