import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.SimpleZeros.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.SelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.MatrixLemmas
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.SimpleZeros.ConstituentLinearAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.CharacterZeros
open ArtinSoluble ArtinAllFields ArtinAllFields.EF.BlockStep₂ Iwasawa IsLocalRing MatRep Lines Matrix Polynomial Module

section LinAlg
variable {p : ℕ} [Fact p.Prime] {R ν : Type} [CommRing R] [CharP R p] [Fintype ν] [DecidableEq ν]

theorem algebraMap_sub_pow (M : Matrix ν ν R) (c : R) (k : ℕ) :
    (algebraMap R (Matrix ν ν R) c - M) ^ p ^ k = algebraMap R (Matrix ν ν R) (c ^ p ^ k) - M ^ p ^ k := by
  have := congrArg (Polynomial.aeval M) (sub_pow_char_pow (Polynomial.C c) Polynomial.X k (p := p))
  simpa [Polynomial.aeval_C, Polynomial.aeval_X, map_pow, map_sub] using this

theorem eval_charpoly_pow (M : Matrix ν ν R) (c : R) (k : ℕ) :
    (M ^ p ^ k).charpoly.eval (c ^ p ^ k) = M.charpoly.eval c ^ p ^ k := by
  rw [eval_charpoly, eval_charpoly, ← det_pow]
  congr 1
  exact (algebraMap_sub_pow M c k).symm

variable {κ : Type} [Field κ] [CharP κ p]

theorem isLineMat_pow {N : Matrix ν ν κ} {ℓ : ν → κ} (h : IsLineMat 1 N ℓ 0 0) (k : ℕ) :
    IsLineMat 1 (N ^ p ^ k) ℓ 0 0 := by
  have hφ : ℓ ᵥ* N = ℓ := by simpa using h.vecMul_φ
  have hφm : ∀ m : ℕ, ℓ ᵥ* N ^ m = ℓ := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← vecMul_vecMul, ih, hφ]
  obtain ⟨e, he, hu⟩ := h.exists_unit
  simp only [add_zero, one_smul] at hu
  set B : Matrix ν ν κ := 1 - N with hB
  have hℓB : ∀ u, ℓ ⬝ᵥ (B *ᵥ u) = 0 := fun u => by
    rw [dotProduct_mulVec, hB, vecMul_sub, vecMul_one, hφ, sub_self, zero_dotProduct]
  have inj : ∀ u, ℓ ⬝ᵥ u = 0 → B *ᵥ u = 0 → u = 0 := fun u h1 h2 => by
    have : (N - 1 + vecMulVec e ℓ) *ᵥ u = 0 := by
      rw [add_mulVec, sub_mulVec, vecMulVec_mulVec, h1]
      have : N *ᵥ u - 1 *ᵥ u = -(B *ᵥ u) := by rw [hB, sub_mulVec, neg_sub]
      rw [this, h2]; simp
    exact (Matrix.mulVec_injective_iff_isUnit.2 hu) (this.trans (mulVec_zero _).symm)
  have injm : ∀ m : ℕ, ∀ u, ℓ ⬝ᵥ u = 0 → (B ^ m) *ᵥ u = 0 → u = 0 := fun m => by
    induction m with
    | zero => intro u _ h2; simpa using h2
    | succ m ih =>
      intro u h1 h2
      rw [pow_succ, ← mulVec_mulVec] at h2
      exact inj u h1 (ih _ (hℓB u) h2)
  refine ⟨by simp, by simpa using hφm (p ^ k), e, he, ?_⟩
  simp only [add_zero, one_smul]
  refine (Matrix.mulVec_injective_iff_isUnit).1 fun u v huv => ?_
  rw [← sub_eq_zero] at huv ⊢
  set w := u - v
  have hw : (N ^ p ^ k - 1 + vecMulVec e ℓ) *ᵥ w = 0 := by rw [mulVec_sub, huv]
  have h1 : ℓ ⬝ᵥ w = 0 := by
    have := congrArg (ℓ ⬝ᵥ ·) hw
    simp only [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, dotProduct_mulVec, hφm, vecMulVec_mulVec,
      one_mulVec, dotProduct_zero] at this
    simpa [dotProduct_smul, he] using this
  refine injm (p ^ k) w h1 ?_
  have e1 : B ^ p ^ k = 1 - N ^ p ^ k := by
    rw [hB, ← map_one (algebraMap κ (Matrix ν ν κ)), algebraMap_sub_pow, one_pow]
  rw [e1]
  have : (N ^ p ^ k - 1 + vecMulVec e ℓ) *ᵥ w = -((1 - N ^ p ^ k) *ᵥ w) := by
    rw [add_mulVec, vecMulVec_mulVec, h1, sub_mulVec, sub_mulVec, neg_sub]; simp
  rw [this, neg_eq_zero] at hw
  exact hw

theorem exists_isLineMat (B : Matrix ν ν κ) (sep : B.charpoly.Separable) {α : κ} (hα : B.charpoly.IsRoot α) (h0 : α ≠ 0)
    (k : ℕ) : ∃ ℓ : ν → κ, IsLineMat 1 ((α ^ p ^ k)⁻¹ • B ^ p ^ k) ℓ 0 0 := by
  obtain ⟨ℓ, hℓ⟩ := R.Nine.exists_line sep hα (mul_inv_cancel₀ h0)
  refine ⟨ℓ, ?_⟩
  have := isLineMat_pow (p := p) hℓ k
  rwa [_root_.smul_pow, inv_pow] at this

end LinAlg

variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CA.IsCNL O] [PComplete p O] {ρ : MatRep F.G (Fin n) O} {χ : F.G →* Oˣ} {g : F.G}

theorem isFrob_unique {K : LimitField p} {w : Place p} {φ φ' : 𝔾 p} (h : w.IsFrob K φ) (h' : w.IsFrob K φ') :
    φ⁻¹ * φ' ∈ w.I := by
  simpa using (Place.Aux.of_le h h' le_rfl (mul_one _).symm).1

theorem not_isUnit_sub_one (pair : IsPair S ρ χ) {h : F.G} {α : O} (hα : (ρ h).charpoly.IsRoot α) : ¬ IsUnit (α - 1) := by
  intro hu
  have hN := pair.unip h
  have e0 : ((ρ h).map (residue O)).charpoly.eval (residue O α) = 0 := by
    rw [charpoly_map, eval_map, eval₂_at_apply, hα.eq_zero, map_zero]
  have hsc : scalar (Fin n) (residue O α) - (ρ h).map (residue O) =
      scalar (Fin n) (residue O α - 1) - (ρ h - 1).map (residue O) := by
    rw [show (ρ h - 1).map (residue O) = (ρ h).map (residue O) - 1 from by
      rw [Matrix.map_sub _ (map_sub (residue O)), Matrix.map_one _ (map_zero _) (map_one _)], map_sub, map_one,
      sub_sub_sub_cancel_right]
  rw [eval_charpoly, hsc, ← eval_charpoly] at e0
  have hcp : ((ρ h - 1).map (residue O)).charpoly = X ^ Fintype.card (Fin n) :=
    sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hN).eq_zero
  rw [hcp, eval_pow, eval_X] at e0
  have : residue O α - 1 ≠ 0 := by
    rw [← map_one (residue O), ← map_sub]; exact (hu.map (residue O)).ne_zero
  exact this (pow_eq_zero_iff'.1 e0).1

theorem exists_not_mem_pow {x : O} (hx : x ≠ 0) : ∃ N : ℕ, x ∉ maximalIdeal O ^ N := by
  by_contra hne
  push_neg at hne
  have h := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal O) (maximalIdeal.isMaximal O).ne_top
  have : x ∈ ⨅ i, maximalIdeal O ^ i := Submodule.mem_iInf _ |>.2 hne
  rw [h, Ideal.mem_bot] at this
  exact hx this

theorem one_of_pow_eq_one (hp2 : p ≠ 2) {u : ℤ_[p]} (hu1 : u - 1 ∈ Ideal.span {(p : ℤ_[p])}) {m : ℕ} (hm0 : 0 < m)
    (hum : u ^ m = 1) : u = 1 := by
  have hp := (Fact.out : p.Prime)
  set J : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p])} with hJ
  have powJ : ∀ v : ℤ_[p], v - 1 ∈ J → ∀ i : ℕ, v ^ i - 1 ∈ J := fun v hv i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have : v ^ (i + 1) - 1 = v * (v ^ i - 1) + (v - 1) := by ring
      rw [this]; exact add_mem (J.mul_mem_left _ ih) hv
  have natJ : ∀ k : ℕ, (k : ℤ_[p]) ∈ J → p ∣ k := fun k hk => by
    have : PadicInt.toZMod (k : ℤ_[p]) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]; exact hk
    rw [map_natCast] at this
    exact (CharP.cast_eq_zero_iff (ZMod p) p k).1 this
  have A : ∀ v : ℤ_[p], v - 1 ∈ J → ∀ k : ℕ, ¬ p ∣ k → v ^ k = 1 → v = 1 := by
    intro v hv k hk hvk
    have hs : (∑ i ∈ Finset.range k, v ^ i) - k ∈ J := by
      have e : (∑ i ∈ Finset.range k, v ^ i) - k = ∑ i ∈ Finset.range k, (v ^ i - 1) := by
        simp [Finset.sum_sub_distrib]
      rw [e]; exact J.sum_mem fun i _ => powJ v hv i
    have hne : (∑ i ∈ Finset.range k, v ^ i) ≠ 0 := fun h0 => hk (natJ k (by
      rw [h0, zero_sub] at hs; simpa using J.neg_mem hs))
    have := geom_sum_mul v k
    rw [hvk, sub_self] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hne)
  have B : ∀ v : ℤ_[p], v - 1 ∈ J → v ^ p = 1 → v = 1 := by
    intro v hv hvp
    by_contra hv1
    set y := v - 1 with hy
    have h2 : ∀ i : ℕ, v ^ i - 1 - i * y ∈ J ^ 2 := by
      intro i; induction i with
      | zero => simp
      | succ i ih =>
        have : v ^ (i + 1) - 1 - ((i + 1 : ℕ) : ℤ_[p]) * y = v * (v ^ i - 1 - i * y) + i * (y * y) := by
          rw [hy]; push_cast; ring
        rw [this]; refine add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_left _ _ ?_)
        rw [pow_two]; exact Ideal.mul_mem_mul hv hv
    have hsum : (∑ i ∈ Finset.range p, i) = p * ((p - 1) / 2) := by
      obtain ⟨c, hc⟩ := (hp.even_sub_one hp2).two_dvd
      have := Finset.sum_range_id_mul_two p
      rw [hc] at this ⊢
      rw [Nat.mul_div_cancel_left c (by norm_num)]
      exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2) (by rw [this]; ring)
    have hΦ : (∑ i ∈ Finset.range p, v ^ i) - p ∈ J ^ 2 := by
      have e : (∑ i ∈ Finset.range p, v ^ i) - p =
          ∑ i ∈ Finset.range p, (v ^ i - 1 - i * y) + y * ((∑ i ∈ Finset.range p, i : ℕ) : ℤ_[p]) := by
        rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        simp only [mul_comm y, sub_add_cancel]
        simp [Finset.sum_sub_distrib]
      rw [e, hsum]
      refine add_mem (Ideal.sum_mem _ fun i _ => h2 i) ?_
      rw [pow_two, Nat.cast_mul, ← mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hv (Ideal.mem_span_singleton_self _))
    have := geom_sum_mul v p
    rw [hvp, sub_self] at this
    have hΦ0 : (∑ i ∈ Finset.range p, v ^ i) = 0 :=
      (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hv1)
    rw [hΦ0, zero_sub, hJ, Ideal.span_singleton_pow, Ideal.neg_mem_iff, Ideal.mem_span_singleton] at hΦ
    obtain ⟨c, hc⟩ := hΦ
    have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
    have : (p : ℤ_[p]) * (1 - p * c) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, ← pow_two, ← hc, sub_self]
    have h1 := (mul_eq_zero.1 this).resolve_left hp0
    have hu : IsUnit (p : ℤ_[p]) := isUnit_iff_exists_inv.2 ⟨c, by rw [← sub_eq_zero.1 h1]⟩
    exact ((IsLocalRing.mem_maximalIdeal _).1 (by rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _)) hu
  obtain ⟨a, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0.ne' p hp.ne_one
  have hpa : (u ^ p ^ a) ^ m' = 1 := by rw [← pow_mul]; exact hum
  have h1 := A _ (powJ u hu1 _) m' hm' hpa
  clear hpa hum hm0
  induction a generalizing u with
  | zero => simpa using h1
  | succ a ih =>
    have := ih (powJ u hu1 p) (by rw [← pow_mul, ← pow_succ']; exact h1)
    exact B u hu1 this

set_option maxHeartbeats 400000 in
theorem cyclotomicCharacter_eq_one_of_toLevelGroup_eq_one {τ : F.G} (h : toG S τ = 1) : eps p (τ : 𝔾 p) = 1 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨m, hm0, hm⟩ := isOfFinOrder_iff_pow_eq_one.1 (toG_eq_one_iff.1 h)
  have hker : τ ^ m ∈ clKer F.G S.set := by
    rw [← map_pow] at hm
    exact (QuotientGroup.eq_one_iff (N := clKer F.G S.set) _).1 hm
  let P₁ : Subgroup ℤ_[p]ˣ :=
    { carrier := {u | (p : ℤ_[p]) ∣ (u : ℤ_[p]) - 1}
      mul_mem' := fun {a b} ha hb => by
        have : ((a * b : ℤ_[p]ˣ) : ℤ_[p]) - 1 = (a : ℤ_[p]) * ((b : ℤ_[p]) - 1) + ((a : ℤ_[p]) - 1) := by
          push_cast; ring
        rw [Set.mem_ofPred_eq, this]; exact dvd_add (dvd_mul_of_dvd_right hb _) ha
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        have : ((a⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - 1 = -((a⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((a : ℤ_[p]) - 1) := by
          rw [neg_mul, mul_sub, Units.inv_mul, mul_one]; ring
        rw [Set.mem_ofPred_eq, this]; exact dvd_mul_of_dvd_right ha _ }
  let f : F.G →ₜ* P₁ := ⟨((eps p).toMonoidHom.comp F.G.subtype).codRestrict P₁ (fun g => F.mu g g.2),
    ((eps p).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hfx : ∀ x : F.G, ((f x : P₁) : ℤ_[p]ˣ) = eps p (x : 𝔾 p) := fun x => rfl
  have step : ∀ n : ℕ, (eps p ((τ ^ m : F.G) : 𝔾 p) : ℤ_[p]) - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
    intro n
    let U : OpenSubgroup P₁ :=
      { carrier := {x | ((x : ℤ_[p]ˣ) : ℤ_[p]) - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ n}}
        mul_mem' := fun {a b} ha hb => by
          have : (((a * b : P₁) : ℤ_[p]ˣ) : ℤ_[p]) - 1 =
              ((a : ℤ_[p]ˣ) : ℤ_[p]) * (((b : ℤ_[p]ˣ) : ℤ_[p]) - 1) + (((a : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
            push_cast; ring
          rw [Set.mem_ofPred_eq, this]; exact add_mem (Ideal.mul_mem_left _ _ hb) ha
        one_mem' := by simp
        inv_mem' := fun {a} ha => by
          have : (((a⁻¹ : P₁) : ℤ_[p]ˣ) : ℤ_[p]) - 1 =
              -(((a⁻¹ : P₁) : ℤ_[p]ˣ) : ℤ_[p]) * (((a : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
            rw [neg_mul, mul_sub]
            simp
          rw [Set.mem_ofPred_eq, this]; exact Ideal.mul_mem_left _ _ ha
        isOpen' := by
          have : {x : P₁ | ((x : ℤ_[p]ˣ) : ℤ_[p]) - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ n}} =
              (fun x : P₁ => ((x : ℤ_[p]ˣ) : ℤ_[p])) ⁻¹' Metric.closedBall 1 ((p : ℝ) ^ (-(n : ℤ))) := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
            exact (PadicInt.norm_le_pow_iff_mem_span_pow _ n).symm
          rw [this]
          exact (IsUltrametricDist.isOpen_closedBall _ (zpow_pos (by exact_mod_cast hp.pos : (0:ℝ) < p) _).ne').preimage
            (Units.continuous_val.comp continuous_subtype_val) }
    have memU : ∀ x : P₁, x ∈ U ↔ ((x : ℤ_[p]ˣ) : ℤ_[p]) - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ n} := fun x => Iff.rfl
    have hU : ∃ k : ℕ, ∀ b : P₁, b ^ p ^ k ∈ U := ⟨n, fun b => by
      have hb : ((b : ℤ_[p]ˣ) : ℤ_[p]) - 1 ∈ Ideal.span {(p : ℤ_[p])} := Ideal.mem_span_singleton.2 b.2
      have := Iwasawa.pow_pow_sub_one_mem (Ideal.mem_span_singleton_self _) hb n
      rw [Ideal.span_singleton_pow] at this
      rw [memU]
      simpa using this⟩
    have hf : ∀ w ∉ S.set, ∀ x : F.G, (x : 𝔾 p) ∈ w.I → f x ∈ U := fun w hw x hx => by
      have : eps p (x : 𝔾 p) = 1 := Place.eps_eq_one_of_mem_I (fun h => hw (S.isLevel.pPlaces_subset h)) hx
      rw [memU, hfx, this]
      simp
    have := (memU _).1 (clKer_le_comap_open f U hU hf hker)
    rwa [hfx] at this
  set u : ℤ_[p] := (eps p (τ : 𝔾 p) : ℤ_[p]) with hu
  have hum : u ^ m = 1 := by
    have h0 := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal ℤ_[p])
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top
    have : u ^ m - 1 ∈ ⨅ n, IsLocalRing.maximalIdeal ℤ_[p] ^ n := Submodule.mem_iInf _ |>.2 fun n => by
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]
      simpa [hu] using step n
    rw [h0, Ideal.mem_bot, sub_eq_zero] at this
    exact this
  have hu1 : u - 1 ∈ Ideal.span {(p : ℤ_[p])} := Ideal.mem_span_singleton.2 (F.mu τ τ.2)
  exact Units.ext (by simpa [hu] using one_of_pow_eq_one F.odd hu1 hm0 hum)


section Constituent

theorem isCont_zero' {A T' X : Type} [CommRing A] [TopologicalSpace T'] [AddCommGroup X] [Module A X] :
    IsCont A fun _ : T' => (0 : X) :=
  ⟨⊥, Submodule.fg_bot, fun _ => Submodule.zero_mem _, fun _ _ => Filter.Eventually.of_forall fun _ => by simp⟩

theorem cont_of_lin {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {σ : MatRep F.G ι O}
    (hc : σ.Cont O) (L : Matrix ι ι O →ₗ[O] Matrix ι' ι' O) {σ' : MatRep F.G ι' O} (e : ∀ h, σ' h = L (σ h)) :
    σ'.Cont O := by
  have h1 : IsCont O fun h : F.G => σ h := IsCont.pi fun i => IsCont.pi fun j => hc i j
  have h2 : IsCont O fun h : F.G => L (σ h) := h1.map L
  intro i j
  exact ((h2.apply i).apply j).congr fun h => by rw [e]

def matRepDirectSum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (σa : MatRep F.G ι O)
    (σb : MatRep F.G κ O) : MatRep F.G (ι ⊕ κ) O where
  toFun h := Matrix.fromBlocks (σa h) 0 0 (σb h)
  map_one' := by simp [Matrix.fromBlocks_one]
  map_mul' h h' := by simp [Matrix.fromBlocks_multiply]

theorem charpoly_directSum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (σa : MatRep F.G ι O)
    (σb : MatRep F.G κ O) (h : F.G) : (matRepDirectSum σa σb h).charpoly = (σa h).charpoly * (σb h).charpoly :=
  charpoly_fromBlocks_zero₂₁ _ _ _

theorem isRep_directSum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {σa : MatRep F.G ι O}
    {σb : MatRep F.G κ O} {X : Set (Place p)} (ha : σa.IsRep O X) (hb : σb.IsRep O X) : (matRepDirectSum σa σb).IsRep O X := by
  refine ⟨ha.p_mem, fun i j => ?_, fun g hg => ?_⟩
  · rcases i with i | i <;> rcases j with j | j
    · exact (ha.cont i j).congr fun h => by simp [matRepDirectSum]
    · exact isCont_zero'.congr fun h => by simp [matRepDirectSum]
    · exact isCont_zero'.congr fun h => by simp [matRepDirectSum]
    · exact (hb.cont i j).congr fun h => by simp [matRepDirectSum]
  · show Matrix.fromBlocks (σa g) 0 0 (σb g) = 1
    rw [ha.unr g hg, hb.unr g hg, Matrix.fromBlocks_one]

theorem charpoly_units_smul {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (c : Rˣ) (N : Matrix ι ι R) :
    ((c : R) • N).charpoly = C ((c : R) ^ Fintype.card ι) * N.charpoly.comp (C ((c⁻¹ : Rˣ) : R) * X) := by
  have hm : charmatrix ((c : R) • N) =
      (C (c : R)) • (compRingHom (C ((c⁻¹ : Rˣ) : R) * X)).mapMatrix (charmatrix N) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hc : C (c : R) * C ((c⁻¹ : Rˣ) : R) = 1 := by rw [← C_mul, Units.mul_inv, C_1]
      simp only [charmatrix_apply_eq, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
        coe_compRingHom_apply, sub_comp, X_comp, C_comp, C_mul]
      rw [mul_sub, ← mul_assoc, hc, one_mul]
    · simp only [charmatrix_apply_ne _ _ _ hij, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
        Matrix.map_apply, coe_compRingHom_apply, neg_comp, C_comp, C_mul, mul_neg]
  rw [Matrix.charpoly, hm, det_smul, ← RingHom.map_det, C_pow]
  rfl

theorem twistBy_eq {ι : Type} [Fintype ι] [DecidableEq ι] (σ : MatRep F.G ι O) (T' : F.Lev) (h : F.G) :
    σ.twistBy (toG T') h = (of O (toG T' h) : Iwasawa O (ClassGroupModTorsion T')) • (σ h).map (algebraMap O (Iwasawa O (ClassGroupModTorsion T'))) := by
  ext i j; simp [MatRep.twistBy_apply]

theorem charpoly_twistBy_mul {ι ι₀ ι₁ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁]
    [DecidableEq ι₁] {σ : MatRep F.G ι O} {σ₀ : MatRep F.G ι₀ O} {σ₁ : MatRep F.G ι₁ O}
    (cp : ∀ h, (σ h).charpoly = (σ₀ h).charpoly * (σ₁ h).charpoly) (T' : F.Lev) (h : F.G) :
    (σ.twistBy (toG T') h).charpoly = (σ₀.twistBy (toG T') h).charpoly * (σ₁.twistBy (toG T') h).charpoly := by
  obtain ⟨u, hu⟩ : ∃ u : (Iwasawa O (ClassGroupModTorsion T'))ˣ, (u : Iwasawa O (ClassGroupModTorsion T')) = of O (toG T' h) :=
    ⟨⟨of O (toG T' h), of O (toG T' h)⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
      by rw [← map_mul, inv_mul_cancel, map_one]⟩, rfl⟩
  have hd : Fintype.card ι = Fintype.card ι₀ + Fintype.card ι₁ := by
    have := congrArg natDegree (cp h)
    rwa [natDegree_mul (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero, charpoly_natDegree_eq_dim,
      charpoly_natDegree_eq_dim, charpoly_natDegree_eq_dim] at this
  rw [twistBy_eq, twistBy_eq, twistBy_eq, ← hu, charpoly_units_smul, charpoly_units_smul, charpoly_units_smul,
    charpoly_map, charpoly_map, charpoly_map, cp h, Polynomial.map_mul, mul_comp, hd, pow_add, C_mul]
  ring

theorem span_xi' {T' : F.Lev} {ι : Type} [Fintype ι] [DecidableEq ι] {σ : MatRep F.G ι O} (h : σ.IsRep O T'.set) :
    Ideal.span {xi T' σ} = (σ.twistBy (toG T')).selmerDetIdeal (Iwasawa O (ClassGroupModTorsion T')) T'.set (T'.set \ E.P) :=
  (ArtinAllFieldsProofs.MeasuresModuloTorsion.isRep_twistBy_toG h).span_selDet (.xi F.le T'.isLevel)

theorem xi_mul {T' : F.Lev} {ι ι₀ ι₁ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁]
    [DecidableEq ι₁] {σ : MatRep F.G ι O} {σ₀ : MatRep F.G ι₀ O} {σ₁ : MatRep F.G ι₁ O} (h : σ.IsRep O T'.set)
    (h₀ : σ₀.IsRep O T'.set) (h₁ : σ₁.IsRep O T'.set) (cp : ∀ h, (σ h).charpoly = (σ₀ h).charpoly * (σ₁ h).charpoly) :
    Associated (xi T' σ) (xi T' σ₀ * xi T' σ₁) := by
  refine Fitting.associated_of_span_eq ?_
  rw [← Ideal.span_singleton_mul_span_singleton, span_xi' h, span_xi' h₀, span_xi' h₁]
  exact Selmer.selIdeal_mul F.odd (.xi F.le T'.isLevel) (ArtinAllFieldsProofs.MeasuresModuloTorsion.isRep_twistBy_toG h) (ArtinAllFieldsProofs.MeasuresModuloTorsion.isRep_twistBy_toG h₀)
    (ArtinAllFieldsProofs.MeasuresModuloTorsion.isRep_twistBy_toG h₁) (charpoly_twistBy_mul cp T')

theorem isUnit_xi_zero {T' : F.Lev} {σ₀ : MatRep F.G (Fin 0) O} (h : σ₀.IsRep O T'.set) : IsUnit (xi T' σ₀) := by
  have := Selmer.selIdeal_prod (σ := Fin 0) (κ := fun _ => Unit) (r := fun _ => (1 : MatRep F.G Unit (Iwasawa O (ClassGroupModTorsion T'))))
    F.odd (.xi F.le T'.isLevel) (ArtinAllFieldsProofs.MeasuresModuloTorsion.isRep_twistBy_toG h) (fun i => i.elim0) (fun g => by simp [Matrix.charpoly_isEmpty])
  simp only [Finset.univ_eq_empty, Finset.prod_empty, Ideal.one_eq_top] at this
  rw [← span_xi' h] at this
  exact Ideal.span_singleton_eq_top.1 this

theorem split_zero (pair : IsPair S ρ χ) (le : S ≤ T) {μ x y : Iwasawa O (ClassGroupModTorsion T)} (as : Associated μ (x * y))
    (z : der χ μ 1 = 0) (s : Smooth χ μ) :
    (der χ x 1 = 0 ∧ Smooth χ x ∧ der χ y 1 ≠ 0) ∨ (der χ y 1 = 0 ∧ Smooth χ y ∧ der χ x 1 ≠ 0) := by
  obtain ⟨e, -, he, hD⟩ := pair.exists_eval le
  obtain ⟨η, hη⟩ := s
  obtain ⟨D, hDη, hL⟩ := hD η
  obtain ⟨u, hu⟩ := as
  rw [he] at z
  rw [hDη] at hη
  have eu : e (u : Iwasawa O (ClassGroupModTorsion T)) ≠ 0 := (u.isUnit.map e).ne_zero
  have hxy : e x * e y = 0 := by rw [← map_mul, ← hu, map_mul, z, zero_mul]
  have hd : D x * e y + e x * D y = D μ * e u := by rw [← hL, ← hu, hL, z, zero_mul, add_zero]
  rcases mul_eq_zero.1 hxy with h0 | h0
  · left
    rw [h0, zero_mul, add_zero] at hd
    have hne : D x * e y ≠ 0 := by rw [hd]; exact mul_ne_zero hη eu
    exact ⟨by rw [he]; exact h0, ⟨η, by rw [hDη]; exact left_ne_zero_of_mul hne⟩,
      by rw [he]; exact right_ne_zero_of_mul hne⟩
  · right
    rw [h0, mul_zero, zero_add] at hd
    have hne : e x * D y ≠ 0 := by rw [hd]; exact mul_ne_zero hη eu
    exact ⟨by rw [he]; exact h0, ⟨η, by rw [hDη]; exact right_ne_zero_of_mul hne⟩,
      by rw [he]; exact left_ne_zero_of_mul hne⟩

theorem simple_of_dvd (pair : IsPair S ρ χ) (good : IsGood S T ρ χ) {k : ℕ} {σ : MatRep F.G (Fin k) O}
    (hσ : σ.IsRep O S.set) (dvd : ∀ h, (σ h).charpoly ∣ (ρ h).charpoly) (z : der χ (xi S σ) 1 = 0)
    (s : Smooth χ (xi S σ)) : der χ (xi T σ) 1 = 0 ∧ Smooth χ (xi T σ) := by
  refine S.induction_add (P := fun V => der χ (xi V σ) 1 = 0 ∧ Smooth χ (xi V σ)) good.le ⟨z, s⟩
    fun V le _ w wT wV ih => ?_
  obtain ⟨φ, fr⟩ := w.exists_isFrob F.K
  obtain ⟨π₀, h₀⟩ := exists_lower le
  obtain ⟨π, hπ⟩ := exists_lower (V.le_add w)
  have hT : ∀ g, toG V g = 1 → χ g = 1 := fun g hg => pair.level g (by rw [← h₀, hg, map_one])
  have eul : (σ ⟨φ, fr.mem⟩).charpoly.eval (χ ⟨φ, fr.mem⟩ : O) ≠ 0 := by
    intro h0
    apply good.euler w wT (fun a => wV (le a)) ⟨φ, fr.mem⟩ fr
    obtain ⟨q, hq⟩ := dvd ⟨φ, fr.mem⟩
    rw [hq, eval_mul, h0, zero_mul]
  exact ArtinAllFieldsProofs.XiDerivativeEvaluation.simple_up pair.char pair.small hT π hπ (xi_add (hσ.mono le) wV (φ := ⟨φ, fr.mem⟩) fr hπ)
    (ArtinAllFieldsProofs.XiDerivativeEvaluation.der_euler_ne pair.char pair.small hT eul) ih.1 ih.2

theorem isRep_triv {X : Set (Place p)} (hp : (p : O) ∈ nonunits O) : (1 : MatRep F.G (Fin 0) O).IsRep O X :=
  ⟨hp, fun i => i.elim0, fun _ _ => rfl⟩

theorem decomp (pair : IsPair S ρ χ) : ∀ (k : ℕ) (σ : MatRep F.G (Fin k) O), σ.IsRep O S.set →
    ((σ g).charpoly.map (algebraMap O (FractionRing O))).Separable → (σ g).charpoly.Splits →
    der χ (xi S σ) 1 = 0 → Smooth χ (xi S σ) →
    ∃ (k₀ : ℕ) (ι₁ : Type) (_ : Fintype ι₁) (_ : DecidableEq ι₁) (σ₀ : MatRep F.G (Fin k₀) O) (σ₁ : MatRep F.G ι₁ O),
      σ₀.IsRep O S.set ∧ σ₁.IsRep O S.set ∧ (∀ h, (σ h).charpoly = (σ₀ h).charpoly * (σ₁ h).charpoly) ∧
      (∀ h, σ h = 1 → σ₀ h = 1) ∧ (∀ h, σ h = 1 → σ₁ h = 1) ∧
      Submodule.span (FractionRing O) (Set.range fun h => (σ₀ h).map (algebraMap O (FractionRing O))) = ⊤ ∧
      der χ (xi S σ₀) 1 = 0 ∧ Smooth χ (xi S σ₀) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro σ hσ sep spl z s
  have hsep : ((σ.map (algebraMap O (FractionRing O))) g).charpoly.Separable := by
    rw [MatRep.map_apply, charpoly_map]; exact sep
  have hspl : ((σ.map (algebraMap O (FractionRing O))) g).charpoly.Splits := by
    rw [MatRep.map_apply, charpoly_map]; exact spl.map _
  rcases ConstAux.dichotomy (σ.map (algebraMap O (FractionRing O))) g hsep hspl with htop | ⟨W, hb, ht, hinv⟩
  · exact ⟨k, Fin 0, inferInstance, inferInstance, σ, 1, hσ, isRep_triv hσ.p_mem,
      fun h => by rw [show ((1 : MatRep F.G (Fin 0) O) h).charpoly = 1 from Matrix.charpoly_isEmpty, mul_one], fun _ e => e, fun _ _ => rfl, htop, z, s⟩
  · obtain ⟨a, b, σa, σb, La, Lb, ha, hb', cp, ker, ea, eb⟩ := ConstAux.lattice_split σ W (fun h w hw => hinv h w hw) hb ht
    have hA : MatRep.IsRep O σa S.set := ⟨hσ.p_mem, cont_of_lin hσ.cont La ea, fun g hg => (ker g (hσ.unr g hg)).1⟩
    have hB : MatRep.IsRep O σb S.set := ⟨hσ.p_mem, cont_of_lin hσ.cont Lb eb, fun g hg => (ker g (hσ.unr g hg)).2⟩
    have hne : (σ g).charpoly ≠ 0 := (charpoly_monic _).ne_zero
    have dA : (σa g).charpoly ∣ (σ g).charpoly := ⟨_, cp g⟩
    have dB : (σb g).charpoly ∣ (σ g).charpoly := ⟨_, (cp g).trans (mul_comm _ _)⟩
    have as := xi_mul hσ hA hB cp
    rw [Fintype.card_fin] at ha hb'
    rcases split_zero pair le_rfl as z s with ⟨zA, sA, -⟩ | ⟨zB, sB, -⟩
    · obtain ⟨k₀, ι₁, i1, i2, σ₀, σ₁, h₀, h₁, cp', k0, k1, sp0, z0, s0⟩ :=
        ih a ha σa hA (sep.of_dvd (Polynomial.map_dvd _ dA)) (spl.of_dvd hne dA) zA sA
      refine ⟨k₀, ι₁ ⊕ Fin b, inferInstance, inferInstance, σ₀, matRepDirectSum σ₁ σb, h₀, isRep_directSum h₁ hB, fun h => ?_,
        fun h e => k0 h (ker h e).1, fun h e => ?_, sp0, z0, s0⟩
      · rw [cp, cp', charpoly_directSum, mul_assoc]
      · show Matrix.fromBlocks (σ₁ h) 0 0 (σb h) = 1
        rw [k1 h (ker h e).1, (ker h e).2, Matrix.fromBlocks_one]
    · obtain ⟨k₀, ι₁, i1, i2, σ₀, σ₁, h₀, h₁, cp', k0, k1, sp0, z0, s0⟩ :=
        ih b hb' σb hB (sep.of_dvd (Polynomial.map_dvd _ dB)) (spl.of_dvd hne dB) zB sB
      refine ⟨k₀, ι₁ ⊕ Fin a, inferInstance, inferInstance, σ₀, matRepDirectSum σ₁ σa, h₀, isRep_directSum h₁ hA, fun h => ?_,
        fun h e => k0 h (ker h e).2, fun h e => ?_, sp0, z0, s0⟩
      · rw [cp, cp', charpoly_directSum]; ring
      · show Matrix.fromBlocks (σ₁ h) 0 0 (σa h) = 1
        rw [k1 h (ker h e).2, (ker h e).1, Matrix.fromBlocks_one]

end Constituent

theorem exists_constituent (f1 : F.F1) (large : S.Large) (deep : S.IsDeep) (pair : IsPair S ρ χ) (reg : IsReg S ρ χ g)
    (sp : (ρ g).charpoly.Splits) (zero : der χ (xi S ρ) 1 = 0) (sm : Smooth χ (xi S ρ)) :
    ∃ (ι₀ ι₁ : Type) (_ : Fintype ι₀) (_ : DecidableEq ι₀) (_ : Fintype ι₁) (_ : DecidableEq ι₁)
      (ρ₀ : MatRep F.G ι₀ O) (ρ₁ : MatRep F.G ι₁ O) (α : O),
      ρ₀.IsRep O S.set ∧ ρ₁.IsRep O S.set ∧ (∀ h, (ρ h).charpoly = (ρ₀ h).charpoly * (ρ₁ h).charpoly) ∧
      (∀ h, ρ h = 1 → ρ₀ h = 1) ∧ (∀ h, ρ h = 1 → ρ₁ h = 1) ∧
      Submodule.span (FractionRing O) (Set.range fun h => (ρ₀ h).map (algebraMap O (FractionRing O))) = ⊤ ∧
      (ρ₀ g).charpoly.IsRoot α ∧
      ∀ T : F.Lev, IsGood S T ρ χ → Associated (xi T ρ) (xi T ρ₀ * xi T ρ₁) ∧ der χ (xi T ρ₁) 1 ≠ 0 ∧
        Smooth χ (xi T ρ₀) := by
  obtain ⟨k₀, ι₁, i1, i2, ρ₀, ρ₁, h₀, h₁, cp, k0, k1, spn, z0, s0⟩ := decomp pair n ρ pair.rep reg.sep sp zero sm
  have dv : ∀ h, (ρ₀ h).charpoly ∣ (ρ h).charpoly := fun h => ⟨_, cp h⟩
  have hk : k₀ ≠ 0 := by
    rintro rfl
    obtain ⟨e, -, he, -⟩ := pair.exists_eval (le_refl S)
    rw [he] at z0
    exact ((isUnit_xi_zero h₀).map e).ne_zero z0
  obtain ⟨α, hα⟩ := (sp.of_dvd (charpoly_monic _).ne_zero (dv g)).exists_eval_eq_zero
    (by rw [charpoly_degree_eq_dim, Fintype.card_fin]; exact_mod_cast hk)
  refine ⟨Fin k₀, ι₁, inferInstance, inferInstance, inferInstance, inferInstance, ρ₀, ρ₁, α, h₀, h₁, cp, k0, k1, spn, hα,
    fun T good => ?_⟩
  have as := xi_mul (pair.rep.mono good.le) (h₀.mono good.le) (h₁.mono good.le) cp
  obtain ⟨zT, sT⟩ := good.simple pair zero sm
  obtain ⟨z0T, s0T⟩ := simple_of_dvd pair good h₀ dv z0 s0
  rcases split_zero pair good.le as zT sT with ⟨-, -, h⟩ | ⟨-, -, h⟩
  · exact ⟨as, h, s0T⟩
  · exact absurd z0T h


theorem localInv_eq_bot' {ν κ : Type} [Field κ] [Fintype ν] [DecidableEq ν] {K : Subgroup (𝔾 p)} {V : MatRep K ν κ}
    {v : Place p} {h : K} (hg : h • v = v) (hd : (1 - V h).det ≠ 0) : localInv V.lin v = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun x hx => eq_zero_of_mulVec_eq_zero hd (by
    rw [sub_mulVec, one_mulVec, sub_eq_zero]; exact (hx h hg).symm)

theorem sah_of_central_scalar {ν κ : Type} [Field κ] [Fintype ν] [DecidableEq ν] {K : Subgroup (𝔾 p)} {V : MatRep K ν κ}
    {H : Subgroup K} [H.Normal] (hs : Submodule.span κ (Set.range V) = ⊤) (hH : ∀ g ∈ H, V g = 1) {z : K}
    (hz : ∀ x, z * x * z⁻¹ * x⁻¹ ∈ H) {ζ : κ} (hζ : ζ ≠ 1) (hV : V z = ζ • 1) : Density.SahLemmaHypotheses V.lin H := by
  have e : ∀ g, V.lin g = toLin' (V g) := fun _ => rfl
  refine ⟨inferInstance, fun g hg => by rw [e, hH g hg, toLin'_one]; rfl,
    R.Nine.span_of_smul toLin' hs fun g => ⟨g, 1, one_ne_zero, by rw [e, one_smul]⟩, z, hz, ?_⟩
  have := (sub_ne_zero.mpr hζ).isUnit.map (algebraMap κ (Module.End κ (ν → κ)))
  rw [map_sub, map_one] at this
  rw [e, hV, map_smul, toLin'_one]; exact this

theorem infinite_of_complete_discreteValuationRing : Infinite O := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  refine Infinite.of_injective (fun n : ℕ => ϖ ^ n) fun a b e => ?_
  by_contra hne
  wlog hab : a < b generalizing a b
  · exact this b a e.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hab) (Ne.symm hne))
  have h0 : ϖ ^ a ≠ 0 := pow_ne_zero _ hϖ.ne_zero
  have : ϖ ^ a * ϖ ^ (b - a) = ϖ ^ a * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one]; exact e.symm
  have h1 := mul_left_cancel₀ h0 this
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hab)
  rw [hm, pow_succ'] at h1
  exact hϖ.not_isUnit (isUnit_iff_exists_inv.2 ⟨_, h1⟩)

theorem isCont_of_level (char : (p : O) = 0) {ψ : F.G →* Oˣ} (level : ∀ h, toG T h = 1 → ψ h = 1)
    (small : ∀ h, ¬ IsUnit ((ψ h : O) - 1)) : IsCont O fun h => (ψ h : O) := by
  let ψ' : ClassGroupModTorsion T →* Oˣ := (toG T).toMonoidHom.liftOfRightInverse ClassGroupModTorsion.out (Function.rightInverse_surjInv (toG_surjective T))
    ⟨ψ, fun x hx => level x hx⟩
  have hψ' : ∀ h, ψ' (toG T h) = ψ h := fun h =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv (toG_surjective T)) _ h
  have hA : Iwasawa.AdicCont (maximalIdeal O) ψ' := Iwasawa.AdicCont.of_sub_one_mem (p := p) (by simp [char])
    fun x => by
      obtain ⟨h, rfl⟩ := toG_surjective T x
      rw [hψ', mem_maximalIdeal, mem_nonunits_iff]; exact small h
  refine isCont_char_iff.2 fun n => ?_
  obtain ⟨U, hU⟩ := hA n
  have hmem : {g : F.G | toG T g ∈ (U : Set (ClassGroupModTorsion T))} ∈ nhds (1 : F.G) :=
    (toG T).continuous.continuousAt.preimage_mem_nhds (by simpa using U.mem_nhds_one)
  filter_upwards [hmem] with g hg
  rw [← hψ']; exact hU _ hg

theorem twFrac_apply {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] (ρ₀ : MatRep F.G ι₀ O) (χ' : F.G →* Oˣ) (h : F.G) :
    twFrac ρ₀ χ' h = (algebraMap O (FractionRing O) ((χ' h)⁻¹ : Oˣ)) • (ρ₀ h).map (algebraMap O (FractionRing O)) := rfl

theorem epsChar_charP (char : (p : O) = 0) (h : F.G) : ((epsChar F.G O (FractionRing O) h : (FractionRing O)ˣ) : FractionRing O) = 1 := by
  unfold epsChar
  split_ifs with hn
  · obtain ⟨c, hc⟩ := F.mu h h.2
    have : hn.some ((eps p (h : 𝔾 p) : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
      rw [sub_eq_iff_eq_add.1 hc, map_add, map_mul, map_natCast, char, zero_mul, zero_add, map_one]
    simp [this]
  · simp

theorem small_inv {ψ : F.G →* Oˣ} (small : ∀ h, ¬ IsUnit ((ψ h : O) - 1)) (h : F.G) : ¬ IsUnit (((ψ⁻¹ h : Oˣ) : O) - 1) := by
  intro hu
  apply small h
  have e : (ψ h : O) - 1 = -((ψ h : O) * (((ψ⁻¹ h : Oˣ) : O) - 1)) := by
    simp only [MonoidHom.inv_apply, mul_sub, Units.mul_inv, mul_one]; ring
  rw [e]; exact ((ψ h).isUnit.mul hu).neg

theorem comm_mem_ker {G M : Type} [Group G] [Monoid M] (f : G →* M) {τ : G} (h : f τ = 1) (x : G) :
    f (τ * x * τ⁻¹ * x⁻¹) = 1 := by
  have hi : f τ⁻¹ = 1 := by rw [← mul_one (f τ⁻¹), ← h, ← map_mul, inv_mul_cancel, map_one, h]
  rw [map_mul, map_mul, map_mul, h, hi, one_mul, mul_one, ← map_mul, mul_inv_cancel, map_one]

theorem comm_one {G M : Type} [Group G] [CommGroup M] (f : G →* M) (τ x : G) : f (τ * x * τ⁻¹ * x⁻¹) = 1 := by
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm (f τ), mul_inv_cancel, one_mul, mul_inv_cancel]

theorem toLevelGroup_eq_one_of_mem_inertia_of_notMem_set {h : F.G} {w : Place p} (hw : w ∉ T.set) (hh : (h : 𝔾 p) ∈ w.I) : toG T h = 1 := by
  have : T.toCl h = 1 := by rw [← cl_coe]; exact cl_eq_one_of_mem_ramKer (I_le_ramKer _ hw ⟨hh, h.2⟩)
  show ClassGroupModTorsion.mk T (T.toCl h) = 1
  rw [this, map_one]

theorem det_one_sub_twFrac_ne_zero {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {ρ₀ : MatRep F.G ι₀ O} {χ' : F.G →* Oˣ}
    {h : F.G} (he : (ρ₀ h).charpoly.eval (χ' h : O) ≠ 0) : (1 - twFrac ρ₀ χ' h).det ≠ 0 := by
  have inj := IsFractionRing.injective O (FractionRing O)
  set c := algebraMap O (FractionRing O) (((χ' h)⁻¹ : Oˣ) : O)
  set a := algebraMap O (FractionRing O) (χ' h : O)
  have hca : c * a = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have e : 1 - twFrac ρ₀ χ' h = c • (scalar ι₀ a - (ρ₀ h).map (algebraMap O (FractionRing O))) := by
    have ha0 : a ≠ 0 := fun h0 => by rw [h0, mul_zero] at hca; exact zero_ne_one hca
    ext i j
    by_cases hij : i = j
    · simp [twFrac_apply, Matrix.sub_apply, Matrix.smul_apply, scalar_apply, hij, mul_sub, c]
      exact (inv_mul_cancel₀ ha0).symm
    · simp [twFrac_apply, Matrix.sub_apply, Matrix.smul_apply, scalar_apply, hij, mul_sub, c]
  rw [e, det_smul, ← eval_charpoly, charpoly_map, eval_map, eval₂_at_apply]
  refine mul_ne_zero (pow_ne_zero _ ?_) ?_
  · intro h0; rw [h0, zero_mul] at hca; exact zero_ne_one hca
  · rw [Ne, ← map_zero (algebraMap O (FractionRing O))]; exact fun h0 => he (inj h0)

theorem eval_ne_zero_of_sep {P₀ P₁ : O[X]} (sep : ((P₀ * P₁).map (algebraMap O (FractionRing O))).Separable) {α : O}
    (h0 : P₀.eval α = 0) : P₁.eval α ≠ 0 := by
  rw [Polynomial.map_mul] at sep
  obtain ⟨a, b, hab⟩ := sep.isCoprime
  intro h1
  have := congrArg (Polynomial.eval (algebraMap O (FractionRing O) α)) hab
  simp [Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, h1] at this

theorem twFrac_isRep (char : (p : O) = 0) {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {ρ₀ : MatRep F.G ι₀ O}
    (h₀ : ρ₀.IsRep O T.set) {χ' : F.G →* Oˣ} (level' : ∀ h, toG T h = 1 → χ' h = 1)
    (small' : ∀ h, ¬ IsUnit ((χ' h : O) - 1)) : (twFrac ρ₀ χ').IsRep O T.set := by
  refine (h₀.map (Algebra.ofId O (FractionRing O))).twist ?_ ?_
  · exact ((isCont_of_level char (ψ := χ'⁻¹) (fun h e => by rw [MonoidHom.inv_apply, level' h e, inv_one])
      (small_inv small')).algebraMap (FractionRing O)).congr fun h => rfl
  · rintro h ⟨w, hw, hh⟩
    ext
    simp [level' h (toLevelGroup_eq_one_of_mem_inertia_of_notMem_set hw hh)]

section DerivDet
variable {R₁ O₁ ν : Type} [CommRing R₁] [CommRing O₁] [Fintype ν] [DecidableEq ν]

theorem deriv_one (e : R₁ →+* O₁) (δ : R₁ →+ O₁) (hδ : ∀ a b, δ (a * b) = δ a * e b + e a * δ b) : δ 1 = 0 := by
  have h := hδ 1 1
  simp only [mul_one, map_one, one_mul] at h
  linear_combination -h

omit [Fintype ν] in
theorem deriv_prod (e : R₁ →+* O₁) (δ : R₁ →+ O₁) (hδ : ∀ a b, δ (a * b) = δ a * e b + e a * δ b)
    (s : Finset ν) (f : ν → R₁) : δ (∏ i ∈ s, f i) = ∑ k ∈ s, δ (f k) * ∏ i ∈ s.erase k, e (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using deriv_one e δ hδ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hδ, ih, Finset.sum_insert ha, Finset.erase_insert ha, map_prod]
    have : ∀ k ∈ s, δ (f k) * ∏ i ∈ (insert a s).erase k, e (f i) = e (f a) * (δ (f k) * ∏ i ∈ s.erase k, e (f i)) :=
      fun k hk => by
        rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha hk), Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
        ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]

theorem deriv_det (e : R₁ →+* O₁) (δ : R₁ →+ O₁) (hδ : ∀ a b, δ (a * b) = δ a * e b + e a * δ b)
    (D : Matrix ν ν R₁) : δ D.det = ∑ k, ((D.map e).updateCol k fun r => δ (D r k)).det := by
  simp only [Matrix.det_apply, map_sum]
  have hs : ∀ (σ : Equiv.Perm ν) (x : R₁), δ (Equiv.Perm.sign σ • x) = Equiv.Perm.sign σ • δ x := fun σ x => by
    rw [Units.smul_def, Units.smul_def, map_zsmul]
  simp only [hs, deriv_prod e δ hδ, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Matrix.updateCol_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi), Matrix.map_apply]

end DerivDet

theorem adjugate_eq_zero_of_two_le {κ ν : Type} [Field κ] [Fintype ν] [DecidableEq ν] (N : Matrix ν ν κ)
    (h : 2 ≤ finrank κ (LinearMap.ker (Matrix.toLin' N))) : N.adjugate = 0 := by
  ext i j
  rw [Matrix.adjugate_apply, Matrix.zero_apply]
  set K := LinearMap.ker (Matrix.toLin' N)
  let f : K →ₗ[κ] κ := (LinearMap.proj i).comp K.subtype
  have hr : finrank κ (LinearMap.range f) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
  have hk := LinearMap.finrank_range_add_finrank_ker f
  have hpos : 0 < finrank κ (LinearMap.ker f) := by omega
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  have hwi : ((w : K) : ν → κ) i = 0 := w.2
  have hwN : N *ᵥ ((w : K) : ν → κ) = 0 := by
    have := (w : K).2
    rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at this
  have hw0 : ((w : K) : ν → κ) ≠ 0 := fun h0 => hw (Subtype.ext (Subtype.ext h0))
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hw0, ?_⟩
  funext r
  by_cases hr : r = j
  · subst hr
    simp [Matrix.mulVec, Matrix.updateRow_self, hwi]
  · have := congrFun hwN r
    simpa [Matrix.mulVec, Matrix.updateRow_ne hr] using this

theorem finrank_selmer_eq_one (f1 : F.F1) (large : S.Large) (deep : S.IsDeep) (pair : IsPair S ρ χ) (good : IsGood S T ρ χ)
    {χ' : F.G →* Oˣ} (pair' : IsPair T ρ χ') {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {ρ₀ : MatRep F.G ι₀ O}
    (h₀ : ρ₀.IsRep O S.set) (dvd : ∀ h, (ρ₀ h).charpoly ∣ (ρ h).charpoly)
    (spans : Submodule.span (FractionRing O) (Set.range fun h => (ρ₀ h).map (algebraMap O (FractionRing O))) = ⊤)
    (z : der χ' (xi T ρ₀) 1 = 0) (sm : Smooth χ' (xi T ρ₀)) :
    finrank (FractionRing O) ((twFrac ρ₀ χ').SelmerClasses O T.set (T.set \ E.P)) = 1 := by
  classical
  have hsub : S.set ⊆ T.set := good.le
  have hrep : (twFrac ρ₀ χ').IsRep O T.set := twFrac_isRep pair.char (h₀.mono hsub) pair'.level pair'.small
  have hZ : IsBalanced E F.K T.set (T.set \ E.P) := IsBalanced.xi F.le T.isLevel
  have reg₀ : ∀ v ∈ T.set \ E.P, localInv (twFrac ρ₀ χ').lin v = ⊥ := fun v hv => by
    obtain ⟨h, hD, hne⟩ := pair'.free v hv.1
    refine localInv_eq_bot' (Place.mem_D.1 hD) (det_one_sub_twFrac_ne_zero fun h0 => hne ?_)
    obtain ⟨q, hq⟩ := dvd h
    rw [hq, Polynomial.eval_mul, h0, zero_mul]
  have hu := ArtinAllFieldsProofs.MeasuresModuloTorsion.isRep_twistBy_toG (h₀.mono hsub)
  obtain ⟨m, D, u, -, P, -⟩ := hu.exists_square hZ
  have hxi : xi T ρ₀ = (ρ₀.twistBy (toG T)).selmerDetGenerator (Iwasawa O (ClassGroupModTorsion T)) T.set (T.set \ E.P) := rfl
  have hspan : Ideal.span {xi T ρ₀} = Ideal.span {D.det} := by
    rw [hxi, hu.span_selDet hZ]; exact P.symbolIdeal_eq
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hspan ▸ Ideal.mem_span_singleton_self (xi T ρ₀))
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hspan.symm ▸ Ideal.mem_span_singleton_self D.det)
  obtain ⟨e, hof, hev, hder⟩ := pair'.exists_eval le_rfl
  have e0 : e D.det = 0 := by rw [← hb, map_mul, ← hev (xi T ρ₀), z, mul_zero]
  let φ : Iwasawa O (ClassGroupModTorsion T) →+* FractionRing O := (algebraMap O (FractionRing O)).comp e.toRingHom
  let _ : Algebra (Iwasawa O (ClassGroupModTorsion T)) (FractionRing O) := φ.toAlgebra
  have _ : IsScalarTower O (Iwasawa O (ClassGroupModTorsion T)) (FractionRing O) := IsScalarTower.of_algebraMap_eq fun c => by
    show _ = algebraMap O (FractionRing O) (e (algebraMap O _ c))
    rw [e.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have hbase : (ρ₀.twistBy (toG T)).base (FractionRing O) = twFrac ρ₀ χ' := by
    ext h i j
    rw [twFrac_apply]
    show φ (ρ₀.twistBy (toG T) h i j) = _
    rw [MatRep.twistBy_apply, map_mul]
    simp only [φ, RingHom.comp_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [show e.toRingHom (Iwasawa.of O (toG T h)) = _ from hof h,
      show e.toRingHom (algebraMap O _ (ρ₀ h i j)) = ρ₀ h i j from e.commutes _, MonoidHom.inv_apply]
  have P1 := P.base_symbol (FractionRing O)
  rw [hbase] at P1
  set N := D.map (algebraMap (Iwasawa O (ClassGroupModTorsion T)) (FractionRing O)) with hN
  have P2 : Presents ((twFrac ρ₀ χ').H1 O T.set (T.set \ E.P)) N
      (fun t => (u t).map (algebraMap (Iwasawa O (ClassGroupModTorsion T)) (FractionRing O))) := by
    intro M _ _ _ _
    let _ : Module (Iwasawa O (ClassGroupModTorsion T)) M := Module.compHom M φ
    have _ : IsScalarTower (Iwasawa O (ClassGroupModTorsion T)) (FractionRing O) M := .of_algebraMap_smul fun _ _ => rfl
    convert P1 M using 1
    exact Set.ext fun _ => (hrep.isSymbol_extend (Iwasawa O (ClassGroupModTorsion T)) hZ.level.toIsPrimeSet hZ.stable).symm
  obtain ⟨k, v, hv⟩ := hZ.isPrimeSet.exists_reps
  have hne := E.nonempty_Pbar.mono hZ.lower
  have := Selmer.finite_cocycles (E.complex.mono hZ.le) hZ.level hrep
  have : FiniteDimensional (FractionRing O) ((twFrac ρ₀ χ').SelmerClasses O T.set (T.set \ E.P)) := Module.Finite.map _ _
  have h1 := Selmer.finrank_classes _ (hrep.range_cobd_le (T.set \ E.P))
  have h2 := Selmer.finrank_H1 hZ.stable hne hrep hv (P2.equiv (FractionRing O)).finiteDimensional
  rw [show (twFrac ρ₀ χ').lin.invariants = ⊥ from eq_bot_iff.2 fun x hx => (reg₀ _ hne.some_mem).le fun g _ => hx g,
    finrank_bot, finrank_fintype_fun_eq_card] at h1
  rw [Finset.sum_eq_zero fun i _ => by rw [reg₀ _ (hv.mem i), finrank_bot], ← (P2.equiv (FractionRing O)).finrank_eq] at h2
  have hlin : matVecLin (FractionRing O) N = Matrix.toLin' N := LinearMap.ext fun x => funext fun i => by
    simp [matVecLin, mvec, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
  have key : finrank (FractionRing O) ((twFrac ρ₀ χ').SelmerClasses O T.set (T.set \ E.P)) =
      finrank (FractionRing O) (LinearMap.ker (Matrix.toLin' N)) := by rw [← hlin]; linarith
  have hdet : N.det = 0 := by
    rw [hN, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    show algebraMap O (FractionRing O) (e D.det) = 0
    rw [e0, map_zero]
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have pos : 0 < finrank (FractionRing O) (LinearMap.ker (Matrix.toLin' N)) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨x, by rwa [LinearMap.mem_ker, Matrix.toLin'_apply]⟩,
      fun h => hx0 (congrArg Subtype.val h)⟩
  have le1 : finrank (FractionRing O) (LinearMap.ker (Matrix.toLin' N)) ≤ 1 := by
    by_contra hlt
    have hadj := adjugate_eq_zero_of_two_le N (by omega)
    have hNN : (algebraMap O (FractionRing O)).mapMatrix (D.map e.toRingHom) = N := by ext; rfl
    have hadj0 : (D.map e.toRingHom).adjugate = 0 := by
      ext i j
      have := congrFun (congrFun (RingHom.map_adjugate (algebraMap O (FractionRing O)) (D.map e.toRingHom)) i) j
      rw [hNN, hadj] at this
      exact IsFractionRing.injective O (FractionRing O) (by simpa using this)
    obtain ⟨η, hη⟩ := sm
    obtain ⟨δ, hδ, leib⟩ := hder η
    have hdd : δ D.det = 0 := by
      have := deriv_det e.toRingHom δ.toAddMonoidHom (fun x y => leib x y) D
      simp only [LinearMap.toAddMonoidHom_coe] at this
      rw [this]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, hadj0, Matrix.zero_mulVec, Pi.zero_apply]
    apply hη
    rw [hδ, ← ha, leib, e0, hdd, mul_zero, mul_zero, add_zero]
  omega

theorem isGood_add (pair : IsPair S ρ χ) (good : IsGood S T ρ χ) {q : Marked p} (hq : q.IsDeep F.G) (hw : q.w ∉ T)
    (hinf : toG S (inK F.G q.φ) ≠ 1) (heul : (ρ (inK F.G q.φ)).charpoly.eval (χ (inK F.G q.φ) : O) ≠ 0) :
    IsGood S (T.add q.w) ρ χ := by
  have hSq : q.w ∉ S.set := fun h => hw (good.le h)
  have key : ∀ w ∈ Place.prime F.G q.w, ∀ φ : F.G, w.IsFrob F.G φ → toG S φ = toG S (inK F.G q.φ) ∧
      (ρ φ).charpoly = (ρ (inK F.G q.φ)).charpoly ∧ χ φ = χ (inK F.G q.φ) := by
    rintro w ⟨g, hg, rfl⟩ φ hφ
    let g' : F.G := ⟨g, hg⟩
    have hφ' : q.w.IsFrob F.G (g⁻¹ * φ * g) := by
      simpa [mul_assoc, smul_smul] using hφ.smul (inv_mem hg)
    have hx := isFrob_unique hq.isFrob hφ'
    let x : F.G := (inK F.G q.φ)⁻¹ * (g'⁻¹ * φ * g')
    have hxI : (x : 𝔾 p) ∈ q.w.I := by simpa [x, inK_of_mem hq.isFrob.1, g'] using hx
    have ρx : ρ x = 1 := pair.rep.unr x ⟨q.w, hSq, hxI⟩
    have Gx : toG S x = 1 := toLevelGroup_eq_one_of_mem_inertia_of_notMem_set hSq hxI
    have χx : χ x = 1 := pair.level x Gx
    have e : g'⁻¹ * φ * g' = inK F.G q.φ * x := by simp [x]
    have c1 : toG S (g'⁻¹ * φ * g') = toG S φ := by
      rw [map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
    have c2 : χ (g'⁻¹ * φ * g') = χ φ := by
      rw [map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
    have c3 : (ρ (g'⁻¹ * φ * g')).charpoly = (ρ φ).charpoly := by
      rw [map_mul, map_mul, mul_assoc, charpoly_mul_comm, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [← c1, e, map_mul, Gx, mul_one]
    · rw [← c3, e, map_mul, ρx, mul_one]
    · rw [← c2, e, map_mul, χx, mul_one]
  refine ⟨⟨⟨good.le.trans fun w h => Or.inl h, fun w hw' hwS => ?_⟩, fun w hw' hwS φ hφ => ?_⟩,
    fun w hw' hwS φ hφ => ?_⟩
  · rcases hw' with h | ⟨g, hg, rfl⟩
    · exact good.deep w h hwS
    · exact hq.deep.smul hg
  · rcases hw' with h | h
    · exact good.inf w h hwS φ hφ
    · rw [(key w h φ hφ).1]; exact hinf
  · rcases hw' with h | h
    · exact good.euler w h hwS φ hφ
    · rw [(key w h φ hφ).2.1, (key w h φ hφ).2.2]; exact heul

end ArtinAllFieldsProofs.CharacterZeros
