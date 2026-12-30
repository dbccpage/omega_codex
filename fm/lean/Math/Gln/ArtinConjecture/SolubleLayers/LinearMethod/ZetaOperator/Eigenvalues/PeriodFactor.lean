import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaComparison
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.ZetaEigenvalues
open Z.K (cob cob_add cob_smul cob_zero cob_apply map_cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  {R δ δ' : Type} [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] (X : Frame Q K 𝒦) {𝒱 : Weight N} {w : AllEmbeddings 𝒦 → ℤ} {s : Bool} {f : Z.Form}
open Finset

def em (g : GQ) : AllEmbeddings 𝒦 := X.emb.symm (Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap K Qb)))

def cj (σ : AllEmbeddings 𝒦) : AllEmbeddings 𝒦 := X.emb.symm (ComplexEmbedding.conjugate (X.emb σ))

theorem involutive_conjEmbedding : Function.Involutive (cj X) := fun σ => by simp [cj]

theorem mem_type {σ} : σ ∈ type 𝒦 s ↔ side σ.2 = s := by simp [type]

theorem side_conjEmbedding (σ) : side (cj X σ).2 = !side σ.2 := Bool.eq_not_iff.2 fun e => by
  have : ComplexEmbedding.conjugate (Q.emb (side σ.2)) = Q.emb (side (cj X σ).2) := by
    rw [← X.emb_comp, ← X.emb_comp, cj, Equiv.apply_symm_apply]; rfl
  rw [e] at this
  generalize side σ.2 = s at this
  cases s
  · exact Q.imag (by simpa [Quad.emb, ComplexEmbedding.isReal_iff] using this.symm)
  · exact Q.imag (by simpa [Quad.emb, ComplexEmbedding.isReal_iff] using this)

theorem em_conj (g) : em X (Qb.conj * g) = cj X (em X g) := by
  simp only [em, cj, Equiv.apply_symm_apply]
  congr 1; ext x
  exact Qb.toComplex_conj _

theorem sum_type_conjEmbedding {A : Type} [AddCommMonoid A] (h : AllEmbeddings 𝒦 → A) : ∑ σ ∈ type 𝒦 s, h (cj X σ) = ∑ σ ∈ type 𝒦 (!s), h σ :=
  sum_bijective _ (involutive_conjEmbedding X).bijective (by simp [mem_type, side_conjEmbedding]) fun _ _ => rfl

include X in
theorem card_type (s) : #(type 𝒦 s) = Module.finrank ℚ K / 2 := by
  have a := sum_type_conjEmbedding X (s := s) fun _ => 1
  have b := card_add_card_compl (type 𝒦 s)
  rw [Fintype.card_congr X.emb, Embeddings.card, show (type 𝒦 s)ᶜ = type 𝒦 (!s) by ext; simp [mem_type, Bool.eq_not_iff]] at b
  rw [← card_eq_sum_ones, ← card_eq_sum_ones] at a
  omega

theorem em_bij {G : Subgroup GQ} (h : G = K.fixingSubgroup) : Function.Bijective fun σ : GQ ⧸ G => em X σ.out := by
  subst h
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨fun a b e => ?_, ?_⟩
  · rw [← a.out_eq, ← b.out_eq]
    refine QuotientGroup.eq.2 fun x => ?_
    rw [mul_smul, inv_smul_eq_iff]
    exact Qb.toC.injective (DFunLike.congr_fun (X.emb.symm.injective e) x).symm
  · rw [Nat.card_congr X.emb, Nat.card_eq_fintype_card (α := K →+* ℂ), Embeddings.card]
    exact (IntermediateField.finrank_eq_fixingSubgroup_index _ K).symm

theorem sum_le {n : ℕ} {a : Fin n → ℤ} (h : StrictAnti a) (l : ∀ i, a i ≤ 0) : (n.choose 2 : ℤ) + ∑ i, a i ≤ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (a := fun i => a i.succ + 1) ((h.comp_strictMono Fin.strictMono_succ).add_const 1) fun i => by
      have := h i.succ_pos; have := l 0; omega
    simp [sum_add_distrib, Fin.sum_univ_succ, Nat.choose_succ_succ] at this ⊢
    have := l 0; omega

theorem anti (𝒱 : Weight N) : StrictAnti 𝒱.wt := 𝒱.anti

variable (Q K 𝒱 w s) in
def kernelPeriod (Ω : ℂ_[p]) : ℂ_[p] :=
  Q.per Ω (low K N + ∑ σ ∈ type 𝒦 s, ∑ i, (𝒱.wt i + w σ)).toNat (-(low K N + ∑ σ ∈ type 𝒦 (!s), ∑ i, (𝒱.wt i + w σ))).toNat

variable (K 𝒱 w s) in
def gam : ℂ := (2 * Real.pi * Complex.I) ^ low K N * (∏ σ ∈ type 𝒦 s, 𝒱.fact (w σ) : ℕ)

variable {X} (pos : 0 < N) (crit : ∀ σ i, 1 ≤ 𝒱.wt i + w σ ↔ side σ.2 = s) (h : ArtinGalois.Z.HasWeights₂ f K fun σ i => 𝒱.wt i + w (X.emb.symm σ))
include h

theorem wt_eq (g) : f.wt g = univ.image fun i => 𝒱.wt i + w (em X g) := h.2.2 g

include crit

theorem critical : f.Critical {g | side (em X g).2 = s} := fun g => by simp [wt_eq h, crit]

include pos

theorem val_eq {Ω : ℂ_[p]} (h0 : Ω ≠ 0) (T) : Val Q.ι Ω f {g | ∀ w ∈ f.wt g, 1 ≤ w} T =
    (-1) ^ low K N * kernelPeriod Q K 𝒱 w s Ω * Q.ι (gam K 𝒱 w s) * Q.ι (f.bracket T ∅ 0) := by
  have : Nonempty (Fin N) := ⟨⟨0, pos⟩⟩
  have P1 (a : AllEmbeddings 𝒦 → ℂ_[p]) : ∏ᶠ (σ : GQ ⧸ f.G) (_ : σ.out ∈ {g | ∀ w ∈ f.wt g, 1 ≤ w}), a (em X σ.out) = ∏ σ ∈ type 𝒦 s, a σ := by
    rw [← finprod_mem_finset_eq_prod]
    exact finprod_eq_of_bijective _ (em_bij X h.1) fun σ => finprod_congr_Prop (by simp [wt_eq h, crit, mem_type]) fun _ => rfl
  have P2 (a : ℤ → ℂ_[p]) (g) : ∏ k ∈ f.wt g, a k = ∏ i, a (𝒱.wt i + w (em X g)) := by
    rw [wt_eq h, prod_image ((anti 𝒱).add_const _).injective.injOn]
  have zp {x : ℂ_[p]} (h : x ≠ 0) {I : Type} (t : Finset I) (n : I → ℤ) : ∏ i ∈ t, x ^ n i = x ^ ∑ i ∈ t, n i := by
    induction t using Finset.cons_induction <;> simp [zpow_add₀ h, *]
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (a := ∑ σ ∈ type 𝒦 s, ∑ i, (𝒱.wt i + w σ))
    (sum_nonneg fun σ m => sum_nonneg fun i _ => zero_le_one.trans ((crit σ i).2 (mem_type.1 m)))
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (a := -(low K N + ∑ σ ∈ type 𝒦 (!s), ∑ i, (𝒱.wt i + w σ))) <| by
    have := sum_nonpos (s := type 𝒦 (!s)) fun σ m => sum_le ((anti 𝒱).add_const (w σ)) fun i => by
      have := (crit σ i).not.2 (by simp [mem_type.1 m]); omega
    rw [sum_add_distrib, sum_const, card_type X, nsmul_eq_mul, mul_comm, ← Nat.cast_mul] at this
    exact neg_nonneg.2 this
  have t0 := (map_ne_zero Q.ι).2 Complex.two_pi_I_ne_zero
  simp only [Val, Z.Form.Val, Z.Form.Per, P2, em_conj, kernelPeriod, gam, Quad.per, hb]
  generalize 2 * Real.pi * Complex.I = t at t0 ⊢
  rw [P1 fun σ => ∏ i, (-1) ^ (𝒱.wt i + w (cj X σ)), P1 fun σ => (∏ i, ((𝒱.wt i + w σ - 1).toNat.factorial : ℂ_[p]) * Ω ^ (-(𝒱.wt i + w σ))) *
    ∏ i, (Q.ι t / Ω) ^ (-(𝒱.wt i + w (cj X σ)))]
  have e : ∑ σ ∈ type 𝒦 s, ∑ i, (𝒱.wt i + w (cj X σ)) = -(low K N + b : ℕ) := by rw [sum_type_conjEmbedding X fun σ => ∑ i, (𝒱.wt i + w σ)]; omega
  simp only [prod_mul_distrib, zp h0, zp (div_ne_zero t0 h0), zp (neg_ne_zero.2 one_ne_zero), sum_neg_distrib, ha, e, neg_neg, ← Nat.cast_add,
    Int.toNat_natCast]
  simp only [_root_.zpow_neg, zpow_natCast, map_mul, map_pow, map_natCast, map_prod, Weight.fact, Nat.cast_prod, map_neg, neg_pow (Q.ι t), div_pow]
  rw [← inv_pow, inv_neg_one]
  field_simp; ring

end ArtinSoluble.L.Op.ZetaEigenvalues
