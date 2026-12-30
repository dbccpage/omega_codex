import Gln.Functoriality.SmallRank.Statements.SatoTate.MeasureClassification
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.LeadingTermUnits
import Gln.Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.SeparatingDirection
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.DifferenceOperators
section
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace BasedRingLinearFunctional
variable {R B : Type} [CommRing R]

theorem add_expand (D : Dat R B) (f : R →+ ℤ) (y : R) :
    f y = (D.b.repr y).sum fun ρ c => c * f (D.b ρ) := by
  conv_lhs => rw [← D.b.linearCombination_repr y, Finsupp.linearCombination_apply]
  rw [Finsupp.sum, map_sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun ρ _ => by simp only [map_zsmul, smul_eq_mul]

theorem cs (L : R →+ ℤ) (θ : R →+* R) (h0 : ∀ x, 0 ≤ L (x * θ x)) (hs : ∀ z, L (θ z) = L z) (x : R) :
    L x ^ 2 ≤ L 1 * L (x * θ x) := by
  have key : ∀ s r : ℤ, 0 ≤ s ^ 2 * L 1 + 2 * s * r * L x + r ^ 2 * L (x * θ x) := fun s r => by
    have h := h0 ((s : R) + (r : R) * x)
    have e : ((s : R) + (r : R) * x) * θ ((s : R) + (r : R) * x) =
        (s ^ 2) • (1 : R) + (s * r) • x + (s * r) • θ x + (r ^ 2) • (x * θ x) := by
      simp only [map_add, map_mul, map_intCast, zsmul_eq_mul]
      push_cast
      ring
    rw [e] at h
    simp only [map_add, map_zsmul, hs, smul_eq_mul] at h
    linarith
  have hA : 0 ≤ L 1 := by simpa using h0 1
  have hC := h0 x
  rcases hC.eq_or_lt with hC0 | hC0
  · rw [← hC0]
    have h := key 1 (-(L 1 + 1) * L x)
    rw [← hC0] at h
    by_contra hB
    have hB1 : 1 ≤ L x ^ 2 := by
      have : L x ≠ 0 := fun e => hB (by simp [e])
      have := sq_pos_of_ne_zero (a := L x) this
      omega
    nlinarith
  · have h := key (L (x * θ x)) (-L x)
    have : L (x * θ x) * (L x ^ 2) ≤ L (x * θ x) * (L 1 * L (x * θ x)) := by nlinarith
    exact le_of_mul_le_mul_left this hC0

theorem main (hI : IpF) (D : Dat R B) (L : R →+ ℤ) (Cg : ℤ)
    (h0 : ∀ x, 0 ≤ L (x * D.θ x)) (hle : ∀ x, L (x * D.θ x) ≤ Cg * D.ip x x)
    (hs : ∀ z, L (D.θ z) = L z) (w : R) (hw : ∀ x, L (x * D.θ w) = Cg * D.ip x w)
    (hreg : ∀ r, r * w = 0 → r = 0) (z : R) : L z = Cg * D.b.repr z D.o := by
  obtain ⟨hθθ, hb, hsum, hsym, hmul, hadd, hsm, hpos, hdef⟩ := hI R B D
  have hfin : {ρ | L (D.b ρ) ≠ 0}.Finite := by
    by_contra hinf
    obtain ⟨S, hS, hc⟩ := Set.Infinite.exists_subset_card_eq hinf ((L 1 * Cg).toNat + 1)
    let c : B →₀ ℤ := Finsupp.onFinset S (fun ρ => if ρ ∈ S then L (D.b ρ) else 0) (by
      intro ρ h
      by_contra hρ
      exact h (if_neg hρ))
    have hcs : c.support ⊆ S := Finsupp.support_onFinset_subset
    have hcv : ∀ ρ ∈ S, c ρ = L (D.b ρ) := fun ρ h => by simp [c, h]
    let x : R := D.b.repr.symm c
    have hr : D.b.repr x = c := by simp [x]
    have hLx : L x = ∑ ρ ∈ S, L (D.b ρ) ^ 2 := by
      rw [add_expand D L x, hr, Finsupp.sum_of_support_subset c hcs _ (by simp)]
      exact Finset.sum_congr rfl fun ρ h => by rw [hcv ρ h, sq]
    have hip : D.ip x x = ∑ ρ ∈ S, L (D.b ρ) ^ 2 := by
      rw [hsum, hr, Finsupp.sum_of_support_subset c hcs _ (by simp)]
      exact Finset.sum_congr rfl fun ρ h => by rw [hcv ρ h, sq]
    have hcard : ((L 1 * Cg).toNat + 1 : ℤ) ≤ ∑ ρ ∈ S, L (D.b ρ) ^ 2 := by
      have : ∑ ρ ∈ S, (1 : ℤ) ≤ ∑ ρ ∈ S, L (D.b ρ) ^ 2 := Finset.sum_le_sum fun ρ h => by
        have h1 : L (D.b ρ) ≠ 0 := hS h
        have := sq_pos_of_ne_zero (a := L (D.b ρ)) h1
        omega
      simpa [hc] using this
    set t := ∑ ρ ∈ S, L (D.b ρ) ^ 2 with ht
    have hcs' := cs L D.θ h0 hs x
    rw [hLx] at hcs'
    have h1 := hle x
    rw [hip] at h1
    have hA : 0 ≤ L 1 := by simpa using h0 1
    have h2 : t ^ 2 ≤ L 1 * (Cg * t) := hcs'.trans (mul_le_mul_of_nonneg_left h1 hA)
    have hle' : L 1 * Cg ≤ (L 1 * Cg).toNat := Int.self_le_toNat _
    have hnn : (0 : ℤ) ≤ (L 1 * Cg).toNat := by positivity
    nlinarith
  let c : B →₀ ℤ := Finsupp.onFinset hfin.toFinset (fun ρ => L (D.b ρ)) (by
    intro ρ h
    simpa using h)
  let e : R := D.b.repr.symm c
  have hre : ∀ ρ, D.b.repr e ρ = L (D.b ρ) := fun ρ => by simp [e, c]
  have hip : ∀ y, D.ip e y = L y := fun y => by
    rw [hsym, hsum, add_expand D L y]
    exact Finsupp.sum_congr fun ρ _ => by rw [hre]
  have hew : ∀ x, D.ip (e * x) w = Cg * D.ip x w := fun x => by
    rw [hmul, hip, ← hs, map_mul, hθθ, hw]
  let v : R := D.θ e * w + (-Cg) • w
  have hv0 : ∀ x, D.ip x v = 0 := fun x => by
    rw [hsym, hadd, hsm, hsym, ← hmul, mul_comm x e, hew, hsym w x]
    ring
  have hv : v = 0 := hdef v (hv0 v)
  have hθe : D.θ e - (Cg : R) = 0 := hreg _ (by
    have : (D.θ e - (Cg : R)) * w = v := by simp only [v, zsmul_eq_mul]; push_cast; ring
    rw [this, hv])
  have he : e = (Cg : R) := by
    rw [← hθθ e, sub_eq_zero.1 hθe, map_intCast]
  rw [← hs, ← hip, he]
  have h1 : ((Cg : R)) = Cg • (1 : R) := by simp
  rw [h1, hsm]
  simp [Dat.ip, hθθ]
end BasedRingLinearFunctional
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace OneBlockSchurClassification
variable {n : ℕ}
theorem alt_one (blk : Fin n → ℕ) (h : ∀ i j, blk i = blk j) : alt blk = alt (fun _ => 0) := by
  have e : ∀ i j, (blk i = blk j) = True := fun i j => eq_true (h i j)
  funext μ; simp [alt, e]
theorem del_one (blk : Fin n → ℕ) (h : ∀ i j, blk i = blk j) : del blk = del (fun _ => 0) := by
  have e : ∀ i j, (blk i = blk j) = True := fun i j => eq_true (h i j)
  funext i; simp [del, e]
theorem dom_one (blk : Fin n → ℕ) (h : ∀ i j, blk i = blk j) : Dom blk = Dom (fun _ => 0) := by
  have e : ∀ i j, (blk i = blk j) = True := fun i j => eq_true (h i j)
  funext l; simp [Dom, e]
theorem isSch_one {R B : Type} [CommRing R] (D : Dat R B) (k : R →+* IntLaurentPolynomialRing n) (blk : Fin n → ℕ)
    (h : ∀ i j, blk i = blk j) (lam : B ≃ {l : W n // Dom blk l}) (hs : IsSch D k blk lam) :
    ∃ lam', IsSch D k (fun _ => 0) lam' := by
  have e := dom_one blk h
  refine ⟨lam.trans (Equiv.subtypeEquivRight fun l => by rw [e]), hs.1, hs.2.1, hs.2.2.1, fun ρ => ?_⟩
  have := hs.2.2.2 ρ
  rw [alt_one blk h, del_one blk h] at this
  simpa using this
end OneBlockSchurClassification
theorem cl_of (hfz : FinZ) (hdo : DifferenceOperatorStatement) (hdv : RootDvdOfSquareIntegrable) (hpo : Pol) (hq : QId) (hf1 : RootFactorsOfCofactor) (hfa : Fac) (hv : BlockVandermondeEqAlternant)
    (hal : AlternantProperties) (hdc : DominantWeightsConnected) (hsc : BlockSchurBasis) : SchurBlockClassification := by
  intro n R B _ D hn g hE hU
  obtain ⟨C, hC⟩ := hfz ipF R B D n g hn hE hU
  have hu : MemLp g.u 2 (dz n) := hE.2.2.1
  have hkπ : g.k D.π = e1 n := g.sh.2.1
  obtain ⟨N, K, P, hN, hP⟩ := hdo n C g.u hu fun j => by
    have := hC (D.π ^ j); simpa [map_pow, hkπ] using this
  have htw : ∃ ε γ, g.IsSignMonomialCocycle ε γ := by
    have : ∀ s : g.G, ∃ e : ℤ, ∃ γ : W n, (e = 1 ∨ e = -1) ∧ act s g.h = e • (laurentMonomial₃ γ * g.h) := by
      intro s
      obtain ⟨γ, h | h⟩ := hU.2 s s.2
      · exact ⟨1, γ, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, γ, Or.inr rfl, by simpa using h⟩
    choose e γ h using this
    exact ⟨e, γ, h⟩
  obtain ⟨a, ha⟩ := hpo hdv R B D n g hn hu htw ⟨N, K, P, hN, hP⟩
  have hQ := hq ipF R B D n g hn hE htw a ha
  obtain ⟨blk, hY, γ, hγ⟩ := hfa hf1 R B D n g hn htw a ha
  have hSD : IsStrictlyBlockDominant blk (del blk) := by
    have := ((hal n blk).1 0).mp (fun i j _ _ => le_rfl); simpa using this
  have hzz : laurentMonomial₃ γ * bar (laurentMonomial₃ γ) = (1 : IntLaurentPolynomialRing n) := by
    simp only [laurentMonomial₃, bar, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.single_mul_single, negAddMonoidHom_apply, add_neg_cancel, mul_one]; rfl
  have key : ∀ f : IntLaurentPolynomialRing n, (a * f * bar (a * f)).coeff 0 = (alt blk (del blk) * f * bar (alt blk (del blk) * f)).coeff 0 := by
    intro f
    rw [← hv n blk]
    have e : ∀ X : IntLaurentPolynomialRing n, laurentMonomial₃ γ * X * f * bar (laurentMonomial₃ γ * X * f) = (laurentMonomial₃ γ * bar (laurentMonomial₃ γ)) * (X * f * bar (X * f)) := by
      intro X; simp only [map_mul]; ring
    rcases hγ with h | h
    · rw [h, e, hzz, one_mul]
    · rw [h]; simp only [neg_mul, map_neg, mul_neg, neg_neg]; rw [e, hzz, one_mul]
  have hcard : (Nat.card g.G : ℤ) = cY blk := by
    have h1 := hQ 1 1
    have k1 := key 1
    simp only [map_one, mul_one] at h1 k1
    rw [k1] at h1
    have h2 := ((hal n blk).2.2.1 (del blk) hSD).2
    rw [h2] at h1
    have : D.ip 1 1 = 1 := by
      have := (ipF R B D).2.1 1 D.o; rw [← D.bo] at this ⊢; rw [this]; simp
    rw [this, mul_one] at h1; exact h1.symm
  obtain ⟨⟨lam, hlam⟩, hone⟩ := hsc hal hdc R B D n g.k blk hE.1 g.sh g.star
    (fun s x hs => g.inv s (hY s hs) x)
    (fun ρ => by
      rw [← key, hQ, (ipF R B D).2.1, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one, hcard])
  by_cases hπ : ∃ a, D.π = D.b a
  · obtain ⟨lam', h'⟩ := OneBlockSchurClassification.isSch_one D g.k blk (hone hπ) lam hlam
    exact ⟨fun _ => 0, lam', h', fun _ => rfl⟩
  · exact ⟨blk, lam, hlam, fun h => absurd h hπ⟩
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace SigmaOperatorIdentity
variable {n : ℕ}

def Tm (i j : Fin n) : W n →+ W n :=
  AddMonoidHom.mk' (fun w => w + w j • (er i - er j)) (fun a b => by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring)

theorem weightMerge_apply (i j : Fin n) (w : W n) : Tm i j w = w + w j • (er i - er j) := rfl

theorem Tm_apply_of_ne {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j) (w : W n) : Tm i j w k = w k := by
  simp [weightMerge_apply, er, hi, hj]

def sub (i j : Fin n) : IntLaurentPolynomialRing n →+* IntLaurentPolynomialRing n := AddMonoidAlgebra.mapDomainRingHom ℤ (Tm i j)

theorem subst_monomial_eq_weightMerge (i j : Fin n) (w : W n) : sub i j (laurentMonomial₃ w) = laurentMonomial₃ (Tm i j w) := by
  simp [sub, laurentMonomial₃]

theorem sub_l {i j : Fin n} (h : i ≠ j) : sub i j (laurentMonomial₃ (er i) - laurentMonomial₃ (er j)) = 0 := by
  rw [map_sub, subst_monomial_eq_weightMerge, subst_monomial_eq_weightMerge, sub_eq_zero]
  congr 1
  ext k
  simp [weightMerge_apply, er, Pi.single_apply, h.symm]

theorem coeff_sum' {ι : Type*} (S : Finset ι) (f : ι → IntLaurentPolynomialRing n) (p : W n) :
    (∑ s ∈ S, f s).coeff p = ∑ s ∈ S, (f s).coeff p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [Finset.sum_insert ha]

theorem coeff_smul_laurent_monomial (c : ℤ) (v p : W n) : (c • laurentMonomial₃ v).coeff p = if v = p then c else 0 := by
  rw [AddMonoidAlgebra.coeff_smul]
  simp only [Finsupp.smul_apply, coeff_laurentMonomial]
  split_ifs <;> simp

theorem coeff_sub_sum {ι : Type*} [Fintype ι] (i j : Fin n) (c : ι → ℤ) (w : ι → W n) (p : W n) :
    (sub i j (∑ s, c s • laurentMonomial₃ (w s))).coeff p = ∑ s, if Tm i j (w s) = p then c s else 0 := by
  rw [map_sum, coeff_sum']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul, subst_monomial_eq_weightMerge, coeff_smul_laurent_monomial]

def dd (i j : Fin n) : IntLaurentPolynomialRing n →+ IntLaurentPolynomialRing n :=
  AddMonoidHom.mk' (fun f => f.coeff.sum fun w c => (c * (w i - w j)) • laurentMonomial₃ w) (fun f g => by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by simp) (fun w c d => by simp [add_mul, add_smul]))

theorem dd_smul_monomial (i j : Fin n) (c : ℤ) (w : W n) :
    dd i j (c • laurentMonomial₃ w) = (c * (w i - w j)) • laurentMonomial₃ w := by
  have : (c • laurentMonomial₃ w : IntLaurentPolynomialRing n).coeff = Finsupp.single w c := by
    ext p
    rw [coeff_smul_laurent_monomial, Finsupp.single_apply]
  show Finsupp.sum (c • laurentMonomial₃ w : IntLaurentPolynomialRing n).coeff (fun w c => (c * (w i - w j)) • laurentMonomial₃ w) = _
  rw [this, Finsupp.sum_single_index (by simp)]

theorem laurentDerivation_mul (i j : Fin n) (f g : IntLaurentPolynomialRing n) :
    dd i j (f * g) = dd i j f * g + f * dd i j g := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simp
  | hadd f f' hf hf' => simp only [add_mul, map_add, hf, hf']; ring
  | hm v c =>
    induction g using IntLaurentPolynomialRing.ind with
    | h0 => simp
    | hadd g g' hg hg' => simp only [mul_add, map_add, hg, hg']; ring
    | hm w d =>
      have e : (c • laurentMonomial₃ v) * (d • laurentMonomial₃ w) = (c * d) • laurentMonomial₃ (v + w) := by
        rw [laurentMonomial_add, smul_mul_smul_comm]
      rw [e, dd_smul_monomial, dd_smul_monomial, dd_smul_monomial, laurentMonomial_add]
      simp only [zsmul_eq_mul, Pi.add_apply]
      push_cast
      ring

theorem subst_derivation_eq_zero_of_sq_dvd {i j : Fin n} (h : i ≠ j) {f : IntLaurentPolynomialRing n}
    (hf : (laurentMonomial₃ (er i) - laurentMonomial₃ (er j)) ^ 2 ∣ f) : sub i j (dd i j f) = 0 := by
  obtain ⟨q, rfl⟩ := hf
  rw [pow_two, mul_assoc, laurentDerivation_mul, laurentDerivation_mul]
  simp [sub_l h]

theorem perm_of_fix {i j : Fin n} (hij : i ≠ j) (s : Perm (Fin n))
    (hfix : ∀ x, x ≠ i → x ≠ j → s x = x) : s = 1 ∨ s = swap i j := by
  have hmem : ∀ x, (x = i ∨ x = j) → s x = i ∨ s x = j := by
    intro x hx
    by_contra hc
    simp only [not_or] at hc
    have := hfix (s x) hc.1 hc.2
    have e := s.injective this
    rcases hx with rfl | rfl
    · exact hc.1 e
    · exact hc.2 e
  rcases hmem i (Or.inl rfl) with h1 | h1
  · left
    have h2 : s j = j := by
      rcases hmem j (Or.inr rfl) with h | h
      · exact absurd (s.injective (h.trans h1.symm)) hij.symm
      · exact h
    ext x
    by_cases hi : x = i
    · simp [hi, h1]
    by_cases hj : x = j
    · simp [hj, h2]
    simp [hfix x hi hj]
  · right
    have h2 : s j = i := by
      rcases hmem j (Or.inr rfl) with h | h
      · exact h
      · exact absurd (s.injective (h.trans h1.symm)) hij.symm
    ext x
    by_cases hi : x = i
    · simp [hi, h1]
    by_cases hj : x = j
    · simp [hj, h2]
    rw [swap_apply_of_ne_of_ne hi hj, hfix x hi hj]

def bt (n : ℕ) (C : ℤ) : W n := fun k => (C + 1) * ((k : ℕ) : ℤ)

theorem permWeight_apply (s : Perm (Fin n)) (w : W n) (k : Fin n) : pw s w k = w (s.symm k) := rfl

theorem geom {i j : Fin n} (hij : i ≠ j) {C : ℤ} (hC : 0 ≤ C) (γ : W n) (hγ : ∀ k, |γ k| ≤ C)
    (s : Perm (Fin n)) (h : Tm i j (γ + pw s (bt n C)) = Tm i j (bt n C)) : s = 1 ∨ s = swap i j := by
  refine perm_of_fix hij s fun x hi hj => ?_
  have hx := congrFun h x
  rw [Tm_apply_of_ne hi hj, Tm_apply_of_ne hi hj] at hx
  simp only [Pi.add_apply, permWeight_apply, bt] at hx
  by_contra hne
  have hne' : s.symm x ≠ x := fun e => hne (by rw [Equiv.symm_apply_eq] at e; exact e.symm)
  have hd : (((s.symm x : Fin n) : ℕ) : ℤ) - ((x : ℕ) : ℤ) ≠ 0 := by
    intro e
    apply hne'
    apply Fin.ext
    omega
  have h1 : 1 ≤ |(((s.symm x : Fin n) : ℕ) : ℤ) - ((x : ℕ) : ℤ)| := Int.one_le_abs hd
  have h2 : γ x = -((C + 1) * ((((s.symm x : Fin n) : ℕ) : ℤ) - ((x : ℕ) : ℤ))) := by linarith
  have h3 := hγ x
  rw [h2, abs_neg, abs_mul, abs_of_pos (by linarith : (0 : ℤ) < C + 1)] at h3
  nlinarith

end SigmaOperatorIdentity
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace SigmaOperatorIdentity
section
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)

theorem tw_one {ε : g.G → ℤ} {γ : g.G → W n} (hT : g.IsSignMonomialCocycle ε γ) : ε 1 = 1 ∧ γ 1 = 0 := by
  have h := (hT 1).2
  have h1 : act ((1 : g.G) : Perm (Fin n)) g.h = g.h := by simp
  rw [h1] at h
  have e : ε 1 • laurentMonomial₃ (γ 1) = laurentMonomial₃ (0 : W n) := by
    have z0 : laurentMonomial₃ (0 : W n) = 1 := by simp [laurentMonomial₃, AddMonoidAlgebra.one_def]
    rw [z0]
    have : (ε 1 • laurentMonomial₃ (γ 1) - 1) * g.h = 0 := by
      rw [sub_mul, one_mul, smul_mul_assoc, ← h, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right g.h0)
  have c0 := congrArg (fun f : IntLaurentPolynomialRing n => f.coeff 0) e
  simp only [coeff_smul_laurent_monomial, coeff_laurentMonomial, if_true] at c0
  by_cases hg : γ 1 = 0
  · simp [hg] at c0
    exact ⟨c0, hg⟩
  · simp [hg] at c0

theorem sigma_eq {ε : g.G → ℤ} {γ : g.G → W n} (hT : g.IsSignMonomialCocycle ε γ) {a : IntLaurentPolynomialRing n} (ha : a * g.h = Del n ^ g.m)
    (β : W n) : a * g.Φ β = ∑ s : g.G, ε s • laurentMonomial₃ (γ s + pw s β) := by
  apply mul_left_cancel₀ g.h0
  calc g.h * (a * g.Φ β) = Del n ^ g.m * g.Φ β := by rw [← ha]; ring
    _ = ∑ s : g.G, act s (g.h * laurentMonomial₃ β) := g.hΦ β
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, (hT s).2, act_laurentMonomial, laurentMonomial_add]
      simp only [zsmul_eq_mul]
      ring

theorem main {ε : g.G → ℤ} {γ : g.G → W n} (hT : g.IsSignMonomialCocycle ε γ) {a : IntLaurentPolynomialRing n} (ha : a * g.h = Del n ^ g.m)
    {i j : Fin n} (hij : i ≠ j) :
    (laurentMonomial₃ (er i) - laurentMonomial₃ (er j) ∣ a → swap i j ∈ g.G) ∧ ¬ (laurentMonomial₃ (er i) - laurentMonomial₃ (er j)) ^ 2 ∣ a := by
  obtain ⟨e1, g1⟩ := tw_one g hT
  set C : ℤ := ∑ s : g.G, ∑ k, |γ s k| with hCdef
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hγ : ∀ s k, |γ s k| ≤ C := fun s k =>
    (Finset.single_le_sum (f := fun k => |γ s k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun s => ∑ k, |γ s k|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s))
  set β : W n := bt n C with hβ
  have hg : ∀ s : g.G, Tm i j (γ s + pw s β) = Tm i j β →
      (s : Perm (Fin n)) = 1 ∨ (s : Perm (Fin n)) = swap i j :=
    fun s h => geom hij hC0 (γ s) (hγ s) s h
  have w1 : γ 1 + pw ((1 : g.G) : Perm (Fin n)) β = β := by
    rw [g1, zero_add]; ext k; rfl
  have hs1 : laurentMonomial₃ (er i) - laurentMonomial₃ (er j) ∣ a → sub i j (∑ s : g.G, ε s • laurentMonomial₃ (γ s + pw s β)) = 0 := by
    rintro ⟨q, rfl⟩
    rw [← sigma_eq g hT ha, map_mul, map_mul, sub_l hij]; simp
  have part1 : laurentMonomial₃ (er i) - laurentMonomial₃ (er j) ∣ a → swap i j ∈ g.G := by
    intro hl
    by_contra hs
    have c := congrArg (fun f : IntLaurentPolynomialRing n => f.coeff (Tm i j β)) (hs1 hl)
    simp only [coeff_sub_sum] at c
    rw [Finset.sum_eq_single (1 : g.G)] at c
    · rw [w1, if_pos rfl, e1] at c
      simp at c
    · intro b _ hb
      split_ifs with h
      · rcases hg b h with h' | h'
        · exact absurd (Subtype.ext h') hb
        · exact absurd (h' ▸ b.2) hs
      · rfl
    · simp
  refine ⟨part1, fun hsq => ?_⟩
  have hl : laurentMonomial₃ (er i) - laurentMonomial₃ (er j) ∣ a := dvd_trans (dvd_pow_self _ two_ne_zero) hsq
  set t : g.G := ⟨swap i j, part1 hl⟩ with ht
  have hne : (1 : g.G) ≠ t := by
    intro e
    have := congrArg (fun s : g.G => (s : Perm (Fin n)) i) e
    simp [ht] at this
    exact hij this
  have h0 : ∀ {F : g.G → ℤ}, ∀ s ∈ (Finset.univ : Finset g.G), s ≠ 1 ∧ s ≠ t →
      (if Tm i j (γ s + pw s β) = Tm i j β then F s else 0) = 0 := by
    intro F s _ hs
    split_ifs with h
    · rcases hg s h with h' | h'
      · exact absurd (Subtype.ext h') hs.1
      · exact absurd (Subtype.ext h') hs.2
    · rfl
  have c1 := congrArg (fun f : IntLaurentPolynomialRing n => f.coeff (Tm i j β)) (hs1 hl)
  simp only [coeff_sub_sum] at c1
  rw [Finset.sum_eq_add (1 : g.G) t hne h0 (by simp) (by simp), w1, if_pos rfl, e1] at c1
  have hwt : Tm i j (γ t + pw t β) = Tm i j β ∧ ε t = -1 := by
    by_cases h : Tm i j (γ t + pw t β) = Tm i j β
    · rw [if_pos h] at c1; exact ⟨h, by simp at c1; linarith⟩
    · rw [if_neg h] at c1; simp at c1
  have hd : sub i j (dd i j (a * g.Φ β)) = 0 := subst_derivation_eq_zero_of_sq_dvd hij (dvd_mul_of_dvd_left hsq _)
  rw [sigma_eq g hT ha, map_sum] at hd
  simp only [dd_smul_monomial] at hd
  have c2 := congrArg (fun f : IntLaurentPolynomialRing n => f.coeff (Tm i j β)) hd
  simp only [coeff_sub_sum] at c2
  rw [Finset.sum_eq_add (1 : g.G) t hne h0 (by simp) (by simp), w1, if_pos rfl, e1,
    if_pos hwt.1, hwt.2] at c2
  have pti : pw (t : Perm (Fin n)) β i = β j := by simp [ht]
  have ptj : pw (t : Perm (Fin n)) β j = β i := by simp [ht]
  simp only [Pi.add_apply, pti, ptj] at c2
  have hbij : β i - β j = (C + 1) * (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) := by
    simp only [hβ, bt]; ring
  have hd1 : 1 ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := by
    apply Int.one_le_abs
    intro e; apply hij; apply Fin.ext; omega
  have key : 2 * ((C + 1) * (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))) = γ t i - γ t j := by
    rw [← hbij]; simp at c2; linarith
  have k2 := congrArg abs key
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2),
    abs_of_pos (by linarith : (0 : ℤ) < C + 1)] at k2
  have k3 : |γ t i - γ t j| ≤ 2 * C := (abs_sub _ _).trans (by linarith [hγ t i, hγ t j])
  nlinarith
end
end SigmaOperatorIdentity

theorem rootFactorsOfCofactor_holds : RootFactorsOfCofactor := by
  intro R B _ D n g _ hex a ha i j hij
  obtain ⟨ε, γ, hT⟩ := hex
  exact SigmaOperatorIdentity.main g hT ha hij

end SchurFunctorLifts

end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace FiniteShiftCoefficients
variable {n : ℕ}

theorem exists_bd (h : IntLaurentPolynomialRing n) : ∃ K : ℕ, ∀ a a', h.coeff a ≠ 0 → h.coeff a' ≠ 0 → ∀ i j : Fin n,
    |a i - a' j| < (K : ℤ) := by
  refine ⟨1 + ∑ p ∈ h.coeff.support ×ˢ h.coeff.support, ∑ q : Fin n × Fin n,
    (p.1 q.1 - p.2 q.2).natAbs, fun a a' ha ha' i j => ?_⟩
  have h1 : (a i - a' j).natAbs ≤ ∑ q : Fin n × Fin n, (a q.1 - a' q.2).natAbs :=
    Finset.single_le_sum (f := fun q : Fin n × Fin n => (a q.1 - a' q.2).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))
  have h2 : ∑ q : Fin n × Fin n, (a q.1 - a' q.2).natAbs ≤
      ∑ p ∈ h.coeff.support ×ˢ h.coeff.support, ∑ q : Fin n × Fin n, (p.1 q.1 - p.2 q.2).natAbs :=
    have hm : (a, a') ∈ h.coeff.support ×ˢ h.coeff.support :=
      Finset.mem_product.2 ⟨Finsupp.mem_support_iff.2 ha, Finsupp.mem_support_iff.2 ha'⟩
    Finset.single_le_sum
      (f := fun p : W n × W n => ∑ q : Fin n × Fin n, (p.1 q.1 - p.2 q.2).natAbs)
      (fun _ _ => Nat.zero_le _) hm
  have h3 : |a i - a' j| = ((a i - a' j).natAbs : ℤ) := Int.abs_eq_natAbs _
  rw [h3]
  exact Int.ofNat_lt.2 (Nat.lt_one_add_iff.2 (h1.trans h2))

theorem coeff_term {h : IntLaurentPolynomialRing n} {K : ℕ}
    (hK : ∀ a a', h.coeff a ≠ 0 → h.coeff a' ≠ 0 → ∀ i j : Fin n, |a i - a' j| < (K : ℤ))
    {s : Perm (Fin n)} (hs : s ≠ 1) {β : W n} (hf : ∀ i j, i ≠ j → (K : ℤ) ≤ |β i - β j|)
    {a : W n} (ha : h.coeff a ≠ 0) : (act s (h * laurentMonomial₃ β)).coeff (a + β) = 0 := by
  rw [coeff_act, mul_comm, coeff_laurentMonomial_mul]
  by_contra hc
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ i := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    exact hs (Equiv.ext hn)
  have h1 := hK _ _ hc ha i (s i)
  have h2 := hf (s i) i hi
  have h3 : (pw s⁻¹ (a + β) - β) i - a (s i) = β (s i) - β i := by
    simp only [Pi.sub_apply, permWeight_apply₂, inv_inv, Pi.add_apply]
    ring
  rw [h3] at h1
  omega

variable {R B : Type} [CommRing R] {D : Dat R B}

theorem coeff_far (g : Gal D n) {K : ℕ}
    (hK : ∀ a a', g.h.coeff a ≠ 0 → g.h.coeff a' ≠ 0 → ∀ i j : Fin n, |a i - a' j| < (K : ℤ))
    {β : W n} (hf : ∀ i j, i ≠ j → (K : ℤ) ≤ |β i - β j|) {a : W n} (ha : g.h.coeff a ≠ 0) :
    (Del n ^ g.m * g.Φ β).coeff (a + β) = g.h.coeff a := by
  rw [g.hΦ β, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single (1 : g.G)]
  · rw [Subgroup.coe_one, act_one, mul_comm, coeff_laurentMonomial_mul, add_sub_cancel_right]
  · intro s _ hs
    exact coeff_term hK (fun e => hs (Subtype.ext e)) hf ha
  · intro hn
    exact absurd (Finset.mem_univ _) hn

theorem finite_shift (Q : IntLaurentPolynomialRing n) (a : W n) : {β : W n | Q.coeff (a + β) ≠ 0}.Finite := by
  have h := (Q.coeff.support.finite_toSet).preimage
    (f := fun β : W n => a + β) (fun x _ y _ e => add_left_cancel e)
  refine h.subset fun β hβ => ?_
  exact Finsupp.mem_support_iff.2 hβ

end FiniteShiftCoefficients

open FiniteShiftCoefficients in
theorem finZ : FinZ := by
  intro hI R B _ D n g _ hE hU
  obtain ⟨C0, hC⟩ := hU.1
  obtain ⟨a0, ha0⟩ := exists_coeff_ne g.h0
  obtain ⟨K, hK⟩ := exists_bd g.h
  have hip := (hI R B D).2.1
  refine ⟨max C0.toNat K, fun x => ?_⟩
  have e3 := hE.2.2.2.2 x
  have farC : ∀ β : W n, Far (max C0.toNat K) β → ∀ i j, i ≠ j → C0 ≤ |β i - β j| := by
    intro β hβ i j hij
    have h1 := hβ i j hij
    have h2 : ((C0.toNat : ℕ) : ℤ) ≤ ((max C0.toNat K : ℕ) : ℤ) := by exact_mod_cast le_max_left _ _
    have h3 := Int.self_le_toNat C0
    omega
  have farK : ∀ β : W n, Far (max C0.toNat K) β → ∀ i j, i ≠ j → (K : ℤ) ≤ |β i - β j| := by
    intro β hβ i j hij
    have h1 := hβ i j hij
    have h2 : (K : ℤ) ≤ ((max C0.toNat K : ℕ) : ℤ) := by exact_mod_cast le_max_right _ _
    omega
  have hneg : ∀ ρ, D.ip x (-D.b ρ) = -D.b.repr x ρ := by
    intro ρ
    rw [← hip x ρ]
    simp [Dat.ip]
  have key : ∀ β : W n, Far (max C0.toNat K) β → ∃ ρ,
      (g.k (D.b ρ) = g.Φ β ∧ fc (fun t => ev t (g.k x) * g.u t) β = ((D.b.repr x ρ : ℤ) : ℂ)) ∨
      (g.k (D.b ρ) = -g.Φ β ∧ fc (fun t => ev t (g.k x) * g.u t) β = ((-D.b.repr x ρ : ℤ) : ℂ)) := by
    intro β hβ
    obtain ⟨ρ, h | h⟩ := hC β (farC β hβ)
    · exact ⟨ρ, Or.inl ⟨h, by rw [← e3 _ _ h, hip]⟩⟩
    · refine ⟨ρ, Or.inr ⟨h, ?_⟩⟩
      have h' : g.k (-D.b ρ) = g.Φ β := by rw [map_neg, h, neg_neg]
      rw [← e3 _ _ h', hneg]
  refine ⟨fun β hβ => ?_, ?_⟩
  · obtain ⟨ρ, ⟨-, h⟩ | ⟨-, h⟩⟩ := key β hβ
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  · refine (Set.Finite.biUnion (D.b.repr x).support.finite_toSet fun ρ _ =>
      (finite_shift (Del n ^ g.m * g.k (D.b ρ)) a0).union
        (finite_shift (Del n ^ g.m * -g.k (D.b ρ)) a0)).subset ?_
    rintro β ⟨hβ, hne⟩
    have hc := coeff_far g hK (farK β hβ) ha0
    obtain ⟨ρ, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := key β hβ
    · have hr : D.b.repr x ρ ≠ 0 := fun e => hne (by rw [h2, e]; simp)
      refine Set.mem_biUnion (Finsupp.mem_support_iff.2 hr) (Or.inl ?_)
      show (Del n ^ g.m * g.k (D.b ρ)).coeff (a0 + β) ≠ 0
      rw [h1, hc]
      exact ha0
    · have hr : D.b.repr x ρ ≠ 0 := fun e => hne (by rw [h2, e]; simp)
      refine Set.mem_biUnion (Finsupp.mem_support_iff.2 hr) (Or.inr ?_)
      show (Del n ^ g.m * -g.k (D.b ρ)).coeff (a0 + β) ≠ 0
      rw [h1, neg_neg, hc]
      exact ha0

end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace WeightVertexSupport
open LexLeadingExponent
variable {n : ℕ} {blk : Fin n → ℕ}

theorem cs {ι : Type} (s : Finset ι) (f : ι → IntLaurentPolynomialRing n) (w : W n) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

theorem unitWeight_inj {a b : Fin n} (h : er a = er b) : a = b := by
  by_contra hne
  have := congrFun h a
  simp [er, hne] at this

theorem s_dominant_dom {μ : W n} (h : IsStrictlyBlockDominant blk μ) : Dom blk μ := by
  intro i j hij hb
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · exact (h i j hlt hb).le

theorem dom_add {μ : W n} (h : IsStrictlyBlockDominant blk μ) (r : Fin n) : Dom blk (μ + er r) := by
  intro i j hij hb
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · have := h i j hlt hb
    simp only [Pi.add_apply, er, Pi.single_apply]
    split_ifs <;> omega

theorem dom_sub {μ : W n} (h : IsStrictlyBlockDominant blk μ) (r : Fin n) : Dom blk (μ - er r) := by
  intro i j hij hb
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · have := h i j hlt hb
    simp only [Pi.sub_apply, er, Pi.single_apply]
    split_ifs <;> omega

theorem alt_inj (hA : AlternantProperties) {μ ν : W n} (hμ : IsStrictlyBlockDominant blk μ) (hν : IsStrictlyBlockDominant blk ν)
    (h : alt blk μ = alt blk ν) : μ = ν := by
  have h1 := (hA n blk).2.2.2.1 μ ν (s_dominant_dom hμ) hν
  have h2 := (hA n blk).2.2.2.1 ν ν (s_dominant_dom hν) hν
  rw [h, h2] at h1
  by_contra hne
  simp [hne] at h1

theorem coeff_add_sum (hA : AlternantProperties) {μ : W n} (hμ : IsStrictlyBlockDominant blk μ) (r : Fin n) (hν : IsStrictlyBlockDominant blk (μ + er r)) :
    (∑ r', alt blk (μ + er r')).coeff (μ + er r) = 1 := by
  rw [cs]
  simp only [(hA n blk).2.2.2.1 _ _ (dom_add hμ _) hν]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (unitWeight_inj (add_left_cancel h))
  · simp

theorem coeff_sub_sum (hA : AlternantProperties) {μ : W n} (hμ : IsStrictlyBlockDominant blk μ) (r : Fin n) (hν : IsStrictlyBlockDominant blk (μ - er r)) :
    (∑ r', alt blk (μ - er r')).coeff (μ - er r) = 1 := by
  rw [cs]
  simp only [(hA n blk).2.2.2.1 _ _ (dom_sub hμ _) hν]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (unitWeight_inj (sub_right_injective h))
  · simp

theorem s_dominant_del (hA : AlternantProperties) : IsStrictlyBlockDominant blk (del blk) := by
  have := ((hA n blk).1 0).1 (fun _ _ _ _ => le_refl _)
  simpa using this

theorem exists_first (i : Fin n) : ∃ r, blk r = blk i ∧ ∀ x, blk x = blk i → r ≤ x := by
  obtain ⟨r, hr, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun x => blk x = blk i) id
    ⟨i, by simp⟩
  refine ⟨r, (Finset.mem_filter.1 hr).2, fun x hx => hm x (by simp [hx])⟩

theorem s_dominant_first (hA : AlternantProperties) {r : Fin n} (hr : ∀ x, blk x = blk r → r ≤ x) :
    IsStrictlyBlockDominant blk (del blk + er r) := by
  intro i j hij hb
  have h := s_dominant_del (blk := blk) hA i j hij hb
  have hjr : j ≠ r := by
    rintro rfl
    exact absurd (hr i hb) (not_le.2 hij)
  simp only [Pi.add_apply, er, Pi.single_apply, if_neg hjr]
  split_ifs <;> omega

section
variable {R B : Type} [CommRing R] {D : Dat R B} {k : R →+* IntLaurentPolynomialRing n}

theorem vertex (hA : AlternantProperties) (hSh : D.Sh k)
    (hinv : ∀ (s : Perm (Fin n)) x, (∀ i, blk (s i) = blk i) → act s (k x) = k x)
    (hnorm : ∀ ρ, (alt blk (del blk) * k (D.b ρ) * bar (alt blk (del blk) * k (D.b ρ))).coeff 0 = cY blk)
    (ρ : B) : ∃ μ, IsStrictlyBlockDominant blk μ ∧ alt blk (del blk) * k (D.b ρ) = alt blk μ := by
  have hd : IsStrictlyBlockDominant blk (del blk) := s_dominant_del hA
  have hlead := ((hA n blk).2.2.1 _ hd).1
  have hanti : ∀ s : Perm (Fin n), (∀ i, blk (s i) = blk i) →
      act s (alt blk (del blk) * k (D.b ρ)) = (s.sign : ℤ) • (alt blk (del blk) * k (D.b ρ)) := by
    intro s hs
    rw [map_mul, (hA n blk).2.1 _ s hs, hinv s _ hs, smul_mul_assoc]
  obtain ⟨μ, hμ, h⟩ := (hA n blk).2.2.2.2.2 _ hanti (hnorm ρ)
  refine ⟨μ, hμ, ?_⟩
  rcases h with h | h
  · exact h
  exfalso
  set g := alt blk (del blk) * k (D.b ρ) with hg
  have hkn := (hSh.1 ρ).1
  have hk0 := (hSh.1 ρ).2
  have hA0 : alt blk (del blk) ≠ 0 := by
    intro h0
    have := hlead.1
    rw [h0] at this
    simp at this
  have hg0 : g ≠ 0 := mul_ne_zero hA0 hk0
  have hlc : 0 < lc g := by
    rw [hg, lc_mul, ((lead_iff _ _).1 hlead).2, one_mul, lc_eq hk0]
    exact lt_of_le_of_ne (hkn _) (coeff_leadingExp_ne_zero hk0).symm
  have hs : alt blk μ + g = 0 := by rw [h]; simp
  have hcf : ∀ w, (alt blk μ).coeff w = - g.coeff w := by
    intro w
    have := congrArg (fun f : IntLaurentPolynomialRing n => f.coeff w) hs
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at this
    omega
  have hL := (hA n blk).2.2.1 _ hμ
  have h1 : toLex μ ≤ ld g := le_leadingExp_of_coeff_ne_zero (w := μ) (by
    intro h0
    have := hcf μ
    rw [hL.1.1, h0] at this
    omega)
  have h2 : ld g ≤ toLex μ := by
    have := hL.1.2 (ofLex (ld g)) (by
      rw [hcf, ← lc_eq hg0]; omega)
    simpa using this
  have h3 : ofLex (ld g) = μ := by
    rw [le_antisymm h2 h1]; rfl
  have := hcf μ
  rw [hL.1.1, ← h3, ← lc_eq hg0] at this
  omega

theorem hit (hA : AlternantProperties) {L : B → W n} (hL : ∀ ρ, IsStrictlyBlockDominant blk (L ρ))
    (hV : ∀ ρ, alt blk (del blk) * k (D.b ρ) = alt blk (L ρ)) {ν : W n} (hν : IsStrictlyBlockDominant blk ν) (x : R)
    (hx : (alt blk (del blk) * k x).coeff ν ≠ 0) : ∃ c, L c = ν := by
  by_contra hno
  have hno : ∀ c, L c ≠ ν := fun c hc => hno ⟨c, hc⟩
  refine hx ?_
  clear hx
  have hm : x ∈ Submodule.span ℤ (Set.range D.b) := by
    rw [D.b.span_eq]; trivial
  induction hm using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, rfl⟩ := hy
    rw [hV, (hA n blk).2.2.2.1 _ _ (s_dominant_dom (hL c)) hν, if_neg (hno c)]
  | zero => simp
  | add y z _ _ ihy ihz =>
    rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihy, ihz, add_zero]
  | smul c y _ ih =>
    rw [map_zsmul, mul_smul_comm, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, ih, smul_zero]
end
end WeightVertexSupport
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
open WeightVertexSupport

theorem blockSchurBasis_holds : BlockSchurBasis := by
  intro hA hC R B _ D n k blk hk hSh hstar hinv hnorm
  have hd : IsStrictlyBlockDominant blk (del blk) := s_dominant_del hA
  choose L hL hV using vertex (D := D) (k := k) (blk := blk) hA hSh hinv hnorm
  have hsd : ∀ l, Dom blk l → IsStrictlyBlockDominant blk (l + del blk) := fun l hl => ((hA n blk).1 l).1 hl
  have hA0 : alt blk (del blk) ≠ 0 := by
    intro h0
    have := ((hA n blk).2.2.1 _ hd).1.1
    rw [h0] at this
    simp at this
  have hkπ : k D.π = e1 n := hSh.2.1
  have hkθ : k (D.θ D.π) = bar (e1 n) := hSh.2.2
  have hq : ∀ l, Dom blk l → ∃ ρ, L ρ = l + del blk := by
    refine hC n blk (fun l => ∃ ρ, L ρ = l + del blk) ⟨D.o, ?_⟩ ?_
    · rw [zero_add]
      refine alt_inj hA (hL _) hd ?_
      rw [← hV, D.bo, map_one, mul_one]
    · rintro l r hl ⟨ρ, hρ⟩
      have hs : IsStrictlyBlockDominant blk (l + del blk) := hρ ▸ hL ρ
      constructor
      · intro hD
        have e : l + er r + del blk = l + del blk + er r := by abel
        have hν := hsd _ hD
        rw [e] at hν
        rw [e]
        refine hit (D := D) (k := k) hA hL hV hν (D.π * D.b ρ) ?_
        have : alt blk (del blk) * k (D.π * D.b ρ) = ∑ r', alt blk (l + del blk + er r') := by
          rw [map_mul, hkπ, mul_left_comm, hV, hρ, ((hA n blk).2.2.2.2.1 _).1]
        rw [this, coeff_add_sum hA hs r hν]
        exact one_ne_zero
      · intro hD
        have e : l - er r + del blk = l + del blk - er r := by abel
        have hν := hsd _ hD
        rw [e] at hν
        rw [e]
        refine hit (D := D) (k := k) hA hL hV hν (D.θ D.π * D.b ρ) ?_
        have : alt blk (del blk) * k (D.θ D.π * D.b ρ) = ∑ r', alt blk (l + del blk - er r') := by
          rw [map_mul, hkθ, mul_left_comm, hV, hρ, ((hA n blk).2.2.2.2.1 _).2]
        rw [this, coeff_sub_sum hA hs r hν]
        exact one_ne_zero
  have hdom : ∀ ρ, Dom blk (L ρ - del blk) := fun ρ =>
    ((hA n blk).1 _).2 (by simpa using hL ρ)
  have hinj : Function.Injective fun ρ => (⟨L ρ - del blk, hdom ρ⟩ : {l : W n // Dom blk l}) := by
    intro a c h
    have h1 : L a = L c := by simpa using congrArg Subtype.val h
    have h2 : alt blk (del blk) * k (D.b a) = alt blk (del blk) * k (D.b c) := by
      rw [hV, hV, h1]
    exact D.b.injective (hk (mul_left_cancel₀ hA0 h2))
  have hsurj : Function.Surjective fun ρ => (⟨L ρ - del blk, hdom ρ⟩ : {l : W n // Dom blk l}) := by
    rintro ⟨l, hl⟩
    obtain ⟨ρ, hρ⟩ := hq l hl
    exact ⟨ρ, Subtype.ext (by simp [hρ])⟩
  refine ⟨⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, hk, hSh, hstar, fun ρ => ?_⟩, ?_⟩
  · rw [mul_comm, hV]
    exact congrArg (alt blk) (sub_add_cancel (L ρ) (del blk)).symm
  · rintro ⟨a, ha⟩ i j
    have key : ∀ i, ∃ r, blk r = blk i ∧ L a = del blk + er r := by
      intro i
      obtain ⟨r, hr, hm⟩ := exists_first (blk := blk) i
      refine ⟨r, hr, ?_⟩
      have hν : IsStrictlyBlockDominant blk (del blk + er r) := s_dominant_first hA (fun x hx => hm x (hx.trans hr))
      have h1 := (hA n blk).2.2.2.1 _ _ (s_dominant_dom (hL a)) hν
      have h2 : alt blk (L a) = ∑ r', alt blk (del blk + er r') := by
        rw [← hV, ← ha, hkπ, mul_comm, ((hA n blk).2.2.2.2.1 _).1]
      rw [h2, coeff_add_sum hA hd r hν] at h1
      by_contra hne
      simp [hne] at h1
    obtain ⟨r, hr, e⟩ := key i
    obtain ⟨r', hr', e'⟩ := key j
    have : r = r' := unitWeight_inj (add_left_cancel (e.symm.trans e'))
    rw [← hr, ← hr', this]

end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace SymmetricDivisorYoungSubgroup
variable {n : ℕ}

abbrev l (i j : Fin n) : IntLaurentPolynomialRing n := laurentMonomial₃ (er i) - laurentMonomial₃ (er j)

theorem dvd_symm' {i j : Fin n} {a : IntLaurentPolynomialRing n} (h : l i j ∣ a) : l j i ∣ a := by
  have : l j i = - l i j := by simp [l]
  rw [this]; exact neg_dvd.2 h

theorem prod_dvd (a : IntLaurentPolynomialRing n) (T : Finset (Fin n × Fin n))
    (hT : ∀ p ∈ T, p.1 < p.2 ∧ l p.1 p.2 ∣ a) : ∏ p ∈ T, l p.1 p.2 ∣ a := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    obtain ⟨c, hc⟩ := ih fun p hp => hT p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hx]
    have hx1 := hT x (Finset.mem_insert_self _ _)
    have hxp : Prime (l x.1 x.2) := prime_variable_sub hx1.1.ne
    have hnd : ¬ l x.1 x.2 ∣ ∏ p ∈ T, l p.1 p.2 := by
      intro h
      obtain ⟨q, hq, hd⟩ := (Prime.dvd_finsetProd_iff hxp _).1 h
      have hq1 := hT q (Finset.mem_insert_of_mem hq)
      have has := (hxp.dvd_prime_iff_associated (prime_variable_sub hq1.1.ne)).1 hd
      refine not_associated_variable_sub hx1.1.ne hq1.1.ne ?_ ?_ has
      · rintro ⟨h1, h2⟩
        exact hx (by rwa [show x = q from Prod.ext h1 h2])
      · rintro ⟨h1, h2⟩
        have e1 := hx1.1
        have e2 := hq1.1
        rw [h1, h2] at e1
        exact lt_asymm e1 e2
    have hcd : l x.1 x.2 ∣ c :=
      (hxp.dvd_or_dvd (hc ▸ hx1.2)).resolve_left hnd
    obtain ⟨d, rfl⟩ := hcd
    exact ⟨d, by rw [hc]; ring⟩

def DividingRootPairs (a : IntLaurentPolynomialRing n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ l p.1 p.2 ∣ a

theorem factor {a : IntLaurentPolynomialRing n} {m : ℕ} (hd : a ∣ Del n ^ m)
    (hsq : ∀ i j : Fin n, i ≠ j → ¬ (l i j) ^ 2 ∣ a) :
    ∃ γ, a = laurentMonomial₃ γ * ∏ p ∈ DividingRootPairs a, l p.1 p.2 ∨ a = -(laurentMonomial₃ γ * ∏ p ∈ DividingRootPairs a, l p.1 p.2) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact pow_ne_zero _ Del_ne_zero (zero_dvd_iff.1 hd)
  obtain ⟨b, hb⟩ := prod_dvd a (DividingRootPairs a) (fun p hp => (Finset.mem_filter.1 hp).2)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact ha0 (by simpa using hb)
  have hu : IsUnit b := by
    by_contra hnu
    obtain ⟨p, hp, hpb⟩ := WfDvdMonoid.exists_irreducible_factor hnu hb0
    have hpp : Prime p := hp.prime
    have hba : b ∣ a := Dvd.intro_left _ hb.symm
    have h1 : p ∣ ∏ q ∈ (Finset.univ : Finset (Fin n)).offDiag, l q.1 q.2 :=
      hpp.dvd_of_dvd_pow ((hpb.trans hba).trans hd)
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp _).1 h1
    have hq' := (Finset.mem_offDiag.1 hq).2.2
    have has := (hpp.dvd_prime_iff_associated (prime_variable_sub hq')).1 hpq
    have hqb : l q.1 q.2 ∣ b := has.symm.dvd.trans hpb
    have key : ∀ i j : Fin n, i < j → l i j ∣ b → False := by
      intro i j hij hdb
      have hda : l i j ∣ a := hdb.trans hba
      have hmem : (i, j) ∈ DividingRootPairs a := by simp [DividingRootPairs, hij, hda]
      have h2 : l i j ∣ ∏ p ∈ DividingRootPairs a, l p.1 p.2 :=
        (Prime.dvd_finsetProd_iff (prime_variable_sub hij.ne) _).2 ⟨(i, j), hmem, dvd_rfl⟩
      have h3 : l i j ^ 2 ∣ (∏ p ∈ DividingRootPairs a, l p.1 p.2) * b := by
        rw [sq]; exact mul_dvd_mul h2 hdb
      exact hsq i j hij.ne (hb ▸ h3)
    rcases lt_or_gt_of_ne hq' with h | h
    · exact key _ _ h hqb
    · exact key _ _ h (dvd_symm' hqb)
  obtain ⟨w, rfl | rfl⟩ := isUnit_iff.1 hu
  · exact ⟨w, Or.inl (hb.trans (mul_comm _ _))⟩
  · exact ⟨w, Or.inr (hb.trans (by rw [mul_neg, mul_comm]))⟩

def rel (a : IntLaurentPolynomialRing n) (i j : Fin n) : Prop := i = j ∨ l i j ∣ a

theorem rel_equiv {a : IntLaurentPolynomialRing n}
    (htr : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → l i j ∣ a → l j k ∣ a → l i k ∣ a) :
    Equivalence (rel a) := by
  refine ⟨fun i => Or.inl rfl, ?_, ?_⟩
  · rintro i j (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (dvd_symm' h)
  · intro i j k h1 h2
    rcases h1 with rfl | h1
    · exact h2
    rcases h2 with rfl | h2
    · exact Or.inr h1
    by_cases hij : i = j
    · subst hij; exact Or.inr h2
    by_cases hjk : j = k
    · subst hjk; exact Or.inr h1
    by_cases hik : i = k
    · exact Or.inl hik
    exact Or.inr (htr i j k hij hjk hik h1 h2)

def blk (a : IntLaurentPolynomialRing n) (i : Fin n) : ℕ := Encodable.encode (Finset.univ.filter (rel a i))

theorem blk_eq_iff {a : IntLaurentPolynomialRing n} (he : Equivalence (rel a)) (i j : Fin n) :
    blk a i = blk a j ↔ rel a i j := by
  constructor
  · intro h
    have h1 := Encodable.encode_injective h
    have h2 : j ∈ Finset.univ.filter (rel a i) := by
      rw [h1]; simpa using he.refl j
    simpa using h2
  · intro h
    unfold blk
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h' => he.trans (he.symm h) h', fun h' => he.trans h h'⟩

theorem young (G : Subgroup (Perm (Fin n))) (b : Fin n → ℕ)
    (hsw : ∀ i j, i ≠ j → b i = b j → swap i j ∈ G) (s : Perm (Fin n))
    (hs : ∀ i, b (s i) = b i) : s ∈ G := by
  induction' h : s.support.card using Nat.strong_induction_on with c ih generalizing s
  by_cases h1 : s = 1
  · subst h1; exact G.one_mem
  obtain ⟨x, hx⟩ : ∃ x, s x ≠ x := by
    by_contra hc
    push Not at hc
    exact h1 (Equiv.ext hc)
  have hlt := Perm.card_support_swap_mul hx
  have ht := hsw x (s x) hx.symm (hs x).symm
  have hz : ∀ z, b (swap x (s x) z) = b z := by
    intro z
    rw [swap_apply_def]
    split_ifs with e1 e2
    · rw [e1, hs]
    · rw [e2, hs]
    · rfl
  have hm : swap x (s x) * s ∈ G :=
    ih _ (h ▸ hlt) _ (fun i => by rw [Perm.mul_apply, hz, hs]) rfl
  have := G.mul_mem ht hm
  rwa [← mul_assoc, swap_mul_self, one_mul] at this

theorem core {a : IntLaurentPolynomialRing n} {m : ℕ} (G : Subgroup (Perm (Fin n))) (hd : a ∣ Del n ^ m)
    (hu : ∀ s ∈ G, ∃ u : IntLaurentPolynomialRing n, a = act s a * u)
    (hsw : ∀ i j : Fin n, i ≠ j → l i j ∣ a → swap i j ∈ G)
    (hsq : ∀ i j : Fin n, i ≠ j → ¬ (l i j) ^ 2 ∣ a) :
    ∃ b : Fin n → ℕ, (∀ s : Perm (Fin n), (∀ i, b (s i) = b i) → s ∈ G) ∧
      ∃ γ, a = laurentMonomial₃ γ * Van b ∨ a = -(laurentMonomial₃ γ * Van b) := by
  have htr : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → l i j ∣ a → l j k ∣ a → l i k ∣ a := by
    intro i j k hij hjk hik h1 h2
    obtain ⟨u, hu'⟩ := hu _ (hsw i j hij h1)
    have h3 : act (swap i j) (l j k) ∣ act (swap i j) a := map_dvd (act (swap i j)) h2
    have h4 : act (swap i j) (l j k) = l i k := by
      simp only [l, map_sub, act_laurentMonomial, permWeight_unitVector, swap_apply_right,
        swap_apply_of_ne_of_ne hik.symm hjk.symm]
    rw [h4] at h3
    rw [hu']
    exact h3.mul_right u
  have he := rel_equiv htr
  obtain ⟨γ, hγ⟩ := factor hd hsq
  have hV : Van (blk a) = ∏ p ∈ DividingRootPairs a, l p.1 p.2 := by
    unfold Van
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext p
    simp only [DividingRootPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun h => ?_
    rw [blk_eq_iff he]
    simp [rel, h.ne]
  refine ⟨blk a, fun s hs => young G (blk a) (fun i j hij hb => ?_) s hs, γ, by rwa [hV]⟩
  exact hsw i j hij (((blk_eq_iff he i j).1 hb).resolve_left hij)

end SymmetricDivisorYoungSubgroup
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts

theorem fac : Fac := by
  intro h1 R B _ D n g hn hT a ha
  have hT' := hT
  obtain ⟨ε, γ, hw⟩ := hT
  refine SymmetricDivisorYoungSubgroup.core g.G (m := g.m) ⟨g.h, ha.symm⟩ ?_ ?_ ?_
  · intro s hs
    have hact := (hw ⟨s, hs⟩).2
    have h2 := congrArg (act s) ha
    rw [map_mul, map_pow, act_Del, hact, ← ha] at h2
    refine ⟨ε ⟨s, hs⟩ • laurentMonomial₃ (γ ⟨s, hs⟩), mul_right_cancel₀ g.h0 ?_⟩
    rw [← h2, mul_assoc, smul_mul_assoc]
  · intro i j hij
    exact (h1 R B D n g hn hT' a ha i j hij).1
  · intro i j hij
    exact (h1 R B D n g hn hT' a ha i j hij).2

end SchurFunctorLifts
end
end
section
namespace SchurFunctorLifts
namespace WeightAbsSumDescent
variable {n : ℕ} {blk : Fin n → ℕ} {l : W n}

theorem unitWeight_self (r : Fin n) : er r r = 1 := by simp [er]
theorem unitWeight_of_ne {r i : Fin n} (h : i ≠ r) : er r i = 0 := by simp [er, h]

theorem stepPos (hd : Dom blk l) {i0 : Fin n} (h0 : 0 < l i0) :
    ∃ r, 0 < l r ∧ Dom blk (l - er r) := by
  obtain ⟨r, hr, hm⟩ := Finset.exists_max_image (Finset.univ.filter fun i => 0 < l i) id
    ⟨i0, by simp [h0]⟩
  have hr' : 0 < l r := by simpa using hr
  refine ⟨r, hr', ?_⟩
  intro i j hij hb
  have hle := hd i j hij hb
  simp only [Pi.sub_apply]
  by_cases hjr : j = r
  · subst hjr
    by_cases hir : i = j
    · subst hir; exact le_rfl
    · rw [unitWeight_self, unitWeight_of_ne hir]; omega
  · by_cases hir : i = r
    · subst hir
      have hlt : i < j := lt_of_le_of_ne hij (Ne.symm hjr)
      have hj : l j ≤ 0 := by
        by_contra hc
        have h1 : j ≤ i := hm j (by simp; omega)
        exact absurd h1 (not_le.2 hlt)
      rw [unitWeight_self, unitWeight_of_ne hjr]; omega
    · rw [unitWeight_of_ne hjr, unitWeight_of_ne hir]; omega

theorem stepNeg (hd : Dom blk l) {i0 : Fin n} (h0 : l i0 < 0) :
    ∃ r, l r < 0 ∧ Dom blk (l + er r) := by
  obtain ⟨r, hr, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun i => l i < 0) id
    ⟨i0, by simp [h0]⟩
  have hr' : l r < 0 := by simpa using hr
  refine ⟨r, hr', ?_⟩
  intro i j hij hb
  have hle := hd i j hij hb
  simp only [Pi.add_apply]
  by_cases hir : i = r
  · subst hir
    by_cases hjr : j = i
    · subst hjr; exact le_rfl
    · rw [unitWeight_self, unitWeight_of_ne hjr]; omega
  · by_cases hjr : j = r
    · subst hjr
      have hlt : i < j := lt_of_le_of_ne hij hir
      have hi : 0 ≤ l i := by
        by_contra hc
        have h1 : j ≤ i := hm i (by simp; omega)
        exact absurd h1 (not_le.2 hlt)
      rw [unitWeight_self, unitWeight_of_ne hir]; omega
    · rw [unitWeight_of_ne hjr, unitWeight_of_ne hir]; omega

theorem sumPos {r : Fin n} (hr : 0 < l r) :
    ∑ i, ((l - er r) i).natAbs < ∑ i, (l i).natAbs := by
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨r, Finset.mem_univ r, ?_⟩
  · by_cases h : i = r
    · subst h; simp only [Pi.sub_apply, unitWeight_self]; omega
    · simp only [Pi.sub_apply, unitWeight_of_ne h, sub_zero]; exact le_rfl
  · simp only [Pi.sub_apply, unitWeight_self]; omega

theorem sumNeg {r : Fin n} (hr : l r < 0) :
    ∑ i, ((l + er r) i).natAbs < ∑ i, (l i).natAbs := by
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨r, Finset.mem_univ r, ?_⟩
  · by_cases h : i = r
    · subst h; simp only [Pi.add_apply, unitWeight_self]; omega
    · simp only [Pi.add_apply, unitWeight_of_ne h, add_zero]; exact le_rfl
  · simp only [Pi.add_apply, unitWeight_self]; omega

end WeightAbsSumDescent

open WeightAbsSumDescent in
theorem domC : DominantWeightsConnected := by
  intro n blk q h0 hs
  have key : ∀ N : ℕ, ∀ l : W n, (∑ i, (l i).natAbs) = N → Dom blk l → q l := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro l hN hd
      by_cases hp : ∃ i, 0 < l i
      · obtain ⟨i0, h⟩ := hp
        obtain ⟨r, hr, hd'⟩ := stepPos hd h
        have hq := ih _ (hN ▸ sumPos hr) _ rfl hd'
        have h2 := (hs _ r hd' hq).1
        rw [sub_add_cancel] at h2
        exact h2 hd
      · by_cases hn : ∃ i, l i < 0
        · obtain ⟨i0, h⟩ := hn
          obtain ⟨r, hr, hd'⟩ := stepNeg hd h
          have hq := ih _ (hN ▸ sumNeg hr) _ rfl hd'
          have h2 := (hs _ r hd' hq).2
          rw [add_sub_cancel_right] at h2
          exact h2 hd
        · have hl : l = 0 := by
            funext i
            have h1 : ¬ 0 < l i := fun h => hp ⟨i, h⟩
            have h2 : ¬ l i < 0 := fun h => hn ⟨i, h⟩
            simp only [Pi.zero_apply]; omega
          rw [hl]; exact h0
  exact fun l hd => key _ l rfl hd

end SchurFunctorLifts
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace AntisymmetricSorting
variable {n : ℕ} {blk : Fin n → ℕ}

def PP (blk : Fin n → ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ blk p.1 = blk p.2

def RootDifference (p : Fin n × Fin n) : IntLaurentPolynomialRing n := laurentMonomial₃ (er p.1) - laurentMonomial₃ (er p.2)
theorem van_eq_prod : Van blk = ∏ p ∈ PP blk, RootDifference p := rfl

theorem mem_blockPairs {p : Fin n × Fin n} : p ∈ PP blk ↔ p.1 < p.2 ∧ blk p.1 = blk p.2 := by simp [PP]

def dl (blk : Fin n → ℕ) (i : Fin n) : ℤ := (Finset.univ.filter fun j => j < i ∧ blk j = blk i).card

theorem unitWeight_eq_ite (r i : Fin n) : er r i = if i = r then 1 else 0 := by simp [er, Pi.single_apply]

theorem sum_fst : ∑ p ∈ PP blk, er p.1 = del blk := by
  funext i
  rw [Finset.sum_apply]
  simp only [unitWeight_eq_ite]
  have h : (PP blk).filter (fun p => i = p.1) =
      (Finset.univ.filter fun j => i < j ∧ blk j = blk i).image (fun j => (i, j)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, mem_blockPairs, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨b, ⟨h1, h2.symm⟩, rfl, rfl⟩
    · rintro ⟨c, ⟨h1, h2⟩, rfl, rfl⟩
      exact ⟨⟨h1, h2.symm⟩, rfl⟩
  rw [Finset.sum_boole, h, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
  rfl

theorem sum_snd : ∑ p ∈ PP blk, er p.2 = dl blk := by
  funext i
  rw [Finset.sum_apply]
  simp only [unitWeight_eq_ite]
  have h : (PP blk).filter (fun p => i = p.2) =
      (Finset.univ.filter fun j => j < i ∧ blk j = blk i).image (fun j => (j, i)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, mem_blockPairs, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨a, ⟨h1, h2⟩, rfl, rfl⟩
    · rintro ⟨c, ⟨h1, h2⟩, rfl, rfl⟩
      exact ⟨⟨h1, h2⟩, rfl⟩
  rw [Finset.sum_boole, h, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
  rfl

theorem toLex_unitWeight_lt {i j : Fin n} (h : i < j) : toLex (er j : W n) < toLex (er i) := by
  refine ⟨i, fun k hk => ?_, ?_⟩
  · show er j k = er i k
    rw [unitWeight_eq_ite, unitWeight_eq_ite, if_neg hk.ne, if_neg (hk.trans h).ne]
  · show er j i < er i i
    rw [unitWeight_eq_ite, unitWeight_eq_ite, if_neg h.ne, if_pos rfl]
    exact one_pos

theorem lex_neg {a b : W n} (h : toLex a ≤ toLex b) : toLex (-b) ≤ toLex (-a) := neg_le_neg h

theorem coeff_two {a b w : W n} (h : (laurentMonomial₃ a - laurentMonomial₃ b).coeff w ≠ 0) : w = a ∨ w = b := by
  by_contra hc
  rw [not_or] at hc
  refine h ?_
  simp [coeff_laurentMonomial, Ne.symm hc.1, Ne.symm hc.2]

theorem leadingExp_eq_of_forall_le {f : IntLaurentPolynomialRing n} {M : W n} (h1 : f.coeff M ≠ 0) (h2 : ∀ w, f.coeff w ≠ 0 → toLex w ≤ toLex M) :
    ld f = toLex M := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at h1
  exact le_antisymm (h2 _ (coeff_leadingExp_ne_zero hf)) (le_leadingExp_of_coeff_ne_zero h1)

theorem rootDifference_ne_zero {p : Fin n × Fin n} (h : p.1 < p.2) : RootDifference p ≠ 0 := monomial_basisWeight_sub_ne_zero h.ne

theorem lead_rootDifference {p : Fin n × Fin n} (h : p.1 < p.2) : Lead (RootDifference p) (er p.1) := by
  have hne : er p.2 ≠ (er p.1 : W n) := fun e => h.ne (basisWeight_injective e).symm
  refine ⟨by simp [RootDifference, coeff_laurentMonomial, hne], fun w hw => ?_⟩
  rcases coeff_two hw with rfl | rfl
  · exact le_rfl
  · exact (toLex_unitWeight_lt h).le

theorem leadingExponent_bar_FF {p : Fin n × Fin n} (h : p.1 < p.2) : ld (bar (RootDifference p)) = toLex (-er p.2) := by
  have hne : -er p.1 ≠ (-er p.2 : W n) := fun e => h.ne (basisWeight_injective (neg_injective e))
  have hb : bar (RootDifference p) = laurentMonomial₃ (-er p.1) - laurentMonomial₃ (-er p.2) := by simp [RootDifference]
  rw [hb]
  refine leadingExp_eq_of_forall_le (by simp [coeff_laurentMonomial, hne]) fun w hw => ?_
  rcases coeff_two hw with rfl | rfl
  · exact lex_neg (toLex_unitWeight_lt h).le
  · exact le_rfl

theorem leadingExp_prod {ι : Type*} (P : Finset ι) (g : ι → IntLaurentPolynomialRing n) (d : ι → W n) (h0 : ∀ p ∈ P, g p ≠ 0)
    (h1 : ∀ p ∈ P, ld (g p) = toLex (d p)) : ld (∏ p ∈ P, g p) = toLex (∑ p ∈ P, d p) := by
  induction P using Finset.induction_on with
  | empty =>
    have : (1 : IntLaurentPolynomialRing n) = laurentMonomial₃ 0 := laurentMonomial_zero₄.symm
    simp only [Finset.prod_empty, Finset.sum_empty]
    rw [this, leadingExponent_monomial]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      leadingExp_mul (h0 a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun p hp => h0 p (Finset.mem_insert_of_mem hp)),
      h1 a (Finset.mem_insert_self a s),
      ih (fun p hp => h0 p (Finset.mem_insert_of_mem hp)) (fun p hp => h1 p (Finset.mem_insert_of_mem hp))]
    rfl

theorem lc_prod {ι : Type*} (P : Finset ι) (g : ι → IntLaurentPolynomialRing n) (h1 : ∀ p ∈ P, lc (g p) = 1) :
    lc (∏ p ∈ P, g p) = 1 := by
  induction P using Finset.induction_on with
  | empty =>
    have : (1 : IntLaurentPolynomialRing n) = laurentMonomial₃ 0 := laurentMonomial_zero₄.symm
    simp only [Finset.prod_empty]
    rw [this, leadingCoeff_laurent_monomial]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, lc_mul, h1 a (Finset.mem_insert_self a s),
      ih (fun p hp => h1 p (Finset.mem_insert_of_mem hp)), one_mul]

theorem van_ne : Van blk ≠ 0 := by
  rw [van_eq_prod]
  exact Finset.prod_ne_zero_iff.2 fun p hp => rootDifference_ne_zero (mem_blockPairs.1 hp).1

theorem leadingExponent_van : ld (Van blk) = toLex (del blk) := by
  rw [van_eq_prod, ← sum_fst]
  exact leadingExp_prod _ _ _ (fun p hp => rootDifference_ne_zero (mem_blockPairs.1 hp).1)
    fun p hp => ((lead_iff _ _).1 (lead_rootDifference (mem_blockPairs.1 hp).1)).1

theorem lc_van : lc (Van blk) = 1 := by
  rw [van_eq_prod]
  exact lc_prod _ _ fun p hp => ((lead_iff _ _).1 (lead_rootDifference (mem_blockPairs.1 hp).1)).2

theorem leadingExponent_bar_van : ld (bar (Van blk)) = toLex (-dl blk) := by
  have h : -dl blk = ∑ p ∈ PP blk, -er p.2 := by rw [← sum_snd, Finset.sum_neg_distrib]
  rw [van_eq_prod, map_prod, h]
  exact leadingExp_prod _ _ _ (fun p hp => fun h0 => rootDifference_ne_zero (mem_blockPairs.1 hp).1 (bar_injective (by simpa using h0)))
    fun p hp => leadingExponent_bar_FF (mem_blockPairs.1 hp).1

theorem weightSubstHom_swap {i j : Fin n} (hij : i ≠ j) (w : W n) : weightSubstHom i j (pw (swap i j) w) = weightSubstHom i j w := by
  ext k
  show (pw (swap i j) w + (pw (swap i j) w i) • (er j - er i)) k = (w + w i • (er j - er i)) k
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, permWeight_apply₂, swap_inv, swap_apply_left, unitWeight_eq_ite,
    smul_eq_mul]
  rcases eq_or_ne k i with rfl | h1
  · simp [hij]
  rcases eq_or_ne k j with rfl | h2
  · simp [h1]
    ring
  · simp [h1, h2, swap_apply_of_ne_of_ne h1 h2]

theorem dvd_anti {f : IntLaurentPolynomialRing n} (hf : Anti blk f) {i j : Fin n} (hij : i ≠ j) (hb : blk i = blk j) :
    laurentMonomial₃ (er i) - laurentMonomial₃ (er j) ∣ f := by
  have hc : (sb i j).comp (act (swap i j)) = sb i j := laurent_ringHom_ext_monomial fun w => by
    simp only [RingHom.comp_apply, act_laurentMonomial, subst_monomial₂, weightSubstHom_swap hij]
  have h1 : sb i j (act (swap i j) f) = sb i j f := congrArg (fun φ : IntLaurentPolynomialRing n →+* IntLaurentPolynomialRing n => φ f) hc
  rw [hf _ (preservesBlocks_swap hb), Perm.sign_swap hij, map_zsmul] at h1
  have h2 : sb i j f = 0 := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun w => ?_)
    have h3 := congrArg (fun g : IntLaurentPolynomialRing n => g.coeff w) h1
    simp at h3
    simp
    omega
  have h4 : f ∈ RingHom.ker (sb i j) := h2
  rw [ker_subst_eq_span_variable_sub hij] at h4
  exact Ideal.mem_span_singleton.1 h4

theorem prod_dvd {f : IntLaurentPolynomialRing n} (hf : Anti blk f) (P : Finset (Fin n × Fin n)) (hP : P ⊆ PP blk) :
    ∏ p ∈ P, RootDifference p ∣ f := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert q P hq ih =>
    have hP' : P ⊆ PP blk := (Finset.subset_insert q P).trans hP
    obtain ⟨c, hc⟩ := ih hP'
    have hqP := mem_blockPairs.1 (hP (Finset.mem_insert_self q P))
    have hprime : Prime (RootDifference q) := prime_variable_sub hqP.1.ne
    have hd : RootDifference q ∣ f := dvd_anti hf hqP.1.ne hqP.2
    rw [Finset.prod_insert hq]
    rw [hc] at hd ⊢
    rcases hprime.dvd_or_dvd hd with h1 | h1
    · exfalso
      obtain ⟨p, hp, h2⟩ := (Prime.dvd_finsetProd_iff hprime _).1 h1
      have hpP := mem_blockPairs.1 (hP' hp)
      have hass := hprime.associated_of_dvd (prime_variable_sub hpP.1.ne) h2
      refine not_associated_variable_sub hqP.1.ne hpP.1.ne ?_ ?_ hass
      · rintro ⟨e1, e2⟩
        exact hq ((Prod.ext e1 e2 : q = p) ▸ hp)
      · rintro ⟨e1, e2⟩
        have a1 := hqP.1
        have a2 := hpP.1
        rw [e1, e2] at a1
        exact absurd a1 (not_lt.2 a2.le)
    · obtain ⟨d, rfl⟩ := h1
      exact ⟨d, by ring⟩

theorem reversed_staircase_lt {i j : Fin n} (hij : i < j) (hb : blk i = blk j) : dl blk i < dl blk j := by
  unfold dl
  rw [Nat.cast_lt]
  refine Finset.card_lt_card ⟨fun k hk => ?_, fun h => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.1.trans hij, hk.2.trans hb⟩
  · have hm : i ∈ Finset.univ.filter fun m => m < j ∧ blk m = blk j := by simp [hij, hb]
    have := h hm
    simp at this

theorem del_inj {a b : Fin n} (hb : blk a = blk b) (h : del blk a = del blk b) : a = b := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · have := del_lt h1 hb
    omega
  · exact h1
  · have := del_lt h1 hb.symm
    omega

theorem reversed_staircase_lex_le_perm {s : Perm (Fin n)} (hs : PreservesBlocks blk s) : toLex (dl blk) ≤ toLex (pw s (del blk)) := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨i, hlt, hi⟩ := hc
  have hlt' : ∀ j, j < i → pw s (del blk) j = dl blk j := hlt
  have hi' : pw s (del blk) i < dl blk i := hi
  set T : Finset (Fin n) := Finset.univ.filter fun j => j < i ∧ blk j = blk i with hT
  have hdl : dl blk i = T.card := rfl
  have hblk : ∀ k ∈ insert i T, blk k = blk i := by
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · rfl
    · exact (Finset.mem_filter.1 hk).2.2
  have hcard := Finset.card_le_card_of_injOn (s := insert i T) (t := Finset.Ico (0 : ℤ) (dl blk i))
    (pw s (del blk)) (fun k hk => ?_) (fun a ha b hb h => ?_)
  · rw [Finset.card_insert_of_notMem (by simp [hT]), Int.card_Ico, hdl] at hcard
    simp at hcard
  · have h0 : 0 ≤ pw s (del blk) k := by
      rw [permWeight_apply₂]
      exact Nat.cast_nonneg _
    rcases Finset.mem_insert.1 hk with rfl | hk'
    · exact Finset.mem_Ico.2 ⟨h0, hi'⟩
    · have hk2 := (Finset.mem_filter.1 hk').2
      refine Finset.mem_Ico.2 ⟨h0, ?_⟩
      rw [hlt' k hk2.1]
      exact reversed_staircase_lt hk2.1 hk2.2
  · have h1 : blk (s⁻¹ a) = blk (s⁻¹ b) := by
      rw [hs.inv a, hs.inv b, hblk a ha, hblk b hb]
    have := del_inj h1 h
    exact s⁻¹.injective this

theorem van_eq_alt : Van blk = alt blk (del blk) := by
  have hS : IsStrictlyBlockDominant blk (del blk) := fun i j h b => del_lt h b
  have hL := (lead_iff _ _).1 (lead_alt hS)
  have hA0 : alt blk (del blk) ≠ 0 := by
    intro h0
    have := (lead_alt hS).1
    rw [h0] at this
    simp at this
  obtain ⟨Q, hQ⟩ : Van blk ∣ alt blk (del blk) := by
    rw [van_eq_prod]
    exact prod_dvd (alt_anti _) _ subset_rfl
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact hA0 (by rw [hQ, mul_zero])
  have hld : ld Q = 0 := by
    have h1 := leadingExp_mul (van_ne (blk := blk)) hQ0
    rw [← hQ, hL.1, leadingExponent_van] at h1
    exact left_eq_add.1 h1
  have hlc : lc Q = 1 := by
    have h1 := lc_mul (Van blk) Q
    rw [← hQ, hL.2, lc_van, one_mul] at h1
    exact h1.symm
  have hbar : bar (alt blk (del blk)) = bar (Van blk) * bar Q := by rw [hQ, map_mul]
  have hbV : bar (Van blk) ≠ 0 := fun h0 => van_ne (bar_injective (by simpa using h0))
  have hbQ : bar Q ≠ 0 := fun h0 => hQ0 (bar_injective (by simpa using h0))
  have hbA : bar (alt blk (del blk)) ≠ 0 := fun h0 => hA0 (bar_injective (by simpa using h0))
  have hle : ld (bar (alt blk (del blk))) ≤ toLex (-dl blk) := by
    have h1 := coeff_leadingExp_ne_zero hbA
    rw [coeff_bar] at h1
    obtain ⟨s, hs, h2⟩ := exists_of_coeff_alt h1
    have h3 := lex_neg (reversed_staircase_lex_le_perm hs)
    rw [h2, neg_neg] at h3
    exact h3
  have hbq : ld (bar Q) ≤ 0 := by
    rw [hbar, leadingExp_mul hbV hbQ, leadingExponent_bar_van] at hle
    exact (add_le_iff_nonpos_right _).1 hle
  have hsupp : ∀ w, Q.coeff w ≠ 0 → w = ofLex (ld Q) := by
    intro w hw
    rw [hld]
    have h1 : toLex w ≤ 0 := hld ▸ le_leadingExp_of_coeff_ne_zero hw
    have h2 : toLex (-w) ≤ 0 := (le_leadingExp_of_coeff_ne_zero (f := bar Q) (w := -w) (by rwa [coeff_bar, neg_neg])).trans hbq
    have h3 : (0 : Lex (W n)) ≤ toLex w := by
      have := lex_neg (a := -w) (b := 0) h2
      simpa using this
    exact toLex.injective (le_antisymm h1 h3)
  have hone : Q = 1 := by
    rw [eq_leadingCoeff_smul_monomial hsupp, hlc, hld]
    simp
  rw [hQ, hone, mul_one]

end AntisymmetricSorting
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts

theorem alternantProperties_holds : AlternantProperties := fun _ _ =>
  ⟨AntisymmetricSorting.dom_iff, fun μ s hs => AntisymmetricSorting.alt_anti μ s hs,
    fun _ h => ⟨AntisymmetricSorting.lead_alt h, AntisymmetricSorting.norm_alt h⟩,
    fun _ _ h h' => AntisymmetricSorting.coeff_alt_s_dominant h h',
    fun μ => ⟨AntisymmetricSorting.e1_mul_alt μ, AntisymmetricSorting.bar_e1_mul_alt μ⟩,
    fun _ hf hn => AntisymmetricSorting.classify hf hn⟩

theorem blockVandermondeEqAlternant_holds : BlockVandermondeEqAlternant := fun _ _ => AntisymmetricSorting.van_eq_alt

end SchurFunctorLifts

end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace BasedRingLinearFunctional
variable {n : ℕ} {R B : Type} [CommRing R] {D : Dat R B} (g : Gal D n)

def ConstantTermFunctional₂ (a : IntLaurentPolynomialRing n) : R →+ ℤ where
  toFun z := (a * bar a * g.k z).coeff 0
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

theorem functional_mul_dual_eq_coeff_zero (a : IntLaurentPolynomialRing n) (x y : R) : ConstantTermFunctional₂ g a (x * D.θ y) = (a * g.k x * bar (a * g.k y)).coeff 0 := by
  have : a * bar a * g.k (x * D.θ y) = a * g.k x * bar (a * g.k y) := by
    rw [map_mul, g.star, map_mul bar]
    ring
  exact congrArg (fun f : IntLaurentPolynomialRing n => f.coeff 0) this

theorem Lf_theta_eq (a : IntLaurentPolynomialRing n) (z : R) : ConstantTermFunctional₂ g a (D.θ z) = ConstantTermFunctional₂ g a z := by
  have : a * bar a * g.k (D.θ z) = bar (a * bar a * g.k z) := by
    rw [g.star, map_mul, map_mul, bar_bar]
    ring
  change (a * bar a * g.k (D.θ z)).coeff 0 = (a * bar a * g.k z).coeff 0
  rw [this, coeff_bar, neg_zero]
end BasedRingLinearFunctional

theorem qId : QId := by
  intro hI R B _ D n g _ hE hT a ha x y
  obtain ⟨ε, γ, hT⟩ := hT
  obtain ⟨M, hM⟩ := g.vΦ.exists
  have hw : ∀ x, BasedRingLinearFunctional.ConstantTermFunctional₂ g a (x * D.θ (D.b (g.v M))) = (Nat.card g.G : ℤ) * D.ip x (D.b (g.v M)) := fun x => by
    rw [BasedRingLinearFunctional.functional_mul_dual_eq_coeff_zero, hM, BasedRingLinearFunctional.key g hT ha, BasedRingLinearFunctional.basedInner_eq_coeff g hE ha hM]
  have hreg : ∀ r, r * D.b (g.v M) = 0 → r = 0 := fun r h => by
    have h1 : g.k r * g.k (D.b (g.v M)) = 0 := by rw [← map_mul, h, map_zero]
    have h2 : g.k (D.b (g.v M)) ≠ 0 := fun e =>
      D.b.ne_zero (g.v M) (hE.1 (by rw [e, map_zero]))
    exact hE.1 (by rw [(mul_eq_zero.1 h1).resolve_right h2, map_zero])
  have h := BasedRingLinearFunctional.main hI D (BasedRingLinearFunctional.ConstantTermFunctional₂ g a) (Nat.card g.G : ℤ)
    (fun x => by rw [BasedRingLinearFunctional.functional_mul_dual_eq_coeff_zero]; exact BasedRingLinearFunctional.self_nonneg _)
    (fun x => by rw [BasedRingLinearFunctional.functional_mul_dual_eq_coeff_zero]; exact BasedRingLinearFunctional.self_le g hE ha x)
    (BasedRingLinearFunctional.Lf_theta_eq g a) _ hw hreg (x * D.θ y)
  rw [BasedRingLinearFunctional.functional_mul_dual_eq_coeff_zero] at h
  exact h
end SchurFunctorLifts
end
end
section
namespace SchurFunctorLifts
theorem cl : SchurBlockClassification := cl_of finZ differenceOperatorStatement_holds rootDvdOfSquareIntegrable_holds pol qId rootFactorsOfCofactor_holds fac blockVandermondeEqAlternant_holds alternantProperties_holds domC blockSchurBasis_holds
end SchurFunctorLifts
end
section
end
