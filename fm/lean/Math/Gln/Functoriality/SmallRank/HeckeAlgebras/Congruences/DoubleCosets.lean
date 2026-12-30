import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.Statement
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.CommonPrime
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.WeightedAdjoint
section

namespace CellEstimates.HeckeCongruences
open Matrix

theorem glGen : GLGeneratedByIntegralAndUniformizer := by
  intro R E _ _ _ _ _ _ ϖ hϖ m g hg
  set H := Subgroup.closure (Set.range (Matrix.GeneralLinearGroup.map (n := Fin (m + 1))
      (algebraMap R E)) ∪ {g}) with hH
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) E → Prop := fun A => ∃ h ∈ H, (h : Matrix _ _ E) = A
  have Pmul : ∀ A B, P A → P B → P (A * B) := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, mul_mem ha hb, rfl⟩
  have Pinv : ∀ A B, P A → A * B = 1 → P B := by
    rintro _ B ⟨a, ha, rfl⟩ h
    exact ⟨a⁻¹, inv_mem ha, Units.inv_eq_of_mul_eq_one_right h⟩
  have PR : ∀ A : Matrix (Fin (m + 1)) (Fin (m + 1)) R, IsUnit A →
      P ((algebraMap R E).mapMatrix A) := by
    rintro _ ⟨u, rfl⟩
    exact ⟨_, Subgroup.subset_closure (Or.inl ⟨u, rfl⟩), rfl⟩
  let D : Fin (m + 1) → E → Matrix (Fin (m + 1)) (Fin (m + 1)) E := fun i x =>
    diagonal (Pi.mulSingle i x)
  have Dmul : ∀ i x y, D i x * D i y = D i (x * y) := fun i x y => by
    simp only [D, diagonal_mul_diagonal, Pi.mulSingle_mul]; rfl
  have Done : ∀ i, D i 1 = 1 := fun i => by simp [D]
  have Dmap : ∀ i (x : R), (algebraMap R E).mapMatrix (diagonal (Pi.mulSingle i x)) =
      D i (algebraMap R E x) := fun i x => by
    ext a b
    simp only [D, RingHom.mapMatrix_apply, map_apply, diagonal_apply, Pi.mulSingle_apply]
    split_ifs <;> simp
  have P0 : P (D 0 (algebraMap R E ϖ)) := ⟨g, Subgroup.subset_closure (Or.inr rfl), by
    rw [hg]; simp only [D]; congr 1; ext i; rw [Pi.mulSingle_apply]⟩
  have Pswap : ∀ i j, P (Matrix.swap E i j) := fun i j => by
    have := PR (Matrix.swap R i j) (IsUnit.of_mul_eq_one _ (Matrix.swap_mul_self i j))
    rwa [RingHom.mapMatrix_apply, Matrix.map_swap] at this
  have Pϖ : ∀ i, P (D i (algebraMap R E ϖ)) := fun i => by
    have := Pmul _ _ (Pmul _ _ (Pswap 0 i) P0) (Pswap 0 i)
    convert this using 1
    ext a b
    simp only [Matrix.swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv, submatrix_apply, id, Equiv.symm_swap, D, diagonal_apply,
      Pi.mulSingle_apply, EmbeddingLike.apply_eq_iff_eq, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_left]
  have PD0 : ∀ i (x : R), x ≠ 0 → P (D i (algebraMap R E x)) := fun i x hx => by
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
    rw [map_mul, ← Dmul]
    refine Pmul _ _ ?_ ?_
    · rw [← Dmap]
      refine PR _ (IsUnit.of_mul_eq_one (diagonal (Pi.mulSingle i ((u⁻¹ : Rˣ) : R))) ?_)
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext a
      simp only [Pi.mulSingle_apply]; split_ifs <;> simp
    · clear hx
      induction n with
      | zero => rw [pow_zero, map_one, Done]; exact ⟨1, one_mem _, rfl⟩
      | succ n ih => rw [pow_succ, map_mul, ← Dmul]; exact Pmul _ _ ih (Pϖ i)
  have PD : ∀ i (x : E), x ≠ 0 → P (D i x) := fun i x hx => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hb1 : algebraMap R E b ≠ 0 := by simpa using hb0
    rw [div_eq_mul_inv, ← Dmul]
    refine Pmul _ _ (PD0 i a (by rintro rfl; simp at hx)) (Pinv _ _ (PD0 i b hb0) ?_)
    rw [Dmul, mul_inv_cancel₀ hb1, Done]
  have Pdiag : ∀ d : Fin (m + 1) → E, (∀ i, d i ≠ 0) → P (diagonal d) := by
    intro d hd
    have : ∀ s : Finset (Fin (m + 1)), P (diagonal fun i => if i ∈ s then d i else 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using ⟨1, one_mem _, rfl⟩
      | insert a s ha ih =>
        convert Pmul _ _ (PD a _ (hd a)) ih using 1
        simp only [D, diagonal_mul_diagonal]; congr 1; ext i
        by_cases h : i = a
        · subst h; simp [ha]
        · simp [h]
    simpa using this Finset.univ
  have Ptr : ∀ t : TransvectionStruct (Fin (m + 1)) E, P t.toMatrix := by
    rintro ⟨i, j, hij, c⟩
    by_cases hc : c = 0
    · subst hc; simpa using ⟨1, one_mem _, rfl⟩
    have h1 := PR (transvection i j 1) (IsUnit.of_mul_eq_one (transvection i j (-1))
      (by rw [transvection_mul_transvection_same _ _ hij]; simp))
    convert Pmul _ _ (Pmul _ _ (PD i c hc) h1) (PD i c⁻¹ (inv_ne_zero hc)) using 1
    ext a b
    simp only [D, TransvectionStruct.toMatrix_mk, mul_diagonal, diagonal_mul, transvection,
      RingHom.mapMatrix_apply, map_apply, Matrix.add_apply, Matrix.one_apply, single_apply, Pi.mulSingle_apply]
    clear h1 Pdiag PD PD0 Pϖ Pswap P0 Dmap Done Dmul PR Pinv Pmul hH hg
    by_cases h1 : a = i
    · subst h1
      by_cases h2 : b = a
      · subst h2; simp [hc, hij.symm]
      · by_cases h3 : j = b <;> simp [h2, Ne.symm h2, h3]
    · by_cases h2 : b = i
      · subst h2; simp [h1, Ne.symm h1]
      · by_cases h3 : a = b <;> simp [h1, Ne.symm h1, h2, Ne.symm h2, h3]
  rw [eq_top_iff]
  intro x _
  obtain ⟨h, hh, e⟩ := diagonal_transvection_induction_of_det_ne_zero P x.1
    (Matrix.GeneralLinearGroup.det_ne_zero x)
    (fun d hd => Pdiag d fun i => by
      rw [det_diagonal] at hd; exact Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ _))
    Ptr fun A B _ _ => Pmul A B
  exact Units.ext e ▸ hh

end CellEstimates.HeckeCongruences
end
section

namespace CellEstimates.HeckeCongruences
open scoped ComplexConjugate
open Finset

section
variable {G : Type} [Group G] {O : Type} [CommRing O] {Γ K : Subgroup G} {θ : K →* O}

def StabTriv (Γ K : Subgroup G) (θ : K →* O) : Prop :=
  ∀ (x : G) (k : K), x * k * x⁻¹ ∈ Γ → θ k = 1

lemma stabTriv_of {t₁ t₂ : ℕ} (h1 : t₁.Prime) (h2 : t₂.Prime) (hθ : ∀ k, θ k ^ (t₁ * t₂) = 1)
    (hf : ∀ x : G, {k : G | k ∈ K ∧ x * k * x⁻¹ ∈ Γ}.Finite)
    (ho : ∀ γ ∈ Γ, orderOf γ ≠ t₁ ∧ orderOf γ ≠ t₂) : StabTriv Γ K θ := by
  intro x k hk
  have hfin : IsOfFinOrder (k : G) := by
    rw [← finite_powers]
    refine (hf x).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨pow_mem k.2 n, by simpa [← conj_pow] using pow_mem hk n⟩
  have hord : orderOf (x * k * x⁻¹) = orderOf k := by
    rw [← Subgroup.orderOf_coe]
    exact (MulAut.conj x).orderOf_eq (k : G)
  have hpos : orderOf k ≠ 0 := by rw [← Subgroup.orderOf_coe]; exact hfin.orderOf_pos.ne'
  have hc : ∀ t : ℕ, t.Prime → (∀ γ ∈ Γ, orderOf γ ≠ t) → (orderOf k).Coprime t := by
    intro t ht h
    rw [Nat.coprime_comm, ht.coprime_iff_not_dvd, ← hord]
    intro hd
    exact h _ (pow_mem hk _) (orderOf_pow_orderOf_div (hord ▸ hpos) hd)
  have h3 : (orderOf k).Coprime (t₁ * t₂) :=
    (hc _ h1 fun γ h => (ho γ h).1).mul_right (hc _ h2 fun γ h => (ho γ h).2)
  have h4 : θ k ^ orderOf k = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  have h5 := pow_gcd_eq_one.mpr ⟨h4, hθ k⟩
  rwa [h3, pow_one] at h5

abbrev DoubleCosetSpace₂ (Γ K : Subgroup G) : Type := DoubleCoset.Quotient (Γ : Set G) (K : Set G)

lemma exists_dec (Γ K : Subgroup G) (x : G) :
    ∃ k : K, ∃ γ ∈ Γ, x = γ * (DoubleCoset.mk Γ K x).out * k := by
  obtain ⟨γ, hγ, k, hk, h⟩ := (DoubleCoset.eq (H := Γ) (K := K)).mp (DoubleCoset.out_eq' (H := Γ) (K := K)
    (DoubleCoset.mk Γ K x))
  exact ⟨⟨k, hk⟩, γ, hγ, h⟩

lemma mk_eq {γ : G} (hγ : γ ∈ Γ) (x : G) {k : G} (hk : k ∈ K) :
    DoubleCoset.mk Γ K (γ * x * k) = DoubleCoset.mk Γ K x :=
  ((DoubleCoset.eq (H := Γ) (K := K)).mpr ⟨γ, hγ, k, hk, rfl⟩).symm

noncomputable def cc (Γ : Subgroup G) (θ : K →* O) (x : G) : O := θ (exists_dec Γ K x).choose

lemma cc_spec (H : StabTriv Γ K θ) {γ : G} (hγ : γ ∈ Γ) (a : DoubleCosetSpace₂ Γ K) (k : K) :
    DoubleCoset.mk Γ K (γ * a.out * k) = a ∧ cc Γ θ (γ * a.out * k) = θ k := by
  have h1 : DoubleCoset.mk Γ K (γ * a.out * k) = a := by
    rw [mk_eq hγ _ k.2]; exact DoubleCoset.out_eq' (H := Γ) (K := K) a
  refine ⟨h1, ?_⟩
  obtain ⟨γ', hγ', h⟩ := (exists_dec Γ K (γ * a.out * k)).choose_spec
  unfold cc
  generalize (exists_dec Γ K (γ * a.out * k)).choose = k' at h
  rw [h1] at h
  have h2 := H a.out (k' * k⁻¹) (by
    have : a.out * ((k' * k⁻¹ : K) : G) * a.out⁻¹ = γ'⁻¹ * γ := by
      have h3 : (k' : G) = a.out⁻¹ * γ'⁻¹ * (γ * a.out * k) := by rw [h]; group
      rw [Subgroup.coe_mul, Subgroup.coe_inv, h3]; group
    rw [this]; exact mul_mem (inv_mem hγ') hγ)
  calc θ k' = θ (k' * k⁻¹ * k) := by rw [inv_mul_cancel_right]
    _ = θ k := by rw [map_mul, h2, one_mul]

noncomputable def ext (H : StabTriv Γ K θ) (v : DoubleCosetSpace₂ Γ K → O) : forms Γ K θ :=
  ⟨fun x => cc Γ θ x * v (DoubleCoset.mk Γ K x), by
    constructor
    · intro γ hγ x
      obtain ⟨k, γ', hγ', h⟩ := exists_dec Γ K x
      generalize DoubleCoset.mk Γ K x = a at h
      subst h
      obtain ⟨h1, h2⟩ := cc_spec H hγ' a k
      obtain ⟨h3, h4⟩ := cc_spec H (mul_mem hγ hγ') a k
      simp only [← mul_assoc, h1, h2, h3, h4]
    · intro x k₀
      obtain ⟨k, γ', hγ', h⟩ := exists_dec Γ K x
      generalize DoubleCoset.mk Γ K x = a at h
      subst h
      obtain ⟨h1, h2⟩ := cc_spec H hγ' a k
      obtain ⟨h3, h4⟩ := cc_spec H hγ' a (k * k₀)
      rw [Subgroup.coe_mul, ← mul_assoc] at h3 h4
      simp only [h1, h2, h3, h4, map_mul]; ring⟩

noncomputable def evalEquiv (H : StabTriv Γ K θ) : forms Γ K θ ≃ₗ[O] (DoubleCosetSpace₂ Γ K → O) where
  toFun f a := (f : G → O) a.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := ext H
  left_inv f := by
    ext x
    obtain ⟨k, γ, hγ, h⟩ := exists_dec Γ K x
    change cc Γ θ x * (f : G → O) (DoubleCoset.mk Γ K x).out = _
    generalize DoubleCoset.mk Γ K x = a at h
    subst h
    rw [(cc_spec H hγ a k).2, f.2.2, f.2.1 γ hγ a.out]
  right_inv v := by
    ext a
    have := cc_spec H Γ.one_mem a 1
    simp only [one_mul, Subgroup.coe_one, mul_one, map_one] at this
    change cc Γ θ a.out * v (DoubleCoset.mk Γ K a.out) = _
    rw [this.1, this.2, one_mul]

noncomputable def mat [Fintype (DoubleCosetSpace₂ Γ K)] [DecidableEq (DoubleCosetSpace₂ Γ K)] (H : StabTriv Γ K θ) :
    Module.End O (forms Γ K θ) ≃ₐ[O] Matrix (DoubleCosetSpace₂ Γ K) (DoubleCosetSpace₂ Γ K) O :=
  LinearMap.toMatrixAlgEquiv (Module.Basis.ofEquivFun (evalEquiv H))

lemma mat_hecke [Fintype (DoubleCosetSpace₂ Γ K)] [DecidableEq (DoubleCosetSpace₂ Γ K)] (H : StabTriv Γ K θ) {p : Place K θ}
    {g : G} {J : Finset G} {T : Module.End O (forms Γ K θ)} (h : IsHecke p g J T)
    (a b : DoubleCosetSpace₂ Γ K) : mat H T a b =
      ∑ j ∈ J, if DoubleCoset.mk Γ K (a.out * j) = b then cc Γ θ (a.out * j) else 0 := by
  rw [mat, LinearMap.toMatrixAlgEquiv_apply, Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun]
  change (T _ : G → O) a.out = _
  rw [h.2.2.2]
  refine sum_congr rfl fun j _ => ?_
  change cc Γ θ _ * (Pi.single b 1 : DoubleCosetSpace₂ Γ K → O) _ = _
  rw [Pi.single_apply]; split_ifs <;> simp

lemma hecke_uniq {p : Place K θ} {g : G} {J : Finset G} {T : Module.End O (forms Γ K θ)}
    (h : IsHecke p g J T) {j j' : G} (hj : j ∈ J) (hj' : j' ∈ J) (hk : j⁻¹ * j' ∈ K) : j = j' := by
  have loc : ∀ j ∈ J, j ∈ p.loc := fun j hj => by
    obtain ⟨u, hu, v, hv, rfl⟩ := h.2.1 j hj
    exact mul_mem (mul_mem hu.2 h.1) hv.2
  obtain ⟨u, hu, v, hv, e⟩ := h.2.1 j' hj'
  refine (h.2.2.1 u hu v hv).unique ⟨hj, ?_⟩ ⟨hj', ?_⟩
  · rw [← e]; exact ⟨hk, p.loc.mul_mem (p.loc.inv_mem (loc j hj)) (loc j' hj')⟩
  · rw [← e, inv_mul_cancel]; exact one_mem _

lemma split' (p : Place K θ) (k : K) : ∃ u ∈ K ⊓ p.loc, ∃ c : K, (c : G) ∈ p.away ∧
    (k : G) = u * c ∧ θ k = θ c := by
  obtain ⟨u, hu, c, hc, e⟩ := p.split k k.2
  have hcK := p.away_le hc
  have huK : u ∈ K := by
    have : u = k * c⁻¹ := by rw [e]; group
    rw [this]; exact mul_mem k.2 (inv_mem hcK)
  refine ⟨u, ⟨huK, hu⟩, ⟨c, hcK⟩, hc, e, ?_⟩
  have : k = ⟨u, huK⟩ * ⟨c, hcK⟩ := Subtype.ext e
  rw [this, map_mul, p.triv _ hu, one_mul]

lemma hecke_inv {p : Place K θ} {g : G} {J J' : Finset G} {T T' : Module.End O (forms Γ K θ)}
    (h : IsHecke p g J T) (h' : IsHecke p g⁻¹ J' T') (y : G) {j : G} (hj : j ∈ J) (k : K)
    (e : y⁻¹ * j = k) : ∃ j' ∈ J', ∃ k' : K, y * j' = k' ∧ θ k' * θ k = 1 := by
  obtain ⟨u, hu, c, hc, hk, hθ⟩ := split' p k
  obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := h.2.1 j hj
  obtain ⟨j', ⟨hj', hm⟩, -⟩ := h'.2.2.1 _ (mul_mem hu (inv_mem hv₁)) _ (inv_mem hu₁)
  refine ⟨j', hj', (⟨_, hm.1⟩ * c)⁻¹, ?_, ?_⟩
  · have h1 := p.comm _ (inv_mem (mul_mem (mul_mem hu₁.2 h.1) hv₁.2)) c hc
    have h2 : y⁻¹ = u * ((u₁ * g * v₁)⁻¹ * c) := by
      rw [h1, ← mul_assoc, ← hk, ← e]; group
    have h3 : y = (u * ((u₁ * g * v₁)⁻¹ * c))⁻¹ := by rw [← h2, inv_inv]
    rw [h3]; simp only [Subgroup.coe_inv, Subgroup.coe_mul]; group
  · have h1 : θ ⟨_, hm.1⟩ = 1 := p.triv _ hm.2
    rw [hθ, ← one_mul (θ c), ← h1, ← map_mul, ← map_mul, inv_mul_cancel, map_one, h1]

lemma hecke_edge {p : Place K θ} {g : G} {J : Finset G} {T : Module.End O (forms Γ K θ)}
    (h : IsHecke p g J T) (x : G) : ∃ j ∈ J,
    DoubleCoset.mk Γ K ((DoubleCoset.mk Γ K x).out * j) = DoubleCoset.mk Γ K (x * g) := by
  obtain ⟨k, γ, hγ, e⟩ := exists_dec Γ K x
  generalize DoubleCoset.mk Γ K x = a at e
  obtain ⟨u, hu, c, hc, hk, -⟩ := split' p k
  obtain ⟨j, ⟨hj, hm⟩, -⟩ := h.2.2.1 u hu 1 (one_mem _)
  refine ⟨j, hj, ?_⟩
  rw [← mk_eq hγ (a.out * j) (mul_mem hm.1 c.2), e, hk]
  congr 1
  have := p.comm g h.1 c hc
  rw [mul_assoc _ _ g, mul_assoc u (c : G) g, ← this]; group

end

end CellEstimates.HeckeCongruences
end
section

namespace CellEstimates.HeckeCongruences
open scoped ComplexConjugate
open Finset

section
variable {G : Type} [Group G] {ζ : ℂ} {Γ K : Subgroup G} {θ : K →* cyc ζ}

open Classical in
noncomputable def th0 (θ : K →* cyc ζ) (y : G) : ℂ := if h : y ∈ K then (θ ⟨y, h⟩ : ℂ) else 0

lemma zeroExtension_coe (k : K) : th0 θ k = θ k := by simp [th0]
lemma zeroExtension_of_not_mem {y : G} (h : y ∉ K) : th0 θ y = 0 := by simp [th0, h]

lemma phi_eq {p : Place K θ} {g : G} {J : Finset G} {T : Module.End _ (forms Γ K θ)}
    (h : IsHecke p g J T) (y : G) {j : G} (hj : j ∈ J) (k : K) (e : y⁻¹ * j = k) :
    ∑ i ∈ J, th0 θ (y⁻¹ * i) = θ k := by
  rw [sum_eq_single j, e, zeroExtension_coe]
  · intro i hi hne
    refine zeroExtension_of_not_mem fun hk => hne (hecke_uniq h hi hj ?_)
    have : i⁻¹ * j = (y⁻¹ * i)⁻¹ * k := by rw [← e]; group
    rw [this]; exact mul_mem (inv_mem hk) k.2
  · intro h; exact (h hj).elim

lemma phi_inv {N : ℕ} (hN : N ≠ 0) (hθ : ∀ k, θ k ^ N = 1) {p : Place K θ} {g : G}
    {J J' : Finset G} {T T' : Module.End _ (forms Γ K θ)}
    (h : IsHecke p g J T) (h' : IsHecke p g⁻¹ J' T') (y : G) :
    ∑ i ∈ J', th0 θ (y⁻¹⁻¹ * i) = conj (∑ i ∈ J, th0 θ (y⁻¹ * i)) := by
  by_cases hy : ∃ j ∈ J, y⁻¹ * j ∈ K
  · obtain ⟨j, hj, hk⟩ := hy
    obtain ⟨j', hj', k', e', hθ'⟩ := hecke_inv h h' y hj ⟨_, hk⟩ rfl
    rw [phi_eq h y hj ⟨_, hk⟩ rfl, phi_eq h' y⁻¹ hj' k' (by rw [inv_inv, e'])]
    have h1 : ((θ ⟨_, hk⟩ : cyc ζ) : ℂ) ^ N = 1 := by exact_mod_cast congrArg Subtype.val (hθ _)
    have h2 : (θ k' : ℂ) * (θ ⟨_, hk⟩ : ℂ) = 1 := by exact_mod_cast congrArg Subtype.val hθ'
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h1 hN)]
    exact eq_inv_of_mul_eq_one_left h2
  · rw [sum_eq_zero fun j hj => zeroExtension_of_not_mem fun hk => hy ⟨j, hj, hk⟩, map_zero]
    refine sum_eq_zero fun j' hj' => zeroExtension_of_not_mem fun hk => hy ?_
    obtain ⟨j, hj, k, e, -⟩ := hecke_inv h' (by rwa [inv_inv]) y⁻¹ hj' ⟨_, hk⟩ rfl
    exact ⟨j, hj, e ▸ k.2⟩

def fib (Γ K : Subgroup G) (x z : G) : Set Γ := {γ | ((γ : G) * x)⁻¹ * z ∈ K}

lemma fib_eq (x : G) (γ₀ : Γ) (k : K) :
    fib Γ K x (γ₀ * x * k) = (fun γ => γ₀ * γ) '' fib Γ K x x := by
  ext γ
  constructor
  · intro h
    refine ⟨γ₀⁻¹ * γ, ?_, by simp⟩
    have := mul_mem h (inv_mem k.2)
    simpa [fib, mul_assoc] using this
  · rintro ⟨γ', h, rfl⟩
    have := mul_mem h k.2
    simpa [fib, mul_assoc] using this

lemma fib_finite (hf : ∀ x : G, {k : G | k ∈ K ∧ x * k * x⁻¹ ∈ Γ}.Finite) (x : G) :
    (fib Γ K x x).Finite := by
  refine Set.Finite.of_finite_image (f := fun γ : Γ => ((γ : G) * x)⁻¹ * x) ((hf x).subset ?_) ?_
  · rintro _ ⟨γ, h, rfl⟩
    exact ⟨h, by simp [mul_assoc]⟩
  · intro a _ b _ h
    simpa using h

lemma fib_sum (H : StabTriv Γ K θ) (hf : ∀ x : G, {k : G | k ∈ K ∧ x * k * x⁻¹ ∈ Γ}.Finite)
    [DecidableEq (DoubleCosetSpace₂ Γ K)] (b : DoubleCosetSpace₂ Γ K) (z : G) :
    (Function.support fun γ : Γ => th0 θ (((γ : G) * b.out)⁻¹ * z)).Finite ∧
    ∑ᶠ γ : Γ, th0 θ (((γ : G) * b.out)⁻¹ * z) = ((fib Γ K b.out b.out).ncard : ℂ) *
      ((if DoubleCoset.mk Γ K z = b then cc Γ θ z else 0 : cyc ζ) : ℂ) := by
  have val : ∀ γ ∈ fib Γ K b.out z, DoubleCoset.mk Γ K z = b ∧
      th0 θ (((γ : G) * b.out)⁻¹ * z) = cc Γ θ z := by
    intro γ hγ
    have := cc_spec H γ.2 b ⟨_, hγ⟩
    rw [mul_inv_cancel_left] at this
    exact ⟨this.1, by rw [this.2]; exact zeroExtension_coe ⟨_, hγ⟩⟩
  have supp : (Function.support fun γ : Γ => th0 θ (((γ : G) * b.out)⁻¹ * z)) ⊆
      fib Γ K b.out z := fun γ hγ => by
    by_contra h; exact hγ (zeroExtension_of_not_mem h)
  split_ifs with hz
  · obtain ⟨k, γ₀, hγ₀, e⟩ := exists_dec Γ K z
    rw [hz] at e
    have h1 := fib_eq b.out ⟨γ₀, hγ₀⟩ k
    rw [← e] at h1
    have h2 : (fib Γ K b.out z).Finite := h1 ▸ (fib_finite hf _).image _
    refine ⟨h2.subset supp, ?_⟩
    rw [finsum_eq_sum_of_support_subset (s := h2.toFinset) _ (by simpa using supp),
      sum_congr rfl fun γ hγ => (val γ (by simpa using hγ)).2, sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ h2, h1,
      Set.ncard_image_of_injective _ (mul_right_injective _)]
  · have h0 : fib Γ K b.out z = ∅ := Set.eq_empty_of_forall_notMem fun γ h => hz (val γ h).1
    rw [h0, Set.subset_empty_iff] at supp
    refine ⟨supp ▸ Set.finite_empty, ?_⟩
    rw [Function.support_eq_empty_iff.mp supp]; rw [ZeroMemClass.coe_zero, mul_zero]; exact finsum_zero

lemma adjoint_formula [Fintype (DoubleCosetSpace₂ Γ K)] [DecidableEq (DoubleCosetSpace₂ Γ K)] (H : StabTriv Γ K θ)
    (hf : ∀ x : G, {k : G | k ∈ K ∧ x * k * x⁻¹ ∈ Γ}.Finite)
    {N : ℕ} (hN : N ≠ 0) (hθ : ∀ k, θ k ^ N = 1) {p : Place K θ} {g : G}
    {J J' : Finset G} {T T' : Module.End _ (forms Γ K θ)}
    (h : IsHecke p g J T) (h' : IsHecke p g⁻¹ J' T') (a b : DoubleCosetSpace₂ Γ K) :
    ((fib Γ K a.out a.out).ncard : ℂ) * (mat H T' b a : ℂ) =
      ((fib Γ K b.out b.out).ncard : ℂ) * conj (mat H T a b : ℂ) := by
  have key : ∀ {g : G} {J : Finset G} {T : Module.End _ (forms Γ K θ)}, IsHecke p g J T →
      ∀ a b : DoubleCosetSpace₂ Γ K, ((fib Γ K b.out b.out).ncard : ℂ) * (mat H T a b : ℂ) =
        ∑ᶠ γ : Γ, ∑ j ∈ J, th0 θ ((a.out⁻¹ * γ * b.out)⁻¹ * j) := by
    intro g J T h a b
    have e : ∀ (γ : Γ) (j : G), (a.out⁻¹ * γ * b.out)⁻¹ * j =
        ((γ : G) * b.out)⁻¹ * (a.out * j) := fun γ j => by group
    simp_rw [e]
    rw [mat_hecke H h, finsum_sum_comm _ _ fun j _ => (fib_sum H hf b _).1,
      AddSubmonoidClass.coe_finsetSum, mul_sum]
    exact sum_congr rfl fun j _ => (fib_sum H hf b _).2.symm
  rw [← Complex.conj_natCast (fib Γ K b.out b.out).ncard, ← map_mul, key h, key h',
    ← finsum_comp_equiv (Equiv.inv Γ)]
  refine Eq.trans ?_ ((starRingAut (R := ℂ)).toAddEquiv.map_finsum _).symm
  refine finsum_congr fun γ => ?_
  refine Eq.trans ?_ (phi_inv hN hθ h h' _)
  refine sum_congr rfl fun j _ => ?_
  congr 1
  simp [mul_assoc]

end

end CellEstimates.HeckeCongruences
end
section

namespace CellEstimates.HeckeCongruences
open Finset

lemma Datum.stabTriv {t₁ t₂ : ℕ} (h1 : t₁.Prime) (h2 : t₂.Prime) {ζ : ℂ} {G : Type} [Group G]
    (D : Datum t₁ t₂ ζ G) : StabTriv D.Γ D.K D.θ :=
  stabTriv_of h1 h2 D.θ_pow D.finite_stab D.no_order

lemma Datum.finite {t₁ t₂ : ℕ} {ζ : ℂ} {G : Type} [Group G] (D : Datum t₁ t₂ ζ G) :
    Finite (DoubleCosetSpace₂ D.Γ D.K) := by
  obtain ⟨X, hX⟩ := D.finite_cosets
  refine Finite.of_surjective (fun a : X => (DoubleCoset.mk D.Γ D.K a : DoubleCosetSpace₂ D.Γ D.K)) fun b => ?_
  obtain ⟨γ, hγ, a, ha, k, hk, e⟩ := hX b.out
  refine ⟨⟨a, ha⟩, ?_⟩
  change DoubleCoset.mk D.Γ D.K a = b
  rw [← mk_eq hγ a hk, ← e]; exact DoubleCoset.out_eq' b

theorem thm62Group : HeckeAlgebraConnectedGroupForm := by
  intro t₁ t₂ h1 h2 hne ζ hζ G _ D
  classical
  have H := D.stabTriv h1 h2
  have hN : t₁ * t₂ ≠ 0 := mul_ne_zero h1.ne_zero h2.ne_zero
  haveI := D.finite
  letI := Fintype.ofFinite (DoubleCosetSpace₂ D.Γ D.K)
  haveI : Nonempty (DoubleCosetSpace₂ D.Γ D.K) := ⟨DoubleCoset.mk _ _ 1⟩
  refine ⟨(evalEquiv H).toEquiv.nontrivial, Module.Free.of_equiv (evalEquiv H).symm,
    Module.Finite.equiv (evalEquiv H).symm, ?_⟩
  have hmap : ∀ x ∈ D.alg, mat H x ∈ Algebra.adjoin (cyc ζ) (mat H '' Set.range D.T) := by
    intro x hx
    have := Subalgebra.mem_map.mpr ⟨x, hx, (rfl : (mat H).toAlgHom x = _)⟩
    rwa [AlgHom.map_adjoin] at this
  let s : D.W → DoubleCosetSpace₂ D.Γ D.K → DoubleCosetSpace₂ D.Γ D.K → Finset G := fun i a b =>
    (D.J i).filter fun j => DoubleCoset.mk D.Γ D.K (a.out * j) = b
  have main := thm62Matrix t₁ t₂ h1 h2 hne ζ hζ (DoubleCosetSpace₂ D.Γ D.K)
    (fun a => (fib D.Γ D.K a.out a.out).ncard)
    (fun a => (Set.ncard_pos (fib_finite D.finite_stab _)).mpr ⟨1, by simp [fib]⟩)
    (mat H '' Set.range D.T)
    (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ _ ⟨_, ⟨j, rfl⟩, rfl⟩; rw [← map_mul, ← map_mul, D.comm])
    (by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain ⟨J', S, hS, hS'⟩ := D.inv_mem i
      exact ⟨_, hmap S hS', adjoint_formula H D.finite_stab hN D.θ_pow (D.hecke i) hS⟩)
    D.W (fun i => mat H (D.T i)) (fun i a b => (s i a b).card)
    (fun i => ⟨_, ⟨i, rfl⟩, rfl⟩)
    (by
      intro i a b
      refine ⟨lt_of_le_of_lt (card_filter_le _ _) (D.card_lt i i.2),
        fun j => ((cc D.Γ D.θ (a.out * ((s i a b).equivFin.symm j : G)) : cyc ζ) : ℂ), fun j => ?_, ?_⟩
      · exact congrArg Subtype.val (D.θ_pow _)
      · rw [mat_hecke H (D.hecke i), ← sum_filter, AddSubmonoidClass.coe_finsetSum,
          ← sum_coe_sort]
        exact ((s i a b).equivFin.symm.sum_comp
          fun j : s i a b => ((cc D.Γ D.θ (a.out * j) : cyc ζ) : ℂ)).symm)
    (by
      have step : ∀ h ∈ Subgroup.closure ((D.K : Set G) ∪ D.g '' D.W), ∀ x : G,
          Relation.EqvGen (fun a b => ∃ i, 0 < (s i a b).card)
            (DoubleCoset.mk D.Γ D.K x) (DoubleCoset.mk D.Γ D.K (x * h)) := by
        intro h hh
        induction hh using Subgroup.closure_induction with
        | mem h hh =>
          intro x
          rcases hh with hh | ⟨i, hi, rfl⟩
          · have := mk_eq D.Γ.one_mem x hh
            rw [one_mul] at this
            rw [this]; exact .refl _
          · obtain ⟨j, hj, e⟩ := hecke_edge (D.hecke i) x
            exact .rel _ _ ⟨⟨i, hi⟩, card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, e⟩⟩⟩
        | one => intro x; rw [mul_one]; exact .refl _
        | mul a b _ _ iha ihb =>
          intro x; rw [← mul_assoc]; exact .trans _ _ _ (iha x) (ihb _)
        | inv a _ ih =>
          intro x
          have := ih (x * a⁻¹)
          rw [inv_mul_cancel_right] at this
          exact .symm _ _ this
      have base : ∀ a : DoubleCosetSpace₂ D.Γ D.K, Relation.EqvGen (fun a b => ∃ i, 0 < (s i a b).card)
          (DoubleCoset.mk D.Γ D.K 1) a := by
        intro a
        obtain ⟨γ, hγ, h, hh, e⟩ := D.gen a.out
        have h3 := step h hh 1
        have h4 := mk_eq hγ h D.K.one_mem
        rw [mul_one, ← e, DoubleCoset.out_eq'] at h4
        rwa [one_mul, ← h4] at h3
      exact fun a b => .trans _ _ _ (.symm _ _ (base a)) (base b))
  constructor
  · intro e he hee
    rcases main.1 _ (hmap e he) (by rw [← map_mul, hee]) with h | h
    · exact .inl ((mat H).injective (h.trans (map_zero _).symm))
    · exact .inr ((mat H).injective (h.trans (map_one _).symm))
  · intro x hx hn
    exact (mat H).injective ((main.2 _ (hmap x hx) (hn.map _)).trans (map_zero _).symm)

end CellEstimates.HeckeCongruences
end
