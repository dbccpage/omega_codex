import Gln.ArtinConjecture.GaloisFields.Topology.PoincareDuality.ComponentCount
import Gln.ArtinConjecture.GaloisFields.Topology.PoincareDuality.PrismIdentity
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IntersectionSignPoincareDuality
open ArtinGaloisProofs.CapProductCycle
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def pad {m : ℕ} (hm : 0 < m) (y : Fin m → X.H) : ℕ → X.H := fun k => if h : k < m then y ⟨k, h⟩ else y ⟨0, hm⟩

lemma pad_cone {m : ℕ} (hm : 0 < m) {y : Fin m → X.H} (hy : ∀ i, y i ∈ X.cone) (k : ℕ) : pad X hm y k ∈ X.cone := by
  unfold pad; split_ifs <;> exact hy _

lemma pad_val {m : ℕ} (hm : 0 < m) (y : Fin m → X.H) (i : Fin m) : pad X hm y i = y i := dif_pos i.isLt

def IsSmallForPoints (c : ℝ) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (L : ℕ) (x : ℕ → X.H) : Prop :=
  (∃ C, IsCompact C ∧ C ⊆ X.cone ∧ CarriesIntersectionCounts X C q L x ∧ ∀ y ∈ C, ¬ X.Short c (y, q)) ∧
  ∀ y ∈ tsupport (bump X (rep X (x 0, q)).2), ¬ X.Short c (y, (rep X (x 0, q)).2)

lemma exists_small_of_le (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (L : ℕ) (x : ℕ → X.H) : ∃ c₁ > 0, ∀ c ≤ c₁, IsSmallForPoints X c q L x := by
  obtain ⟨C, hC, hC', hcar⟩ := exists_compact_subset_cone_carr X q L x
  obtain ⟨hc, hs, hn, hsub, hi⟩ := bump_spec X (rep X (x 0, q)).2
  obtain ⟨c₁, h₁, k₁⟩ := not_short X hC hC' q
  obtain ⟨c₂, h₂, k₂⟩ := not_short X hs (fun y hy => (hsub hy).1) (rep X (x 0, q)).2
  exact ⟨min c₁ c₂, lt_min h₁ h₂, fun c hc => ⟨⟨C, hC, hC', hcar, fun y hy => k₁ y hy c (le_trans hc (min_le_left _ _))⟩,
    fun y hy => k₂ y hy c (le_trans hc (min_le_right _ _))⟩⟩

lemma gl_act (g : GL (Fin N) K) (c i : ℕ) (u x : ℕ → X.H) :
    gl c i (fun k => X.act g (u k)) (fun k => X.act g (x k)) = fun k => X.act g (gl c i u x k) := by
  funext k; simp only [gl]; split_ifs <;> rfl

lemma TS_linear_combination (hS : X.Std) {ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ} (hch : ∀ σ ∈ ch.support, ∀ i, (σ i).1 ∈ X.cone)
    {C : Set X.H} (hC : IsCompact C) (hC' : C ⊆ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (a b : ℂ) {f g : (ℕ → X.H) → ℂ}
    (hf : Supp X C (Fintype.card X.ι) f) (hg : Supp X C (Fintype.card X.ι) g) :
    ChainValueAtComponent X ch q (fun u => a * f u + b * g u) = a * ChainValueAtComponent X ch q f + b * ChainValueAtComponent X ch q g := by
  have h := TS_finset_sum X hS hch hC hC' q (Finset.univ : Finset Bool) (fun t => if t then a else b) (fun t => if t then f else g)
    fun t _ => by
      cases t
      · exact hg
      · exact hf
  simpa using h

def ev {m : ℕ} (G : X.VertexCochain m) (a : FiniteAdelicGeneralLinear₂ K N) (v : X.δ → ℂ) (f : ℕ → X.H) : ℂ := G a (fun k : Fin (m + 1) => f k) ⬝ᵥ v

def hom (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) {m : ℕ} (G : X.VertexCochain m) (a : FiniteAdelicGeneralLinear₂ K N) (w : ℕ → X.H) : X.δ → ℂ :=
  fun ξ => ChainValueAtComponent X ch (QuotientGroup.mk a) fun u => ∑ i ∈ Finset.range m,
    prism (fun r b => ComponentAveragedIntersection X r b (QuotientGroup.mk a)) (fun f => G a (fun k : Fin (m + 1) => f k) ξ) (Fintype.card X.ι) i u w

variable (hS : X.Std) {ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ} (hch : ∀ σ ∈ ch.support, ∀ i, (σ i).1 ∈ X.cone)
  {m : ℕ} (G : X.VertexCochain m) (hmd : m < Fintype.card X.ι)
include hS hch hmd

lemma prism_supp {C : Set X.H} {q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U} {L : ℕ} {x : ℕ → X.H} (hcar : CarriesIntersectionCounts X C q L x) (P : (ℕ → X.H) → ℂ)
    (w : ℕ → X.H) (hw : ∀ l < m, ∃ i < L, w l = x i) (i : ℕ) (hi : i < m) :
    Supp X C (Fintype.card X.ι) fun u => prism (fun r b => ComponentAveragedIntersection X r b q) P (Fintype.card X.ι) i u w := by
  intro u hu hne
  exact meets_mono X (Nat.sub_le _ _) (hcar _ _ (by omega) u w (fun l hl => hu l (by omega))
    (fun l hl => hw l (by omega)) (left_ne_zero_of_mul hne))

lemma hom_dot (a : FiniteAdelicGeneralLinear₂ K N) (w : ℕ → X.H) (v : X.δ → ℂ) :
    hom X ch G a w ⬝ᵥ v = ChainValueAtComponent X ch (QuotientGroup.mk a) fun u => ∑ i ∈ Finset.range m,
      prism (fun r b => ComponentAveragedIntersection X r b (QuotientGroup.mk a)) (ev X G a v) (Fintype.card X.ι) i u w := by
  obtain ⟨C, hC, hC', hcar⟩ := exists_compact_subset_cone_carr X (QuotientGroup.mk a) m w
  rw [dotProduct_comm, dotProduct]
  simp only [hom]
  rw [← TS_finset_sum X hS hch hC hC' _ Finset.univ v _ fun ξ _ u hu hne => ?_]
  · refine congrArg _ (funext fun u => ?_)
    simp only [prism, ev, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ξ _ => by ring
  · obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact prism_supp X hS hch hmd hcar _ w (fun l hl => ⟨l, hl, rfl⟩) i (Finset.mem_range.1 hi) u hu hne

lemma hom_eqv (hG : ∀ (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N), ∀ u ∈ X.U, ∀ y : Fin (m + 1) → X.H, (∀ i, y i ∈ X.cone) →
      G (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ false g *ᵥ G a y)
    (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) {e : FiniteAdelicGeneralLinear₂ K N} (he : e ∈ X.U) (w : ℕ → X.H) (hw : ∀ l, w l ∈ X.cone) :
    hom X ch G (iK K N g * a * e) (fun i => X.act g (w i)) = X.ρ false g *ᵥ hom X ch G a w := by
  funext ξ
  obtain ⟨C, hC, hC', hcar⟩ := exists_compact_subset_cone_carr X (QuotientGroup.mk a) m w
  simp only [Matrix.mulVec, dotProduct, hom]
  rw [mk_act X g a he, TS_smul_eq_TS_act, ← TS_finset_sum X hS hch hC hC' _ Finset.univ _ _ fun η _ u hu hne => ?_]
  · refine TS_congr_on_cone X _ hch fun u hu => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [prism]
    rw [SJ_act_invariant X hS g _ _ _ u w fun l _ => hw l, gl_act, hG g a e he _ fun k => ?_]
    · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun η _ => by ring
    · simp only [gl]; split_ifs
      · exact hu _ (by omega)
      · exact hw _
  · obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact prism_supp X hS hch hmd hcar _ w (fun l hl => ⟨l, hl, rfl⟩) i (Finset.mem_range.1 hi) u hu hne

theorem main_id {c : ℝ} (hF : X.IsFund (oX X) c ch) (a : FiniteAdelicGeneralLinear₂ K N) (x : ℕ → X.H) (hx : ∀ l, x l ∈ X.cone)
    (hsm : IsSmallForPoints X c (QuotientGroup.mk a) (m + 1) x) (v : X.δ → ℂ)
    (hG : ∀ (a : FiniteAdelicGeneralLinear₂ K N) (y : Fin (m + 2) → X.H), (∀ i, y i ∈ X.cone) →
      ∑ k : Fin (m + 2), ((-1 : ℂ) ^ k.val) • G a (y ∘ k.succAbove) = 0) :
    (-1 : ℂ) ^ m * ChainValueAtComponent X ch (QuotientGroup.mk a)
        (fun u => diag (fun r b => ComponentAveragedIntersection X r b (QuotientGroup.mk a)) (ev X G a v) (Fintype.card X.ι) m u x) =
      (-1 : ℂ) ^ (Fintype.card X.ι + 1) * ev X G a v x -
        ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (hom X ch G a (fun k => x (sk j k)) ⬝ᵥ v) := by
  obtain ⟨⟨C, hC, hC', hcar, hns⟩, hdeg⟩ := hsm
  set q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U := QuotientGroup.mk a with hq
  set J := fun r b => ComponentAveragedIntersection X r b q
  set P := ev X G a v
  have hPc : ∀ f f' : ℕ → X.H, (∀ l < m + 1, f l = f' l) → P f = P f' := fun f f' h => by
    simp only [P, ev, h _ (Fin.isLt _)]
  have hP : ∀ f : ℕ → X.H, (∀ l < m + 2, f l ∈ X.cone) →
      ∑ k ∈ Finset.range (m + 2), (-1 : ℂ) ^ k * P (fun l => f (sk k l)) = 0 := fun f hf => by
    have h := congrArg (fun w => w ⬝ᵥ v) (hG a (fun i => f i) fun i => hf _ i.isLt)
    simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul, Function.comp_def, sk_val] at h
    exact (Fin.sum_univ_eq_sum_range (fun k => (-1 : ℂ) ^ k * P fun l => f (sk k l)) (m + 2)).symm.trans h
  have hT : ChainValueAtComponent X ch q (fun u => -(J (Fintype.card X.ι) 1 u x * P x) + ((-1 : ℂ) ^ m * diag J P (Fintype.card X.ι) m u x +
      ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * ∑ i ∈ Finset.range m, prism J P (Fintype.card X.ι) i u (fun k => x (sk j k)))) = 0 := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · refine (TS_congr_on_cone X q hch (f' := fun _ => 0) fun u hu => ?_).trans (by simp [ChainValueAtComponent])
      subst hm
      have e : P (gl ((Fintype.card X.ι) - 1) 0 u x) = P x := by
        have h := hP (fun k => if k = 0 then u ((Fintype.card X.ι) - 1) else x 0) fun l _ => by
          split_ifs
          · exact hu _ (by omega)
          · exact hx _
        simp only [zero_add, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, one_mul, neg_one_mul,
          ← sub_eq_add_neg, sub_eq_zero] at h
        refine Eq.trans ?_ (h.symm.trans (hPc _ _ fun l hl => ?_))
        · exact hPc _ _ fun l hl => by obtain rfl : l = 0 := (by omega); simp [gl, sk]
        · obtain rfl : l = 0 := (by omega)
          simp [sk]
      simp only [diag, Nat.sub_zero, zero_add, e, Finset.range_zero, Finset.sum_empty, mul_zero, Finset.sum_range_one, pow_zero, one_mul]
      ring
    · rw [← TS_alternating_face_sum_eq_zero X hS hF hC hC' q hns (by omega) (fun u => ∑ i ∈ Finset.range m, (-1 : ℂ) ^ ((Fintype.card X.ι) + i) * side J P (Fintype.card X.ι) i x u)
        (fun u u' h => ?_) fun u hu hne => ?_]
      · refine TS_congr_on_cone X q hch fun u hu => ?_
        have h := prism_id (· ∈ X.cone) J P (Fintype.card X.ι) m hmd (fun r b u u' y y' h1 h2 => SJ_congr_of_eq_on_initial X r b q h1 h2)
          (fun r b u y hrb h1 _ => SJ_alternating_face_sum_eq X q r b u y hrb h1) hPc hP u x hu fun l _ => hx l
        simp only [Finset.mul_sum] at h ⊢
        rw [Finset.sum_comm (s := Finset.range (m + 1)) (t := Finset.range m), ← add_assoc, ← h,
          Finset.sum_comm (s := Finset.range (Fintype.card X.ι)) (t := Finset.range m)]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      · refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.1 hi
        simp only [side, J]
        rw [SJ_congr_of_eq_on_initial X _ _ q (fun l hl => h l (by omega)) (fun _ _ => rfl), hPc (gl ((Fintype.card X.ι) - 2 - i) i u x) (gl ((Fintype.card X.ι) - 2 - i) i u' x)
          fun l _ => by simp only [gl]; split_ifs; exacts [h _ (by omega), rfl]]
      · obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have := Finset.mem_range.1 hi
        exact meets_mono X (by omega) (hcar _ _ (by omega) u x (fun l hl => hu l (by omega))
          (fun l hl => ⟨l, by omega, rfl⟩) (left_ne_zero_of_mul (right_ne_zero_of_mul hne)))
  have sA : Supp X C (Fintype.card X.ι) fun u => J (Fintype.card X.ι) 1 u x := fun u hu hne =>
    hcar _ _ rfl u x hu (fun l hl => ⟨l, by omega, rfl⟩) hne
  have sB : Supp X C (Fintype.card X.ι) fun u => diag J P (Fintype.card X.ι) m u x := fun u hu hne =>
    meets_mono X (Nat.sub_le _ _) (hcar _ _ (by omega) u x (fun l hl => hu l (by omega))
      (fun l hl => ⟨l, hl, rfl⟩) (left_ne_zero_of_mul hne))
  have sC : ∀ j ∈ Finset.range (m + 1), Supp X C (Fintype.card X.ι) fun u => ∑ i ∈ Finset.range m, prism J P (Fintype.card X.ι) i u fun k => x (sk j k) :=
    fun j _ u hu hne => by
      obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact prism_supp X hS hch hmd hcar P _ (fun l hl => ⟨sk j l, by simp only [sk]; split_ifs <;> omega, rfl⟩)
        i (Finset.mem_range.1 hi) u hu hne
  let S := fun u => ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * ∑ i ∈ Finset.range m, prism J P (Fintype.card X.ι) i u fun k => x (sk j k)
  let T := fun u => (-1 : ℂ) ^ m * diag J P (Fintype.card X.ι) m u x + 1 * S u
  have sS : Supp X C (Fintype.card X.ι) S := fun u hu hne => by
    obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact sC j hj u hu (right_ne_zero_of_mul hne)
  have sT : Supp X C (Fintype.card X.ι) T := fun u hu hne => by
    by_contra hm'
    exact hne (by
      simp only [T, not_imp_comm.1 (sB u hu) hm', not_imp_comm.1 (sS u hu) hm', mul_zero, add_zero])
  have e0 : ChainValueAtComponent X ch q (fun u => J (Fintype.card X.ι) 1 u x) = (-1 : ℂ) ^ ((Fintype.card X.ι) + 1) := by
    obtain ⟨g, hg⟩ : ∃ g, g = gz X (x 0, q) := ⟨_, rfl⟩
    have hz := congrArg Prod.snd (eq_vact_gz_rep X (x 0, q))
    simp only [Setup.vertexAction₂, ← hg] at hz
    rw [← degree X hS hF (rep X (x 0, q)).2 hdeg]
    simp only [J, ComponentAveragedIntersection, smear, Fin.val_eq_zero, ← hg]
    nth_rewrite 1 [hz]
    rw [TS_smul_eq_TS_act]
    simp only [Jc_act_map_eq X g _ _ _ (fun _ : Fin 1 => ν0 X (rep X (x 0, q)).2) fun _ => ν0_good X _]
  have e1 : ChainValueAtComponent X ch q (fun u => (-P x) * J (Fintype.card X.ι) 1 u x + 1 * T u) = 0 := by
    rw [← hT]
    exact congrArg _ (funext fun u => by simp only [T, S]; ring)
  rw [TS_linear_combination X hS hch hC hC' q _ _ sA sT, e0, TS_linear_combination X hS hch hC hC' q _ _ sB sS,
    TS_finset_sum X hS hch hC hC' q _ _ _ sC] at e1
  simp only [hom_dot X hS hch G hmd]
  linear_combination e1

end ArtinGaloisProofs.IntersectionSignPoincareDuality
