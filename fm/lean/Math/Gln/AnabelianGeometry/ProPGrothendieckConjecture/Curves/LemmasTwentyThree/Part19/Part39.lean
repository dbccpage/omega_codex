import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part19

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative Subgroup
section
variable {Q A : Type} [Group Q] [CommGroup A] {O B U : Subgroup Q}
abbrev nT (h : O ≤ B) [(O.subgroupOf B).FiniteIndex] (l : O →* A) : B →* A := (l.comp (subgroupOfEquivOfLe h).toMonoidHom).transfer
def IsTransversal₂ (O B : Subgroup Q) {I : Type} (t : I → Q) : Prop := (∀ i, t i ∈ B) ∧ ∀ b ∈ B, ∃! i, (t i)⁻¹ * b ∈ O
variable (h : O ≤ B) [(O.subgroupOf B).FiniteIndex]
theorem transferNorm_eq_prod_of_isTransversal {I : Type} [Fintype I] {t : I → Q} (v : IsTransversal₂ O B t) (l : O →* A) (d : B) {π : I → I} {c : I → O} (e : ∀ i, d * t (π i) = t i * c i) : nT h l d = ∏ i, l (c i) := by
  let f : I ≃ B ⧸ O.subgroupOf B := .ofBijective (fun i => QuotientGroup.mk ⟨t i, v.1 i⟩) ⟨fun i j o => (v.2 _ (v.1 j)).unique ((QuotientGroup.eq (s := O.subgroupOf B)).1 o) (by simp), QuotientGroup.mk_surjective.forall.2 fun b => (v.2 b b.2).exists.imp fun i o => QuotientGroup.eq.2 o⟩
  have k : ∀ i, (t i)⁻¹ * (d * t (π i)) = c i := fun i => by rw [e, inv_mul_cancel_left]
  have ee : ∀ i, d⁻¹ • f i = f (π i) := fun i => inv_smul_eq_iff.2 (QuotientGroup.eq.2 (Set.mem_of_eq_of_mem (k i) (c i).2 : _ ∈ O))
  let _ := (O.subgroupOf B).fintypeQuotientOfFiniteIndex
  rw [nT, ProPGrothendieck.CurveTowers.A.P.transfer_eq_prod_of_section _ (fun q => ⟨t (f.symm q), v.1 _⟩) f.apply_symm_apply d (f.surjective.forall.2 fun i => by simp [ee, mem_subgroupOf, k])]
  exact (Fintype.prod_equiv f _ _ fun i => congrArg l (Subtype.ext ((k i).symm.trans (by simp [ee])))).symm
omit [(O.subgroupOf B).FiniteIndex] in
theorem isTransversal_quotient_out : IsTransversal₂ O B fun q : B ⧸ O.subgroupOf B => q.out.1 := ⟨fun q => q.out.2, fun b m => ⟨QuotientGroup.mk ⟨b, m⟩, (QuotientGroup.eq (s := O.subgroupOf B)).1 (QuotientGroup.out_eq' (QuotientGroup.mk ⟨b, m⟩)), fun q o => q.out_eq'.symm.trans (QuotientGroup.eq.2 o)⟩⟩
omit h [(O.subgroupOf B).FiniteIndex] in
theorem exists_injective_mul_eq_of_Tv {I : Type} {t : I → Q} (v : IsTransversal₂ O B t) (d : B) : ∃ (π : I → I) (c : I → O), π.Injective ∧ ∀ i, d * t (π i) = t i * c i := by
  choose π o using fun i => (v.2 _ (mul_mem (inv_mem d.2) (v.1 i))).exists
  exact ⟨π, fun i => ⟨_, o i⟩⁻¹, fun i j e => (v.2 _ (v.1 j)).unique (by simpa [e, mul_assoc] using mul_mem (inv_mem (o i)) (o j)) (by simp), fun i => by simp [mul_assoc]⟩
theorem transferNorm_pow_eq_mul_pow_relIndex {l l' : O →* A} {m : B →* A} {n : ℕ} (e : ∀ c, l' c ^ n = l c * m (inclusion h c)) (d : B) : nT h l' d ^ n = nT h l d * m d ^ O.relIndex B := by
  let _ := (O.subgroupOf B).fintypeQuotientOfFiniteIndex
  obtain ⟨π, c, i, o⟩ := exists_injective_mul_eq_of_Tv (isTransversal_quotient_out (O := O)) d
  have : ∀ q, m (inclusion h (c q)) = (m q.out)⁻¹ * (m d * m (π q).out) := fun q => by rw [eq_inv_mul_iff_mul_eq, ← map_mul, ← map_mul]; exact congrArg m (Subtype.ext (o q).symm)
  simp only [transferNorm_eq_prod_of_isTransversal h isTransversal_quotient_out _ d o, ← Finset.prod_pow, e, this, Finset.prod_mul_distrib, (Finite.injective_iff_bijective.1 i).prod_comp fun q => m q.out, Finset.prod_inv_distrib, inv_mul_cancel_comm_assoc,
    Finset.prod_const, Finset.card_univ, relIndex, index, Nat.card_eq_fintype_card]
end
theorem Nm_trans₂ {p : ℕ} [Fact p.Prime] {Y : A.P.Su p} {O B U : Subgroup Y.Q} {τ : U →* _} {s : B →* _} {l : O →* _} {c} (a : NormCongruentModulo τ s c) (b : NormCongruentModulo s l c) : NormCongruentModulo τ l c := by
  obtain ⟨⟨h, i, a⟩, h', i', b⟩ := And.intro a b
  have : (O.subgroupOf U).FiniteIndex := ⟨relIndex_ne_zero_trans i'.1 i.1⟩
  refine ⟨h'.trans h, this, fun d => ?_⟩
  let _ := (O.subgroupOf B).fintypeQuotientOfFiniteIndex
  let _ := (B.subgroupOf U).fintypeQuotientOfFiniteIndex
  obtain ⟨π, x, -, o⟩ := exists_injective_mul_eq_of_Tv (isTransversal_quotient_out (O := B)) d
  choose ρ y _ o' using fun q => exists_injective_mul_eq_of_Tv (isTransversal_quotient_out (O := O)) (x q)
  have u := transferNorm_eq_prod_of_isTransversal (h'.trans h) (t := fun z : (U ⧸ B.subgroupOf U) × (B ⧸ O.subgroupOf B) => z.1.out.1 * z.2.out.1) ⟨fun z => mul_mem z.1.out.2 (h z.2.out.2), fun u m => by
    obtain ⟨q, e, w⟩ := (isTransversal_quotient_out (O := B)).2 u m
    obtain ⟨q', e', w'⟩ := (isTransversal_quotient_out (O := O)).2 _ e
    refine ⟨(q, q'), by simpa only [mul_inv_rev, mul_assoc] using e', fun ⟨r, r'⟩ k => ?_⟩
    simp only [mul_inv_rev, mul_assoc] at k
    obtain rfl := w r ((mul_mem_cancel_left (inv_mem r'.out.2)).1 (h' k))
    rw [w' r' k]⟩ l d (π := fun z => (π z.1, ρ z.1 z.2)) (c := fun z => y z.1 z.2) fun z => by rw [← mul_assoc, o, mul_assoc, o', mul_assoc]
  have := dvd_add (Finset.dvd_sum fun q (_ : q ∈ Finset.univ) => b (x q)) (a d)
  rwa [Finset.sum_sub_distrib, ← toAdd_prod, ← toAdd_prod, ← transferNorm_eq_prod_of_isTransversal h isTransversal_quotient_out s d o, sub_add_sub_cancel, Finset.prod_congr rfl fun q _ => transferNorm_eq_prod_of_isTransversal h' isTransversal_quotient_out l _ (o' q), ← Fintype.prod_prod_type', ← u] at this
theorem card_doubleCoset_add_eq_mul_card {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] {O B K : Subgroup Q} [B.FiniteIndex] (χ : B →* Multiplicative (ZMod p)) (hO : ∀ b : B, b.1 ∈ O ↔ χ b = 1) (le : O ≤ B) {g : B} (n : χ g ≠ 1) (J : Finset Q)
    (i : ∀ z ∈ J, ∀ z' ∈ J, (∃ u ∈ B, ∃ k ∈ K, z' = u * z * k) → z' = z) (r : ∀ q : Q, (∃ d : B, q⁻¹ * d * q ∈ K ∧ χ d ≠ 1) ↔ ∃ z ∈ J, ∃ u ∈ B, ∃ k ∈ K, q = u * z * k) :
    Nat.card (DoubleCoset.Quotient (O : Set Q) K) + (p - 1) * J.card = p * Nat.card (DoubleCoset.Quotient (B : Set Q) K) := by
  classical
  have : Finite (DoubleCoset.Quotient (B : Set Q) K) := .of_surjective (fun q : Q ⧸ B => DoubleCoset.mk B K q.out⁻¹) (Quotient.mk''_surjective.forall.2 fun a =>
    ⟨QuotientGroup.mk a⁻¹, ((CompatibilityTheory.DoubleCoset.eq B K _ _).2 ⟨_, QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := B) a⁻¹)), 1, one_mem _, by simp⟩).symm⟩)
  have := Fintype.ofFinite (DoubleCoset.Quotient (B : Set Q) K)
  let f := fun x : DoubleCoset.Quotient (O : Set Q) K => DoubleCoset.mk B K x.out
  have f1 : ∀ a, f (DoubleCoset.mk O K a) = DoubleCoset.mk B K a := fun a => (CompatibilityTheory.DoubleCoset.eq ..).2 (((CompatibilityTheory.DoubleCoset.eq ..).1 (CompatibilityTheory.DoubleCoset.out_eq' _ _ (DoubleCoset.mk O K a))).imp fun _ o => ⟨le o.1, o.2⟩)
  let φ := fun (g : B) y (m : ZMod p) => (⟨DoubleCoset.mk O K ((g ^ m.val).1 * Quotient.out y), (f1 _).trans (((CompatibilityTheory.DoubleCoset.eq ..).2 ⟨_, (g ^ m.val).2, 1, one_mem _, (mul_one _).symm⟩).symm.trans (CompatibilityTheory.DoubleCoset.out_eq' _ _ y))⟩ : {x // f x = y})
  have pw : ∀ g (m : ZMod p), (χ (g ^ m.val)).toAdd = m * (χ g).toAdd := fun g m => by simp
  have su : ∀ g y, χ g ≠ 1 → (φ g y).Surjective := fun g y n ⟨x, e⟩ => by
    obtain ⟨b, m, k, m', e⟩ := (CompatibilityTheory.DoubleCoset.eq ..).1 ((CompatibilityTheory.DoubleCoset.out_eq' _ _ y).trans e.symm)
    refine ⟨(χ ⟨b, m⟩).toAdd / (χ g).toAdd, Subtype.ext (((CompatibilityTheory.DoubleCoset.eq ..).2 ⟨_, (hO (⟨b, m⟩ * (g ^ ((χ ⟨b, m⟩).toAdd / (χ g).toAdd).val)⁻¹)).2 ?_, k, m', e.trans (by simp [mul_assoc])⟩).trans (CompatibilityTheory.DoubleCoset.out_eq' _ _ x))⟩
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact toAdd.injective ((pw _ _).trans (div_mul_cancel₀ _ n)).symm
  have := fun y => Finite.of_surjective _ (su g y n)
  have cd : ∀ y, Nat.card {x // f x = y} + (if y ∈ J.image (DoubleCoset.mk B K) then p - 1 else 0) = p := fun y => by
    have := (r y.out).trans ((exists_congr fun z => and_congr_right' ((CompatibilityTheory.DoubleCoset.eq ..).symm.trans (by rw [CompatibilityTheory.DoubleCoset.out_eq']))).trans Finset.mem_image.symm)
    split_ifs with m
    · obtain ⟨d, a, b⟩ := this.2 m
      have : ∀ j, φ d y j = φ d y 0 := fun j => Subtype.ext ((CompatibilityTheory.DoubleCoset.eq ..).2 ⟨1, one_mem _, _, pow_mem a j.val, by simp [← mul_assoc, conj_pow (a := y.out⁻¹) |> (by simpa using ·)]⟩).symm
      rw [Nat.card_eq_one_iff_unique.2 ⟨⟨(su d y b).forall₂.2 fun i j => (this i).trans (this j).symm⟩, ⟨φ d y 0⟩⟩, add_tsub_cancel_of_le hp.1.one_le]
    rw [← Nat.card_eq_of_bijective _ ⟨fun i j e => ?_, su g y n⟩, Nat.card_zmod, add_zero]
    obtain ⟨o, a, k, b, e⟩ := (CompatibilityTheory.DoubleCoset.eq ..).1 (congrArg Subtype.val e)
    have := not_not.1 fun w => m (this.1 ⟨(⟨o, le a⟩ * g ^ i.val)⁻¹ * g ^ j.val, by rwa [coe_mul, mul_assoc, mul_assoc, e, ← mul_assoc o, mul_assoc _ _ k, coe_inv, coe_mul, inv_mul_cancel_left, inv_mul_cancel_left], w⟩)
    rw [map_mul, map_inv, inv_mul_eq_one, map_mul, (hO ⟨o, le a⟩).1 a, one_mul] at this
    exact mul_right_cancel₀ (show (χ g).toAdd ≠ 0 from n) ((pw g i).symm.trans (this ▸ pw g j))
  have := Finset.sum_congr (s₁ := Finset.univ) rfl fun y _ => cd y
  rwa [Finset.sum_add_distrib, ← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv f), Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_image_of_injOn fun z a z' b e => (i z a z' b ((CompatibilityTheory.DoubleCoset.eq ..).1 e)).symm,
    Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm _ p, Finset.card_univ, ← Nat.card_eq_fintype_card] at this
end ProPGrothendieck.CurveTowers.W
