import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Norm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part49
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part02.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.TwistedRanks.LimitCharacter

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open ProPGrothendieck.CurveTowers Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt mem_level_iff_pow_dvd isOpen_level_of_continuous)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup)
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
variable (p) in
def pmC (N H : Subgroup P) : Submodule ℤ_[p] (P → ℤ_[p]) where
  carrier := {E | ContinuousOn E H ∧ (∀ a ∈ H, ∀ b ∈ H, E (a * b) = E a + E b) ∧ ∀ d ∈ N, E d = 0}
  add_mem' h k := ⟨h.1.add k.1, fun a m b n => by simp only [Pi.add_apply, h.2.1 a m b n, k.2.1 a m b n]; ring, fun d m => by simp [h.2.2 d m, k.2.2 d m]⟩
  zero_mem' := ⟨continuousOn_const, fun _ _ _ _ => (add_zero _).symm, fun _ _ => rfl⟩
  smul_mem' x _ h := ⟨h.1.const_smul x, fun a m b n => by simp only [Pi.smul_apply, h.2.1 a m b n, smul_add], fun d m => by simp [h.2.2 d m]⟩
omit [TopologicalSpace P] in
def normalizesSubgroup (V D : Subgroup P) : Prop := ∀ d ∈ D, ∀ s ∈ V, s⁻¹ * d * s ∈ D
omit [TopologicalSpace P] in
def isTransversalFamily (V D : Subgroup P) {ι : Type} (u : ι → P) : Prop := (∀ i, u i ∈ V) ∧ (∀ i j, (u i)⁻¹ * u j ∈ D → i = j) ∧ ∀ v ∈ V, ∃ i, (u i)⁻¹ * v ∈ D
variable {N H V D O : Subgroup P} {E y : P → ℤ_[p]} {ι : Type} {u : ι → P} {a d : P}
def pmH (h : E ∈ pmC p N H) : H →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun d => ofAdd (E d)) fun a b => h.2.1 a a.2 b b.2
theorem continuous_padicHomOn_toMonoidHom (h : E ∈ pmC p N H) : Continuous (pmH h) := continuousOn_iff_continuous_domRestrict.1 h.1
theorem padicHomOn_map_inv (h : E ∈ pmC p N H) (m : d ∈ H) : E d⁻¹ = -E d := map_inv (pmH h) ⟨d, m⟩
theorem padicHomOn_map_pow (h : E ∈ pmC p N H) (m : d ∈ H) (n : ℕ) : E (d ^ n) = n * E d := (map_pow (pmH h) ⟨d, m⟩ n).trans (nsmul_eq_mul n (E d))
theorem pmC_apply_conj (h : E ∈ pmC p N H) (m : d ∈ H) (k : a ∈ H) : E (a⁻¹ * d * a) = E d := by
  rw [h.2.1 _ (mul_mem (inv_mem k) m) _ k, h.2.1 _ (inv_mem k) _ m, padicHomOn_map_inv h k]; ring
theorem exists_padicHomOn_eq_toAdd (l : N ≤ H) (e : H →* Multiplicative ℤ_[p]) (c : Continuous e) (k : ∀ d : H, d.1 ∈ N → e d = 1) : ∃ E ∈ pmC p N H, ∀ d : H, E d = (e d).toAdd := by
  classical
  obtain ⟨E, o⟩ : ∃ E : P → ℤ_[p], ∀ d : H, E d = (e d).toAdd := ⟨fun d => if m : d ∈ H then (e ⟨d, m⟩).toAdd else 0, fun d => dif_pos d.2⟩
  refine ⟨E, ⟨continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp c).congr fun d => (o d).symm), fun a m b n => ?_, fun d m => (o ⟨d, l m⟩).trans (congrArg toAdd (k _ m))⟩, o⟩
  exact (o (⟨a, m⟩ * ⟨b, n⟩)).trans (by rw [map_mul, toAdd_mul, ← o, ← o])
theorem padicHomOn_comp (h : E ∈ pmC p N H) {φ : P → P} (c : Continuous φ) (m : ∀ a b, φ (a * b) = φ a * φ b) (k : ∀ d ∈ D, φ d ∈ H) (n : ∀ d ∈ N, φ d ∈ N) : (fun d => E (φ d)) ∈ pmC p N D :=
  ⟨h.1.comp c.continuousOn k, fun a x b z => by simp only [m, h.2.1 _ (k a x) _ (k b z)], fun d x => h.2.2 _ (n d x)⟩
theorem mem_pmC_of_le (h : E ∈ pmC p N H) (l : D ≤ H) : E ∈ pmC p N D := padicHomOn_comp h continuous_id (fun _ _ => rfl) l fun _ x => x
theorem padicHomOn_comp_conj [IsTopologicalGroup P] (h : E ∈ pmC p N D) (k : normalizesSubgroup V D) (n : normalizesSubgroup V N) (m : a ∈ V) : (fun d => E (a⁻¹ * d * a)) ∈ pmC p N D :=
  padicHomOn_comp h (by fun_prop) (fun _ _ => by group) (fun d x => k d x a m) fun d x => n d x a m
theorem pmC_apply_conj_mul (h : E ∈ pmC p N D) (k : normalizesSubgroup V D) (m : d ∈ D) : ∀ v ∈ V, ∀ w ∈ D, E ((v * w)⁻¹ * d * (v * w)) = E (v⁻¹ * d * v) := fun v x w z => by
  rw [← pmC_apply_conj h (k d m v x) z]; congr 1; group
theorem mem_pmC_of_eq_mul (h : E ∈ pmC p N H) (l : N ≤ H) {x : ℤ_[p]} (n : x ≠ 0) (e : ∀ d ∈ H, E d = x * y d) : y ∈ pmC p N H :=
  ⟨((continuous_const_mul x).isClosedEmbedding (mul_right_injective₀ n)).isInducing.continuousOn_iff.2 (h.1.congr fun d m => (e d m).symm),
    fun a m b k => mul_left_cancel₀ n (by rw [mul_add, ← e _ m, ← e _ k, ← e _ (mul_mem m k), h.2.1 a m b k]), fun d m => mul_left_cancel₀ n (by rw [← e d (l m), h.2.2 d m, mul_zero])⟩
omit [Group P] [TopologicalSpace P] in
theorem exists_eq_prime_pow_mul_not_dvd_on {H : Set P} (m : d ∈ H) (n : E d ≠ 0) : ∃ (j : ℕ) (y : P → ℤ_[p]), (∀ d ∈ H, E d = p ^ j * y d) ∧ ∃ d ∈ H, ¬ (p : ℤ_[p]) ∣ y d := by
  classical
  have ex : ∃ j, ∃ d ∈ H, ¬ (p : ℤ_[p]) ^ (j + 1) ∣ E d := by
    obtain ⟨j, o⟩ := FiniteMultiplicity.of_prime_left (PadicInt.prime_p (p := p)) n
    exact ⟨j, d, m, o⟩
  have : ∀ d, ∃ z, d ∈ H → E d = p ^ Nat.find ex * z := fun d => by
    by_cases m : d ∈ H
    · rcases e : Nat.find ex with _ | j
      · exact ⟨E d, fun _ => by simp⟩
      · have := Nat.find_min ex (m := j) (by omega)
        push Not at this
        exact (this d m).imp fun _ o _ => o
    · exact ⟨0, fun o => (m o).elim⟩
  choose y hy using this
  obtain ⟨d, m, o⟩ := Nat.find_spec ex
  exact ⟨_, y, hy, d, m, fun k => o (by rw [hy d m, pow_succ]; exact mul_dvd_mul_left _ k)⟩
section
omit [TopologicalSpace P]
theorem inv_mul_mem_of_inv_mul_mem_of_inv_mul_mem {b : P} (h : a⁻¹ * b ∈ D) (k : a⁻¹ * d ∈ D) : b⁻¹ * d ∈ D := by simpa [mul_assoc] using mul_mem (inv_mem h) k
theorem sum_eq_sum_of_isTransversalFamily {ι' M : Type} [AddCommMonoid M] [Fintype ι] [Fintype ι'] {u' : ι' → P} (h : isTransversalFamily V D u) (h' : isTransversalFamily V D u') (F : P → M) (r : ∀ v ∈ V, ∀ w ∈ D, F (v * w) = F v) : ∑ j, F (u' j) = ∑ i, F (u i) := by
  choose f hf using fun j => h.2.2 _ (h'.1 j)
  have b : f.Bijective := ⟨fun i j e => h'.2.1 i j (inv_mul_mem_of_inv_mul_mem_of_inv_mul_mem (hf i) (e ▸ hf j)), fun i => by
    obtain ⟨j, o⟩ := h'.2.2 _ (h.1 i)
    exact ⟨j, h.2.1 _ _ (by simpa [mul_assoc] using mul_mem (hf j) o)⟩⟩
  rw [← b.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [← r _ (h.1 _) _ (hf j), mul_inv_cancel_left]
theorem isTransversalFamily_quotient_out (V D : Subgroup P) : isTransversalFamily V D fun q : V ⧸ D.subgroupOf V => q.out.1 :=
  ⟨fun q => q.out.2, fun i j o => by rw [← i.out_eq', ← j.out_eq']; exact QuotientGroup.eq.2 o, fun v m => ⟨(⟨v, m⟩ : V), (QuotientGroup.eq (s := D.subgroupOf V)).1 (QuotientGroup.out_eq' _)⟩⟩
theorem isTransversalFamily_comp [Finite ι] (h : isTransversalFamily V D u) (f : P → P) (m : ∀ v ∈ V, f v ∈ V) (k : ∀ v ∈ V, ∀ w ∈ V, (f v)⁻¹ * f w ∈ D → v⁻¹ * w ∈ D) : isTransversalFamily V D fun i => f (u i) := by
  have i : ∀ i j, (f (u i))⁻¹ * f (u j) ∈ D → i = j := fun i j o => h.2.1 i j (k _ (h.1 i) _ (h.1 j) o)
  refine ⟨fun i => m _ (h.1 i), i, fun v o => ?_⟩
  choose g hg using fun j => h.2.2 _ (m _ (h.1 j))
  obtain ⟨x, z⟩ := h.2.2 v o
  obtain ⟨j, rfl⟩ := Finite.surjective_of_injective (f := g) (fun x j e => i x j (inv_mul_mem_of_inv_mul_mem_of_inv_mul_mem (hg x) (e ▸ hg j))) x
  exact ⟨j, inv_mul_mem_of_inv_mul_mem_of_inv_mul_mem (hg j) z⟩
theorem normal_subgroupOf_of_normalizesSubgroup (k : normalizesSubgroup V D) : (D.subgroupOf V).Normal := ⟨fun d m s => by simpa [Subgroup.mem_subgroupOf] using k d m _ (inv_mem s.2)⟩
theorem pow_relIndex_mem_of_normalizesSubgroup (k : normalizesSubgroup V D) (m : d ∈ V) : d ^ D.relIndex V ∈ D := have := normal_subgroupOf_of_normalizesSubgroup k; (D.subgroupOf V).pow_index_mem ⟨d, m⟩
theorem normalizesSubgroup_of_kp {c : MulAut P} (k : StabilisesSubgroupJointly c V D) : normalizesSubgroup V D := fun d m s o => by simpa using (k d m).2 _ (inv_mem o)
end
theorem padicInt_not_dvd_natCast_of_not_dvd {n : ℕ} (h : ¬ p ∣ n) : ¬ (p : ℤ_[p]) ∣ n := fun k => h ((ZMod.natCast_eq_zero_iff n p).1 (by simpa using (FreeQuotientUniqueCurveFinGen.a2_z _).2 k))
theorem padicInt_isUnit_of_not_dvd {x : ℤ_[p]} (h : ¬ (p : ℤ_[p]) ∣ x) : IsUnit x := PadicInt.isUnit_iff.2 (x.norm_le_one.antisymm (not_lt.1 fun o => h ((PadicInt.norm_lt_one_iff_dvd x).1 o)))
theorem toAdd_transfer_eq_sum_conj [Fintype ι] [(D.subgroupOf V).FiniteIndex] (t : isTransversalFamily V D u) (k : normalizesSubgroup V D) (h : y ∈ pmC p N D) (l : D.subgroupOf V →* Multiplicative ℤ_[p]) (e : ∀ x, (l x).toAdd = y x) (d : V) (m : d.1 ∈ D) :
    (l.transfer d).toAdd = ∑ i, y ((u i)⁻¹ * d * u i) := by
  let _ := (D.subgroupOf V).fintypeQuotientOfFiniteIndex
  rw [ProPGrothendieck.SO.U.transfer_toAdd_eq_finsum l fun x => k _ m _ x.2, finsum_eq_sum_of_fintype, ← sum_eq_sum_of_isTransversalFamily t (isTransversalFamily_quotient_out V D) (fun v => y (v⁻¹ * d * v)) (pmC_apply_conj_mul h k m)]
  exact Finset.sum_congr rfl fun q _ => e _
variable [IsTopologicalGroup P] [CompactSpace P]
theorem finiteIndex_of_isOpen_subgroup₂ (o : IsOpen (D : Set P)) : D.FiniteIndex := have := D.quotient_finite_of_isOpen o; Subgroup.finiteIndex_of_finite_quotient
theorem exists_padicHomOn_eq_sum_conj [Fintype ι] (t : isTransversalFamily V D u) (o : IsOpen (D : Set P)) (l : N ≤ D) (l' : D ≤ V) (k : normalizesSubgroup V D) (n : normalizesSubgroup V N) (h : y ∈ pmC p N D) : ∃ E ∈ pmC p N V, ∀ d ∈ D, E d = ∑ i, y ((u i)⁻¹ * d * u i) := by
  have := finiteIndex_of_isOpen_subgroup₂ o
  let f : D.subgroupOf V →* Multiplicative ℤ_[p] := (pmH h).comp (Subgroup.subgroupOfEquivOfLe l').toMonoidHom
  have e := toAdd_transfer_eq_sum_conj t k h f fun _ => rfl
  obtain ⟨E, a, b⟩ := exists_padicHomOn_eq_toAdd (l.trans l') f.transfer (W.part19_lemma3 (o.preimage continuous_subtype_val) ((continuous_padicHomOn_toMonoidHom h).comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)))
    fun d m => toAdd.injective ((e d (l m)).trans (Finset.sum_eq_zero fun i _ => h.2.2 _ (n _ m _ (t.1 i))))
  exact ⟨E, a, fun d m => (b ⟨d, l' m⟩).trans (e _ m)⟩
theorem exists_pmC_eq_sum_conj_transversal [Fintype ι] (fk : EveryKillingClassIsNorm p N O) (lo : V ≤ O) (t : isTransversalFamily V D u) (o : IsOpen (D : Set P)) (l : N ≤ D) (l' : D ≤ V) (k : normalizesSubgroup V D) (h : E ∈ pmC p N V) : ∃ y ∈ pmC p N D, ∀ d ∈ D, E d = ∑ i, y ((u i)⁻¹ * d * u i) := by
  have := finiteIndex_of_isOpen_subgroup₂ o
  obtain ⟨f, c, z, e⟩ := fk V lo (D.subgroupOf V) (pmH h) (Subgroup.isOpen_mono l' o) (o.preimage continuous_subtype_val) (fun _ m => l m) ⟨l.trans l', continuous_padicHomOn_toMonoidHom h, fun d m => h.2.2 d m⟩
  obtain ⟨y, a, b⟩ := exists_padicHomOn_eq_toAdd l (f.comp (Subgroup.subgroupOfEquivOfLe l').symm.toMonoidHom) (c.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _)) fun d m => z _ m
  exact ⟨y, a, fun d m => (congrArg (fun g : V →* _ => (g ⟨d, l' m⟩).toAdd) e).symm.trans (toAdd_transfer_eq_sum_conj t k a f (fun x => (b ⟨x, x.2⟩).symm) ⟨d, l' m⟩ m)⟩
omit [IsTopologicalGroup P] in
theorem pmC_surjOn_of_not_dvd (c : IsClosed (H : Set P)) (h : E ∈ pmC p N H) (m : d ∈ H) (n : ¬ (p : ℤ_[p]) ∣ E d) (x) : ∃ d ∈ H, E d = x := by
  obtain ⟨v, e⟩ := padicInt_isUnit_of_not_dvd n
  have k := (c.isCompact.image_of_continuousOn h.1).isClosed.preimage (continuous_mul_const (E d))
  obtain ⟨a, b, o⟩ := PadicInt.denseRange_natCast.induction_on (p := fun z => z * E d ∈ E '' H) (x * v⁻¹.1) k fun n => ⟨_, pow_mem m n, padicHomOn_map_pow h m n⟩
  exact ⟨a, b, by rw [o, ← e, Units.inv_mul_cancel_right]⟩
variable (p P) in
omit [IsTopologicalGroup P] [CompactSpace P] in
def fewClassesModPrime : Prop := ∀ H : Subgroup P, IsOpen (H : Set P) → ∃ U : Subgroup P, IsOpen (U : Set P) ∧ U ≤ H ∧ ∀ N, ∀ E ∈ pmC p N H, ∀ d ∈ U, (p : ℤ_[p]) ∣ E d
theorem fewClassesModPrime_of_fr (X : Fr p) : fewClassesModPrime p X.P := fun H o => by
  obtain ⟨a, b, -, -, s⟩ := X.sq.2 ⟨H, o⟩ p hp.out
  have s' := fun x : (_ → _) × (_ → _) => s (Multiplicative (ZMod p)) (IsPGroup.of_card (n := 1) (by simp)) x.1 x.2 (by simp [rel])
  choose t ht using fun x => (s' x).exists
  refine ⟨(⨅ x, (t x).ker).map H.subtype, o.isOpenMap_subtype_val _ (by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun x => (ht x).1 {1}), H.map_subtype_le _, ?_⟩
  rintro N E h _ ⟨d, m, rfl⟩
  let f : H →* Multiplicative (ZMod p) := (PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative.comp (pmH h)
  have : t (f ∘ a, f ∘ b) = f := (s' _).unique (ht _) ⟨IsLocallyConstant.iff_isOpen_fiber_apply.2 fun x => by
    convert (FreeQuotientUniqueCurveFinGen.a2_op 1).preimage ((continuous_toAdd.comp (continuous_padicHomOn_toMonoidHom h)).sub (continuous_const (y := E x))) using 1
    refine Set.ext fun z => ?_
    change PadicInt.toZMod (E z) = PadicInt.toZMod (E x) ↔ _ ∣ E z - E x
    rw [pow_one, ← FreeQuotientUniqueCurveFinGen.a2_z, map_sub, sub_eq_zero], rfl, rfl⟩
  exact (FreeQuotientUniqueCurveFinGen.a2_z _).1 (show f d = 1 from this ▸ Subgroup.mem_iInf.1 m _)
variable {γ : MulAut P}
section
omit [IsTopologicalGroup P] [CompactSpace P]
omit [TopologicalSpace P] in
theorem mulAut_pow_apply_mem_of_maps_to (k : ∀ d ∈ H, γ d ∈ H) (i : ℕ) : ∀ d ∈ H, (γ ^ i) d ∈ H := fun d m => i.rec m fun i o => by rw [pow_succ']; exact k _ o
theorem continuous_mulAut_pow₁₁ (c : Continuous γ) (i : ℕ) : Continuous (γ ^ i : MulAut P) := i.rec continuous_id fun i o => by rw [pow_succ']; exact c.comp o
theorem padicHomOn_comp_aut_pow (h : E ∈ pmC p N H) (c : Continuous γ) (k : ∀ d ∈ H, γ d ∈ H) (n : ∀ d ∈ N, γ d ∈ N) (i : ℕ) : (fun d => E ((γ ^ i) d)) ∈ pmC p N H :=
  padicHomOn_comp h (continuous_mulAut_pow₁₁ c i) (map_mul _) (mulAut_pow_apply_mem_of_maps_to k i) (mulAut_pow_apply_mem_of_maps_to n i)
omit [TopologicalSpace P] in
theorem dvd_apply_pow_sub_of_dvd_apply_sub {x : ℤ_[p]} (k : ∀ d ∈ H, γ d ∈ H) (h : ∀ d ∈ H, x ∣ E (γ d) - E d) (i : ℕ) : ∀ d ∈ H, x ∣ E ((γ ^ i) d) - E d := fun d m => i.rec (by simp) fun i o => by
  rw [pow_succ', ← sub_add_sub_cancel]; exact (h _ (mulAut_pow_apply_mem_of_maps_to k i d m)).add o
omit hp in
theorem mem_of_pow_apply_mem_of_pq (q : HasOrderPrimeToP p γ) (o : IsOpen (H : Set P)) (k : ∀ d ∈ H, γ d ∈ H) (i : ℕ) (d) (m : (γ ^ i) d ∈ H) : d ∈ H := by
  induction i with
  | zero => exact m
  | succ i ih =>
    obtain ⟨_ | j, n, e⟩ := q.2 ⟨H, o⟩
    · exact (n (dvd_zero p)).elim
    rw [pow_succ'] at m
    have := mulAut_pow_apply_mem_of_maps_to k j _ m
    rw [MulAut.mul_apply, ← MulAut.mul_apply, ← pow_succ] at this
    exact ih (inv_mem_iff.1 ((mul_mem_cancel_left this).1 (e _)))
theorem exists_coprime_aut_pow_fixes_padicHomOn (f : fewClassesModPrime p P) (q : HasOrderPrimeToP p γ) (o : IsOpen (H : Set P)) (l : N ≤ H) (k : ∀ d ∈ H, γ d ∈ H) (n : ∀ d ∈ N, γ d ∈ N) : ∃ m, ¬ p ∣ m ∧ ∀ E ∈ pmC p N H, ∀ d ∈ H, E ((γ ^ m) d) = E d := by
  obtain ⟨U, u, -, w⟩ := f H o
  obtain ⟨m, a, b⟩ := q.2 ⟨U, u⟩
  have s : ∀ m, ∀ E ∈ pmC p N H, ∀ d ∈ H, E ((γ ^ m) d * d⁻¹) = E ((γ ^ m) d) - E d := fun m E h d z => by rw [h.2.1 _ (mulAut_pow_apply_mem_of_maps_to k m d z) _ (inv_mem z), padicHomOn_map_inv h z, sub_eq_add_neg]
  refine ⟨m, a, fun E h d z => sub_eq_zero.1 (by_contra fun x => ?_)⟩
  obtain ⟨j, y, e, d, z, x⟩ := exists_eq_prime_pow_mul_not_dvd_on (E := fun d => E ((γ ^ m) d) - E d) (H := H) z x
  have p0 : (p : ℤ_[p]) ^ j ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have hy := mem_pmC_of_eq_mul (sub_mem (padicHomOn_comp_aut_pow h q.1 k n m) h) l p0 e
  obtain ⟨m', a', b'⟩ := q.2 ⟨(LevelSubgroupAt (pmH h) (j + 1)).map H.subtype, o.isOpenMap_subtype_val _ (isOpen_level_of_continuous (continuous_padicHomOn_toMonoidHom h))⟩
  have c := dvd_apply_pow_sub_of_dvd_apply_sub (x := p ^ (j + 1)) (E := E) (mulAut_pow_apply_mem_of_maps_to k m') (fun d z => by
    obtain ⟨v, r, e⟩ := b' d
    rw [← s _ _ h d z, ← e]; exact mem_level_iff_pow_dvd.1 r) m d z
  have g : ∀ i : ℕ, (p : ℤ_[p]) ^ (j + 1) ∣ E (((γ ^ m) ^ i) d) - E d - p ^ j * (i * y d) := fun i => i.rec (by simp) fun i o => by
    have r := dvd_apply_pow_sub_of_dvd_apply_sub (mulAut_pow_apply_mem_of_maps_to k m) (fun d z => s m y hy d z ▸ w N y hy _ (b d)) i d z
    convert o.add (pow_succ (p : ℤ_[p]) j ▸ mul_dvd_mul_left _ r) using 1
    rw [pow_succ' (γ ^ m), MulAut.mul_apply, sub_eq_iff_eq_add.1 (e _ (mulAut_pow_apply_mem_of_maps_to (mulAut_pow_apply_mem_of_maps_to k m) i d z))]; push_cast; ring
  rw [← pow_mul, mul_comm, pow_mul] at c
  have := c.sub (g m')
  rw [sub_sub_cancel, pow_succ, mul_dvd_mul_iff_left p0] at this
  exact (PadicInt.prime_p.dvd_or_dvd this).elim (padicInt_not_dvd_natCast_of_not_dvd a') x
end
theorem eq_zero_of_sum_mul_translate_eq_zero_of_not_dvd_sum {B : Type} [Group B] [Fintype B] (c : ∀ a b : B, a * b = b * a) (e : ∀ b : B, b ^ p = 1) {h a : B → ℤ_[p]} (n : ¬ (p : ℤ_[p]) ∣ ∑ b, h b) (z : ∀ x, ∑ b, a b * h (x * b) = 0) (b) : a b = 0 := by
  let _ : CommGroup B := { ‹Group B› with mul_comm := c }
  by_contra o
  obtain ⟨j, y, k, d, -, x⟩ := exists_eq_prime_pow_mul_not_dvd_on (H := Set.univ) trivial o
  let π := PadicInt.toZMod (p := p)
  let ρ : B →* Module.End (ZMod p) (B → ZMod p) := ⟨⟨fun b => LinearMap.funLeft _ _ (· * b), by ext; simp [LinearMap.funLeft]⟩, fun a b => by ext; simp [LinearMap.funLeft, mul_assoc]⟩
  have := charP_of_injective_algebraMap (algebraMap (ZMod p) (MonoidAlgebra (ZMod p) B)).injective p
  have s := congrArg (MonoidAlgebra.lift _ _ _ ρ) (sum_pow_char p Finset.univ fun b => π (h b) • MonoidAlgebra.of (ZMod p) B b)
  simp only [smul_pow, ← map_pow (MonoidAlgebra.of (ZMod p) B), e, map_pow, map_sum, map_smul, MonoidAlgebra.lift_of, map_one, ZMod.pow_card, ← Finset.sum_smul] at s
  have t : (∑ b, π (h b) • ρ b) (π ∘ y) = 0 := funext fun x => by
    have := z x⁻¹
    simp only [k _ trivial, mul_assoc, ← Finset.mul_sum] at this
    have := congrArg π ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (NeZero.ne _)))
    rw [← Equiv.sum_comp (Equiv.mulLeft x), map_sum, map_zero] at this
    rw [LinearMap.sum_apply, Finset.sum_apply]
    exact (Finset.sum_congr rfl fun b _ => show π (h b) * π (y (x * b)) = π (y (x * b) * h (x⁻¹ * (x * b))) by rw [map_mul, inv_mul_cancel_left, mul_comm]).trans this
  have := congrFun (LinearMap.congr_fun s (π ∘ y)) d
  rw [← pow_sub_one_mul hp.out.ne_zero, Module.End.mul_apply, t, map_zero, ← map_sum] at this
  exact (mul_eq_zero.1 this.symm).elim (n ∘ (FreeQuotientUniqueCurveFinGen.a2_z _).1) (x ∘ (FreeQuotientUniqueCurveFinGen.a2_z _).1)
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
