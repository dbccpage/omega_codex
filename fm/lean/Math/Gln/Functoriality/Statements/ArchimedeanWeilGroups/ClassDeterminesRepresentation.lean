import Gln.Functoriality.Statements.ArchimedeanWeilGroups.WeightVectors
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.RepresentationClass
import Gln.Functoriality.Statements.ArchimedeanParameters.LocalStatements
import Gln.Functoriality.Statements.ArchimedeanParameters.LocalComparison
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.RepresentationFromWeights
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.StandardParameters
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.CoinducedCharacters
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.SymmetricPowerBasis
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ParametersAndTraces
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.SymmetricPowers
section
open NumberField Complex
open scoped Quaternion Classical
noncomputable section
namespace ArchimedeanWeilGroup.ClassDeterminesRep
open ArchimedeanLanglandsParameter (W complexQuasiCharacter)
open ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.ComplexCharacterIndependence ArchimedeanWeilGroup.WeightVectorBasis
variable {F : Type} [Field F] {τ : F →+* ℂ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
variable {ρ : Representation ℂ (W τ) V} {ρ' : Representation ℂ (W τ) V'} {ι : Type} [Fintype ι]
  {b : Module.Basis ι ℂ V} {b' : Module.Basis ι ℂ V'} {w : ι → ℤ × ℂ} {s : ι → ℂ} {j : W τ}
theorem f_int (hb : ∀ a, IsWeilWeightVector ρ (w a) (b a)) (g : V →ₗ[ℂ] V') (hg : ∀ a, IsWeilWeightVector ρ' (w a) (g (b a))) (z : ℂˣ) :
    g ∘ₗ ρ (toW τ z) = ρ' (toW τ z) ∘ₗ g := b.ext fun a => by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hb a, hg a, map_smul]
theorem lowerDiagonalUnits_map {g : V →ₗ[ℂ] V'} (h : ∀ z, g ∘ₗ ρ (toW τ z) = ρ' (toW τ z) ∘ₗ g) {p : ℤ × ℂ} {v : V} (hv : IsWeilWeightVector ρ p v) :
    IsWeilWeightVector ρ' p (g v) := fun z => by
  have := LinearMap.congr_fun (h z) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hv z, map_smul] at this
  exact this.symm
def signCorrectedMap (ρ : Representation ℂ (W τ) V) (ρ' : Representation ℂ (W τ) V') (j : W τ) (b : Module.Basis ι ℂ V)
    (w : ι → ℤ × ℂ) (f : V →ₗ[ℂ] V') : V →ₗ[ℂ] V' :=
  b.constr ℂ fun a => if 0 ≤ (w a).1 then f (b a) else ρ' j (f (ρ j⁻¹ (b a)))
theorem gmap_apply_of_nonneg_weight (hb : ∀ a, IsWeilWeightVector ρ (w a) (b a)) (f : V →ₗ[ℂ] V') {p : ℤ × ℂ} {v : V} (hv : IsWeilWeightVector ρ p v) (h : 0 ≤ p.1) :
    signCorrectedMap ρ ρ' j b w f v = f v :=
  agree hb hv _ _ fun a q => by rw [signCorrectedMap, Module.Basis.constr_basis, if_pos (q ▸ h)]
theorem gmap_apply_of_neg_weight (hb : ∀ a, IsWeilWeightVector ρ (w a) (b a)) (f : V →ₗ[ℂ] V') {p : ℤ × ℂ} {v : V} (hv : IsWeilWeightVector ρ p v) (h : ¬ 0 ≤ p.1) :
    signCorrectedMap ρ ρ' j b w f v = ρ' j (f (ρ j⁻¹ v)) :=
  agree hb hv _ (ρ' j ∘ₗ f ∘ₗ ρ j⁻¹) fun a q => by
    rw [signCorrectedMap, Module.Basis.constr_basis, if_neg (q ▸ h)]; rfl
theorem cancel (x : W τ) (v : V) : ρ x⁻¹ (ρ x v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
theorem cancel' (x : W τ) (v : V) : ρ x (ρ x⁻¹ v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
theorem real_case (hj : j.1 = quatJUnit) (hb : ∀ a, IsSignedWeightVector ρ j (w a) (s a) (b a)) (hb' : ∀ a, IsSignedWeightVector ρ' j (w a) (s a) (b' a)) :
    Nonempty (ρ.Equiv ρ') := by
  have h1 := fun a => (hb a).1
  have h1' := fun a => (hb' a).1
  let f : V ≃ₗ[ℂ] V' := b.equiv b' (Equiv.refl _)
  have fb : ∀ a, f (b a) = b' a := fun a => by simp [f]
  have fi := f_int h1 (f : V →ₗ[ℂ] V') fun a => by rw [LinearEquiv.coe_coe, fb]; exact h1' a
  let g := signCorrectedMap ρ ρ' j b w (f : V →ₗ[ℂ] V')
  have gw : ∀ a, IsWeilWeightVector ρ' (w a) (g (b a)) := fun a => by
    by_cases q : 0 ≤ (w a).1
    · rw [gmap_apply_of_nonneg_weight h1 _ (h1 a) q]; exact lowerDiagonalUnits_map fi (h1 a)
    · rw [gmap_apply_of_neg_weight h1 _ (h1 a) q]
      simpa using (lowerDiagonalUnits_map fi ((h1 a).flip' hj)).flip hj
  have gi := f_int h1 g gw
  have inv : signCorrectedMap ρ' ρ j b' w (f.symm : V' →ₗ[ℂ] V) ∘ₗ g = LinearMap.id := b.ext fun a => by
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    by_cases q : 0 ≤ (w a).1
    · rw [gmap_apply_of_nonneg_weight h1' _ (gw a) q, gmap_apply_of_nonneg_weight h1 _ (h1 a) q]; simp
    · rw [gmap_apply_of_neg_weight h1' _ (gw a) q, gmap_apply_of_neg_weight h1 _ (h1 a) q, cancel]; simp [cancel']
  have inj : Function.Injective g := Function.LeftInverse.injective (g := signCorrectedMap ρ' ρ j b' w (f.symm : V' →ₗ[ℂ] V))
    fun x => LinearMap.congr_fun inv x
  have gj : g ∘ₗ ρ j = ρ' j ∘ₗ g := b.ext fun a => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    rcases lt_trichotomy (w a).1 0 with q | q | q
    · rw [gmap_apply_of_nonneg_weight h1 _ ((h1 a).flip hj) (by simp only; omega), gmap_apply_of_neg_weight h1 _ (h1 a) (by omega),
        ← Module.End.mul_apply (ρ' j), ← map_mul, j_j hj]
      have := LinearMap.congr_fun (fi (-1)) (ρ j⁻¹ (b a))
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at this
      rw [← this, ← j_j hj, map_mul, Module.End.mul_apply, cancel']
    · rw [(hb a).2.2 q, map_smul, gmap_apply_of_nonneg_weight h1 _ (h1 a) q.ge, LinearEquiv.coe_coe, fb, (hb' a).2.2 q]
    · rw [gmap_apply_of_neg_weight h1 _ ((h1 a).flip hj) (by simp only; omega), gmap_apply_of_nonneg_weight h1 _ (h1 a) q.le, cancel]
  haveI := Module.Finite.of_basis b
  haveI := Module.Finite.of_basis b'
  refine ⟨Representation.Equiv.mk (LinearMap.linearEquivOfInjective g inj f.finrank_eq) fun x => ?_⟩
  show g ∘ₗ ρ x = ρ' x ∘ₗ g
  rcases cases τ x with h | h
  · obtain ⟨z, e, -⟩ := exists_eq_complexUnitToQuat_of_inC h
    obtain rfl : x = toW τ z := Subtype.ext e
    exact gi z
  · obtain ⟨z, e⟩ := exists_eq_mul_quatJUnit_of_inJ h
    obtain rfl : x = toW τ z * j := Subtype.ext (by rw [e, ← hj]; rfl)
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, gi,
      LinearMap.comp_assoc, gj, LinearMap.comp_assoc]
theorem main {c : ℍˣ → ℂ} (h : Cls ρ c) (h' : Cls ρ' c) : Nonempty (ρ.Equiv ρ') := by
  have tr : ∀ x, LinearMap.trace ℂ V (ρ x) = LinearMap.trace ℂ V' (ρ' x) := fun x => (h.2 x).trans (h'.2 x).symm
  by_cases hτ : IsRealEmbedding τ
  · let j : W τ := ⟨quatJUnit, j_mem τ hτ⟩
    have hj : j.1 = quatJUnit := rfl
    obtain ⟨ι, _, b, w, s, hb⟩ := normal hj h.1
    obtain ⟨ι', _, b', w', s', hb'⟩ := normal hj h'.1
    obtain ⟨e, he⟩ := match_sgn w w' s s' (fun a => (hb a).2.1) (fun a => (hb' a).2.1)
      (fun z => by rw [← trace_C (fun a => (hb a).1), ← trace_C (fun a => (hb' a).1), tr])
      (fun z => by rw [← trace_J hj hb, ← trace_J hj hb', tr])
    refine real_case hj hb (b' := b'.reindex e.symm) fun a => ?_
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, ← (he a).1, ← (he a).2]
    exact hb' _
  · obtain ⟨ι, _, b, w, hb⟩ := diag_ex h.1
    obtain ⟨ι', _, b', w', hb'⟩ := diag_ex h'.1
    obtain ⟨e, he⟩ := match_of w w' fun p => by
      convert indep w w' (fun _ => 1) (fun _ => 1) (fun z => by rw [← trace_C hb, ← trace_C hb', tr]) p
    refine ⟨Representation.Equiv.mk (b.equiv b' e) fun x => ?_⟩
    obtain ⟨z, q, -⟩ := exists_eq_complexUnitToQuat_of_inC (inC_of_not_isRealEmbedding hτ x)
    obtain rfl : x = toW τ z := Subtype.ext q
    refine f_int hb _ (fun a => ?_) z
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, ← he a]
    exact hb' _
end ArchimedeanWeilGroup.ClassDeterminesRep
theorem ArchimedeanWeilGroup.w2 : ArchimedeanWeilGroup.W2 := fun _ _ _ V _ _ ρ V' _ _ ρ' c h h' =>
  @ArchimedeanWeilGroup.ClassDeterminesRep.main _ _ _ V V' (Module.addCommMonoidToAddCommGroup ℂ) _ (Module.addCommMonoidToAddCommGroup ℂ) _ ρ ρ' c h h'
end
end
section
open NumberField Matrix Complex
noncomputable section
namespace ArchimedeanWeilGroup.RealParameterBlocks
open SymmetricPowerDeduction (RI)
variable {n : ℕ}
theorem blocks_of (p : Fin n → Fin n) (hp : Monotone p) : ∃ (β : SymplecticTransfer.Blocks n) (s : Fin β.r → Fin n),
    StrictMono s ∧ ∀ a, s (β.blk a) = p a := by
  let S : Finset (Fin n) := Finset.univ.image p
  let e := S.orderIsoOfFin rfl
  have m : ∀ a, p a ∈ S := fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)
  refine ⟨⟨S.card, fun a => e.symm ⟨p a, m a⟩, fun a b h => e.symm.monotone (hp h), fun i => ?_⟩,
    fun i => (e i).1, fun i j h => e.strictMono h, fun a => by simp⟩
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (e i).2
  exact ⟨a, by rw [OrderIso.symm_apply_eq]; exact Subtype.ext ha⟩
theorem blocks (l : Fin n → ℤ) (nx : Fin n → Fin n) (h1 : ∀ a, 0 < l a → (nx a).val = a.val + 1 ∧ l (nx a) < 0)
    (h2 : ∀ a, l a < 0 → ∃ a' : Fin n, a.val = a'.val + 1 ∧ 0 < l a') :
    ∃ (β : SymplecticTransfer.Blocks n) (s : Fin β.r → Fin n), StrictMono s ∧ (∀ i, 0 ≤ l (s i)) ∧
      ∀ t i, β.blk t = i ↔ t = s i ∨ 0 < l (s i) ∧ t = nx (s i) := by
  let p : Fin n → Fin n := fun a => if l a < 0 then ⟨a.val - 1, by omega⟩ else a
  have pv : ∀ a, (l a < 0 ∧ (p a).val = a.val - 1) ∨ (0 ≤ l a ∧ p a = a) := fun a => by
    by_cases h : l a < 0
    · exact .inl ⟨h, by simp [p, h]⟩
    · exact .inr ⟨not_lt.1 h, by simp [p, h]⟩
  have pw : ∀ a, (l a < 0 ∧ a.val = (p a).val + 1 ∧ 0 < l (p a)) ∨ (0 ≤ l a ∧ p a = a) := fun a => by
    refine (pv a).imp_left fun h => ?_
    obtain ⟨a', e, h'⟩ := h2 a h.1
    have : p a = a' := Fin.ext (by omega)
    rw [this]; exact ⟨h.1, e, h'⟩
  obtain ⟨β, s, hs, e⟩ := blocks_of p (fun a b h => by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    rw [Fin.lt_def] at h
    rw [Fin.le_def]
    rcases pv a with ⟨-, x⟩ | ⟨-, x⟩ <;> rcases pv b with ⟨-, y⟩ | ⟨-, y⟩ <;> rw [x, y] <;> omega)
  have nn : ∀ i, 0 ≤ l (s i) := fun i => by
    obtain ⟨a, rfl⟩ := β.surj i
    rw [e]
    rcases pw a with h | h
    · exact h.2.2.le
    · rw [h.2]; exact h.1
  refine ⟨β, s, hs, nn, fun t i => ?_⟩
  rw [← hs.injective.eq_iff, e]
  have n0 := nn i
  generalize s i = c at *
  constructor
  · rintro rfl
    rcases pw t with h | h
    · exact .inr ⟨h.2.2, Fin.ext (by rw [(h1 _ h.2.2).1, h.2.1])⟩
    · exact .inl h.2.symm
  · rintro (rfl | ⟨h, rfl⟩)
    · rcases pw t with h | h
      · omega
      · exact h.2
    · have := h1 c h
      rcases pw (nx c) with h | h
      · exact Fin.ext (by omega)
      · omega
section
variable {l : Fin n → ℤ} {nx : Fin n → Fin n} {β : SymplecticTransfer.Blocks n} {s : Fin β.r → Fin n}
  (h1 : ∀ a, 0 < l a → (nx a).val = a.val + 1) (hb : ∀ t i, β.blk t = i ↔ t = s i ∨ 0 < l (s i) ∧ t = nx (s i))
include h1 hb
theorem sum_fib {M : Type} [AddCommMonoid M] (f : Fin n → M) (i : Fin β.r) :
    ∑ t with β.blk t = i, f t = f (s i) + if 0 < l (s i) then f (nx (s i)) else 0 := by
  split_ifs with h
  · have : s i ≠ nx (s i) := fun e => by have := h1 _ h; rw [← e] at this; omega
    rw [← Finset.sum_pair this]
    congr 1; ext t; simp [hb, h]
  · rw [add_zero, ← Finset.sum_singleton f (s i)]
    congr 1; ext t; simp [hb, h]
theorem sum_blk {M : Type} [AddCommMonoid M] (f : Fin n → M) :
    ∑ t, f t = ∑ i, (f (s i) + if 0 < l (s i) then f (nx (s i)) else 0) := by
  rw [← Finset.sum_fiberwise Finset.univ β.blk]
  exact Finset.sum_congr rfl fun i _ => sum_fib h1 hb f i
theorem card_blk (i : Fin β.r) : Fintype.card (β.B i) = if 0 < l (s i) then 2 else 1 := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, sum_fib h1 hb]
  split_ifs <;> rfl
end
def blockParameter (l : ℤ) (u : ℂ) (e : ℕ) : RI × ℝ :=
  (if h : 0 < l then .inr (⟨l.toNat, by omega⟩, u.im) else .inl (decide (Odd e), u.im), u.re)
theorem blockParameter_of_pos {l : ℤ} (h : 0 < l) (u : ℂ) (e : ℕ) : ∃ c : ℕ+, ((c : ℕ) : ℤ) = l ∧ blockParameter l u e = (.inr (c, u.im), u.re) :=
  ⟨⟨l.toNat, by omega⟩, Int.toNat_of_nonneg h.le, by simp [blockParameter, h]⟩
theorem blockParameter_of_not_pos {l : ℤ} (h : ¬ 0 < l) (u : ℂ) (e : ℕ) : blockParameter l u e = (.inl (decide (Odd e), u.im), u.re) := by
  simp [blockParameter, h]
theorem sq_pow {y : ℂ} (h : y ^ 2 = 1) {a b : ℕ} (e : a % 2 = b % 2) : y ^ a = y ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, pow_add, pow_add, pow_mul, pow_mul, h, e]; simp
theorem odd_mod (e : ℕ) : (decide (Odd e)).toNat % 2 = e % 2 := by
  rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [Nat.odd_iff, h]
theorem realChar_eq_of_mod_two_eq {a b : ℕ} (e : a % 2 = b % 2) (u : ℂ) {x : ℝ} (hx : x ≠ 0) : ArchimedeanLanglandsParameter.realQuasiCharacter a u x = ArchimedeanLanglandsParameter.realQuasiCharacter b u x := by
  unfold ArchimedeanLanglandsParameter.realQuasiCharacter
  rw [sq_pow _ e]
  rcases lt_or_gt_of_ne hx with h | h <;> simp [h]
end ArchimedeanWeilGroup.RealParameterBlocks
end
end
section
open NumberField Matrix Complex
open scoped Quaternion
noncomputable section
namespace ArchimedeanWeilGroup.ParameterTraceEquality
open SymmetricPowerDeduction (RI)
open RealParameterBlocks AutomorphicRepresentationsGL
variable {n : ℕ} {l : Fin n → ℤ} {nx : Fin n → Fin n} {β : SymplecticTransfer.Blocks n} {s : Fin β.r → Fin n} {u : Fin n → ℂ} {e : Fin n → ℕ}
  (h1 : ∀ a, 0 < l a → (nx a).val = a.val + 1 ∧ l (nx a) = -l a ∧ u (nx a) = u a ∧ Odd (e a + e (nx a) + l a))
  (nn : ∀ i, 0 ≤ l (s i)) (hb : ∀ t i, β.blk t = i ↔ t = s i ∨ 0 < l (s i) ∧ t = nx (s i))
include h1 nn hb
theorem chars (a : Fin n) (x : ℝ) (hx : x ≠ 0) : ArchimedeanLanglandsParameter.realQuasiCharacter (e a) (u a + l a / 2) x =
    realInducingCharacter β (fun i => blockParameter (l (s i)) (u (s i)) (e (s i))) (fun i => e (nx (s i))) a x := by
  have hi := (hb a _).1 rfl
  have hb' := fun t => hb t (β.blk a)
  have n0 := nn (β.blk a)
  unfold realInducingCharacter
  generalize β.blk a = i at *
  simp only
  by_cases h : 0 < l (s i)
  · obtain ⟨c, hc, hp⟩ := blockParameter_of_pos h (u (s i)) (e (s i))
    obtain ⟨v, w, y, z⟩ := h1 _ h
    have hc' : ((c : ℕ) : ℂ) = l (s i) := by rw [← hc]; simp
    rw [hp]
    simp only [re_add_im, hc']
    rcases hi with rfl | ⟨-, rfl⟩
    · rw [if_pos ⟨nx (s i), by rw [Fin.lt_def]; omega, (hb' _).2 (.inr ⟨h, rfl⟩)⟩]
      refine realChar_eq_of_mod_two_eq ?_ _ hx
      rw [Int.odd_iff] at z
      omega
    · rw [if_neg, w, y]
      · show AutomorphicRepresentationsGL.chR _ _ _ = _
        congr 1; push_cast; ring
      · rintro ⟨b, lt, hh⟩
        rw [Fin.lt_def] at lt
        rcases (hb' _).1 hh with rfl | ⟨-, rfl⟩ <;> omega
  · rw [blockParameter_of_not_pos h]
    obtain rfl : a = s i := hi.resolve_right fun t => h t.1
    have : l (s i) = 0 := by omega
    simp only [re_add_im, this, Int.cast_zero, zero_div, add_zero]
    exact realChar_eq_of_mod_two_eq (odd_mod _).symm _ hx
theorem set_eq (L : L1) : {f | f ∈ ArchimedeanLanglandsParameter.principalSeries (fun a => ArchimedeanLanglandsParameter.realQuasiCharacter (e a) (u a + l a / 2)) ∧
      ∀ a a', a'.val = a.val + 1 → 0 < l a → ArchimedeanLanglandsParameter.DiscreteSeriesBlockCondition a a' (l a) f} =
    (realStandardModule β (fun i => blockParameter (l (s i)) (u (s i)) (e (s i))) (fun i => e (nx (s i))) : Set _) := by
  rw [L.2.1, (L.1 ℝ n _).1, (L.1 ℝ n _).2.2 _ (chars h1 nn hb)]
  ext f
  refine and_congr_right fun _ => ⟨fun H a b c x lt ab hp => ?_, fun H a b ab h => ?_⟩
  · have ha := (hb a _).1 rfl
    have hb2 := (hb b _).1 ab.symm
    simp only at hp
    generalize β.blk a = i at *
    by_cases h : 0 < l (s i)
    · obtain ⟨c', hc, hp'⟩ := blockParameter_of_pos h (u (s i)) (e (s i))
      obtain ⟨v, w, y, z⟩ := h1 _ h
      have : c = (c', (u (s i)).im) := by
        rw [hp'] at hp
        exact (Sum.inr.inj (Prod.mk.inj hp).1).symm
      subst this
      rw [hc, ← L.2.2 n a b _ f lt.ne]
      rw [Fin.lt_def] at lt
      rcases ha with rfl | ⟨-, rfl⟩ <;> rcases hb2 with rfl | ⟨-, rfl⟩
      · omega
      · exact H _ _ v h
      · omega
      · omega
    · rw [blockParameter_of_not_pos h] at hp
      simp at hp
  · have ha : a = s (β.blk a) := ((hb a _).1 rfl).resolve_right fun t => by
      have := (h1 _ t.1).2.1
      rw [← t.2] at this; omega
    obtain ⟨c, hc, hp⟩ := blockParameter_of_pos h (u a) (e a)
    have lt : a < b := by rw [Fin.lt_def]; omega
    rw [L.2.2 n a b _ f lt.ne, ← hc]
    refine H a b (c, (u a).im) (u a).re lt ((hb b _).2 (.inr ?_)).symm (by simp only [← ha]; exact hp)
    rw [← ha]
    exact ⟨h, Fin.ext (by rw [(h1 a h).1, ab])⟩
theorem dim_eq (i : Fin β.r) : Fintype.card (β.B i) = (blockParameter (l (s i)) (u (s i)) (e (s i))).1.dim := by
  rw [card_blk (fun a h => (h1 a h).1) hb]
  unfold blockParameter
  split_ifs <;> rfl
theorem complexTrace_resRC_blockParameter (x : ℍˣ) : trC (restrictRealParameterToComplex (Finset.univ.val.map fun i => blockParameter (l (s i)) (u (s i)) (e (s i)))) x =
    ∑ a, ArchimedeanLanglandsParameter.complexQuasiCharacter (l a) (u a) ⟨x.val.re, x.val.imI⟩ := by
  rw [sum_blk (fun a h => (h1 a h).1) hb, trC, restrictRealParameterToComplex, Multiset.bind_map, Multiset.map_bind, Multiset.sum_bind]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 < l (s i)
  · obtain ⟨c, hc, hp⟩ := blockParameter_of_pos h (u (s i)) (e (s i))
    obtain ⟨v, w, y, z⟩ := h1 _ h
    rw [hp, if_pos h, w, y]
    simp [hc]
  · have : l (s i) = 0 := by have := nn i; omega
    rw [blockParameter_of_not_pos h, if_neg h, this]
    simp
theorem realTrace_blockParameter_eq_sum_ite (x : ℍˣ) (hx : ¬ InC x) : trR (Finset.univ.val.map fun i => blockParameter (l (s i)) (u (s i)) (e (s i))) x =
    ∑ a, if l a = 0 then (-1 : ℂ) ^ e a * (‖x.val‖ : ℂ) ^ (2 * u a) else 0 := by
  rw [sum_blk (fun a h => (h1 a h).1) hb, trR, if_neg hx, Multiset.map_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 < l (s i)
  · obtain ⟨c, hc, hp⟩ := blockParameter_of_pos h (u (s i)) (e (s i))
    obtain ⟨v, w, y, z⟩ := h1 _ h
    simp only [Function.comp]
    rw [hp, if_pos h, w, if_neg h.ne', if_neg (by omega)]
    simp
  · have : l (s i) = 0 := by have := nn i; omega
    simp only [Function.comp]
    rw [blockParameter_of_not_pos h, if_neg h, if_pos this]
    simp only [Sum.elim_inl, re_add_im, add_zero]
    rw [sq_pow (by simp) (odd_mod _)]
end ArchimedeanWeilGroup.ParameterTraceEquality
end
end
section
open NumberField Matrix Complex
open scoped Quaternion
noncomputable section
namespace ArchimedeanWeilGroup.DiagonalCharacterTrace
open ArchimedeanLanglandsParameter WeilGroupStructure
theorem complexChar_star_eq_neg (l : ℤ) (u z : ℂ) (hz : z ≠ 0) : complexQuasiCharacter l u (star z) = complexQuasiCharacter (-l) u z := by
  have n0 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  unfold complexQuasiCharacter
  rw [norm_star, _root_.zpow_neg, ← _root_.inv_zpow]
  congr 2
  rw [inv_div, div_eq_div_iff n0 hz, ← sq, ← Complex.conj_mul']
  rfl
theorem trace_diag {n : ℕ} {V : Type} [AddCommMonoid V] [Module ℂ V] (b : Module.Basis (Fin n) ℂ V) (f : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V f = ∑ a, b.repr (f (b a)) a := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp [Matrix.trace, LinearMap.toMatrix_apply]
end ArchimedeanWeilGroup.DiagonalCharacterTrace
namespace ArchimedeanWeilGroup
open ArchimedeanLanglandsParameter WeilGroupStructure RealParameterBlocks ParameterTraceEquality DiagonalCharacterTrace
theorem w3a (h : ArchimedeanWeilGroup.L1) : ArchimedeanWeilGroup.W3a := by
  rintro F _ τ V _ _ ρ hτ n R ⟨b, l, u, e, x, hx, ⟨hw, anti⟩, hj, hR⟩
  have xj : x.1 = quatJUnit := Units.ext hx
  have hz : ∀ (z : ℂˣ) a, ρ (toW τ z) (b a) = complexQuasiCharacter (l a) (u a) z • b a := fun z a => hw _ _ a rfl
  have hn : ∀ a, ∃ a' : Fin n, 0 < l a → a'.val = a.val + 1 ∧ ρ x (b a) = b a' ∧ Odd (e a + e a' + l a) := fun a => by
    by_cases p : 0 < l a
    · obtain ⟨a', q⟩ := (hj a).2.1 p
      exact ⟨a', fun _ => q⟩
    · exact ⟨a, fun q => absurd q p⟩
  choose nx hn using hn
  have h1 : ∀ a, 0 < l a → (nx a).val = a.val + 1 ∧ l (nx a) = -l a ∧ u (nx a) = u a ∧ Odd (e a + e (nx a) + l a) := by
    intro a p
    obtain ⟨q, r, t⟩ := hn a p
    have := AutomorphicRepresentationsGL.complexCharacter_injective (k := l (nx a)) (k' := -l a) (u := u (nx a)) (u' := u a) fun z => by
      have c : toW τ z * x = x * toW τ (star z) := Subtype.ext (by
        show complexUnitToQuat z * x.1 = x.1 * complexUnitToQuat (star z)
        rw [xj, j_mul, star_star])
      have d := congrArg (fun y => b.repr (ρ y (b a)) (nx a)) c
      simp only [map_mul, Module.End.mul_apply, r, hz, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one] at d
      exact d.trans (complexChar_star_eq_neg _ _ _ z.ne_zero)
    exact ⟨q, this.1, this.2, t⟩
  obtain ⟨β, s, hs, nn, hb⟩ := blocks l nx (fun a p => ⟨(h1 a p).1, by have := (h1 a p).2.1; omega⟩) fun a => (hj a).2.2
  refine ⟨_, ⟨β, fun i => blockParameter (l (s i)) (u (s i)) (e (s i)), fun i => e (nx (s i)), dim_eq h1 nn hb,
    fun i j ij => anti (hs.monotone ij), rfl, set_eq h1 nn hb h ▸ hR⟩, ⟨_, inferInstance, b, l, u, hw⟩, fun y => ?_⟩
  rw [trace_diag b]
  rcases cases τ y with hy | hy
  · rw [trR, if_pos hy, complexTrace_resRC_blockParameter h1 nn hb]
    obtain ⟨z, e1, e2⟩ := exists_eq_complexUnitToQuat_of_inC hy
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hw y z a (by rw [e1]; rfl), e2]
    simp
  · rw [realTrace_blockParameter_eq_sum_ite h1 nn hb _ fun t => not_both t hy]
    obtain ⟨z, e1⟩ := exists_eq_mul_quatJUnit_of_inJ hy
    have e2 : y = toW τ z * x := Subtype.ext (by rw [e1, ← xj]; rfl)
    have e3 : ‖y.1.val‖ = ‖(z : ℂ)‖ := by rw [e1, Units.val_mul, norm_mul, norm_complexUnitToQuat, norm_j, mul_one]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [e3, e2, map_mul, Module.End.mul_apply]
    rcases lt_trichotomy (l a) 0 with p | p | p
    · obtain ⟨a', q, r⟩ := (hj a).2.2 p
      obtain rfl : a = nx a' := Fin.ext (by rw [(hn a' r).1, q])
      have c : x * x = toW τ (-1) := Subtype.ext (by
        show x.1 * x.1 = complexUnitToQuat (-1)
        rw [xj, j_sq])
      have d : ρ x (b (nx a')) = ρ (x * x) (b a') := by rw [map_mul, Module.End.mul_apply, (hn a' r).2.1]
      have ne : a' ≠ nx a' := fun t => by rw [← t] at q; omega
      rw [if_neg p.ne, d, c, hz, map_smul, hz]
      simp [ne]
    · rw [if_pos p, (hj a).1 p, map_smul, hz, p]
      simp [complexQuasiCharacter]
    · have ne : nx a ≠ a := fun t => by have := (hn a p).1; rw [t] at this; omega
      rw [if_neg p.ne', (hn a p).2.1, hz]
      simp [ne]
end ArchimedeanWeilGroup
end
end
section
open NumberField Matrix Complex Representation
open scoped Quaternion Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.WeilRepDeterminant
open ArchimedeanLanglandsParameter (W)
open AutomorphicRepresentationsGL (restrictRealParameterToComplex)
open ArchimedeanWeilGroup.WeilRepClassProperties

theorem mat_diag {V : Type} [AddCommMonoid V] [Module ℂ V] {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V)
    (f : V →ₗ[ℂ] V) (d : ι → ℂ) (h : ∀ a, f (b a) = d a • b a) : LinearMap.toMatrix b b f = Matrix.diagonal d := by
  ext i j
  rw [LinearMap.toMatrix_apply, h, map_smul, Module.Basis.repr_self, Matrix.diagonal_apply]
  by_cases e : i = j
  · subst e; simp
  · simp [e]

theorem trace_diag {V : Type} [AddCommMonoid V] [Module ℂ V] {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V)
    (f : V →ₗ[ℂ] V) (d : ι → ℂ) (h : ∀ a, f (b a) = d a • b a) : LinearMap.trace ℂ V f = ∑ a, d a := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, mat_diag b f d h, Matrix.trace_diagonal]

theorem det_diag {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V)
    (f : V →ₗ[ℂ] V) (d : ι → ℂ) (h : ∀ a, f (b a) = d a • b a) : LinearMap.det f = ∏ a, d a := by
  rw [← LinearMap.det_toMatrix b, mat_diag b f d h, Matrix.det_diagonal]

theorem val_eq {x : ℍˣ} (h : InC x) : x.val = (((⟨x.val.re, x.val.imI⟩ : ℂ)) : ℍ) := by
  ext <;> simp [h.1, h.2]

section wts
variable {F : Type} [Field F] {τ : F →+* ℂ} {V : Type} [AddCommMonoid V] [Module ℂ V] {ι : Type} [Fintype ι]

theorem param_eq_weights_of_trace_eq (h5 : W5) (ρ : Representation ℂ (W τ) V) (b : Module.Basis ι ℂ V) (l : ι → ℤ) (u : ι → ℂ)
    (hb : ∀ (x : W τ) (z : ℂ) a, x.1.val = z → ρ x (b a) = ArchimedeanLanglandsParameter.complexQuasiCharacter (l a) (u a) z • b a) (φ : ComplexParameter₄)
    (hφ : ∀ x : W τ, InC x.1 → LinearMap.trace ℂ V (ρ x) = trC φ x.1) :
    φ = Finset.univ.val.map fun a => (l a, u a) := by
  refine h5.2.2.1 _ _ fun x hx => ?_
  rw [← hφ ⟨x, WeilGroupStructure.mem_weilGroup_of_inC τ hx⟩ hx, trace_diag b _ _ fun a => hb ⟨x, WeilGroupStructure.mem_weilGroup_of_inC τ hx⟩ _ a (val_eq hx)]
  simp only [trC, Multiset.map_map, Function.comp_def]
  rfl

end wts

theorem det_in {F : Type} [Field F] {τ : F →+* ℂ} {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} [Fintype ι]
    (ρ : Representation ℂ (W τ) V) (b : Module.Basis ι ℂ V) (l : ι → ℤ) (u : ι → ℂ)
    (hb : ∀ (x : W τ) (z : ℂ) a, x.1.val = z → ρ x (b a) = ArchimedeanLanglandsParameter.complexQuasiCharacter (l a) (u a) z • b a) (x : W τ) (hx : InC x.1) :
    LinearMap.det (ρ x) = complexParameterDet (Finset.univ.val.map fun a => (l a, u a)) x.1 := by
  rw [det_diag b _ _ fun a => hb x _ a (val_eq hx)]
  simp only [complexParameterDet, Multiset.map_map, Function.comp_def]
  rfl

theorem res_l (c : Bool × ℝ) (s : ℝ) (φ : RealParameter₃) :
    restrictRealParameterToComplex ((Sum.inl c, s) ::ₘ φ) = (0, (s : ℂ) + c.2 * I) ::ₘ restrictRealParameterToComplex φ := by
  simp [restrictRealParameterToComplex, Multiset.cons_bind]

theorem res_r (c : ℕ+ × ℝ) (s : ℝ) (φ : RealParameter₃) :
    restrictRealParameterToComplex ((Sum.inr c, s) ::ₘ φ) = (((c.1 : ℕ) : ℤ), (s : ℂ) + c.2 * I) ::ₘ (-((c.1 : ℕ) : ℤ), (s : ℂ) + c.2 * I) ::ₘ restrictRealParameterToComplex φ := by
  simp [restrictRealParameterToComplex, Multiset.cons_bind, Multiset.insert_eq_cons]

theorem complexChar_weight_zero (w z : ℂ) : ArchimedeanLanglandsParameter.complexQuasiCharacter 0 w z = (‖z‖ : ℂ) ^ (2 * w) := by
  simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]

theorem prod_res (φ : RealParameter₃) {z : ℂ} (hz : z ≠ 0) :
    ((restrictRealParameterToComplex φ).map fun a => ArchimedeanLanglandsParameter.complexQuasiCharacter a.1 a.2 z).prod = (‖z‖ : ℂ) ^ (2 * ((restrictRealParameterToComplex φ).map Prod.snd).sum) := by
  induction φ using Multiset.induction_on with
  | empty => simp [restrictRealParameterToComplex]
  | cons a φ ih =>
    rcases a with ⟨c | c, s⟩
    · rw [res_l]
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, complexChar_weight_zero]
      rw [← Complex.cpow_add _ _ (norm_ne hz)]
      congr 1
      ring
    · rw [res_r]
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      rw [← mul_assoc, ← complexChar_add_add _ _ _ _ hz, ih, add_neg_cancel, complexChar_weight_zero, ← Complex.cpow_add _ _ (norm_ne hz)]
      congr 1
      ring

def sgn (s : ZMod 2) : ℂ := (-1 : ℂ) ^ s.val

theorem sgn_add (s t : ZMod 2) : sgn (s + t) = sgn s * sgn t := by
  have e : ∀ s t : ZMod 2, (s + t).val % 2 = (s.val + t.val) % 2 := by decide
  unfold sgn
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, e, ← neg_one_pow_eq_pow_mod_two]

theorem sgn_nat (m : ℕ) : sgn (m : ZMod 2) = (-1 : ℂ) ^ m := by
  unfold sgn
  rw [ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]

theorem sgn_one : sgn 1 = -1 := by
  have : (1 : ZMod 2).val = 1 := rfl
  simp [sgn, this]

theorem sign_cons (a : SymmetricPowerDeduction.RI × ℝ) (φ : RealParameter₃) : SymmetricPowerDeduction.detSign (a ::ₘ φ) = SymmetricPowerDeduction.detSign {a} + SymmetricPowerDeduction.detSign φ := by
  simp [SymmetricPowerDeduction.detSign]

section prod
variable {Γ : Subgroup ℍˣ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

theorem prod_ap (ρ : Representation ℂ Γ V) (ρ' : Representation ℂ Γ V') (x : Γ) :
    (ρ.prod ρ') x = (ρ x).prodMap (ρ' x) := rfl

theorem cls_prod {ρ : Representation ℂ Γ V} {ρ' : Representation ℂ Γ V'} {c c' : ℍˣ → ℂ}
    (h : Cls ρ c) (h' : Cls ρ' c') : Cls (ρ.prod ρ') (c + c') := by
  have f1 := fin_of h.1
  have f2 := fin_of h'.1
  obtain ⟨⟨ι, _, b, l, u, hb⟩, hc⟩ := h
  obtain ⟨⟨κ, _, b', l', u', hb'⟩, hc'⟩ := h'
  refine ⟨⟨ι ⊕ κ, inferInstance, b.prod b', Sum.elim l l', Sum.elim u u', ?_⟩, ?_⟩
  · rintro x z (a | a) hx
    · ext1
      · simp [prod_ap, hb x z a hx]
      · simp [prod_ap]
    · ext1
      · simp [prod_ap]
      · simp [prod_ap, hb' x z a hx]
  · intro x
    rw [prod_ap, LinearMap.trace_prodMap', hc, hc']
    rfl

theorem det_equiv {ρ : Representation ℂ Γ V} {ρ' : Representation ℂ Γ V'} (e : ρ.Equiv ρ') (x : Γ) :
    LinearMap.det (ρ' x) = LinearMap.det (ρ x) := by
  have he : ∀ x v, e.toLinearEquiv (ρ x v) = ρ' x (e.toLinearEquiv v) := fun x v =>
    IntertwiningMap.isIntertwining ρ ρ' e.toIntertwiningMap x v
  have : ρ' x = (e.toLinearEquiv : V →ₗ[ℂ] V') ∘ₗ ρ x ∘ₗ (e.toLinearEquiv.symm : V' →ₗ[ℂ] V) := by
    refine LinearMap.ext fun v => ?_
    show ρ' x v = e.toLinearEquiv (ρ x (e.toLinearEquiv.symm v))
    rw [he, LinearEquiv.apply_symm_apply]
  rw [this, LinearMap.det_conj]

end prod

section real
variable {F : Type} [Field F] {τ : F →+* ℂ}

def weilElementJ (hτ : IsRealEmbedding τ) : W τ := ⟨WeilGroupStructure.quatJUnit, WeilGroupStructure.j_mem τ hτ⟩

theorem dim_eq (h5 : W5) {n : ℕ} {ρ : Representation ℂ (W τ) (Fin n → ℂ)} {φ : RealParameter₃} (h : Cls ρ (trR φ)) : n = dimR φ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, d18, -, -, -⟩ := h5
  have := h.2 1
  rw [map_one, LinearMap.trace_one] at this
  simp only [Subgroup.coe_one, d18, Module.finrank_fin_fun] at this
  exact_mod_cast this

theorem tr_mat {n : ℕ} (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    LinearMap.trace ℂ _ f = (LinearMap.toMatrix' f).trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)), LinearMap.toMatrix_eq_toMatrix']

theorem sq_j (hτ : IsRealEmbedding τ) : weilElementJ hτ * weilElementJ hτ = WeilGroupStructure.toW τ (-1) := Subtype.ext WeilGroupStructure.j_sq

theorem chC_neg (l : ℤ) (u : ℂ) : ArchimedeanLanglandsParameter.complexQuasiCharacter l u (-1) = (-1 : ℂ) ^ l := by
  simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]

theorem act_neg (h5 : W5) {n : ℕ} {ρ : Representation ℂ (W τ) (Fin n → ℂ)} (c : ℕ+ × ℝ) (s : ℝ)
    (h : Cls ρ (trR {(Sum.inr c, s)})) : ρ (WeilGroupStructure.toW τ (-1)) = ((-1 : ℂ) ^ (c.1 : ℕ)) • 1 := by
  obtain ⟨⟨ι, _, b, l, u, hb⟩, hc⟩ := h
  have e := param_eq_weights_of_trace_eq h5 ρ b l u hb (restrictRealParameterToComplex {(Sum.inr c, s)}) fun x hx => by rw [hc, trR, if_pos hx]
  refine b.ext fun a => ?_
  have hm : (l a, u a) ∈ restrictRealParameterToComplex {(Sum.inr c, s)} := by
    rw [e]
    exact Multiset.mem_map.2 ⟨a, Finset.mem_univ _, rfl⟩
  have hl : l a = ((c.1 : ℕ) : ℤ) ∨ l a = -((c.1 : ℕ) : ℤ) := by
    rw [← Multiset.cons_zero, res_r] at hm
    have : restrictRealParameterToComplex 0 = 0 := by simp [restrictRealParameterToComplex]
    simp only [this, Multiset.mem_cons, Prod.mk.injEq] at hm
    rcases hm with h | h | h
    · exact .inl h.1
    · exact .inr h.1
    · simp at h
  rw [hb _ (-1) a (by simp [WeilGroupStructure.toWeilGroup_val]), chC_neg]
  have hi : ((-1 : ℂ) ^ (c.1 : ℕ))⁻¹ = (-1 : ℂ) ^ (c.1 : ℕ) := by
    rw [← inv_pow]; norm_num
  rcases hl with h | h <;> simp [h, hi]

theorem det_one (h5 : W5) (hτ : IsRealEmbedding τ) {n : ℕ} {ρ : Representation ℂ (W τ) (Fin n → ℂ)} (a : SymmetricPowerDeduction.RI × ℝ)
    (h : Cls ρ (trR {a})) : LinearMap.det (ρ (weilElementJ hτ)) = sgn (SymmetricPowerDeduction.detSign {a}) := by
  have hn := dim_eq h5 h
  have hj : ¬ InC WeilGroupStructure.quatJUnit := by simp [InC, WeilGroupStructure.quatJUnit]
  rcases a with ⟨c | c, s⟩
  · have h1 : n = 1 := by simpa [dimR, SymmetricPowerDeduction.RI.dim] using hn
    subst h1
    have ht := h.2 (weilElementJ hτ)
    rw [tr_mat] at ht
    rw [← LinearMap.det_toMatrix', Matrix.det_fin_one]
    have ev : (weilElementJ hτ).1 = WeilGroupStructure.quatJUnit := rfl
    rw [Matrix.trace_fin_one, ev] at ht
    rw [ht, trR, if_neg hj]
    have : SymmetricPowerDeduction.detSign {(Sum.inl c, s)} = (c.1.toNat : ZMod 2) := by simp [SymmetricPowerDeduction.detSign]
    rw [this, sgn_nat]
    simp [WeilGroupStructure.norm_j]
  · have h1 : n = 2 := by simpa [dimR, SymmetricPowerDeduction.RI.dim] using hn
    subst h1
    have ht := h.2 (weilElementJ hτ)
    rw [tr_mat] at ht
    have ev : (weilElementJ hτ).1 = WeilGroupStructure.quatJUnit := rfl
    obtain ⟨M, hM⟩ : ∃ M, M = LinearMap.toMatrix' (ρ (weilElementJ hτ)) := ⟨_, rfl⟩
    rw [← hM, Matrix.trace_fin_two, ev, trR, if_neg hj] at ht
    simp at ht
    have hq := act_neg h5 c s h
    rw [← sq_j hτ, map_mul] at hq
    have hm := congrArg LinearMap.toMatrix' hq
    rw [LinearMap.toMatrix'_mul, map_smul, LinearMap.toMatrix'_one, ← hM] at hm
    have h00 := congrFun (congrFun hm 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
    have : SymmetricPowerDeduction.detSign {(Sum.inr c, s)} = ((c.1 : ℕ) : ZMod 2) + 1 := by simp [SymmetricPowerDeduction.detSign]
    rw [this, sgn_add, sgn_nat, sgn_one, ← LinearMap.det_toMatrix', ← hM, Matrix.det_fin_two]
    linear_combination (-1 : ℂ) * h00 + M 0 0 * ht

theorem det_j (h2 : W2) (he : W3e) (h5 : W5) (hτ : IsRealEmbedding τ) (φ : RealParameter₃) :
    ∀ (n : ℕ) (ρ : Representation ℂ (W τ) (Fin n → ℂ)), Cls ρ (trR φ) →
      LinearMap.det (ρ (weilElementJ hτ)) = sgn (SymmetricPowerDeduction.detSign φ) := by
  induction φ using Multiset.induction_on with
  | empty =>
    intro n ρ h
    have hn := dim_eq h5 h
    have : n = 0 := by simpa [dimR] using hn
    subst this
    rw [LinearMap.det_eq_one_of_subsingleton]
    simp [sgn, SymmetricPowerDeduction.detSign]
  | cons a φ ih =>
    intro n ρ h
    obtain ⟨ρ₁, c₁⟩ := (he.2.2.1 F τ (dimR {a})).1 hτ {a} rfl
    obtain ⟨ρ₂, c₂⟩ := (he.2.2.1 F τ (dimR φ)).1 hτ φ rfl
    have c₃ := cls_prod c₁ c₂
    rw [← h5.2.2.2.2.1, Multiset.singleton_add] at c₃
    obtain ⟨e⟩ := h2 F τ _ ρ _ (ρ₁.prod ρ₂) _ h c₃
    rw [← det_equiv e, prod_ap, LinearMap.det_prodMap, det_one h5 hτ a c₁, ih _ _ c₂, sign_cons, sgn_add]

end real
end ArchimedeanWeilGroup.WeilRepDeterminant
namespace ArchimedeanWeilGroup
open ArchimedeanWeilGroup.WeilRepDeterminant ArchimedeanWeilGroup.WeilRepClassProperties

theorem w4d (h2 : W2) (h3 : W3) (he : W3e) (h5 : W5) : W4d := by
  intro F _ τ n ρ
  refine ⟨fun hτ φ h x => ?_, fun hτ φ h x => ?_⟩
  · have h' := h
    obtain ⟨⟨ι, _, b, l, u, hb⟩, hc⟩ := h
    have e := param_eq_weights_of_trace_eq h5 ρ b l u hb (AutomorphicRepresentationsGL.restrictRealParameterToComplex φ) fun x hx => by rw [hc, trR, if_pos hx]
    have key : ∀ y : ArchimedeanLanglandsParameter.W τ, InC y.1 →
        LinearMap.det (ρ y) = (‖y.1.val‖ : ℂ) ^ (2 * ((AutomorphicRepresentationsGL.restrictRealParameterToComplex φ).map Prod.snd).sum) := by
      intro y hy
      rw [det_in ρ b l u hb y hy, ← e, complexParameterDet, prod_res φ (ne0 (val_eq hy)), norm_of (val_eq hy)]
    rcases WeilGroupStructure.cases τ x with hx | hx
    · rw [key x hx, realParameterDet, if_pos hx, one_mul]
    · obtain ⟨z, hz⟩ := WeilGroupStructure.exists_eq_mul_quatJUnit_of_inJ hx
      have ex : x = WeilGroupStructure.toW τ z * weilElementJ hτ := Subtype.ext hz
      have hn : ‖x.1.val‖ = ‖(WeilGroupStructure.complexUnitToQuat z).val‖ := by
        rw [hz, Units.val_mul, norm_mul, WeilGroupStructure.norm_j, mul_one]
      rw [realParameterDet, if_neg fun c => WeilGroupStructure.not_both c hx, hn]
      rw [ex, map_mul, map_mul, key _ (WeilGroupStructure.inC_complexUnitToQuat z), det_j h2 he h5 hτ φ n ρ h', mul_comm]
      rfl
  · obtain ⟨⟨ι, _, b, l, u, hb⟩, hc⟩ := h
    have e := param_eq_weights_of_trace_eq h5 ρ b l u hb φ fun x _ => hc x
    rw [e]
    exact det_in ρ b l u hb x (WeilGroupStructure.inC_of_not_isRealEmbedding hτ x)

end ArchimedeanWeilGroup
end
end
section
namespace ArchimedeanWeilGroup
theorem wAll : ArchimedeanWeilGroupFacts :=
  have a := w3 local_dictionary w2 (w3a local_dictionary) (w3b local_dictionary) w4a
  have b := w3e (w3b local_dictionary) w5
  ⟨local_dictionary, w2, a, b, w4a, w4s, w4b w5, w4c a b w4a w5, w4d w2 a b w5, w5, w6a⟩
end ArchimedeanWeilGroup
end
