import Gln.Functoriality.SmallRank.LFunctions.Asai.DirichletMeans
import Gln.Functoriality.SmallRank.LFunctions.Asai.QuadraticBaseChangeSigns
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Gln.Functoriality.SmallRank.LFunctions.Asai.SymmetricSquareMultisets
import Gln.Functoriality.SmallRank.Statements.BaseChange.GL2FiniteExtensions
import Gln.Functoriality.SmallRank.Statements.BaseChange.GL2Cuspidality
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.Main
import Gln.Functoriality.SmallRank.LFunctions.Asai.FieldModels
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.A
namespace BesselSymmetricPowerKernels
def dk (y : ℂ) : ℕ → ℂ
  | 0 => 1
  | j + 1 => dk y j + y ^ (j + 1) + y⁻¹ ^ (j + 1)
theorem dk_inv_eq (y : ℂ) (j : ℕ) : dk y⁻¹ j = dk y j := by
  induction j with
  | zero => rfl
  | succ j h => simp only [dk, h, inv_inv]; ring
theorem conj_dk_of_norm_eq_one {y : ℂ} (hy : ‖y‖ = 1) (j : ℕ) : conj (dk y j) = dk y j := by
  have e : conj y = y⁻¹ := Complex.inv_eq_conj hy |>.symm
  induction j with
  | zero => simp [dk]
  | succ j h =>
    simp only [dk, map_add, map_pow, h, map_inv₀, e, inv_inv]; ring
theorem norm_dk_le {y : ℂ} (hy : ‖y‖ = 1) (j : ℕ) : ‖dk y j‖ ≤ 2 * j + 1 := by
  induction j with
  | zero => simp [dk]
  | succ j h =>
    have a : ‖y ^ (j + 1)‖ = 1 := by simp [hy]
    have b : ‖y⁻¹ ^ (j + 1)‖ = 1 := by simp [hy]
    calc ‖dk y (j + 1)‖ ≤ ‖dk y j‖ + ‖y ^ (j + 1)‖ + ‖y⁻¹ ^ (j + 1)‖ := norm_add₃_le
      _ ≤ _ := by rw [a, b]; push_cast; linarith
theorem symmetricPower_character_eq_dirichletKernel {α β : ℂ} (ha : α ≠ 0) (hb : β ≠ 0) (j : ℕ) :
    ∑ l ∈ Finset.range (2 * j + 1), α ^ (2 * j - l) * β ^ l = (α * β) ^ j * dk (α / β) j := by
  induction j with
  | zero => simp [dk]
  | succ j h =>
    have e : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ']
    have m : ∑ l ∈ Finset.range (2 * j + 1), α ^ (2 * (j + 1) - (l + 1)) * β ^ (l + 1) =
        α * β * ∑ l ∈ Finset.range (2 * j + 1), α ^ (2 * j - l) * β ^ l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have : l ≤ 2 * j := by have := Finset.mem_range.1 hl; omega
      have e2 : 2 * (j + 1) - (l + 1) = (2 * j - l) + 1 := by omega
      rw [e2]; ring
    have p1 : (α * β) ^ (j + 1) * (α / β) ^ (j + 1) = α ^ (2 * (j + 1)) := by
      rw [← mul_pow, pow_mul]; congr 1; field_simp
    have p2 : (α * β) ^ (j + 1) * (α / β)⁻¹ ^ (j + 1) = β ^ (2 * j + 1 + 1) := by
      rw [← mul_pow, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul]; congr 1; field_simp
    rw [m, h, show 2 * (j + 1) - (2 * j + 1 + 1) = 0 by omega, Nat.sub_zero]
    simp only [dk, mul_add, p1, p2]
    ring
theorem sum_norm {y : ℂ} (hy : ‖y‖ = 1) (N : ℕ) : ‖∑ j ∈ Finset.range N, dk y j‖ ≤ ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_dk_le hy j)
theorem sum_conj {y : ℂ} (hy : ‖y‖ = 1) (N : ℕ) : conj (∑ j ∈ Finset.range N, dk y j) = ∑ j ∈ Finset.range N, dk y j := by
  rw [map_sum]; exact Finset.sum_congr rfl fun j _ => conj_dk_of_norm_eq_one hy j
theorem mean_e {ι κ : Type} (e : ι ≃ κ) {q : κ → ℝ} {q' : ι → ℝ} (hq : ∀ v, q (e v) = q' v) {g : κ → ℂ} {m : ℂ}
    (h : Mean q g m) : Mean q' (fun v => g (e v)) m := by
  unfold Mean at h ⊢
  refine h.congr fun s => ?_
  rw [← e.tsum_eq]
  simp only [hq]
theorem isSummableNormSystem_equiv {ι κ : Type} (e : ι ≃ κ) {q : κ → ℝ} {q' : ι → ℝ} (hq : ∀ v, q (e v) = q' v) (h : IsSummableNormSystem q) : IsSummableNormSystem q' :=
  ⟨fun v => hq v ▸ h.1 (e v), fun s hs => by
    have := (e.summable_iff).2 (h.2 s hs)
    simpa [Function.comp_def, hq] using this⟩
theorem bessel {ι κ : Type} (q : ι → ℝ) (q' : κ → ℝ) (hq : IsSummableNormSystem q) (hq' : IsSummableNormSystem q') (M : DirichletMeanRules₂) (u : κ → ι) (d : ℕ)
    (hu : ∀ w, q' w = q (u w) ∨ q (u w) ^ 2 ≤ q' w) (hf : ∀ v, {w | u w = v}.Finite ∧ {w | u w = v}.ncard ≤ d)
    (h1 : Mean q' (fun _ => 1) 1) (T : ι → ℂ) (G : κ → ℂ) (n m : ℂ) (C : ℝ)
    (hT : ∀ᶠ v in cofinite, ‖T v‖ ≤ C) (hr : ∀ᶠ v in cofinite, conj (T v) = T v)
    (hTT : Mean q (fun v => T v * conj (T v)) n) (hG : Bdd G) (hm : Mean q' G m)
    (hGT : ∀ᶠ w in cofinite, q' w = q (u w) → G w = T (u w)) : 2 * m.re ≤ d + n.re := by
  obtain ⟨m1, m2, m3, -, -, m6, -, m8⟩ := M ι q hq
  set S : ι → Set κ := fun v => {w | u w = v ∧ q' w = q v} with hS
  have fin : ∀ v, (S v).Finite := fun v => (hf v).1.subset fun w h => h.1
  have rd : ∀ v, (S v).ncard ≤ d := fun v =>
    (Set.ncard_le_ncard (fun w h => h.1) (hf v).1).trans (hf v).2
  have sc : ∀ (v : ι) (c : ℂ) (g : κ → ℂ), (∀ w ∈ S v, g w = c) → ∑ᶠ w ∈ S v, g w = (S v).ncard * c := by
    intro v c g h
    rw [finsum_mem_eq_finite_toFinset_sum _ (fin v), Finset.sum_congr rfl (g := fun _ => c)
      (fun w hw => h w ((fin v).mem_toFinset.1 hw)), Finset.sum_const, nsmul_eq_mul,
      Set.ncard_eq_toFinset_card _ (fin v)]
  have b1 : Bdd (fun _ : κ => (1 : ℂ)) := ⟨1, by simp⟩
  have r1 : Mean q (fun v => ((S v).ncard : ℂ)) 1 := by
    refine m1 _ _ _ (Eventually.of_forall fun v => ?_) ((m8 κ q' u _ d 1 hq' b1 hu hf).1 h1)
    rw [sc v 1 _ (fun _ _ => rfl), mul_one]
  have bad : ∀ᶠ v in cofinite, ∀ w ∈ S v, G w = T v := by
    have hfin : (u '' {w | ¬ (q' w = q (u w) → G w = T (u w))}).Finite := Set.Finite.image _ hGT
    refine hfin.eventually_cofinite_notMem.mono fun v hv w hw => ?_
    by_contra c
    exact hv ⟨w, fun x => c (by rw [← hw.1]; exact x (by rw [hw.1]; exact hw.2)), hw.1⟩
  have r2 : Mean q (fun v => ((S v).ncard : ℂ) * T v) m := by
    refine m1 _ _ _ ?_ ((m8 κ q' u _ d m hq' hG hu hf).1 hm)
    filter_upwards [bad] with v hv
    exact sc v _ _ hv
  have nr : ∀ v, ‖((S v).ncard : ℂ)‖ ≤ d := fun v => by
    rw [Complex.norm_natCast]; exact_mod_cast rd v
  have B1 : Bdd (fun v => (d : ℂ) * ((S v).ncard : ℂ)) := ⟨d * d, Eventually.of_forall fun v => by
    rw [norm_mul, Complex.norm_natCast]; exact mul_le_mul_of_nonneg_left (nr v) (Nat.cast_nonneg _)⟩
  have B2 : Bdd (fun v => (-2 : ℂ) * (((S v).ncard : ℂ) * T v)) := ⟨2 * (d * |C|), by
    filter_upwards [hT] with v h
    rw [norm_mul, norm_mul]
    have : ‖(-2 : ℂ)‖ = 2 := by simp
    rw [this]
    have := mul_le_mul (nr v) (h.trans (le_abs_self C)) (norm_nonneg _) (Nat.cast_nonneg _)
    linarith⟩
  have B3 : Bdd (fun v => T v * conj (T v)) := ⟨|C| * |C|, by
    filter_upwards [hT] with v h
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (h.trans (le_abs_self C)) (h.trans (le_abs_self C)) (norm_nonneg _) (abs_nonneg _)⟩
  have B12 : Bdd (fun v => (d : ℂ) * ((S v).ncard : ℂ) + (-2 : ℂ) * (((S v).ncard : ℂ) * T v)) := by
    obtain ⟨c1, h1'⟩ := B1
    obtain ⟨c2, h2'⟩ := B2
    exact ⟨c1 + c2, by
      filter_upwards [h1', h2'] with v a b
      exact (norm_add_le _ _).trans (add_le_add a b)⟩
  have hbddTripleSum : Bdd (fun v => (d : ℂ) * ((S v).ncard : ℂ) + (-2 : ℂ) * (((S v).ncard : ℂ) * T v) + T v * conj (T v)) := by
    obtain ⟨c1, h1'⟩ := B12
    obtain ⟨c2, h2'⟩ := B3
    exact ⟨c1 + c2, by
      filter_upwards [h1', h2'] with v a b
      exact (norm_add_le _ _).trans (add_le_add a b)⟩
  have R := m2 _ _ _ _ B12 B3 (m2 _ _ _ _ B1 B2 (m3 _ _ d r1) (m3 _ _ (-2) r2)) hTT
  have pos := m6 _ _ hbddTripleSum (by
    filter_upwards [hr] with v h
    obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.1 h
    have hd : ((S v).ncard : ℝ) ≤ d := by exact_mod_cast rd v
    have h0 : (0 : ℝ) ≤ (S v).ncard := Nat.cast_nonneg _
    rw [ht]
    simp only [Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
      Complex.natCast_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero, zero_mul,
      neg_zero, add_zero, Complex.mul_im]
    nlinarith [sq_nonneg (((S v).ncard : ℝ) - t), mul_nonneg h0 (sub_nonneg.2 hd)]) R
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, sub_zero, zero_mul, neg_zero] at pos
  linarith
end BesselSymmetricPowerKernels
end CyclicBaseChange.A
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A.BesselSymmetricPowerKernels
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
open QuadraticCMBaseChange (tempered_singleton_iff tr_one norm_heckeUniformizerValue)
variable {k : Fld} [NumberField k]
theorem exists_tempered_twist_pow (D : Dua) {π : UC k} (h : Tm {π}) {χ : Hecke k} (u : UH χ) (n : ℕ) :
    ∃ π' : UC k, Tm {π'} ∧ π'.1.1 = π.1.1 ∧ ∀ᶠ v in cofinite, sa π' v = (sa π v).map (cx χ v ^ n * ·) := by
  induction n with
  | zero => exact ⟨π, h, rfl, Eventually.of_forall fun v => by simp⟩
  | succ n ih =>
    obtain ⟨a, ta, ra, ea⟩ := ih
    obtain ⟨b, rb, eb⟩ := (D k).2.2.2.2 a χ u
    refine ⟨b, tempered_singleton_iff.2 ?_, rb.trans ra, ?_⟩
    · filter_upwards [tempered_singleton_iff.1 ta, eb] with v p e z hz
      rw [e] at hz
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
      rw [norm_mul, norm_heckeUniformizerValue u, one_mul]
      exact p x hx
    · filter_upwards [ea, eb] with v p e
      rw [e, p, Multiset.map_map]
      refine Multiset.map_congr rfl fun z _ => ?_
      simp only [Function.comp_apply]
      ring
theorem tr_add (A B : Multiset (UC k)) (v : AutomorphicTensorProduct.Pl k) : tr (A + B) v = tr A v + tr B v := by
  simp [tr, saI, Multiset.add_bind]
theorem tempered_add {A B : Multiset (UC k)} (a : Tm A) (b : Tm B) : Tm (A + B) := by
  filter_upwards [a, b] with v p r z hz
  rw [saI, Multiset.add_bind, Multiset.mem_add] at hz
  exact hz.elim (p z) (r z)
theorem pairing_add_left₃ (A B C : Multiset (UC k)) : pr (A + B) C = pr A C + pr B C := by simp [pr]
theorem proj_mem₂ {B : Multiset (UC k)} {a : UC k} (h : a ∈ B) : 1 ≤ pr B {a} := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h
  simp [pr]
theorem pr_self_eq_card_of_nodup {A : Multiset (UC k)} (h : A.Nodup) : pr A A = Multiset.card A := by
  have : (A.map fun a => A.count a) = A.map fun _ => 1 :=
    Multiset.map_congr rfl fun a ha => Multiset.count_eq_one_of_mem h ha
  rw [pr, this]
  simp
theorem one_sa (D : Dua) (v : AutomorphicTensorProduct.Pl k) : sa (UC.one k) v = {1} := ((D k).2.2.1.1 v).2
theorem tempered_singleton_one (D : Dua) : Tm {UC.one k} := tempered_singleton_iff.2 (Eventually.of_forall fun v z hz => by
  rw [one_sa D, Multiset.mem_singleton] at hz
  simp [hz])
theorem tr_1 (D : Dua) (v : AutomorphicTensorProduct.Pl k) : tr {UC.one k} v = 1 := by
  rw [tr_one, one_sa D]; simp
theorem epow (D : Dua) {χ₁ χ₂ : Hecke k} (u₁ : UH χ₁) (u₂ : UH χ₂) (n : ℕ) :
    ∃ X : UC k, Tm {X} ∧ ∀ᶠ v in cofinite, tr {X} v = (cx χ₁ v * cx χ₂ v) ^ n := by
  obtain ⟨a, ta, -, ea⟩ := exists_tempered_twist_pow D (tempered_singleton_one D) u₁ n
  obtain ⟨b, tb, -, eb⟩ := exists_tempered_twist_pow D ta u₂ n
  refine ⟨b, tb, ?_⟩
  filter_upwards [ea, eb] with v p r
  rw [tr_one, r, p, one_sa D]
  simp [mul_pow]
  ring
theorem ej (D : Dua) (y : AutomorphicTensorProduct.Pl k → ℂ) (hp : ∀ n : ℕ, ∃ X : UC k, Tm {X} ∧ ∀ᶠ v in cofinite, tr {X} v = y v ^ n)
    (hm : ∀ n : ℕ, ∃ X : UC k, Tm {X} ∧ ∀ᶠ v in cofinite, tr {X} v = (y v)⁻¹ ^ n) (j : ℕ) :
    ∃ B : Multiset (UC k), Tm B ∧ UC.one k ∈ B ∧ ∀ᶠ v in cofinite, tr B v = dk (y v) j := by
  induction j with
  | zero => exact ⟨{UC.one k}, tempered_singleton_one D, by simp, Eventually.of_forall fun v => by rw [tr_1 D]; rfl⟩
  | succ j ih =>
    obtain ⟨B, tB, oB, eB⟩ := ih
    obtain ⟨X, tX, eX⟩ := hp (j + 1)
    obtain ⟨Y, tY, eY⟩ := hm (j + 1)
    refine ⟨B + {X} + {Y}, tempered_add (tempered_add tB tX) tY, by simp [oB], ?_⟩
    filter_upwards [eB, eX, eY] with v a b c
    rw [tr_add, tr_add, a, b, c, dk]
theorem exists_multiset_trace_eq_sum_kernels (D : Dua) (y : AutomorphicTensorProduct.Pl k → ℂ) (hp : ∀ n : ℕ, ∃ X : UC k, Tm {X} ∧ ∀ᶠ v in cofinite, tr {X} v = y v ^ n)
    (hm : ∀ n : ℕ, ∃ X : UC k, Tm {X} ∧ ∀ᶠ v in cofinite, tr {X} v = (y v)⁻¹ ^ n) (N : ℕ) :
    ∃ B : Multiset (UC k), Tm B ∧ N ≤ pr B {UC.one k} ∧ ∀ᶠ v in cofinite, tr B v = ∑ j ∈ Finset.range N, dk (y v) j := by
  induction N with
  | zero => exact ⟨0, by simp [Tm, saI], Nat.zero_le _, Eventually.of_forall fun v => by simp [tr, saI]⟩
  | succ N ih =>
    obtain ⟨B, tB, pB, eB⟩ := ih
    obtain ⟨C, tC, oC, eC⟩ := ej D y hp hm N
    refine ⟨B + C, tempered_add tB tC, ?_, ?_⟩
    · rw [pairing_add_left₃]; have := proj_mem₂ oC; omega
    · filter_upwards [eB, eC] with v a b
      rw [tr_add, a, b, Finset.sum_range_succ]
theorem sum_tw' (t : Multiset ℂ) (c : ℂ) : (t.map (c * ·)).sum = c * t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a s h => simp [h, mul_add]
theorem fsum (D : Dua) (ρ : ℕ → UC k) (rk : ∀ j, (ρ j).1.1 = 2 * j + 1) (tm : ∀ j, Tm {ρ j}) {χ : Hecke k} (u : UH χ)
    (y : AutomorphicTensorProduct.Pl k → ℂ) (ht : ∀ j, ∀ᶠ v in cofinite, cx χ v ^ j * tr {ρ j} v = dk (y v) j) (N : ℕ) :
    ∃ A : Multiset (UC k), pr A A = N ∧ Tm A ∧ ∀ᶠ v in cofinite, tr A v = ∑ j ∈ Finset.range N, dk (y v) j := by
  choose τ tτ rτ eτ using fun j => exists_tempered_twist_pow D (tm j) u j
  have inj : Function.Injective τ := fun i j h => by
    have := (rτ i).symm.trans ((congrArg (fun x : UC k => x.1.1) h).trans (rτ j))
    rw [rk, rk] at this
    omega
  refine ⟨(Multiset.range N).map τ, ?_, ?_, ?_⟩
  · rw [pr_self_eq_card_of_nodup ((Multiset.nodup_range N).map inj)]
    simp
  · filter_upwards [(Filter.eventually_all_finset (Finset.range N)).2 fun j _ => tempered_singleton_iff.1 (tτ j)] with v h a ha
    obtain ⟨π, hπ, ha'⟩ := Multiset.mem_bind.1 ha
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hπ
    exact h j (Finset.mem_range.2 (Multiset.mem_range.1 hj)) a ha'
  · filter_upwards [(Filter.eventually_all_finset (Finset.range N)).2 fun j _ => eτ j,
      (Filter.eventually_all_finset (Finset.range N)).2 fun j _ => ht j] with v h h'
    have : tr ((Multiset.range N).map τ) v = ∑ j ∈ Finset.range N, (sa (τ j) v).sum := by
      simp only [tr, saI, Multiset.sum_bind, Multiset.map_map, Function.comp_def]
      rfl
    rw [this]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h j hj, ← h' j hj, tr_one, sum_tw']
end CyclicBaseChange.A.BesselSymmetricPowerKernels
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A.BesselSymmetricPowerKernels
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
open QuadraticCMBaseChange (tempered_singleton_iff tr_one norm_heckeUniformizerValue)
theorem modE (E : Type) [Field E] [NumberField E] : ∃ (k : Fld) (_ : NumberField k), Nonempty (k ≃+* E) := by
  let i : E →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let s : E ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  have n2 : NumberField i.fieldRange := NumberField.of_ringEquiv E _ s
  exact ⟨i.fieldRange, n2, ⟨s.symm⟩⟩
theorem pair_eq {a b c d : ℂ} (h : ({a, b} : Multiset ℂ) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h' : a ::ₘ {b} = c ::ₘ {d} := h
  rcases Multiset.cons_eq_cons.1 h' with ⟨e, e'⟩ | ⟨-, cs, e1, e2⟩
  · exact Or.inl ⟨e, Multiset.singleton_inj.1 e'⟩
  · obtain ⟨r1, rfl⟩ := (Multiset.singleton_eq_cons_iff _).1 e1
    obtain ⟨r2, -⟩ := (Multiset.singleton_eq_cons_iff _).1 e2
    exact Or.inr ⟨r2.symm, r1⟩
theorem eventually_cofinite_of_comp_equiv {α β : Type} (e : α ≃ β) {p : β → Prop} (h : ∀ᶠ v in cofinite, p (e v)) : ∀ᶠ x in cofinite, p x := by
  have := e.symm.injective.tendsto_cofinite.eventually h
  simpa using this
theorem ae_pl' {α β : Type} (e : α ≃ β) {p : β → Prop} (h : ∀ᶠ x in cofinite, p x) : ∀ᶠ v in cofinite, p (e v) :=
  e.injective.tendsto_cofinite.eventually h
theorem nrm {a b : ℂ} (h : ‖a‖ = 1 ∧ ‖b‖ = 1) : ‖a / b‖ = 1 := by simp [h.1, h.2]
theorem exists_multiset_trace_eq_kernel_sum (D : Dua) {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
    {pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k} (C : FieldModelCorrespondence σ pl) (f : RamanujanSelberg.Form F) (hs : CyclicBaseChange.SymCusp f)
    (ht : ∀ v a, RamanujanSelberg.Sat v f.φ a → ∀ z ∈ a, ‖z‖ = 1) (α β : RamanujanSelberg.Pl F → ℂ)
    (hab : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ {α v, β v}) (N : ℕ) :
    ∃ A : Multiset (UC k), pr A A = N ∧ Tm A ∧ ∀ᶠ v in cofinite, tr A (pl v) = ∑ j ∈ Finset.range N, dk (α v / β v) j := by
  obtain ⟨π₁, -, h₁, -⟩ := C.2.2.1 f
  choose g hgn hgs using hs
  choose ρ hρn hρs hρi using fun j => C.2.2.1 (g (2 * j))
  have key : ∀ j, ∀ᶠ v in cofinite, (∀ z ∈ sa (ρ j) (pl v), ‖z‖ = 1) ∧
      tr {ρ j} (pl v) = (α v * β v) ^ j * dk (α v / β v) j := fun j => by
    filter_upwards [hgs (2 * j), hab] with v ⟨a, b, s1, s2⟩ s3
    have e := (h₁ v _ s1).2.symm.trans (h₁ v _ s3).2
    have ra : ‖a‖ = 1 := ht v _ s1 a (by simp)
    have rb : ‖b‖ = 1 := ht v _ s1 b (by simp)
    have es := (hρs j v _ s2).2
    have a0 : a ≠ 0 := fun c => by simp [c] at ra
    have b0 : b ≠ 0 := fun c => by simp [c] at rb
    constructor
    · rw [es]
      intro z hz
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
      simp [ra, rb]
    · rw [tr_one, es]
      have : ((Multiset.range (2 * j + 1)).map fun i => a ^ (2 * j - i) * b ^ i).sum =
          ∑ i ∈ Finset.range (2 * j + 1), a ^ (2 * j - i) * b ^ i := rfl
      rw [this, symmetricPower_character_eq_dirichletKernel a0 b0]
      rcases pair_eq e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [mul_comm (β v) (α v), ← inv_div (α v) (β v), dk_inv_eq]
  obtain ⟨ω, hω1, hωs, -⟩ := (D k).2.1 π₁
  obtain ⟨ω', hω'n, hω's, -⟩ := (D k).1 ω
  obtain ⟨χ, uχ, eχ⟩ := (D k).2.2.2.1 ω' (hω'n.trans hω1)
  have cχ : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, cx χ (pl v) * (α v * β v) = 1 := by
    filter_upwards [ae_pl' pl eχ, hab] with v a b
    have s := h₁ v _ b
    have ra : ‖α v‖ = 1 := ht v _ b _ (by simp)
    have rb : ‖β v‖ = 1 := ht v _ b _ (by simp)
    have a0 : α v ≠ 0 := fun c => by simp [c] at ra
    have b0 : β v ≠ 0 := fun c => by simp [c] at rb
    have w1 := hωs _ s.1
    have w2 := (hω's (pl v)).2 w1.1
    rw [w1.2, s.2, a] at w2
    simp at w2
    rw [w2]
    field_simp
  obtain ⟨A, a, b, c⟩ := fsum D ρ (fun j => (hρn j).trans (hgn (2 * j)))
    (fun j => tempered_singleton_iff.2 (eventually_cofinite_of_comp_equiv pl ((key j).mono fun v h => h.1))) uχ
    (fun x => α (pl.symm x) / β (pl.symm x)) (fun j => eventually_cofinite_of_comp_equiv pl (by
      filter_upwards [key j, cχ] with v h h'
      rw [h.2, ← mul_assoc, ← mul_pow, h', one_pow, one_mul]
      simp)) N
  refine ⟨A, a, b, ?_⟩
  filter_upwards [ae_pl' pl c] with v h
  rw [h]
  simp
theorem eside (D : Dua) (Pk : PlK) {k : Fld} [NumberField k] (a b : UC k) (ha : a.1.1 = 1) (hb : b.1.1 = 1) :
    ∃ A₁ B₁ : AutomorphicTensorProduct.Pl k → ℂ, (∀ᶠ v in cofinite, sa a v = {A₁ v} ∧ sa b v = {B₁ v} ∧ ‖A₁ v‖ = 1 ∧ ‖B₁ v‖ = 1) ∧
      ∀ N : ℕ, ∃ B : Multiset (UC k), Tm B ∧ N ≤ pr B {UC.one k} ∧
        ∀ᶠ v in cofinite, tr B v = ∑ j ∈ Finset.range N, dk (A₁ v / B₁ v) j := by
  have ch : ∀ c : UC k, c.1.1 = 1 → ∃ χ χ' : Hecke k, UH χ ∧ UH χ' ∧ (∀ᶠ v in cofinite, sa c v = {cx χ v}) ∧
      ∀ᶠ v in cofinite, cx χ' v = (cx χ v)⁻¹ := fun c hc => by
    obtain ⟨c', rc, sc, -⟩ := (D k).1 c
    obtain ⟨χ, u, e⟩ := (D k).2.2.2.1 c hc
    obtain ⟨χ', u', e'⟩ := (D k).2.2.2.1 c' (rc.trans hc)
    refine ⟨χ, χ', u, u', e, ?_⟩
    filter_upwards [((Pk k).2.2 c).1, e, e'] with v s p r
    have := (sc v).2 s
    rw [p, r] at this
    simpa using this
  obtain ⟨χa, χa', ua, ua', ea, ia⟩ := ch a ha
  obtain ⟨χb, χb', ub, ub', eb, ib⟩ := ch b hb
  refine ⟨cx χa, cx χb, ?_, fun N => exists_multiset_trace_eq_sum_kernels D _ (fun n => ?_) (fun n => ?_) N⟩
  · filter_upwards [ea, eb] with v p r
    exact ⟨p, r, norm_heckeUniformizerValue ua v, norm_heckeUniformizerValue ub v⟩
  · obtain ⟨X, t, e⟩ := epow D ua ub' n
    refine ⟨X, t, ?_⟩
    filter_upwards [e, ib] with v p r
    rw [p, r, div_eq_mul_inv]
  · obtain ⟨X, t, e⟩ := epow D ub ua' n
    refine ⟨X, t, ?_⟩
    filter_upwards [e, ia] with v p r
    rw [p, r, inv_div, div_eq_mul_inv]
end CyclicBaseChange.A.BesselSymmetricPowerKernels
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A.BesselSymmetricPowerKernels
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
theorem Plc_q_of_Corr (Pk : PlK) {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
    {pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k} (C : FieldModelCorrespondence σ pl) : IsSummableNormSystem (RamanujanSelberg.q : RamanujanSelberg.Pl F → ℝ) :=
  isSummableNormSystem_equiv (q := fun v : AutomorphicTensorProduct.Pl k => (SymplecticTransfer.qv v : ℝ)) pl C.1 (Pk k).1
theorem mean_comp_placeEquiv {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
    {pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k} (C : FieldModelCorrespondence σ pl) {g : AutomorphicTensorProduct.Pl k → ℂ} {m : ℂ} (h : HasPlaceMean g m) :
    Mean (RamanujanSelberg.q : RamanujanSelberg.Pl F → ℝ) (fun v => g (pl v)) m :=
  mean_e (q := fun v : AutomorphicTensorProduct.Pl k => (SymplecticTransfer.qv v : ℝ)) pl C.1 h
theorem norm_eq_or_norm_under_sq_le {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (hq : IsSummableNormSystem (RamanujanSelberg.q : RamanujanSelberg.Pl F → ℝ)) (w : RamanujanSelberg.Pl E) : RamanujanSelberg.q w = RamanujanSelberg.q (w.under (𝓞 F)) ∨ RamanujanSelberg.q (w.under (𝓞 F)) ^ 2 ≤ RamanujanSelberg.q w := by
  have e := PartialLFunctionPoleOrder.q_pow (F := F) (K := E) (w := w) rfl
  have f0 := PartialLFunctionPoleOrder.f_pos (F := F) w
  by_cases h : w.asIdeal.inertiaDeg (𝓞 F) = 1
  · left; rw [e, h, pow_one]
  · right
    rw [e]
    exact pow_le_pow_right₀ (by linarith [hq.1 (w.under (𝓞 F))]) (by omega)
theorem hf_ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : RamanujanSelberg.Pl F) :
    {w : RamanujanSelberg.Pl E | w.under (𝓞 F) = v}.Finite ∧ {w : RamanujanSelberg.Pl E | w.under (𝓞 F) = v}.ncard ≤ Module.finrank F E :=
  ⟨RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ v, by
    rw [Set.ncard_eq_toFinset_card _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ v), ← PartialLFunctionPoleOrder.sum_ramification_inertia_places v, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => PartialLFunctionPoleOrder.one_le_ramificationIdx_mul_inertiaDeg w⟩
theorem eventually_forall_same_real_place {F : Type} [Field F] [NumberField F] (p : RamanujanSelberg.Pl F → Prop) (hU : ∀ᶠ x in cofinite, p x) :
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ x : RamanujanSelberg.Pl F,
      x.under (𝓞 (maximalRealSubfield F)) = v.under (𝓞 (maximalRealSubfield F)) → p x :=
  RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_under₆ (RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_forall_under_eq₂ hU)
theorem no_split (M : DirichletMeanRules₂) (Pk : PlK) (P : TemperedTraceOrthogonality) (D : Dua) (CE : FieldModelCorrespondenceExists) (r6 : CyclicBaseChange.RamanujanRankLeSix) (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (hF : IsTotallyReal F ∨ IsCMField F) (f : RamanujanSelberg.Form F) (hn : f.n = 2)
    (hs : CyclicBaseChange.SymCusp f) (a b : RamanujanSelberg.Form E) (ha : a.n = 1) (hb : b.n = 1)
    (hab : ∀ (w : RamanujanSelberg.Pl E) c, RamanujanSelberg.Sat (w.under (𝓞 F)) f.φ c →
      (∀ x : RamanujanSelberg.Pl F, x.under (𝓞 (maximalRealSubfield F)) = (w.under (𝓞 F)).under (𝓞 (maximalRealSubfield F)) →
        ∃ b, RamanujanSelberg.Sat x f.φ b) →
      ∃ c₁ c₂, RamanujanSelberg.Sat w a.φ c₁ ∧ RamanujanSelberg.Sat w b.φ c₂ ∧ c.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) = c₁ + c₂) : False := by
  obtain ⟨k₁, i₁, ⟨σ₁⟩⟩ := modE F
  obtain ⟨k₂, i₂, ⟨σ₂⟩⟩ := modE E
  obtain ⟨pl₁, C₁⟩ := CE F k₁ σ₁
  obtain ⟨pl₂, C₂⟩ := CE E k₂ σ₂
  have ht : ∀ v c, RamanujanSelberg.Sat v f.φ c → ∀ z ∈ c, ‖z‖ = 1 := (r6 F hF f (by omega)).2.2.2.1
  have hv : ∀ᶠ v in cofinite, ∃ α β, RamanujanSelberg.Sat v f.φ {α, β} :=
    (hs 0).choose_spec.2.mono fun v ⟨α, β, s, _⟩ => ⟨α, β, s⟩
  have ex : ∀ v, ∃ α β : ℂ, (∃ α β, RamanujanSelberg.Sat v f.φ {α, β}) → RamanujanSelberg.Sat v f.φ {α, β} := fun v => by
    by_cases h : ∃ α β, RamanujanSelberg.Sat v f.φ {α, β}
    · obtain ⟨α, β, s⟩ := h
      exact ⟨α, β, fun _ => s⟩
    · exact ⟨0, 0, fun c => absurd c h⟩
  choose α β hαβ using ex
  have hab' : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ {α v, β v} := hv.mono fun v h => hαβ v h
  have nz : ∀ᶠ v in cofinite, ‖α v‖ = 1 ∧ ‖β v‖ = 1 :=
    hab'.mono fun v h => ⟨ht v _ h _ (by simp), ht v _ h _ (by simp)⟩
  obtain ⟨d, hd⟩ : ∃ d, d = Module.finrank F E := ⟨_, rfl⟩
  obtain ⟨A, pA, tA, eA⟩ := exists_multiset_trace_eq_kernel_sum D C₁ f hs ht α β hab' (d + 1)
  obtain ⟨πa, ra, sa₁, -⟩ := C₂.2.2.1 a
  obtain ⟨πb, rb, sb₁, -⟩ := C₂.2.2.1 b
  obtain ⟨A₁, B₁, e₁, hE⟩ := eside D Pk πa πb (ra.trans ha) (rb.trans hb)
  obtain ⟨B, tB, pB, eB⟩ := hE (d + 1)
  obtain ⟨m1, -, -, -, -, -, -, -⟩ := M _ _ (Pk k₂).1
  have mB : HasPlaceMean (tr B) (pr B {UC.one k₂} : ℕ) := m1 _ _ _
    (Eventually.of_forall fun v => by rw [tr_1 D, map_one, mul_one]) (P k₂ B {UC.one k₂} tB (tempered_singleton_one D))
  have mA := P k₁ A A tA tA
  have hq : IsSummableNormSystem (RamanujanSelberg.q : RamanujanSelberg.Pl F → ℝ) := Plc_q_of_Corr Pk C₁
  have hq' : IsSummableNormSystem (RamanujanSelberg.q : RamanujanSelberg.Pl E → ℝ) := Plc_q_of_Corr Pk C₂
  have h1 : Mean (RamanujanSelberg.q : RamanujanSelberg.Pl E → ℝ) (fun _ => (1 : ℂ)) 1 := mean_comp_placeEquiv (g := fun _ => (1 : ℂ)) C₂ (Pk k₂).2.1
  have mA' := mean_comp_placeEquiv C₁ mA
  have mB' := mean_comp_placeEquiv C₂ mB
  have c2 := eventually_forall_same_real_place (F := F) (fun x => ∃ c, RamanujanSelberg.Sat x f.φ c) (hab'.mono fun v h => ⟨_, h⟩)
  have hGT : ∀ᶠ w : RamanujanSelberg.Pl E in cofinite, RamanujanSelberg.q w = RamanujanSelberg.q (w.under (𝓞 F)) → tr B (pl₂ w) = tr A (pl₁ (w.under (𝓞 F))) := by
    filter_upwards [RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_under₆ c2, RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_under₆ hab', RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_under₆ eA, ae_pl' pl₂ e₁, ae_pl' pl₂ eB] with w p1 p2 p3 p4 p5 h
    have e := PartialLFunctionPoleOrder.q_pow (F := F) (K := E) (w := w) rfl
    have f1 : w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
      have q2 := hq.1 (w.under (𝓞 F))
      have : RamanujanSelberg.q (w.under (𝓞 F)) ^ w.asIdeal.inertiaDeg (𝓞 F) = RamanujanSelberg.q (w.under (𝓞 F)) ^ 1 := by rw [← e, h, pow_one]
      exact pow_right_injective₀ (by linarith) (by linarith [q2] : RamanujanSelberg.q (w.under (𝓞 F)) ≠ 1 |> fun x => x) this
    obtain ⟨c₁, c₂, s₁, s₂, ec⟩ := hab w _ p2 p1
    have x1 := (sa₁ w c₁ s₁).2
    have x2 := (sb₁ w c₂ s₂).2
    rw [f1] at ec
    simp only [pow_one, Multiset.map_id'] at ec
    rw [← x1, ← x2, p4.1, p4.2.1] at ec
    have e' : ({α (w.under (𝓞 F)), β (w.under (𝓞 F))} : Multiset ℂ) = {A₁ (pl₂ w), B₁ (pl₂ w)} := ec
    rw [p5, p3]
    rcases pair_eq e' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← inv_div, dk_inv_eq]
  have key := bessel RamanujanSelberg.q RamanujanSelberg.q hq hq' M (fun w : RamanujanSelberg.Pl E => w.under (𝓞 F)) d (norm_eq_or_norm_under_sq_le hq) (fun v => hd ▸ hf_ v) h1 (fun v => tr A (pl₁ v))
    (fun w => tr B (pl₂ w)) (pr A A : ℕ) (pr B {UC.one k₂} : ℕ) (∑ j ∈ Finset.range (d + 1), (2 * (j : ℝ) + 1))
    (by
      filter_upwards [eA, nz] with v e n
      rw [e]
      exact sum_norm (nrm n) _)
    (by
      filter_upwards [eA, nz] with v e n
      rw [e]
      exact sum_conj (nrm n) _)
    mA'
    ⟨_, ae_pl' pl₂ (p := fun x => ‖tr B x‖ ≤ ∑ j ∈ Finset.range (d + 1), (2 * (j : ℝ) + 1)) (by
      filter_upwards [eB, e₁] with x e n
      rw [e]
      exact sum_norm (nrm n.2.2) _)⟩
    mB' hGT
  simp only [Complex.natCast_re, pA] at key
  have : ((d + 1 : ℕ) : ℝ) ≤ pr B {UC.one k₂} := by exact_mod_cast pB
  push_cast at key this
  linarith
theorem baseChangeGL2Cuspidal_of_baseChange (M : DirichletMeanRules₂) (Pk : PlK) (P : TemperedTraceOrthogonality) (D : Dua) (CE : FieldModelCorrespondenceExists) (r6 : CyclicBaseChange.RamanujanRankLeSix) (h : CyclicBaseChange.BaseChangeGL2FiniteExtension) :
    CyclicBaseChange.BaseChangeGL2CuspidalOfSymmetricPowers := by
  intro F E _ _ _ _ _ hF f hn hs
  obtain ⟨⟨r, g, x⟩, rk, un, hS, hI⟩ := h F E hF f hn
  have un' : ∀ i, x i = 0 := un
  change ∑ i, (g i).n = 2 at rk
  rcases r with _ | _ | _ | r
  · simp at rk
  · have g0 : (g 0).n = 2 := by simpa using rk
    refine ⟨g 0, g0, fun w a s c => ?_, fun τ l s => ?_⟩
    · obtain ⟨b, hb, e⟩ := hS w a s c
      have e' : a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) = b 0 := by
        rw [e]; simp [un']
      rw [e']
      exact hb 0
    · obtain ⟨b, hb, e⟩ := hI τ l s
      have e' : l = b 0 := by
        rw [e]; simp [un']
      rw [e']
      exact hb 0
  · rw [Fin.sum_univ_two] at rk
    have p0 := (g 0).pos
    have p1 := (g 1).pos
    refine (no_split M Pk P D CE r6 F E hF f hn hs (g 0) (g 1) (by omega) (by omega) fun w c s p => ?_).elim
    obtain ⟨b, hb, e⟩ := hS w c s p
    refine ⟨b 0, b 1, hb 0, hb 1, ?_⟩
    rw [e, Fin.sum_univ_two]
    simp [un']
  · have := Finset.card_nsmul_le_sum Finset.univ (fun i => (g i).n) 1 (fun i _ => (g i).pos)
    simp at this
    omega
end CyclicBaseChange.A.BesselSymmetricPowerKernels
end
end
section
namespace CyclicBaseChange
theorem baseChange2C_of (h : BaseChangeGL2FiniteExtension) : BaseChangeGL2CuspidalOfSymmetricPowers :=
  A.BesselSymmetricPowerKernels.baseChangeGL2Cuspidal_of_baseChange A.meanB A.plK' A.ip' A.dual_cusp_form_properties A.corrEx ramanujanRankLeSix₂ h
end CyclicBaseChange
end
