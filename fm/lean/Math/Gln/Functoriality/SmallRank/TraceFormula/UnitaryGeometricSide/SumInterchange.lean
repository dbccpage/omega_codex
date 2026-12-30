import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.ArchimedeanCharacter
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section
open Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace CountingSumInterchange

theorem fs {α : Type*} (T : Set α) (g : α → ℂ) (F : Finset α) (h : ∀ a, a ∈ T → g a ≠ 0 → a ∈ F) :
    ∑ᶠ a ∈ T, g a = ∑ a ∈ F, if a ∈ T then g a else 0 := by
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset (s := F)]
  · exact Finset.sum_congr rfl fun a _ => by simp [Set.indicator_apply]
  · intro a ha
    have ha' : T.indicator g a ≠ 0 := ha
    by_cases hT : a ∈ T
    · rw [Set.indicator_of_mem hT] at ha'
      exact h a hT ha'
    · rw [Set.indicator_of_notMem hT] at ha'
      exact absurd rfl ha'

theorem exists_of_finsum_ne {α : Type*} {T : Set α} {g : α → ℂ} (h : ∑ᶠ a ∈ T, g a ≠ 0) : ∃ a ∈ T, g a ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (finsum_mem_eq_zero_of_forall_eq_zero hc)

theorem core {Q C P : Type*} (R : Q → Prop) (Pq : Q → P) (rel : Q → C → Prop) (wt : C → ℂ) (has : P → C → Prop)
    (EPs : P → Prop) (b : P → ℂ) (cnt : P → C → ℂ)
    (h1 : ∀ q, R q → EPs (Pq q) ∧ ∀ c, rel q c → has (Pq q) c)
    (h2 : ∀ p p' c, has p c → has p' c → p = p')
    (hP : {p | EPs p ∧ ∃ c, has p c ∧ wt c ≠ 0}.Finite)
    (hC : ∀ p, EPs p → {c | has p c ∧ wt c ≠ 0}.Finite)
    (h4 : ∀ p c, EPs p → has p c → wt c ≠ 0 →
      {q | R q ∧ rel q c}.Finite ∧ (({q | R q ∧ rel q c}).ncard : ℂ) = cnt p c) :
    ∑ᶠ q, (if R q then b (Pq q) * ∑ᶠ c ∈ {c | rel q c}, wt c else 0) =
      ∑ᶠ p ∈ {p | EPs p}, b p * ∑ᶠ c ∈ {c | has p c}, cnt p c * wt c := by
  set Pf : Finset P := hP.toFinset with hPf
  have memP : ∀ p, p ∈ Pf ↔ EPs p ∧ ∃ c, has p c ∧ wt c ≠ 0 := fun p => by simp [hPf]
  have hCfin : {c | ∃ p, EPs p ∧ has p c ∧ wt c ≠ 0}.Finite := by
    refine (hP.biUnion fun p hp => hC p hp.1).subset ?_
    rintro c ⟨p, e, h, w⟩
    exact Set.mem_biUnion (show p ∈ {p | EPs p ∧ ∃ c, has p c ∧ wt c ≠ 0} from ⟨e, c, h, w⟩) ⟨h, w⟩
  set Cf : Finset C := hCfin.toFinset with hCf
  have memC : ∀ c, c ∈ Cf ↔ ∃ p, EPs p ∧ has p c ∧ wt c ≠ 0 := fun c => by simp [hCf]
  have hQfin : {q | R q ∧ ∃ c, rel q c ∧ wt c ≠ 0}.Finite := by
    have : ∀ c ∈ {c | ∃ p, EPs p ∧ has p c ∧ wt c ≠ 0}, {q | R q ∧ rel q c}.Finite := by
      rintro c ⟨p, e, h, w⟩
      exact (h4 p c e h w).1
    refine (hCfin.biUnion this).subset ?_
    rintro q ⟨r, c, hr, w⟩
    exact Set.mem_biUnion (show c ∈ {c | ∃ p, EPs p ∧ has p c ∧ wt c ≠ 0} from
      ⟨Pq q, (h1 q r).1, (h1 q r).2 c hr, w⟩) ⟨r, hr⟩
  set Qf : Finset Q := hQfin.toFinset with hQf
  have memQ : ∀ q, q ∈ Qf ↔ R q ∧ ∃ c, rel q c ∧ wt c ≠ 0 := fun q => by simp [hQf]
  have inner : ∀ q, R q → ∑ᶠ c ∈ {c | rel q c}, wt c = ∑ c ∈ Cf, if rel q c then wt c else 0 := fun q r => by
    rw [fs {c | rel q c} _ Cf fun c hr w => (memC c).2 ⟨Pq q, (h1 q r).1, (h1 q r).2 c hr, w⟩]
    rfl
  have lhs : ∑ᶠ q, (if R q then b (Pq q) * ∑ᶠ c ∈ {c | rel q c}, wt c else 0) =
      ∑ q ∈ Qf, ∑ c ∈ Cf, if rel q c then b (Pq q) * wt c else 0 := by
    rw [finsum_eq_sum_of_support_subset (s := Qf)]
    · refine Finset.sum_congr rfl fun q hq => ?_
      have r := ((memQ q).1 hq).1
      rw [if_pos r, inner q r, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
    · intro q hq
      have hq' : (if R q then b (Pq q) * ∑ᶠ c ∈ {c | rel q c}, wt c else 0) ≠ 0 := hq
      by_cases r : R q
      · rw [if_pos r] at hq'
        obtain ⟨c, hc, w⟩ := exists_of_finsum_ne (right_ne_zero_of_mul hq')
        exact (memQ q).2 ⟨r, c, hc, w⟩
      · rw [if_neg r] at hq'
        exact absurd rfl hq'
  have rhs : ∑ᶠ p ∈ {p | EPs p}, b p * ∑ᶠ c ∈ {c | has p c}, cnt p c * wt c =
      ∑ p ∈ Pf, ∑ c ∈ Cf, if has p c then b p * (cnt p c * wt c) else 0 := by
    have inn : ∀ p, EPs p → ∑ᶠ c ∈ {c | has p c}, cnt p c * wt c = ∑ c ∈ Cf, if has p c then cnt p c * wt c else 0 :=
      fun p e => by
        rw [fs {c | has p c} _ Cf fun c h w => (memC c).2 ⟨p, e, h, right_ne_zero_of_mul w⟩]
        rfl
    rw [fs {p | EPs p} _ Pf]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have e := ((memP p).1 hp).1
      rw [if_pos (show p ∈ {p | EPs p} from e), inn p e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
    · intro p e hne
      obtain ⟨c, hc, w⟩ := exists_of_finsum_ne (right_ne_zero_of_mul hne)
      exact (memP p).2 ⟨e, c, hc, right_ne_zero_of_mul w⟩
  rw [lhs, rhs, Finset.sum_comm, Finset.sum_comm (s := Pf)]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨p, e, h, w⟩ := (memC c).1 hc
  have hpP : p ∈ Pf := (memP p).2 ⟨e, c, h, w⟩
  obtain ⟨f41, f42⟩ := h4 p c e h w
  have r : ∑ p' ∈ Pf, (if has p' c then b p' * (cnt p' c * wt c) else 0) = b p * (cnt p c * wt c) := by
    rw [Finset.sum_eq_single p]
    · rw [if_pos h]
    · intro p' _ hne
      rw [if_neg fun h' => hne (h2 _ _ _ h' h)]
    · intro hn
      exact absurd hpP hn
  rw [r, ← f42]
  have hfil : Qf.filter (fun q => rel q c) = f41.toFinset := by
    ext q
    simp only [Finset.mem_filter, memQ, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, c, x.2, w⟩, x.2⟩⟩
  rw [← Finset.sum_filter, hfil, Set.ncard_eq_toFinset_card _ f41,
    Finset.sum_congr rfl (g := fun _ => b p * wt c) fun q hq => by
      have hq' : R q ∧ rel q c := by simpa using hq
      rw [h2 _ _ c ((h1 q hq'.1).2 c hq'.2) h]]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

theorem regroup {P Pr : Type*} (EPs : P → Prop) (M : Pr → Prop) (mul : Pr → P) (deg : Pr → ℕ) (Fc : P → Set Pr)
    (S : ℕ → Set Pr) (n : ℕ) (g : ℕ → ℂ) (t : Pr → ℂ) (v : ℂ) (hFc : ∀ p f, f ∈ Fc p ↔ M f ∧ mul f = p)
    (hfct : ∀ p, EPs p → (Fc p).Finite) (Pf : Finset P)
    (hPf : ∀ f, M f → EPs (mul f) → t f ≠ 0 → mul f ∈ Pf) (hPe : ∀ p ∈ Pf, EPs p)
    (hS : ∀ f a, f ∈ S a ↔ EPs (mul f) ∧ M f ∧ deg f = a) (hle : ∀ f, M f → EPs (mul f) → deg f ≤ n) :
    ∑ᶠ p ∈ {p | EPs p}, ∑ᶠ f ∈ Fc p, g (deg f) * (v * t f) =
      v * ∑ a ∈ Finset.range (n + 1), g a * ∑ᶠ f ∈ S a, t f := by
  set F : Finset Pr := Pf.biUnion fun p => if h : EPs p then (hfct p h).toFinset else ∅ with hF
  have memF : ∀ f, f ∈ F ↔ mul f ∈ Pf ∧ M f := fun f => by
    simp only [hF, Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, hf⟩
      rw [dif_pos (hPe p hp)] at hf
      have hf' := (hFc p f).1 ((hfct p (hPe p hp)).mem_toFinset.1 hf)
      exact ⟨hf'.2 ▸ hp, hf'.1⟩
    · rintro ⟨hp, hm⟩
      refine ⟨mul f, hp, ?_⟩
      rw [dif_pos (hPe _ hp)]
      exact (hfct _ (hPe _ hp)).mem_toFinset.2 ((hFc _ f).2 ⟨hm, rfl⟩)
  have l : ∑ᶠ p ∈ {p | EPs p}, ∑ᶠ f ∈ Fc p, g (deg f) * (v * t f) = ∑ f ∈ F, g (deg f) * (v * t f) := by
    rw [fs {p | EPs p} _ Pf]
    · rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := Pf) (g := mul) fun f hf => ((memF f).1 hf).1]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [if_pos (show p ∈ {p | EPs p} from hPe p hp), fs (Fc p) _ (F.filter fun f => mul f = p)]
      · refine Finset.sum_congr rfl fun f hf => ?_
        have h := Finset.mem_filter.1 hf
        rw [if_pos ((hFc p f).2 ⟨((memF f).1 h.1).2, h.2⟩)]
      · intro f hf hne
        obtain ⟨hm, rfl⟩ := (hFc p f).1 hf
        exact Finset.mem_filter.2 ⟨(memF f).2 ⟨hPf f hm (hPe _ hp)
          (right_ne_zero_of_mul (right_ne_zero_of_mul hne)), hm⟩, rfl⟩
    · intro p e hne
      obtain ⟨f, hf, hne'⟩ := exists_of_finsum_ne hne
      obtain ⟨hm, rfl⟩ := (hFc p f).1 hf
      exact hPf f hm e (right_ne_zero_of_mul (right_ne_zero_of_mul hne'))
  have r : ∀ a, ∑ᶠ f ∈ S a, t f = ∑ f ∈ F.filter (fun f => deg f = a), t f := fun a => by
    rw [fs (S a) _ (F.filter fun f => deg f = a)]
    · refine Finset.sum_congr rfl fun f hf => ?_
      have h := Finset.mem_filter.1 hf
      have h' := (memF f).1 h.1
      rw [if_pos ((hS f a).2 ⟨hPe _ h'.1, h'.2, h.2⟩)]
    · intro f hf hne
      obtain ⟨e, hm, hd⟩ := (hS f a).1 hf
      exact Finset.mem_filter.2 ⟨(memF f).2 ⟨hPf f hm e hne, hm⟩, hd⟩
  rw [l, Finset.mul_sum, Finset.sum_congr rfl (g := fun a => ∑ f ∈ F.filter (fun f => deg f = a), g (deg f) * (v * t f)) fun a _ => by
    rw [r a, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.1 hf).2]; ring]
  exact (Finset.sum_fiberwise_of_maps_to (s := F) (t := Finset.range (n + 1)) (g := deg) (fun f hf => by
    have h := (memF f).1 hf
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (hle f h.2 (hPe _ h.1)))) _).symm

theorem mul_fs {α : Type*} (T : Set α) (g : α → ℂ) (k : ℂ) (hfin : (T ∩ Function.support g).Finite) :
    ∑ᶠ a ∈ T, k * g a = k * ∑ᶠ a ∈ T, g a := by
  have hm : ∀ a, a ∈ T → g a ≠ 0 → a ∈ hfin.toFinset := fun a h1 h2 => hfin.mem_toFinset.2 ⟨h1, h2⟩
  rw [fs T _ hfin.toFinset fun a h1 h2 => hm a h1 (right_ne_zero_of_mul h2), fs T g _ hm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

theorem inner_swap {C F : Type*} (S : Set C) (T : Set F) (hT : T.Finite) (v : C → ℂ)
    (hS : (S ∩ Function.support v).Finite) (m k : ℂ) (G : F → ℂ) (u : F → C → ℂ) :
    m * ∑ᶠ c ∈ S, (k * ∑ᶠ f ∈ T, G f * u f c) * v c = ∑ᶠ f ∈ T, G f * (m * k * ∑ᶠ c ∈ S, u f c * v c) := by
  have hm : ∀ c, c ∈ S → v c ≠ 0 → c ∈ hS.toFinset := fun a h1 h2 => hS.mem_toFinset.2 ⟨h1, h2⟩
  have hmS : ∀ c ∈ hS.toFinset, c ∈ S := fun c hc => (hS.mem_toFinset.1 hc).1
  have e1 : ∀ c, ∑ᶠ f ∈ T, G f * u f c = ∑ f ∈ hT.toFinset, G f * u f c := fun c =>
    finsum_mem_eq_finite_toFinset_sum _ hT
  rw [fs S _ hS.toFinset fun c h1 h2 => hm c h1 (right_ne_zero_of_mul h2), finsum_mem_eq_finite_toFinset_sum _ hT,
    Finset.mul_sum, Finset.sum_congr rfl (g := fun c => ∑ f ∈ hT.toFinset, G f * (m * k * (u f c * v c))) fun c hc => by
      rw [if_pos (hmS c hc), e1, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [fs S _ hS.toFinset fun c h1 h2 => hm c h1 (right_ne_zero_of_mul h2), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [if_pos (hmS c hc)]

theorem finite_monic_factorisations {K : Type*} [Field K] {P : K[X]} (hP : P ≠ 0) :
    {f : K[X] × K[X] | f.1.Monic ∧ f.2.Monic ∧ f.1 * f.2 = P}.Finite := by
  have hfin : ((fun S : Multiset K[X] => S.prod) '' {S | S ≤ UniqueFactorizationMonoid.normalizedFactors P}).Finite := by
    refine Set.Finite.image _ ((Multiset.powerset (UniqueFactorizationMonoid.normalizedFactors P)).toFinset.finite_toSet.subset ?_)
    intro S hS
    simpa using hS
  have h1 : ∀ f : K[X] × K[X], f.1.Monic → f.1 * f.2 = P → f.1 ∈ (fun S : Multiset K[X] => S.prod) '' {S | S ≤ UniqueFactorizationMonoid.normalizedFactors P} := by
    intro f hm he
    have h0 : f.1 ≠ 0 := hm.ne_zero
    refine ⟨UniqueFactorizationMonoid.normalizedFactors f.1, ?_, ?_⟩
    · exact (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors h0 hP).1 ⟨f.2, he.symm⟩
    · show (UniqueFactorizationMonoid.normalizedFactors f.1).prod = f.1
      rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq h0, hm.normalize_eq_self]
  refine Set.Finite.of_finite_image (f := Prod.fst) (hfin.subset ?_) ?_
  · rintro _ ⟨f, ⟨hm, _, he⟩, rfl⟩
    exact h1 f hm he
  · rintro f ⟨hm, _, he⟩ f' ⟨hm', _, he'⟩ hE
    refine Prod.ext hE (mul_left_cancel₀ hm.ne_zero ?_)
    rw [he]
    have : f.1 = f'.1 := hE
    rw [this, he']

end CountingSumInterchange
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace CountingSumInterchange
variable {N : ℕ}
theorem alt0_eq (y : Fin N → ℂ) : alt 0 y = Matrix.det (Matrix.of fun i j : Fin N => y j ^ ((Fin.rev i : Fin N) : ℕ)) := by
  unfold alt
  congr 1
  ext i j
  simp only [Matrix.of_apply, Pi.zero_apply, zero_add]
  have : ((N : ℤ) - 1 - (i : ℕ)) = (((Fin.rev i : Fin N) : ℕ) : ℤ) := by
    have := i.2
    rw [Fin.val_rev]
    omega
  rw [this, zpow_natCast]

theorem alt0_ne {y : Fin N → ℂ} (hy : Function.Injective y) : alt 0 y ≠ 0 := by
  rw [alt0_eq]
  have e : (Matrix.of fun i j : Fin N => y j ^ ((Fin.rev i : Fin N) : ℕ)) =
      ((Matrix.vandermonde y)ᵀ).submatrix Fin.revPerm id := by
    ext i j
    simp [Matrix.vandermonde_apply]
  rw [e, Matrix.det_permute, Matrix.det_transpose]
  refine mul_ne_zero (by simp) ((Matrix.det_vandermonde_ne_zero_iff).2 hy)

theorem ex_roots (p : ℂ[X]) (hm : p.Monic) (hd : p.natDegree = N) : ∃ y : Fin N → ℂ, ∏ j, (X - C (y j)) = p := by
  have hs : (p.roots.map (fun a => X - C a)).prod = p := by
    have := (IsAlgClosed.splits p).eq_prod_roots_of_monic hm
    exact this.symm
  have hc : Multiset.card p.roots = N := by
    rw [← hd]; exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  obtain ⟨L, hL⟩ := Quot.exists_rep p.roots
  have hL' : (L : Multiset ℂ) = p.roots := hL
  rw [← hL'] at hs hc
  have hlen : L.length = N := by simpa using hc
  subst hlen
  refine ⟨fun j => L[j.1], ?_⟩
  rw [Fin.prod_univ_fun_getElem L fun a => X - C a]
  simpa using hs

theorem inj_of_sep (y : Fin N → ℂ) (hs : (∏ j, (X - C (y j))).Separable) : Function.Injective y := by
  intro a b hab
  by_contra hne
  have hd : (X - C (y a)) * (X - C (y a)) ∣ ∏ j, (X - C (y j)) := by
    have := Finset.prod_dvd_prod_of_subset {a, b} Finset.univ (fun j => X - C (y j)) (Finset.subset_univ _)
    rw [Finset.prod_pair hne, ← hab] at this
    exact this
  exact Polynomial.not_isUnit_X_sub_C _ (hs.squarefree _ hd)

theorem trace_eq_schurAtRoots (hW : WeylCharacterFormulaGeneralLinear) (hN : 0 < N) {l : Fin N → ℤ} {d : ℕ} (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (hl : DefiniteUnitaryGroup.IsHighestWeightRep l ξ)
    (g : GL (Fin N) ℂ) (hs : g.val.charpoly.Separable) : (ξ g).trace = schurAtRoots l g.val.charpoly := by
  have hmon : g.val.charpoly.Monic := Matrix.charpoly_monic _
  have hex : ∃ y : Fin N → ℂ, ∏ j, (X - C (y j)) = g.val.charpoly :=
    ex_roots _ hmon (by simp [Matrix.charpoly_natDegree_eq_dim])
  have hy := Classical.epsilon_spec hex
  set y := Classical.epsilon fun y : Fin N → ℂ => ∏ j, (X - C (y j)) = g.val.charpoly with hydef
  have hinj : Function.Injective y := inj_of_sep y (by rw [hy]; exact hs)
  have h0 : ∀ j, y j ≠ 0 := by
    intro j hj
    have hdet : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    have he : g.val.charpoly.coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero, ← hy, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    exact hdet (by rw [Matrix.det_eq_sign_charpoly_coeff, he, mul_zero])
  let D : GL (Fin N) ℂ := Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal y) (by
    rw [Matrix.det_diagonal]; exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => h0 j))
  have hD : D.val = Matrix.diagonal y := rfl
  have hc : D.val.charpoly = g.val.charpoly := by
    rw [hD, Matrix.charpoly_diagonal, hy]
  have e1 := UnitaryBaseChange.UnitaryGeometricSide.cls_charpoly (fun x => (ξ x).trace) (fun x y => by
    simp only [map_mul]; exact Matrix.trace_mul_comm _ _) g D hs hc.symm
  have e2 := hW N d l ξ hl D y hD
  show (ξ g).trace = alt l y / alt 0 y
  rw [eq_div_iff (alt0_ne hinj), ← e2]
  exact congrArg (· * alt 0 y) e1

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 N}

theorem chi_wt (hW : WeylCharacterFormulaGeneralLinear) (hN : 0 < N) (hE : Emb A) (l : AlgebraicWeight₂ A) (γ : 𝔅ˣ) (hs : (minpoly E γ.val).Separable)
    (hd : (minpoly E γ.val).natDegree = N) : l.χ (minpoly E γ.val) = chi (wt l) (minpoly E γ.val) := by
  unfold AlgebraicWeight₂.χ
  rw [UnitaryBaseChange.UnitaryGeometricSide.chi_eq A hN _ (fun i x y => by simp only [map_mul]; exact Matrix.trace_mul_comm _ _) γ hs hd]
  unfold chi
  let e : A.I → AutomorphicRepresentationsGL.CP E := fun i => ⟨InfinitePlace.mk (A.φ i), IsTotallyComplex.isComplex _⟩
  have he : Function.Bijective e := by
    refine ⟨fun i j h => A.bij.1 (congrArg Subtype.val h), fun w => ?_⟩
    obtain ⟨i, hi⟩ := A.bij.2 w.1
    exact ⟨i, Subtype.ext hi⟩
  have hco : ∀ i, AutomorphicRepresentationsGL.coE (e i) = A.φ i := fun i => (hE i).symm
  refine Fintype.prod_bijective e he _ _ fun i => ?_
  have hc : (A.gl i γ).val.charpoly = (minpoly E γ.val).map (A.φ i) := UnitaryBaseChange.UnitaryGeometricSide.charpoly_psi A hN i _ hd
  have := trace_eq_schurAtRoots hW hN (l.ξ i) (l.hw i) (A.gl i γ) (by rw [hc]; exact hs.map)
  rw [this, hc]
  show _ = schurAtRoots (l.a (AutomorphicRepresentationsGL.coE (e i))) _
  rw [hco]

theorem emb_A0 (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Emb (A0 E n) := fun i => by
  show AutomorphicRepresentationsGL.coE i = (InfinitePlace.mk (AutomorphicRepresentationsGL.coE i)).embedding
  have : InfinitePlace.mk (AutomorphicRepresentationsGL.coE i) = i.1 := by simp [AutomorphicRepresentationsGL.coE]
  rw [this]
  rfl
end CountingSumInterchange
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace CountingSumInterchange

theorem kap_one {K : Type} [NormedField K] [StarRing K] {N : ℕ} (γ : GL (Fin N) K) : kap (1 : K[X]) γ = 1 := by
  unfold kap
  have hE : IsEmpty (Fin (1 : K[X]).natDegree) := by
    rw [natDegree_one]; exact Fin.isEmpty
  rw [if_pos]
  refine ⟨0, ?_, ?_⟩
  · ext i
    exact isEmptyElim i
  · ext _ j
    exact isEmptyElim j

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem adelicKappa_one : (adelicKappa (1 : E[X]) : FiniteAdelicUnitaryGroup₂ E N → ℂ) = 1 := by
  funext γ
  have h1 : ∀ w (h : cP w = w), ((kap (K := InertCompletion w h) ((1 : E[X]).map (toInertCompletion w h)) (cp w γ.1) : ℤ) : ℂ) = 1 := fun w h => by
    rw [Polynomial.map_one]
    exact_mod_cast kap_one (K := InertCompletion w h) _
  exact (finprod_congr fun w => (finprod_congr fun h => h1 w h).trans finprod_one).trans finprod_one

def weightAux (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (c : Quotient (cjA E N)) : ℂ := adelicTorusIndex c.out * fG W τ c.out.1

theorem AO_eq_finsum_mul_wtc (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (O : Set (FiniteAdelicUnitaryGroup₂ E N)) (κ : FiniteAdelicUnitaryGroup₂ E N → ℂ) :
    WeightedCompactClassCount W O κ τ = ∑ᶠ c ∈ {c : Quotient (cjA E N) | c.out ∈ O}, κ c.out * weightAux W τ c := by
  unfold WeightedCompactClassCount weightAux
  simp only [mul_assoc]

theorem AO_one_eq_finsum_wtc (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (O : Set (FiniteAdelicUnitaryGroup₂ E N)) :
    WeightedCompactClassCount W O 1 τ = ∑ᶠ c ∈ {c : Quotient (cjA E N) | c.out ∈ O}, weightAux W τ c := by
  rw [AO_eq_finsum_mul_wtc]
  simp only [Pi.one_apply, one_mul]

theorem hasRationalCharpoly_unique {P P' : E[X]} {γ : FiniteAdelicUnitaryGroup₂ E N} (h : HasRationalCharpoly P γ) (h' : HasRationalCharpoly P' γ) : P = P' := by
  unfold HasRationalCharpoly at h h'
  exact Polynomial.map_injective _ (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).injective (h.symm.trans h')

theorem hasRationalCharpoly_conj {P : E[X]} {γ x : FiniteAdelicUnitaryGroup₂ E N} (g : SimpleTraceFormula.GF E N) (h : HasRationalCharpoly P γ) (e : x.1 = g⁻¹ * γ.1 * g) : HasRationalCharpoly P x := by
  unfold HasRationalCharpoly at *
  rw [e, ← h]
  have := Matrix.charpoly_units_conj (g⁻¹ : SimpleTraceFormula.GF E N) γ.1.val
  rw [← Matrix.coe_units_inv, inv_inv] at this
  rw [Units.val_mul, Units.val_mul]
  exact this

theorem isUnitCircleSeparable_one : IsUnitCircleSeparable 0 (1 : E[X]) := by
  refine ⟨monic_one, natDegree_one, separable_one, fun φ z h => ?_⟩
  simp [IsRoot] at h

theorem unitaryCharpoly_factor {A B : E[X]} (hA : A.Monic) (hB : B.Monic) (h : IsUnitCircleSeparable N (A * B)) : IsUnitCircleSeparable A.natDegree A := by
  refine ⟨hA, rfl, h.2.2.1.of_mul_left, fun φ z hz => h.2.2.2 φ z ?_⟩
  rw [Polynomial.map_mul]
  simp only [IsRoot, eval_mul] at hz ⊢
  rw [hz, zero_mul]

theorem deg_le {A B : E[X]} (hA : A.Monic) (hB : B.Monic) (h : IsUnitCircleSeparable N (A * B)) : A.natDegree ≤ N := by
  rw [← h.2.1, hA.natDegree_mul hB]
  omega

theorem cp_mem_Kw_of_fG_ne_zero {W : UnitaryTraceComparison.Half E} {τ : ProductTestFunction₅ E N} {g : SimpleTraceFormula.GF E N} (h : fG W τ g ≠ 0) : ∀ w, cP w = w → cp w g ∈ Kw w N := by
  by_contra hc
  exact h (by unfold fG; rw [if_neg hc])

theorem fG_ne_zero_of_wtc_ne_zero {W : UnitaryTraceComparison.Half E} {τ : ProductTestFunction₅ E N} {c : Quotient (cjA E N)} (h : weightAux W τ c ≠ 0) : fG W τ c.out.1 ≠ 0 :=
  right_ne_zero_of_mul h

section eul
variable (h0 : LocalInputs₃) (hEu : OrbitalEulerProduct₂) (hU : UnitaryLift.Unr E) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N)
include h0 hEu hU

theorem finite_charpolys_wtc_ne_zero : {p : E[X] | IsUnitCircleSeparable N p ∧ ∃ c : Quotient (cjA E N), HasRationalCharpoly p c.out ∧ weightAux W τ c ≠ 0}.Finite := by
  by_cases hex : ∃ p : E[X], IsUnitCircleSeparable N p
  · obtain ⟨p, hp⟩ := hex
    have := hEu h0 E hU N W τ 0 1 p isUnitCircleSeparable_one hp.1 (by rwa [one_mul])
    refine this.2.2.2.2.subset ?_
    rintro P ⟨e, c, h, w⟩
    exact ⟨e, c.out, h, fG_ne_zero_of_wtc_ne_zero w⟩
  · refine Set.finite_empty.subset ?_
    rintro P ⟨e, _⟩
    exact hex ⟨P, e⟩

theorem finite_classes_wtc_ne_zero {p : E[X]} (hp : IsUnitCircleSeparable N p) : {c : Quotient (cjA E N) | HasRationalCharpoly p c.out ∧ weightAux W τ c ≠ 0}.Finite := by
  have := hEu h0 E hU N W τ 0 1 p isUnitCircleSeparable_one hp.1 (by rwa [one_mul])
  rw [one_mul] at this
  refine this.1.subset ?_
  rintro c ⟨h, w⟩
  exact ⟨h, fG_ne_zero_of_wtc_ne_zero w⟩

theorem supp_fin {p : E[X]} (hp : IsUnitCircleSeparable N p) :
    ({c : Quotient (cjA E N) | c.out ∈ {γ | HasRationalCharpoly p γ}} ∩ Function.support (weightAux W τ)).Finite :=
  (finite_classes_wtc_ne_zero h0 hEu hU W τ hp).subset fun c h => ⟨h.1, h.2⟩
end eul
end CountingSumInterchange
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace TransferEulerRelation

section alg
theorem key1 {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (starRingEnd ℂ) (x - y) * (x * y) = -(x - y) := by
  have h1 : (starRingEnd ℂ) x * x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]; simp
  have h2 : (starRingEnd ℂ) y * y = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hy]; simp
  rw [map_sub]
  linear_combination y * h1 - x * h2

theorem inner1 (x : ℂ) (hx : ‖x‖ = 1) (t : Multiset ℂ) (ht : ∀ y ∈ t, ‖y‖ = 1) :
    (starRingEnd ℂ) (t.map fun y => x - y).prod * (x ^ Multiset.card t * t.prod) =
      (-1) ^ Multiset.card t * (t.map fun y => x - y).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons y t ih =>
    have h1 := ih fun z hz => ht z (Multiset.mem_cons_of_mem hz)
    have h2 := key1 hx (ht y (Multiset.mem_cons_self y t))
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, Multiset.card_cons, pow_succ]
    linear_combination ((starRingEnd ℂ) (Multiset.map (fun y => x - y) t).prod * (x ^ Multiset.card t * t.prod)) * h2 +
      (-(x - y)) * h1

theorem outer1 (s t : Multiset ℂ) (hs : ∀ y ∈ s, ‖y‖ = 1) (ht : ∀ y ∈ t, ‖y‖ = 1) :
    (starRingEnd ℂ) ((s ×ˢ t).map fun ij => ij.1 - ij.2).prod *
        (s.prod ^ Multiset.card t * t.prod ^ Multiset.card s) =
      (-1) ^ (Multiset.card s * Multiset.card t) * ((s ×ˢ t).map fun ij => ij.1 - ij.2).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have h1 := ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    have h2 := inner1 x (hs x (Multiset.mem_cons_self x s)) t ht
    simp only [Multiset.cons_product, Multiset.map_add, Multiset.map_map, Multiset.prod_add, map_mul,
      Multiset.prod_cons, Multiset.card_cons, Function.comp_def, mul_pow, pow_succ, add_mul, one_mul, pow_add]
    linear_combination ((starRingEnd ℂ) (Multiset.map (fun ij : ℂ × ℂ => ij.1 - ij.2) (s ×ˢ t)).prod *
        (s.prod ^ Multiset.card t * t.prod ^ Multiset.card s)) * h2 +
      ((-1) ^ Multiset.card t * (Multiset.map (fun y => x - y) t).prod) * h1
end alg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N a b : ℕ}

theorem emb_ex : Nonempty (E →+* ℂ) := inferInstance

theorem isUnitCircleSeparable_coeff_zero_ne_zero {P : E[X]} (h : IsUnitCircleSeparable N P) : P.coeff 0 ≠ 0 := by
  intro e
  obtain ⟨φ⟩ := emb_ex (E := E)
  have := h.2.2.2 φ 0 (by rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_map, e, map_zero])
  simp at this

theorem isUnitCircleSeparable_mul {A B : E[X]} (hA : IsUnitCircleSeparable a A) (hB : IsUnitCircleSeparable b B) (h : (A * B).Separable) : IsUnitCircleSeparable (a + b) (A * B) := by
  refine ⟨hA.1.mul hB.1, by rw [hA.1.natDegree_mul hB.1, hA.2.1, hB.2.1], h, fun φ z hz => ?_⟩
  rw [Polynomial.map_mul] at hz
  rcases (root_mul.1 hz) with e | e
  · exact hA.2.2.2 φ z e
  · exact hB.2.2.2 φ z e

def dP (n : ℕ) {R : Type} [CommRing R] (P : R[X]) : R := (-1) ^ n * P.coeff 0

theorem star_res {A B : E[X]} (hA : IsUnitCircleSeparable a A) (hB : IsUnitCircleSeparable b B) :
    star (A.resultant B a b) * (dP a A ^ b * dP b B ^ a) = (-1) ^ (a * b) * A.resultant B a b := by
  obtain ⟨φ⟩ := emb_ex (E := E)
  apply φ.injective
  have hs : ∀ x : E, φ (star x) = (starRingEnd ℂ) (φ x) := fun x => IsCMField.complexEmbedding_complexConj E φ x
  set f := A.map φ with hf
  set g := B.map φ with hg
  have mf : f.Monic := hA.1.map φ
  have mg : g.Monic := hB.1.map φ
  have sf : f.Splits := IsAlgClosed.splits f
  have sg : g.Splits := IsAlgClosed.splits g
  have df : f.natDegree = a := by rw [hf, natDegree_map, hA.2.1]
  have dg : g.natDegree = b := by rw [hg, natDegree_map, hB.2.1]
  have ca : Multiset.card f.roots = a := by rw [← sf.natDegree_eq_card_roots, df]
  have cb : Multiset.card g.roots = b := by rw [← sg.natDegree_eq_card_roots, dg]
  have re : φ (A.resultant B a b) = ((f.roots ×ˢ g.roots).map fun ij => ij.1 - ij.2).prod := by
    rw [← resultant_eq_prod_roots_sub f g mf mg sf sg, df, dg, hf, hg, resultant_map_map]
  have pf : φ (dP a A) = f.roots.prod := by
    have := sf.coeff_zero_eq_prod_roots_of_monic mf
    rw [df] at this
    simp only [dP, map_mul, map_pow, map_neg, map_one]
    rw [← coeff_map, ← hf, this, ← mul_assoc, ← mul_pow]
    simp
  have pg : φ (dP b B) = g.roots.prod := by
    have := sg.coeff_zero_eq_prod_roots_of_monic mg
    rw [dg] at this
    simp only [dP, map_mul, map_pow, map_neg, map_one]
    rw [← coeff_map, ← hg, this, ← mul_assoc, ← mul_pow]
    simp
  have := outer1 f.roots g.roots (fun y hy => hA.2.2.2 φ y (isRoot_of_mem_roots hy))
    (fun y hy => hB.2.2.2 φ y (isRoot_of_mem_roots hy))
  rw [ca, cb] at this
  simp only [map_mul, map_pow, map_neg, map_one, hs, re, pf, pg]
  exact this
end TransferEulerRelation
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace CountingSumInterchange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅]

theorem unitaryEllipticCount_aux (h0 : LocalInputs₃) (hW : WeylCharacterFormulaGeneralLinear) (hEu : OrbitalEulerProduct₂) (hOU : UnitaryOrbitalFormula) (hO : OrbitalIntegralCountingForm) (hM : VolumeMultiplicative) (hC : RationalClassesInAdelicClass) (hL : LandherrMatrixAlgebra)
    (A : Arc (E := E) 𝔅 N) (fr : HermitianMatrixFrame A) (hN : 0 < N) (hU : UnitaryLift.Unr E) (hEmb : Emb A) (l : AlgebraicWeight₂ A)
    (μ : Measure (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) (hμ1 : μ.IsHaarMeasure) (hμ2 : μ.IsMulRightInvariant) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) :
    UnitaryEllipticSum A μ l.χ (fun x => fG W τ (fr.e x)) =
      μ.real {g | fr.e g.1 ∈ EverywhereIntegralSet E N} * ∑ a ∈ Finset.range (N + 1), (∏ i, (cS N a (A.p i) : ℂ)) * EndoscopicKappaSum W a (wt l) τ := by
  set V := μ.real {g | fr.e g.1 ∈ EverywhereIntegralSet E N} with hV
  have OU := hOU h0 hO hM hEu E N 𝔅 A fr hN hU μ hμ1 hμ2 W τ
  let R : ConjClasses (UnitarySubgroupOfUnits 𝔅) → Prop := fun q => RE A q.out.1
  let Pq : ConjClasses (UnitarySubgroupOfUnits 𝔅) → E[X] := fun q => minpoly E q.out.1.val
  let rel : ConjClasses (UnitarySubgroupOfUnits 𝔅) → Quotient (cjA E N) → Prop := fun q c =>
    c.out ∈ {γ' : FiniteAdelicUnitaryGroup₂ E N | ∃ g ∈ FiniteAdelicUnitaryGroup₂ E N, γ'.1 = g⁻¹ * fr.e (rat q.out.1) * g}
  let b : E[X] → ℂ := fun p => V * chi (wt l) p * mP N p
  let Fc : E[X] → Set (E[X] × E[X]) := fun P => {p | p.1.Monic ∧ p.2.Monic ∧ p.1 * p.2 = P}
  let g : ℕ → ℂ := fun a => ∏ i, (cS N a (A.p i) : ℂ)
  let r : E[X] → ℂ := fun p => (2 : ℂ)⁻¹ ^ (UniqueFactorizationMonoid.normalizedFactors p).card
  let cnt : E[X] → Quotient (cjA E N) → ℂ := fun p c => r p * ∑ᶠ f ∈ Fc p, g f.1.natDegree * adelicKappa f.1 c.out
  have s1 : UnitaryEllipticSum A μ l.χ (fun x => fG W τ (fr.e x)) =
      ∑ᶠ q, (if R q then b (Pq q) * ∑ᶠ c ∈ {c | rel q c}, weightAux W τ c else 0) := by
    unfold UnitaryEllipticSum
    refine finsum_congr fun q => ?_
    by_cases hr : R q
    · have hr' : RE A q.out.1 := hr
      rw [if_pos hr', if_pos hr, (OU q.out hr').2.2, chi_wt hW hN hEmb l _ hr'.1.1 hr'.1.2, AO_one_eq_finsum_wtc]
      simp only [b, Pq, rel]
      ring
    · have hr' : ¬ RE A q.out.1 := hr
      rw [if_neg hr', if_neg hr]
  have s2 := core R Pq rel (weightAux W τ) (fun p c => HasRationalCharpoly p c.out) (IsUnitCircleSeparable N) b cnt
    (fun q hq => ⟨(OU q.out hq).1, fun c ⟨x, _, e⟩ => by
      obtain ⟨γ', e', hh⟩ := (OU q.out hq).2.1
      rw [← e'] at e
      exact hasRationalCharpoly_conj x hh e⟩)
    (fun p p' c h h' => hasRationalCharpoly_unique h h') (finite_charpolys_wtc_ne_zero h0 hEu hU W τ)
    (fun p hp => finite_classes_wtc_ne_zero h0 hEu hU W τ hp)
    (fun p c e h w => hC h0 hL E N 𝔅 A fr hN hU p c.out e h)
  have ffin : ∀ p, IsUnitCircleSeparable N p → (Fc p).Finite := fun p hp => finite_monic_factorisations hp.1.ne_zero
  have s3 : ∀ p ∈ {p | IsUnitCircleSeparable N p}, b p * ∑ᶠ c ∈ {c : Quotient (cjA E N) | HasRationalCharpoly p c.out}, cnt p c * weightAux W τ c =
      ∑ᶠ f ∈ Fc p, g f.1.natDegree * (V * (cf (wt l) (f.1 * f.2) * WeightedCompactClassCount W {γ | HasRationalCharpoly (f.1 * f.2) γ} (adelicKappa f.1) τ)) := by
    intro p hp
    have := inner_swap {c : Quotient (cjA E N) | HasRationalCharpoly p c.out} (Fc p) (ffin p hp) (weightAux W τ)
      (supp_fin h0 hEu hU W τ hp) (b p) (r p) (fun f => g f.1.natDegree) (fun f c => adelicKappa f.1 c.out)
    simp only [cnt]
    rw [this]
    refine finsum_mem_congr rfl fun f hf => ?_
    have e : f.1 * f.2 = p := hf.2.2
    rw [e, AO_eq_finsum_mul_wtc]
    simp only [b, cf, r]
    congr 1
    have : ∑ᶠ c ∈ {c : Quotient (cjA E N) | HasRationalCharpoly p c.out}, adelicKappa f.1 c.out * weightAux W τ c =
      ∑ᶠ c ∈ {c : Quotient (cjA E N) | c.out ∈ {γ | HasRationalCharpoly p γ}}, adelicKappa f.1 c.out * weightAux W τ c := rfl
    rw [this]
    ring
  have hPfin := finite_charpolys_wtc_ne_zero h0 hEu hU W τ (N := N)
  have s4 := regroup (IsUnitCircleSeparable N) (fun f : E[X] × E[X] => f.1.Monic ∧ f.2.Monic) (fun f => f.1 * f.2) (fun f => f.1.natDegree) Fc
    (fun a => {p | IsUnitCircleSeparable a p.1 ∧ p.2.Monic ∧ IsUnitCircleSeparable N (p.1 * p.2)}) N g
    (fun f => cf (wt l) (f.1 * f.2) * WeightedCompactClassCount W {γ | HasRationalCharpoly (f.1 * f.2) γ} (adelicKappa f.1) τ) V
    (fun p f => by simp only [Fc, Set.mem_ofPred_eq]; tauto) ffin hPfin.toFinset
    (fun f hm he hne => by
      have hne' := right_ne_zero_of_mul hne
      rw [AO_eq_finsum_mul_wtc] at hne'
      obtain ⟨c, hc, w⟩ := exists_of_finsum_ne hne'
      exact hPfin.mem_toFinset.2 ⟨he, c, hc, right_ne_zero_of_mul w⟩)
    (fun p hp => (hPfin.mem_toFinset.1 hp).1)
    (fun f a => ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, ⟨h1.1, h2⟩, h1.2.1⟩, fun ⟨h1, h2, h3⟩ => ⟨h3 ▸ unitaryCharpoly_factor h2.1 h2.2 h1, h2.2, h1⟩⟩)
    (fun f hm he => deg_le hm.1 hm.2 he)
  rw [s1, s2, finsum_mem_congr rfl s3, s4]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  unfold EndoscopicKappaSum
  refine finsum_mem_congr rfl fun f hf => ?_
  have := (hEu h0 E hU N W τ a f.1 f.2 hf.1 hf.2.1 hf.2.2).2.1
  rw [this, mul_assoc]
end CountingSumInterchange
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace CountingSumInterchange
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem euler_one (h0 : LocalInputs₃) (hEu : OrbitalEulerProduct₂) (hU : UnitaryLift.Unr E) {N : ℕ} (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) {p : E[X]} (hp : IsUnitCircleSeparable N p) :
    WeightedCompactClassCount W {γ | HasRationalCharpoly p γ} 1 τ = StableOrbitalProduct N p * ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w p) (τ.f w) := by
  have := hEu h0 E hU N W τ 0 1 p isUnitCircleSeparable_one hp.1 (by rwa [one_mul])
  rw [one_mul] at this
  obtain ⟨-, e2, -, e4, -⟩ := this
  rw [adelicKappa_one] at e2
  rw [e2]
  congr 1
  unfold KappaOrbitalProduct StableOrbitalProduct
  refine finprod_congr fun w => finprod_congr fun h => ?_
  have := (e4 w h).1
  rw [Polynomial.map_one, this]

theorem twistedEllipticCount_aux (h0 : LocalInputs₃) (hW : WeylCharacterFormulaGeneralLinear) (hEu : OrbitalEulerProduct₂) (hOH : TwistedOrbitalFormula) (hO : OrbitalIntegralCountingForm) (hM : VolumeMultiplicative) (hC : TwistedClassesInAdelicClass)
    (n : ℕ) (hB : Big E (n + 1)) (l : AlgebraicWeight₂ (A0 E n)) (μ : Measure (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (hμ1 : μ.IsHaarMeasure)
    (hμ2 : μ.IsMulRightInvariant) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E (n + 1)) :
    TwistedEllipticSum (A0 E n) μ l.χ (fun x => fH W τ (e0 E _ x)) =
      μ.real {x | e0 E _ x ∈ EverywhereIntegralSet E (n + 1)} * 2 ^ ((n + 1) * Fintype.card (AutomorphicRepresentationsGL.CP E)) * St W (wt l) τ := by
  set V := μ.real {x | e0 E _ x ∈ EverywhereIntegralSet E (n + 1)} with hV
  have hU : UnitaryLift.Unr E := hB.1
  have OH := hOH h0 hO hM hEu E n hB μ hμ1 hμ2 W τ
  let Q := Quotient (twS (StandardMatrixAlgebra E (n + 1)))
  let R : Q → Prop := fun q => RE (A0 E n) (twistedNorm₂ q.out)
  let Pq : Q → E[X] := fun q => minpoly E (twistedNorm₂ q.out).val
  let rel : Q → Quotient (cjA E (n + 1)) → Prop := fun q c => c.out ∈ {γ' | RH (gA q.out) γ'}
  let b : E[X] → ℂ := fun p => V * chi (wt l) p * mP (n + 1) p
  let K : ℂ := 2 ^ ((n + 1) * Fintype.card (AutomorphicRepresentationsGL.CP E))
  let r : E[X] → ℂ := fun p => (2 : ℂ)⁻¹ ^ (UniqueFactorizationMonoid.normalizedFactors p).card
  let cnt : E[X] → Quotient (cjA E (n + 1)) → ℂ := fun p c => r p * K
  have s1 : TwistedEllipticSum (A0 E n) μ l.χ (fun x => fH W τ (e0 E _ x)) =
      ∑ᶠ q, (if R q then b (Pq q) * ∑ᶠ c ∈ {c | rel q c}, weightAux W τ c else 0) := by
    unfold TwistedEllipticSum
    refine finsum_congr fun q => ?_
    by_cases hr : R q
    · have hr' : RE (A0 E n) (twistedNorm₂ q.out) := hr
      rw [if_pos hr', if_pos hr, (OH q.out hr').2.2, chi_wt hW (Nat.succ_pos n) (emb_A0 E n) l _ hr'.1.1 hr'.1.2, AO_one_eq_finsum_wtc]
      simp only [b, Pq, rel]
      ring
    · have hr' : ¬ RE (A0 E n) (twistedNorm₂ q.out) := hr
      rw [if_neg hr', if_neg hr]
  have s2 := core R Pq rel (weightAux W τ) (fun p c => HasRationalCharpoly p c.out) (IsUnitCircleSeparable (n + 1)) b cnt
    (fun q hq => ⟨(OH q.out hq).1, fun c hc => (OH q.out hq).2.1 _ hc⟩)
    (fun p p' c h h' => hasRationalCharpoly_unique h h') (finite_charpolys_wtc_ne_zero h0 hEu hU W τ)
    (fun p hp => finite_classes_wtc_ne_zero h0 hEu hU W τ hp)
    (fun p c e h w => hC h0 E n hB p c.out e h (cp_mem_Kw_of_fG_ne_zero (fG_ne_zero_of_wtc_ne_zero w)))
  have hPfin := finite_charpolys_wtc_ne_zero h0 hEu hU W τ (N := n + 1)
  have s3 : ∀ p ∈ {p | IsUnitCircleSeparable (n + 1) p}, b p * ∑ᶠ c ∈ {c : Quotient (cjA E (n + 1)) | HasRationalCharpoly p c.out}, cnt p c * weightAux W τ c =
      (V * K) * (cf (wt l) p * StableOrbitalProduct (n + 1) p * ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w p) (τ.f w)) := by
    intro p hp
    have e := euler_one h0 hEu hU W τ hp
    rw [AO_one_eq_finsum_wtc] at e
    simp only [cnt]
    rw [mul_fs {c : Quotient (cjA E (n + 1)) | HasRationalCharpoly p c.out} (weightAux W τ) (r p * K) (supp_fin h0 hEu hU W τ hp)]
    have e' : ∑ᶠ c ∈ {c : Quotient (cjA E (n + 1)) | HasRationalCharpoly p c.out}, weightAux W τ c =
      StableOrbitalProduct (n + 1) p * ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w p) (τ.f w) := e
    rw [e']
    simp only [b, cf, r]
    ring
  rw [s1, s2, finsum_mem_congr rfl s3, mul_fs]
  · rfl
  · refine hPfin.subset ?_
    rintro p ⟨hp, hne⟩
    have h1 : StableOrbitalProduct (n + 1) p * ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w p) (τ.f w) ≠ 0 := fun h => hne (by
      show cf (wt l) p * StableOrbitalProduct (n + 1) p * _ = 0
      rw [mul_assoc, h, mul_zero])
    rw [← euler_one h0 hEu hU W τ hp, AO_one_eq_finsum_wtc] at h1
    obtain ⟨c, hc, w⟩ := exists_of_finsum_ne h1
    exact ⟨hp, c, hc, w⟩
end CountingSumInterchange
end UnitaryTraceFormula
end
end
section
namespace UnitaryTraceFormula
theorem cntu_holds : UnitaryCountOfInputs := fun h0 hW hEu hOU hO hM hC hL E _ _ _ N 𝔅 _ _ _ _ _ A q hN hU hEmb l μ hμ1 hμ2 W τ =>
  CountingSumInterchange.unitaryEllipticCount_aux h0 hW hEu hOU hO hM hC hL A q hN hU hEmb l μ hμ1 hμ2 W τ
theorem twistedCountReduction_holds : TwistedCountReduction := fun h0 hW hEu hOH hO hM hC E _ _ _ n hB l μ hμ1 hμ2 W τ =>
  CountingSumInterchange.twistedEllipticCount_aux h0 hW hEu hOH hO hM hC n hB l μ hμ1 hμ2 W τ
end UnitaryTraceFormula
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace TransferEulerRelation

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

def uE (w : Pl E) : Eˣ →* (Fv E w)ˣ := Units.map (algebraMap E (Fv E w)).toMonoidHom
def rho (t : ℝ) : ℝ := t ^ (-(1 / 2) : ℝ)
theorem rho_one : rho 1 = 1 := by simp [rho]
theorem rho_pos {t : ℝ} (h : 0 < t) : 0 < rho t := Real.rpow_pos_of_pos h _
theorem rho_sq {t : ℝ} (h : 0 < t) : rho t ^ 2 = t⁻¹ := by
  rw [rho, ← Real.rpow_natCast, ← Real.rpow_mul h.le]
  norm_num
  exact Real.rpow_neg_one t

instance : IsEmpty (AutomorphicRepresentationsGL.RP E) := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)) w.2⟩

theorem evU_unitEmbedding (w : Pl E) (x : Eˣ) : RankinSelbergTheory.EisensteinWhittakerGL2.evU w (IsDedekindDomain.FiniteAdeleRing.unitEmbedding (𝓞 E) E x) = uE w x := Units.ext rfl

def iI : (AutomorphicRepresentationsGL.CP E → ℂˣ) →* AutomorphicRepresentationsGL.IdeleGroup₃ E := (MonoidHom.inl _ _).comp (MonoidHom.inr _ _)

theorem mu_prod {μ : AutomorphicRepresentationsGL.Hecke E} (hμ : IsSplittingCharacter μ) (x : Eˣ) :
    (Function.mulSupport fun w => (μ.loc w (uE w x) : ℂ)).Finite ∧
      (∏ᶠ w, (μ.loc w (uE w x) : ℂ)) * ∏ i, ((‖AutomorphicRepresentationsGL.coE i x.val‖ : ℂ) / AutomorphicRepresentationsGL.coE i x.val) = 1 := by
  have h := RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.finChar1 μ (IsDedekindDomain.FiniteAdeleRing.unitEmbedding (𝓞 E) E x)
  simp only [evU_unitEmbedding] at h
  refine ⟨h.1, ?_⟩
  rw [← h.2]
  let z : AutomorphicRepresentationsGL.CP E → ℂˣ := fun i => Units.map (AutomorphicRepresentationsGL.coE i).toMonoidHom x
  have e1 : AutomorphicRepresentationsGL.principalIdele₂ E x = iI z * (1, IsDedekindDomain.FiniteAdeleRing.unitEmbedding (𝓞 E) E x) := by
    refine Prod.ext (Prod.ext (Subsingleton.elim _ _) ?_) ?_
    · funext i; simp [iI, AutomorphicRepresentationsGL.principalIdele₂, z]
    · simp [iI, AutomorphicRepresentationsGL.principalIdele₂]
  have e2 : (μ.χ (iI z) : ℂ) = ∏ i, ((‖AutomorphicRepresentationsGL.coE i x.val‖ : ℂ) / AutomorphicRepresentationsGL.coE i x.val) := by
    conv_lhs => rw [← Finset.univ_prod_mulSingle z, map_prod, map_prod]
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact hμ.inf i (z i)
  have t := μ.triv x
  rw [e1, map_mul] at t
  have := congrArg (fun u : ℂˣ => (u : ℂ)) t
  simp only [Units.val_mul, Units.val_one, e2] at this
  rw [mul_comm]; exact this

theorem nrm_prod (x : Eˣ) : (Function.mulSupport fun w => ‖(uE w x).val‖).Finite ∧
    (∏ᶠ w, ‖(uE w x).val‖) * ∏ i, ‖AutomorphicRepresentationsGL.coE i x.val‖ ^ 2 = 1 := by
  refine ⟨AutomorphicRepresentationsGL.finite_mulSupport_norm_ev (IsDedekindDomain.FiniteAdeleRing.unitEmbedding (𝓞 E) E x), ?_⟩
  have := AutomorphicRepresentationsGL.ideleNorm_principal_eq_one x
  rw [AutomorphicRepresentationsGL.abI] at this
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at this
  rw [mul_comm]; exact this

theorem split {M : Type} [CommMonoid M] (W : UnitaryTraceComparison.Half E) (f : Pl E → M) (hf : (Function.mulSupport f).Finite) :
    ∏ᶠ w, f w = (∏ᶠ w ∈ {w : Pl E | cP w = w}, f w) * ∏ᶠ w ∈ W.W, (f w * f (cP w)) := by
  have inj : Function.Injective (cP : Pl E → Pl E) := fun x y h => by
    rw [← AutomorphyLiftingStatement.cPl_cPl x, ← AutomorphyLiftingStatement.cPl_cPl y]; exact congrArg _ h
  have hc : (Function.mulSupport (fun w => f (cP w))).Finite := by
    have : (Function.mulSupport (fun w => f (cP w))) ⊆ cP ⁻¹' (Function.mulSupport f) := fun w h => h
    exact (hf.preimage inj.injOn).subset this
  have hu : (Set.univ : Set (Pl E)) = {w : Pl E | cP w = w} ∪ (W.W ∪ cP '' W.W) := by
    ext w
    simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, true_iff]
    by_cases h : cP w = w
    · exact Or.inl h
    · rcases (W.spec w).1 h with h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨_, h1, AutomorphyLiftingStatement.cPl_cPl w⟩)
  have d1 : Disjoint W.W (cP '' W.W) := Set.disjoint_left.2 fun w h ⟨u, hu, e⟩ => W.disj u hu (by rw [show AutomorphyLiftingStatement.conjPlace E u = w from e]; exact h)
  have d2 : Disjoint {w : Pl E | cP w = w} (W.W ∪ cP '' W.W) := by
    refine Set.disjoint_left.2 fun w h h' => ?_
    have hs := (W.spec w).2
    rcases h' with h' | ⟨u, hu, e⟩
    · exact hs (Or.inl h') h
    · exact hs (Or.inr (by rw [← e, AutomorphyLiftingStatement.cPl_cPl]; exact hu)) h
  rw [← finprod_mem_univ, hu, finprod_mem_union' d2 (hf.subset Set.inter_subset_right) (hf.subset Set.inter_subset_right),
    finprod_mem_union' d1 (hf.subset Set.inter_subset_right) (hf.subset Set.inter_subset_right),
    finprod_mem_image inj.injOn, finprod_mem_mul_distrib' (hf.subset Set.inter_subset_right) (hc.subset Set.inter_subset_right)]
end TransferEulerRelation
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace TransferEulerRelation

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

def sU : Eˣ →* Eˣ := Units.map (starRingEnd E).toMonoidHom

theorem map_cL_uE_sU (w : Pl E) (x : Eˣ) : Units.map (UnitaryLift.cL (rfl : cP w = cP w)).toMonoidHom (uE w (sU x)) = uE (cP w) x :=
  Units.ext (by
    show UnitaryLift.cL (rfl : cP w = cP w) (algebraMap E (Fv E w) (star x.val)) = algebraMap E _ x.val
    rw [show UnitaryLift.cL (rfl : cP w = cP w) (algebraMap E (Fv E w) (star x.val)) = _ from DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star _ rfl _, star_star])

theorem loc_spl {μ : AutomorphicRepresentationsGL.Hecke E} (hμ : IsSplittingCharacter μ) {w : Pl E} (h : cP w ≠ w) (x : Eˣ) :
    μ.loc (cP w) (uE (cP w) x) = (μ.loc w (uE w (sU x)))⁻¹ := by
  rw [← map_cL_uE_sU]; exact hμ.spl w h _

theorem norm_uE_conj_place (w : Pl E) (x : Eˣ) : ‖(uE (cP w) x).val‖ = ‖(uE w (sU x)).val‖ := by
  rw [← map_cL_uE_sU]; exact UnitaryLift.norm_cL rfl _

theorem npos (w : Pl E) (x : Eˣ) : 0 < ‖(uE w x).val‖ := norm_pos_iff.2 (Units.ne_zero _)

theorem nrm_s (w : Pl E) {s : Eˣ} (hs : s * s = 1) : ‖(uE w s).val‖ = 1 := by
  have h : ‖(uE w s).val‖ * ‖(uE w s).val‖ = 1 := by
    rw [← norm_mul, ← Units.val_mul, ← map_mul, hs]; simp
  nlinarith [npos w s]

theorem finprod_mem_sq {S : Set (Pl E)} {f : Pl E → ℝ} (hf : (Function.mulSupport f).Finite) :
    (∏ᶠ i ∈ S, f i) ^ 2 = ∏ᶠ i ∈ S, f i ^ 2 := by
  rw [sq, ← finprod_mem_mul_distrib' (hf.subset Set.inter_subset_right) (hf.subset Set.inter_subset_right)]
  exact finprod_mem_congr rfl fun _ _ => (sq _).symm

theorem star_id {μ : AutomorphicRepresentationsGL.Hecke E} (hμ : IsSplittingCharacter μ) (W : UnitaryTraceComparison.Half E) (R D s : Eˣ) (hs : s * s = 1) (hRD : sU R * D = s * R) :
    ∏ᶠ w ∈ {w : Pl E | cP w = w}, ((μ.loc w (uE w R) : ℂ) * ((rho ‖(uE w R).val‖ : ℝ) : ℂ)) =
      (∏ᶠ w ∈ W.W, (μ.loc w (uE w s) : ℂ)) * (∏ i, AutomorphicRepresentationsGL.coE i R.val) *
        ∏ᶠ w ∈ W.W, ((μ.loc w (uE w D) : ℂ)⁻¹ * ((rho ‖(uE w D).val‖ : ℝ) : ℂ) * ((‖(uE w R).val‖ : ℝ) : ℂ)) := by
  set I : Set (Pl E) := {w : Pl E | cP w = w} with hI
  set m : Pl E → ℂ := fun w => (μ.loc w (uE w R) : ℂ) with hm
  set n : Pl E → ℝ := fun w => ‖(uE w R).val‖ with hn
  set mD : Pl E → ℂ := fun w => (μ.loc w (uE w D) : ℂ) with hmD
  set mS : Pl E → ℂ := fun w => (μ.loc w (uE w s) : ℂ) with hmS
  set d : Pl E → ℝ := fun w => ‖(uE w D).val‖ with hd
  have finm := (mu_prod hμ R).1
  have finD := (mu_prod hμ D).1
  have finS := (mu_prod hμ s).1
  have finn := (nrm_prod R).1
  have find := (nrm_prod D).1
  have sub' : ∀ {f : Pl E → ℂ} (S : Set (Pl E)), (Function.mulSupport f).Finite → (S ∩ Function.mulSupport f).Finite :=
    fun S h => h.subset Set.inter_subset_right
  have subR : ∀ {f : Pl E → ℝ} (S : Set (Pl E)), (Function.mulSupport f).Finite → (S ∩ Function.mulSupport f).Finite :=
    fun S h => h.subset Set.inter_subset_right
  have fin_rn : (Function.mulSupport fun w => rho (n w)).Finite :=
    finn.subset (Function.mulSupport_comp_subset rho_one n)
  have fin_rd : (Function.mulSupport fun w => rho (d w)).Finite :=
    find.subset (Function.mulSupport_comp_subset rho_one d)
  have fin_q : (Function.mulSupport fun w => n w * rho (d w)).Finite :=
    (finn.union fin_rd).subset (Function.mulSupport_mul _ _)
  have fin_iD : (Function.mulSupport fun w => (mD w)⁻¹).Finite :=
    finD.subset (Function.mulSupport_comp_subset (g := fun z : ℂ => z⁻¹) inv_one mD)
  have pw : ∀ w ∈ W.W, m w * m (cP w) = mD w * mS w := fun w hw => by
    have hne : cP w ≠ w := fun e => ((W.spec w).2 (Or.inl hw)) e
    have e1 : μ.loc w (uE w (sU R)) * μ.loc w (uE w D) = μ.loc w (uE w s) * μ.loc w (uE w R) := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hRD]
    have e2 : μ.loc w (uE w s) * μ.loc w (uE w s) = 1 := by rw [← map_mul, ← map_mul, hs]; simp
    have : μ.loc w (uE w R) * μ.loc (cP w) (uE (cP w) R) = μ.loc w (uE w D) * μ.loc w (uE w s) := by
      rw [loc_spl hμ hne]
      generalize μ.loc w (uE w (sU R)) = p at *
      generalize μ.loc w (uE w D) = q at *
      generalize μ.loc w (uE w s) = t at *
      generalize μ.loc w (uE w R) = r at *
      have : r = t * p * q := by
        calc r = (t * t) * r := by rw [e2, one_mul]
          _ = t * (t * r) := by rw [mul_assoc]
          _ = t * (p * q) := by rw [e1]
          _ = t * p * q := by rw [mul_assoc]
      rw [this, mul_right_comm, mul_inv_cancel_right, mul_comm]
    have := congrArg (fun u : ℂˣ => (u : ℂ)) this
    simpa using this
  have nw : ∀ w ∈ W.W, n w * n (cP w) = (n w * rho (d w)) ^ 2 := fun w hw => by
    have e1 : ‖(uE w (sU R)).val‖ * d w = n w := by
      have : (uE w (sU R)) * uE w D = uE w s * uE w R := by rw [← map_mul, ← map_mul, hRD]
      have := congrArg (fun u : (Fv E w)ˣ => ‖u.val‖) this
      simpa only [Units.val_mul, norm_mul, nrm_s w hs, one_mul] using this
    have dp : 0 < d w := npos w D
    show n w * ‖(uE (cP w) R).val‖ = _
    rw [norm_uE_conj_place, mul_pow, rho_sq dp, ← e1]
    field_simp
  have A1 := (mu_prod hμ R).2
  rw [split W _ finm, finprod_mem_congr rfl pw, finprod_mem_mul_distrib' (sub' _ finD) (sub' _ finS)] at A1
  have A2 := (nrm_prod R).2
  rw [split W _ finn, finprod_mem_congr rfl nw, ← finprod_mem_sq fin_q] at A2
  set Im := ∏ᶠ w ∈ I, m w with hIm
  set In := ∏ᶠ w ∈ I, n w with hIn
  set Pin := ∏ᶠ w ∈ I, rho (n w) with hPin
  set Q := ∏ᶠ w ∈ W.W, n w * rho (d w) with hQ
  set Md := ∏ᶠ w ∈ W.W, mD w with hMd
  set Ms := ∏ᶠ w ∈ W.W, mS w with hMs
  set Mdi := ∏ᶠ w ∈ W.W, (mD w)⁻¹ with hMdi
  set Y := ∏ i, ((‖AutomorphicRepresentationsGL.coE i R.val‖ : ℂ) / AutomorphicRepresentationsGL.coE i R.val) with hY
  set Zc := ∏ i, AutomorphicRepresentationsGL.coE i R.val with hZc
  set Z := ∏ i, ‖AutomorphicRepresentationsGL.coE i R.val‖ with hZ
  have B1 : In * Pin ^ 2 = 1 := by
    have fin_sq : (Function.mulSupport fun w => rho (n w) ^ 2).Finite :=
      fin_rn.subset (Function.mulSupport_comp_subset (g := fun z : ℝ => z ^ 2) (one_pow 2) _)
    rw [hIn, hPin, finprod_mem_sq fin_rn, ← finprod_mem_mul_distrib' (f := n) (g := fun w => rho (n w) ^ 2) (subR _ finn) (subR _ fin_sq)]
    refine (finprod_mem_congr rfl fun w _ => ?_).trans (finprod_mem_one _)
    rw [rho_sq (npos w R)]; exact mul_inv_cancel₀ (npos w R).ne'
  have pPin : 0 < Pin := finprod_mem_induction (fun x : ℝ => 0 < x) one_pos (fun _ _ => mul_pos) fun w _ => rho_pos (npos w R)
  have pQ : 0 < Q := finprod_mem_induction (fun x : ℝ => 0 < x) one_pos (fun _ _ => mul_pos) fun w _ =>
    mul_pos (npos w R) (rho_pos (npos w D))
  have pZ : 0 < Z := Finset.prod_pos fun i _ => norm_pos_iff.2 ((_root_.map_ne_zero _).2 R.ne_zero)
  have B2 : Pin = Q * Z := by
    have e : Pin ^ 2 = (Q * Z) ^ 2 := by
      have h2 : (∏ i, ‖AutomorphicRepresentationsGL.coE i R.val‖ ^ 2) = Z ^ 2 := Finset.prod_pow _ _ _
      rw [h2] at A2
      have hIn0 : In ≠ 0 := fun h => by simp [h] at B1
      apply mul_left_cancel₀ hIn0
      rw [B1, mul_pow, ← mul_assoc]; exact A2.symm
    exact (pow_left_inj₀ pPin.le (mul_pos pQ pZ).le two_ne_zero).1 e
  have h1 : Md * Mdi = 1 := by
    rw [hMd, hMdi, ← finprod_mem_mul_distrib' (sub' _ finD) (sub' _ fin_iD)]
    refine (finprod_mem_congr rfl fun w _ => ?_).trans (finprod_mem_one _)
    exact mul_inv_cancel₀ (Units.ne_zero _)
  have h2 : Ms * Ms = 1 := by
    rw [hMs, ← finprod_mem_mul_distrib' (sub' _ finS) (sub' _ finS)]
    refine (finprod_mem_congr rfl fun w _ => ?_).trans (finprod_mem_one _)
    have : μ.loc w (uE w s) * μ.loc w (uE w s) = 1 := by rw [← map_mul, ← map_mul, hs]; simp
    simpa using congrArg (fun u : ℂˣ => (u : ℂ)) this
  have hYZ : Y * Zc = (Z : ℂ) := by
    rw [hY, hZc, hZ, ← Finset.prod_mul_distrib]
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    exact div_mul_cancel₀ _ ((_root_.map_ne_zero _).2 R.ne_zero)
  have cast1 : ∏ᶠ w ∈ I, ((rho (n w) : ℝ) : ℂ) = (Pin : ℂ) :=
    (MonoidHom.map_finprod_mem' (f := fun w => rho (n w)) Complex.ofRealHom.toMonoidHom (subR _ fin_rn)).symm
  have cast2 : ∏ᶠ w ∈ W.W, ((n w * rho (d w) : ℝ) : ℂ) = (Q : ℂ) :=
    (MonoidHom.map_finprod_mem' (f := fun w => n w * rho (d w)) Complex.ofRealHom.toMonoidHom (subR _ fin_q)).symm
  have A1' : Im * (Md * Ms) * Y = 1 := A1
  have fin_c1 : (Function.mulSupport fun w => ((rho (n w) : ℝ) : ℂ)).Finite :=
    fin_rn.subset (Function.mulSupport_comp_subset (g := fun z : ℝ => (z : ℂ)) Complex.ofReal_one _)
  have fin_c2 : (Function.mulSupport fun w => ((n w * rho (d w) : ℝ) : ℂ)).Finite :=
    fin_q.subset (Function.mulSupport_comp_subset (g := fun z : ℝ => (z : ℂ)) Complex.ofReal_one _)
  have L : ∏ᶠ w ∈ I, (m w * ((rho (n w) : ℝ) : ℂ)) = Im * (Pin : ℂ) := by
    rw [finprod_mem_mul_distrib' (sub' _ finm) (sub' _ fin_c1), cast1]
  have Rr : ∏ᶠ w ∈ W.W, ((mD w)⁻¹ * ((rho (d w) : ℝ) : ℂ) * ((n w : ℝ) : ℂ)) = Mdi * (Q : ℂ) := by
    rw [← cast2, ← finprod_mem_mul_distrib' (sub' _ fin_iD) (sub' _ fin_c2)]
    refine finprod_mem_congr rfl fun w _ => ?_
    push_cast; ring
  have e : Im * Y = Ms * Mdi := by
    linear_combination (Mdi * Ms) * A1' - Im * Y * Ms * Ms * h1 - Im * Y * h2
  refine L.trans (Eq.trans ?_ (congrArg _ Rr).symm)
  rw [B2]; push_cast; rw [← hYZ]
  linear_combination ((Q : ℂ) * Zc) * e
end TransferEulerRelation
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace TransferEulerRelation

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N a b : ℕ}

theorem finsum_mem_const_mul {α : Type*} (s : Set α) (g : α → ℂ) (c : ℂ) : ∑ᶠ i ∈ s, c * g i = c * ∑ᶠ i ∈ s, g i := by
  simp only [← smul_eq_mul, smul_finsum]

theorem splitOrbitalIntegral_congr {w : Pl E} {P : (Fv E w)[X]} {f g : GLv (Fin N) w → ℂ} (h : ∀ x, x.val.charpoly = P → f x = g x) :
    SplitOrbitalIntegral P f = SplitOrbitalIntegral P g :=
  finsum_mem_congr rfl fun c hc => by rw [h _ hc]

theorem splitOrbitalIntegral_const_mul {w : Pl E} (P : (Fv E w)[X]) (f : GLv (Fin N) w → ℂ) (c : ℂ) : SplitOrbitalIntegral P (fun x => c * f x) = c * SplitOrbitalIntegral P f := by
  unfold SplitOrbitalIntegral
  rw [← finsum_mem_const_mul]
  exact finsum_mem_congr rfl fun _ _ => by ring

theorem rho_mul {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : rho (s * t) = rho s * rho t := Real.mul_rpow hs ht

theorem rho_pow {p : ℝ} (hp : 0 < p) (n : ℕ) : rho (p ^ n) = p ^ (-(n : ℝ) / 2) := by
  rw [rho, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  congr 1; ring

theorem det_eq_of_charpoly_eq₂ {w : Pl E} {n : ℕ} {P : E[X]} (x : GLv (Fin n) w) (h : x.val.charpoly = Pw w P) :
    x.val.det = algebraMap E (Fv E w) (dP n P) := by
  rw [Matrix.det_eq_sign_charpoly_coeff, h, dP]
  simp [coeff_map]

def cT (μ : AutomorphicRepresentationsGL.Hecke E) (w : Pl E) (D : Eˣ) : ℂ := (μ.loc w (uE w D) : ℂ)⁻¹ * ((rho ‖(uE w D).val‖ : ℝ) : ℂ)

theorem leviTransfer_eq_mul_flat (μ : AutomorphicRepresentationsGL.Hecke E) {w : Pl E} {A B : E[X]} {D : Eˣ} (hD : D.val = dP a A ^ b * dP b B ^ a)
    (f : GLv (Fin (a + b)) w → ℂ) (x : GLv (Fin a) w) (y : GLv (Fin b) w) (hx : x.val.charpoly = Pw w A)
    (hy : y.val.charpoly = Pw w B) : leviTransfer μ f x y = cT μ w D * flat f x y := by
  have ex := det_eq_of_charpoly_eq₂ x hx
  have ey := det_eq_of_charpoly_eq₂ y hy
  have eu : Matrix.GeneralLinearGroup.det x ^ b * Matrix.GeneralLinearGroup.det y ^ a = uE w D := by
    refine Units.ext ?_
    show (Matrix.GeneralLinearGroup.det x).val ^ b * (Matrix.GeneralLinearGroup.det y).val ^ a = algebraMap E (Fv E w) D.val
    rw [hD, map_mul, map_pow, map_pow]
    exact congrArg₂ _ (congrArg (· ^ b) ex) (congrArg (· ^ a) ey)
  have px : 0 < ‖x.val.det‖ := norm_pos_iff.2 (fun h0 => by
    have := (Matrix.GeneralLinearGroup.det x).ne_zero
    exact this h0)
  have py : 0 < ‖y.val.det‖ := norm_pos_iff.2 (fun h0 => by
    have := (Matrix.GeneralLinearGroup.det y).ne_zero
    exact this h0)
  have en : ‖(uE w D).val‖ = ‖x.val.det‖ ^ b * ‖y.val.det‖ ^ a := by
    rw [← eu]
    show ‖(Matrix.GeneralLinearGroup.det x).val ^ b * (Matrix.GeneralLinearGroup.det y).val ^ a‖ = _
    rw [norm_mul, norm_pow, norm_pow]; rfl
  unfold leviTransfer cT
  rw [eu, en, rho_mul (pow_nonneg px.le _) (pow_nonneg py.le _), rho_pow px, rho_pow py]
  simp

theorem splitOrbitalIntegral_leviTransfer (μ : AutomorphicRepresentationsGL.Hecke E) {w : Pl E} {A B : E[X]} {D : Eˣ} (hD : D.val = dP a A ^ b * dP b B ^ a)
    (f : GLv (Fin (a + b)) w → ℂ) :
    SplitOrbitalIntegral (Pw w A) (fun x => SplitOrbitalIntegral (Pw w B) fun y => leviTransfer μ f x y) =
      cT μ w D * SplitOrbitalIntegral (Pw w A) fun x => SplitOrbitalIntegral (Pw w B) fun y => flat f x y := by
  rw [← splitOrbitalIntegral_const_mul]
  refine splitOrbitalIntegral_congr fun x hx => ?_
  rw [← splitOrbitalIntegral_const_mul]
  exact splitOrbitalIntegral_congr fun y hy => leviTransfer_eq_mul_flat μ hD f x y hx hy

theorem sep_w {A B : E[X]} (w : Pl E) (h : (A * B).Separable) : (Pw w A * Pw w B).Separable := by
  have := h.map (f := algebraMap E (Fv E w))
  rwa [Polynomial.map_mul] at this

theorem loc_rel (μ : AutomorphicRepresentationsGL.Hecke E) (hO : LocalOrbitalIntegralBasics) (hDs : ParabolicDescent₂) {w : Pl E} {A B : E[X]} {R D : Eˣ} (hA : IsUnitCircleSeparable a A) (hB : IsUnitCircleSeparable b B)
    (hs : (A * B).Separable) (hR : R.val = A.resultant B a b) (hD : D.val = dP a A ^ b * dP b B ^ a)
    (f : GLv (Fin (a + b)) w → ℂ) (hf : IsCompactConjugationInvariant f) :
    SplitOrbitalIntegral (Pw w A) (fun x => SplitOrbitalIntegral (Pw w B) fun y => leviTransfer μ f x y) =
      cT μ w D * ((‖(uE w R).val‖ : ℝ) : ℂ) * SplitOrbitalIntegral (Pw w (A * B)) f := by
  have h0 : (Pw w A * Pw w B).coeff 0 ≠ 0 := by
    have := isUnitCircleSeparable_coeff_zero_ne_zero (isUnitCircleSeparable_mul hA hB hs)
    rw [← Polynomial.map_mul, coeff_map]
    exact (_root_.map_ne_zero _).2 this
  have e := hDs hO E w a b (Pw w A) (Pw w B) f (hA.1.map _) (hB.1.map _) (by rw [natDegree_map, hA.2.1])
    (by rw [natDegree_map, hB.2.1]) (sep_w w hs) h0 hf
  have er : (Pw w A).resultant (Pw w B) a b = (uE w R).val := by
    show _ = algebraMap E (Fv E w) R.val
    rw [hR, resultant_map_map]
  rw [← Polynomial.map_mul] at e
  rw [splitOrbitalIntegral_leviTransfer μ hD, e, er, mul_assoc (cT μ w D)]
  congr 1
  have : ((‖(uE w R).val‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (npos w R).ne'
  push_cast
  field_simp

section inert
theorem zpow_norm {K : Type} [NormedField K] {ϖ x : K} (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1) (hd : ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖)
    (hx : x ≠ 0) : ∃ m : ℤ, ‖x‖ = ‖ϖ‖ ^ m := by
  have p0 : 0 < ‖ϖ‖ := norm_pos_iff.2 h0
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ioc_zpow (x := ‖x‖) (y := ‖ϖ‖⁻¹) (norm_pos_iff.2 hx) ((one_lt_inv₀ p0).2 h1)
  have hz : ‖x * ϖ ^ (m + 1)‖ = ‖x‖ * ‖ϖ‖ ^ (m + 1) := by rw [norm_mul, norm_zpow]
  have e : ‖ϖ‖ ^ (m + 1) * ‖ϖ‖⁻¹ ^ (m + 1) = 1 := by rw [← mul_zpow, mul_inv_cancel₀ p0.ne', one_zpow]
  have e2 : ‖ϖ‖⁻¹ ^ (m + 1) = ‖ϖ‖⁻¹ ^ m * ‖ϖ‖⁻¹ := zpow_add_one₀ (inv_ne_zero p0.ne') m
  have upos : 0 < ‖ϖ‖⁻¹ ^ (m + 1) := zpow_pos (inv_pos.2 p0) _
  refine ⟨-(m + 1), ?_⟩
  rw [zpow_neg, ← inv_zpow]
  generalize ‖ϖ‖⁻¹ ^ (m + 1) = u at *
  generalize ‖ϖ‖ ^ (m + 1) = t at *
  by_cases h : ‖x * ϖ ^ (m + 1)‖ < 1
  · exfalso
    have a1 := hd _ h
    rw [hz] at a1
    have a2 := mul_le_mul_of_nonneg_right a1 upos.le
    have a3 : ‖x‖ * t * u = ‖x‖ := by rw [mul_assoc, e, mul_one]
    have a4 : ‖ϖ‖ * u = ‖ϖ‖⁻¹ ^ m := by rw [e2]; field_simp
    linarith
  · rw [hz, not_lt] at h
    have tpos : 0 < t := (mul_pos_iff_of_pos_right upos).1 (by rw [e]; exact one_pos)
    have a1 : ‖x‖ * t ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hm2 tpos.le
      rw [mul_comm u t, e] at this
      exact this
    have a2 : ‖x‖ * t = 1 := le_antisymm a1 h
    calc ‖x‖ = ‖x‖ * (t * u) := by rw [e, mul_one]
      _ = u := by rw [← mul_assoc, a2, one_mul]

theorem inert_rel (hFL : UnitaryFundamentalLemma) (hL : InertPlaceStructure) {μ : AutomorphicRepresentationsGL.Hecke E} (hμ : IsSplittingCharacter μ) (hBig : Big E (a + b)) {A B : E[X]} {R : Eˣ}
    (hA : IsUnitCircleSeparable a A) (hB : IsUnitCircleSeparable b B) (hs : (A * B).Separable) (hR : R.val = A.resultant B a b) (w : Pl E) (h : cP w = w) :
    ((KappaOrbitalIntegral (a + b) (A.map (toInertCompletion w h)) (B.map (toInertCompletion w h)) : ℤ) : ℂ) =
      ((μ.loc w (uE w R) : ℂ) * ((rho ‖(uE w R).val‖ : ℝ) : ℂ)) * ((SO a (A.map (toInertCompletion w h)) : ℤ) : ℂ) *
        ((SO b (B.map (toInertCompletion w h)) : ℤ) : ℂ) := by
  obtain ⟨q, ϖ, hq, hq2, hϖ, hSR, -⟩ := hL E hBig.1 w h
  have hr0 : toInertCompletion w h R.val ≠ 0 := (_root_.map_ne_zero _).2 R.ne_zero
  obtain ⟨m, hm⟩ := zpow_norm hq.ne hq.lt hq.disc hr0
  have hqv : 0 < SymplecticTransfer.qv w := by
    have : 0 < ‖ϖ‖ := norm_pos_iff.2 hq.ne
    rw [hϖ] at this
    exact inv_pos.1 this
  have qpos : (0 : ℝ) < q := by
    refine lt_of_le_of_ne (Nat.cast_nonneg q) fun e => ?_
    rw [← e] at hq2
    norm_num at hq2
    linarith
  have hle : a + b ≤ q := by
    have := hBig.2 w h
    rw [← hq2] at this
    have := (pow_le_pow_iff_left₀ (by positivity) qpos.le two_ne_zero).1 this
    exact_mod_cast this
  have es : (A.map (toInertCompletion w h) * B.map (toInertCompletion w h)).Separable := by
    have := hs.map (f := toInertCompletion w h)
    rwa [Polynomial.map_mul] at this
  have e := hFL (InertCompletion w h) q ϖ hq a b (A.map (toInertCompletion w h)) (B.map (toInertCompletion w h)) m hle (hSR a A hA) (hSR b B hB)
    (by rw [natDegree_map, hA.2.1]) (by rw [natDegree_map, hB.2.1]) es
    (by rw [resultant_map_map, ← hR]; exact hm)
  have en : ‖(uE w R).val‖ = SymplecticTransfer.qv w ^ (-m) := by
    have : ‖(uE w R).val‖ = ‖toInertCompletion w h R.val‖ := rfl
    rw [this, hm, hϖ, inv_zpow, zpow_neg]
  have e1 := hμ.inert w h (uE w R) (-m) en
  have e2 : rho ‖(uE w R).val‖ = (q : ℝ) ^ m := by
    have p1 := rho_pos (npos w R)
    have : rho ‖(uE w R).val‖ ^ 2 = ((q : ℝ) ^ m) ^ 2 := by
      rw [rho_sq (npos w R), en, zpow_neg, inv_inv, ← hq2, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    exact (pow_left_inj₀ p1.le (zpow_pos qpos _).le two_ne_zero).1 this
  have e3 : ((KappaOrbitalIntegral (a + b) (A.map (toInertCompletion w h)) (B.map (toInertCompletion w h)) : ℤ) : ℂ) =
      (-(q : ℂ)) ^ m * ((SO a (A.map (toInertCompletion w h)) : ℤ) : ℂ) * ((SO b (B.map (toInertCompletion w h)) : ℤ) : ℂ) := by
    have := congrArg (fun t : ℚ => (t : ℂ)) e
    push_cast at this
    exact this
  rw [e3, e1, e2]
  congr 2
  push_cast
  rw [neg_eq_neg_one_mul, mul_zpow]
  congr 1
  rcases Int.even_or_odd m with h' | h'
  · rw [h'.neg_one_zpow, h'.neg.neg_one_zpow]
  · rw [h'.neg_one_zpow, h'.neg.neg_one_zpow]
end inert
end TransferEulerRelation
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace TransferEulerRelation

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N a b : ℕ}

def unitTestFunction (hO : LocalOrbitalIntegralBasics) (n : ℕ) : ProductTestFunction₅ E n := ⟨fun w => one w n, fun w => (hO E w n).2.2.2.1, Eventually.of_forall fun _ => rfl⟩

theorem eventually_splitOrbitalIntegral_eq_one (h0 : LocalInputs₃) (hEu : OrbitalEulerProduct₂) (hU : UnitaryLift.Unr E) (W : UnitaryTraceComparison.Half E) {n : ℕ} {P : E[X]} (hP : IsUnitCircleSeparable n P) :
    ∀ᶠ w in cofinite, SplitOrbitalIntegral (Pw w P) (one w n) = 1 ∧ ∀ h : cP w = w, SO n (P.map (toInertCompletion w h)) = 1 := by
  have := hEu h0 E hU n W (unitTestFunction h0.2.2.1 n) 0 1 P CountingSumInterchange.isUnitCircleSeparable_one hP.1 (by rwa [one_mul])
  rw [one_mul] at this
  filter_upwards [this.2.2.1] with w hw
  refine ⟨hw.1, fun h => ?_⟩
  have e1 := (this.2.2.2.1 w h).1
  rw [← e1]
  have e2 := hw.2 h
  rwa [Polynomial.map_one] at e2

theorem ae_F (h0 : LocalInputs₃) (hEu : OrbitalEulerProduct₂) (hT : TestFunctionTransfer) (hU : UnitaryLift.Unr E) (W : UnitaryTraceComparison.Half E) (μ : AutomorphicRepresentationsGL.Hecke E) (u : Pl E)
    (τ : ProductTestFunction₅ E (a + b)) {A B : E[X]} (hA : IsUnitCircleSeparable a A) (hB : IsUnitCircleSeparable b B) :
    ∀ᶠ w in cofinite, SplitOrbitalIntegral (Pw w A) (fun x => SplitOrbitalIntegral (Pw w B) fun y => leviTransfer μ (τ.f w) x y) = 1 := by
  have hO := h0.2.2.1
  have hun := (hT hO E u a b μ).2.2.2.2.2
  filter_upwards [hun, τ.ae, eventually_splitOrbitalIntegral_eq_one h0 hEu hU W hA, eventually_splitOrbitalIntegral_eq_one h0 hEu hU W hB] with w h1 h2 h3 h4
  have hone := ((hT hO E w a b μ).2.2.2.2.1 h1).1
  rw [h2]
  simp only [hone]
  have e : ∀ x, SplitOrbitalIntegral (Pw w B) (fun y => one w a x * one w b y) = one w a x * 1 := fun x => by rw [splitOrbitalIntegral_const_mul, h4.1]
  simp only [e, mul_one]
  exact h3.1

theorem fin_of_ae {f : Pl E → ℂ} (h : ∀ᶠ w in cofinite, f w = 1) : (Function.mulSupport f).Finite :=
  eventually_cofinite.1 h

theorem dif_prod (G : Pl E → ℂ) (Sa Sb : ∀ w : Pl E, cP w = w → ℂ) (hG : (Function.mulSupport G).Finite)
    (ha : ∀ᶠ w in cofinite, ∀ h, Sa w h = 1) (hb : ∀ᶠ w in cofinite, ∀ h, Sb w h = 1) :
    ∏ᶠ (w : Pl E) (h : cP w = w), (G w * Sa w h * Sb w h) =
      (∏ᶠ w ∈ {w : Pl E | cP w = w}, G w) * (∏ᶠ (w : Pl E) (h : cP w = w), Sa w h) * ∏ᶠ (w : Pl E) (h : cP w = w), Sb w h := by
  have fin : ∀ F : ∀ w : Pl E, cP w = w → ℂ, (∀ᶠ w in cofinite, ∀ h, F w h = 1) →
      (Function.mulSupport fun w => ∏ᶠ h : cP w = w, F w h).Finite := fun F hF => by
    refine fin_of_ae ?_
    filter_upwards [hF] with w hw
    rw [finprod_eq_dif]
    split_ifs with h
    · exact hw h
    · rfl
  have fG : (Function.mulSupport fun w => ∏ᶠ _ : w ∈ {w : Pl E | cP w = w}, G w).Finite := by
    refine hG.subset fun w hw => ?_
    intro e
    apply hw
    beta_reduce
    rw [finprod_eq_dif]
    split_ifs <;> simp [e]
  have pt : ∀ w, ∏ᶠ h : cP w = w, (G w * Sa w h * Sb w h) =
      (∏ᶠ _ : w ∈ {w : Pl E | cP w = w}, G w) * (∏ᶠ h : cP w = w, Sa w h) * ∏ᶠ h : cP w = w, Sb w h := fun w => by
    by_cases h : cP w = w
    · have : w ∈ {w : Pl E | cP w = w} := h
      rw [finprod_eq_dif, finprod_eq_dif, finprod_eq_dif, finprod_eq_dif, dif_pos h, dif_pos this, dif_pos h, dif_pos h]
    · have : w ∉ {w : Pl E | cP w = w} := h
      rw [finprod_eq_dif, finprod_eq_dif, finprod_eq_dif, finprod_eq_dif, dif_neg h, dif_neg this, dif_neg h, dif_neg h]
      simp
  have fa := fin Sa ha
  have fb := fin Sb hb
  rw [finprod_congr pt, finprod_mul_distrib ((fG.union fa).subset (Function.mulSupport_mul _ _)) fb, finprod_mul_distrib fG fa]

theorem uE_neg_one_pow (w : Pl E) (n : ℕ) : uE w ((-1) ^ n) = (-1) ^ n := by
  rw [map_pow]
  congr 1
  exact Units.ext (by simp [uE])

theorem key (h0 : LocalInputs₃) (hFL : UnitaryFundamentalLemma) (hT : TestFunctionTransfer) (hDs : ParabolicDescent₂) (hEu : OrbitalEulerProduct₂) (W : UnitaryTraceComparison.Half E) {μ : AutomorphicRepresentationsGL.Hecke E} (hμ : IsSplittingCharacter μ)
    (hBig : Big E (a + b)) (u : Pl E) (τ : ProductTestFunction₅ E (a + b)) {A B : E[X]} (hA : IsUnitCircleSeparable a A) (hB : IsUnitCircleSeparable b B) (hs : (A * B).Separable)
    {R D : Eˣ} (hR : R.val = A.resultant B a b) (hD : D.val = dP a A ^ b * dP b B ^ a) :
    KappaOrbitalProduct (a + b) A B * ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w (A * B)) (τ.f w) =
      centralSignProduct W μ a b * (∏ i, AutomorphicRepresentationsGL.coE i R.val) * StableOrbitalProduct a A * StableOrbitalProduct b B *
        ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w A) fun x => SplitOrbitalIntegral (Pw w B) fun y => leviTransfer μ (τ.f w) x y := by
  have hU := hBig.1
  have hO := h0.2.2.1
  have hL : InertPlaceStructure := h0.2.1
  have hE := hEu h0 E hU (a + b) W τ a A B hA (hB.1) (isUnitCircleSeparable_mul hA hB hs)
  have hsq : ((-1) ^ (a * b) : Eˣ) * (-1) ^ (a * b) = 1 := by rw [← mul_pow]; simp
  have hRD : sU R * D = ((-1) ^ (a * b) : Eˣ) * R := Units.ext (by
    have := star_res hA hB
    rw [← hR, ← hD] at this
    simpa [sU, starRingEnd_apply] using this)
  have S := star_id hμ W R D _ hsq hRD
  simp only [uE_neg_one_pow] at S
  have e1 : KappaOrbitalProduct (a + b) A B = ∏ᶠ (w : Pl E) (h : cP w = w),
      (((μ.loc w (uE w R) : ℂ) * ((rho ‖(uE w R).val‖ : ℝ) : ℂ)) * ((SO a (A.map (toInertCompletion w h)) : ℤ) : ℂ) *
        ((SO b (B.map (toInertCompletion w h)) : ℤ) : ℂ)) :=
    finprod_congr fun w => finprod_congr fun h => inert_rel hFL hL hμ hBig hA hB hs hR w h
  have fin1 : (Function.mulSupport fun w => (μ.loc w (uE w R) : ℂ) * ((rho ‖(uE w R).val‖ : ℝ) : ℂ)).Finite := by
    refine ((mu_prod hμ R).1.union ?_).subset (Function.mulSupport_mul _ _)
    exact (nrm_prod R).1.subset (Function.mulSupport_comp_subset (g := fun z : ℝ => ((rho z : ℝ) : ℂ)) (by simp [rho_one]) _)
  have ae1 := eventually_splitOrbitalIntegral_eq_one h0 hEu hU W hA
  have ae2 := eventually_splitOrbitalIntegral_eq_one h0 hEu hU W hB
  rw [e1, dif_prod _ (fun w h => ((SO a (A.map (toInertCompletion w h)) : ℤ) : ℂ)) (fun w h => ((SO b (B.map (toInertCompletion w h)) : ℤ) : ℂ)) fin1
    (by filter_upwards [ae1] with w hw h; simp [hw.2 h]) (by filter_upwards [ae2] with w hw h; simp [hw.2 h]), S]
  have fin2 : (Function.mulSupport fun w => cT μ w D * ((‖(uE w R).val‖ : ℝ) : ℂ)).Finite := by
    refine (((((mu_prod hμ D).1.subset (Function.mulSupport_comp_subset (g := fun z : ℂ => z⁻¹) inv_one _)).union
      ((nrm_prod D).1.subset (Function.mulSupport_comp_subset (g := fun z : ℝ => ((rho z : ℝ) : ℂ)) (by simp [rho_one]) _))).subset
      (Function.mulSupport_mul _ _)).union ?_).subset (Function.mulSupport_mul _ _)
    exact (nrm_prod R).1.subset (Function.mulSupport_comp_subset (g := fun z : ℝ => ((z : ℝ) : ℂ)) (by simp) _)
  have fin3 : (Function.mulSupport fun w => SplitOrbitalIntegral (Pw w (A * B)) (τ.f w)).Finite :=
    fin_of_ae (hE.2.2.1.mono fun w hw => hw.1)
  have e2 : ∏ᶠ w ∈ W.W, (SplitOrbitalIntegral (Pw w A) fun x => SplitOrbitalIntegral (Pw w B) fun y => leviTransfer μ (τ.f w) x y) =
      (∏ᶠ w ∈ W.W, cT μ w D * ((‖(uE w R).val‖ : ℝ) : ℂ)) * ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w (A * B)) (τ.f w) := by
    rw [← finprod_mem_mul_distrib' (fin2.subset Set.inter_subset_right) (fin3.subset Set.inter_subset_right)]
    exact finprod_mem_congr rfl fun w _ => loc_rel μ hO hDs hA hB hs hR hD _ (τ.cj w)
  rw [e2]
  have e3 : centralSignProduct W μ a b = ∏ᶠ w ∈ W.W, ((μ.loc w ((-1) ^ (a * b)) : ℂˣ) : ℂ) := rfl
  have e4 : ∏ᶠ w ∈ W.W, ((μ.loc w (uE w D) : ℂ)⁻¹ * ((rho ‖(uE w D).val‖ : ℝ) : ℂ) * ((‖(uE w R).val‖ : ℝ) : ℂ)) =
      ∏ᶠ w ∈ W.W, cT μ w D * ((‖(uE w R).val‖ : ℝ) : ℂ) := rfl
  rw [e4, ← e3]
  unfold StableOrbitalProduct
  ring
end TransferEulerRelation
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace TransferEulerRelation

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N a b : ℕ}

theorem finprod_mem_eq_zero {α : Type*} {S : Set α} {f : α → ℂ} {x : α} (hx : x ∈ S) (h0 : f x = 0) (hf : (Function.mulSupport f).Finite) :
    ∏ᶠ i ∈ S, f i = 0 := by
  have hfin : (S ∩ Function.mulSupport f).Finite := hf.subset Set.inter_subset_right
  rw [finprod_mem_eq_prod f hfin]
  refine Finset.prod_eq_zero (i := x) ?_ h0
  rw [Set.Finite.mem_toFinset]
  exact ⟨hx, by simp [Function.mem_mulSupport, h0]⟩

theorem splitOrbitalIntegral_eq_zero {w : Pl E} {P : (Fv E w)[X]} {f : GLv (Fin N) w → ℂ} (h : ∀ x, x.val.charpoly = P → f x = 0) : SplitOrbitalIntegral P f = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun c hc => by rw [h _ hc, mul_zero]

theorem splitOrbitalIntegral_eq_zero_of_not_separable (hO : LocalOrbitalIntegralBasics) (hT : TestFunctionTransfer) (μ : AutomorphicRepresentationsGL.Hecke E) {u : Pl E} {f : GLv (Fin (a + b)) u → ℂ} (hf : IsCompactConjugationInvariant f) (hr : SupportedOnRegularSemisimple f)
    {A B : E[X]} (hs : ¬ (A * B).Separable) :
    SplitOrbitalIntegral (Pw u A) (fun x => SplitOrbitalIntegral (Pw u B) fun y => leviTransfer μ f x y) = 0 := by
  obtain ⟨n, g, h, -, -, hsep⟩ := (hT hO E u a b μ).1 f hf
  refine splitOrbitalIntegral_eq_zero fun x hx => splitOrbitalIntegral_eq_zero fun y hy => ?_
  by_contra hne
  have := hsep hr x y hne
  rw [hx, hy, ← Polynomial.map_mul] at this
  exact hs ((Polynomial.separable_map _).1 this)

section pair
variable {l : Wt E (a + b)}
theorem nf_add {A B : E[X]} (hA : A.Monic) (hB : B.Monic) :
    (2 : ℂ)⁻¹ ^ (UniqueFactorizationMonoid.normalizedFactors (A * B)).card =
      (2 : ℂ)⁻¹ ^ (UniqueFactorizationMonoid.normalizedFactors A).card *
        (2 : ℂ)⁻¹ ^ (UniqueFactorizationMonoid.normalizedFactors B).card := by
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hA.ne_zero hB.ne_zero, Multiset.card_add, pow_add]

theorem chi_lap (hLAP : LaplaceExpansion) {A B : E[X]} (hA : IsUnitCircleSeparable a A) (hB : IsUnitCircleSeparable b B) (hs : (A * B).Separable) :
    chi l (A * B) * ∏ i, AutomorphicRepresentationsGL.coE i (A.resultant B a b) =
      ∑ S ∈ Fintype.piFinset fun _ : AutomorphicRepresentationsGL.CP E => Finset.powersetCard a (Finset.univ : Finset (Fin (a + b))),
        (∏ i, (sgS (S i) : ℂ)) * chi (fun i => sub (l i) (S i) a) A * chi (fun i => sub (l i) (S i)ᶜ b) B := by
  have h1 : ∀ i, schurAtRoots (l i) ((A * B).map (AutomorphicRepresentationsGL.coE i)) * AutomorphicRepresentationsGL.coE i (A.resultant B a b) =
      ∑ S ∈ Finset.powersetCard a (Finset.univ : Finset (Fin (a + b))),
        (sgS S : ℂ) * schurAtRoots (sub (l i) S a) (A.map (AutomorphicRepresentationsGL.coE i)) * schurAtRoots (sub (l i) Sᶜ b) (B.map (AutomorphicRepresentationsGL.coE i)) := fun i => by
    have hsi : (A.map (AutomorphicRepresentationsGL.coE i) * B.map (AutomorphicRepresentationsGL.coE i)).Separable := by
      have := hs.map (f := AutomorphicRepresentationsGL.coE i)
      rwa [Polynomial.map_mul] at this
    have hc : (A.map (AutomorphicRepresentationsGL.coE i) * B.map (AutomorphicRepresentationsGL.coE i)).coeff 0 ≠ 0 := by
      rw [← Polynomial.map_mul, coeff_map]
      exact (_root_.map_ne_zero _).2 (isUnitCircleSeparable_coeff_zero_ne_zero (isUnitCircleSeparable_mul hA hB hs))
    have := hLAP a b (l i) (A.map (AutomorphicRepresentationsGL.coE i)) (B.map (AutomorphicRepresentationsGL.coE i)) (hA.1.map _) (hB.1.map _)
      (by rw [natDegree_map, hA.2.1]) (by rw [natDegree_map, hB.2.1]) hsi hc
    rw [resultant_map_map, ← Polynomial.map_mul] at this
    exact this
  unfold chi
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

theorem term_id (h0 : LocalInputs₃) (hFL : UnitaryFundamentalLemma) (hLAP : LaplaceExpansion) (hT : TestFunctionTransfer) (hDs : ParabolicDescent₂) (hM : VolumeMultiplicative) (hEu : OrbitalEulerProduct₂) (W : UnitaryTraceComparison.Half E)
    {μ : AutomorphicRepresentationsGL.Hecke E} (hμ : IsSplittingCharacter μ) (hBig : Big E (a + b)) (u : Pl E) (τ : ProductTestFunction₅ E (a + b)) {A B : E[X]} (hA : IsUnitCircleSeparable a A) (hB : IsUnitCircleSeparable b B)
    (hs : (A * B).Separable) :
    cf l (A * B) * KappaOrbitalProduct (a + b) A B * ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w (A * B)) (τ.f w) =
      centralSignProduct W μ a b *
        ∑ S ∈ Fintype.piFinset fun _ : AutomorphicRepresentationsGL.CP E => Finset.powersetCard a (Finset.univ : Finset (Fin (a + b))),
          (∏ i, (sgS (S i) : ℂ)) * (cf (fun i => sub (l i) (S i) a) A * StableOrbitalProduct a A * (cf (fun i => sub (l i) (S i)ᶜ b) B * StableOrbitalProduct b B) *
            ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w A) fun x => SplitOrbitalIntegral (Pw w B) fun y => leviTransfer μ (τ.f w) x y) := by
  have hAB := isUnitCircleSeparable_mul hA hB hs
  have nR : A.resultant B a b ≠ 0 := by
    have := resultant_ne_zero A B (Polynomial.Separable.isCoprime hs)
    rwa [hA.2.1, hB.2.1] at this
  have nD : dP a A ^ b * dP b B ^ a ≠ 0 := by
    have h1 : dP a A ≠ 0 := mul_ne_zero (pow_ne_zero _ (by simp)) (isUnitCircleSeparable_coeff_zero_ne_zero hA)
    have h2 : dP b B ≠ 0 := mul_ne_zero (pow_ne_zero _ (by simp)) (isUnitCircleSeparable_coeff_zero_ne_zero hB)
    exact mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)
  have K := key h0 hFL hT hDs hEu W hμ hBig u τ hA hB hs (R := Units.mk0 _ nR) (D := Units.mk0 _ nD) rfl rfl
  simp only [Units.val_mk0] at K
  have C := chi_lap (l := l) hLAP hA hB hs
  have hm := (hM E).2 a b A B hA hB hAB
  generalize (∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w A) fun x => SplitOrbitalIntegral (Pw w B) fun y => leviTransfer μ (τ.f w) x y) = Fp at *
  generalize (∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w (A * B)) (τ.f w)) = Op at *
  have e : ∀ S : AutomorphicRepresentationsGL.CP E → Finset (Fin (a + b)), (∏ i, (sgS (S i) : ℂ)) * (cf (fun i => sub (l i) (S i) a) A * StableOrbitalProduct a A *
      (cf (fun i => sub (l i) (S i)ᶜ b) B * StableOrbitalProduct b B) * Fp) =
      ((2 : ℂ)⁻¹ ^ (UniqueFactorizationMonoid.normalizedFactors A).card * mP a A * StableOrbitalProduct a A *
        ((2 : ℂ)⁻¹ ^ (UniqueFactorizationMonoid.normalizedFactors B).card * mP b B * StableOrbitalProduct b B) * Fp) *
      ((∏ i, (sgS (S i) : ℂ)) * chi (fun i => sub (l i) (S i) a) A * chi (fun i => sub (l i) (S i)ᶜ b) B) := fun S => by
    unfold cf; ring
  simp only [e]
  rw [← Finset.mul_sum, ← C, mul_assoc (cf l (A * B)), K]
  unfold cf
  rw [nf_add hA.1 hB.1, hm]
  ring
end pair
end TransferEulerRelation
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace TransferEulerRelation

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N a b : ℕ}

theorem orbital_one_eq_stable_orbital (h0 : LocalInputs₃) (hEu : OrbitalEulerProduct₂) (hU : UnitaryLift.Unr E) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) {P : E[X]} (hP : IsUnitCircleSeparable N P) (w : Pl E) (h : cP w = w) :
    KappaOrbitalIntegral N (1 : (InertCompletion w h)[X]) (P.map (toInertCompletion w h)) = SO N (P.map (toInertCompletion w h)) ∧
      KappaOrbitalIntegral N (P.map (toInertCompletion w h)) (1 : (InertCompletion w h)[X]) = SO N (P.map (toInertCompletion w h)) := by
  have := hEu h0 E hU N W τ 0 1 P CountingSumInterchange.isUnitCircleSeparable_one hP.1 (by rwa [one_mul])
  rw [one_mul] at this
  exact this.2.2.2.1 w h

theorem endoscopicKappaSum_zero (h0 : LocalInputs₃) (hEu : OrbitalEulerProduct₂) (hU : UnitaryLift.Unr E) (W : UnitaryTraceComparison.Half E) (l : Wt E N) (τ : ProductTestFunction₅ E N) : EndoscopicKappaSum W 0 l τ = St W l τ := by
  have hS : {p : E[X] × E[X] | IsUnitCircleSeparable 0 p.1 ∧ p.2.Monic ∧ IsUnitCircleSeparable N (p.1 * p.2)} = (fun P => ((1 : E[X]), P)) '' {P | IsUnitCircleSeparable N P} := by
    ext ⟨A, B⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have : A = 1 := Polynomial.eq_one_of_monic_natDegree_zero h1.1 h1.2.1
      subst this
      exact ⟨B, by simpa using h3, rfl, rfl⟩
    · rintro ⟨P, hP, rfl, rfl⟩
      exact ⟨CountingSumInterchange.isUnitCircleSeparable_one, hP.1, by simpa using hP⟩
  unfold EndoscopicKappaSum St
  rw [hS, finsum_mem_image (fun x _ y _ e => (Prod.ext_iff.1 e).2)]
  refine finsum_mem_congr rfl fun P hP => ?_
  simp only [one_mul]
  congr 2
  refine finprod_congr fun w => finprod_congr fun h => ?_
  rw [Polynomial.map_one, (orbital_one_eq_stable_orbital h0 hEu hU W τ hP w h).1]

theorem endoscopicKappaSum_top (h0 : LocalInputs₃) (hEu : OrbitalEulerProduct₂) (hU : UnitaryLift.Unr E) (W : UnitaryTraceComparison.Half E) (l : Wt E N) (τ : ProductTestFunction₅ E N) : EndoscopicKappaSum W N l τ = St W l τ := by
  have hS : {p : E[X] × E[X] | IsUnitCircleSeparable N p.1 ∧ p.2.Monic ∧ IsUnitCircleSeparable N (p.1 * p.2)} = (fun P => (P, (1 : E[X]))) '' {P | IsUnitCircleSeparable N P} := by
    ext ⟨A, B⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hd := h3.2.1
      rw [h1.1.natDegree_mul h2, h1.2.1] at hd
      have : B = 1 := Polynomial.eq_one_of_monic_natDegree_zero h2 (by omega)
      subst this
      exact ⟨A, h1, rfl, rfl⟩
    · rintro ⟨P, hP, rfl, rfl⟩
      exact ⟨hP, monic_one, by simpa using hP⟩
  unfold EndoscopicKappaSum St
  rw [hS, finsum_mem_image (fun x _ y _ e => (Prod.ext_iff.1 e).1)]
  refine finsum_mem_congr rfl fun P hP => ?_
  simp only [mul_one]
  congr 2
  refine finprod_congr fun w => finprod_congr fun h => ?_
  rw [Polynomial.map_one, (orbital_one_eq_stable_orbital h0 hEu hU W τ hP w h).2]

theorem eps_ne (W : UnitaryTraceComparison.Half E) (μ : AutomorphicRepresentationsGL.Hecke E) : centralSignProduct W μ a b ≠ 0 :=
  finprod_mem_induction (fun x : ℂ => x ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) fun w _ => Units.ne_zero _

section sum
variable (h0 : LocalInputs₃) (hFL : UnitaryFundamentalLemma) (hLAP : LaplaceExpansion) (hT : TestFunctionTransfer) (hDs : ParabolicDescent₂) (hM : VolumeMultiplicative) (hEu : OrbitalEulerProduct₂) (W : UnitaryTraceComparison.Half E)
  {μ : AutomorphicRepresentationsGL.Hecke E} (hμ : IsSplittingCharacter μ) (hBig : Big E (a + b)) (τ : ProductTestFunction₅ E (a + b)) {u : Pl E} (hu : u ∈ W.W) (hr : SupportedOnRegularSemisimple (τ.f u))
include h0 hFL hT hDs hEu hμ hBig hu hr

def TT (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) : Set (E[X] × E[X]) :=
  {p | IsUnitCircleSeparable a p.1 ∧ p.2.Monic ∧ IsUnitCircleSeparable (a + b) (p.1 * p.2)}

theorem fin_pairs : ∃ F : Finset (E[X] × E[X]), ∀ p ∈ TT E a b,
    KappaOrbitalProduct (a + b) p.1 p.2 * ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w (p.1 * p.2)) (τ.f w) ≠ 0 → p ∈ F := by
  by_cases hne : (TT E a b).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hE0 := hEu h0 E hBig.1 (a + b) W τ a p₀.1 p₀.2 hp₀.1 hp₀.2.1 hp₀.2.2
    have hfin := hE0.2.2.2.2
    have hF := hfin.biUnion (t := fun P => {f : E[X] × E[X] | f.1.Monic ∧ f.2.Monic ∧ f.1 * f.2 = P}) fun P hP =>
      CountingSumInterchange.finite_monic_factorisations hP.1.1.ne_zero
    refine ⟨hF.toFinset, fun p hp hx => ?_⟩
    have hE := hEu h0 E hBig.1 (a + b) W τ a p.1 p.2 hp.1 hp.2.1 hp.2.2
    rw [← hE.2.1] at hx
    obtain ⟨c, hc, hw⟩ := CountingSumInterchange.exists_of_finsum_ne hx
    rw [Set.Finite.mem_toFinset]
    exact Set.mem_biUnion (x := p.1 * p.2) ⟨hp.2.2, c.out, hc, right_ne_zero_of_mul hw⟩ ⟨hp.1.1, hp.2.1, rfl⟩
  · exact ⟨∅, fun p hp => absurd ⟨p, hp⟩ hne⟩
end sum

section fin
theorem tt_of {A B : E[X]} (hA : IsUnitCircleSeparable a A) (hB : IsUnitCircleSeparable b B) (hs : (A * B).Separable) : (A, B) ∈ TT E a b :=
  ⟨hA, hB.1, isUnitCircleSeparable_mul hA hB hs⟩

theorem isUnitCircleSeparable_of_mem_TT {p : E[X] × E[X]} (hp : p ∈ TT E a b) : IsUnitCircleSeparable a p.1 ∧ IsUnitCircleSeparable b p.2 := by
  refine ⟨hp.1, ?_⟩
  have := CountingSumInterchange.unitaryCharpoly_factor (A := p.2) (B := p.1) hp.2.1 hp.1.1 (by rw [mul_comm]; exact hp.2.2)
  have hd := hp.2.2.2.1
  rw [hp.1.1.natDegree_mul hp.2.1, hp.1.2.1] at hd
  rwa [show p.2.natDegree = b by omega] at this
end fin

theorem eq_sum_sign_mul_stableBoxProduct (h0 : LocalInputs₃) (hFL : UnitaryFundamentalLemma) (hLAP : LaplaceExpansion) (hT : TestFunctionTransfer) (hDs : ParabolicDescent₂) (hM : VolumeMultiplicative) (hEu : OrbitalEulerProduct₂) (W : UnitaryTraceComparison.Half E)
    {μ : AutomorphicRepresentationsGL.Hecke E} (hμ : IsSplittingCharacter μ) (hBig : Big E (a + b)) (l : Wt E (a + b)) (τ : ProductTestFunction₅ E (a + b)) {u : Pl E} (hu : u ∈ W.W)
    (hr : SupportedOnRegularSemisimple (τ.f u)) : EndoscopicKappaSum W a l τ = centralSignProduct W μ a b *
      ∑ S ∈ Fintype.piFinset fun _ : AutomorphicRepresentationsGL.CP E => Finset.powersetCard a (Finset.univ : Finset (Fin (a + b))),
        (∏ i, (sgS (S i) : ℂ)) * StableBoxProduct W μ (fun i => sub (l i) (S i) a) (fun i => sub (l i) (S i)ᶜ b) τ := by
  obtain ⟨F, hF⟩ := fin_pairs h0 hFL hT hDs hEu W hμ hBig τ hu hr
  have hO := h0.2.2.1
  set U : (AutomorphicRepresentationsGL.CP E → Finset (Fin (a + b))) → E[X] × E[X] → ℂ := fun S p =>
    cf (fun i => sub (l i) (S i) a) p.1 * StableOrbitalProduct a p.1 * (cf (fun i => sub (l i) (S i)ᶜ b) p.2 * StableOrbitalProduct b p.2) *
      ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w p.1) fun x => SplitOrbitalIntegral (Pw w p.2) fun y => leviTransfer μ (τ.f w) x y with hUdef
  set T' : Set (E[X] × E[X]) := {p | IsUnitCircleSeparable a p.1 ∧ IsUnitCircleSeparable b p.2} with hT'
  set Lt : E[X] × E[X] → ℂ := fun p => cf l (p.1 * p.2) * KappaOrbitalProduct (a + b) p.1 p.2 * ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w (p.1 * p.2)) (τ.f w) with hLt
  have zero : ∀ S p, p ∈ T' → ¬ (p.1 * p.2).Separable → U S p = 0 := fun S p hp hs => by
    have : (∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w p.1) fun x => SplitOrbitalIntegral (Pw w p.2) fun y => leviTransfer μ (τ.f w) x y) = 0 :=
      finprod_mem_eq_zero hu (splitOrbitalIntegral_eq_zero_of_not_separable hO hT μ (τ.cj u) hr hs) (fin_of_ae (ae_F h0 hEu hT hBig.1 W μ u τ hp.1 hp.2))
    simp only [hUdef, this, mul_zero]
  have key' : ∀ p, p ∈ TT E a b → ∀ S, U S p ≠ 0 →
      KappaOrbitalProduct (a + b) p.1 p.2 * ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w (p.1 * p.2)) (τ.f w) ≠ 0 := fun p hp S hU => by
    obtain ⟨hA, hB⟩ := isUnitCircleSeparable_of_mem_TT hp
    have hs := hp.2.2.2.2.1
    have nR : p.1.resultant p.2 a b ≠ 0 := by
      have := resultant_ne_zero p.1 p.2 (Polynomial.Separable.isCoprime hs)
      rwa [hA.2.1, hB.2.1] at this
    have nD : dP a p.1 ^ b * dP b p.2 ^ a ≠ 0 := by
      have h1 : dP a p.1 ≠ 0 := mul_ne_zero (pow_ne_zero _ (by simp)) (isUnitCircleSeparable_coeff_zero_ne_zero hA)
      have h2 : dP b p.2 ≠ 0 := mul_ne_zero (pow_ne_zero _ (by simp)) (isUnitCircleSeparable_coeff_zero_ne_zero hB)
      exact mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)
    have K := key h0 hFL hT hDs hEu W hμ hBig u τ hA hB hs (R := Units.mk0 _ nR) (D := Units.mk0 _ nD) rfl rfl
    rw [K]
    simp only [hUdef] at hU
    have a1 := right_ne_zero_of_mul hU
    have a2 := left_ne_zero_of_mul hU
    have a3 := right_ne_zero_of_mul (left_ne_zero_of_mul a2)
    have a4 := right_ne_zero_of_mul (right_ne_zero_of_mul a2)
    have a5 : (∏ i, AutomorphicRepresentationsGL.coE i (Units.mk0 _ nR).val) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => (_root_.map_ne_zero _).2 (Units.ne_zero _)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (eps_ne W μ) a5) a3) a4) a1
  have hBx : ∀ S, StableBoxProduct W μ (fun i => sub (l i) (S i) a) (fun i => sub (l i) (S i)ᶜ b) τ =
      ∑ p ∈ F, if p ∈ T' then U S p else 0 := fun S => by
    have := CountingSumInterchange.fs T' (U S) F fun p hp hU => by
      have hs : (p.1 * p.2).Separable := by_contra fun h => hU (zero S p hp h)
      have ht : p ∈ TT E a b := tt_of hp.1 hp.2 hs
      exact hF p ht (key' p ht S hU)
    refine Eq.trans this (Finset.sum_congr rfl fun p _ => ?_)
    split_ifs <;> rfl
  have hEn : EndoscopicKappaSum W a l τ = ∑ p ∈ F, if p ∈ TT E a b then Lt p else 0 :=
    CountingSumInterchange.fs (TT E a b) Lt F fun p hp hL => hF p hp (by
      simp only [hLt] at hL
      rw [mul_assoc] at hL
      exact right_ne_zero_of_mul hL)
  rw [hEn]
  simp only [hBx]
  have sw : centralSignProduct W μ a b * ∑ S ∈ Fintype.piFinset fun _ : AutomorphicRepresentationsGL.CP E => Finset.powersetCard a (Finset.univ : Finset (Fin (a + b))),
      (∏ i, (sgS (S i) : ℂ)) * ∑ p ∈ F, (if p ∈ T' then U S p else 0) =
      ∑ p ∈ F, centralSignProduct W μ a b * ∑ S ∈ Fintype.piFinset fun _ : AutomorphicRepresentationsGL.CP E => Finset.powersetCard a (Finset.univ : Finset (Fin (a + b))),
        (∏ i, (sgS (S i) : ℂ)) * (if p ∈ T' then U S p else 0) := by
    rw [← Finset.mul_sum]
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  rw [sw]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ TT E a b
  · obtain ⟨hA, hB⟩ := isUnitCircleSeparable_of_mem_TT hp
    have hpT : p ∈ T' := ⟨hA, hB⟩
    simp only [if_pos hp, if_pos hpT]
    exact term_id h0 hFL hLAP hT hDs hM hEu W hμ hBig u τ hA hB hp.2.2.2.2.1
  · have : ∀ S, (if p ∈ T' then U S p else 0) = 0 := fun S => by
      split_ifs with h
      · exact zero S p h fun hs => hp (tt_of h.1 h.2 hs)
      · rfl
    simp [this, if_neg hp]
end TransferEulerRelation

theorem transferIdentityOfInputs_holds : TransferIdentityOfInputs := fun h0 hFL hLAP hT hDs hM hEu E _ _ _ W =>
  ⟨fun N hU l τ => ⟨TransferEulerRelation.endoscopicKappaSum_zero h0 hEu hU W l τ, TransferEulerRelation.endoscopicKappaSum_top h0 hEu hU W l τ⟩,
    fun a b μ hBig hμ _ _ l τ ⟨u, hu, hr⟩ => TransferEulerRelation.eq_sum_sign_mul_stableBoxProduct h0 hFL hLAP hT hDs hM hEu W hμ hBig l τ hu hr⟩
end UnitaryTraceFormula
end
end
