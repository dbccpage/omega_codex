import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.BrauerScalarProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ExactnessStatement
open NumberField Filter
open scoped Classical Pointwise Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalLanglandsCorrespondence (UnitaryHeckeCharacterOver RR)
open LocalLanglandsCorrespondence.pg (qe)
variable {k : Fld} [NumberField k]
theorem exists_sq_eq_one_of_sum_sq_eq_one {α : Type} (s : Finset α) (f : α → ℤ) (h : ∑ c ∈ s, f c ^ 2 = 1) :
    ∃ c ∈ s, f c ^ 2 = 1 ∧ ∀ d ∈ s, d ≠ c → f d = 0 := by
  obtain ⟨c, hc, n⟩ : ∃ c ∈ s, f c ≠ 0 := by
    by_contra hh
    push Not at hh
    rw [Finset.sum_eq_zero fun c m => by rw [hh c m]; norm_num] at h
    exact zero_ne_one h
  have e : f c ^ 2 + ∑ d ∈ s.erase c, f d ^ 2 = ∑ d ∈ s, f d ^ 2 := Finset.add_sum_erase s (fun c => f c ^ 2) hc
  have p : 0 ≤ ∑ d ∈ s.erase c, f d ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have q : 1 ≤ f c ^ 2 := by
    have : 0 < f c ^ 2 := by positivity
    omega
  have e0 : ∑ d ∈ s.erase c, f d ^ 2 = 0 := by omega
  refine ⟨c, hc, by omega, fun d hd ne => ?_⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 e0 d (Finset.mem_erase.2 ⟨ne, hd⟩)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this
theorem exists_eq_add_singleton_of_innerProduct (X Y : Isob k) (a b : ℕ) (h : ipI X X + ipI Y Y + a = ipI X Y + ipI Y X + b) (ab : (b : ℤ) - a = 1) :
    ∃ π, X = Y + {π} ∨ Y = X + {π} := by
  let S := (X + Y).toFinset
  have hX : X.toFinset ⊆ S := fun c m => by simp only [S, Multiset.mem_toFinset, Multiset.mem_add] at m ⊢; exact .inl m
  have hY : Y.toFinset ⊆ S := fun c m => by simp only [S, Multiset.mem_toFinset, Multiset.mem_add] at m ⊢; exact .inr m
  have sum1 : ∑ c ∈ S, ((X.count c : ℤ) - Y.count c) ^ 2 = 1 := by
    have e1 := BaseChangeAndInduction.UnitarityOfLifts.isobaricInner_eq_sum_count X X S hX
    have e2 := BaseChangeAndInduction.UnitarityOfLifts.isobaricInner_eq_sum_count Y Y S hY
    have e3 := BaseChangeAndInduction.UnitarityOfLifts.isobaricInner_eq_sum_count X Y S hX
    have e4 := BaseChangeAndInduction.UnitarityOfLifts.isobaricInner_eq_sum_count Y X S hY
    have z : ∀ c ∈ S, ((X.count c : ℤ) - Y.count c) ^ 2 =
        (X.count c * X.count c : ℕ) + (Y.count c * Y.count c : ℕ) - (X.count c * Y.count c : ℕ) - (Y.count c * X.count c : ℕ) :=
      fun c _ => by push_cast; ring
    rw [Finset.sum_congr rfl z, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [← Nat.cast_sum, ← e1, ← e2, ← e3, ← e4]
    have h' : (ipI X X : ℤ) + ipI Y Y + a = ipI X Y + ipI Y X + b := by exact_mod_cast h
    linarith
  obtain ⟨c, -, q, r⟩ := exists_sq_eq_one_of_sum_sq_eq_one S _ sum1
  have off : ∀ d, d ≠ c → X.count d = Y.count d := fun d ne => by
    by_cases m : d ∈ S
    · have := r d m ne
      omega
    · have m' : d ∉ X ∧ d ∉ Y := by simpa [S, not_or] using m
      rw [Multiset.count_eq_zero.2 m'.1, Multiset.count_eq_zero.2 m'.2]
  refine ⟨c, ?_⟩
  have q' : (X.count c : ℤ) - Y.count c = 1 ∨ (X.count c : ℤ) - Y.count c = -1 := by
    have z : ((X.count c : ℤ) - Y.count c - 1) * ((X.count c : ℤ) - Y.count c + 1) = 0 := by linear_combination q
    rcases mul_eq_zero.1 z with z | z
    · exact .inl (by omega)
    · exact .inr (by omega)
  rcases q' with q' | q'
  · refine .inl (Multiset.ext.2 fun d => ?_)
    rw [Multiset.count_add, Multiset.count_singleton]
    by_cases e : d = c
    · subst e; simp; omega
    · simp [e, off d e]
  · refine .inr (Multiset.ext.2 fun d => ?_)
    rw [Multiset.count_add, Multiset.count_singleton]
    by_cases e : d = c
    · subst e; simp; omega
    · simp [e, off d e]
theorem realizes_add_pointwise {A B : Isob k} {Θ Θ' : Ideal Zb → G → ℂ} (a : LocalLanglandsCorrespondence.Real A Θ) (b : LocalLanglandsCorrespondence.Real B Θ') :
    LocalLanglandsCorrespondence.Real (A + B) fun P => Θ P + Θ' P := by
  obtain ⟨ua, Ba, ha⟩ := a
  obtain ⟨ub, Bb, hb⟩ := b
  refine ⟨fun π m => (Multiset.mem_add.1 m).elim (ua π) (ub π), Ba ∪ Bb, fun P hP o g hg => ?_⟩
  show Θ P g + Θ' P g = _
  rw [ha P hP (fun p m => o p (Finset.mem_union_left _ m)) g hg, hb P hP (fun p m => o p (Finset.mem_union_right _ m)) g hg]
  simp [satI, Multiset.map_add, Multiset.sum_add]
theorem realizes_zero : LocalLanglandsCorrespondence.Real (0 : Isob k) (RR (0 : Multiset (UnitaryHeckeCharacterOver k))) :=
  ⟨fun π m => absurd m (Multiset.notMem_zero _), ∅, fun P hP _ g _ => by simp [RR, satI]⟩
theorem realizes_singleton_add {A B : Isob k} {c : UnitaryHeckeCharacterOver k} {F : Multiset (UnitaryHeckeCharacterOver k)} (a : LocalLanglandsCorrespondence.Real A c.R) (b : LocalLanglandsCorrespondence.Real B (RR F)) :
    LocalLanglandsCorrespondence.Real (A + B) (RR ({c} + F)) := by
  have e : RR ({c} + F) = fun P => c.R P + RR F P := funext fun P => by simp [RR]
  exact e ▸ realizes_add_pointwise a b
theorem realizes_multiset_add {A B : Isob k} {F F' : Multiset (UnitaryHeckeCharacterOver k)} (a : LocalLanglandsCorrespondence.Real A (RR F)) (b : LocalLanglandsCorrespondence.Real B (RR F')) :
    LocalLanglandsCorrespondence.Real (A + B) (RR (F + F')) := by
  have e : RR (F + F') = fun P => RR F P + RR F' P := funext fun P => by simp [RR]
  exact e ▸ realizes_add_pointwise a b
theorem realizes_positivePartMultiset {I : Type} [Fintype I] (c : I → UnitaryHeckeCharacterOver k) (A : I → Isob k) (h : ∀ i, LocalLanglandsCorrespondence.Real (A i) (c i).R) (n : I → ℤ) :
    LocalLanglandsCorrespondence.Real (∑ i, (n i).toNat • A i) (RR (positivePartMultiset n c)) := by
  have one : ∀ i, LocalLanglandsCorrespondence.Real (A i) (RR {c i}) := fun i => by
    have e : RR {c i} = (c i).R := funext fun P => by simp [RR]
    exact e ▸ h i
  have ns : ∀ (i : I) (a : ℕ), LocalLanglandsCorrespondence.Real (a • A i) (RR (a • {c i})) := fun i a => by
    induction a with
    | zero => simpa using realizes_zero
    | succ a ih => rw [succ_nsmul, succ_nsmul]; exact realizes_multiset_add ih (one i)
  rw [positivePartMultiset]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using realizes_zero
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact realizes_multiset_add (ns i _) ih
theorem polePairCount_add (F F' : Multiset (UnitaryHeckeCharacterOver k)) : heckeCharPoleCount (F + F') = heckeCharPoleCount F + heckeCharPoleCount F' := by simp [heckeCharPoleCount]
theorem polePairCount_positivePartMultiset {I : Type} [Fintype I] (c : I → UnitaryHeckeCharacterOver k) (n : I → ℤ) :
    heckeCharPoleCount (positivePartMultiset n c) = ∑ i, (n i).toNat * (if (qe (c i)).Pole then 1 else 0) := by
  rw [positivePartMultiset]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp [heckeCharPoleCount]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, polePairCount_add, ih]
    congr 1
    simp [heckeCharPoleCount, Multiset.map_nsmul, Multiset.sum_nsmul]
theorem polePairCount_positivePartMultiset_sub {I : Type} [Fintype I] (c : I → UnitaryHeckeCharacterOver k) (n : I → ℤ) :
    (heckeCharPoleCount (positivePartMultiset n c) : ℤ) - heckeCharPoleCount (positivePartMultiset (-n) c) = ∑ i, n i * (if (qe (c i)).Pole then 1 else 0) := by
  rw [polePairCount_positivePartMultiset, polePairCount_positivePartMultiset]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul]
  congr 1
  simp only [Pi.neg_apply]
  have := Int.toNat_sub_toNat_neg (n i)
  push_cast at this ⊢
  omega
theorem realizes_singleton_sub {X Y : Isob k} {π : CF k} {Θ Θ' : Ideal Zb → G → ℂ} (a : LocalLanglandsCorrespondence.Real X Θ) (b : LocalLanglandsCorrespondence.Real Y Θ') (e : X = Y + {π}) :
    LocalLanglandsCorrespondence.Real {π} fun P => Θ P - Θ' P := by
  obtain ⟨ua, Ba, ha⟩ := a
  obtain ⟨-, Bb, hb⟩ := b
  refine ⟨fun p m => ua p (by rw [e, Multiset.mem_singleton.1 m]; simp), Ba ∪ Bb, fun P hP o g hg => ?_⟩
  show Θ P g - Θ' P g = _
  rw [ha P hP (fun p m => o p (Finset.mem_union_left _ m)) g hg, hb P hP (fun p m => o p (Finset.mem_union_right _ m)) g hg, e]
  simp [satI, Multiset.map_add, Multiset.sum_add]
theorem rank_eq_of_realizes (I : In) {A : Isob k} {Θ : Ideal Zb → G → ℂ} (R : LocalLanglandsCorrespondence.Real A Θ) (c : ℂ) (h : ∀ P, P.IsMaximal → Θ P 1 = c) : (rank A : ℂ) = c := by
  obtain ⟨-, B, hB⟩ := R
  have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, s, o⟩ := ((sph_ev I A).and (LB.PrimesOverFinset₂ k B).eventually_cofinite_notMem).exists
  have o' := LB.not_mem_badPlaces_iff.1 o
  have e := hB _ (ptV k v).max o' 1 (one_mem _)
  rw [h _ (ptV k v).max, LocalLanglandsCorrespondence.pg.place_point_of_placePoint, LocalLanglandsCorrespondence.pg.deg1 _ (ptV k v).max] at e
  simp only [neg_zero, zpow_zero, Multiset.map_const', Multiset.sum_replicate, card_isobaricSatake_of_spherical I s, nsmul_eq_mul, mul_one] at e
  exact e.symm
theorem restrict_character_weil_eq_trace {n : ℕ} (ρ : Gal k →* Mat n ℂ) {P : Ideal Zb} {hP : P.IsMaximal} {g : G} (hg : g ∈ (PolarisedDeformation.pt k P hP).W) (gk : g ∈ Gal k) :
    restrictConjCharacter (PolarisedDeformation.pt k P hP).W 1 (WeilDeligneTheory.ch ρ) g = (ρ ⟨g, gk⟩).trace := by
  rw [WeilDeligneTheory.restrictConjCharacter_of_mem hg]
  simp only [inv_one, one_mul, mul_one]
  exact subgroupExtendByZero_of_mem₂ _ gk
theorem c5w (I : In) (f0 : F0) (ai : AIa) : C5w := by
  intro k _ _ bk N ρ L _ _ g t ir
  obtain ⟨σ, -, -, h2, h3⟩ := exists_fin (kron ρ (dualMatrixRep₅ ρ)) (m := N * N) (by simp)
  have tr : ∀ x, (σ x).trace = (ρ x).trace * (ρ x⁻¹).trace := fun x => by
    rw [h3]
    show (ρ x ⊗ₖ (ρ x⁻¹).transpose).trace = _
    rw [Matrix.trace_kronecker, Matrix.trace_transpose]
  have tσ : ∀ x : Gal k, (x : G) ∈ Gal L → σ x = 1 := fun x hx => h2 x (by
    show ρ x ⊗ₖ (ρ x⁻¹).transpose = 1
    rw [t x hx, t x⁻¹ (inv_mem hx)]
    simp)
  obtain ⟨I₁, _, m, c, le, R1, -⟩ := exists_brauer_decomposition_pole_count ρ g t
  obtain ⟨I₂, _, m₂, c₂, -, R2, cnt⟩ := exists_brauer_decomposition_pole_count σ g tσ
  have cnt := cnt ρ ir t tr
  have ex : ∀ i, ∃ A : Isob k, LocalLanglandsCorrespondence.Real A (c i).R := fun i => by
    haveI := (f0 k bk L g.1).2.1 (c i).K (c i).le (le i)
    obtain ⟨A, uA, W⟩ := ai k bk (c i).K (c i).le {cf (c i).χ.cusp one_pos}
      (fun π m => by rw [Multiset.mem_singleton.1 m]; exact (Hecke.unitary_iff _).2 (c i).u)
    exact ⟨A, LocalLanglandsCorrespondence.real_of_weakAutInduction I LocalLanglandsCorrespondence.M.me (c i) uA W⟩
  choose A hA using ex
  have RS := realizes_positivePartMultiset c A hA m
  have RS' := realizes_positivePartMultiset c A hA (-m)
  have W : ∀ P hP, ∀ x ∈ (PolarisedDeformation.pt k P hP).W, ∀ gk : x ∈ Gal k, RR (positivePartMultiset m c) P x - RR (positivePartMultiset (-m) c) P x = (ρ ⟨x, gk⟩).trace := fun P hP x hx gk => by
    rw [← restrict_character_weil_eq_trace ρ hx gk, ← R1 P hP]; rfl
  have ip := innerProduct_polePairCount_identity I RS RS' (Dp := positivePartMultiset m₂ c₂) (Dm := positivePartMultiset (-m₂) c₂) fun P hP x hx => by
    have gk : x ∈ Gal k := ((weil.le (PolarisedDeformation.pt k P hP)).2 hx).2
    have e : RR (positivePartMultiset m₂ c₂) P x - RR (positivePartMultiset (-m₂) c₂) P x = (σ ⟨x, gk⟩).trace := by
      rw [← restrict_character_weil_eq_trace σ hx gk, ← R2 P hP]; rfl
    rw [e, W P hP x hx gk, W P hP _ (inv_mem hx) (inv_mem gk), tr]
    rfl
  obtain ⟨π, h | h⟩ := exists_eq_add_singleton_of_innerProduct _ _ _ _ ip (by rw [polePairCount_positivePartMultiset_sub]; exact cnt)
  · have Rπ := realizes_singleton_sub RS RS' h
    have c1 : ∀ P, P.IsMaximal → (fun P => RR (positivePartMultiset m c) P - RR (positivePartMultiset (-m) c) P) P 1 = (N : ℂ) := fun P hP => by
      have := W P hP 1 (one_mem _) (one_mem _)
      refine this.trans ?_
      rw [show (⟨1, one_mem _⟩ : Gal k) = 1 from rfl, map_one, Matrix.trace_one]
      simp
    have rk := rank_eq_of_realizes I Rπ _ c1
    refine ⟨π, ?_, Rπ.1, ?_⟩
    · simpa [rank] using rk
    · obtain ⟨-, B, hB⟩ := Rπ
      refine ⟨B, fun P hP o x hx => ?_⟩
      rw [← hB P hP o x hx]
      exact (congrFun (R1 P hP) x).symm
  · exfalso
    have Rπ := realizes_singleton_sub RS' RS h
    have c1 : ∀ P, P.IsMaximal → (fun P => RR (positivePartMultiset (-m) c) P - RR (positivePartMultiset m c) P) P 1 = -(N : ℂ) := fun P hP => by
      have := W P hP 1 (one_mem _) (one_mem _)
      rw [show (⟨1, one_mem _⟩ : Gal k) = 1 from rfl, map_one, Matrix.trace_one] at this
      simp only [Fintype.card_fin] at this
      show RR (positivePartMultiset (-m) c) P 1 - RR (positivePartMultiset m c) P 1 = -(N : ℂ)
      linear_combination -this
    have rk := rank_eq_of_realizes I Rπ _ c1
    have : ((π.rk + N : ℕ) : ℂ) = 0 := by
      push_cast
      have : (rank ({π} : Isob k) : ℂ) = π.rk := by simp [rank]
      rw [← this, rk]; ring
    have h0 : π.rk + N = 0 := Nat.cast_eq_zero.1 this
    have h1 : 0 < π.rk := π.2
    omega
theorem c5k (V : LocalLanglandsCorrespondence.VirtualInductionSum) (h : C5w) : TotallyRealFunctoriality.C5k := by
  intro k _ _ bk N ρ L _ _ g t ir
  obtain ⟨π, rk, R⟩ := h k bk N ρ L g t ir
  obtain ⟨I, _, m, c, -, R1, -⟩ := exists_brauer_decomposition_pole_count ρ g t
  refine ⟨π, R.1 π (Multiset.mem_singleton_self _), rk, fun P hP => ?_⟩
  obtain ⟨u, B, hB⟩ := R
  have key := V k bk {π} (positivePartMultiset m c) (positivePartMultiset (-m) c) ⟨u, B, fun P hP o x hx => by
    rw [← hB P hP o x hx]
    exact congrFun (R1 P hP) x⟩ P hP
  have e := eq_sub_of_add_eq key
  rw [R1 P hP] at e
  refine e.trans (funext fun x => ?_)
  by_cases hx : x ∈ (PolarisedDeformation.pt k P hP).W
  · have gk : x ∈ Gal k := ((weil.le (PolarisedDeformation.pt k P hP)).2 hx).2
    rw [restrict_character_weil_eq_trace ρ hx gk, TotallyRealFunctoriality.trW, dif_pos ⟨hx, gk⟩]
    rfl
  · rw [WeilDeligneTheory.restrictConjCharacter_of_not_mem hx, TotallyRealFunctoriality.trW, dif_neg fun a => hx a.1]
end CMBaseChange
