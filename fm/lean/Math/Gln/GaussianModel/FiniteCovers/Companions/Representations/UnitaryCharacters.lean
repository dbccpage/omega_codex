import Gln.GaussianModel.FiniteCovers.Companions.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Assembly.CommonExtension
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Calculus
import Gln.GaussianModel.LanglandsGroup.Group.LieQuotients

namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Reps
open GaussianFoundations GaussianFoundations.SlidingFunctions Systems Packets Filter Topology

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : Tower D Z}
  {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {a : ℤ} {φ ψ : Z → ℂ} {u χ : GalQ → ℂ}

instance earlier (S : Stage L Z) : Earlier S.T := by
  obtain ⟨_, M, h⟩ := S.ground.finally_all S.ground.finally_forall_returns_of_recurs
  have := S.ground.large
  have := S.ground.readings
  exact {
    lead ℓ _ := exists_lead L ℓ
    space c _ i := have := ladder S.T c i; inferInstance
    coherence c M i _ p := have := ladder S.T c i; S.T.hasCoherence c M p
    means c _ i := have := ladder S.T c i; inferInstance
    every c M i _ := have := ladder S.T c i; have B : SlidingFunctions.Frame M := Classical.arbitrary _; have := box_theorem S.T c B; S.T.everyPrime c B
    recurrentFamilyOfRecurs o _ r := h _ _ (LanglandsGroupTheory.IsAbsolute.le (N := S.E.toCover) S.absolute M) _ _ _ _ _ _ o r }

theorem tendsto_pos : Tendsto Z.pos (cofiniteFrobeniusFilter T) atTop := tendsto_atTop.2 fun B => eventually_frobs.2 <| by
  have : Tendsto (fun p : Nat.Primes => Real.log p) cofinite atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp (Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite)
  exact (this.eventually_ge_atTop B).mono fun p l z c => pos_of_inClass c ▸ l

theorem eq_zero_of_weights {φ : ℤ → Z → ℂ} (per : ∀ w, φ w ∈ periodic Z) (s : Finset ℤ) (h : ∀ᶠ z in cofiniteFrobeniusFilter T, ∑ w ∈ s, size w z * φ w z = 0) :
    ∀ w ∈ s, φ w = 0 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s lt ih =>
  simp only [Finset.sum_insert fun m => (lt a m).false] at h
  have : φ a = 0 := funext fun z => by
    obtain ⟨f, le, _, -, lim⟩ := exists_approach T z
    have (w) (m : w ∈ s) : Tendsto (fun z : Z => size w z / size a z) f (𝓝 0) := by
      have : ((w - a) / 2 : ℝ) < 0 := by linarith [Int.cast_lt (R := ℝ) |>.2 (lt w m)]
      refine (Real.tendsto_exp_atBot.comp ((tendsto_pos.mono_left le).const_mul_atTop_of_neg this)).congr fun z => ?_
      simp only [size, Function.comp, ← Real.exp_sub]; ring_nf
    have := (lim _ (per a)).add (tendsto_finsetSum s fun w m => (this w m).ofReal.mul (lim _ (per w)))
    simpa using tendsto_nhds_unique_of_eventuallyEq this (tendsto_const_nhds (x := 0)) <| (h.filter_mono le).mono fun z e => by
      simpa [add_div, Finset.sum_div, div_mul_eq_mul_div] using congrArg (· / (size a z : ℂ)) e
  exact Finset.forall_mem_insert .. |>.2 ⟨this, ih (by simpa [this] using h)⟩

theorem eq_sum_of_weights {I : Type} [Fintype I] {w : I → ℤ} {ψ : I → Z → ℂ} (per : φ ∈ periodic Z) (all : ∀ i, ψ i ∈ periodic Z)
    (h : ∀ᶠ z in cofiniteFrobeniusFilter T, size a z * φ z = ∑ i, size (w i) z * ψ i z) : φ = ∑ i with w i = a, ψ i := by
  have := eq_zero_of_weights (T := T) (φ := fun v => (if v = a then φ else 0) - ∑ i with w i = v, ψ i)
    (fun v => sub_mem (by split_ifs; exacts [per, zero_mem _]) (sum_mem fun i _ => all i)) (insert a (Finset.univ.image w)) (h.mono fun z e => ?_) a (by simp)
  · simpa [sub_eq_zero] using this
  simp only [Pi.sub_apply, ite_apply, Pi.zero_apply, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_insert_self, ↓reduceIte]
  rw [sub_eq_zero, e, ← Finset.sum_fiberwise_of_maps_to (g := w) (t := insert a (Finset.univ.image w)) (by simp)]
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i m => by rw [(Finset.mem_filter.1 m).2]

theorem mem_of_mem_span {G : Type} [Group G] {H : Subgroup G} {f u : G → ℂ} {s : Set (G → ℂ)} (irr : ∀ v ∈ s, IsIrr H v) (c : IsChar H f)
    (span : f ∈ Submodule.span ℂ s) (m : u ∈ pieces H f) : u ∈ s := by
  by_contra no
  have : coefs H f u = 0 := Submodule.span_le (p := (Finsupp.lapply u ∘ₗ coefs H).ker).2
    (fun v i => by simp [coefs_irr (irr v i), ne_of_mem_of_not_mem i no]) span
  rw [← c.sum_parts] at this
  simp only [← Nat.cast_smul_eq_nsmul ℂ] at this
  rw [coefs_sum fun _ i => isIrr_of_mem (mem_parts.1 i)] at this
  simp [m, mult_eq_zero] at this

variable (k) in
theorem restrict_mem_span (h : χ ∈ motives ι) : unit k.fixingSubgroup * χ ∈ Submodule.span ℂ {u | IsMotive ι k.fixingSubgroup u} := by
  refine Submodule.span_le (p := .comap (.mulLeft ℂ (unit k.fixingSubgroup)) (.span ℂ {u | IsMotive ι k.fixingSubgroup u})).2 ?_ h
  rintro χ ⟨S, U, e⟩
  have le : k.fixingSubgroup ≤ (⊥ : IntermediateField ℚ Qbar).fixingSubgroup := by simp
  obtain rfl : U.char = χ := char_eq (by simp) e
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, ← (U.isMotive.isChar.restrict le).sum_pieces]
  exact multiset_sum_mem _ fun v m => Submodule.subset_span (U.isMotive.of_restrict le k.fixingSubgroup_isOpen m)

theorem exists_system (s : Multiset (GalQ → ℂ)) (h : ∀ u ∈ s, IsMotive ι k.fixingSubgroup u) :
    ∃ (V : System k ℓ) (t : Multiset (Motive V ι)), t.map (·.char) = s := by
  classical
  choose! f sys m using h
  obtain ⟨V, e⟩ := (IsSystem.sum (s := s.toFinset) k.fixingSubgroup_isOpen fun u i => sys u (Multiset.mem_toFinset.1 i)).exists_system rfl
  have (u) (i : u ∈ s) : ∃ U : Motive V ι, U.char = u := Links.mem_pieces.1 <| by
    rw [e, Systems.pieces_sum fun u i => (sys u (Multiset.mem_toFinset.1 i)).isChar]
    exact Multiset.mem_sum.2 ⟨u, Multiset.mem_toFinset.2 i, m u i⟩
  choose U e using this
  exact ⟨V, s.pmap U fun _ => id, by simp [Multiset.map_pmap, e, Multiset.pmap_eq_map]⟩

variable (S : Stage L Z)

theorem exists_partner (h : IsMotive ι k.fixingSubgroup u) : ∃ w ψ, OfWeight u w ∧ IsPartner S.T k.fixingSubgroup w u ψ := by
  obtain ⟨i, _, _⟩ := S.ground.sections
  have := i.facts
  obtain ⟨w, -, wt⟩ := PureMotives.exists_weight h
  exact ⟨w, (exists_isPartner S.T h wt).imp fun _ p => ⟨wt, p⟩⟩

variable {S}

theorem exists_motive (c : IsChar (pre S.T k.fixingSubgroup) φ) (per : φ ∈ periodic Z) (mot : χ ∈ motives ι)
    (h : ∀ᶠ z in cofiniteFrobeniusFilter S.T, z ∈ pre S.T k.fixingSubgroup → size a z * φ z = χ (S.T.galois z)) (m : ψ ∈ pieces (pre S.T k.fixingSubgroup) φ) :
    ∃ u, IsMotive ι k.fixingSubgroup u ∧ OfWeight u a ∧ Matches S.T a u ψ := by
  obtain ⟨n, b, u, e⟩ := Submodule.mem_span_set'.1 (restrict_mem_span k mot)
  choose w π wt p using fun i => exists_partner S (u i).2
  have := eq_sum_of_weights (T := S.T) (a := a) (w := w) per (fun i => Submodule.smul_mem _ (b i) (p i).periodic) <| by
    filter_upwards [h, eventually_all.2 fun i => (p i).agrees] with z h agree
    replace agree (i) := pow_one z ▸ agree i 1
    replace e := congrFun e (S.T.galois z)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (b _), ← agree] at e ⊢
    by_cases i : S.T.galois z ∈ k.fixingSubgroup
    · rw [e, h i, Pi.mul_apply, unit_of_mem i, one_mul]
    · rw [e, c.eq_zero i, Pi.mul_apply, unit_of_notMem i, mul_zero, zero_mul]
  obtain ⟨i, rfl, rfl⟩ := mem_of_mem_span (s := π '' {i | w i = a}) (Set.forall_mem_image.2 fun i _ => (p i).unitary.isIrr) c
    (this ▸ sum_mem fun i m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, (Finset.mem_filter.1 m).2, rfl⟩)) m
  exact ⟨_, (u i).2, wt i, (p i).agrees⟩

end FiniteCoverTheory.FrobeniusIntegralMatrices.Reps
