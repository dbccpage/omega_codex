import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Measures

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open Multiplicative ProPGrothendieck.MeasureValuedCocycles PadicInt
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
theorem exists_filtration_pr_eq_sub [Pf P] (A : FreePair₂ p P) : ∃ Λ : Fil A, ∀ j k (φ : LC p j k) (Ψ : P → ZMod (p ^ k)), IsDegreeBelow A.N (j + 1) Ψ → (∀ t, A.sy j Ψ t = φ t) → ∀ f ∈ Λ.F j, Λ.pr j f k φ = Ψ f - Ψ 1 := by
  obtain ⟨hA, hB, hS, hC, hD, hF⟩ : MeasureValuedCocycles.ProPGroupAuxiliaryProperty ∧ MeasureValuedCocycles.FreePairDifferenceLemma ∧ PS ∧ TestFunctionRealization ∧ FreePairDegreeLemma ∧ DegreeFiltrationProperties := ⟨measure_product_lemma_two_holds, measure_product_lemma_three_holds, measure_product_lemma_eight_holds, measure_product_lemma_four_holds, measure_product_lemma_five_holds, measure_product_lemma_six_holds⟩
  choose Φ hΦ hs using hC p P A
  choose H hH using fun j => (hF p P A.N j).2.1
  have mem : ∀ j f, f ∈ H j ↔ f ∈ DegreeFiltrationSet p A.N j := fun j f => by rw [← hH]; rfl
  have key : ∀ j k (φ : LC p j k) (Ψ : P → ZMod (p ^ k)), IsDegreeBelow A.N (j + 1) Ψ → (∀ t, A.sy j Ψ t = φ t) →
      ∀ f ∈ H j, Φ j k φ f - Φ j k φ 1 = Ψ f - Ψ 1 := by
    intro j k φ Ψ h1 h2 f hf
    have h3 := hB p P A _ j _ (Dg_sub₂ (hΦ j k φ) h1) (fun t => by
      have := iteratedDifference_sub₇ (List.ofFn fun i => A.Y (t i) 1) (Φ j k φ) Ψ 1
      have e1 := hs j k φ t
      have e2 := h2 t
      unfold FreePair₂.sy at *
      rw [this, e1, e2, sub_self])
    have h4 := ((mem j f).1 hf).2 k _ h3
    linear_combination h4
  have hNn : A.N.Normal := MonoidHom.normal_ker _
  refine ⟨{ F := H, pr := fun j f k φ => Φ j k φ f - Φ j k φ 1, one := ?_, zero := ?_, anti := ?_, cl := ?_, no := ?_
            comm := ?_, sep := ?_, lc := ?_, mul := ?_, ms := ?_, ker := ?_, en := ?_ }, key⟩
  · ext f
    rw [mem]
    refine ⟨fun h => h.1, fun h => ⟨h, fun k Ψ hΨ => ?_⟩⟩
    have := hΨ.2 [f] rfl (by simpa using h) 1 A.N.one_mem
    change Ψ (1 * f) - Ψ 1 = 0 at this
    rwa [one_mul, sub_eq_zero] at this
  · ext f
    rw [mem]
    refine ⟨fun h => h.1, fun h => ⟨h, fun k Ψ hΨ => ?_⟩⟩
    exact (hΨ.2 [] rfl (by simp) f h).trans (hΨ.2 [] rfl (by simp) 1 A.N.one_mem).symm
  · intro j f hf
    exact (mem j f).2 ((hF p P A.N j).2.2.1 ((mem _ f).1 hf))
  · intro j
    rw [hH]
    have : DegreeFiltrationSet p A.N j = (fun f => toAdd (A.ex f)) ⁻¹' {0} ∩ ⋂ k, ⋂ Ψ : P → ZMod (p ^ k), ⋂ _ : IsDegreeBelow A.N j Ψ, {f | Ψ f = Ψ 1} := by
      ext f
      simp only [DegreeFiltrationSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      rfl
    rw [this]
    refine (isClosed_singleton.preimage (continuous_toAdd.comp A.ex.continuous_toFun)).inter ?_
    exact isClosed_iInter fun k => isClosed_iInter fun Ψ => isClosed_iInter fun h => h.1.isClosed_fiber _
  · intro j
    refine ⟨fun f hf g => (mem j _).2 ?_⟩
    refine (hF p P A.N j).2.2.2.2 (MulAut.conj g).toMonoidHom ?_ (fun f hf => hNn.conj_mem f hf g) f ((mem j f).1 hf)
    change Continuous fun f => g * f * g⁻¹
    fun_prop
  · intro j g hg f hf
    exact (mem _ _).2 ((hF p P A.N j).2.2.2.1 g hg f ((mem j f).1 hf))
  · intro f hf
    by_contra h
    obtain ⟨j, Ψ, h1, h2⟩ := hA p P A.free.1 f h
    exact h2 (((mem j f).1 (hf j)).2 1 Ψ ⟨h1.1, fun l hl _ g _ => h1.2 l hl (fun _ _ => trivial) g trivial⟩)
  · intro j k φ
    exact (hΦ j k φ).1.comp fun a => a - Φ j k φ 1
  · intro j k φ f hf g hg
    have := ((hF p P A.N j).1 g ((mem j g).1 hg) k _ (hΦ j k φ) f ((mem j f).1 hf).1).1
    linear_combination this
  · intro j f hf
    refine ⟨fun k φ ψ => ?_, fun k k' θ φ ψ h => ?_⟩
    · have := key j k (φ + ψ) _ (Dg_add₃ (hΦ j k φ) (hΦ j k ψ)) (fun t => by
        have e1 := hs j k φ t
        have e2 := hs j k ψ t
        unfold FreePair₂.sy at *
        rw [iteratedDifference_add₅, e1, e2]; rfl) f hf
      linear_combination this
    · have := key j k' ψ _ (Dg_map₂ θ (hΦ j k φ)) (fun t => by
        have e1 := hs j k φ t
        unfold FreePair₂.sy at *
        rw [iteratedDifference_map₂, e1, h]) f hf
      rw [map_sub]
      exact this
  · intro j f hf
    refine ⟨fun h k φ => sub_eq_zero.2 (((mem _ f).1 h).2 k _ (hΦ j k φ)), fun h => (mem _ f).2 ⟨((mem j f).1 hf).1, fun k Ψ hΨ => ?_⟩⟩
    have := key j k ⟨A.sy j Ψ, hS p P A _ j Ψ hΨ.1⟩ Ψ hΨ (fun _ => rfl) f hf
    exact sub_eq_zero.1 (this.symm.trans (h k _))
  · intro σ b τ h j f hf
    refine ⟨(mem j _).2 ((hF p P A.N j).2.2.2.2 σ h.1 h.2.1 f ((mem j f).1 hf)), fun k φ ψ hT => ?_⟩
    obtain ⟨h1, h2⟩ := hD p P A j k (Φ j k φ) σ b τ h (hΦ j k φ)
    have := key j k ψ _ h1 (fun t => by rw [h2, hs, hT]) f hf
    rw [this]
    simp
section
variable {R : Type} [CommRing R] {N : Subgroup P}
omit [TopologicalSpace P] in
theorem localGaloisElements_congr {Φ Ψ : P → R} (h : ∀ g ∈ N, Φ g = Ψ g) (l : List P) (hl : ∀ k ∈ l, k ∈ N) : ∀ g ∈ N, MeasureValuedCocycles.IteratedDifference₃ l Φ g = MeasureValuedCocycles.IteratedDifference₃ l Ψ g := by
  induction l with
  | nil => exact h
  | cons k l ih => exact fun g m => congrArg₂ (· - ·) (ih (fun a b => hl a (.tail _ b)) _ (mul_mem m (hl k (.head _)))) (ih (fun a b => hl a (.tail _ b)) g m)
theorem degree_succ_additive_mul [Pf P] {σ : P → R} (c : IsLocallyConstant σ) (a : ∀ g ∈ N, ∀ k ∈ N, σ (g * k) = σ g + σ k) (j : ℕ) : ∀ Φ, IsDegreeBelow N j Φ → IsDegreeBelow N (j + 1) fun g => σ g * Φ g := by
  induction j with
  | zero => exact fun Φ h => ⟨c.mul h.1, fun l _ m g n => (localGaloisElements_congr (Ψ := fun g => (0 : R →+ R) (Φ g)) (fun g n => mul_eq_zero_of_right _ (h.2 [] rfl (by simp) g n)) l m g n).trans (iteratedDifference_map₂ _ _ _ _)⟩
  | succ j ih =>
    refine fun Φ h => ⟨c.mul h.1, fun l e m g n => ?_⟩
    obtain ⟨l, k, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left (by rintro rfl; simp at e)
    have km := m k (by simp)
    have d : IsDegreeBelow N j fun g => Φ (g * k) - Φ g := ⟨(h.1.comp_continuous (continuous_mul_const k)).sub h.1, fun l e m g n =>
      (congrFun List.foldr_append g).symm.trans (h.2 (l ++ [k]) (by simp [e]) (by simpa [or_imp, forall_and, km] using m) g n)⟩
    have d' : IsDegreeBelow N (j + 1) fun g => Φ (g * k) - Φ g := ⟨d.1, fun l e m g n => by
      obtain _ | ⟨b, l⟩ := l
      · simp at e
      exact sub_eq_zero.2 ((d.2 l (by simpa using e) (fun a b => m a (.tail _ b)) _ (mul_mem n (m b (.head _)))).trans (d.2 l (by simpa using e) (fun a b => m a (.tail _ b)) g n).symm)⟩
    have m' : ∀ b ∈ l, b ∈ N := fun b u => m b (by simp [u])
    exact (congrFun List.foldr_append g).trans ((localGaloisElements_congr (fun g n => by simp [a g n k km]; ring) l m' g n).trans
      ((Dg_add₃ (ih _ d) (Dg_map₂ (.mulLeft (σ k)) (Dg_add₃ d' h))).2 l (by simpa using e) m' g n))
omit [TopologicalSpace P] in
theorem localGaloisElements_replicate_eq_fwdDiff {Φ : P → R} {F : R → R} {y : P} (h : ∀ i : ℕ, Φ (y ^ i) = F i) (n : ℕ) : ∀ i : ℕ, MeasureValuedCocycles.IteratedDifference₃ (List.replicate n y) Φ (y ^ i) = (fwdDiff 1)^[n] F i := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun i => by rw [Function.iterate_succ_apply', fwdDiff, ← ih, ← Nat.cast_succ, ← ih, pow_succ]; rfl
end
theorem exists_integral_against_measure (j : ℕ) : ∃ J : (∀ k, LC p j k → ZMod (p ^ k)) → C(Fin j → ℤ_[p], ℤ_[p]) → ℤ_[p], ∀ a, IsPadicMeasure a → ∀ Φ, (∀ k, toZModPow k (J a Φ) = a k (reduceContinuousFunction Φ.2 k)) ∧ ∀ b, J a (b • Φ) = b * J a Φ := by
  choose! J h using fun a (Φ : C(Fin j → ℤ_[p], ℤ_[p])) ha => (existsUnique_isMeasureIntegral Φ.2 a ha).exists
  have e := fun a ha Φ k => (h a Φ ha k (reduceContinuousFunction Φ.2 k) fun _ => rfl).symm
  exact ⟨J, fun a ha Φ => ⟨e a ha Φ, fun b => padicInt_ext_toZModPow fun k => by
    rw [map_mul, e a ha, e a ha]; exact ha.2 k k (.mulLeft _) _ _ fun t => map_mul (toZModPow k) _ _⟩⟩
def enL {j k : ℕ} (φ : LC p j k) : C(Fin j → ℤ_[p], ℤ_[p]) := ⟨fun t => (φ t).val, (φ.2.comp fun a => ((a.val : ℕ) : ℤ_[p])).continuous⟩
theorem reduction_lift_eq {j k : ℕ} (φ : LC p j k) : reduceContinuousFunction (enL φ).2 k = φ := LocallyConstant.ext fun _ => (map_natCast (toZModPow k) _).trans (ZMod.natCast_zmod_val _)
variable [Pf P] {A : FreePair₂ p P} {Λ : Fil A} (key : ∀ j k (φ : LC p j k) (Ψ : P → ZMod (p ^ k)), IsDegreeBelow A.N (j + 1) Ψ → (∀ t, A.sy j Ψ t = φ t) → ∀ f ∈ Λ.F j, Λ.pr j f k φ = Ψ f - Ψ 1)
omit [Pf P] in
theorem Y_mem_N (t b) : A.Y t b ∈ A.N := show A.ex _ = 1 by simp [FreePair₂.Y, A.xy]
include key
theorem pr_Y_eq_apply_const (t k φ) : Λ.pr 1 (A.Y t 1) k φ = φ fun _ => t := by
  obtain ⟨Ψ, a, b⟩ := measure_product_lemma_four_holds p P A 1 k φ
  rw [key _ _ _ _ a b _ (Λ.one.ge (Y_mem_N t 1)), ← b]; simp [FreePair₂.sy, MeasureValuedCocycles.IteratedDifference₃]
theorem mem_filtration_succ_of_commutator_pr_eq_zero {j : ℕ} {f : P} (m : f ∈ Λ.F (j + 1)) (c : f ∈ ⁅A.N, A.N⁆.topologicalClosure) (h : ∀ k (φ : LC p (j + 1) k), (∀ t, φ (fun _ => t) = 0) → Λ.pr _ f k φ = 0) : f ∈ Λ.F (j + 2) := by
  obtain ⟨J, hJ⟩ := exists_integral_against_measure (p := p) (j + 1)
  have ms := Λ.ms _ f m
  refine (Λ.ker _ f m).2 fun k φ => ?_
  rw [← reduction_lift_eq φ, ← (hJ _ ms _).1, (mul_eq_zero.1 (((hJ _ ms _).2 (j + 1).factorial).symm.trans (padicInt_ext_toZModPow fun k => ?_))).resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), map_zero]
  have ad : ∀ ψ, ∀ g ∈ A.N, ∀ g' ∈ A.N, Λ.pr 1 (g * g') k ψ = _ := Λ.one ▸ Λ.mul 1 k
  have z : ∀ ψ, ∀ g ∈ ⁅A.N, A.N⁆.topologicalClosure, Λ.pr 1 g k ψ = 0 := fun ψ g u =>
    have := Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun a b c d => Λ.comm 1 a b c (Λ.one.ge d)) (Λ.cl 2) u
    (Λ.ker 1 g (Λ.anti 1 this)).1 this k ψ
  let ψ : LC p 1 k := (reduceContinuousFunction (enL φ).2 k).comap ⟨fun t _ => t 0, by fun_prop⟩
  have d : IsDegreeBelow A.N (j + 1 + 1) fun g => Λ.pr 1 g k ψ * Λ.pr 1 g k 1 ^ j := degree_succ_additive_mul (Λ.lc _ _ _) (ad _) _ _ (by
    clear * - ad
    induction j with
    | zero => exact ⟨(Λ.lc _ _ _).comp (· ^ 0), fun l e _ g _ => by obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 e; simp [MeasureValuedCocycles.IteratedDifference₃]⟩
    | succ j ih => simpa only [pow_succ'] using degree_succ_additive_mul (Λ.lc _ _ _) (ad _) _ _ ih)
  let s : LC p (j + 1) k := ⟨_, measure_product_lemma_eight_holds p P A _ (j + 1) _ d.1⟩
  rw [(hJ _ ms _).1, ← sub_add_cancel (reduceContinuousFunction _ k) s, ms.1, h, key _ _ s _ d (fun _ => rfl) f m, z _ f c, z _ 1 (one_mem _)]
  · simp
  intro t
  have pw : ∀ ψ (i : ℕ), Λ.pr 1 (A.Y t 1 ^ i) k ψ = i * ψ fun _ => t := fun ψ i => by
    induction i with
    | zero => simp [z _ 1 (one_mem _)]
    | succ i ih => rw [pow_succ, ad _ _ (pow_mem (Y_mem_N t 1) i) _ (Y_mem_N t 1), ih, pr_Y_eq_apply_const key]; push_cast; ring
  have := localGaloisElements_replicate_eq_fwdDiff (Φ := fun g => Λ.pr 1 g k ψ * Λ.pr 1 g k 1 ^ j) (F := (ψ fun _ => t) • fun r => r ^ (j + 1)) (y := A.Y t 1) (fun i => by simp [pw]; ring) (j + 1) 0
  rw [fwdDiff_iter_const_smul, fwdDiff_iter_eq_factorial, pow_zero, ← List.ofFn_const] at this
  exact sub_eq_zero.2 (((map_mul (toZModPow k) _ _).trans (by rw [map_natCast, mul_comm]; rfl)).trans this.symm)
omit key
theorem exists_affine_action_of_isConj (σ : P →* P) (c : Continuous σ) (u : ℤ_[p]) (h : IsConj (A.x (ofAdd u)) (σ (A.x (ofAdd 1)))) (h' : IsConj (A.y (ofAdd u)) (σ (A.y (ofAdd 1)))) : ∃ κ, A.ActsOnConjugateGenerators σ u fun t => u * t + κ := by
  obtain ⟨q, h⟩ := isConj_iff.1 h
  obtain ⟨r, h'⟩ := isConj_iff.1 h'
  have e := continuous_hom_ext_of_topological_generators A.gen (A.ex.toMonoidHom.comp σ) ((AddMonoidHom.mulLeft u).toMultiplicative.comp A.ex.toMonoidHom) (A.ex.continuous.comp c) ((continuous_const_mul u).comp A.ex.continuous) (by
    rintro _ (rfl | rfl) <;> simp [← h, ← h', A.xx, A.xy])
  refine ⟨(A.ex r).toAdd, c, fun f m => (DFunLike.congr_fun e f).trans (by rw [MonoidHom.comp_apply, show A.ex.toMonoidHom f = 1 from m, map_one]), fun t =>
    ⟨q * A.x (ofAdd (u * t)) * q⁻¹ * r * (A.x (ofAdd (u * t + (A.ex r).toAdd)))⁻¹, show A.ex _ = 1 by simp [A.xx], ?_⟩⟩
  rw [FreePair₂.Y, FreePair₂.Y, map_mul, map_mul, map_inv, map_apply_ofAdd_eq_conj_of_one _ _ σ c u q h.symm, ← h']; group
end ProPGrothendieck.FourPuncturedLine
