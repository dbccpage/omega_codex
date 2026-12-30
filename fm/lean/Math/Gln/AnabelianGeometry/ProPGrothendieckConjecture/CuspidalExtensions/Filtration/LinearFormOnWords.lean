import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.LeadingTerms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.Antisymmetry
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Measures.ReductionOfFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.ScaledTestFunction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.Basic

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical

variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F Y : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] {A : FilledCuspSurfaceGroup p g n P F} (Λ : KernelMeasureFiltration A)

def wordLinearForm (Φ : List Y → ℤ_[p]) : FreeAlgebra ℤ_[p] Y →ₗ[ℤ_[p]] ℤ_[p] := (FreeAlgebra.basisFreeMonoid ℤ_[p] Y).constr ℤ_[p] fun w => Φ w.toList
theorem basisFreeMonoid_ofList_eq_prod (l : List Y) : FreeAlgebra.basisFreeMonoid ℤ_[p] Y (FreeMonoid.ofList l) = (l.map (FreeAlgebra.ι ℤ_[p])).prod := by
  simp [FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
theorem wordLinearForm_prod_map (Φ : List Y → ℤ_[p]) (l : List Y) : wordLinearForm Φ (l.map (FreeAlgebra.ι ℤ_[p])).prod = Φ l := by
  rw [← basisFreeMonoid_ofList_eq_prod, wordLinearForm, Module.Basis.constr_basis]; rfl
theorem wordLinearForm_commutator_generator (Φ : List Y → ℤ_[p]) (y : Y) (a : FreeAlgebra ℤ_[p] Y) :
    wordLinearForm Φ (a * FreeAlgebra.ι ℤ_[p] y - FreeAlgebra.ι ℤ_[p] y * a) = wordLinearForm (fun l => Φ (l ++ [y]) - Φ (y :: l)) a := by
  suffices h : wordLinearForm Φ ∘ₗ (LinearMap.mulRight ℤ_[p] (FreeAlgebra.ι ℤ_[p] y) - LinearMap.mulLeft ℤ_[p] (FreeAlgebra.ι ℤ_[p] y)) = wordLinearForm fun l => Φ (l ++ [y]) - Φ (y :: l) by
    rw [← h, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  refine (FreeAlgebra.basisFreeMonoid ℤ_[p] Y).ext fun w => ?_
  obtain ⟨l, rfl⟩ := FreeMonoid.ofList.surjective w
  rw [basisFreeMonoid_ofList_eq_prod, wordLinearForm_prod_map, ← wordLinearForm_prod_map Φ, ← wordLinearForm_prod_map Φ]
  simp
def leftNormedBracketTuple {j : ℕ} (t : Fin (j + 1) → Y) : FreeAlgebra ℤ_[p] Y :=
  (List.ofFn fun i : Fin j => FreeAlgebra.ι ℤ_[p] (t i.succ)).foldl (fun a b => a * b - b * a) (FreeAlgebra.ι ℤ_[p] (t 0))
theorem leftNormedBracketTuple_succ {j : ℕ} (t : Fin (j + 2) → Y) : leftNormedBracketTuple (p := p) t = leftNormedBracketTuple (Fin.init t) * FreeAlgebra.ι ℤ_[p] (t (Fin.last _)) - FreeAlgebra.ι ℤ_[p] (t (Fin.last _)) * leftNormedBracketTuple (Fin.init t) := by
  rw [leftNormedBracketTuple, List.ofFn_succ_last, List.foldl_append]; rfl

theorem exists_leadingMeasure_eq_leftNormedBracket (h2 : Λ.J2) (π : F → Y) (hπ : Function.Surjective π) (j : ℕ) (t : Fin (j + 1) → Y) : ∃ f ∈ Λ.H (j + 1),
    (∀ k (Φ : List Y → ℤ_[p]) (φ : LocallyConstant _ (ZMod (p ^ k))), (∀ s, φ s = PadicInt.toZModPow k (Φ (List.ofFn (π ∘ s)))) →
      Λ.pr (j + 1) f k φ = PadicInt.toZModPow k (wordLinearForm Φ (leftNormedBracketTuple t))) ∧ (0 < j → ∃ q, ∃ γ ∈ Λ.H j, f = q * (γ * A.c 1 * γ⁻¹ * (A.c 1)⁻¹) * q⁻¹) := by
  obtain ⟨q, hq⟩ := (hπ.comp A.onto) (t (Fin.last _))
  have T : ∀ {i k} (x : F) (φ : LocallyConstant (Fin i → F) (ZMod (p ^ k))), IsScaledPullback 1 (x • ·) φ (gsT 1 _ (continuous_const_smul x) φ) := fun _ _ _ => rfl
  induction j generalizing q with
  | zero =>
    have c1 : A.c 1 ∈ Λ.H 1 := Λ.one.ge (map_lastCusp_eq_one A 1)
    refine ⟨_, (Λ.no _).conj_mem _ c1 q, fun k Φ φ h => ?_, fun h => absurd h (lt_irrefl _)⟩
    rw [filtration_pr_conj₂ Λ _ _ _ _ _ _ c1 (T _ _), Λ.pt, scaledTestFunction_apply, h, ← wordLinearForm_prod_map Φ]
    simp [leftNormedBracketTuple, show π (A.φ q) = t 0 from hq]
  | succ j ih =>
    obtain ⟨q', hq'⟩ := (hπ.comp A.onto) (Fin.init t (Fin.last _))
    obtain ⟨f, hf, h1, -⟩ := ih (Fin.init t) q' hq'
    have m1 := (Λ.no _).conj_mem _ hf q⁻¹
    have m2 : q⁻¹ * f * q⁻¹⁻¹ * A.c 1 * (q⁻¹ * f * q⁻¹⁻¹)⁻¹ * (A.c 1)⁻¹ ∈ Λ.H (j + 2) := by
      have := inv_mem (Λ.comm _ _ (map_lastCusp_eq_one A 1) _ m1)
      simpa [mul_assoc] using this
    refine ⟨_, (Λ.no _).conj_mem _ m2 q, fun k Φ φ h => ?_, fun _ => ⟨q, _, m1, rfl⟩⟩
    let φ' := gsT 1 _ (continuous_const_smul (A.φ q)) φ
    rw [filtration_pr_conj₂ Λ _ _ _ _ _ _ m2 (T _ _), h2 j _ m1 1 k φ' (φ'.comap ⟨fun t => Fin.snoc t 1, by fun_prop⟩ - φ'.comap ⟨fun t => Fin.cons 1 t, by fun_prop⟩) fun _ => rfl,
      filtration_pr_conj₂ Λ _ _ _ _ _ _ hf (T _ _), map_one, one_mul, leftNormedBracketTuple_succ, wordLinearForm_commutator_generator]
    refine h1 _ _ _ fun s => ?_
    change _ * (_ * φ _ - _ * φ _) = _
    simp only [map_one, one_mul, h, map_sub]
    congr 3
    · rw [List.ofFn_succ_last]; simp [← hq, Function.comp_def]
    · rw [List.ofFn_succ]; simp [← hq, Function.comp_def]

theorem exists_mem_filtration_leadingMeasure_eq_of_limit (re : ShuffleVanishingIsLieForm) {i j : ℕ} (m : TestFunctionFunctional p (Fin (i + 1) → F)) (hm : IsPadicMeasure₂ m) (hp : KillsShuffles m)
    (R : ∀ k, LocallyConstant (Fin (i + 1) → F) (ZMod (p ^ k)) → LocallyConstant (Fin j → F) (ZMod (p ^ k)) → Prop)
    (H : ∀ (Y : Type) (π : F → Y), Function.Surjective π → ∀ t : Fin (i + 1) → Y, ∃ f ∈ Λ.H j, ∀ k (Φ : List Y → ℤ_[p]) φ ψ, R k φ ψ →
      (∀ s, φ s = PadicInt.toZModPow k (Φ (List.ofFn (π ∘ s)))) → Λ.pr j f k ψ = PadicInt.toZModPow k (wordLinearForm Φ (leftNormedBracketTuple t))) :
    ∃ f ∈ Λ.H j, ∀ k φ ψ, R k φ ψ → Λ.pr j f k ψ = m k φ := by
  by_contra! c
  obtain ⟨⟨N, Q⟩, hQ⟩ := (Λ.cl j).isCompact.elim_directed_cover (fun a : ℕ × DiscreteQuotient F => {f | ∃ k ≤ a.1, ∃ φ ψ, R k φ ψ ∧
      (∀ s t, a.2.proj ∘ s = a.2.proj ∘ t → φ s = φ t) ∧ Λ.pr j f k ψ ≠ m k φ})
    (fun a => isOpen_iff_mem_nhds.2 fun f ⟨k, hk, φ, ψ, a1, a2, a3⟩ => ((Λ.lc j k ψ).eventually_eq f).mono fun f' e => ⟨k, hk, φ, ψ, a1, a2, e ▸ a3⟩)
    (fun f hf => by
      obtain ⟨k, φ, ψ, a1, a2⟩ := c f hf
      obtain ⟨Q, hQ⟩ := gr_dir (K := {y : (Fin (i + 1) → F) × (Fin (i + 1) → F) | φ y.1 = φ y.2}ᶜ)
        (((φ.2.comp_continuous continuous_fst).prodMk (φ.2.comp_continuous continuous_snd)) {y | y.1 = y.2}).isClosed_compl.isCompact
        (fun Q : DiscreteQuotient F => {y | Q.proj ∘ y.1 ≠ Q.proj ∘ y.2}) (fun Q => isOpen_ne_fun (by have := Q.proj_continuous; fun_prop) (by have := Q.proj_continuous; fun_prop))
        (fun Q Q' l z hz e => hz (congrArg (DiscreteQuotient.ofLE l ∘ ·) e)) fun z hz => by
          by_contra! o
          exact hz (congrArg φ (funext fun i => DiscreteQuotient.eq_of_forall_proj_eq fun Q => congrFun (not_not.1 (o Q)) i))
      exact Set.mem_iUnion.2 ⟨(k, Q), k, le_rfl, φ, ψ, a1, fun s t e => not_not.1 fun o => hQ (a := (s, t)) o e, a2⟩)
    fun a b => ⟨(a.1 + b.1, a.2 ⊓ b.2), fun f ⟨k, hk, φ, ψ, a1, a2, a3⟩ => ⟨k, hk.trans (Nat.le_add_right _ _), φ, ψ, a1,
      fun s t e => a2 s t (congrArg (DiscreteQuotient.ofLE inf_le_left ∘ ·) e), a3⟩, fun f ⟨k, hk, φ, ψ, a1, a2, a3⟩ =>
      ⟨k, hk.trans (Nat.le_add_left _ _), φ, ψ, a1, fun s t e => a2 s t (congrArg (DiscreteQuotient.ofLE inf_le_right ∘ ·) e), a3⟩⟩
  have := Fintype.ofFinite Q
  have pc : ∀ Φ : (Fin (i + 1) → Q) → ℤ_[p], Continuous fun s : Fin (i + 1) → F => Φ (Q.proj ∘ s) := fun Φ =>
    continuous_of_discreteTopology.comp (by have := Q.proj_continuous; fun_prop)
  choose μ hμ using fun y => w0_int m hm _ (pc (Pi.single y 1))
  have ev : ∀ k Φ, m k (w0_red _ (pc Φ) k) = PadicInt.toZModPow k (∑ y, μ y * Φ y) := fun k Φ => by
    simp only [map_sum, map_mul, hμ]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun y _ => hm.2 k k (AddMonoidHom.mulRight (PadicInt.toZModPow k (Φ y))) (w0_red _ (pc (Pi.single y 1)) k)
      (w0_red _ (pc fun s => (Pi.single y 1 : _ → ℤ_[p]) s * Φ y) k) fun t => map_mul (PadicInt.toZModPow k) _ _)
    rw [← Mz_map_sum hm]
    congr 1
    ext t
    refine Eq.trans ?_ (map_sum (LocallyConstant.evalAddMonoidHom (Y := ZMod (p ^ k)) t) _ _).symm
    change PadicInt.toZModPow k _ = ∑ y, PadicInt.toZModPow k _
    simp [← map_sum, Pi.single_apply]
  have key := Submodule.span_induction (p := fun a _ => ∃ f ∈ Λ.H j, ∀ k ≤ N, ∀ (Φ : List Q → ℤ_[p]) φ ψ, R k φ ψ →
      (∀ s, φ s = PadicInt.toZModPow k (Φ (List.ofFn (Q.proj ∘ s)))) → Λ.pr j f k ψ = PadicInt.toZModPow k (wordLinearForm Φ a))
    (by
      rintro _ ⟨t, rfl⟩
      obtain ⟨f, hf, h⟩ := H Q _ Q.proj_surjective t
      exact ⟨f, hf, fun k _ => h k⟩)
    ⟨1, one_mem _, fun k _ Φ φ ψ _ _ => by rw [(Λ.ker j 1 (one_mem _)).1 (one_mem _), map_zero, map_zero]⟩
    (fun a b _ _ ⟨f, hf, h⟩ ⟨f', hf', h'⟩ => ⟨f * f', mul_mem hf hf', fun k hk Φ φ ψ a1 a2 => by
      rw [Λ.mul _ _ _ _ hf _ hf', h k hk Φ φ ψ a1 a2, h' k hk Φ φ ψ a1 a2, map_add, map_add]⟩)
    (fun r a _ ⟨f, hf, h⟩ => ⟨f ^ (PadicInt.toZModPow N r).val, pow_mem hf _, fun k hk Φ φ ψ a1 a2 => by
      have : NeZero (p ^ N) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      rw [map_smul, smul_eq_mul, map_mul, ← h k hk Φ φ ψ a1 a2, ← PadicInt.cast_toZModPow _ _ hk, ← ZMod.natCast_val]
      induction (PadicInt.toZModPow N r).val with
      | zero => rw [pow_zero f, (Λ.ker j 1 (one_mem _)).1 (one_mem _)]; simp
      | succ l ih => rw [pow_succ, Λ.mul _ _ _ _ (pow_mem hf _) _ hf, ih]; push_cast; ring⟩)
    (re p Q i μ fun a a1 a2 Φ => padicInt_eq_zero_of_toZModPow _ fun k => (ev k _).symm.trans (hp a a1 a2 k (w0_red _ (pc Φ) k) _ fun t => map_sum (PadicInt.toZModPow k) _ _))
  obtain ⟨f, hf, h⟩ := key
  obtain ⟨k, hk, φ, ψ, a1, a2, a3⟩ := hQ hf
  choose s hs using Q.proj_surjective
  choose L hL using ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) k)
  let Φ : List Q → ℤ_[p] := Function.extend List.ofFn (fun y => L (φ (s ∘ y))) 0
  have e : ∀ t, φ t = PadicInt.toZModPow k (Φ (List.ofFn (Q.proj ∘ t))) := fun t => by
    rw [show Φ _ = _ from List.ofFn_injective.extend_apply _ _ _, hL]
    exact a2 _ _ (funext fun i => (hs _).symm)
  refine a3 ((h k hk Φ φ ψ a1 e).trans ?_)
  rw [show φ = w0_red _ (pc fun y => Φ (List.ofFn y)) k from LocallyConstant.ext e, ev k fun y => Φ (List.ofFn y), map_sum (wordLinearForm Φ)]
  simp only [map_smul, smul_eq_mul, ← wordLinearForm_prod_map Φ, List.map_ofFn, Function.comp_def]

theorem FJb_of : ShuffleVanishingIsLieForm → FJb := by
  intro re p _ g n P F _ _ _ _ _ _ A Λ h0 h2
  refine ⟨fun j m hm => ⟨fun hp => ?_, by rintro ⟨f, hf, rfl⟩; exact h0 j f hf⟩, fun j f hf => ?_⟩
  · obtain ⟨f, hf, h⟩ := exists_mem_filtration_leadingMeasure_eq_of_limit Λ re m hm hp (fun _ => Eq) fun Y π hπ t => by
      obtain ⟨f, hf, h, -⟩ := exists_leadingMeasure_eq_leftNormedBracket Λ h2 π hπ j t
      exact ⟨f, hf, by rintro k Φ φ _ rfl; exact h k Φ φ⟩
    exact ⟨f, hf, funext fun k => funext fun φ => h k φ φ rfl⟩
  · obtain ⟨γ, hγ, h⟩ := exists_mem_filtration_leadingMeasure_eq_of_limit Λ re _ (Λ.ms _ _ hf) (h0 _ f hf) (fun _ φ ψ => (∀ (x : F) t, φ (x • t) = φ t) ∧ ∀ t, ψ t = φ (Fin.snoc t 1) - φ (Fin.cons 1 t))
      fun Y π hπ t => by
        obtain ⟨f, hf, h, h'⟩ := exists_leadingMeasure_eq_leftNormedBracket Λ h2 π hπ (j + 1) t
        obtain ⟨q, γ, hγ, rfl⟩ := h' j.succ_pos
        refine ⟨γ, hγ, fun k Φ φ ψ a e => ?_⟩
        rw [← h k Φ φ e, filtration_pr_conj₂ Λ _ _ φ φ _ _ (by simpa [mul_assoc] using (Λ.no _).conj_mem _ hf q⁻¹) fun t => by simp [a.1], h2 j γ hγ 1 k φ ψ a.2, map_one, one_mul]
    refine ⟨γ, hγ, fun k φ hφ => ?_⟩
    rw [h2 j γ hγ 1 k φ (φ.comap ⟨fun t => Fin.snoc t 1, by fun_prop⟩ - φ.comap ⟨fun t => Fin.cons 1 t, by fun_prop⟩) fun _ => rfl, map_one, one_mul,
      h k φ _ ⟨hφ, fun _ => rfl⟩]
end ProPGrothendieck.CuspidalExtension
