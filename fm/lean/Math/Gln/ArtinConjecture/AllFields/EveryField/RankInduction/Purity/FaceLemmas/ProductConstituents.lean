import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.LetterModulesDefs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.ProductConstituents
open Function TensorProduct
open Module (End Dual)
variable {k L A B B' C V V' : Type} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] [Ring C] [Algebra k C]
  [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

variable (k) in
def IsConstituentOf (ρ : L → C) (z : L → A) : Prop := ∀ a, FreeAlgebra.lift k ρ a = 1 → FreeAlgebra.lift k z a ≠ 0

def Hits (ρ : L → C) (σ : L → End k V) : Prop := ∃ x, ∀ a, FreeAlgebra.lift k ρ a = 1 → FreeAlgebra.lift k σ a x ≠ 0

def IsSubquotient₂ (σ : L → End k V) (ρ : L → End k V') : Prop := ∃ (N : Submodule k V) (π : V →ₗ[k] V'), N.map π = ⊤ ∧ ∀ l, ∀ x ∈ N, σ l x ∈ N ∧ π (σ l x) = ρ l (π x)

theorem lift_comp (φ : A →ₐ[k] B) (z : L → A) (a) : FreeAlgebra.lift k (fun l => φ (z l)) a = φ (FreeAlgebra.lift k z a) := by
  induction a using FreeAlgebra.induction <;> simp [*]

section
variable {ρ : L → C} {σ : L → End k V} {σ' : L → End k V'}

theorem lift_comm (φ : V →ₗ[k] V') (h : ∀ l x, φ (σ l x) = σ' l (φ x)) (a x) : φ (FreeAlgebra.lift k σ a x) = FreeAlgebra.lift k σ' a (φ x) := by
  induction a using FreeAlgebra.induction generalizing x <;> simp [*]

theorem Hits.pull (H : Hits ρ σ') (φ : V →ₗ[k] V') (s : Surjective φ) (h : ∀ l x, φ (σ l x) = σ' l (φ x)) : Hits ρ σ :=
  (s.exists.1 H).imp fun x H a e z => H a e (by rw [← lift_comm φ h, z, map_zero])

theorem Hits.push (H : Hits ρ σ) (φ : V →ₗ[k] V') (s : Injective φ) (h : ∀ l x, φ (σ l x) = σ' l (φ x)) : Hits ρ σ' :=
  H.elim fun x H => ⟨φ x, fun a e z => H a e (s (by rw [lift_comm φ h, z, map_zero]))⟩

theorem IsSubquotient₂.pull {U : Type} [AddCommGroup U] [Module k U] {ρ : L → End k U} (H : IsSubquotient₂ σ' ρ) (φ : V →ₗ[k] V') (s : Surjective φ)
    (h : ∀ l x, φ (σ l x) = σ' l (φ x)) : IsSubquotient₂ σ ρ := by
  obtain ⟨N, π, t, H⟩ := H
  exact ⟨N.comap φ, π ∘ₗ φ, by rwa [Submodule.map_comp, Submodule.map_comap_eq_of_surjective s], fun l x m => by simpa [h] using H l _ m⟩

theorem IsSubquotient₂.hits [Nontrivial V'] (H : IsSubquotient₂ σ σ') : Hits σ' σ := by
  obtain ⟨N, π, t, H⟩ := H
  have : Hits σ' σ' := (exists_ne 0).imp fun x n a e => by rwa [e]
  exact (this.pull (σ := fun l => (σ l).restrict fun x m => (H l x m).1) (π.domRestrict N) (by rwa [← LinearMap.range_eq_top, LinearMap.range_domRestrict])
    fun l x => (H l x x.2).2).push N.subtype N.injective_subtype fun _ _ => rfl

theorem IsConstituentOf.scalar {z : L → A} (h : IsConstituentOf k ρ z) (l) {c d : k} (e : ρ l = c • 1) (e' : z l = d • 1) : c = d := by_contra fun n =>
  h ((c - d)⁻¹ • (FreeAlgebra.ι k l - d • 1)) (by simp [e, ← sub_smul, smul_smul, sub_ne_zero.2 n]) (by simp [e'])

theorem IsConstituentOf.of_map {z : L → A} (φ : A →ₐ[k] B) (h : IsConstituentOf k ρ fun l => φ (z l)) : IsConstituentOf k ρ z := fun a e n => h a e (by rw [lift_comp, n, map_zero])

theorem simple_iff : Algebra.adjoin k (Set.range ρ) = ⊤ ↔ Surjective (FreeAlgebra.lift k ρ) := by
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift, AlgHom.range_eq_top]

theorem exists_send {v : V} (n : v ≠ 0) (w : V') : ∃ φ : V →ₗ[k] V', φ v = w :=
  (Module.Projective.exists_dual_eq_one k n).elim fun ℓ e => ⟨ℓ.smulRight w, by simp [e]⟩

theorem kill_all [Module.Finite k V] (P : Submonoid (End k V)) (h : ∀ x, ∃ a ∈ P, a x = 0) : 0 ∈ P := by
  classical
  obtain ⟨s, t⟩ := Module.Finite.fg_top (R := k) (M := V)
  obtain ⟨a, m, z⟩ : ∃ a ∈ P, ∀ x ∈ s, a x = 0 := s.induction_on ⟨1, one_mem _, by simp⟩ fun x _ _ ⟨a, m, z⟩ =>
    (h (a x)).elim fun b e => ⟨b * a, mul_mem e.1 m, by simp +contextual [e.2, z]⟩
  rwa [← LinearMap.ext_on (g := 0) t z]

theorem IsConstituentOf.isSubquotient_of_constituent [Module.Finite k V] [Module.Finite k V'] (h : IsConstituentOf k σ' σ) (si : Algebra.adjoin k (Set.range σ') = ⊤) : IsSubquotient₂ σ σ' := by
  let s := FreeAlgebra.lift k σ
  let r := FreeAlgebra.lift k σ'
  have tr {v : V'} (n : v ≠ 0) (w) : ∃ a, r a v = w := (simple_iff.1 si).exists.1 (exists_send n w)
  obtain ⟨x, v, n, le⟩ : ∃ x v, v ≠ 0 ∧ ∀ a, s a x = 0 → r a v = 0 := by
    by_contra! no
    refine (kill_all ((MonoidHom.mker r).map s) fun x => ?_).elim fun a e => h a e.1 e.2
    obtain ⟨a, (e : s a x = x), z⟩ := kill_all (((MulAction.stabilizerSubmonoid (End k V) x).comap s).map r) fun v => by
      obtain rfl | n := eq_or_ne v 0
      · exact ⟨1, one_mem _, rfl⟩
      obtain ⟨a, z, n⟩ := no x v n
      obtain ⟨b, e⟩ := tr n v
      exact ⟨_, ⟨1 - b * a, by simp [z], rfl⟩, by simp [e]⟩
    exact ⟨_, ⟨1 - a, by simp [z], rfl⟩, by simp [e]⟩
  let φ := LinearMap.applyₗ x ∘ₗ s.toLinearMap
  obtain ⟨j, e⟩ := (φ.ker.liftQ φ le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  let ψ := φ.ker.liftQ (LinearMap.applyₗ v ∘ₗ r.toLinearMap) le
  obtain ⟨π, e⟩ : ∃ π : V →ₗ[k] V', ∀ a, π (φ a) = r a v := ⟨ψ ∘ₗ j, fun a => congrArg ψ (LinearMap.congr_fun e (φ.ker.mkQ a))⟩
  refine ⟨φ.range, π, top_unique fun w _ => (tr n w).elim fun a h => ⟨_, ⟨a, rfl⟩, (e a).trans h⟩, ?_⟩
  rintro l _ ⟨a, rfl⟩
  rw [show σ l (φ a) = φ (FreeAlgebra.ι k l * a) by simp [φ, s], e, e]; simp [r]

theorem IsSubquotient₂.eigen [Module.Finite k V] [Nontrivial V'] {e : L → k} (h : IsSubquotient₂ σ fun l => (e l • 1 : End k V')) (cm : ∀ l l', Commute (σ l) (σ l')) :
    ∃ x, x ≠ 0 ∧ ∀ l, σ l x = e l • x := by
  let τ (l) : End k V := σ l - e l • 1
  have cτ (l l') : Commute (τ l) (τ l') := ((cm l l').sub_right (.smul_right (.one_right _) _)).sub_left (.smul_left (.one_left _) _)
  obtain ⟨N, π, t, H⟩ := h
  have ex : ∃ N : Submodule k V, ¬ N ≤ π.ker ∧ ∀ l, ∀ x ∈ N, τ l x ∈ N ∧ π (τ l x) = 0 :=
    ⟨N, by simp [LinearMap.le_ker_iff_map, t], fun l x m => ⟨sub_mem (H l x m).1 (N.smul_mem _ m), by simp [τ, (H l x m).2]⟩⟩
  obtain ⟨N, hN⟩ := exists_minimal_of_wellFoundedLT _ ex
  have nil (l) : ∃ n : ℕ, N ≤ (τ l ^ n).ker := by
    obtain ⟨n, c⟩ := ((Filter.tendsto_add_atTop_nat 1).eventually
      (LinearMap.eventually_codisjoint_ker_pow_range_pow ((τ l).restrict (p := N) (q := N) fun x m => (hN.1.2 l x m).1))).exists
    refine ⟨n + 1, (hN.2 (y := N ⊓ (τ l ^ (n + 1)).ker) ⟨fun le => hN.1.1 fun x m => ?_, fun l' x m => ⟨⟨(hN.1.2 l' x m.1).1, ?_⟩, (hN.1.2 l' x m.1).2⟩⟩ inf_le_left).trans inf_le_right⟩
    · refine c (x := π.ker.comap N.subtype) (fun y z => le ⟨y.2, ?_⟩) ?_ (Submodule.mem_top (x := ⟨x, m⟩))
      · rw [Module.End.pow_restrict] at z; exact congrArg Subtype.val z
      · rw [pow_succ']; rintro _ ⟨y, rfl⟩; exact (hN.1.2 l _ (Subtype.property _)).2
    · exact (LinearMap.congr_fun ((cτ l l').pow_left _) x).trans ((congrArg (τ l') m.2).trans (map_zero _))
  obtain ⟨M, le, hM⟩ := exists_minimal_le_of_wellFoundedLT (fun M : Submodule k V => M ≠ ⊥ ∧ ∀ l, ∀ x ∈ M, τ l x ∈ M) N
    ⟨fun e => hN.1.1 (e ▸ bot_le), fun l x m => (hN.1.2 l x m).1⟩
  obtain ⟨x, m, n⟩ := M.ne_bot_iff.1 hM.1.1
  refine ⟨x, n, fun l => sub_eq_zero.1 (hM.2 (y := M ⊓ (τ l).ker) ⟨fun b => n ?_, fun l' x m => ⟨hM.1.2 l' x m.1,
    (LinearMap.congr_fun (cτ l l') x).trans ((congrArg (τ l') m.2).trans (map_zero _))⟩⟩ inf_le_left m).2⟩
  have inj (i : ℕ) : ∀ x ∈ M, (τ l ^ i) x = 0 → x = 0 := by
    induction i with
    | zero => exact fun _ _ => id
    | succ i ih => exact fun x m z => b.le ⟨m, ih _ (hM.1.2 l x m) z⟩
  exact (nil l).elim fun i z => inj i x m (z (le m))
end

theorem dual_ext {z z' : V ⊗[k] V'} (h : ∀ ℓ ℓ', dualDistrib k V V' (ℓ ⊗ₜ ℓ') z = dualDistrib k V V' (ℓ ⊗ₜ ℓ') z') : z = z' := by
  have b := Module.Free.chooseBasis k V
  have c := Module.Free.chooseBasis k V'
  refine (b.tensorProduct c).ext_elem fun ⟨i, j⟩ => ?_
  have := h (b.coord i) (c.coord j)
  rwa [show dualDistrib k V V' (b.coord i ⊗ₜ c.coord j) = (b.tensorProduct c).coord (i, j) by ext; simp [mul_comm]] at this

theorem dual_map (φ : V →ₗ[k] A) (ψ : V' →ₗ[k] B) (ℓ ℓ' z) : dualDistrib k A B (ℓ ⊗ₜ ℓ') (map φ ψ z) = dualDistrib k V V' ((ℓ ∘ₗ φ) ⊗ₜ (ℓ' ∘ₗ ψ)) z := by
  induction z <;> simp [*]

theorem exists_generalized_inverse₂ (φ : V →ₗ[k] V') : ∃ s : V' →ₗ[k] V, ∀ x, φ (s (φ x)) = φ x := by
  obtain ⟨s, e⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
  obtain ⟨t, rfl⟩ := s.exists_extend
  exact ⟨t, fun x => congrArg Subtype.val (LinearMap.congr_fun e (φ.rangeRestrict x))⟩

theorem exists_pre (φ : V →ₗ[k] A) (ψ : V' →ₗ[k] B) {z}
    (h : ∀ (ℓ : Dual k A) (ℓ' : Dual k B), (∀ a, ℓ (φ a) = 0) ∨ (∀ a, ℓ' (ψ a) = 0) → dualDistrib k A B (ℓ ⊗ₜ ℓ') z = 0) : ∃ x, map φ ψ x = z := by
  obtain ⟨s, e⟩ := exists_generalized_inverse₂ φ
  obtain ⟨t, e'⟩ := exists_generalized_inverse₂ ψ
  refine ⟨map s t z, dual_ext fun ℓ ℓ' => ?_⟩
  have a := h (ℓ ∘ₗ φ ∘ₗ s - ℓ) ℓ' (.inl (by simp [e]))
  have b := h (ℓ ∘ₗ φ ∘ₗ s) (ℓ' ∘ₗ ψ ∘ₗ t - ℓ') (.inr (by simp [e']))
  rw [map_map, dual_map, ← sub_add_cancel (ℓ' ∘ₗ ψ ∘ₗ t) ℓ', tmul_add, map_add, LinearMap.add_apply, b, ← sub_add_cancel (ℓ ∘ₗ φ ∘ₗ s) ℓ, add_tmul, map_add,
    LinearMap.add_apply, a, zero_add, zero_add]

structure Con (σ : A →ₐ[k] End k V) where
  m : ℕ
  τ : A →ₐ[k] End k (Fin (m + 1) → k)
  r : End k V →ₗ[k] End k (Fin (m + 1) → k)
  eq : ∀ a, r (σ a) = τ a
  surj : Surjective τ
  sub : IsSubquotient₂ σ τ

section
variable {σ : L → End k V} (Q : Con (FreeAlgebra.lift k σ))

theorem Con.r_eq (l) : Q.r (σ l) = Q.τ (FreeAlgebra.ι k l) := by simp [← Q.eq]
theorem Con.r_one : Q.r 1 = 1 := by simpa using Q.eq 1
theorem Con.simple : Algebra.adjoin k (.range fun l => Q.r (σ l)) = ⊤ := by
  simp only [simple_iff, Q.r_eq]; exact (FreeAlgebra.lift_comp_ι Q.τ).symm ▸ Q.surj

theorem Con.isSubquotient_quotient : IsSubquotient₂ σ fun l => Q.r (σ l) :=
  let ⟨N, π, t, h⟩ := Q.sub; ⟨N, π, t, fun l => by simpa only [Q.r_eq, FreeAlgebra.lift_ι_apply] using h (FreeAlgebra.ι k l)⟩

theorem Con.scalar (l) (h : ∀ l', Commute (σ l) (σ l')) : ∃ c : k, Q.r (σ l) = c • 1 := by
  simp only [← Algebra.algebraMap_eq_smul_one]
  refine (Algebra.IsCentral.mem_center_iff k).1 (Subalgebra.mem_center_iff.2 fun X =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (Q.simple.ge Algebra.mem_top) (Set.forall_mem_range.2 fun l' => ?_)).symm)
  rw [commute_iff_eq, Q.r_eq, Q.r_eq, ← map_mul, ← map_mul, ← Q.eq, ← Q.eq]; simp [(h l').eq]
end

variable [IsAlgClosed k] [Module.Finite k V] [Module.Finite k V']

theorem burnside [Nontrivial V] (τ : A →ₐ[k] End k V) (h : ∀ v ≠ 0, ∀ w, ∃ a, τ a v = w) : Surjective τ := fun φ => by
  let _ := Module.compHom V τ.toRingHom
  have : IsScalarTower k A V := ⟨fun c a v => LinearMap.congr_fun (map_smul τ c a) v⟩
  have : IsSimpleModule A V := isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨‹_›, h⟩
  have : Module.Finite (End A V) V := .of_restrictScalars_finite k _ _
  obtain ⟨a, e⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := V) ⟨φ.toAddHom, fun g v => by
    obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k (A := A) (V := V)).2 g
    exact φ.map_smul c v⟩
  exact ⟨a, LinearMap.ext (LinearMap.congr_fun e :)⟩

theorem exists_top (σ : A →ₐ[k] End k V) {N : Submodule k V} (st : ∀ a, ∀ x ∈ N, σ a x ∈ N) (ne : ⊥ < N) :
    ∃ (Q : Con σ) (M : _), (M < N ∧ ∀ a, ∀ x ∈ M, σ a x ∈ M) ∧ ∀ a, Q.τ a = 0 → ∀ x ∈ N, σ a x ∈ M := by
  obtain ⟨M, hM⟩ := exists_maximal_of_wellFoundedGT (fun M => M < N ∧ ∀ a, ∀ x ∈ M, σ a x ∈ M) ⟨⊥, ne, by simp⟩
  obtain ⟨U, _, _, _, π, s, mem, inv, ker⟩ : ∃ (U : Type) (_ : AddCommGroup U) (_ : Module k U) (_ : Module.Finite k U) (π : V →ₗ[k] U) (s : U →ₗ[k] V),
      (∀ u, s u ∈ N) ∧ (∀ u, π (s u) = u) ∧ ∀ x ∈ N, π x = 0 ↔ x ∈ M := by
    obtain ⟨π, e⟩ := (M.comap N.subtype).mkQ.exists_extend
    obtain ⟨s, i⟩ := (M.comap N.subtype).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
    exact ⟨_, _, _, inferInstance, π, N.subtype ∘ₗ s, fun u => (s u).2, fun u => (LinearMap.congr_fun e _).trans (LinearMap.congr_fun i u),
      fun x m => (LinearMap.congr_fun e ⟨x, m⟩).congr_left.trans (Submodule.Quotient.mk_eq_zero _)⟩
  have : Nontrivial U := let ⟨x, m, n⟩ := SetLike.exists_of_lt hM.1.1; ⟨_, _, mt (ker x m).1 n⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_one.2 (Module.finrank_pos (R := k) (M := U))
  obtain ⟨π, s, mem, inv, ker⟩ : ∃ (π : V →ₗ[k] Fin (d + 1) → k) (s : (Fin (d + 1) → k) →ₗ[k] V), (∀ u, s u ∈ N) ∧ (∀ u, π (s u) = u) ∧ ∀ x ∈ N, π x = 0 ↔ x ∈ M := by
    have e := (Module.finBasisOfFinrankEq k U hd).equivFun
    exact ⟨e.toLinearMap ∘ₗ π, s ∘ₗ e.symm.toLinearMap, fun _ => mem _, by simp [inv], by simpa using ker⟩
  let r : End k V →ₗ[k] End k (Fin (d + 1) → k) := LinearMap.llcomp k _ _ _ π ∘ₗ LinearMap.lcomp k _ s
  have key (a x) (m : x ∈ N) : π (σ a x) = π (σ a (s (π x))) := by
    have d := sub_mem m (mem (π x))
    simpa only [map_sub, sub_eq_zero] using (ker _ (st a _ d)).2 (hM.1.2 a _ ((ker _ d).1 (by simp [inv])))
  let τ : A →ₐ[k] End k (Fin (d + 1) → k) := .ofLinearMap (r ∘ₗ σ.toLinearMap) (by ext; simp [r, inv]) fun a b => LinearMap.ext fun u => by simpa [r] using key a _ (st b _ (mem u))
  replace key : ∀ a, ∀ x ∈ N, π (σ a x) = τ a (π x) := key
  refine ⟨⟨d, τ, r, fun _ => rfl, burnside τ fun v n w => by_contra fun no => n ?_, N, π, top_unique fun u _ => ⟨_, mem u, inv u⟩, fun a x m => ⟨st a x m, key a x m⟩⟩,
    M, hM.1, fun a z x m => (ker _ (st a x m)).1 ((key a x m).trans (LinearMap.congr_fun z _))⟩
  rw [← inv v, ker _ (mem v)]
  refine hM.2 (y := N ⊓ (LinearMap.applyₗ v ∘ₗ τ.toLinearMap).range.comap π) ⟨inf_lt_left.2 fun le => no (by simpa [inv] using le (mem w)), ?_⟩
    (fun x m => ⟨hM.1.1.le m, 0, by simp [(ker x (hM.1.1.le m)).2 m]⟩) ⟨mem v, 1, by simp [inv]⟩
  exact fun a x ⟨m, b, e⟩ => ⟨st a x m, a * b, by simp [key a x m, ← e]⟩

theorem devissage (σ : A →ₐ[k] End k V) (β : B' →ₐ[k] B) (P : Submonoid (A ⊗[k] B')) (h : ∀ x ∈ P, Algebra.TensorProduct.map σ β x ≠ 0) :
    ∃ Q : Con σ, ∀ x ∈ P, Algebra.TensorProduct.map Q.τ β x ≠ 0 := by
  by_contra! no
  let j := Algebra.TensorProduct.map (.id k A) β
  have eq {E : Type} [Ring E] [Algebra k E] (τ : A →ₐ[k] E) (x) : Algebra.TensorProduct.map τ β x = τ.toLinearMap.rTensor B (j x) := by
    induction x with
    | add _ _ a b => simp only [map_add, a, b]
    | _ => simp [j]
  let sp (N M : Submodule k V) := Submodule.span k {x : A ⊗[k] B | ∃ a b, (∀ v ∈ N, σ a v ∈ M) ∧ a ⊗ₜ b = x}
  have key (N : Submodule k V) : (∀ a, ∀ x ∈ N, σ a x ∈ N) → ∃ x ∈ P, j x ∈ sp N ⊥ := by
    induction N using WellFoundedLT.induction with | _ N ih
    intro st
    obtain rfl | ne := eq_bot_or_bot_lt N
    · exact ⟨1, one_mem _, Submodule.subset_span ⟨1, 1, st 1, (map_one j).symm⟩⟩
    obtain ⟨Q, M, hM, kill⟩ := exists_top σ st ne
    obtain ⟨x, m, a⟩ := ih M hM.1 hM.2
    obtain ⟨y, n, z⟩ := no Q
    obtain ⟨t, e⟩ := (Module.Flat.rTensor_exact B Q.τ.toLinearMap.exact_subtype_ker_map (j y)).1 (eq Q.τ y ▸ z)
    have b : j y ∈ sp N M := e ▸ t.inductionOn (fun a b => Submodule.subset_span ⟨a, b, kill a a.2, rfl⟩) fun _ _ => by rw [map_add]; exact add_mem
    refine ⟨x * y, mul_mem m n, map_mul j x y ▸ Submodule.span_mono ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul a b))⟩
    rintro _ ⟨_, ⟨a, b, h, rfl⟩, _, ⟨a', b', h', rfl⟩, rfl⟩
    exact ⟨a * a', b * b', fun v m => by rw [map_mul]; exact h _ (h' v m), by simp⟩
  obtain ⟨x, m, a⟩ := key ⊤ (by simp)
  refine h x m ((eq σ x).trans ((Submodule.span_le (p := (σ.toLinearMap.rTensor B).ker)).2 ?_ a))
  rintro _ ⟨a, b, h, rfl⟩
  simp [show σ a = 0 from LinearMap.ext fun v => h v trivial]

theorem IsConstituentOf.exists_con {ρ : L → C} {z : L → End k V ⊗[k] End k V'} (h : IsConstituentOf k ρ z) (σ : A →ₐ[k] End k V) (σ' : A →ₐ[k] End k V')
    (van : ∀ l (ℓ : Dual k (End k V)) (ℓ' : Dual k (End k V')), (∀ a, ℓ (σ a) = 0) ∨ (∀ a, ℓ' (σ' a) = 0) → dualDistrib k _ _ (ℓ ⊗ₜ ℓ') (z l) = 0) :
    ∃ (Q : Con σ) (Q' : Con σ'), IsConstituentOf k ρ fun l => map Q.r Q'.r (z l) := by
  choose Δ e using fun l => exists_pre σ.toLinearMap σ'.toLinearMap (van l)
  obtain rfl : (fun l => Algebra.TensorProduct.map σ σ' (Δ l)) = z := funext e
  let P := (MonoidHom.mker (FreeAlgebra.lift k ρ)).map (FreeAlgebra.lift k Δ)
  obtain ⟨Q, a⟩ := devissage σ σ' P (by rintro _ ⟨a, e, rfl⟩; rw [← lift_comp]; exact h a e)
  obtain ⟨Q', b⟩ := devissage σ' Q.τ (P.map (Algebra.TensorProduct.comm k A A)) (by
    rintro _ ⟨x, m, rfl⟩; rw [← Algebra.TensorProduct.comm_comp_map_apply]; exact EmbeddingLike.map_ne_zero_iff.2 (a x m))
  have eq (x) : map Q.r Q'.r (Algebra.TensorProduct.map σ σ' x) = Algebra.TensorProduct.map Q.τ Q'.τ x :=
    x.inductionOn (by simp [Con.eq]) fun _ _ a b => by simp only [map_add, a, b]
  refine ⟨Q, Q', fun a e z => b _ ⟨_, ⟨a, e, rfl⟩, rfl⟩ ?_⟩
  simp only [eq] at z
  rw [← Algebra.TensorProduct.comm_comp_map_apply, ← lift_comp, z, map_zero]

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.ProductConstituents
