import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.LociLemmas.FrameChanges
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.LociLemmas.TriangularIdentities
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisDerivations
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.LociLemmas
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
set_option linter.unusedSectionVars false
variable {p n : ℕ} [Fact p.Prime] {O R B : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} [CommRing R] [CommRing B] [Algebra O B]
  {W W' : WildPrime D.K → ℕ → Option ℤ} {Z Z' : WildPrime D.K → Set ℕ} {v : WildPrime D.K} {j : Fin n} {𝔶 𝔭 : Ideal (𝒰 O D.K n)}

open Polynomial in
theorem permuteCharacters_T (π : CharacterOrdering D n) (g) : permuteCharacters O π ((uT O D.K n).T S g) = (uT O D.K n).T S g := by
  have H {R : Type} [CommRing R] (P : Dat D.K n R) (f : R →+* R) (a : ∀ v i, f (P.a v i) = P.a v i) : f (P.T S g) = P.T S g := by
    have m (v) : (P.Q v).Monic := monic_X_pow_add (degree_sum_fin_lt _)
    unfold Dat.T; split_ifs
    · simp only [Mark.tr, map_sum, ← coeff_map, map_modByMonic _ (m _)]
      simp [Dat.Q, poly, Polynomial.map_sum, a]
    · simp
  exact H _ (permuteCharacters O π).toRingHom fun v i => permuteCharacters_X π (.a v i)

theorem exists_mul_mem {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M] {𝔮 : Ideal R} (q : 𝔮.IsPrime) {N : Submodule R M} {u} (n : u ∉ 𝔮)
    (h : ∀ y : M, u • y ∈ N ⊔ 𝔮 • ⊤) : ∃ u ∉ 𝔮, ∀ y : M, u • y ∈ N := by
  obtain ⟨P, mo, -, c, e⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R (algebraMap R (Module.End R (M ⧸ N)) u) 𝔮 (by
    rintro _ ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := N.mkQ_surjective y
    have := Submodule.mem_map_of_mem (f := N.mkQ) (h y)
    rwa [Submodule.map_sup, N.mkQ_map_self, bot_sup_eq, Submodule.map_smul'', Submodule.map_top, N.range_mkQ] at this)
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at e
  refine ⟨P.eval u, ?_, fun y => (Submodule.Quotient.mk_eq_zero N).1 congr($e (N.mkQ y))⟩
  rw [P.eval_eq_sum_range, Finset.sum_range_succ, mo.coeff_natDegree, one_mul,
    𝔮.add_mem_iff_right (sum_mem fun i h => 𝔮.mul_mem_right _ (Ideal.pow_le_self (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 h)) (c i)))]
  exact mt (q.mem_of_pow_mem _) n

variable [IsCNL B] {A : D.Cls} (y : IsBase A 𝔶) (f : 𝒰 O D.K n →ₐ[O] B) [L : IsLocalHom f] (l : (cnd W Z).all O n S ≤ RingHom.ker f)
include y l

theorem exists_forms (v : WildPrime D.K) : ∃ (ρ : Dec v.1 →* Mat n B) (Λ : D.K.G → Mat n B →ₗ[B] B), (∀ g, ρ g = ((uS O D.K n).c v g).y.map f) ∧
    (∀ γ g, Λ γ (ρ g) = f (data O _ n ((uT O D.K n).T S (g * γ)))) ∧
    ((∀ u ∉ 𝔶, IsRegular (f u)) → (∀ j, IsRegular (f ((uS O D.K n).t j))) → ∀ m, (∀ γ, Λ γ m = 0) → m = 0) := by
  obtain ⟨P, H, ht, hx, hc, hj⟩ : ∃ P : Sol D.K n B, IsSol S P ∧ P.t = f ∘ (uS O D.K n).t ∧ (∀ g, (P.x g).y = ((uS O D.K n).x g).y.map f) ∧
      (∀ g, (P.c v g).y = ((uS O D.K n).c v g).y.map f) ∧ ∀ a, P.co a ∈ maximalIdeal B :=
    ⟨_, (sols_le_ker f).1 (le_sup_left.trans l), rfl, fun _ => rfl, fun _ => rfl, fun a => by rw [Rep.sol_co_map]; exact fun u => Rep.universalSolution_coord_mem_maximalIdeal a (L.1 _ u)⟩
  have o : (P.j v).map (residue B) = 1 := Rep.eq_one.2 fun a => by rw [Rep.val_map, residue_eq_zero_iff]; exact hj (.j v a)
  obtain ⟨J, hJ⟩ : IsUnit (toMat P.t (P.j v).y) := (Matrix.isUnit_iff_isUnit_det _).2 <| .of_map (residue B) _ (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_toMat, ← El.map_y, o]; simp)
  have t (g) : (P.c v g).y ∈ tri n B (up v.1) := hc g ▸ (sat_of l).tri v g
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Mat n B →ₗ[B] Mat n B →ₗ[B] B, ∀ x m, Λ x m = (J.1 * toMat P.t m * J⁻¹.1 * toMat P.t x).trace :=
    ⟨.mk₂ B (fun x m => (J.1 * toMatLin P.t m * J⁻¹.1 * toMatLin P.t x).trace) (by simp [mul_add]) (by simp) (by simp [mul_add, add_mul]) (by simp), fun _ _ => rfl⟩
  refine ⟨⟨⟨fun g => (P.c v g).y, congrArg El.y (H.comp v).one⟩, fun g h => (congrArg El.y ((H.comp v).mul g h)).trans (triangularAlgebraMul_eq_mul_of_triangular _ (t g) (t h))⟩, fun γ => Λ (P.x γ).y, hc,
    fun γ g => (hΛ _ (P.c v g).y).trans ?_, fun reg rt m z => ?_⟩
  · rw [hJ, ← toMat_orderMul, ← groupMul_y_eq_algebraMul, ← H.frame, groupMul_y_eq_algebraMul, toMat_orderMul, ← hJ, J.mul_inv_cancel_right, ← toMat_orderMul, ← groupMul_y_eq_algebraMul, ← H.rep.mul,
      (RingHom.sub_mem_ker_iff f).1 (l (Ideal.mem_sup_left (data_T S _))), AddMonoidHom.map_trace, ht, hx]
    exact congrArg _ (map_toMat _ f.toRingHom _).symm
  have w (i k) : IsRegular (wt P.t i k) := .prod fun j _ => by split_ifs; exacts [ht ▸ rt j, isRegular_one]
  obtain ⟨u, n0, h⟩ := y.spans
  obtain ⟨u, n0, h⟩ := exists_mul_mem y.prime n0 fun x => h x trivial
  have K (x : Mat n (𝒰 O D.K n)) : Λ ((u • x).map f) m = 0 := by
    have h := h x
    generalize u • x = x at h
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨g, rfl⟩ := h; rw [← hx]; exact z _
    | zero => simp
    | add _ _ _ _ a b => simp [Matrix.map_add, a, b]
    | smul c x _ a => rw [Matrix.map_smul' _ _ _ (map_mul f)]; simp [a]
  have : J.1 * toMat P.t m * J⁻¹.1 = 0 := Matrix.ext fun i k => by
    have := K (.single k i 1)
    rw [Matrix.smul_single, Matrix.map_single, smul_eq_mul, mul_one, hΛ, show toMat P.t (.single k i (f u)) = .single k i (wt P.t k i * f u) by
      ext; simp +contextual [toMat_apply, Matrix.single_apply], Matrix.trace_mul_single] at this
    exact ((w k i).mul (reg u n0)).right.mul_right_eq_zero_iff.1 this
  rw [Units.mul_left_eq_zero, Units.mul_right_eq_zero] at this
  exact Matrix.ext fun i k => (w i k).left.mul_left_eq_zero_iff.1 congr($this i k)

theorem ident_of (reg : ∀ u ∉ 𝔶, IsRegular (f u)) (rt : ∀ j, IsRegular (f ((uS O D.K n).t j))) (N : Nice ((cnd W' Z').all O n S) 𝔭 𝔶) {π : CharacterOrdering D n}
    (z : ∀ r ∈ hecke 𝔭, f (data O _ n (permuteCharacters O π r)) = 0) (v : WildPrime D.K) :
    Ident (up v.1) (fun g => ((uS O D.K n).c v g).y.map f) fun g i => f ((uS O D.K n).δ v g (π v i)) • 1 := by
  have := N.prime
  obtain ⟨C, _, _, _, f', _, k⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (f : 𝒰 O D.K n →ₐ[O] B), IsLocalHom f ∧ RingHom.ker f = 𝔭 :=
    ⟨_ ⧸ 𝔭, _, _, Smo.isCompleteNoetherianLocal_quotient_of_le (𝔠 := sols O n S) (le_sup_left.trans N.ge) le_rfl N.prime, mkₐ O 𝔭, FlaggedLoci.local_mk _, ker_mk _⟩
  have l' := N.ge.trans k.ge
  obtain ⟨ρ, Λ, a, b, c⟩ := exists_forms y f l v
  obtain ⟨ρ', Λ', a', b', -⟩ := exists_forms y f' l' v
  obtain ⟨M, hM⟩ : ∃ M : 𝕋 O D.K n × Dec v.1 →* Mat n C × Mat n B, ∀ x, M x = (f' (data O _ n x.1) • ρ' x.2, f (data O _ n (permuteCharacters O π x.1)) • ρ x.2) :=
    ⟨⟨⟨fun x => (f' (data O _ n x.1) • ρ' x.2, f (data O _ n (permuteCharacters O π x.1)) • ρ x.2), by simp⟩, fun _ _ => by
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Prod.mk_mul_mk, smul_mul_smul_comm]⟩, fun _ => rfl⟩
  refine (ident_tri ((sat_of l').tri v)).transfer (.closure (MonoidHom.mrange M)) (fun g => Subring.subset_closure ⟨(1, g), by simp [hM, a, a']⟩)
    (fun g i => Subring.subset_closure ⟨((uT O D.K n).δ v g i, 1), by simp only [hM, permuteCharacters_delta, data_δ, map_one, Matrix.map_apply, (sat_of l').chr]⟩) fun x m e => c reg rt _ fun γ => ?_
  suffices ∃ r, Λ' γ x.1 = f' (data O _ n r) ∧ Λ γ x.2 = f (data O _ n (permuteCharacters O π r)) from
    let ⟨r, a, b⟩ := this; b.trans (z r (Ideal.mem_comap.2 (k.le (by rw [RingHom.mem_ker, ← a, e, map_zero]))))
  clear e
  rw [Subring.mem_closure_iff, Submonoid.closure_eq] at m
  induction m using AddSubgroup.closure_induction with
  | mem _ h => obtain ⟨x, rfl⟩ := h; exact ⟨x.1 * (uT O D.K n).T S (x.2 * γ), by simp [hM, b, b', permuteCharacters_T]⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b => obtain ⟨r, a⟩ := a; obtain ⟨s, b⟩ := b; exact ⟨r + s, by simp [a, b]⟩
  | neg _ _ a => obtain ⟨r, a⟩ := a; exact ⟨-r, by simp [a]⟩

end ArtinAllFields.EF.RankInduction₂.LociLemmas
