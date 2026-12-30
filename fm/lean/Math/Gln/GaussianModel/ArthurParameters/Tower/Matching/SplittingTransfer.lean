import Gln.GaussianModel.ArthurParameters.Tower.Matching.LocalSplitting
import Gln.GaussianModel.ArthurParameters.Tower.Matching.SymmetricFunctions
import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.SpreadingOut

namespace ArthurParameters.Tower.Match

open RamanujanBound CategoryTheory Limits Variety Average GrMod Function Roots

noncomputable section

open Polynomial in
theorem HasSection.exists_comm {A K M N : Type} [CommRing A] [Field K] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {f : M →ₗ[A] N} {c : A}
    (h : HasSection f c) {φ : K →+* Module.End A M} {ψ : K →+* Module.End A N} (hf : ∀ t m, f (φ t m) = ψ t (f m)) (T : Finset K)
    (sep : ∀ t ∈ T, ∃ q : K[X], q.eval t ≠ 0 ∧ ∀ n (s : N →ₗ[A] M) m, s (ψ (((X - C t) * q).coeff n) m) = φ (((X - C t) * q).coeff n) (s m)) :
    ∃ s : N →ₗ[A] M, (∀ m, f (s m) = c • m) ∧ ∀ t ∈ T, ∀ m, s (ψ t m) = φ t (s m) := by
  classical
  have φφ (a b m) : φ a (φ b m) = φ (a * b) m := by simp
  have ψψ (a b m) : ψ a (ψ b m) = ψ (a * b) m := by simp
  induction T using Finset.induction with
  | empty => exact h.imp fun _ e => ⟨e, by simp⟩
  | insert t T _ ih =>
    obtain ⟨⟨q, ne, comm⟩, sep⟩ := (Finset.forall_mem_insert ..).1 sep
    obtain ⟨s, sec, old⟩ := ih sep
    obtain ⟨E, e⟩ : ∃ E : K[X] →+ N →ₗ[A] M, ∀ n b m, E (monomial n b) m = φ b (s (ψ (t ^ n) m)) :=
      ⟨.mk' (·.sum fun n b => φ b ∘ₗ s ∘ₗ ψ (t ^ n)) fun _ _ => sum_add_index _ _ _ (by simp) (by simp [LinearMap.add_comp]), by simp⟩
    have value (q : K[X]) (m) : f (E q m) = ψ (q.eval t) (c • m) := by
      induction q using Polynomial.induction_on' with
      | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b, eval_add]
      | monomial => rw [e, hf, sec, ← LinearMap.map_smul, ψψ, eval_monomial]
    have step (q : K[X]) (m) : E ((X - C t) * q) m = E q (ψ t m) - φ t (E q m) := by
      induction q using Polynomial.induction_on' with
      | add _ _ a b => simp only [mul_add, map_add, LinearMap.add_apply, a, b]; abel
      | monomial => rw [sub_mul, X_mul_monomial, C_mul_monomial, map_sub, LinearMap.sub_apply]; simp only [e, φφ, ψψ, pow_succ]
    have zero (q : K[X]) (h : ∀ n m, s (ψ (q.coeff n) m) = φ (q.coeff n) (s m)) (m) : E q m = s (ψ (q.eval t) m) := by
      conv_lhs => rw [q.as_sum_range]
      simp only [eval_eq_sum_range, map_sum, LinearMap.sum_apply, e, ← h, ψψ]
    have all : ∀ u ∈ insert t T, ∀ m, E q (ψ u m) = φ u (E q m) := by
      refine (Finset.forall_mem_insert ..).2 ⟨fun m => by rw [← sub_eq_zero, ← step, zero _ (comm · s)]; simp, fun u i m => ?_⟩
      refine q.induction_on' (fun _ _ a b => by simp only [map_add, LinearMap.add_apply, a, b]) fun n b => ?_
      rw [e, e, ψψ, mul_comm, ← ψψ, old u i, φφ, φφ, mul_comm]
    exact ⟨φ (q.eval t)⁻¹ ∘ₗ E q, fun m => by rw [LinearMap.comp_apply, hf, value, ψψ, inv_mul_cancel₀ ne]; simp,
      fun u i m => by simp only [LinearMap.comp_apply, all u i, φφ, mul_comm]⟩

variable {k K S : Type} [Field k] [Field K] [Ring S] {P Y : Variety k} {C : Type} [SmallCategory C] [Abelian C] [Linear K C] {M N : P.Sheaf C}
  (U : C ⥤ ModuleCat.{0} S) [U.Additive]

theorem part_smul_of (M : P.Sheaf C) (a b x m) : M.part U b (x • M.of U a m) = U.map (M.act a b (x : P.A)) m := by
  induction x using P.O.induction with
  | add x y p q => simp [add_smul, p, q]
  | mem g x h =>
    rw [M.smul_of U h rfl]
    obtain rfl | n := eq_or_ne (g + a) b
    exacts [part_of .., by simp [M.part_of_ne U n, M.act_of_ne h n]]

variable (K M) in
def scalars : K →+* Module.End P.A (M.mod U) where
  toFun c := (modMap U (c • 𝟙 M)).hom
  map_one' := linear_ext (by simp)
  map_mul' c d := linear_ext fun g m => by
    simp only [Module.End.mul_apply, modMap_of, ← ModuleCat.comp_apply, ← Functor.map_comp]
    simp [mul_smul]
  map_zero' := by simp
  map_add' := by simp [add_smul]

theorem scalars_of (c : K) {A g} (f : A ⟶ M.obj g) (m) : scalars K M U c (M.of U g (U.map f m)) = M.of U g (U.map (c • f) m) :=
  (modMap_of ..).trans (by rw [← ModuleCat.comp_apply, ← U.map_comp]; simp)

theorem scalars_map (v : M ⟶ N) (c : K) (m) : (modMap U v).hom (scalars K M U c m) = scalars K N U c ((modMap U v).hom m) := by
  have := congr(modMap U $(show (c • 𝟙 M) ≫ v = v ≫ (c • 𝟙 N) by simp) m)
  rwa [modMap_comp, modMap_comp] at this

theorem hasSection_action {δ : Y.G →+ P.G} {α : Stage.Action Y δ M} {β : Stage.Action Y δ N} {v : M ⟶ N} (e) {T} (sat : P.SaturatedOn T (M.mod U))
    {s : N.mod U →ₗ[P.A] M.mod U} {σ : P.A} (sec : ∀ m, (modMap U v).hom (s m) = σ • m) {τ : Y.Form} (act : ∀ m, β.ρ τ.val m = σ • m)
    (gen : ∀ V : Subring Y.A, (∀ y : Y.Form, (∀ z ∈ T, ∃ (u : P.Form) (x : P.A) (c : K), u.val ∉ z.ideal ∧ (∀ m, s (scalars K N U c m) = scalars K M U c (s m)) ∧
      (∀ m, u.val • α.ρ y.val m = scal M c (x • m)) ∧ ∀ m, u.val • β.ρ y.val m = scal N c (x • m)) → y.val ∈ V) → ∀ y, y ∈ V) :
    HasSection (modMap U (α.hom β v e)).hom τ.val := by
  have eqn {M : P.Sheaf C} {α : Stage.Action Y δ M} {u x y} {c : K} (h : ∀ m, u • α.ρ y m = scal M c (x • m)) {a b} (i : y ∈ Y.deg (b - a)) (g) :
      α.sheaf.act a b y ≫ M.act _ g u = (c • 𝟙 _) ≫ M.act _ g x := (FreydMitchellEmbedding C).map_injective <| ModuleCat.hom_ext <| LinearMap.ext fun m => by
    rw [α.sheaf_act i, Functor.map_comp, Functor.map_comp]
    refine (part_smul_of ..).symm.trans (.trans (congrArg _ ?_) (part_smul_of ..))
    exact (congrArg _ (α.of_act i m)).trans ((h _).trans ((map_smul ..).trans (congrArg _ (scal_of' ..))))
  let t (a b) : U.obj (N.obj a) →+ U.obj (M.obj b) := (M.part U b).comp (s.toAddMonoidHom.comp (N.of U a))
  have lin {a b a' b'} (d : a' - a = b' - b) (x m) : t a' b' (U.map (N.act a a' x) m) = U.map (M.act b b' x) (t a b m) := by
    rw [← N.act_decompose, ← M.act_decompose, d]
    obtain ⟨x, i⟩ := DirectSum.decompose P.deg x (b' - b)
    refine M.of_injective U _ ?_
    simp only [t, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    rw [M.of_act U i, N.of_act U (d ▸ i), of_part, of_part, map_smul, ← Mod.proj_add_smul _ i, sub_add_cancel]
  obtain ⟨w, eq⟩ : ∃ w : β.sheaf.mod U →+ α.sheaf.mod U, ∀ b m, w (β.sheaf.of U b m) = α.sheaf.of U (τ.deg + b) (t _ _ m) :=
    ⟨β.sheaf.desc U fun b => (α.sheaf.of U (τ.deg + b)).comp (t _ _), fun _ _ => desc_of ..⟩
  refine ⟨⟨w, gen ⟨⟨⟨⟨{y | ∀ m, w (y • m) = y • w m}, fun a b m => by rw [mul_smul, a, b, mul_smul]⟩, by simp⟩,
    fun a b m => by rw [add_smul, map_add, a, b, add_smul], by simp⟩, fun a m => by rw [neg_smul, map_neg, a, neg_smul]⟩ fun y h m => ?_⟩, fun m => ?_⟩
  · induction m using mod_induction with
    | add _ _ a b => simp only [smul_add, map_add, a, b]
    | of b m =>
      rw [β.sheaf.smul_of U y.mem rfl, eq, eq, α.sheaf.smul_of U y.mem (add_left_comm ..)]
      refine congrArg _ (M.of_injective U _ (sat.eq fun z i => ?_))
      obtain ⟨u, x, c, out, comm, p, q⟩ := h z i
      have scal (a b m) : t a b (U.map (c • 𝟙 _) m) = U.map (c • 𝟙 _) (t a b m) :=
        (congrArg (M.part U b) ((congrArg s (modMap_of U (c • 𝟙 N) m).symm).trans (comm _))).trans (part_modMap ..)
      refine ⟨u, out, ?_⟩
      rw [M.smul_of U u.mem rfl, M.smul_of U u.mem rfl, ← lin (a' := u.deg + δ (y.deg + b)) (by simp only [add_sub_cancel_right]), ← ModuleCat.comp_apply,
        ← ModuleCat.comp_apply, ← U.map_comp, ← U.map_comp, eqn q (by simpa using y.mem), eqn p (by simpa using y.mem), U.map_comp, U.map_comp,
        ModuleCat.comp_apply, ModuleCat.comp_apply, lin (b := δ (τ.deg + b)) (by simp only [map_add]; abel), scal]
  · change (modMap U (α.hom β v e)).hom (w m) = _
    induction m using mod_induction with
    | add _ _ a b => simp only [smul_add, map_add, a, b]
    | of b m =>
      have := eqn (α := β) (u := 1) (x := σ) (y := τ.val) (c := 1) (by simpa) (a := b) (b := τ.deg + b) (by simpa using τ.mem) (δ (τ.deg + b))
      rw [N.act_one, Category.comp_id, one_smul, Category.id_comp] at this
      rw [eq, β.sheaf.smul_of U τ.mem rfl, this]
      exact (modMap_of ..).trans (congrArg _ ((part_modMap U v _).symm.trans ((congrArg _ (sec _)).trans (part_smul_of ..))))

variable [Algebra k K] [P.Projective] [P.Integral] {B : P.Params} {R : Roots B} {I : Ideal P.A} {n : ℕ} (G : Graph (horizontal B I) n) {a : Fin R.s → K}
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]

open Polynomial in
theorem HasSection.spread [sym : Symmetric R] (inj : a.Injective) (h : R.OnFibre I a M) (h' : R.OnFibre I a N) {v : M ⟶ N} {σ : P.Form}
    (sec : HasSection (modMap U v).hom σ.val) : HasSection (modMap U (h.spreadMap G h' v)).hom ((R.toBase n).ring σ.val) := by
  classical
  have sat : P.SaturatedOn (horizontal B I) (M.mod U) := saturated_mod h.saturated (𝟭 C) U
  have old {q} (i : q ∈ Algebra.adjoin k (.range R.sym)) (s : N.mod U →ₗ[P.A] M.mod U) :
      ∀ m, s (scalars K N U (MvPolynomial.aeval a q) m) = scalars K M U (MvPolynomial.aeval a q) (s m) := by
    induction i using Algebra.adjoin_induction with
    | add _ _ _ _ p q => simp [p, q]
    | mul _ _ _ _ p q => simp [p, q]
    | algebraMap c =>
      have {M : P.Sheaf C} (h : R.OnFibre I a M) : scalars K M U (algebraMap k K c) = algebraMap k P.A c • .id := linear_ext fun g m =>
        (modMap_of ..).trans (.symm ((M.smul_of U (SetLike.algebraMap_mem_graded P.deg c) (zero_add g) m).trans (by rw [h.scalar]; rfl)))
      simp only [AlgHom.commutes, this h, this h', LinearMap.smul_apply, LinearMap.id_apply, map_smul, implies_true]
    | mem _ i =>
      obtain ⟨v, rfl⟩ := i
      have {M : P.Sheaf C} (h : R.OnFibre I a M) (m) : B.lead (B.block v) • scalars K M U (MvPolynomial.aeval a (R.sym v)) m = B.eqn v • m := by
        induction m using mod_induction with
        | add _ _ a b => simp only [smul_add, map_add, a, b]
        | of b m => rw [← LinearMap.map_smul, M.smul_of U (B.eqn_mem v) rfl, M.smul_of U (B.lead_mem _) rfl, scalars_of, h.eqn]
      exact fun m => sat.eq fun z i => ⟨⟨_, _, B.lead_mem (B.block v)⟩, i.2.den_notMem v, by dsimp only; rw [← s.map_smul, this h, this h', s.map_smul]⟩
  obtain ⟨s, sec, comm⟩ := sec.exists_comm (scalars_map (K := K) U v) (.image (-a ·) .univ) <| Finset.forall_mem_image.2 fun i _ => by
    obtain ⟨T, m, coeff⟩ := sym.out i
    refine ⟨∏ j ∈ T.erase i, (.X + .C (a j)), by simp +contextual [eval_prod, Finset.prod_eq_zero_iff, neg_add_eq_zero, inj.eq_iff], fun n => ?_⟩
    have : (.X - .C (-a i)) * ∏ j ∈ T.erase i, (.X + .C (a j)) =
        (∏ j ∈ T, (.X + .C (.X j)) : (MvPolynomial _ k)[X]).map (MvPolynomial.aeval a).toRingHom := by
      simpa [Polynomial.map_prod] using T.mul_prod_erase (fun j => (.X + .C (a j) : K[X])) m
    rw [this, coeff_map]; exact old (coeff n)
  refine hasSection_action (K := K) U (α := h.action G) (β := h'.action G) (τ := (R.toBase n).form σ) _ sat sec (h'.ρ_base G _) fun V H => ?_
  have plain (y : (R.stage n).Form) (x : P.A) (p : ∀ m, h.ρ G y.val m = x • m) (q : ∀ m, h'.ρ G y.val m = x • m) : y.val ∈ V :=
    H y fun z _ => ⟨1, x, 1, z.ideal.one_notMem, by simp, by simpa, by simpa⟩
  refine mem_of_lines (P.O.induction (fun g x m => plain ((R.toBase n).form ⟨g, x, m⟩) x (h.ρ_base G x) (h'.ρ_base G x))
    fun _ _ p q => by rw [map_add]; exact add_mem p q) (fun i => Fin.forall_fin_two.2 ⟨plain ((R.lines n i).form 0) _ (h.ρ_zero G i) (h'.ρ_zero G i), ?_⟩)
    fun j => H _ fun z m => ⟨G.bot ⟨z, m⟩, (G.top ⟨z, m⟩ j).val, 1, G.bot_notMem ⟨z, m⟩, by simp, by simpa using h.ρ_coord G j _, by simpa using h'.ρ_coord G j _⟩
  exact H ((R.lines n i).form 1) fun z _ => ⟨1, R.first i, a i, z.ideal.one_notMem, by simpa using comm (-a i) (by simp),
    fun m => (one_smul P.A _).trans (h.ρ_one G i m), fun m => (one_smul P.A _).trans (h'.ρ_one G i m)⟩

end

end ArthurParameters.Tower.Match
