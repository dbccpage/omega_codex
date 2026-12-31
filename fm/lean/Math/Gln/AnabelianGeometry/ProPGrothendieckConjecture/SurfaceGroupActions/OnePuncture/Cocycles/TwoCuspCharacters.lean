import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePunctureFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.EigenvalueDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Steps.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Decomposition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.UniformNeighbourhoods
import Mathlib.GroupTheory.RegularWreathProduct

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom IsGeneralizedEigenvector exists_polynomial_isFunctionalCalculus matrix_ext_of_generalizedEigenvectors trace_eq_natCast_of_idempotent)
open scoped Classical
theorem eigenvector_eq_zero_of_trace_eq_zero {K n V : Type} [Field K] [IsAlgClosed K] [CharZero K] [Fintype n] [DecidableEq n] [Group V] (N : Subgroup V) [N.Normal] [Finite (V ⧸ N)] (r : V →* Matrix n n K)
    {Θ : Matrix n n K} {z : K} (z0 : z ≠ 0) (rn : ∀ v ∈ N, r v = 1) (cm : ∀ v, Commute (r v) Θ) {F : V → K}
    (sp : F ∈ Submodule.span K {f : V → K | ∃ θ : V →* K, f = θ ∧ (∀ v ∈ N, θ v = 1) ∧ ∀ c, (∀ v, θ v • r v *ᵥ c = c) → Θ *ᵥ c = z • c → c = 0}) (f1 : ∀ v ∈ N, F v = 1)
    (f0 : ∀ v ∉ N, F v = 0 ∨ ∀ j ≥ 1, (r v * Θ ^ j).trace = 0) (c : n → K) (e : Θ *ᵥ c = z • c) : c = 0 := by
  have := Fintype.ofFinite (V ⧸ N)
  obtain ⟨f, a, w⟩ := exists_polynomial_isFunctionalCalculus (fun y => if y = z then (1 : K) else 0) (q := Θ.charpoly * X) (mul_ne_zero (charpoly_monic _).ne_zero X_ne_zero)
  replace w := w _ Θ (by simp only [map_mul, aeval_self_charpoly, zero_mul])
  obtain ⟨k, k1, k2⟩ := trace_eq_natCast_of_idempotent (A := aeval Θ f) (matrix_ext_of_generalizedEigenvectors _ fun y v g => by
    rw [← mulVec_mulVec, w y v g, mulVec_smul, w y v g]; beta_reduce; split_ifs <;> simp)
  have s : (∑ x : V ⧸ N, F x.out • r x.out) * aeval Θ f = 0 := by
    clear f1 f0
    induction sp using Submodule.span_induction with
    | zero => simp
    | add f g _ _ x y => simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_mul, x, y, add_zero]
    | smul t f _ x => simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, smul_mul_assoc, x, smul_zero]
    | mem _ h =>
      obtain ⟨θ, rfl, h1, h2⟩ := h
      have i : ∀ (k : ℕ) c, (∀ v, θ v • r v *ᵥ c = c) → aeval Θ ((X - C z) ^ k) *ᵥ c = 0 → c = 0 := fun k => by
        induction k with
        | zero => simp
        | succ k i =>
          refine fun c u t => h2 c u (sub_eq_zero.1 (i _ (fun v => ?_) ?_))
          · rw [mulVec_sub, mulVec_mulVec, (cm v).eq, ← mulVec_mulVec, mulVec_smul, smul_sub, ← mulVec_smul, smul_comm, u]
          · rw [← t, pow_succ, map_mul, ← mulVec_mulVec]; simp [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec]
      refine matrix_ext_of_generalizedEigenvectors Θ fun y v g => ?_
      rw [← mulVec_mulVec, w y v g, zero_mulVec]
      beta_reduce
      split_ifs with u
      · obtain ⟨k, t⟩ := g.map (T' := Θ) (Commute.sum_left _ _ _ fun (x : V ⧸ N) (_ : x ∈ Finset.univ) => (cm x.out).smul_left (θ x.out)).eq
        rw [one_smul]
        refine i k _ (fun y => ?_) (u ▸ t)
        rw [mulVec_mulVec, ← smul_mulVec, Finset.mul_sum, Finset.smul_sum]
        refine congrArg (· *ᵥ v) (Fintype.sum_equiv (Equiv.mulLeft (y : V ⧸ N)) _ _ fun x => ?_)
        obtain ⟨m, t⟩ := QuotientGroup.mk_out_eq_mul N (y * x.out)
        rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'] at t
        rw [Equiv.coe_mulLeft, t]
        simp [h1 _ m.2, rn _ m.2, mul_smul]
      · simp
  have o : (1 : V ⧸ N).out ∈ N := (QuotientGroup.eq_one_iff _).1 (QuotientGroup.out_eq' _)
  have := congrArg trace s
  rw [Finset.sum_mul, trace_sum, Fintype.sum_eq_single 1 fun x u => ?_, f1 _ o, rn _ o, one_smul, one_mul, k1, trace_zero] at this
  · simpa [k2 (by exact_mod_cast this)] using (w z c ⟨1, by simp [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, e]⟩).symm
  obtain h | h := f0 x.out fun m => u ((QuotientGroup.out_eq' x).symm.trans ((QuotientGroup.eq_one_iff _).2 m))
  · simp [h]
  have : ∀ g : K[X], (r x.out * aeval Θ g).trace = g.eval 0 * (r x.out).trace := fun g => by
    induction g using Polynomial.induction_on' with
    | add f g x y => rw [map_add, mul_add, trace_add, x, y, eval_add, add_mul]
    | monomial j c => rcases j with _ | j <;> simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, h]
  simp [this, a 0 (by simp), z0.symm]
theorem prod_ofFn_eq_single {G : Type} [Monoid G] {g : ℕ} (c : Fin g → G) (o : Fin g) (h : ∀ i ≠ o, c i = 1) : (List.ofFn c).prod = c o := by
  rw [List.ofFn_eq_map, List.prod_map_eq_pow_single o _ fun i u _ => h i u, List.count_finRange, pow_one]
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : OnePunctureFrame X) {V : Subgroup X.Q}
theorem twoCuspCharacter_pow_dvd_or_eq_zero (h : M.O1 V) (m : ℕ) : ∃ K : Subgroup X.Q, K.Normal ∧ IsOpen (K : Set X.Q) ∧ K ≤ V ∧ M.x ^ p ^ m ∈ K ∧
    ∃ F ∈ Submodule.span ℂ_[p] {f : V → ℂ_[p] | ∃ θ : V →* ℂ_[p], f = θ ∧ (∀ v : V, v.1 ∈ K → θ v = 1) ∧ ∃ (g : X.Q) (v : V), v.1 = g * M.x * g⁻¹ ∧ θ v = 1},
      (∀ v : V, v.1 ∈ K → F v = 1) ∧ ∀ (v : V) y j, (M.x ^ j)⁻¹ * (y * v * y⁻¹) ∈ K → p ^ m ∣ j ∨ F v = 0 := by
  obtain ⟨nm, ix, oV, o, zV⟩ := h
  have pp : p.Prime := Fact.out
  have := V.quotient_finite_of_isOpen oV
  have := Fintype.ofFinite (X.Q ⧸ V)
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ pp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ m)
  lift ζ to ℂ_[p]ˣ using hζ.isUnit (NeZero.ne _)
  rw [IsPrimitiveRoot.coe_units_iff] at hζ
  have cA : Nat.card (Subgroup.zpowers ζ) = p ^ m := by rw [Nat.card_zpowers, ← hζ.eq_orderOf]
  have := Nat.finite_of_card_ne_zero (cA.trans_ne (NeZero.ne _))
  let δ : X.Q ⧸ V → Subgroup.zpowers ζ := Pi.mulSingle 1 ⟨ζ, Subgroup.mem_zpowers _⟩
  obtain ⟨t, ⟨tl, tz⟩, -⟩ := X.fr (Subgroup.zpowers ζ ≀ᵣ (X.Q ⧸ V)) (.of_card (n := m * p + 1) (by rw [RegularWreathProduct.card, cA, ← Subgroup.index, ix]; ring))
    fun i => ⟨if i = M.e (.inr o) then δ else 1, X.z i⟩
  have := QuotientGroup.discreteTopology oV
  have un := fun s a b => (X.fr (X.Q ⧸ V) (.of_card (n := 1) (ix.trans (pow_one _).symm)) fun i => X.z i).unique (y₁ := s) (y₂ := QuotientGroup.mk' V) ⟨a, b⟩
    ⟨(IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, rfl⟩
  have tr : ∀ y, (t y).2 = y := DFunLike.congr_fun (un (RegularWreathProduct.rightHom.comp t) (tl.comp (·.2)) (funext fun i => congrArg (·.2) (congrFun tz i)))
  have z1 : ∀ i ≠ .inl o, (X.z (M.e i) : X.Q ⧸ V) = 1 := fun i u => (QuotientGroup.eq_one_iff _).2 (zV i u)
  generalize ha : (X.z (M.e (.inl o)) : X.Q ⧸ V) = a
  have a1 : a ≠ 1 := fun u => pp.ne_one (ix.symm.trans (Subgroup.index_eq_one.2 ((QuotientGroup.ker_mk' V).symm.trans (by
    rw [← un 1 (.const 1) (funext fun i => ?_), MonoidHom.ker_one]
    obtain ⟨i, rfl⟩ := M.e.surjective i
    exact ((em (i = .inl o)).elim (fun e => e ▸ ha.trans u) (z1 i)).symm))))
  have tz' : ∀ i, t (X.z (M.e i)) = ⟨if i = .inr o then δ else 1, X.z (M.e i)⟩ := fun i => (congrFun tz _).trans (by simp)
  have tx : t M.x = ⟨fun g => δ (a⁻¹ * g) * (δ g)⁻¹, 1⟩ := by
    rw [OnePunctureFrame.x, M.lop.1, rel, map_list_prod, List.map_ofFn, prod_ofFn_eq_single _ o fun i u => ?_]
    · ext <;> simp [tz', ha, z1]
    · have : t (X.z (M.e (.inl i))) = 1 := by rw [tz', z1 _ (by simpa using u)]; rfl
      simp [this]
  have tp : ∀ j : ℕ, t M.x ^ j = ⟨fun g => (δ (a⁻¹ * g) * (δ g)⁻¹) ^ j, 1⟩ := fun j => by
    induction j with
    | zero => rfl
    | succ j i => rw [pow_succ, i, tx]; ext <;> simp [pow_succ]
  have v1 : ∀ v : V, (t v).2 = 1 := fun v => (tr v).trans ((QuotientGroup.eq_one_iff _).2 v.2)
  let L (g : X.Q ⧸ V) (i : ℕ) : V →* ℂ_[p] := ⟨⟨fun v => ((t v).1 g).1 ^ i, by simp⟩, fun v w => by simp [v1, mul_pow]⟩
  have cj : ∀ y w g, (t w).2 = 1 → (t (y * w * y⁻¹)).1 g = (t w).1 ((y : X.Q ⧸ V)⁻¹ * g) := fun y w g u => by simp [u, ← tr y, mul_comm]
  obtain ⟨b, b1⟩ : ∃ b, b ∉ ({a, 1} : Finset (X.Q ⧸ V)) := Finset.exists_mem_notMem_of_card_lt_card (t := .univ) (Finset.card_le_two.trans_lt (by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index, ix]; exact pp.two_le.lt_of_ne' X.odd)) |>.imp fun _ => And.right
  have d1 : ∀ g, g ≠ a ∧ g ≠ 1 → δ (a⁻¹ * g) * (δ g)⁻¹ = 1 := fun g u => by simp [δ, u.2, inv_mul_eq_one, u.1.symm]
  have xV : M.x ∈ V := (QuotientGroup.eq_one_iff _).1 (by rw [← tr, tx])
  have q0 : ((p ^ m : ℕ) : ℂ_[p]) ≠ 0 := NeZero.ne _
  refine ⟨t.ker, inferInstance, tl.isOpen_fiber 1, fun y u => (QuotientGroup.eq_one_iff _).1 (by rw [← tr, u]; rfl), ?_,
    L 1 0 - (2 * (p ^ m : ℕ) : ℂ_[p])⁻¹ • ∑ g, ∑ i ∈ Finset.range (p ^ m), (⇑(L 1 0) - ⇑(L g i)), ?_, fun v u => by simp [L, MonoidHom.mem_ker.1 u], fun v y j u => or_iff_not_imp_left.2 fun n => ?_⟩
  · rw [MonoidHom.mem_ker, map_pow, tp, ← cA]; simp only [pow_card_eq_one']; rfl
  · have := fun g i => Submodule.subset_span (R := ℂ_[p]) (show ⇑(L g i) ∈ {f : V → ℂ_[p] | ∃ θ : V →* ℂ_[p], f = θ ∧ (∀ v : V, v.1 ∈ t.ker → θ v = 1) ∧ ∃ (g : X.Q) (v : V), v.1 = g * M.x * g⁻¹ ∧ θ v = 1} from
      ⟨_, rfl, fun v u => by simp [L, MonoidHom.mem_ker.1 u], (g * b⁻¹).out, ⟨_, nm.conj_mem _ xV _⟩, rfl, by
        simp only [L, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [cj _ _ _ (by rw [tx]), tx]
        simp [mul_assoc, d1 b (by simpa using b1)]⟩)
    exact sub_mem (this _ _) (Submodule.smul_mem _ _ (sum_mem fun g _ => sum_mem fun i _ => sub_mem (this _ _) (this _ _)))
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_pow, tp] at u
  have s : ∀ w : ℂ_[p]ˣ, IsPrimitiveRoot w (p ^ m) → ∑ i ∈ Finset.range (p ^ m), (1 - ((w ^ j : ℂ_[p]ˣ) : ℂ_[p]) ^ i) = (p ^ m : ℕ) := fun w e => by
    rw [Finset.sum_sub_distrib, geom_sum_eq (by rwa [Ne, Units.val_eq_one, e.pow_eq_one_iff_dvd]), ← Units.val_pow_eq_pow_val, pow_right_comm, e.pow_eq_one]; simp
  simp only [L, MonoidHom.coe_mk, OneHom.coe_mk, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, pow_zero]
  rw [← Equiv.sum_comp (Equiv.mulLeft (y : X.Q ⧸ V)⁻¹)]
  simp only [Equiv.coe_mulLeft, ← cj _ _ _ (v1 v), ← u]
  rw [Fintype.sum_eq_add a 1 a1 fun g w => by simp [d1 g w], show δ (a⁻¹ * a) * (δ a)⁻¹ = δ 1 by simp [δ, a1], show δ (a⁻¹ * 1) * (δ 1)⁻¹ = (δ 1)⁻¹ by simp [δ, a1]]
  simp only [δ, Pi.mulSingle_eq_same, SubgroupClass.coe_pow, InvMemClass.coe_inv]
  rw [s _ hζ, s _ hζ.inv, smul_eq_mul]
  field_simp; ring
theorem exists_loop_pow_inv_mul_mem (o : IsOpen (V : Set X.Q)) (s) : ∃ j : ℕ, (M.x ^ j)⁻¹ * M.u s ∈ V := by
  obtain ⟨j, e⟩ := (PadicInt.denseRange_natCast (p := p)).exists_mem_open (s := {a | (M.u (.ofAdd a))⁻¹ * M.u s ∈ V})
    (o.preimage ((M.con.1.comp continuous_ofAdd).inv.mul continuous_const)) ⟨s.toAdd, by simp⟩
  exact ⟨j, by rwa [← map_pow, ← ofAdd_nsmul, nsmul_one]⟩
theorem twoCuspCharacters_of_extensionByZero : LogarithmConvergenceBounds₂ → FamilyOperatorExists → LayerCohomologyBasis → AV → ScalarCommutantLevelExists → I0 → I1 → IntegralWeightsOfTraceVanishing := by
  intro an op ha _ cs _ i1 p _ X M H s Θ Θ' Θ'' pt rg pt' rg' pt'' rg'' uu ι _ _ ρ φ O t m z hz
  by_contra nz
  obtain ⟨T, oT, hT, -⟩ := op p X 1 Θ pt.2.2.2.1
  obtain ⟨V, o1, cv⟩ := cs p X M
  obtain ⟨N₀, le, o₀, n₀, -⟩ := dc_of_an an p X O m.1
  obtain ⟨k, hk⟩ := X.pro N₀ o₀ n₀
  obtain ⟨K, nK, oK, KV, xK, F, sp, f1, f0⟩ := twoCuspCharacter_pow_dvd_or_eq_zero M o1 k
  obtain ⟨fu, fk, -, -, tp⟩ := M.auxiliaryFullCondition
  have cf := M.con.2.2.2.1
  obtain ⟨N₂, l₂, o₂, -, s₂, -⟩ := dc_of_an an p M.B ((N₀ ⊓ K).comap M.f.symm.toMonoidHom) ((o₀.inter oK).preimage (cf.continuous_symm_of_equiv_compact_to_t2 (f := M.f.toEquiv)))
  have mN := fun q => mem_stableCore (X := M.B) (O := (N₀ ⊓ K).comap M.f.symm.toMonoidHom) (q := q)
  generalize stableCore M.B _ = N' at mN
  have oN : IsOpen (N' : Set M.B.Q) := Subgroup.isOpen_mono (fun q u => (mN q).2 fun e => l₂ (s₂ e q u)) o₂
  obtain ⟨d, ρ', φ', t', m'⟩ := ha.1 p M.B N' ⟨oN, fun e q u => (mN _).2 fun e' => by simpa using (mN q).1 u (e' * e)⟩
  obtain ⟨-, inj, su, w⟩ := ha.2 p M.B _ ρ' φ' N' t' m'
  obtain ⟨nN, -, r1, cm⟩ := w _ fu
  let N := N'.comap M.f.toMonoidHom
  have oN' : IsOpen (N : Set X.Q) := oN.preimage cf
  have lN : N ≤ N₀ ⊓ K := fun q u => by simpa using (mN _).1 u 1
  have xN : M.x ^ p ^ k ∈ N := (mN _).2 fun e => by
    have := M.B.inn.1
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (tp ▸ Subgroup.mem_top e)
    obtain ⟨y, rfl⟩ := (fu.2.1.comp M.f.surjective) y
    obtain ⟨j, u⟩ := exists_loop_pow_inv_mul_mem M (V := N₀ ⊓ K) (o₀.inter oK) (.ofAdd (X.χ a * 1))
    have v : M.x ^ p ^ k ∈ N₀ ⊓ K := ⟨hk ▸ N₀.pow_index_mem _, xK⟩
    rw [← QuotientGroup.eq_one_iff] at v
    rw [map_mul, MulAut.mul_apply, Function.comp, (fu.2.2 1 _).2, Subgroup.mem_comap, ← QuotientGroup.eq_one_iff]
    simp only [MulAut.conj_apply, MulEquiv.coe_toMonoidHom, map_mul, map_inv, map_pow, ← fk, MulEquiv.symm_apply_apply, QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv] at v ⊢
    rw [M.lop.2, ← QuotientGroup.eq.2 u, QuotientGroup.mk_pow, conj_pow, pow_right_comm, v]; simp
  have tf : TransformsBy₂ (ρ'.comp M.φ) fun i => φ' i ∘ M.f := ⟨t'.1.comp M.con.2.2.2.2, fun i => ⟨(t'.2 i).1.comp cf, fun e q => (congrArg (φ' i) (by rw [fk, map_inv])).trans ((t'.2 i).2 (M.φ e) (M.f q))⟩⟩
  obtain ⟨Θ₀, -, se⟩ := se_holds₂ p H X.odd pt.1
  have oT' : ∀ c, T (cb φ' c ∘ M.f) = cb φ' (Θ' _ ρ' *ᵥ c) ∘ M.f := fun c => by
    have := (se _ ((ρ'.comp M.φ).comp s) (tf.1.comp pt.2.1)).1
    rw [(this _).1 (pt'.2.2.2.2 _ _ t'.1), ← (this _).1 (pt.2.2.2.2 _ _ tf.1)]
    exact oT _ _ _ tf c
  have inj' : ∀ c c', cb φ' c ∘ M.f = cb φ' c' ∘ M.f → c = c' := fun c c' e => inj (M.f.surjective.injective_comp_right e)
  have sm : ∀ (a : ℂ_[p]) c, cb φ' (a • c) = a • cb φ' c := (functionCombinationMap φ').map_smul
  have := N.quotient_finite_of_isOpen oN'
  have := N.finiteIndex_of_finite_quotient
  have key := eigenvector_eq_zero_of_trace_eq_zero (N.subgroupOf V) (((algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp (ρ'.comp (M.B.j.comp M.i))).comp (M.f.toMonoidHom.comp V.subtype)) (Θ := Θ' _ ρ') (z := z)
    (fun e => nz ⟨0, by simpa using e⟩) (fun v u => (congrArg bc (r1 _ u)).trans bc_one₂) (fun v => cm 1 Θ' pt'.2.2.2.1 _) (F := F)
    (Submodule.span_mono ?_ sp) (fun v u => f1 v (lN u).2) fun v n => or_iff_not_imp_left.2 fun f => uu _ ρ' φ' N' t' m' _ ?_
  · obtain ⟨c, g⟩ := Module.End.HasEigenvalue.exists_hasEigenvector (f := toLin' (Θ ι ρ)) (μ := z) ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (by rwa [charpoly_toLin']))
    obtain ⟨-, i0, s0, -⟩ := ha.2 p X ι ρ φ O t m
    have ho := (s0 _).1 ⟨c, rfl⟩
    have l : N ≤ O := fun q u => le (lN u).1
    have mm : ∀ y, M.f.symm y ∈ N ↔ y ∈ N' := fun y => by simp [N]
    obtain ⟨c', e⟩ := (su ((subgroupCharFunction N * cb φ c) ∘ M.f.symm)).2 ⟨((isLocallyConstant_subgroupCharFunction₂ oN').continuous.mul ho.1).comp (cf.continuous_symm_of_equiv_compact_to_t2 (f := M.f.toEquiv)),
      fun x u => by simp [subgroupCharFunction, mm, u], fun x u y v => by simp [subgroupCharFunction, mm, u, v, N.mul_mem, ho.2.2 _ (l ((mm x).2 u)) _ (l ((mm y).2 v))]⟩
    replace e : cb φ' c' ∘ M.f = subgroupCharFunction N * cb φ c := by rw [← e]; ext; simp
    obtain ⟨-, a, b⟩ := hT N 2 (subgroupCharFunction N) (cb φ c) oN' (degreeBelow_subgroupCharFunction₂ oN' 1) (unipotent_mono (O := O) ⟨ho.1, fun l u v => by
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 u
      obtain ⟨a, b⟩ : x ∈ O ∧ y ∈ O := by simpa using v
      ext q
      by_cases n : q ∈ O <;> simp [IteratedDifference₂, ho.2.2, ho.2.1, a, b, n, O.mul_mem, O.mul_mem_cancel_left]⟩ l le_rfl)
    rw [key c' (inj' _ _ (by rw [← oT', sm, Pi.smul_comp, e, a, b (isLocallyConstant_subgroupCharFunction₂ oN'), oT _ _ _ t, ← toLin'_apply, g.apply_eq_smul, show cb φ (z • c) = z • cb φ c from (functionCombinationMap φ).map_smul z c]; simp))] at e
    exact g.2 (i0 ((hom_eq_zero_of_eq_zero_on_open oN' ho fun y u => by simpa [subgroupCharFunction, u, cb] using (congrFun e y).symm).trans (functionCombinationMap φ).map_zero.symm))
  · rintro _ ⟨θ, rfl, a, b⟩
    refine ⟨θ, rfl, fun v u => a v (lN u).2, fun c u e => by_contra fun c0 => nz ?_⟩
    have ho := (su _).1 ⟨c, rfl⟩
    refine i1 p X M H s Θ Θ' Θ'' pt rg pt' rg' pt'' rg'' T V N θ oT o1 cv oN' (fun v u => a v (lN u).2) (fun q u => KV (lN u).2) inferInstance b (cb φ' c ∘ M.f)
      ⟨⟨ho.1.comp cf, fun x n => ho.2.1 _ n, fun x u y v => by simpa using ho.2.2 _ u _ v⟩, fun v y => ?_⟩ (fun e => c0 (inj' _ _ (e.trans (by ext; simp [cb])))) z (by rw [oT', e, sm]; rfl)
    conv_lhs => rw [← u v, sm]
    refine congrArg (θ v * ·) ((combination_rep_mulVec_apply t' _ _ _).trans ?_)
    simp only [MonoidHom.comp_apply]
    rw [← map_inv, ← map_inv, (fu.2.2 1 _).2]
    simp [mul_assoc]
  rintro y _ ⟨a, rfl⟩ u
  obtain ⟨y, rfl⟩ := M.f.surjective y
  obtain ⟨j, e⟩ := exists_loop_pow_inv_mul_mem M oN' a
  replace e := N.mul_mem e (show (M.u a)⁻¹ * (y * v * y⁻¹) ∈ N by simpa [N] using u)
  rw [mul_assoc, mul_inv_cancel_left] at e
  obtain ⟨i, rfl⟩ := (f0 v y j (lN e).2).resolve_right f
  rw [pow_mul, N.mul_mem_cancel_left (inv_mem (pow_mem xN i))] at e
  exact n (show v.1 ∈ N by simpa [mul_assoc] using (inferInstance : N.Normal).conj_mem _ e y⁻¹)
end ProPGrothendieck.SurfaceGroupOuterActions.K
