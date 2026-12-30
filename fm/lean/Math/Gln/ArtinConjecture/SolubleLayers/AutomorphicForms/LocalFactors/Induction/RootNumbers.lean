import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.CyclicExtensions.Local
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part02
noncomputable section
namespace ArtinSoluble.X.D10.InducedFactors.LanglandsConstant
open WeilDeligneTheory WeilDeligneTheory.F C.Zeta.TateFactors C.Zeta.CyclicExtensions MeasureTheory
open ClassFieldsTheory.X (isCh_relIndex_mul_indC)
open WeilDeligneTheory.E (Ch isCh_one_triv)
open LocalLanglandsCorrespondence (dv)
variable {x y : Pt} {χ : x.Kˣ →* ℂˣ} {ψ : AddChar x.K Circle} {ψ' : AddChar y.K Circle} {θ η : CharactersWithLocalConditions.G → ℂ} {n : ℕ}

theorem tateEpsilon_mul_inv (hχ : Continuous χ) : tateEpsilonFactor x χ (1 / 2) * tateEpsilonFactor x χ⁻¹ (1 / 2) = χ (-1) := by
  by_cases h : WeilDeligneTheory.cond x χ = 0
  · have e : χ (-1) = 1 := (ClassFieldsTheory.H.cond_zero hχ).1 h _ (mem_completionUnits_iff_valued.2 (by simp))
    rw [epsilonFactor_half_mul_inv hχ e, e]; rfl
  have g := gauss_ram hχ h (-(WeilDeligneTheory.cond x χ + dif x))
  have ev (n z) : ClassFieldsTheory.H.sh χ⁻¹ n (-z) = (χ (-1) : ℂ)⁻¹ * ClassFieldsTheory.H.sh χ⁻¹ n z := by
    have ev (h k) : χ (Units.mk0 (-z) h) = (χ (-1))⁻¹ * χ (Units.mk0 z k) := by rw [← map_inv, ← map_mul]; exact congrArg χ (Units.ext (by simp))
    by_cases z0 : z = 0
    · simp [ClassFieldsTheory.H.sh, ClassFieldsTheory.H.cz, z0]
    · simp [ClassFieldsTheory.H.sh, ClassFieldsTheory.H.cz, z0, ev _ z0]
  rw [if_pos rfl, C.Zeta.TateFactors.gauss_eq hχ, ← integral_neg_eq_self] at g
  simp only [ev, neg_neg, mul_assoc (χ (-1) : ℂ)⁻¹, integral_const_mul] at g
  have t := ClassFieldsTheory.H.tate_ram (χ := χ⁻¹) (ψ := WeilDeligneTheory.psi x) (dx := dx x) (by rwa [ClassFieldsTheory.H.cond_inv])
  rw [ClassFieldsTheory.H.cond_inv] at t
  rw [← div_eq_one_iff_eq (Units.ne_zero _), epsilonFactor_half, epsilonFactor_half, ClassFieldsTheory.H.cond_inv, div_mul_div_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity), ← mul_inv_cancel₀ (C.Zeta.TateFactors.tate_ne hχ), ← g, t, zpow_neg]
  push_cast; ring

variable (ψ) in
def root (θ : CharactersWithLocalConditions.G → ℂ) : ℂ := deligneEpsilon x ψ (sd x ψ) (θ * nrm x.k x.P (1 / 2))

variable (ψ) in
def lam (H : Subgroup CharactersWithLocalConditions.G) : ℂ := root ψ (induceCharacter x.W H (triv H))

theorem isCharacter_nsmul (h : IsCh x.k x.P n θ) : ∀ m : ℕ, IsCh x.k x.P (n * m) (m • θ)
  | 0 => by rw [zero_smul]; exact (IsSmoothCharacterBounded.zero (b := False)).isWeilCharacter₂
  | m + 1 => by rw [succ_nsmul]; exact ((isWeilCharacter_iff.1 (isCharacter_nsmul h m)).add (isWeilCharacter_iff.1 h)).isWeilCharacter₂

theorem ind_nsmul {S U} : induceCharacter S U (n • θ) = n • induceCharacter S U θ := funext fun g => by simp [induceCharacter, subgroupExtendByZero₃, mul_finsum]

theorem dualCharacter_induced {S U} : dv (induceCharacter S U θ) = induceCharacter S U (dv θ) := funext fun g => by by_cases m : g ∈ S <;> simp [induceCharacter, subgroupExtendByZero₃, dv, mul_assoc, m]

theorem dv_triv_eq_triv {S} : dv (triv S) = triv S := funext fun g => by by_cases m : g ∈ S <;> simp [triv, subgroupExtendByZero₃, dv, m]

theorem dualCharacter_quasicharacter : dv (chQ x χ) = chQ x χ⁻¹ := funext fun g => by
  by_cases m : g ∈ x.W
  · lift g to x.W using m
    rw [dv, ← Subgroup.coe_inv, DefiniteUnitaryGroup.weilCharacter_apply, DefiniteUnitaryGroup.weilCharacter_apply, map_inv, map_inv]; rfl
  · simp [dv, chQ, subgroupExtendByZero₃, m]

theorem ind_normal {H} (l : x.IsLocalExtension y) (le : H ≤ x.W) (N : (H.subgroupOf x.W).Normal) : induceCharacter x.W y.W (triv H) = y.W.relIndex x.W • triv H := funext fun g => by
  by_cases m : g ∈ x.W
  swap; · simp [induceCharacter, triv, subgroupExtendByZero₃, m, mt (@le g) m]
  obtain ⟨-, _, -, -, -, _, -⟩ := weil.sub x y l
  have := Fintype.ofFinite (x.W ⧸ y.W.subgroupOf x.W)
  have e (w : x.W) : w.1⁻¹ * g * w ∈ H ↔ g ∈ H := by simpa [Subgroup.mem_subgroupOf] using N.mem_comm_iff (a := w⁻¹ * ⟨g, m⟩) (b := w)
  by_cases k : g ∈ H <;> simp [induceCharacter, triv, subgroupExtendByZero₃, m, e, k, finsum_eq_sum_of_fintype, Subgroup.relIndex, Subgroup.index]

theorem exists_le {N₀ : CharactersWithLocalConditions.Fld} (fd : FiniteDimensional ℚ N₀) {H} (le : H ≤ x.W) (ge : x.W ⊓ CharactersWithLocalConditions.Gal N₀ ≤ H) : ∃ z : Pt, x.IsLocalExtension z ∧ z.W = H := by
  obtain ⟨N, hN, hn, l1, l2⟩ := exists_normal_gal_le_gal fd x.fd
  obtain ⟨z, l, e⟩ := E.exists_sub x hN hn l2 (x.D ⊓ (H ⊔ CharactersWithLocalConditions.Gal N)) inf_le_left (inf_le_inf_left _ le_sup_right)
  refine ⟨z, l, Subgroup.ext fun g => ?_⟩
  rw [E.memW l, e]
  refine ⟨fun ⟨m, _, h⟩ => ?_, fun h => ⟨le h, (weil.le x).2 (le h), Subgroup.mem_sup_left h⟩⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 h
  exact mul_mem ha (ge ⟨(mul_mem_cancel_left (le ha)).1 m, l1 hb⟩)

theorem exists_cuts (l : x.IsLocalExtension y) [(y.W.subgroupOf x.W).Normal] (ne : y.W.relIndex x.W ≠ 1) : ∃ z δ, Cuts x z δ ∧ y.W ≤ z.W ∧ ¬ x.W ≤ z.W := by
  obtain ⟨eW, _, -, -, -, _, -⟩ := weil.sub x y l
  let Q := x.W ⧸ y.W.subgroupOf x.W
  have : Nontrivial Q := QuotientGroup.nontrivial_iff.2 (mt Subgroup.index_eq_one.2 ne)
  have : Group.IsSolvable Q := by
    obtain ⟨n, h⟩ := @B.dec_solv y.k y.fd x.P x.max
    refine ⟨n, ?_⟩
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective _), Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact fun g m => eW.ge ⟨g.2, h _ (map_derivedSeries_le_derivedSeries (Subgroup.inclusion (H := x.W) (K := CharactersWithLocalConditions.Dec x.P) fun _ k => ((weil.le x).2 k).1) n ⟨g, m, rfl⟩)⟩
  obtain ⟨⟨w⟩, -, hw⟩ := SetLike.exists_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial Q)
  rw [← Abelianization.ker_of] at hw
  obtain ⟨f, hf⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Abelianization Q) ℂ hw
  obtain ⟨φ, one, ne⟩ : ∃ φ : x.W →* ℂˣ, (∀ g : x.W, g.1 ∈ y.W → φ g = 1) ∧ φ w ≠ 1 := ⟨(f.comp Abelianization.of).comp (QuotientGroup.mk' _),
    fun g m => (congrArg (f.comp Abelianization.of) ((QuotientGroup.eq_one_iff g).2 m)).trans (map_one _), hf⟩
  obtain ⟨δ, c, e⟩ := (rc.ch1 x _).1 ⟨(Matrix.scalar (Fin 1)).toMonoidHom.comp ((Units.coeHom ℂ).comp φ),
    ⟨y.k, y.fd, fun g _ m => by simp [one g (eW.ge ⟨g.2, m⟩)]⟩, rfl⟩
  have e : φ = δ.comp (weilReciprocityMap x) := MonoidHom.ext fun g => Units.ext (by simpa [ch, chQ, subgroupExtendByZero₃] using congrFun e g)
  have le : y.W ≤ φ.ker.map x.W.subtype := fun g m => ⟨⟨g, (eW.le m).1⟩, one _ m, rfl⟩
  obtain ⟨z, lz, ez⟩ := exists_le y.fd (Subgroup.map_subtype_le _) (eW.ge.trans le)
  have k (g : x.W) : g.1 ∈ z.W ↔ φ g = 1 := ez ▸ Subgroup.mem_map_iff_mem x.W.subtype_injective
  refine ⟨z, δ, ⟨lz, c, ?_, by subst e; exact k⟩, ez ▸ le, fun h => ne ((k w).1 (h w.2))⟩
  rw [← orderOf_rec, ← e, orderOf_pos_iff, isOfFinOrder_iff_pow_eq_one]
  exact ⟨(y.W.subgroupOf x.W).index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero,
    MonoidHom.ext fun g => (map_pow φ g _).symm.trans (one _ ((y.W.subgroupOf x.W).pow_index_mem g))⟩

variable (g : GoodPsi x ψ)
include g

theorem root_ne (h : Ch x θ) : root ψ θ ≠ 0 := E.e_ne del g (psi'.sd x ψ g).1 (h.tw _)

theorem root_add (h : Ch x θ) (k : Ch x η) : root ψ (θ + η) = root ψ θ * root ψ η := by
  rw [root, add_mul]; exact E.e_add del g (psi'.sd x ψ g).1 (h.tw _) (k.tw _)

theorem root_sum {ι : Type} (s : Finset ι) {θ : ι → CharactersWithLocalConditions.G → ℂ} (h : ∀ i, Ch x (θ i)) : root ψ (∑ i ∈ s, θ i) = ∏ i ∈ s, root ψ (θ i) := by
  rw [root, Finset.sum_mul]; exact E.e_sum del g (psi'.sd x ψ g).1 s fun i _ => (h i).tw _

theorem root_nsmul (h : IsCh x.k x.P n θ) (m : ℕ) : root ψ (m • θ) = root ψ θ ^ m := by
  simpa using root_sum g (.range m) fun _ => ⟨n, h⟩

theorem rootNumber_eq_mul_tateEpsilon : ∃ a, ∀ χ : x.Kˣ →* ℂˣ, Continuous χ → root ψ (chQ x χ) = χ a * tateEpsilonFactor x χ (1 / 2) := by
  have g₀ := (psi'.std x).2
  obtain ⟨a, h⟩ := ClassFieldsTheory.X.dual g₀ g
  refine ⟨a, fun χ c => ?_⟩
  obtain ⟨w, hw⟩ := rc.surj x a
  have t := LocalLanglandsCorrespondence.psi.tateRatio x _ _ a g₀ g h (1 / 2)
  rw [sub_self, Complex.cpow_zero] at t
  rw [root, ← E.character_mul_normQuasicharacter rc, epsilonFactor_eq_eps0 c, LocalLanglandsCorrespondence.psi.eps_psi g₀ g h w hw ((rc.ch1 x _).2 ⟨χ * E.om x (1 / 2), c.mul (E.continuous_normQuasicharacter _), rfl⟩)
    ⟨{(χ a * E.om x (1 / 2) a : ℂ)}, fun k => by simp [LocalLanglandsCorrespondence.psi.reciprocityChar_pow, hw], Multiset.prod_singleton _⟩ (psi'.sd x _ g₀).1 (psi'.sd x ψ g).1,
    pow_one, mul_assoc (χ a : ℂ), t, mul_one]

theorem root_triv : root ψ (triv x.W) = 1 := (rootNumber_eq_mul_tateEpsilon g).elim fun _ h => (h 1 continuous_const).trans ((one_mul _).trans epsilonFactor_half_one)

theorem root_ind (l : x.IsLocalExtension y) (e : ∀ b, ψ' b = ψ (x.tr y b)) (h : IsCh y.k y.P n θ) : root ψ (induceCharacter x.W y.W θ) = lam ψ y.W ^ n * root ψ' θ := by
  have g' := ClassFieldsTheory.X.good_tr l g e
  have t := isCharacter_nsmul (isCh_one_triv y) n
  rw [one_mul] at t
  have := (E.isEps del).ind x y ψ ψ' _ _ n _ _ l g e (psi'.sd x ψ g).1 (psi'.sd y _ g').1 ((isWeilCharacter_iff.1 h).tw weil (z := 1 / 2) False.elim).isWeilCharacter₂
    ((isWeilCharacter_iff.1 t).tw weil (z := 1 / 2) False.elim).isWeilCharacter₂
  rw [E.induceCharacter_mul_norm l h, E.induceCharacter_mul_norm l t] at this
  change root ψ _ * root ψ' _ = root ψ _ * root ψ' _ at this
  rwa [root_nsmul g' (isCh_one_triv y), root_triv g', one_pow, mul_one, ind_nsmul, root_nsmul g (isCh_relIndex_mul_indC l (isCh_one_triv y))] at this

theorem eps_ind (l : x.IsLocalExtension y) (e : ∀ b, ψ' b = ψ (x.tr y b)) (h : IsCh y.k y.P n θ) (s) :
    deligneEpsilon x ψ (sd x ψ) (induceCharacter x.W y.W θ * nrm x.k x.P s) = lam ψ y.W ^ n * deligneEpsilon y ψ' (sd y ψ') (θ * nrm y.k y.P s) := by
  have := root_ind g l e ((isWeilCharacter_iff.1 h).tw weil (z := s - 1 / 2) False.elim).isWeilCharacter₂
  rwa [root, root, E.induceCharacter_mul_norm l h, mul_assoc, mul_assoc, ← nrm_add weil, ← nrm_add weil, sub_add_cancel] at this

theorem root_dual (h : IsCh x.k x.P n θ) (h' : Ch x (dv θ)) : (root ψ θ * root ψ (dv θ)) ^ 2 = 1 := by
  let P (A : CharactersWithLocalConditions.G → ℂ) (c : ℂ) := Ch x A ∧ Ch x (dv A) ∧ (root ψ A * root ψ (dv A)) ^ 2 = c
  have add {A B c d} (a : P A c) (b : P B d) : P (A + B) (c * d) := ⟨a.1.add b.1, a.2.1.add b.2.1, by
    rw [show dv (A + B) = dv A + dv B from rfl, root_add g a.1 b.1, root_add g a.2.1 b.2.1, ← a.2.2, ← b.2.2]; ring⟩
  have one : P (n • triv x.W) 1 := by
    have t : Ch x _ := ⟨_, isCharacter_nsmul (isCh_one_triv x) n⟩
    simp only [P, show dv (n • triv x.W) = n • triv x.W from congrArg (n • ·) dv_triv_eq_triv, t, root_nsmul g (isCh_one_triv x), root_triv g]; simp
  have gen {y : Pt} (l : x.IsLocalExtension y) {χ : y.Kˣ →* ℂˣ} (c : Continuous χ) : P (induceCharacter x.W y.W (chQ y χ)) (lam ψ y.W ^ 4) := by
    obtain ⟨ψ', g', e⟩ := trGood x y l ψ g
    obtain ⟨a, k⟩ := rootNumber_eq_mul_tateEpsilon g'
    have u := (rc.ch1 y _).2 ⟨χ, c, rfl⟩
    have v := (rc.ch1 y _).2 ⟨χ⁻¹, c.inv, rfl⟩
    simp only [P, dualCharacter_induced, dualCharacter_quasicharacter]
    refine ⟨⟨_, isCh_relIndex_mul_indC l u⟩, ⟨_, isCh_relIndex_mul_indC l v⟩, ?_⟩
    rw [root_ind g l e u, root_ind g l e v, mul_mul_mul_comm, k χ c, k χ⁻¹ c.inv, mul_mul_mul_comm (χ a : ℂ), tateEpsilon_mul_inv c, MonoidHom.inv_apply,
      Units.mul_inv, one_mul, mul_pow, ← Units.val_pow_eq_pow_val, ← map_pow, neg_one_sq, map_one, Units.val_one]
    ring
  obtain ⟨z, v⟩ := ClassFieldsTheory.X.ex_val ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.brauer0 g h
  obtain ⟨A, B, c, a, b, e⟩ := v.induct (fun θ _ => ∃ A B c, P A c ∧ P B c ∧ θ = A - B)
    (fun _ _ _ _ _ ⟨l, c, c', _, _⟩ => ⟨_, _, _, gen l c, gen l c', rfl⟩) ⟨_, _, _, one, one, (sub_self _).symm⟩
    (fun _ _ _ _ ⟨_, _, _, a, b, e⟩ ⟨_, _, _, a', b', e'⟩ => ⟨_, _, _, add a a', add b b', by rw [e, e', sub_add_sub_comm]⟩)
    fun _ _ ⟨_, _, _, a, b, e⟩ => ⟨_, _, _, b, a, by rw [e, neg_sub]⟩
  refine mul_right_cancel₀ (b := c) (a.2.2 ▸ pow_ne_zero 2 (mul_ne_zero (root_ne g a.1) (root_ne g a.2.1))) ?_
  rw [← (add ⟨⟨n, h⟩, h', rfl⟩ b).2.2, sub_eq_sub_iff_add_eq_add.1 e, (add a one).2.2, mul_comm]

theorem lam_pow (l : x.IsLocalExtension y) : lam ψ y.W ^ 4 = 1 := by
  have t := isCh_relIndex_mul_indC l (isCh_one_triv y)
  have := root_dual g t
  rw [dualCharacter_induced, dv_triv_eq_triv] at this
  rw [← this ⟨_, t⟩, lam]; ring

theorem lam_cyclic {δ} (c : Cuts x y δ) (odd : Odd (y.W.relIndex x.W)) : lam ψ y.W = 1 := by
  rw [Subgroup.relIndex, show y.W.subgroupOf x.W = (δ.comp (weilReciprocityMap x)).ker from Subgroup.ext c.ker, Subgroup.index_ker,
    card_range (orderOf_rec δ ▸ c.pos), orderOf_rec] at odd
  obtain ⟨a, k⟩ := rootNumber_eq_mul_tateEpsilon g
  refine (congrArg (root ψ) (c.inducedCharacter_eq_sum (χ := 1) (χ' := 1) ⟨continuous_const, continuous_const, fun _ _ => rfl⟩)).trans ?_
  simp only [one_mul]
  rw [root_sum g _ fun i : ℕ => ⟨1, (rc.ch1 x _).2 ⟨δ ^ i, c.cont.pow i, rfl⟩⟩, Finset.prod_congr rfl fun (i : ℕ) _ => k (δ ^ i) (c.cont.pow i),
    Finset.prod_mul_distrib, prod_epsilonFactor_pow_half c.cont odd, ← Units.coe_prod, ← MonoidHom.finsetProd_apply, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id,
    Nat.mul_div_assoc _ (Nat.Odd.sub_odd odd odd_one).two_dvd, pow_mul, pow_orderOf_eq_one]
  simp

theorem lam_odd (l : x.IsLocalExtension y) (N : (y.W.subgroupOf x.W).Normal) (odd : Odd (y.W.relIndex x.W)) : lam ψ y.W = 1 := by
  induction hn : y.W.relIndex x.W using Nat.strong_induction_on generalizing x y with | _ n ih => ?_
  subst hn
  have eW := (weil.sub x y l).1
  have le := eW.le.trans inf_le_left
  rw [lam, ind_normal l le N]
  by_cases one : y.W.relIndex x.W = 1
  · rw [one, one_smul, le.antisymm (Subgroup.relIndex_eq_one.1 one), root_triv g]
  obtain ⟨z, δ, c, yz, ne⟩ := exists_cuts l one
  have zx := (weil.sub x z c.le).1.le.trans inf_le_left
  obtain ⟨t, lt, e⟩ := exists_le y.fd yz ((inf_le_inf_right _ zx).trans eW.ge)
  obtain ⟨ψ', g', tr⟩ := trGood x z c.le ψ g
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ yz zx] at ih odd ⊢
  rw [← e] at ih odd le N ⊢
  obtain ⟨o, o'⟩ := Nat.odd_mul.1 odd
  have N' : (t.W.subgroupOf z.W).Normal := N.comap (Subgroup.inclusion zx)
  rw [mul_smul, ← ind_normal c.le le N, ← ind_nsmul, ← ind_normal lt (e.le.trans yz) N', root_ind g c.le tr (isCh_relIndex_mul_indC lt (isCh_one_triv t)),
    lam_cyclic g c o', one_pow, one_mul]
  exact ih _ (lt_mul_right o.pos (lt_of_le_of_ne' o'.pos (mt Subgroup.relIndex_eq_one.1 ne))) g' lt N' o rfl

end ArtinSoluble.X.D10.InducedFactors.LanglandsConstant
