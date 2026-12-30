import Gln.GaussianModel.QuaternionForms.Length.Gauge

noncomputable section

namespace Grand.ParametrisedFamilies

open Filter Function Finset Submodule

variable {σ T : Type} [DecidableEq σ]

def Roomy (S : Set (σ → T)) : Prop := ∀ μ ∈ S, ∀ i, ∀ᶠ t in cocountable, update μ i t ∈ S

scoped instance instCountableInterFilterCocountable_gaussianModel : CountableInterFilter (cocountable : Filter T) := CardinalInterFilter.toCountableInterFilter _ Cardinal.aleph0_lt_aleph_one

variable (σ T) in
def generic [Fintype σ] [Uncountable T] : Filter (σ → T) := .ofCountableInter {S | ∃ O, O ⊆ S ∧ O.Nonempty ∧ Roomy O} (fun 𝒮 c h => by
  have := c.to_subtype
  have : (cocountable : Filter T).NeBot := ⟨fun e => Set.not_countable_univ (α := T) (by simpa using mem_cocountable.1 (empty_mem_iff_bot.2 e))⟩
  choose O sub ne room using fun S : 𝒮 => h S.2
  choose μ m using ne
  have key (s : Finset σ) : ∃ l, ∀ S, s.piecewise l (μ S) ∈ O S := by
    induction s using Finset.induction with
    | empty => exact ⟨fun _ => Classical.arbitrary T, by simp [m]⟩
    | insert i s new ih =>
      obtain ⟨l, h⟩ := ih
      obtain ⟨t, k⟩ := (eventually_countable_forall.2 fun S => room S _ (h S) i).exists
      exact ⟨update l i t, fun S => by convert k S using 1; ext j; by_cases e : j = i <;> simp [piecewise, e]⟩
  exact ⟨⋂ S, O S, fun _ m S s => sub ⟨S, s⟩ (Set.mem_iInter.1 m _), by simpa using key univ,
    fun l m i => by simpa only [Set.mem_iInter] using eventually_countable_forall.2 fun S => room S l (Set.mem_iInter.1 m S) i⟩)
  fun _ _ h l => h.imp fun _ => .imp_left (·.trans l)

variable [Fintype σ]

instance [Uncountable T] : CountableInterFilter (generic σ T) := countableInter_ofCountableInter ..

theorem mem_generic [Uncountable T] {S} : S ∈ generic σ T ↔ ∃ O : Set (σ → T), O ⊆ S ∧ O.Nonempty ∧ Roomy O := mem_ofCountableInter ..

instance [Uncountable T] : (generic σ T).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ h => (mem_generic.1 h).elim fun _ h => h.2.1.mono h.1

variable {k R M : Type} [Field k] [Ring R] [AddCommGroup M] [Module R M] (𝔤 : QuaternionForms.Gauge R)

scoped instance instUncountableUnits [Uncountable k] : Uncountable kˣ :=
  not_countable_iff.1 fun _ => not_countable (α := k) <| Surjective.countable (f := fun x : Option kˣ => x.elim 0 Units.val) fun x =>
    (eq_or_ne x 0).elim (⟨none, ·.symm⟩) fun n => ⟨some (.mk0 x n), rfl⟩

section

variable [Module k M]

variable (k M) in
def laurent (a n : ℕ) : Submodule k (kˣ → M) where
  carrier := {v | ∀ ℓ : M →ₗ[k] k, ∃ p : Polynomial k, p.natDegree ≤ n ∧ ∀ t : kˣ, p.eval t.1 = t.1 ^ a * ℓ (v t)}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' a b ℓ := let ⟨p, l, e⟩ := a ℓ; let ⟨q, k, f⟩ := b ℓ; ⟨p + q, Polynomial.natDegree_add_le_of_degree_le l k, by simp [e, f, mul_add]⟩
  smul_mem' c _ a ℓ := let ⟨p, l, e⟩ := a ℓ; ⟨c • p, (p.natDegree_smul_le c).trans l, by simp [e, mul_left_comm]⟩

theorem eventually_le_values [SMulCommClass R k M] {W : Submodule R (kˣ → M)} {a e : ℕ} (h : ∀ v ∈ W, v ∈ laurent k M a e) {Y : kˣ → Submodule R M}
    (val : ∀ t, W.map (.proj t) = Y t) (lin : ∀ t (c : k), ∀ x ∈ Y t, c • x ∈ Y t) (fin : ∀ t, 𝔤 (Y t) ⊥ ≠ ⊤) (s : kˣ) :
    ∀ᶠ t in cocountable, 𝔤 (Y s) ⊥ ≤ 𝔤 (Y t) ⊥ := by
  classical
  rcases finite_or_infinite kˣ with f | f
  · exact mem_cocountable.2 (Set.to_countable _)
  obtain ⟨X, hX⟩ : ∃ X : (kˣ → M) →ₗ[R] kˣ → M, ∀ v t, X v t = (t.1 - s.1) • v t := ⟨.pi fun t => (t.1 - s.1) • .proj t, fun _ _ => rfl⟩
  have grow (n : ℕ) : ∃ P : Submodule R (kˣ → M), (∀ v ∈ P, v ∈ laurent k M a (e + n) ∧ ∀ t, v t ∈ Y t) ∧ n * 𝔤 (Y s) ⊥ ≤ 𝔤 P ⊥ := by
    induction n with
    | zero => exact ⟨⊥, by simp⟩
    | succ n ih =>
      obtain ⟨P, m, l⟩ := ih
      refine ⟨P.map X ⊔ W, fun v hv => ?_, ?_⟩
      · obtain ⟨_, ⟨u, hu, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
        refine ⟨add_mem (fun ℓ => ?_) fun ℓ => (h w hw ℓ).imp fun _ => .imp_left (by omega), fun t =>
          (Y t).add_mem (hX u t ▸ lin t _ _ ((m u hu).2 t)) ((val t).le ⟨w, hw, rfl⟩)⟩
        obtain ⟨p, l, e⟩ := (m u hu).1 ℓ
        exact ⟨p * (Polynomial.X - Polynomial.C s.1), (Polynomial.natDegree_mul_le_of_le l (Polynomial.natDegree_X_sub_C_le s.1)).trans (by omega),
          fun t => by rw [hX, map_smul, Polynomial.eval_mul, e, smul_eq_mul, mul_assoc, mul_comm (ℓ _)]; simp⟩
      have z : P ⊓ X.ker = ⊥ := eq_bot_iff.2 fun v ⟨hv, z⟩ => funext fun t => (Module.forall_dual_apply_eq_zero_iff k _).1 fun ℓ => by
        obtain ⟨p, -, e⟩ := (m v hv).1 ℓ
        have : (Polynomial.X - Polynomial.C s.1) * p = 0 := Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem Units.val_injective fun t => by
          simpa [hX, e] using congrArg ℓ (congrFun z t))
        simpa [(mul_eq_zero.1 this).resolve_left (Polynomial.X_sub_C_ne_zero _)] using e t
      rw [𝔤.sup_left, 𝔤.map_bot, ← 𝔤.self_inf P, z, Nat.cast_succ, add_one_mul]
      refine add_le_add l ?_
      rw [← val, 𝔤.map_bot, sup_bot_eq]
      exact 𝔤.anti_right (by rintro _ ⟨v, -, rfl⟩; simp [hX])
  let r (t : kˣ) := (𝔤 (Y t) ⊥).toReal
  have sum (F : Finset kˣ) : ∑ t ∈ F, (r s - r t) ≤ (e + 1) * r s := by
    have pos : 0 ≤ r s := ENNReal.toReal_nonneg
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    rcases le_total #F (e + 1) with l | l
    · exact (sub_le_self _ (by positivity)).trans (by gcongr; exact_mod_cast l)
    obtain ⟨n, card⟩ := exists_add_of_le l
    obtain ⟨P, m, l⟩ := grow n
    have z : P ⊓ F.inf (fun t => (LinearMap.proj t).ker) = ⊥ := eq_bot_iff.2 fun v ⟨hv, z⟩ => funext fun t =>
      (Module.forall_dual_apply_eq_zero_iff k _).1 fun ℓ => by
        obtain ⟨p, l, e⟩ := (m v hv).1 ℓ
        obtain rfl := p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f := fun t : F => t.1.1) (Units.val_injective.comp Subtype.val_injective)
          (fun t => by simp [e, show v t = 0 from mem_finsetInf.1 z t t.2]) (by simp; omega)
        simpa using e t
    rw [← z, 𝔤.self_inf] at l
    have := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun t _ => fin t) <| l.trans <| (𝔤.finsetInf_le ..).trans <| sum_le_sum fun t _ =>
      (𝔤.map_bot ..).ge.trans (𝔤.mono_left (by rintro _ ⟨v, hv, rfl⟩; exact (m v hv).2 t))
    rw [ENNReal.toReal_sum fun t _ => fin t] at this
    simp [card, r] at this ⊢; linarith
  refine mem_cocountable.2 ((summable_of_sum_le (f := fun t => max (r s - r t) 0) (fun _ => le_max_right ..) fun F =>
    le_of_eq_of_le ?_ (sum (F.filter (r · < r s)))).countable_support.mono fun t h => ?_)
  · rw [sum_filter]; exact sum_congr rfl fun t _ => by split_ifs <;> simp <;> linarith
  · simpa [r, fin] using h

end

def mono (l : σ → kˣ) (m : σ → ℤ) : k := ∏ j, (l j).1 ^ m j

theorem eventually_le_image [Uncountable k] {A ι : Type} [Ring A] [Algebra k A] [Module A M] [SMulCommClass A R M] [Finite ι]
    (a : ι → (σ → ℤ) →₀ A) (N : ι → Submodule R M) (lin : ∀ i (c : k), ∀ x ∈ N i, algebraMap k A c • x ∈ N i) {Y : (σ → kˣ) → Submodule R M}
    (eq : ∀ l, Y l = ⨆ i, (N i).map (DistribSMul.toLinearMap R M ((a i).sum fun m x => mono l m • x))) (fin : ∀ l, 𝔤 (Y l) ⊥ ≠ ⊤) (μ : σ → kˣ) :
    ∀ᶠ l in generic σ kˣ, 𝔤 (Y μ) ⊥ ≤ 𝔤 (Y l) ⊥ := by
  let _ : Module k M := .compHom _ (algebraMap k A)
  have : IsScalarTower k A M := .of_algebraMap_smul fun _ _ => rfl
  have : SMulCommClass R k M := ⟨fun r c x => (smul_comm (algebraMap k A c) r x).symm⟩
  refine mem_generic.2 ⟨_, .rfl, ⟨μ, le_refl (𝔤 (Y μ) ⊥)⟩, fun l h j => ?_⟩
  obtain ⟨e, bound⟩ := (eventually_all.2 fun i => (eventually_all_finset (a i).support).2 fun m _ => eventually_ge_atTop (m j).natAbs).exists
  refine (eventually_le_values 𝔤 (a := e) (e := 2 * e) (Y := fun t => Y (update l j t))
    (W := ⨆ i, (N i).map (.pi fun t => DistribSMul.toLinearMap R M ((a i).sum fun m x => mono (update l j t) m • x)))
    (fun v m => ?_) (fun t => ?_) (fun t c x m => ?_) (fun _ => fin _) (l j)).mono fun t k => le_trans (α := ENNReal) h (by simpa using k)
  · refine iSup_induction (motive := (· ∈ laurent k M e (2 * e))) _ m ?_ (zero_mem _) fun _ _ => add_mem
    rintro i _ ⟨x, -, rfl⟩
    convert sum_mem (t := (a i).support) (f := fun m t => mono (update l j t) m • a i m • x) (S := laurent k M e (2 * e)) fun m s ℓ => ?_ using 1
    · ext; simp [Finsupp.sum, Finset.sum_smul]
    obtain ⟨n, f⟩ := Int.eq_ofNat_of_zero_le (a := e + m j) (by have := bound i m s; omega)
    refine ⟨.monomial n ((∏ i ∈ univ.erase j, (l i).1 ^ m i) * ℓ (a i m • x)), (Polynomial.natDegree_monomial_le _).trans (by have := bound i m s; omega), fun t => ?_⟩
    rw [Polynomial.eval_monomial, ← zpow_natCast, ← f, zpow_add₀ t.ne_zero, ℓ.map_smul (mono ..), mono, ← mul_prod_erase _ _ (mem_univ j),
      prod_congr (f := fun i => (update l j t i).1 ^ m i) rfl fun i m => by rw [update_of_ne (ne_of_mem_erase m)]]
    simp; ring
  · simp only [eq, Submodule.map_iSup, ← Submodule.map_comp, LinearMap.proj_pi]
  · rw [eq] at m ⊢
    induction m using iSup_induction' with
    | zero => simp
    | add x y _ _ a b => simpa using add_mem a b
    | mem i _ m => obtain ⟨x, m, rfl⟩ := m; exact mem_iSup_of_mem i ⟨c • x, lin i c x m, by simp [smul_comm c]⟩

end Grand.ParametrisedFamilies
