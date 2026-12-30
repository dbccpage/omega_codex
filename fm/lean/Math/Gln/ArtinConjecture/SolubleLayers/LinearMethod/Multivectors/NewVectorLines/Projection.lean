import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.TestVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.HolomorphicFunctions
noncomputable section
namespace ArtinSoluble.L.Multivectors.NewVectorScalars
open Filter Topology C.Rec Loc Chars
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {N c : ℕ} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {𝒱 : Weight N}
  {δ : Kˣ →ₜ* ℂ_[p]ˣ} {α : EndValuedBanachSpace F 𝒱} (Λ : Line K N) {X : Type} [AddCommGroup X] [Module ℂ_[p] X] {s : Bool}

omit [FiniteDimensional ℚ_[p] K] in
theorem small : ∀ᶠ c in atTop, ∀ g ∈ cong K N c, ∃ k : Λ.J, Λ.ϰ k = 1 ∧ k = g := by
  simpa [Set.subset_def] using hasBasis_cong.eventually_subset (Λ.isOpen.isOpenMap_subtype_val.image_mem_nhds (Λ.smooth.eventually_eq 1))

theorem exists_periods (c : ℕ) : ∃ U : Subgroup Λ.J, U.FiniteIndex ∧ ∀ {X : Type} [AddCommGroup X] [Module ℂ_[p] X] {f : GL (Fin N) K → X} {s},
    Inv s c f → U ≤ periods fun k : Λ.J => (Λ.ϰ k : ℂ_[p])⁻¹ • f k := by
  have : ((PS.CongruenceSubgroupOfDepth K N c).subgroupOf Λ.J).FiniteIndex := ⟨PS.relIndex_ne PS.isOpen_congruenceSubgroupOfDepth (PS.le_K0 Λ.int)⟩
  have := Periodic.of_locConst Λ.smooth
  refine ⟨periods Λ.ϰ ⊓ (PS.CongruenceSubgroupOfDepth K N c).subgroupOf Λ.J, inferInstance, fun {X _ _ f s} h u hu k => ?_⟩
  dsimp only
  rw [hu.1 k]; congr 1
  cases s
  · simpa using congrFun (h _ (PS.conj_mem (PS.le_K0 Λ.int k.2) hu.2)) k
  · exact congrFun (h _ hu.2) k

theorem exists_mean (c : ℕ) : ∃ (T : Type) (_ : Fintype T) (w : T → ℂ_[p]) (k : T → Λ.J), ∑ i, w i * Λ.ϰ (k i) = 1 ∧
    ∀ {X : Type} [AddCommGroup X] [Module ℂ_[p] X] {f : GL (Fin N) K → X} {s}, Inv s c f → Λ.mean f = ∑ i, w i • f (k i) := by
  obtain ⟨U, _, h⟩ := exists_periods Λ c
  have := Fintype.ofFinite (Λ.J ⧸ U)
  refine ⟨Λ.J ⧸ U, this, fun i => (U.index : ℂ_[p])⁻¹ * (Λ.ϰ i.out : ℂ_[p])⁻¹, (·.out), ?_, fun k => ?_⟩
  · simp [U.index_eq_card]
  · simp only [Line.mean, avg_eq (h k), Finset.smul_sum, mul_smul]

theorem mean_onSide {f : GL (Fin N) K → X} (h : Inv s c f) (t) (k : Λ.J) :
    Λ.mean (fun g => f (onSide t k.1 g)) = (Λ.ϰ k : ℂ_[p]) • Λ.mean f := by
  obtain ⟨U, _, le⟩ := exists_periods Λ c
  have a : Periodic _ := Subgroup.finiteIndex_of_le (le h)
  have b : Periodic _ := Subgroup.finiteIndex_of_le (le (f := fun g => (Λ.ϰ k : ℂ_[p]) • f g) (s := s)
    fun y hy => congrArg ((Λ.ϰ k : ℂ_[p]) • ·) (h y hy))
  refine .trans ?_ (a.map_avg (LinearMap.lsmul _ _ (Λ.ϰ k : ℂ_[p]))).symm
  simp only [LinearMap.lsmul_apply, smul_comm (Λ.ϰ k : ℂ_[p])]
  rw [← b.avg_mul (cond t 1 k) (cond t k 1)]
  refine congrArg (avg p) (funext fun g => ?_)
  cases t <;> simp [smul_smul, mul_right_comm _ _ (Λ.ϰ k : ℂ_[p])]

variable (F 𝒱 δ) in
def trL (g h : GL (Fin N) K) : EndValuedBanachSpace F 𝒱 →L[ℂ_[p]] EndValuedBanachSpace F 𝒱 where
  toFun := tr δ g h
  map_add' a b := by funext u v; simp only [tr, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c a := by funext u v; simp only [tr, Pi.smul_apply, map_smul, Finset.smul_sum, smul_comm c, RingHom.id_apply]
  cont := by unfold tr; fun_prop

variable (F 𝒱 δ) in
def moveContinuousLinearMap (s : Bool) (g : GL (Fin N) K) : EndValuedBanachSpace F 𝒱 →L[ℂ_[p]] EndValuedBanachSpace F 𝒱 :=
  (trL F 𝒱 δ (cond s g⁻¹ 1) (cond s 1 g⁻¹)).copy (move δ s g) (by cases s <;> rfl)

theorem move_smul (g : GL (Fin N) K) (a : ℂ_[p]) : move δ s g (a • α) = a • move δ s g α := map_smul (moveContinuousLinearMap F 𝒱 δ s g) a α
theorem move_sum {T : Type} (S : Finset T) (g : GL (Fin N) K) (α : T → EndValuedBanachSpace F 𝒱) :
    move δ s g (∑ i ∈ S, α i) = ∑ i ∈ S, move δ s g (α i) := map_sum (moveContinuousLinearMap F 𝒱 δ s g) α S

theorem tr_one : tr δ 1 1 α = α := by
  funext u v
  simp only [tr, F.pull_one, map_one]
  simp [Matrix.one_apply, ite_smul]

theorem move_one : move δ s 1 α = α := by cases s <;> simp only [move, inv_one, tr_one]

theorem move_comm {t} (n : s ≠ t) (g h : GL (Fin N) K) : move δ s g (move δ t h α) = move δ t h (move δ s g α) := by
  cases s <;> cases t <;> first | exact (n rfl).elim | simp only [move, tr_tr, mul_one, one_mul]

theorem approx_move {U} (hU : Affinoid U) {α : Chars Kˣ ℂ_[p] → EndValuedBanachSpace F 𝒱} (h : Approx U α) (s) (g : GL (Fin N) K) :
    Approx U fun χ => move χ s g (α χ) := by
  have e (χ : Chars Kˣ ℂ_[p]) (g : GL (Fin N) K) (u v) : 𝒱.loc χ g u v = χ g.det * 𝒱.loc (1 : Chars Kˣ ℂ_[p]) g u v := by
    simp [Weight.twist]
  have (g k : GL (Fin N) K) : Approx U fun χ => tr χ g k (α χ) :=
    ((Approx.apply (g.det * k.det)).smul hU (h.unif.map (trL F 𝒱 1 g k)).approx).congr fun χ _ => by
      show _ • tr 1 g k _ = _
      funext u v
      simp only [tr, e χ, Pi.smul_apply, Finset.smul_sum, smul_smul, map_mul, Units.val_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congr_arg₂ _ (by ring) rfl
  cases s <;> exact this _ _

variable (F 𝒱) in
theorem level_move (c s) (g : GL (Fin N) K) : ∀ᶠ n in atTop, ∀ δ (α : EndValuedBanachSpace F 𝒱), Level δ c α → Level δ n (move δ s g α) := by
  filter_upwards [PS.eventually_conj g c, PS.eventually_conj g⁻¹ c, eventually_ge_atTop c] with n a b le δ α h t u hu
  obtain rfl | ne := eq_or_ne t s
  · obtain ⟨v, hv, e⟩ : ∃ v ∈ cong K N c, onSide t g u = onSide t v g := by
      cases t
      exacts [⟨_, a u hu, by simp⟩, ⟨_, b u hu, by simp [mul_assoc]⟩]
    rw [← move_onSide, e, move_onSide, h t v hv]
  · rw [move_comm ne, h.mono le t u hu]

variable (F 𝒱 δ) in
def testVectors : Submodule ℂ_[p] (EndValuedBanachSpace F 𝒱) where
  carrier := {α | ∃ c, Level δ c α}
  zero_mem' := ⟨0, fun s g _ => map_zero (moveContinuousLinearMap F 𝒱 δ s g)⟩
  add_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨max a b, fun s g m => (map_add (moveContinuousLinearMap F 𝒱 δ s g) _ _).trans
    (congrArg₂ _ (h.mono (le_max_left ..) s g m) (k.mono (le_max_right ..) s g m))⟩
  smul_mem' _ _ := .imp fun _ h s g m => by rw [move_smul, h s g m]

theorem move_mem (h : α ∈ testVectors F 𝒱 δ) (s) (g : GL (Fin N) K) : move δ s g α ∈ testVectors F 𝒱 δ :=
  Exists.elim h fun c h => (level_move F 𝒱 c s g).exists.imp fun _ k => k _ _ h

variable (δ) in
def pr (s : Bool) (α : EndValuedBanachSpace F 𝒱) : EndValuedBanachSpace F 𝒱 := Λ.mean fun k => move δ s k α

theorem proj_eq : Λ.proj δ α = pr δ Λ true (pr δ Λ false α) := rfl

variable (F 𝒱) in
theorem exists_pr_eq_sum_move (c : ℕ) : ∃ (T : Type) (_ : Fintype T) (w : T → ℂ_[p]) (k : T → Λ.J),
    ∀ {δ} {α : EndValuedBanachSpace F 𝒱}, Level δ c α → ∀ s, pr δ Λ s α = ∑ i, w i • move δ s (k i) α := by
  obtain ⟨T, _, w, k, -, h⟩ := exists_mean Λ c
  exact ⟨T, _, w, k, fun l s => h (l.inv s id)⟩

theorem level_lineProj (h : Level δ c α) (s) : Level δ c (pr δ Λ s α) := fun t u hu => by
  obtain ⟨T, _, w, k, e⟩ := exists_pr_eq_sum_move F 𝒱 Λ c
  simp only [e h, move_sum, move_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  obtain rfl | ne := eq_or_ne t s
  · obtain ⟨v, hv, e⟩ : ∃ v ∈ cong K N c, onSide t (k i).1 u = onSide t v (k i).1 := by
      cases t
      exacts [⟨_, PS.conj_mem (PS.le_K0 Λ.int (k i).2) hu, by simp⟩, ⟨_, PS.conj_mem (PS.le_K0 Λ.int (k i)⁻¹.2) hu, by simp [mul_assoc]⟩]
    rw [← move_onSide, e, move_onSide, h t v hv]
  · rw [move_comm ne, h t u hu]

theorem move_pr_eq_mean (h : α ∈ testVectors F 𝒱 δ) (s t) (g : GL (Fin N) K) :
    move δ t g (pr δ Λ s α) = Λ.mean fun k => move δ t g (move δ s k α) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨T, _, w, k, -, e⟩ := exists_mean Λ c
  simp only [pr, e (h.inv s fun x => x), e (h.inv s (move δ t g)), move_sum, move_smul]

theorem move_pr_comm_of_ne (h : α ∈ testVectors F 𝒱 δ) {t} (n : t ≠ s) (g : GL (Fin N) K) : move δ t g (pr δ Λ s α) = pr δ Λ s (move δ t g α) := by
  rw [move_pr_eq_mean Λ h]; simp only [pr, move_comm n]

theorem move_proj_eq_smul (h : α ∈ testVectors F 𝒱 δ) (k : Λ.J) : move δ s k (pr δ Λ s α) = (Λ.ϰ k : ℂ_[p]) • pr δ Λ s α := by
  rw [move_pr_eq_mean Λ h, pr, ← mean_onSide Λ (h.choose_spec.inv s fun x => x) (!s)]
  simp only [← move_onSide]; cases s <;> rfl

theorem has_proj (h : α ∈ testVectors F 𝒱 δ) : Λ.Has δ (Λ.proj δ α) := by
  have m : pr δ Λ false α ∈ testVectors F 𝒱 δ := Exists.imp (fun _ h => level_lineProj Λ h _) h
  rintro (_ | _) k
  · obtain ⟨c, l⟩ := m
    obtain ⟨T, _, w, k', e⟩ := exists_pr_eq_sum_move F 𝒱 Λ c
    rw [proj_eq, move_pr_comm_of_ne Λ ⟨c, l⟩ (by decide), move_proj_eq_smul Λ h, e l, e fun s g m => by rw [move_smul, l s g m]]
    simp only [move_smul, Finset.smul_sum, smul_comm (Λ.ϰ k : ℂ_[p])]
  · exact move_proj_eq_smul Λ m k

theorem approx_proj {U} (hU : Affinoid U) {α : Chars Kˣ ℂ_[p] → EndValuedBanachSpace F 𝒱} (h : Approx U α) (l : ∀ χ ∈ U, Level χ c (α χ)) :
    Approx U fun χ => Λ.proj χ (α χ) := by
  obtain ⟨T, _, w, k, e⟩ := exists_pr_eq_sum_move F 𝒱 Λ c
  have {α : Chars Kˣ ℂ_[p] → EndValuedBanachSpace F 𝒱} (h : Approx U α) (l : ∀ χ ∈ U, Level χ c (α χ)) (s) : Approx U fun χ => pr χ Λ s (α χ) :=
    (UnifLim.sum _ fun i _ => ((Approx.const (w i)).smul hU (approx_move hU h s _)).unif).approx.congr fun χ m => (e (l χ m) s).symm
  exact this (this h l false) (fun χ m => level_lineProj Λ (l χ m) _) true

theorem exists_limit {V : Type} [AddCommGroup V] [Module ℂ_[p] V] (f : ℕ → V →ₗ[ℂ_[p]] X) :
    ∃ Z : V →ₗ[ℂ_[p]] X, ∀ v a, (∀ᶠ n in atTop, f n v = a) → Z v = a := by
  let q : (ℕ → X) →ₗ[ℂ_[p]] Filter.Germ (atTop : Filter ℕ) X := ⟨⟨Filter.Germ.ofFun, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨r, e⟩ := (q ∘ₗ .pi fun _ => .id).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 fun _ _ => Filter.Germ.const_inj.1)
  exact ⟨r ∘ₗ q ∘ₗ .pi f, fun v a h => (congrArg r (Filter.Germ.coe_eq.2 h)).trans (LinearMap.congr_fun e a)⟩

variable (F 𝒱 δ) in
theorem exists_linearMap_eq_proj : ∃ P : EndValuedBanachSpace F 𝒱 →ₗ[ℂ_[p]] EndValuedBanachSpace F 𝒱, ∀ α ∈ testVectors F 𝒱 δ, Λ.proj δ α = P α := by
  choose T _ w k e using exists_pr_eq_sum_move F 𝒱 Λ
  choose P h using fun s => exists_limit fun c => ∑ i, w c i • (moveContinuousLinearMap F 𝒱 δ s (k c i)).toLinearMap
  have {c} {α : EndValuedBanachSpace F 𝒱} (l : Level δ c α) (s) : P s α = pr δ Λ s α := h s α _ ((eventually_ge_atTop c).mono fun n le => by
    rw [e n (l.mono le), LinearMap.sum_apply]; rfl)
  exact ⟨P true ∘ₗ P false, fun α ⟨c, l⟩ => by rw [LinearMap.comp_apply, this l, this (level_lineProj Λ l _), proj_eq]⟩

theorem pr_move_eq_smul (h : α ∈ testVectors F 𝒱 δ) (k : Λ.J) : pr δ Λ s (move δ s k α) = (Λ.ϰ k : ℂ_[p]) • pr δ Λ s α := by
  simp only [pr, ← move_onSide]; exact mean_onSide Λ (h.choose_spec.inv s fun x => x) s k

theorem proj_mem₂ (h : α ∈ testVectors F 𝒱 δ) (s) : pr δ Λ s α ∈ testVectors F 𝒱 δ := Exists.imp (fun _ h => level_lineProj Λ h _) h

theorem proj_move (h : α ∈ testVectors F 𝒱 δ) (k : Λ.J) : Λ.proj δ (move δ s k α) = (Λ.ϰ k : ℂ_[p]) • Λ.proj δ α := by
  cases s
  · rw [← has_proj Λ h false, proj_eq, proj_eq, move_pr_comm_of_ne Λ (proj_mem₂ Λ h _) (by decide), move_proj_eq_smul Λ h, pr_move_eq_smul Λ h]
  · rw [proj_eq, proj_eq, ← move_pr_comm_of_ne Λ h (by decide), pr_move_eq_smul Λ (proj_mem₂ Λ h _)]

theorem lineProj_eq_self (h : ∀ k : Λ.J, move δ s k α = (Λ.ϰ k : ℂ_[p]) • α) : pr δ Λ s α = α := by
  simp only [pr, Line.mean, h, inv_smul_smul₀ (Units.ne_zero _), avg_const]

end ArtinSoluble.L.Multivectors.NewVectorScalars
