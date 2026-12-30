import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.Limit

open Filter Matrix Fintype Topology
open scoped NNReal
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open FiniteVariables Finset Function
open PeriodBoundConeSystems
variable {A : Arith} {w : ℕ} {𝒮 : PrimeJetSystems A w} {σ σ' : Type} [Fintype σ] [Fintype σ'] {b : Base} {ι : ExponentialSizeIndexSets b} {q : ℕ → Nat.Primes} {t : ℕ → ℝ} {ϱ ϱ' : ℝ≥0}
theorem MeanCondition.eq {f g : Pt ι → ℝ} {c c'} (h : MeanCondition f c) (h' : MeanCondition g c') (B : Bnd f) (B' : Bnd g) (l : ∀ᶠ x in ae ι, f x = g x) : c = c' :=
  le_antisymm (h.le h' B B' fun _ e => l.mono fun _ a => a.le.trans (le_add_of_nonneg_right e.le))
    (h'.le h B' B fun _ e => l.mono fun _ a => a.ge.trans (le_add_of_nonneg_right e.le))
theorem MeanCondition.sum {f : σ → Pt ι → ℝ} {c : σ → ℝ} (h : ∀ α, MeanCondition (f α) (c α)) : MeanCondition (fun x => ∑ α, f α x) (∑ α, c α) :=
  (tendsto_finset_sum _ fun α _ => h α).congr fun j => by rw [← sum_div, sum_comm]
theorem Bnd.sum {f : σ → Pt ι → ℝ} (h : ∀ α, Bnd (f α)) : Bnd fun x => ∑ α, f α x := by
  choose C h using h
  exact ⟨∑ α, C α, (eventually_all.2 h).mono fun _ h s => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => h α s)⟩
section
variable {F k F' k' : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b k) [∀ j, Field (F' j)] [∀ j, Field (k' j)]
  {W' : ∀ j, LeveledPartitionPartyModel (F' j)} (S' : Sys W' b k') {z z' : ∀ j, ι.ι j → (W j).M.F} (h : Tight W z) (h' : Tight W z')
include h h'
theorem inner_limit_eq_of_eventually_eq {y y' : ∀ j, ι.ι j → (W' j).M.F} (t : Tight W' y) (t' : Tight W' y')
    (l : ∀ᶠ x in ae ι, ip (z x.1 x.2) (z' x.1 x.2) = ip (y x.1 x.2) (y' x.1 x.2)) : ip (S.par z) (S.par z') = ip (S'.par y) (S'.par y') :=
  (mean_inner_of_tight S h h').eq (mean_inner_of_tight S' t t') (bounded_inner_of_tight h h') (bounded_inner_of_tight t t') l
theorem inner_limit_eq_sum {y y' : σ → ∀ j, ι.ι j → (W' j).M.F} (t : ∀ α, Tight W' (y α)) (t' : ∀ α, Tight W' (y' α))
    (l : ∀ᶠ x in ae ι, ip (z x.1 x.2) (z' x.1 x.2) = ∑ α, ip (y α x.1 x.2) (y' α x.1 x.2)) : ip (S.par z) (S.par z') = ∑ α, ip (S'.par (y α)) (S'.par (y' α)) :=
  (mean_inner_of_tight S h h').eq (.sum (f := fun α x => ip (y α x.1 x.2) (y' α x.1 x.2)) fun α => mean_inner_of_tight S' (t α) (t' α)) (bounded_inner_of_tight h h') (.sum fun α => bounded_inner_of_tight (t α) (t' α)) l
theorem par_mean {N : ℕ} (l : ∀ᶠ x in ae ι, N * dist (z x.1 x.2) (z' x.1 x.2) ^ 2 = nrm (z' x.1 x.2) ^ 2) : N * dist (S.par z) (S.par z') ^ 2 = nrm (S.par z') ^ 2 := by
  simpa [coneInner_self] using (MeanCondition.sum (σ := Fin N) (f := fun _ x => dist (z x.1 x.2) (z' x.1 x.2) ^ 2) fun _ => S.par_dist _ _ h h').eq (mean_inner_of_tight S h' h')
    (.sum fun _ => bounded_dist_sq_of_tight h h') (bounded_inner_of_tight h' h') (l.mono fun _ e => by simpa [coneInner_self] using e)
end
theorem JointlyUniform.ind {R τ : Type} [Fintype R] {E : σ → NameSampleSpace → R} (u : JointlyUniform E) {a : σ} {i : τ → σ} (h : ∀ y, i y ≠ a) : Indep (E a) fun ω y => E (i y) ω := u.indep_of_ne h
theorem Wt.add {p : ℕ} {a a' : JetWeights₂ σ p w} (h : Wt ϱ a) (h' : Wt ϱ' a') : Wt (ϱ + ϱ') (a + a') := fun α l => sum_add_distrib.trans_le (add_le_add (h α l) (h' α l))
theorem Wt.on {p : ℕ} {a : JetWeights₂ Unit p w} (h : Wt ϱ a) (α : σ) : Wt ϱ (onR α a) := fun γ l =>
  (sum_le_sum fun _ _ => by unfold onR; split_ifs; exacts [le_rfl, zero_le]).trans (h () l)
theorem Wt.sum {p : ℕ} {B : Type} (s : Finset B) {a : B → JetWeights₂ σ p w} (h : ∀ i, Wt ϱ (a i)) : Wt (s.card • ϱ) (∑ i ∈ s, a i) := fun α l => by
  simp only [Finset.sum_apply]
  exact sum_comm.trans_le (sum_le_card_nsmul _ _ _ fun i _ => h i α l)
theorem inner_intJetSum_nonneg {q : Nat.Primes} {t : ℝ} (a : JetWeights₂ σ q.1 w) (a' : JetWeights₂ σ' q.1 w) (V V') : 0 ≤ ip (zk 𝒮 q t a V) (zk 𝒮 q t a' V') := by
  unfold zk
  split_ifs with h h' h'
  · exact inner_scaledJetSum_nonneg h.choose_spec.1.1 scaledJetSum_fixed
  · exact (coneInner_zero_right _).ge
  · exact ((coneInner_comm _ _).trans (coneInner_zero_right _)).ge
  · exact (coneInner_zero_right _).ge
theorem star_hat {N β m : ℕ} [NeZero m] (h : m ≤ β) (h2 : 2 ≤ β) {G : ℕ → ℕ} (i : Injective G) {I : Finset Name} (n : ∀ i, nm β (G i) ∉ I) {V : NameSampleSpace → ℤ}
    (d : DependsOn V (I : Set Name)) {E₀ : NameSampleSpace → ZMod m} (u : JetTheory.Unif E₀) : ∃ E : Option (Fin N) → NameSampleSpace → ZMod m, JointlyUniform E ∧
      ∀ o, pr (fun ω => E o ω ≠ (o.elim V (fun i => iv (coord β (G i))) ω : ℤ)) ≤ pr (fun ω => E₀ ω ≠ JetTheory.rs m V ω) + m / β := by
  have : NeZero β := ⟨by omega⟩
  choose F f _ e using fun i => Vars.exists_res h (Vars.unif_coord_one h2 (G i)) (Vars.indep_const (Vars.unif_coord_one h2 (G i)).1)
  have k := indepF_of_disjoint (Z := fun o : Option (Fin N) => o.elim V fun i => iv (coord β (G i))) (I := fun o => o.elim I fun i => {nm β (G i)})
    (by rintro (_ | i); exacts [d, fun _ _ e => congrArg (fun x : ZMod β => (x.val : ℤ)) (Vars.dependsOn_coord _ _ e)])
    (by rintro (_ | x) (_ | y) z
        exacts [absurd rfl z, disjoint_singleton_right.2 (n _), disjoint_singleton_left.2 (n _),
          disjoint_singleton.2 fun e => z (congrArg _ (Fin.ext (i (congrArg Prod.snd e))))])
  obtain ⟨E, a, -, c⟩ := joint k (Vars.indep_const (Loc.pi k.1)) (V := fun o ω => ((o.elim V (fun i => iv (coord β (G i))) ω : ℤ) : ZMod m))
    (E₀ := fun o => o.elim E₀ fun i => F i) (fun _ _ _ e => congrArg _ e) (by rintro (_ | i); exacts [u, f i])
  refine ⟨E, unif_inst a, fun o => (c o).trans ?_⟩
  rcases o with _ | i
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_of_le (eventProb_nonneg _) (by simpa [iv] using e i)
variable {a a' : ∀ j, JetWeights₂ σ (q j).1 w} {V V' : IntegerVariableFamily ι σ} (c : IsLogPrimeScale b q t) {k : ℕ → Type} [∀ j, Field (k j)] (S : Sys (fun j => A.res (q j)) b k)
variable (𝒮 t) in
abbrev pz (a : ∀ j, JetWeights₂ σ (q j).1 w) (V : IntegerVariableFamily ι σ) : S.X ι := S.par fun j s => zk 𝒮 _ (t j) (a j) (V j s)
include c
theorem inner_limitJetSum_nonneg {a' : ∀ j, JetWeights₂ σ' (q j).1 w} (wt : ∀ j, Wt ϱ (a j)) (wt' : ∀ j, Wt ϱ' (a' j)) (V V') : 0 ≤ ip (pz 𝒮 t S a V : S.X ι) (pz 𝒮 t S a' V') :=
  le_inner_limit_of_eventually_le S (tight_intJetSum c wt V) (tight_intJetSum c wt' V') (.of_forall fun _ => inner_intJetSum_nonneg _ _ _ _)
theorem productJetSum_single {a : ∀ j, JetWeights₂ Unit (q j).1 w} (wt : ∀ j, Wt ϱ (a j)) (h : Hh q w t V) (α) : pz 𝒮 t S a (fun j s _ => V j s α) = pz 𝒮 t S (fun j => onR α (a j)) V :=
  ((limit_intJetSum_restrict_embedding c (fun j => (wt j).on α) S ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ (fun _ _ n => if_neg fun e => n ⟨(), e.symm⟩) h).trans
    (congrArg S.par (funext₂ fun _ _ => congrArg₂ _ (funext fun _ => if_pos rfl) rfl))).symm
section
variable (wt : ∀ j, Wt ϱ (a j)) (wt' : ∀ j, Wt ϱ' (a' j)) (h : Hh q w t V)
include wt wt'
theorem productJetSum_add : pz 𝒮 t S (fun j => a j + a' j) V = pz 𝒮 t S a V ⊞₂ pz 𝒮 t S a' V := by
  simp only [pz, intJetSum_add]; exact S.par_box _ _ (tight_intJetSum c wt V) (tight_intJetSum c wt' V)
include h
theorem inner_limitJetSum_eq (h' : Hh q w t V') : ip (pz 𝒮 t S a V) (pz 𝒮 t S a' V) = ip (pz 𝒮 t S a V') (pz 𝒮 t S a' V') :=
 by
  obtain ⟨_, u, e⟩ := h.ex (𝒮 := 𝒮) c
  obtain ⟨_, u', e'⟩ := h'.ex (𝒮 := 𝒮) c
  refine inner_limit_eq_of_eventually_eq S S (tight_intJetSum c wt V) (tight_intJetSum c wt' V) (tight_intJetSum c wt V') (tight_intJetSum c wt' V') ?_
  filter_upwards [u.1, u'.1, e, e', c.seven] with x u u' e e' s
  rw [e, e, e', e', inner_scaledJetSum_eq_of_uniform s u u']
theorem gram_inner_limitJetSum_eq_sum : ip (pz 𝒮 t S a V) (pz 𝒮 t S a' V) =
    ∑ α, ip (pz 𝒮 t S (fun j x => a j (α, x.2)) fun j s (_ : Unit) => V j s α) (pz 𝒮 t S (fun j x => a' j (α, x.2)) fun j s (_ : Unit) => V j s α) := by
  obtain ⟨E, u, e⟩ := h.ex (𝒮 := 𝒮) c
  choose F f g using fun α => (h.sub (e := fun _ : Unit => α) fun _ _ _ => rfl).ex (𝒮 := 𝒮) c
  have T := fun α => tight_intJetSum (𝒮 := 𝒮) (a := fun j (x : Unit × _) => a j (α, x.2)) c (fun j _ => wt j α) fun j s _ => V j s α
  have T' := fun α => tight_intJetSum (𝒮 := 𝒮) (a := fun j (x : Unit × _) => a' j (α, x.2)) c (fun j _ => wt' j α) fun j s _ => V j s α
  refine inner_limit_eq_sum S S (tight_intJetSum c wt V) (tight_intJetSum c wt' V) T T' ?_
  filter_upwards [u.1, e, eventually_all.2 fun α => (f α).1, eventually_all.2 g, c.seven] with x u e f g s
  obtain ⟨X, -, -, v, -⟩ := exists_fresh (ZMod ((q x.1).1 ^ w)) ∅
  rw [e, e, inner_scaledJetSum_eq_sum s u v]
  exact sum_congr rfl fun α _ => by rw [g, g, inner_scaledJetSum_eq_of_uniform s (jointlyUniform_single v) (f α)]
end
theorem limitJetSum_renaming_near (wt : ∀ j, Wt ϱ (a j)) (h : Hh q w t V) (g : ∀ j, ι.ι j → Ren) : Hh q w t (fun j s α => variableMap₂ (g j s) (V j s α)) ∧
    Nea (W := fun j => A.res (q j)) (fun j s => g j s • zk 𝒮 _ (t j) (a j) (V j s)) fun j s => zk 𝒮 _ (t j) (a j) fun α => variableMap₂ (g j s) (V j s α) := by
  have r : ∀ x : Pt ι, ∀ E : σ → NameSampleSpace → ZMod ((q x.1).1 ^ w), Hat (t x.1) E (V x.1 x.2) → Hat (t x.1) (fun α => variableMap₂ (g x.1 x.2) (E α)) fun α => variableMap₂ (g x.1 x.2) (V x.1 x.2 α) :=
    fun x E a => ⟨a.1.variableMap₃ _, fun α => ⟨(a.2 α).1.variableMap₅ _, (parts_lemma122 _ (a.1.one α).1 ((a.2 α).1.comp _)).trans_le (a.2 α).2⟩⟩
  have h' : Hh q w t fun j s α => variableMap₂ (g j s) (V j s α) := Eventually.mono h fun x ⟨E, a⟩ => ⟨_, r x E a⟩
  refine ⟨h', .trans (.of_eq ?_) (intJetSum_near (E := fun j s α => variableMap₂ (g j s) ((if h : ∃ E : σ → NameSampleSpace → ZMod ((q j).1 ^ w), Hat (t j) E (V j s) then h.choose else 0) α))
    c wt h' (.of c (Eventually.mono h fun x a => r x _ (by rw [dif_pos a]; exact a.choose_spec)))).symm⟩
  filter_upwards [h, c.seven] with x a s
  simp only [zk, dif_pos a]
  exact renaming_smul_scaledJetSum s a.choose_spec.1 _
theorem limitJetSum_linear_change [∀ j, Fact ((q j).1 ^ w).Prime] {a : ∀ j, JetWeights₂ Unit (q j).1 w} (wt : ∀ j, Wt ϱ (a j)) (h : Hh q w t V) (h' : Hh q w t V') (M : ℕ → Matrix σ σ ℤ)
    (d : ∀ᶠ j in (b.U : Filter ℕ), ((M j).det : ZMod ((q j).1 ^ w)) ≠ 0) (l : ∀ α, Sml t fun j s ω => ∑ γ, M j α γ * V j s γ ω - V' j s α ω) :
    pz 𝒮 t S (fun j => alR σ (a j)) V' = pz 𝒮 t S (fun j => alR σ (a j)) V := by
  obtain ⟨E, u, -⟩ := h.ex (𝒮 := 𝒮) c
  have wt' : ∀ j, Wt ϱ (alR σ (a j)) := fun j _ => wt j ()
  have k := ((ae_lev d).and (u.1.and c.seven)).mono fun x s => scaledJetSum_linear_change_of_det_ne_zero (𝒮 := 𝒮) (t := t x.1) s.2.2 s.2.1 (a x.1) ((M x.1).map (↑))
    fun z => s.1 (((Int.castRingHom (ZMod ((q x.1).1 ^ w))).map_det (M x.1)).trans z)
  refine (limit_intJetSum_eq_limit_scaledJetSum (E := fun j s α ω => ∑ γ, (M j).map (↑) α γ * E j s γ ω) c wt' S h' ⟨k.mono fun _ => And.left, fun α => (Sml.pi c.1 u.2).two (l α)
    (fun j _ x y => ∑ γ, M j α γ * x γ + y) (.of_forall fun _ _ => ?_)⟩).trans
    ((par_ae S (tight_scaledJetSum c wt' _) (tight_scaledJetSum c wt' _) (k.mono fun _ => And.right)).trans (limit_intJetSum_eq_limit_scaledJetSum c wt' S h u).symm)
  simp [mul_sub]
theorem hasHat_of_admissible {β : ℕ → ℕ} {V : IndexedVariables ι} (l : ∀ᶠ j in (b.U : Filter ℕ), ((q j).1 ^ w : ℕ) * t j ^ 5 ≤ β j) (h : AdmI t β V) : Hh q w t fun j s (_ : Unit) => V j s := by
  refine ae_all ((l.and (h.and (c.1.eventually_ge_atTop 2))).mono fun j ⟨l, h, T⟩ s => ?_)
  have p : (1 : ℝ) ≤ ((q j).1 ^ w : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (q j).2.pos
  have p5 : (2 : ℝ) ≤ t j ^ 5 := T.trans (le_self_pow₀ (by linarith) (by omega))
  have b2 : (2 : ℝ) ≤ β j := by nlinarith
  obtain ⟨E, u, e⟩ := (h s).hat (by exact_mod_cast b2) ((q j).1 ^ w) (by rw [← Nat.cast_le (α := ℝ)]; nlinarith)
  refine ⟨fun _ => E, jointlyUniform_single u, fun _ => ⟨(h s).1, e.trans ?_⟩⟩
  have : (((q j).1 ^ w : ℕ) : ℝ) / β j ≤ (t j)⁻¹ ^ 5 := by rw [inv_pow, div_le_iff₀ (by linarith), ← div_eq_inv_mul, le_div_iff₀ (by linarith)]; exact l
  have i : (t j)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos T
  have z : 0 ≤ (t j)⁻¹ ^ 4 := by positivity
  show _ ≤ (t j)⁻¹ ^ 4
  rw [pow_succ _ 4] at this ⊢
  nlinarith
variable {a : ∀ j, JetWeights₂ Unit (q j).1 w} (wt : ∀ j, Wt ϱ (a j)) {β : ℕ → ℕ} {G : ℕ → ℕ → ℕ} {V : IndexedVariables ι} {𝓘 : ℕ → Finset Name}
  (l : ∀ᶠ j in (b.U : Filter ℕ), ((q j).1 ^ w : ℕ) * t j ^ 5 ≤ β j) (n : ∀ j, (∀ i, nm (β j) (G i j) ∉ 𝓘 j) ∧ Injective (G · j))
  (d : ∀ᶠ j in (b.U : Filter ℕ), ∀ s, DependsOn (V j s) (𝓘 j : Set Name)) (h : Hh q w t fun j s (_ : Unit) => V j s)
  (x : ∀ i, AdmI t β fun j s => iv (coord (β j) (G i j)) + V j s) (x' : ∀ i, AdmI t β (ι := ι) fun j _ => iv (coord (β j) (G i j)))
include l n d h
theorem exists_hat_star (N : ℕ) : ∃ E : HatVariableFamily ι (Option (Fin N)) q w, IsUniformHatOf t E fun j s o => o.elim (V j s) fun i => iv (coord (β j) (G i j)) := by
  have : ∀ᶠ y in ae ι, ∃ E : Option (Fin N) → NameSampleSpace → ZMod ((q y.1).1 ^ w), JointlyUniform E ∧ Loc (V y.1 y.2) ∧
      ∀ o, pr (fun ω => E o ω ≠ (o.elim (V y.1 y.2) (fun i => iv (coord (β y.1) (G i y.1))) ω : ℤ)) ≤ (t y.1)⁻¹ ^ 4 + (t y.1)⁻¹ ^ 5 := by
    filter_upwards [h, ae_lev l, ae_lev d, ae_lev (c.1.eventually_ge_atTop 2)] with y ⟨F, f⟩ l d T
    have p : (1 : ℝ) ≤ ((q y.1).1 ^ w : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (q y.1).2.pos
    have p5 : (2 : ℝ) ≤ t y.1 ^ 5 := T.trans (le_self_pow₀ (by linarith) (by omega))
    have b2 : (2 : ℝ) ≤ β y.1 := by nlinarith
    obtain ⟨E, u, e⟩ := star_hat (N := N) (by rw [← Nat.cast_le (α := ℝ)]; nlinarith) (by exact_mod_cast b2) (n _).2 (n _).1 (d y.2) (JointlyUniform.row f.1 ())
    exact ⟨E, u, (f.2 ()).1, fun o => (e o).trans (add_le_add (f.2 ()).2 (by
      rw [inv_pow, div_le_iff₀ (by linarith), ← div_eq_inv_mul, le_div_iff₀ (by linarith)]; exact l))⟩
  obtain ⟨E, e⟩ := Filter.skolem.1 this
  refine ⟨fun j s => E ⟨j, s⟩, e.mono fun _ => And.left, fun o => .mass c fun ε p => ?_⟩
  filter_upwards [e, inv_small c 3 _ (half_pos p), inv_small c 4 _ (half_pos p)] with y e u v
  refine ⟨(e.1.row o).1, Loc.comp (by cases o; exacts [e.2.1, loc_iv _ _]) _, (e.2.2 o).trans (by linarith)⟩
include wt x'
theorem star_perp (i : ℕ) : ip (pz 𝒮 t S a fun j s _ => V j s) (pz 𝒮 t S a fun j _ _ => iv (coord (β j) (G i j))) = 0 := by
  obtain ⟨E, u⟩ := exists_hat_star c l n d h (i + 1)
  have e₀ : pz 𝒮 t S a _ = _ := limit_intJetSum_eq_limit_scaledJetSum c wt S h (u.sub (e := fun _ : Unit => none) fun _ _ _ => rfl)
  have e₁ : pz 𝒮 t S a _ = _ := limit_intJetSum_eq_limit_scaledJetSum c wt S (hasHat_of_admissible c l (x' i)) (u.sub (e := fun _ : Unit => some (Fin.last i)) fun _ _ _ => rfl)
  rw [e₀, e₁]
  refine inner_limit_eq_of_tendsto S (tight_scaledJetSum c wt _) (tight_scaledJetSum c wt _) (tendsto_const_nhds.congr' (u.1.mono fun y u => (inner_scaledJetSum_eq_zero_of_indep ?_ scaledJetSum_fixed).symm))
  exact (u.ind fun _ : Unit => Option.some_ne_none _).mono (fun _ _ e => funext fun _ => e) fun _ _ e => e
include x
theorem star_lim (N : ℕ) : (∀ i < N, pz 𝒮 t S a (fun j s _ => iv (coord (β j) (G i j)) + V j s) ⊞₂ pz 𝒮 t S a (fun j _ _ => iv (coord (β j) (G i j))) =
      pz 𝒮 t S a (fun j s _ => V j s) ⊞₂ pz 𝒮 t S a fun j _ _ => iv (coord (β j) (G i j))) ∧ (0 < N →
    N * dist (sN (fun i => pz 𝒮 t S a (fun j s _ => iv (coord (β j) (G i j)) + V j s) ⊞₂ pz 𝒮 t S a fun j _ _ => iv (coord (β j) (G i j))) N)
      (pz 𝒮 t S a fun j s _ => V j s) ^ 2 = nrm (pz 𝒮 t S a fun j s _ => V j s) ^ 2) := by
  obtain ⟨E, u⟩ := exists_hat_star c l n d h N
  have T := fun F : HatVariableFamily ι Unit q w => tight_scaledJetSum (𝒮 := 𝒮) c wt F
  have e₀ : pz 𝒮 t S a _ = _ := limit_intJetSum_eq_limit_scaledJetSum c wt S h (u.sub (e := fun _ : Unit => none) fun _ _ _ => rfl)
  have e₁ : ∀ i : Fin N, pz 𝒮 t S a _ = _ := fun i => limit_intJetSum_eq_limit_scaledJetSum c wt S (hasHat_of_admissible c l (x' i)) (u.sub (e := fun _ : Unit => some i) fun _ _ _ => rfl)
  have st := fun i : Fin N => (u.1.and c.seven).mono fun y s => scaledJetSum_add_vars_boxAdd (𝒮 := 𝒮) (t := t y.1) s.2 s.1 (Option.some_ne_none i) (a y.1)
  have e₂ : ∀ i : Fin N, pz 𝒮 t S a _ = _ := fun i => limit_intJetSum_eq_limit_scaledJetSum (E := fun j s _ ω => E j s (some i) ω + E j s none ω) c wt S (hasHat_of_admissible c l (x i))
    ⟨(st i).mono fun _ => And.left, fun _ => (u.2 (some i)).two (u.2 none) (fun _ _ => (· + ·)) (.of_forall fun _ _ => by simp; ring)⟩
  let z : ℕ → ∀ j, ι.ι j → (A.res (q j)).M.F := fun i j s => if p : i < N then zc 𝒮 _ (t j) (onR none (a j) + onR (some ⟨i, p⟩) (a j)) (E j s) else 0
  have Tz : ∀ i < N, Tight (fun j => A.res (q j)) (z i) := fun i p => by
    simpa only [z, dif_pos p] using tight_scaledJetSum c (fun j => ((wt j).on none).add ((wt j).on _)) E
  have e₃ : ∀ i < N, pz 𝒮 t S a (fun j s _ => iv (coord (β j) (G i j)) + V j s) ⊞₂ pz 𝒮 t S a (fun j _ _ => iv (coord (β j) (G i j))) = S.par (z i) := fun i p =>
    (congrArg₂ _ (e₂ ⟨i, p⟩) (e₁ ⟨i, p⟩)).trans ((S.par_box _ _ (T _) (T _)).symm.trans
      (par_ae S ((T _).box (T _)) (Tz i p) ((st ⟨i, p⟩).mono fun _ s => by simp only [z, dif_pos p]; exact s.2)))
  refine ⟨fun i p => (e₃ i p).trans ((par_ae S (Tz i p) ((T _).box (T _)) ((u.1.and c.seven).mono fun _ s => ?_)).trans
    ((S.par_box _ _ (T _) (T _)).trans (congrArg₂ _ e₀ (e₁ ⟨i, p⟩)).symm)), fun N0 => ?_⟩
  · simp only [z, dif_pos p]
    rw [scaledJetSum_add, scaledJetSum_single s.2 s.1, scaledJetSum_single s.2 s.1]
  have B := limit_boxSum_of_tight S N Tz
  have Ts := B.1.smul (N : ℝ≥0)⁻¹
  rw [sN, bS_eq, HeightLimitLattices.boxSum_congr e₃, ← B.2, ← S.par_smul _ _ B.1, e₀]
  refine par_mean S Ts (T _) ((u.1.and c.seven).mono fun y s => ?_)
  rw [← bS_eq]
  exact mul_dist_mean_scaledJetSum_sq s.2 s.1 N0 (a y.1) (z := (z · y.1 y.2)) fun i => dif_pos i.2

end JetModuleSystems.U
