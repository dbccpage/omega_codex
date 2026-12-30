import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ScalesAndGrids
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.Limit
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.SplittingJetsValuesDigits
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Nw
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S Rc
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open JetTheory FiniteVariables U
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F} {𝓘 : ℕ → Finset Name}
abbrev βs (c : Rc A 𝕂 k ℛ 𝒞) (j : ℕ) := c.Q j ^ (8 * k + 4)
def At₀ (c : Rc A 𝕂 k ℛ 𝒞) : Prop := ∀ r ≤ 2 * k, ∃ y : AtomData c.g.toGlobalLocalConeSystem (c.hb c.Q) c.lg (βs c), Shows c.g.toGlobalLocalConeSystem c.𝒮 c.most c.lg (c.a₀ ·) (c.sc 4 ·) r (βs c) y.y
theorem at₀ : AllR fun c => At₀ c := fun k A dg 𝒮 𝒮₁ => by
  obtain ⟨C₀, hA⟩ := U.atomStatement_holds dg (2 * k) 𝒮
  filter_upwards [eventually_ge_atTop C₀] with C hC 𝕂 ℛ 𝒞 _ _ _ _ c e₁ e₂ _ e₄ r hr
  subst e₁ e₂ e₄
  obtain ⟨e, t, hA⟩ := hA (3 * c.C)
  obtain ⟨C', pq⟩ := c.prQ
  have := c.E_pos
  refine hA _ _ _ _ _ c.Q _ _ _ _ _ _ _ r hr ⟨c.Q_top, c.heightBound_admissible _, ?_⟩ ?_
  · filter_upwards [pq, c.eventually_log_pow_le₂ 2, c.tendsto_logScale_atTop₃.eventually_ge_atTop (8 * k + 4 : ℕ), c.rpow_le t, c.eventually_logScale_le₂, c.eventually_log_logScale_bounds₂, ((c.sc_Q 1 (r := 1 + 2) (i := 4) (by omega) (by omega)).const (C' * 2)).lt,
      (c.sc_Q 0 (r := 1 + 2) (i := 4) (by omega) (by omega)).lt, (c.sc_Q 0 (r := 1 + 1) (i := 4) (by omega) (by omega)).lt] with j p a b r l g u u' o
    have s : Real.log (βs c j : ℕ) ≤ c.κ j ^ 1 := by
      rw [Nat.cast_pow, Real.log_pow, pow_one]
      exact ((mul_le_mul_of_nonneg_right b ((Nat.cast_nonneg _).trans b)).trans_eq (sq _).symm).trans a.2
    have m := mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (c.sc 4 j))
    refine ⟨p.1, (mul_le_mul m r.2 (by positivity) (by positivity)).trans ?_, (mul_le_mul m r.1 (by positivity) (by positivity)).trans
      (le_max_of_le_right ?_), (mul_comm _ _).trans_le (p.2.2.trans_eq (div_mul_cancel₀ _ g.1.ne').symm)⟩
    · rw [mul_assoc, ← pow_add]
      exact_mod_cast le_min (by simpa using u'.le) (Rc.card_ge (i := 2 * c.τ j) p.2.1 (by exact_mod_cast l) (lt_of_eq_of_lt (by ring) u))
    · rw [mul_assoc, ← pow_succ]; exact_mod_cast (by simpa using o.le)
  · filter_upwards [c.eventually_log_pow_le₂ C₀, c.tau_le_log_and_log_lt_tau_add_one, c.apart (3 * c.C)] with j g t o
    refine ⟨rfl, g.1.trans ?_, ?_, Nat.cast_le.2 o.2.2, (congrArg _ (by ring)).le⟩
    · exact_mod_cast Nat.pow_le_pow_right (by have := c.C_pos; omega) (by omega)
    · rw [Rc.a₀, Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) t.1 _
def RenamingConditionForNameSets (𝓘 : ℕ → Finset Name) {ι} (y : c.K.S.X ι) : Prop := ∀ r, c.KeepsNames 𝓘 r → c.K.S.ren r y = y
theorem RenamingConditionForNameSets.stab {ι} {y : c.K.S.X ι} (h : RenamingConditionForNameSets 𝓘 y) (g : ∀ j, stab (Setoid.ker (CoordinateRestriction₂ (𝓘 j)))) : c.K.S.ren (fun j => g j) y = y := h _ (.of_forall fun j ω a m =>
  congrFun (congrFun (varMove_eq_iff_mem_stabilizer.2 (g j)⁻¹.2) ω) ⟨a, m⟩)
theorem inβ (I : c.WindowInRange v) : ∀ᶠ j in c.UU, 2 ≤ βs c j ∧ pw v (2 * k) j ≤ βs c j ∧ 0 < c.lg j ∧ (pw v (2 * k) j : ℝ) / βs c j ≤ (c.lg j)⁻¹ ^ 4 := by
  filter_upwards [I.eventually_windowPower_bounds₂ (2 * k), c.eventually_log_pow_le₂ 4, (c.τ_Q 8).lt, c.Q_top.eventually_ge_atTop 2, c.tendsto_logScale_atTop₃.eventually_gt_atTop 0] with j a b d e f
  have p : pw v (2 * k) j * c.Q j ≤ βs c j := (Nat.mul_le_mul_right _ a.2.2).trans (pow_succ (c.Q j) _ ▸ Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨e.trans (Nat.le_self_pow (by omega) _), (Nat.le_mul_of_pos_right _ (by omega)).trans p, f, ?_⟩
  rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_left (b.1.trans (show _ ≤ (c.Q j : ℝ) by exact_mod_cast d.le)) (Nat.cast_nonneg _)).trans (by exact_mod_cast p)
theorem eventually_exists_choice_fun {l : Filter ℕ} {P : ℕ → Type} [∀ j, Nonempty (P j)] {r : ∀ j, P j → Prop} (h : ∀ᶠ j in l, ∃ y, r j y) : ∃ f : ∀ j, P j, ∀ᶠ j in l, r j (f j) :=
  ⟨fun j => epsilon (r j), h.mono fun _ => epsilon_spec⟩
abbrev zr (v : Win c.F) (r j : ℕ) (E : NameSampleSpace → ZMod (pw v (2 * k) j)) := zc c.𝒮 (v j).p (c.lg j) (cf _ _ (c.a₀ j) (c.sc 4 j) fun _ : Unit => r) fun _ => E
theorem prod₁ (I : c.WindowInRange v) {H r} (z : AtomData c.g.toGlobalLocalConeSystem H c.lg (βs c)) (s : ∀ (ι : ExponentialSizeIndexSets c.b) (V : IndexedVariables ι), AdmI c.lg (βs c) V → c.red v (c.K.S.par fun j x => z.y j (V j x)) =
      (c.pl v).S.par fun j x => zh c.𝒮 (v j).p (c.lg j) (c.a₀ j) (c.sc 4 j) r (V j x)) {ι : ExponentialSizeIndexSets c.b} {y : c.K.S.X ι} {e : ∀ j, ι.ι j → ℕ} {E : ∀ j, ℕ → NameSampleSpace → ZMod (pw v (2 * k) j)}
    (h : ∀ᶠ j in c.UU, ∀ u, Unif (E j (e j u)) ∧ Indep (E j (e j u)) (CoordinateRestriction₂ (𝓘 j))) (p : c.K.S.gr e 1 y = y) (R : RenamingConditionForNameSets 𝓘 y) :
    0 ≤ ip (c.red v y) ((c.pl v).S.par fun j u => zr v r j (E j (e j u))) := by
  obtain ⟨J, o⟩ := exists_mem_limitsOfWordsOn c.g.K y
  choose G fr _ using fun j => fresh_names Unit (fun _ => βs c j) (J j ∪ 𝓘 j)
  let V j := iv (coord (βs c j) (G j ()))
  have dV j : DependsOn (V j) ({nm (βs c j) (G j ())} : Finset Name) := dependsOn_funOf (Vars.dependsOn_coord _ _) fun _ _ e => by simp only [V, iv, e]
  obtain ⟨E₀, q⟩ := eventually_exists_choice_fun (P := fun j => Unit → NameSampleSpace → ZMod (pw v (2 * k) j)) (r := fun j E₀ => Hat (c.lg j) E₀ (fun _ => V j) ∧ Indep (E₀ ()) (CoordinateRestriction₂ (𝓘 j)) ∧ U.Adm (c.lg j) (βs c j) (V j))
    ((inβ I).mono fun j ⟨a, b, t, d⟩ => by
      have : NeZero (βs c j) := ⟨by omega⟩
      have u := Vars.unif_coord_one a (G j ())
      obtain ⟨E₀, u₀, i, f⟩ := hats (β := fun _ : Unit => βs c j) (pw v (2 * k) j) (X := fun _ => coord _ (G j ())) (unif_unit u) ((indep_of_disjoint (Vars.dependsOn_coord _ _) (dependsOn_coordinateRestriction₃ _)
        (by simpa using (Finset.notMem_union.1 (fr j ())).2)).mono (fun _ _ e => funext fun _ => e) (funOf_refl _)) fun _ => b
      exact ⟨E₀, ⟨unif_inst u₀, fun _ => ⟨loc_iv _ _, (f _).trans d⟩⟩, i.mono (fun _ _ e => congrFun e ()) (funOf_refl _),
        adm_of_near a u (loc_iv _ _) ((prob_eq_zero_of_forall_not fun _ e => e rfl).trans_le (by positivity))⟩)
  choose g₀ J₀ w₁ w₂ w₃ using fun j => (z.word j (V j)).2 _ (J j) (dV j) (by simpa using (Finset.notMem_union.1 (fr j ())).1)
  have t₀ := z.tight ι fun j _ => V j
  have t₁ := tight_renaming_smul (κ := ι) t₀ (fun j _ => g₀ j) fun _ u => u
  have k₀ := c.g.kx.prod J J₀ ι e _ t₁ (.of_forall fun j => ⟨(w₂ j).symm, fun _ _ _ => rfl, fun _ => ⟨(g_mean _ _).2.trans (z.mean _ _), w₃ j⟩⟩) y o
  have e₀ : c.K.S.par _ = c.K.S.par (ι := ι) fun j _ => z.y j (V j) := par_nr _ t₁ fun ε p => ((z.ren ε p).and (q.and (inβ I))).mono fun j ⟨a, q, t⟩ _ => a _ _ _ q.2.2 q.2.2.1
    ((prob_eq_zero_of_forall_not fun ω e => e (congrFun (w₁ j) ω)).trans_le (by have := t.2.2.1; positivity)) q.2.2
  have tz (E : ∀ j, ι.ι j → _) : Tight (c.pl v).W (ι := ι) fun j u => zr v r j (E j u) := tight_scaledJetSum I.sc (fun _ => sum_jetCoeff_le_one _) fun j u _ => E j u
  have e₁ := (s ι (fun j _ => V j) (q.mono fun _ q _ => q.2.2)).trans (limit_eq_limit_scaledJetSum_coeff (𝒮 := c.𝒮) (E := fun j _ _ => E₀ j ()) (V := fun j _ _ => V j) I.sc (c.pl v).S
    (ae_lev (p := fun j => Hat (c.lg j) (E₀ j) fun _ => V j) (q.mono fun _ q => q.1)) (c.a₀ ·) (c.sc 4 ·) fun _ : Unit => r)
  have k₁ := (k₀.ge.trans_eq (congrArg₂ ip p e₀)).trans (((c.red_sh v ι).ip _ _).trans_eq (congrArg _ e₁))
  let g j t : Ren := epsilon fun g => variableMap₂ g (E₀ j ()) = E j t ∧ variableMap₂ g (CoordinateRestriction₂ (𝓘 j)) = CoordinateRestriction₂ (𝓘 j)
  have hg : ∀ᶠ j in c.UU, ∀ u, variableMap₂ (g j (e j u)) (E₀ j ()) = E j (e j u) ∧ variableMap₂ (g j (e j u)) (CoordinateRestriction₂ (𝓘 j)) = CoordinateRestriction₂ (𝓘 j) := (h.and q).mono fun j ⟨h, q⟩ u =>
    epsilon_spec (ShiftOrder.exists_conj (U.JointlyUniform.row q.1.1 ()) (h u).1 q.2.1 (h u).2)
  have f : Fib e fun j u => g j (e j u) := fun _ _ _ e => congrArg _ e
  have a₁ : (c.pl v).S.gr e (fun j u => g j (e j u)) (c.red v y) = c.red v y := ((c.g.r.hD v).tw ι e _ y f p).symm.trans
    (congrArg _ (c.g.m.ms.gr_fix _ f p R.stab (hg.mono fun _ h u => varMove_eq_iff_mem_stabilizer.1 (h u).2)))
  have a₂ := ((c.pl v).S.gr_par e _ _ f (tz fun j _ => E₀ j ())).trans (par_ae _ (tight_renaming_smul (κ := ι) (tz fun j _ => E₀ j ()) _ fun _ u => u) (tz fun j u => E j (e j u))
    ((I.sc.seven.and (ae_all (p := fun u => variableMap₂ (g u.1 (e _ u.2)) (E₀ u.1 ()) = E u.1 (e _ u.2) ∧ U.JointlyUniform fun _ : Unit => E₀ u.1 ())
      ((hg.and q).mono fun j h u => ⟨(h.1 u).1, h.2.1.1⟩))).mono fun u h => (renaming_smul_scaledJetSum h.1 h.2.2 _).trans (congrArg (zr v r _) h.2.1)))
  exact k₁.trans ((inner_le_of_short_map ((c.pl v).S.gr_lip e _ f).1 ((c.pl v).S.gr_lip e _ f).2 _ _).trans_eq (congrArg₂ ip a₁ a₂))
variable (v 𝓘) in
abbrev SplitPointNameCondition {σ : Type} [Fintype σ] (j : ℕ) (V : σ → NameSampleSpace → ℤ) : Prop := ∃ E : σ → NameSampleSpace → ZMod (pw v (2 * k) j), Hat (c.lg j) E V ∧ Indep (fun ω α => E α ω) (CoordinateRestriction₂ (𝓘 j))
theorem tight_splitPoint_at_place (I : c.WindowInRange v) {σ : Type} [Fintype σ] {ι : ExponentialSizeIndexSets c.b} (d : σ → ℕ) (V : IntegerVariableFamily ι σ) : Tight _ (ι := ι) fun j u => zq v j d (V j u) := by
  simp only [zq, jetSum_eq_of_coefficients]; exact tight_intJetSum I.sc (fun _ => sum_jetCoeff_le_one _) V
theorem prod_of (a : At₀ c) : ∀ᶠ v in c.most, ∀ 𝓘 (σ : Type) [Fintype σ] (d : σ → ℕ) (ι : ExponentialSizeIndexSets c.b) (y : c.K.S.X ι) (e : ∀ j, ι.ι j → ℕ) (V : ℕ → ℕ → σ → NameSampleSpace → ℤ) (h : ℕ → ℕ → Ren),
    (∀ α, d α ≤ 2 * k) → (∀ᶠ j in c.UU, ∀ t, SplitPointNameCondition v 𝓘 j (V j t) ∧ FunOf (CoordinateRestriction₂ (𝓘 j)) (variableMap₂ (h j t) (CoordinateRestriction₂ (𝓘 j)))) → c.K.S.gr e 1 y = y → RenamingConditionForNameSets 𝓘 y →
    0 ≤ ip (c.red v y) ((c.pl v).S.par fun j u => h j (e j u) • zq v j d (V j (e j u))) := by
  choose z s using fun r : Fin (2 * k + 1) => a r (Nat.le_of_lt_succ r.2)
  filter_upwards [most_in, eventually_all.2 s] with v I s 𝓘 σ _ d ι y e V h l N p R
  simp only [zq, jetSum_eq_of_coefficients]
  have t := tight_intJetSum (𝒮 := c.𝒮) (ι := ι) I.sc (fun j => sum_jetCoeff_le_one (a := c.a₀ j) (b := c.sc 4 j) d) fun j u => V j (e j u)
  let E j t := epsilon fun E : σ → NameSampleSpace → ZMod (pw v (2 * k) j) => Hat (c.lg j) E (V j t) ∧ Indep (fun ω α => E α ω) (CoordinateRestriction₂ (𝓘 j))
  replace N : ∀ᶠ j in c.UU, ∀ t, (Hat (c.lg j) (E j t) (V j t) ∧ Indep (fun ω α => E j t α ω) (CoordinateRestriction₂ (𝓘 j))) ∧ FunOf (CoordinateRestriction₂ (𝓘 j)) (variableMap₂ (h j t) (CoordinateRestriction₂ (𝓘 j))) :=
    N.mono fun j N t => ⟨epsilon_spec (N t).1, (N t).2⟩
  have H := ae_all (ι := ι) (p := fun u => Hat (c.lg u.1) (E u.1 (e _ u.2)) (V u.1 (e _ u.2))) (N.mono fun _ N u => (N _).1.1)
  have b := limit_finsetBoxSum_of_tight (c.pl v).S Finset.univ (z := fun α j u => zr v (d α) j (variableMap₂ (h j (e j u)) (E j (e j u) α))) fun α =>
    tight_scaledJetSum I.sc (fun _ => sum_jetCoeff_le_one _) fun j u _ => variableMap₂ (h j (e j u)) (E j (e j u) α)
  refine le_of_le_of_eq ?_ (congrArg _ ((limit_eq_of_near (c.pl v).S (tight_renaming_smul (κ := ι) t (fun j u => h j (e j u)) fun _ u => u) b.1 ((intJetSum_near (𝒮 := c.𝒮) (E := fun j u => E j (e j u)) (V := fun j u => V j (e j u)) I.sc
    (fun j => sum_jetCoeff_le_one (a := c.a₀ j) (b := c.sc 4 j) d) (H.mono fun _ H => ⟨_, H⟩) (.of (E := fun j u => E j (e j u)) (V := fun j u => V j (e j u)) I.sc H)).congr' ?_)).trans b.2).symm)
  · refine (Finset.sum_nonneg fun α _ => prod₁ I (z ⟨d α, Nat.lt_succ_of_le (l α)⟩) (s _) (E := fun j t => variableMap₂ (h j t) (E j t α)) (N.mono fun j N u => ?_) p R).trans
      (JetTheory.inner_finsetBoxSum _ _ _)
    have N := N (e j u)
    have w := unif_pair_iff.1 ((unif_pair_iff.2 ⟨N.1.1.1.one α, uniform_coordinateRestriction _, N.1.2.mono (fun _ _ e => congrFun e α) (funOf_refl _)⟩).variableMap₃ (h j (e j u)) :
      Unif (pair (variableMap₂ _ (E j (e j u) α)) (variableMap₂ _ (CoordinateRestriction₂ (𝓘 j)))))
    exact ⟨w.1, w.2.2.mono (funOf_refl _) N.2⟩
  · filter_upwards [I.sc.seven, H] with u q H
    rw [← dist_smul (h _ (e _ u.2)), renaming_smul_scaledJetSum q H.1, scaledJetSum_eq_finsetBoxSum q (E := fun α => variableMap₂ _ (E _ _ α)) (H.1.variableMap₃ _)]
    rfl
theorem fresh {m : ℕ} [NeZero m] (two : 2 ≤ m) {ι : Type} [Fintype ι] {E : ι → NameSampleSpace → ZMod m} (lE : ∀ s, Loc (E s)) (I : Finset Name) : ∃ G : ℕ → NameSampleSpace → ZMod m,
    (∀ i, Unif (G i) ∧ Loc (iv (G i)) ∧ ∀ t > (0 : ℝ), ∀ B : NameSampleSpace → ℤ, FunOf B (CoordinateRestriction₂ I) → ∃ E : Unit → NameSampleSpace → ZMod m, Hat t E (fun _ => iv (G i) + B) ∧ Indep (fun ω α => E α ω) (CoordinateRestriction₂ I)) ∧
      ∀ N s, Unif (E s) → U.JointlyUniform fun o : Option (Fin N) => o.elim (E s) fun i => G i := by
  have lT : Loc (CoordinateRestriction₂ I) := ⟨_, dependsOn_coordinateRestriction₃ _⟩
  obtain ⟨J, dJ⟩ := (Loc.pi lE).pair lT
  obtain ⟨b, fr⟩ : ∃ b, ∀ i, nm m (b + i) ∉ J := ⟨J.sup (fun n : Name => n.2) + 1, fun i h => by
    have : J.sup (fun n : Name => n.2) + 1 + i ≤ _ := Finset.le_sup (f := fun n : Name => n.2) h; omega⟩
  have uG i : Unif (coord m (b + i)) := Vars.unif_coord_one two _
  have iG N : Indep (fun ω (i : Fin N) => coord m (b + i) ω) (pair (fun ω s => E s ω) (CoordinateRestriction₂ I)) := indep_of_disjoint (I := Finset.univ.image fun i : Fin N => nm m (b + i))
    (fun _ _ e => funext fun i => by simp only [coord, e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]) dJ (Finset.disjoint_left.2 (by simp [fr]))
  refine ⟨fun i => coord m (b + i), fun i => ⟨uG i, loc_iv _ _, fun t p B f => ?_⟩, fun N s u => ?_⟩
  · obtain ⟨κ, e⟩ : ∃ κ : _ → ℤ, ∀ ω, B ω = κ (CoordinateRestriction₂ I ω) := ⟨B ∘ Function.invFun (CoordinateRestriction₂ I), fun ω => f _ _ (Function.invFun_eq ⟨ω, rfl⟩).symm⟩
    have z : Indep (coord m (b + i)) (CoordinateRestriction₂ I) := (iG (i + 1)).mono (fun _ _ e => congrFun e (.last i)) fun _ _ e => (Prod.ext_iff.1 e).2
    have := z.shear (uG i) fun z => Equiv.addRight (κ z : ZMod m)
    exact ⟨fun _ ω => coord m (b + i) ω + κ (CoordinateRestriction₂ I ω), ⟨jointlyUniform_single this.1, fun _ => ⟨Vars.loc₂ (loc_iv _ _) (lT.funOf f) (· + ·),
      (prob_eq_zero_of_forall_not fun ω => by simp [JetTheory.rs, iv, e]).trans_le (by positivity)⟩⟩, this.2.mono (fun _ _ e => funext fun _ => e) (funOf_refl _)⟩
  · have := unif_equiv (unif_pair_iff.2 ⟨u, unif_coords (β := fun _ : Fin N => m) (fun _ => two) (l := fun i => b + i) fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Prod.snd e)),
      ((iG N).mono (funOf_refl _) fun _ _ e => congrFun (Prod.ext_iff.1 e).1 s).symm⟩) (Equiv.piOptionEquivProd (β := fun _ => ZMod m)).symm
    refine unif_inst (Eq.mp (congrArg (fun X : JetTheory.NameSampleSpace → Option (Fin N) → ZMod m => JetTheory.Unif X) (funext fun ω => funext fun o => ?_)) this)
    cases o <;> rfl
theorem star_gen {w : ℕ} {𝒮 : PrimeJetSystems A w} {b : Base} {ι : ExponentialSizeIndexSets b} {q t ϱ} {a : ∀ j, JetWeights₂ Unit (q j : Nat.Primes).1 w} (c : IsLogPrimeScale b q t) (wt : ∀ j, U.Wt ϱ (a j))
    {K : ℕ → Type} [∀ j, Field (K j)] (S : Sys (fun j => A.res (q j)) b K) {𝒟 : Set (S.X ι)} (k₁ : IsClosedUnderAddSmul 𝒟) (k₂ : IsClosed 𝒟) {E : ∀ j, ι.ι j → NameSampleSpace → ZMod ((q j).1 ^ w)}
    {G : ∀ j, ℕ → NameSampleSpace → ZMod ((q j).1 ^ w)} (u : ∀ N, ∀ᶠ x in ae ι, U.JointlyUniform fun o : Option (Fin N) => o.elim (E x.1 x.2) fun i => G x.1 i)
    (m : ∀ i, S.par (fun j s => zc 𝒮 _ (t j) (a j) fun _ ω => G j i ω + E j s ω) ∈ 𝒟 ∧ S.par (fun j _ => zc 𝒮 _ (t j) (a j) fun _ => G j i) ∈ 𝒟) :
    S.par (fun j s => zc 𝒮 _ (t j) (a j) fun _ => E j s) ∈ 𝒟 := by
  have tz := tight_scaledJetSum (𝒮 := 𝒮) (ι := ι) c wt
  let z i j s := zc 𝒮 _ (t j) (a j) (fun _ ω => G j i ω + E j s ω) ⊞₂ zc 𝒮 _ (t j) (a j) fun _ => G j i
  have m i : S.par (z i) ∈ 𝒟 := (S.par_box _ _ (tz _) (tz fun j _ _ => G j i)).symm ▸ k₁.box (m i).1 (m i).2
  obtain ⟨C, bd⟩ := tight_bd (tz fun j s _ => E j s)
  refine k₂.closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨N, l⟩ := exists_nat_gt (C ^ 2 / ε ^ 2)
  have N0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) l
  have s := limit_boxSum_of_tight S (z := z) N fun i _ => (tz _).box (tz fun j _ _ => G j i)
  refine ⟨_, k₁.smul (N : ℝ≥0)⁻¹ (k₁.boxSum (n := N) fun i _ => m i), ?_⟩
  rw [← s.2, ← S.par_smul _ _ s.1, dist_comm]
  refine lt_of_pow_lt_pow_left₀ 2 e.le ((par_sq_le (c := C ^ 2 / N) _ (s.1.smul _) (tz _) fun δ d => ?_).trans_lt (by rwa [div_lt_comm₀ N0 (by positivity)]))
  filter_upwards [u N, c.seven, ae_all (p := fun x => nrm (zc 𝒮 _ (t x.1) (a x.1) fun _ => E x.1 x.2) ≤ C) bd] with x u s bd
  have := mul_dist_mean_scaledJetSum_sq s u (by exact_mod_cast N0) _ (z := (z · x.1 x.2)) fun i => (scaledJetSum_add_vars_boxAdd s u (Option.some_ne_none i) _).2
  rw [sN, bS_eq] at this
  exact ((le_div_iff₀' N0).2 (this.trans_le (pow_le_pow_left₀ (nrm_nonneg _) bd 2))).trans (le_add_of_nonneg_right d.le)
theorem star_mem (I : c.WindowInRange v) {ι : ExponentialSizeIndexSets c.b} {Γ : ℕ → Type} {n : ∀ j, ι.ι j → Γ j} {𝒟 : Set ((c.pl v).S.X ι)} (k₁ : IsClosedUnderAddSmul 𝒟) (k₂ : IsClosed 𝒟) {r}
    (h : ∀ V : ∀ j, Γ j → Unit → NameSampleSpace → ℤ, (∀ᶠ j in c.UU, ∀ u, SplitPointNameCondition v 𝓘 j (V j u)) → (c.pl v).S.par (fun j s => zq v j (fun _ => r) (V j (n j s))) ∈ 𝒟)
    {B : ∀ j, Γ j → NameSampleSpace → ℤ} (f : ∀ j u, FunOf (B j u) (CoordinateRestriction₂ (𝓘 j))) (H : Hh (fun j => (v j).p) (2 * k) c.lg fun j s (_ : Unit) => B j (n j s)) :
    (c.pl v).S.par (fun j s => zq v j (fun _ : Unit => r) fun _ => B j (n j s)) ∈ 𝒟 := by
  have : ∀ j s, ∃ E : NameSampleSpace → ZMod (pw v (2 * k) j), Loc E ∧ ((∃ E : Unit → NameSampleSpace → ZMod (pw v (2 * k) j), Hat (c.lg j) E fun _ => B j (n j s)) →
      Hat (c.lg j) (fun _ : Unit => E) fun _ => B j (n j s)) := fun j s => by
    by_cases e : ∃ E : Unit → NameSampleSpace → ZMod (pw v (2 * k) j), Hat (c.lg j) E fun _ => B j (n j s)
    exacts [let ⟨E, e⟩ := e; ⟨E (), (U.JointlyUniform.row e.1 ()).1, fun _ => e⟩, ⟨0, Vars.loc_const _, fun h => absurd h e⟩]
  choose E lE hE using this
  replace hE := H.mono fun u => hE u.1 u.2
  choose G g u using fun j => fresh ((v j).p.2.two_le.trans (Nat.le_self_pow (by have := c.pos; omega) _)) (lE j) (𝓘 j)
  have t0 := c.tendsto_logScale_atTop₃.eventually_gt_atTop 0
  have pz (E : HatVariableFamily ι Unit (fun j => (v j).p) (2 * k)) V (h) := limit_eq_limit_scaledJetSum_coeff (𝒮 := c.𝒮) (E := E) (V := V) I.sc (c.pl v).S h (c.a₀ ·) (c.sc 4 ·) fun _ => r
  replace u := fun N => hE.mono fun x h => u x.1 N x.2 (U.JointlyUniform.row h.1 ())
  refine Set.mem_of_eq_of_mem (pz (fun j s _ => E j s) (fun j s _ => B j (n j s)) hE) (star_gen I.sc (fun _ => sum_jetCoeff_le_one _) _ k₁ k₂ u fun i =>
    ⟨Set.mem_of_eq_of_mem (pz _ (fun j s _ => iv (G j i) + B j (n j s)) ?_).symm (h (fun j y _ => iv (G j i) + B j y) (t0.mono fun j t y => (g j i).2.2 _ t _ (f j y))),
    Set.mem_of_eq_of_mem (pz (fun j _ _ => G j i) (fun j _ _ => iv (G j i) + 0) ?_).symm (h (fun j _ _ => iv (G j i) + 0) (t0.mono fun j t _ => (g j i).2.2 _ t _ fun _ _ _ => rfl))⟩)
  · filter_upwards [hE, u (i + 1), I.sc.seven] with x h u s
    have := (scaledJetSum_add_vars_boxAdd (𝒮 := c.𝒮) (t := 0) s u (Option.some_ne_none (Fin.last i)) 0).1
    exact ⟨this, fun _ => ⟨Vars.loc₂ (g _ i).2.1 (h.2 ()).1 (· + ·),
      (prob_congr₂ fun ω => by simp [JetTheory.rs, iv]).trans_le (h.2 ()).2⟩⟩
  · filter_upwards [ae_lev (p := fun j => 0 < c.lg j) t0] with x t
    exact ⟨jointlyUniform_single (g _ i).1, fun _ => ⟨by simpa using (g _ i).2.1, (prob_eq_zero_of_forall_not fun ω => by simp [JetTheory.rs, iv]).trans_le (by positivity)⟩⟩
variable {ι κ : ExponentialSizeIndexSets c.b}
abbrev sg (d : ∀ j, ι.ι j → ℕ) (s : ℕ → ℕ → ℤˣ) : Mat c.F.L ι ι := fun j => diagonal ((fun i => ((s j i : ℤ) : c.F.L j)) ∘ d j)
theorem admissible_splitPointMap (d s) : IsQuasiIsomorphism₂ (sg (ι := ι) d s) := .unit (.of_forall fun _ => isUnit_diagonal.2 (Pi.isUnit_iff.2 fun _ => (s _ _).isUnit.map (Int.castRingHom _)))
def SplitPointSignCondition (d : ∀ j, ι.ι j → ℕ) (y : c.K.S.X ι) : Prop := ∀ s, c.K.S.op (sg d s) y = y
theorem SplitPointSignCondition.of {d} {y : c.K.S.X ι} (h : c.K.S.gr d 1 y = y) : SplitPointSignCondition d y := fun s =>
  have I := mapsIntoStatement_holds _ _ _ c.g.m.ms
  (congrArg _ (c.K.S.rename_one₂ 1 (.of_forall fun _ => rfl) y).symm).trans (I.eq _ y y 1 _ ((I.split y d).1 h) (.of_forall fun _ => ⟨rfl, _, rfl⟩) (admissible_splitPointMap d s) le_rfl)
theorem SplitPointSignCondition.op {d} {y : c.K.S.X ι} (h : SplitPointSignCondition d y) {t} (q : IsQuasiIsomorphism₂ t) (z : ∀ j a a', t j a a' ≠ 0 → d j a = d j a') : SplitPointSignCondition d (c.K.S.op t y) := fun s =>
  (op_comm _ (admissible_splitPointMap d s) q q (admissible_splitPointMap d s) (.of_eq (.of_forall fun j => Matrix.ext fun a a' => by
    rw [diagonal_mul, mul_diagonal]
    by_cases e : t j a a' = 0
    exacts [by rw [e, mul_zero, zero_mul], by rw [mul_comm, Function.comp, Function.comp, z j a a' e]])) y).trans (congrArg _ (h s))
theorem split_two {d d'} {y : c.K.S.X ι} (h : SplitPointSignCondition d y) (h' : SplitPointSignCondition d' y) :
    c.K.S.gr (fun j z => (d j z).pair (d' j z)) 1 y = y := by
  have I := mapsIntoStatement_holds _ _ _ c.g.m.ms
  let f : ∀ j, (ℕ → ℤˣ) × (ℕ → ℤˣ) →* Matrix (ι.ι j) (ι.ι j) (c.F.L j) := fun j =>
    ⟨⟨fun s => diagonal fun z => (s.1 (d j z) : ℤ) * (s.2 (d' j z) : ℤ), by simp⟩, fun s t => by simp [mul_mul_mul_comm]⟩
  refine (I.split y _).2 (I.mono _ _ y y (I.stab (fun j => ((MonoidHom.inr _ _).comp (f j).toHomUnits).range) y fun γ => ?_) (.of_forall fun j p ⟨e, t, z⟩ => ?_))
  · choose s e using fun j => (γ j).2
    simp only [← e]
    refine (congrArg₂ c.K.S.op (funext fun j => ?_) (c.K.S.rename_one₂ _ (.of_forall fun _ => rfl) y)).trans
      ((c.K.S.op_mul _ _ (admissible_splitPointMap d fun j => (s j).1) (admissible_splitPointMap d' fun j => (s j).2) y).trans (by rw [h', h]))
    rw [diagonal_mul_diagonal]; rfl
  have u : ∀ s, f j s ∈ Submodule.span (c.F.L j) {θ | (p.1, θ) ∈ {p | ∃ γ ∈ ((MonoidHom.inr Ren _).comp (f j).toHomUnits).range, p = (γ.1, γ.2.1)}} :=
    fun s => Submodule.subset_span ⟨_, ⟨s, rfl⟩, Prod.ext e rfl⟩
  let n : ℕ → ℕ → ℤˣ := fun i i' => if i' = i then -1 else 1
  change _ ∈ Submodule.span _ _
  convert sum_mem (t := Finset.univ.image fun z => (d j z, d' j z)) fun i _ => Submodule.smul_mem _ (t (i.1.pair i.2) / 4)
    (add_mem (sub_mem (sub_mem (u 1) (u (n i.1, 1))) (u (1, n i.2))) (u (n i.1, n i.2)))
  rw [← z]
  ext y y'
  by_cases e : y = y'
  · rw [← e, Matrix.sum_apply, Finset.sum_eq_single (d j y, d' j y) (fun i _ k => ?_) fun k => (k ?_).elim]
    · simp [f, n]; ring
    · by_cases e₁ : d j y = i.1 <;> by_cases e₂ : d' j y = i.2 <;> simp [f, n, e₁, e₂]
      exact (k (Prod.ext e₁.symm e₂.symm)).elim
    exact Finset.mem_image.2 ⟨y, Finset.mem_univ y, rfl⟩
  · simp [f, e, Matrix.sum_apply]
theorem splitting_digit {V : Type} [Fintype V] {a : BoxSides c.b V} {y : c.K.S.X (ι.mul a.ix)} (h : c.g.m.ms.Mod a y) (p : ℕ → ℕ) {t : Mat c.F.L a.ix a.ix} (q : IsQuasiIsomorphism₂ t)
    (e : ∀ j y x, t j y x = ∏ v, (((x v : ℕ).choose (y v % p j) * ((y v : ℕ) / p j) ^ ((x v : ℕ) - (y v : ℕ) % p j) : ℕ) : c.F.L j))
    (d : (V → ℕ) → ℕ) : SplitPointSignCondition (ι := ι.mul a.ix) (fun j y => d fun v => y.2 v / p j) (c.K.S.op (kn ι t) y) := by
  obtain ⟨L⟩ := valAll _ _ _ c.g.m.ms c.H_top V
  choose ψ w u r using fun j => exists_jetModule (nd := fun (y : a.ix.ι j) v => (y v : ℕ) / p j) (od := fun y => Finsupp.equivFunOnFinite.symm fun v => (y v : ℕ) % p j)
    (fun x y s s' => funext fun v => Fin.ext (by rw [← Nat.div_add_mod (x v) (p j), congrFun s v, congrFun (Equiv.injective _ s') v, Nat.div_add_mod]))
    (fun y o l => by
      have w : ∀ v, p j = 0 ∨ o v < p j := fun v => (p j).eq_zero_or_pos.imp_right fun z => (l v).trans_lt (Nat.mod_lt _ z)
      exact ⟨fun v => ⟨o v + p j * (y v / p j), ((Nat.add_le_add_right (l v) _).trans_eq (Nat.mod_add_div _ _)).trans_lt (y v).2⟩,
        funext fun v => (w v).elim (fun z => by simp [z]) fun z => by simp [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt z), Nat.div_eq_of_lt z],
        Finsupp.ext fun v => (w v).elim (fun z => by simp [z]) fun z => by simp [Nat.mod_eq_of_lt z]⟩) fun n v => (n v : c.F.L j)
  have z : ∀ j, t j = monomialEvaluationMatrix _ (ψ j) (w j) := fun j => Matrix.ext fun y x => by simp [e, r]
  have : c.K.S.op (kn ι t) y = c.g.m.ms.vl a ψ y := (congrArg _ (c.K.S.rename_one₂ 1 (.of_forall fun _ => rfl) y).symm).trans
    ((mapsIntoStatement_holds _ _ _ c.g.m.ms).eq _ _ _ 1 _ (L.into a ψ y h) (.of_forall fun j => ⟨rfl, .of fun y _ => w j y, by
      ext y x; simp [cyc, z, monomialEvaluationMatrix, one_apply, mul_apply, mulVec, dotProduct]⟩) (IsQuasiIsomorphism₂.one.kron q) (by rw [Fil.mean, (L.isVal a ψ y h).2.1]; rfl))
  rw [this]
  exact .of (graded_value_split L h ψ (fun j y => d fun v => y v / p j) (.of_forall fun j s y x n => congrArg d (u j s y x n)))

end TranscendenceDegreeOne.E.Nw
