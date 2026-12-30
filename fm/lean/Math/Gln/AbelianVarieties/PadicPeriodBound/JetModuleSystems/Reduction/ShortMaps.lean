import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConesExist

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical
open MumfordTateTateForms.N (n2)
namespace ReductionNearSupport
section
open PeriodBoundGradedLattices Pl Scale Soft
variable {s : Scale} (F : Fn s) {k : s.Amb} {A : Arith} {dg : Degree A} {C : ℝ} (M : MorLaws A) (Ln : LenLaws dg C) {Λ : Lim dg k} {T : Fm A k}
theorem act' (M' : MapLaws A) {t : AmbientOperator k k} (hT : IsChainTopToBottom F Λ T) (h₁ : ∀ᶠ j in (s.U : Filter ℕ), HeightLimitLattices.Bd (0 * F.η j) (t j)) (tT : Fm.R F (T.map M t) T)
    (pu : Fm.R F (Fm.meet M (T.map M t) T.sh) (T.map M t).sh) {X Y : Seq A k} (h : Adm X) (h' : Adm Y)
    (hv : ∀ X, Adm X → val (Λ.cls fun j => (X j).map (t j)) = val (Λ.cls X)) {a b : ℝ}
    (ta : Tendsto (fun j => (soft F M Ln).l (Fm.add M (gr M T (h.map M t)) (gr M T (h'.map M t))) j - (soft F M Ln).l T.sh j) s.U (𝓝 a))
    (tb : Tendsto (fun j => (soft F M Ln).l (Fm.add M (gr M T h) (gr M T h')) j - (soft F M Ln).l T.sh j) s.U (𝓝 b)) : a = b := by
  set P := soft F M Ln (k := k)
  have C0 := zero_le_one.trans Ln.one_le
  have mR := fun {x y : Fm A k} => map_R F M M' le_rfl h₁ (x := x) (y := y)
  let K : Fm A k := ⟨fun j b => (T.X j (b + 1)).comap (s.r j) (t j), _, T.sm.add k.sm,
    T.ok.mono fun _ p b => ⟨M.admissible_comap _ _ (p _).1, card_sum.le.trans (add_le_add (p _).2 le_rfl)⟩⟩
  let τ := fun z : Fm A k => P.add (z.map M t) T.sh
  have rk : ∀ z, LeUpToNullSequence s.U (fun j => P.l (τ z) j + P.l (P.meet z K) j) (fun j => P.l z j + P.l T.sh j) ∧
      LeUpToNullSequence s.U (fun j => P.l z j + P.l T.sh j) fun j => P.l (τ z) j + P.l (P.meet z K) j := fun z => by
    simp only [P, soft, ← F.familySum_add₂]
    constructor <;> refine F.familySum_le_of_le_add_errorTerm ((z.sm.add T.sm).add k.sm) le_rfl C0 ?_ <;> filter_upwards [h₁, z.ok, T.ok] with j q u v b <;>
      have := abs_le.1 ((Ln.rank (u b).1 (v (b + 1)).1 (s.r_pos j).le (F.nn le_rfl j) q).trans (mul_le_mul_of_nonneg_left
        (errorTerm_mono_right (F.nn le_rfl j) (add_le_add (add_le_add (u b).2 (v _).2) le_rfl)) C0)) <;>
      dsimp only [τ, P, soft, K, Fm.add, Fm.map, Fm.meet, Fm.sh] <;> linarith
  have tK : P.R T.sh K := let ⟨c, c0, m⟩ := tT; Fm.of M c0 zero_le_two ((m.and h₁).mono fun j q b o _ => by
    simpa using M'.gc₁ o (F.nn c0 j) (F.nn le_rfl j) q.2 (q.1 (b + 1)))
  have t₁ := tel F M Ln (Λ := Λ) (T.map M t)
  erw [hv _ (T.adm fun _ => 0), hv _ (T.adm F.m)] at t₁
  have l₁ : ∀ z, P.R T.sh z → LeUpToNullSequence s.U (P.l (τ z)) (P.l z) := fun z r => ((rk z).1.add (P.mono (P.inf r tK))).lin
  have l₂ : ∀ z, P.R z T → LeUpToNullSequence s.U (P.l z) (P.l (τ z)) := fun z r =>
    (((((((rk z).2.add (P.mono (P.inf (P.trans (P.fst z K) r) (P.snd z K)))).add (rk T).1).add (P.m₂ (T.map M t) T.sh)).add (P.mono pu)).add
      (le_of_to t₁).2).add (le_of_to (tel F M Ln (Λ := Λ) T)).1).lin fun j => by
        change _ ≤ _ + _ + (P.l (P.add (T.map M t) T.sh) j + _) + _ + P.l (P.meet _ _) j + _ + _ - _; linarith
  have gT : ∀ {X} (h : Adm X), P.R (gr M T h) T := fun h => P.sup (P.snd _ _) hT.1
  have key : ∀ {X} (h : Adm X), P.le (τ (gr M T h)) (gr M T (h.map M t)) ∧ P.le (gr M T (h.map M t)) (τ (gr M T h)) := fun {X} h => by
    have a : P.le (τ (gr M T h)) (gr M T (h.map M t)) := of_R (P.sup (P.trans (map_add F M M' le_rfl h₁ _ _) (P.sup
      (P.trans (P.inf (x := Fm.cst (h.map M t)) (mR (P.fst (Fm.cst h) T)) (P.trans (mR (P.snd (Fm.cst h) T)) tT)) (P.inl _ _))
      (P.trans (y := T.sh) (Fm.R.sh tT) (P.inr _ _)))) (P.inr _ _))
    have t := gr_len F M Ln hT (h.map M t)
    rw [hv X h] at t
    exact ⟨a, a.rev (((le_of_to t).1.add (le_of_to (gr_len F M Ln hT h)).2).add (l₂ _ (gT h))).lin⟩
  have mo : ∀ {x y}, P.R x y → P.le (τ x) (τ y) := fun r => of_R (P.sup (P.trans (mR r) (P.inl _ _)) (P.inr _ _))
  have g₁ := (((key h).2.trans (mo (P.inl _ (gr M T h')))).sup ((key h').2.trans (mo (P.inr (gr M T h) _)))).len.trans
    (l₁ _ (P.trans (P.inr _ _) (P.inl _ _)))
  have g₂ := (l₂ _ (P.sup (gT h) (gT h'))).trans ((of_R (P.sup (P.trans (map_add F M M' le_rfl h₁ _ _) (P.sup (P.trans (P.inl _ T.sh) (P.inl _ _))
    (P.trans (P.inl _ T.sh) (P.inr _ _)))) (P.trans (P.inr _ _) (P.inl _ _)))).trans (((key h).1.left _).sup ((key h').1.right _))).len
  change LeUpToNullSequence s.U (P.l (Fm.add M _ _)) (P.l (Fm.add M _ _)) at g₁ g₂
  exact le_antisymm (LeUpToNullSequence.const (U := s.U) ((g₁.add (le_of_to ta).2).add (le_of_to tb).1).lin)
    (LeUpToNullSequence.const (U := s.U) ((g₂.add (le_of_to ta).1).add (le_of_to tb).2).lin)
end
section
variable {A : Arith} {ι κ : Type} [Fintype ι] [Fintype κ]
def IsShortWithPartialInverse (r : ℝ) (a u : Matrix ι ι ℝ) : Prop := HeightLimitLattices.Bd 0 a ∧ HeightLimitLattices.Bd r u ∧ HeightLimitLattices.Bd 0 (u * a) ∧ HeightLimitLattices.Bd 0 (a * u) ∧ a * u * a = a
theorem plain_map_morphisms {U : A.M.Sub ι} (st : ∀ φ : Matrix ι ι ℚ, U.map φ ≤ U) {r : ℝ} (r0 : 0 ≤ r) {a u : Matrix ι ι ℝ} (h : IsShortWithPartialInverse r a u) :
    Obj.Mor r 1 ((Obj.plain U).map a) (.plain U) ∧ ∀ U', Obj.Mor r 2 (((Obj.plain U').map a).meet r (.plain U)) ((Obj.plain U).map a) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  simp only [HeightLimitLattices.Bd, mul_zero, Real.exp_zero, one_mul, ← mulVec_mulVec] at h₁ h₃ h₄
  have E := one_le_exp₂ r0
  have E₁ := exp_succ 0
  have E₂ := exp_succ₂ 0
  simp only [mul_zero, Real.exp_zero, zero_add] at E₁ E₂
  have nr : ∀ a : Matrix ι ι ℝ, ∃ φ : Matrix ι ι ℚ, ∀ x, Real.exp (2 * r) * euc ι (a *ᵥ x - re φ *ᵥ x) ≤ euc ι x ∧ euc ι (a *ᵥ x - re φ *ᵥ x) ≤ euc ι x := fun a =>
    (formLaws.near a _ (euc ι) (Real.exp (2 * r))⁻¹ euclideanForm_posDef (by positivity)).imp fun φ k x =>
      have := (le_inv_mul_iff₀ (Real.exp_pos _)).1 (k x); ⟨this, (le_mul_of_one_le_left (euclideanForm_nonneg _) E).trans this⟩
  obtain ⟨φ, k⟩ := nr a
  obtain ⟨ψ, k'⟩ := nr u
  refine ⟨mor_of φ (st φ) _ (fun _ => rfl) fun x : ι → ℝ => ?_, fun U' => mor_of (fromCols 0 ψ) (map_cols_le (map_zero_le _ _) (st ψ))
    (fun x => re ψ *ᵥ fun i => x (.inr i)) (fun x => (re_cols _ _ _).trans ((congrArg (· + _) ((congrArg (· *ᵥ _) re_zero).trans (zero_mulVec _))).trans (zero_add _))) fun z : ι ⊕ ι → ℝ => ?_⟩
  · erw [map_Q, map_a, plain_a, plain_a]
    have := sub_le_two euclideanForm_nonneg (a *ᵥ x) (a *ᵥ x - re φ *ᵥ x)
    rw [sub_sub_cancel] at this
    have q := mul_le_mul_of_nonneg_right E₁ (add_nonneg (euclideanForm_nonneg x) (euclideanForm_nonneg (a *ᵥ x)))
    refine ⟨this.trans (le_trans ?_ q), (k x).1.trans (le_trans ?_ q)⟩ <;> linarith [k x, euclideanForm_nonneg x, euclideanForm_nonneg (a *ᵥ x)]
  · erw [meet_Q, meet_a, map_Q, map_Q, map_a, map_a, plain_a, plain_a, plain_a]
    suffices ∀ x y : ι → ℝ, ∀ e, e = Real.exp (2 * 2) * (euc ι x + euc ι (a *ᵥ x) + euc ι y + Real.exp (2 * r) * euc ι (a *ᵥ x - y)) →
      euc ι (re ψ *ᵥ y) + euc ι (a *ᵥ (re ψ *ᵥ y)) ≤ e ∧ Real.exp (2 * r) * euc ι (a *ᵥ x - a *ᵥ (re ψ *ᵥ y)) ≤ e from this _ _ _ rfl
    rintro x y _ rfl
    have a₁ := sub_le_two euclideanForm_nonneg (u *ᵥ y) (u *ᵥ y - re ψ *ᵥ y)
    have a₂ := sub_le_two euclideanForm_nonneg (u *ᵥ (a *ᵥ x)) (u *ᵥ (a *ᵥ x - y))
    have a₃ := add_le_two euclideanForm_nonneg (a *ᵥ (u *ᵥ (a *ᵥ x - y))) (a *ᵥ (u *ᵥ y - re ψ *ᵥ y))
    rw [← mulVec_sub] at a₂
    rw [sub_sub_cancel] at a₁ a₂
    rw [← mulVec_add, mulVec_sub u, sub_add_sub_cancel, mulVec_sub a, show a *ᵥ (u *ᵥ (a *ᵥ x)) = a *ᵥ x by rw [mulVec_mulVec, mulVec_mulVec, h₅],
      ← mulVec_sub u] at a₃
    have a₄ := mul_le_mul_of_nonneg_left (a₃.trans (add_le_add (mul_le_mul_of_nonneg_left (h₄ _) zero_le_two)
      (mul_le_mul_of_nonneg_left (h₁ _) zero_le_two))) (Real.exp_pos (2 * r)).le
    have p := mul_nonneg (Real.exp_pos (2 * r)).le (euclideanForm_nonneg (a *ᵥ x - y))
    have q := mul_le_mul_of_nonneg_right E₂ (add_nonneg (add_nonneg (add_nonneg (euclideanForm_nonneg x) (euclideanForm_nonneg (a *ᵥ x))) (euclideanForm_nonneg y)) p)
    constructor <;> linarith [k' y, h₁ (re ψ *ᵥ y), h₂ (a *ᵥ x - y), h₃ x, euclideanForm_nonneg x, euclideanForm_nonneg y, euclideanForm_nonneg (a *ᵥ x)]
open Ga Module in
theorem exists_mp [DecidableEq ι] [DecidableEq κ] (a : Matrix κ ι ℂ) (h : ℝ) : ∃ (t : Matrix κ ι ℂ) (u : Matrix ι κ ℂ),
    Up 0 h t ∧ Up 0 h u ∧ Up 0 0 (u * t) ∧ Up 0 0 (t * u) ∧ t * u * t = t ∧ ∀ E, Up E h a → Lo E h a → ∀ h', Up (E + E) h' (a - t) := by
  let s : Set (Submodule ℂ (ι → ℂ)) := {V | ∀ v ∈ V, n2 (a *ᵥ v) ≤ Real.exp (2 * h) * n2 v ∧ n2 v ≤ Real.exp (2 * h) * n2 (a *ᵥ v)}
  have ne : s.Nonempty := ⟨⊥, fun v hv => by simp [(Submodule.mem_bot ℂ).1 hv, n2_zero]⟩
  let f := fun V : Submodule ℂ (ι → ℂ) => card ι - finrank ℂ V
  obtain ⟨V, hV, m⟩ : ∃ V ∈ s, ∀ V' ∈ s, f V ≤ f V' := ⟨_, Function.argminOn_mem f s ne, fun _ k => Function.argminOn_le f s k⟩
  have i : Function.Injective (a.mulVecLin ∘ₗ V.subtype) := (injective_iff_map_eq_zero _).2 fun v e => by
    have := (hV v v.2).2
    rw [show a *ᵥ v.1 = 0 from e, n2_zero, mul_zero] at this
    exact Subtype.ext (eq_zero this)
  let e := LinearEquiv.ofInjective _ i
  obtain ⟨p, p₁, p₂⟩ := exists_proj V
  obtain ⟨q, q₁, q₂⟩ := exists_proj (LinearMap.range (a.mulVecLin ∘ₗ V.subtype))
  obtain ⟨t, ht⟩ : ∃ t : Matrix κ ι ℂ, ∀ w, t *ᵥ w = e (p w) :=
    ⟨LinearMap.toMatrix' ((a.mulVecLin ∘ₗ V.subtype) ∘ₗ p), fun w => LinearMap.toMatrix'_mulVec _ _⟩
  obtain ⟨u, hu⟩ : ∃ u : Matrix ι κ ℂ, ∀ w, u *ᵥ w = e.symm (q w) :=
    ⟨LinearMap.toMatrix' (V.subtype ∘ₗ e.symm.toLinearMap ∘ₗ q), fun w => LinearMap.toMatrix'_mulVec _ _⟩
  have x := (Real.exp_pos (2 * h)).le
  refine ⟨t, u, rel_all fun w => ?_, rel_all fun w => ?_, rel_all fun w => ?_, rel_all fun w => ?_, ext_iff_mulVec.2 fun w => ?_, ?_⟩
  · rw [ht, one_mulVec]; exact (hV _ (p w).2).1.trans (mul_le_mul_of_nonneg_left (p₂ w) x)
  · rw [hu, one_mulVec]
    have z : a *ᵥ (e.symm (q w)).1 = q w := congrArg Subtype.val (e.apply_symm_apply (q w))
    exact (hV _ (e.symm (q w)).2).2.trans (mul_le_mul_of_nonneg_left (by rw [z]; exact q₂ w) x)
  · simpa [← mulVec_mulVec, ht, hu, q₁] using p₂ w
  · simpa [← mulVec_mulVec, ht, hu, p₁] using q₂ w
  · simp [← mulVec_mulVec, ht, hu, p₁, q₁]
  rintro E ⟨V₁, x, y⟩ ⟨V₂, x', y'⟩ h'
  have d := dim_inf x x'
  have := m (V₁ ⊓ V₂) fun v hv => ⟨by simpa using y v hv.1, by simpa using y' v hv.2⟩
  have l := (V₁ ⊓ V₂).finrank_le
  rw [finrank_fintype_fun_eq_card] at l
  have : (finrank ℂ (V₁ ⊓ V₂ :) : ℝ) ≤ finrank ℂ V := by exact_mod_cast (by simp only [f] at this; omega)
  refine ⟨V, by linarith, fun v hv => ?_⟩
  rw [sub_mulVec, ht, p₁ ⟨v, hv⟩]
  exact (congrArg n2 (sub_self _)).trans_le (n2_zero.trans_le (mul_nonneg (Real.exp_pos _).le (n2_nonneg _)))
end
open PeriodBoundGradedLattices Pl Scale Soft Tower Tower.Sight in
theorem place {A : Arith} {dg : Degree A} {T : Tower} {S : T.Sight} (Λ : Lim dg S.amb) {Tj : ℕ → Type} [∀ j, RkLat (Tj j)]
    (E : ∀ j, BoundedLatticeHom (Tj j) (A.M.Sub (T.G j × B (T.L j)))) (ve : ∀ j x, val x = (card (T.G j × B (T.L j)) : ℝ)⁻¹ * lg (E j x))
    (re : ∀ j, Set.range (E j) = {S | Stable S}) (H₁ : ℕ → ℝ) (n : ℕ → ℕ) (c : ∀ j, ℕ → A.M.Sub (T.G j)) (C₀ : ℝ) (hM : Mid T H₁)
    (hF : Fine S n H₁) (hc : ∀ j, Chn (c j) (2 * n j) ∧ ∀ b, A.Word (c j b) ∧ -dg.deg (c j b) ≤ C₀ * card (T.G j)) :
    ∃ (G : Type 1) (_ : RkLat G) (g : LengthPreservingMonotoneMap Λ.W G),
    (Deep S → ∀ (c' : ∀ j, ℕ → Tj j) (x y : ∀ j, Tj j) (C : ℝ), (∀ j b, E j (c' j b) = ext (T.L j) (c j b)) →
      (∀ᶠ j in (T.U : Filter ℕ), ∀ u ∈ ({x j, y j} : Set _), A.Word (E j u) ∧
        HeightForForm dg (E j u) (EmbeddingNormSqForm (T.L j) (T.G j)) ≤ C * (T.H j * card (T.G j × B (T.L j)))) →
      Tendsto (fun j => jt (c' j) (2 * n j) (x j) (y j)) T.U
        (𝓝 (val (g.f (Λ.cls fun j => redL (S.σ j) (E j (x j))) ⊔ g.f (Λ.cls fun j => redL (S.σ j) (E j (y j))))))) ∧
    ((∀ j b (φ : Matrix _ _ ℚ), (fam (P := S.P j) fun _ => c j b).map φ ≤ fam (P := S.P j) fun _ => c j b) → ∀ a : AmbientOperator S.amb S.amb,
      (∀ᶠ j in (S.s.U : Filter ℕ), ∃ u, IsShortWithPartialInverse (S.s.r j) (a j) u) → (∀ X, Adm X → val (Λ.cls fun j => (X j).map (a j)) = val (Λ.cls X)) → ∀ X Y, Adm X → Adm Y →
      val (g.f (Λ.cls fun j => (X j).map (a j)) ⊔ g.f (Λ.cls fun j => (Y j).map (a j))) = val (g.f (Λ.cls X) ⊔ g.f (Λ.cls Y))) := by
  obtain ⟨Ta, ⟨C, H, Fl⟩, hL⟩ := head.2.2.2 A dg
  have LL := (hL S.s).2
  have M := morLaws formLaws A
  have M' := mapLaws formLaws A
  obtain ⟨_, Ln⟩ := lenLaws formLaws Ta H M M'
  have hC : 0 ≤ C := zero_le_one.trans H.one_le
  have h0 := abs_nonneg C₀
  have h1 : ∀ j, 0 ≤ H₁ j := fun j => zero_le_one.trans (hM.1 j).1
  have cv : ∀ {f : ℕ → ℝ} {a}, Tendsto f S.s.U a → Tendsto f T.U a := by rw [S.U_eq]; exact id
  have wf : ∀ {j} {z : S.P j → A.M.Sub (T.G j)}, (∀ p, A.Word (z p)) → A.Word (fam z) := fun {j z} w =>
    Arith.word_pi (S := fun p : S.P j × Bool => z p.1) fun p => w p.1
  have kk : ∀ {m : ℕ} {a e : ℝ}, a ≤ C₀ * m → mu m ≤ e → a + C * e ≤ (C + |C₀|) * e := fun {m a e} p q => by
    nlinarith [mul_le_mul (le_abs_self C₀) ((le_mu m).trans q) (Nat.cast_nonneg _) h0]
  have km : ∀ {e : ℝ}, 0 ≤ e → C * e ≤ (C + |C₀|) * e := fun p => mul_le_mul_of_nonneg_right (by linarith) p
  let F := fn hM hF
  have tp := Adm.top M S.amb
  let u : ∀ j, ℕ → A.M.Sub (S.amb.k j) := fun j b => fam fun _ => c j b
  have wu : ∀ j b, A.Word (u j b) := fun j b => wf fun _ => ((hc j).2 b).1
  have cu : ∀ j, Chn (u j) (F.m j) := fun j => isChain_pi (hc j).1
  let T₀ : Fm A S.amb := Fm.on tp u (.of_forall wu)
  have lu : ∀ j b, (T₀.X j b).len dg (S.s.r j) ≤ S.s.r j * val (u j b) + (C + |C₀|) * mu (T₀.N j) := fun j b =>
    (sub_le_iff_le_add'.1 (abs_le.1 ((Fl ℚ).even_plain _ _ _ (S.s.r_pos j).le (wu j b))).2).trans
      (add_le_add_right (km (mu_nonneg _)) _)
  have hT : IsChainTopToBottom F Λ T₀ := by
    refine ⟨Fm.of₀ M le_rfl (tp.ok.mono fun j o b => M.on _ o ((cu j).1 b.le_succ)),
      (congrArg _ (funext fun j => congrArg Obj.plain (cu j).2.1)).trans Λ.cls_top,
      (ValLat.eq_of_le_of_val_le bot_le ?_).symm⟩
    rw [RkLat.val_bot]
    refine (Λ.val_cls _ (T₀.adm F.m)).le' (T₀.sm.mu (C + |C₀|)) (.of_forall fun j => ?_)
    simpa only [(cu j).2.2, RkLat.val_bot, mul_zero, zero_add] using lu j (F.m j)
  obtain ⟨G, _, g, hg⟩ := exists_g F M Ln hT
  refine ⟨G, inferInstance, g, fun dp c' x y K e hx => cv ?_, fun st a ha hv X Y x y => ?_⟩
  · obtain ⟨d, hd⟩ := hM.2
    have ad := Wb.adm_redL S (A := A) (x := fun _ => ⊤) (.of_forall fun _ => Arith.word_top)
    rw [← Wb.ev_iff S] at hx hd
    have px := hx.mono fun j p => p _ (.inl rfl)
    have py := hx.mono fun j p => p _ (.inr rfl)
    have ee : ∀ {x : ∀ j, Tj j}, (∀ᶠ j in (S.s.U : Filter ℕ), A.Word (E j (x j)) ∧
        HeightForForm dg (E j (x j)) (EmbeddingNormSqForm (T.L j) (T.G j)) ≤ K * (T.H j * card (T.G j × B (T.L j)))) →
        LeUpToNullSequence S.s.U (fun j => HeightForForm dg (E j (x j)) (EmbeddingNormSqForm (T.L j) (T.G j)) / (S.s.r j * S.s.w j)) fun _ => 0 := fun p =>
      (le_of_to (NormalizedTendsto.mul₀ dp K)).1.ev (p.mono fun j q =>
        sub_le_sub_right (div_le_div_of_nonneg_right q.2 (S.s.rw_pos j).le) _)
    have b0 : ∀ j, (card (B (T.L j)) : ℝ) ≠ 0 := fun j => Nat.cast_ne_zero.2 Wa.card_B_pos.ne'
    refine (chart F M Ln H hT ad (fun j => ⟨{z | A.Word z ∧ z ∈ Set.range (E j)}, ?_, ?_⟩)
      (fun j => S.s.r j * (2 * card (S.P j) / card (B (T.L j)))) (fun j b => E j (c' j b)) (abs_nonneg d) (add_nonneg hC h0)
      (fun _ _ p => p.1) (hd.mono fun j p => ?_) (fun j => ?_) (.of_forall fun j b => ?_)
      (x := fun j => E j (x j)) (y := fun j => E j (y j)) (px.mono fun _ p => ⟨p.1, _, rfl⟩)
      (py.mono fun _ p => ⟨p.1, _, rfl⟩) (ee px) (ee py) (px.mono fun _ p => p.1) (py.mono fun _ p => p.1) (hg _ _)).congr
      fun j => ?_
    · rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩
      exact ⟨Arith.word_sup p q, _, (E j).map_sup' a b⟩
    · rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩
      exact ⟨Arith.word_inf p q, _, (E j).map_inf' a b⟩
    · have sm := p.1.mono (mul_le_mul_of_nonneg_right (le_abs_self d) (h1 j))
      have nn := mul_nonneg (abs_nonneg d) (h1 j)
      refine ⟨fun z q => ⟨((Fl _).even _ _ z _ (S.places j) (S.s.r_pos j).le q.1 ((re j).le q.2)).trans
        (km (mu_nonneg _)), (neg_le_neg (km (errorTerm_nonneg nn _))).trans ((Fl _).lower _ z _ sm q.1)⟩, fun b => ?_⟩
      rw [e]
      refine ((Fl _).upper _ _ _ sm ((hc j).2 b).1).trans (kk ?_ (mu_le_errorTerm nn _))
      rw [card_prod]; push_cast
      linarith [mul_le_mul_of_nonneg_left ((hc j).2 b).2 (Nat.cast_nonneg (α := ℝ) (card (B (T.L j))))]
    · refine ⟨?_, fun b => ⟨?_, _, rfl⟩⟩
      · simp only [e]; exact isChain_pi (hc j).1
      · rw [e]; exact Arith.word_pi fun _ => ((hc j).2 b).1
    · rw [e]
      refine ⟨(Fl _).ext_fam _ _ _ _ (S.places j), (lu j b).trans_eq (congrArg (· + _) ?_)⟩
      refine (congrArg _ (val_pi _)).trans (Eq.trans ?_ (congrArg _ (val_pi _)).symm)
      have := b0 j
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_prod, card_bool]
      push_cast; field_simp
    · have : jt (c' j) (2 * n j) (x j) (y j) = (card (T.G j × B (T.L j)) : ℝ)⁻¹ *
          jt (fun b => E j (c' j b)) (2 * n j) (E j (x j)) (E j (y j)) := by
        simp only [jt, ve, Finset.mul_sum, mul_sub, SupHomClass.map_sup, InfHomClass.map_inf]
        rfl
      refine Eq.trans (congrArg (· * _) ?_) this.symm
      have := b0 j
      have := (S.s.r_pos j).ne'
      have := (S.card_pos j).ne'
      have : (card (T.G j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
      rw [w_mul, card_prod]; push_cast; field_simp
  · exact act' F M Ln M' hT (ha.mono fun j ⟨_, q⟩ => by rw [zero_mul]; exact q.1)
      (Fm.of₀ M zero_le_one (ha.mono fun j ⟨_, q⟩ b => (plain_map_morphisms (st j b) (S.s.r_pos j).le q).1))
      (Fm.of₀ M zero_le_two (ha.mono fun j ⟨_, q⟩ b => (plain_map_morphisms (st j _) (S.s.r_pos j).le q).2 _)) x y hv (hg _ _) (hg _ _)
end ReductionNearSupport

end JetModuleSystems
