import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Ground
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Barycentres

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
namespace Up
section
open FiniteLengthSystem PP Classical HeightLimitLattices.Gr
variable {A : Arith} {dg : Degree A} {T : Tower} (W : LatW dg T)
theorem e_le {j} {x y : W.Tj j} (l : W.e j x ≤ W.e j y) : x ≤ y := inf_eq_left.1
  (ValLat.eq_of_le_of_val_le inf_le_left (by rw [W.val_e, W.val_e, InfHomClass.map_inf, inf_eq_left.2 l]))
theorem e_inj {j} {x y : W.Tj j} (l : W.e j x = W.e j y) : x = y := le_antisymm (e_le W l.le) (e_le W l.ge)
def IsCut (d : ∀ j, T.G j → ℕ) (gr : LengthPreservingMonotoneMap W.N W.N) : Prop := ∀ x y : ∀ j, W.Tj j, (∀ j, W.e j (y j) =
  PeriodBoundGradedLattices.Gr.cuts (PeriodBoundGradedLattices.Gr.ev (d j) _) (Nat.log 2 (card (T.G j)) + 1) (W.e j (x j))) → gr.f (W.U.cls x) = W.U.cls y
open Tower.Sight in
def GradingWithCutsStatement : Prop := ∀ {A : Arith} {dg : Degree A} {T : Tower} (W : LatW dg T) (H₁ : ℕ → ℝ) (d : ∀ j, T.G j → ℕ), Mid T H₁ →
  (∀ j a, d j a < card (T.G j)) → ∃ gr : LengthPreservingMonotoneMap W.N W.N, IsCut W d gr ∧ (∀ x ∈ W.K, gr.f x ∈ W.K) ∧ ∀ (S : T.Sight) (V : LatV W S) (θ θ₀ : S.Mat)
    (z : ∀ j, S.P j → A.M.Sub (T.G j)), Deep S → Tame θ → Tame θ₀ → (∀ j p, Tri (d j) (θ j p) (θ₀ j p)) →
    (∀ᶠ j in (T.U : Filter ℕ), ∀ p, A.Word (z j p) ∧ ∀ i, (z j p).map (diagonal fun a => if d j a = i then (1 : ℚ) else 0) ≤ z j p) →
    ∀ x ∈ W.K, val (V.act θ₀ (V.red (gr.f x)) ⊔ pf V z) ≤ val (V.act θ (V.red x) ⊔ pf V z)

open PeriodBoundGradedLattices.Gr in
theorem grading_with_cuts (h : HeightLimitLattices.Head) : GradingWithCutsStatement := by
  intro A dg T W H₁ d ⟨h1, c, hc⟩ hd
  obtain ⟨-, -, K, h⟩ := h
  obtain ⟨Ta, ⟨C, H, F⟩, LL⟩ := h A dg
  have C0 : 0 ≤ C := zero_le_one.trans H.one_le
  have bud : ∀ᶠ j in (T.U : Filter ℕ), Wa.Bud (T.L j) (T.G j) c (H₁ j) := hc.mono fun j a => ⟨(h1 j).1, a.1, a.2⟩
  let k := fun j => Nat.log 2 (card (T.G j)) + 1
  have : ∀ j (x : W.Tj j), ∃ y, W.e j y = cuts (ev (d j) _) (k j) (W.e j x) := fun j x =>
    (W.range_e j).ge (cuts_ind (stable_cut (F _)) _ _ ((W.range_e j).le ⟨x, rfl⟩))
  choose f hf using this
  have hv : ∀ j x, val (f j x) = val x := fun j x => by rw [W.val_e, W.val_e, hf, length_cuts]
  let e : ∀ j, LengthPreservingMonotoneMap (W.Tj j) (W.Tj j) := fun j => ⟨⟨f j, fun x y l => inf_eq_left.1 (ValLat.eq_of_le_of_val_le inf_le_left (by
    rw [W.val_e, W.val_e, InfHomClass.map_inf, hf, hf, inf_eq_left.2 (cuts_mono _ (OrderHomClass.mono _ l))]))⟩,
    hv j, RkLat.eq_top_of_val (hv j ⊤).ge⟩
  refine ⟨um W.U W.U e, fun x y hy => (ultraproductMap_class _ _ e x).trans (congrArg _ (funext fun j => e_inj W ((hf j _).trans (hy j).symm))),
    fun x hk => ?_, fun S V θ θ₀ z dp tθ tθ₀ tri hz x hk => ?_⟩
  · obtain ⟨x, a, rfl, hx⟩ := (W.mem_K x).1 hk
    refine (W.mem_K _).2 ⟨fun j => f j (x j), a + (8 * c + 6) * (C * (64 * c)), (ultraproductMap_class _ _ e x).symm, ?_⟩
    filter_upwards [hx, bud] with j ⟨w, l⟩ b
    rw [hf]
    have := ht_cuts (E := ev (d j) _) (Q := fun _ => EmbeddingNormSqForm (T.L j) (T.G j)) Ta H (fun _ => (K _).pos _) numberFieldForm_coordProj_le
      (fun _ _ _ => le_rfl) (k j) _ w
    have m := marg b (h1 j).2 C0 (Nat.le_mul_of_pos_left _ four_pos)
    have := mul_nonneg C0 (mu_nonneg (2 * card (T.G j × B (T.L j))))
    exact ⟨cuts_word _ w, by linarith⟩
  obtain ⟨x, a, rfl, hx⟩ := (W.mem_K x).1 hk
  have M := morLaws formLaws A
  have key : ∀ (t : S.Mat) (x : ∀ j, W.Tj j), Tower.Sight.Tame t → (∀ᶠ j in (T.U : Filter ℕ), A.Word (W.e j (x j))) →
      S.s.NormalizedTendsto (fun j => (((redL (S.σ j) (W.e j (x j))).map (realMatrixOfComplexFamily (t j))).add (.plain (fam (z j)))).len dg (S.s.r j))
        (val (V.act t (V.red (W.U.cls x)) ⊔ pf V z)) := fun t x tt w => by
    obtain ⟨ad, rc⟩ := V.red_cls x w
    have p := Scale.Adm.plain (k := S.amb) M (S := fun j => fam (z j))
      ((Wb.ev_iff S).2 (hz.mono fun j a => Word.pi fun p => (a p.1).1))
    have q := ad.map (k' := S.amb) M fun j => realMatrixOfComplexFamily (t j)
    rw [rc, (V.act_eq t tt).2, (LL S.s).2.map_cls _ _ _ _ (V.act_eq t tt).1 ad, ← V.Λ.cls_add _ _ q p]
    exact V.Λ.val_cls _ (q.add M p)
  obtain ⟨Ct, Ct0, bt⟩ := id tθ
  rw [ultraproductMap_class]
  refine (key θ₀ _ tθ₀ (hx.mono fun j a => (hf j _).symm ▸ cuts_word _ a.1)).le (key θ x tθ (hx.mono fun j a => a.1))
    ((Scale.NormalizedTendsto.mul₀ dp (a + C * (2 * c) + (8 * c + 6) * (C * (64 * c)))).add₀ (Scale.HasNegligibleMargin.er S.adm Ct0 1)) ?_
  rw [Wb.ev_iff]
  filter_upwards [hx, bud, hz, bt] with j ⟨w, l⟩ b hz bt
  have e₀ : (fun p => bl (d j) (θ j p) 0) = θ₀ j := by
    ext p a b; simp [bl, (tri j p a b).2]
  have e₁ : (fun p => bl (d j) (θ j p) (k j)) = θ j := by
    have : ∀ a, d j a / 2 ^ k j = 0 := fun a => Nat.div_eq_of_lt ((hd j a).trans (Nat.lt_pow_succ_log_self one_lt_two _))
    ext p a b; simp [bl, this]
  have st := fun p => dyadic_block_binary_digit_step fun a b => (tri j p a b).1
  have ky := len_cuts (E := ev (d j) _) (E' := ev (d j) _)
    (M := fun i => realMatrixOfComplexFamily (fun p => bl (d j) (θ j p) i) * embM (S.σ j) (T.G j)) Ta H ((K _).pos _) numberFieldForm_coordProj_le
    (fun i x => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, embeddingMatrix_mulVec_coordProj]
      refine mulVec_coordProj (fun a b => ?_) _
      let φ : ℂ → ℝ := fun u => realMatrixOfComplexFamily (fun _ _ _ => u) a b
      have := congrArg φ (st a.2.1 i a.1 b.1).1
      rw [apply_ite φ, apply_ite φ, show φ 0 = 0 by simp [φ, realMatrixOfComplexFamily, realOrImaginaryPart]] at this
      convert this using 2 <;> rfl)
    (fun i x e => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      refine mul_off (E := ev (d j) _ i) (fun a b n => ?_) (by rw [← embeddingMatrix_mulVec_coordProj, e, mulVec_zero])
      unfold realMatrixOfComplexFamily
      simp only [(st a.2.1 i a.1 b.1).2 n])
    (Z := fam (z j)) (Word.pi fun p => (hz p.1).1) (fam_prj (hd j) fun p => (hz p).2) w (k j) (S.s.r j)
    (mul_nonneg Ct0 (S.s.et_pos j).le) fun v => by
      rw [e₁, ← mulVec_mulVec]
      refine (Wb.bd_real (fun p => (bt p).1) _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      linarith [(K _).le _ _ (S.places j) v, euclideanForm_nonneg (embM (S.σ j) (T.G j) *ᵥ v)]
  simp only [e₀, e₁] at ky
  have m := marg b (h1 j).2 C0 (n := card (T.G j × B (T.L j) ⊕ T.G j × S.P j × Bool)) (by
    have := Nat.mul_le_mul_left (card (T.G j)) (LC.card_le_B (S.places j))
    simp only [card_sum, card_prod, card_bool]; nlinarith)
  have lo := b.lower C0 (F _) _ (cuts_word (E := ev (d j) _) (k j) w)
  have c0 : 0 ≤ c := nonneg_of_mul_nonneg_left b.cH (one_pos.trans_le b.one)
  have hh : C * (2 * c * (H₁ j * card (T.G j × B (T.L j)))) ≤ C * (2 * c * (T.H j * card (T.G j × B (T.L j)))) := by
    gcongr; nlinarith [(h1 j).1, (h1 j).2]
  have := le_mu (card (T.G j × B (T.L j)))
  change ((ob _ _ (W.e j (f j (x j)))).add _).len dg _ ≤ ((ob _ _ (W.e j (x j))).add _).len dg _ + _
  rw [hf]
  unfold er
  change (4 * (k j : ℝ) + 2) * _ ≤ _ at m
  rw [add_assoc, add_assoc] at ky
  exact le_trans ky (add_le_add le_rfl (by linarith))

end

open WF ValLat HeightLimitLattices.Gr
def Span0 : Prop := ∀ {𝒰 : Ultrafilter ℕ} {T : ℕ → Type} [∀ j, RkLat (T j)] {N : Type} [RkLat N] (U : RkLat.IsUltra 𝒰 T N)
  (W : Type) [RkLat W] (Φ Ψ : LengthPreservingMonotoneMap N W) (n : ℕ) (e : ∀ j, (Fin n → ℤ) → LengthPreservingMonotoneMap (T j) (T j)) (ϱ ϱ' : ℕ → ℕ) (x : ∀ j, Fil (T j)),
  (∀ j a, (e j a).Inf) → (∀ j a b z, (e j (a + b)).f z = (e j a).f ((e j b).f z)) → (∀ j z, (e j 0).f z = z) →
  Tendsto (fun j => ((ϱ j : ℝ) + 1) / (ϱ' j + 1)) 𝒰 (𝓝 0) → Fil.UniformlySquareIntegrable 𝒰 x →
  (∀ ε > 0, ∀ᶠ j in (𝒰 : Filter ℕ), ∀ a : Fin n → ℤ, (∀ i, |a i| ≤ ϱ' j) → dist ((e j a).fil (x j)) (x j) ≤ ε) →
  (∀ s z : ∀ j, T j, (∀ j (a : Fin n → ℤ), (∀ i, |a i| ≤ ϱ j) → (e j a).f (s j) ≤ z j) → Φ.f (U.cls s) ≤ Ψ.f (U.cls z)) →
  Φ.fil (U.lim x) = Ψ.fil (U.lim x)

theorem span0 : Span0 := by
  intro 𝒰 T _ N _ U W _ Φ Ψ n e ϱ ϱ' x inf add e0 hϱ ui fx le
  have key : ∀ A : ℝ≥0, Φ.fil ((U.lim x).clip A) = Ψ.fil ((U.lim x).clip A) := fun A => by
    have cc : ∀ j, ((x j).clip A).clip A = (x j).clip A := fun j => Fil.ext (funext fun a => by
      simp only [Fil.step_clip_eq_ite]; split_ifs <;> rfl)
    choose κ h₁ h₂ using fun j => folner_ord (e j) (inf j) (add j) (e0 j) (cc j) (ϱ' j) (ϱ j)
    have up : Fil.UniformlySquareIntegrable 𝒰 fun j => (x j).clip A := .of_bounded A (.of_forall cc)
    have nr : ∀ ε > 0, ∀ᶠ j in (𝒰 : Filter ℕ), dist (κ j) ((x j).clip A) ≤ ε := fun ε hε => (fx ε hε).mono fun j h =>
      h₁ j ε fun a ha => by
        rw [show (e j a).fil ((x j).clip A) = ((e j a).fil (x j)).clip A from Fil.mapVal_clip_comm _ _ _ _ _]
        exact ((Fil.lipschitzWith_one_clip A).dist_le_mul _ _).trans (by simpa using h a ha)
    have uκ : Fil.UniformlySquareIntegrable 𝒰 κ := .of_near fun ε hε => ⟨_, up, nr ε hε⟩
    have e₁ : U.lim κ = (U.lim x).clip A := by
      rw [← U.lim_clip ui]
      exact eq_of_forall_dist_le fun ε hε => le_of_tendsto (U.tendsto_dist uκ up) (nr ε hε)
    have ht : Tendsto (fun j => (n : ℝ) * (ϱ j * (2 * A / (ϱ' j + 1)))) 𝒰 (𝓝 0) := by
      refine squeeze_zero (fun j => by positivity) (fun j => ?_) (by simpa using hϱ.const_mul (n * (2 * (A : ℝ))))
      rw [show (n : ℝ) * (ϱ j * (2 * A / (ϱ' j + 1))) = n * (2 * A) * (ϱ j / (ϱ' j + 1)) by ring]
      gcongr; linarith
    obtain ⟨uz, e₂⟩ := U.lim_addConst uκ ht
    rw [Fil.addConst_zero] at e₂
    have an : ∀ y : ∀ j, Fil (T j), Antitone fun b => U.cls fun j => (y j).step b :=
      fun y _ _ h => OrderHomClass.mono U.cls fun j => (y j).anti h
    refine Fil.ext (funext fun a => eq_of_le_of_val_le ?_ (by rw [LengthPreservingMonotoneMap.fil_step, LengthPreservingMonotoneMap.fil_step, Φ.hv, Ψ.hv]))
    rw [LengthPreservingMonotoneMap.fil_step, LengthPreservingMonotoneMap.fil_step, ← e₁]
    conv_rhs => rw [← e₂]
    rw [U.lim_step uκ, U.lim_step uz, map_biInf Φ.f.monotone Φ.hv (an _), map_biInf Ψ.f.monotone Ψ.hv (an _)]
    exact iInf₂_mono fun b _ => le _ _ fun j a ha => h₂ j a ha b
  exact tendsto_nhds_unique ((Φ.lip.continuous.tendsto _).comp (Fil.tendsto_clip _))
    (((Ψ.lip.continuous.tendsto _).comp (Fil.tendsto_clip _)).congr fun A => (key A).symm)

end Up
end PeriodBoundGradedLattices
