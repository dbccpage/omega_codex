import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.Ultrapower
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.Ultraproduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticePresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Seeds PartialClassEmbedding MulOpposite
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

theorem ev_mk₃ {F : Type} [OpField F] (c : ℕ × ℕ × ℕ → F) : ev (mk₃ c) = mk₃ fun q => ev (c q) := move_mk₃ ..

theorem renumber {K F : Type} [OpField K] [OpField F] [Consts K F] (c : ℕ × ℕ × ℕ → K) : ev (emb _ _ (ev (ev (ev (mk₃ c))))) = mk₃ (fun q => emb K F (ev (ev (ev (ev (c q)))))) ∧
    ev (mk₃ c) = regroup ^ 4 • mk₃ fun q => ev (ev (ev (ev (ev (c q))))) :=
  ⟨by simp only [ev_mk₃, emb_mk₃, map_ev], by simp only [← ev_mk₃, pow_succ, pow_zero, one_smul, mul_smul, (regroup_smul _).1]⟩

theorem map_mk₃ {F G : Type} [OpField F] [OpField G] (j : F →ₒ G) (s) : UltraPower.map late (UltraPower.map late (UltraPower.map late j)) (mk₃ s) = mk₃ (j <| s ·) :=
  (UltraPower.map_mk _ _).trans (congrArg _ (funext fun _ => (UltraPower.map_mk _ _).trans (congrArg _ (funext fun _ => UltraPower.map_mk _ _))))

variable {P V : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] (ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V)

abbrev Native.over : Native X := ⟨Y.Cᵐᵒᵖ, V, ρ.comp (groundFn Y).toRingHom⟩

structure IsOdd (Z : Submodule Y.Cᵐᵒᵖ V) : Prop where
  full (c) : Z ≤ Z.comap (ρ (emb Y.C _ c))
  spans : Rk Z (.span _ {ξ ∈ Z | ∀ c, ρ (emb Y.C _ c) ξ = op (ev c) • ξ}) = 0

variable {ρ} in
theorem IsOdd.sup {Z W} (h : IsOdd ρ Z) (k : IsOdd ρ W) : IsOdd ρ (Z ⊔ W) :=
  ⟨fun c => sup_le ((h.full c).trans (Submodule.comap_mono le_sup_left)) ((k.full c).trans (Submodule.comap_mono le_sup_right)), le_zero_iff.1 ((Rk.sup_le_add ..).trans (add_nonpos
    ((Rk.anti_right (Submodule.span_mono fun _ => And.imp_left Submodule.mem_sup_left)).trans h.spans.le)
    ((Rk.anti_right (Submodule.span_mono fun _ => And.imp_left Submodule.mem_sup_right)).trans k.spans.le)))⟩

variable [NeZero d]

structure TrueLimit where
  N : ModuleCat.{0} Y.flat.Cᵐᵒᵖ
  w : Y.flat.Fn →+* Module.End Y.flat.Cᵐᵒᵖ N
  lim : Submodule Y.Cᵐᵒᵖ V → Submodule Y.flat.Cᵐᵒᵖ N
  tends : (Native.over ρ).Tends (w.comp (UltraPower.map late (UltraPower.map late (UltraPower.map late (groundFn Y)))).toRingHom) lim
  closed : Saturated (⊥ : Submodule Y.flat.Cᵐᵒᵖ N)
  keeps {Z} : IsOdd ρ Z → 𝔤 Z ⊥ ≠ ∞ → (Native.Limit.mk _ _ _ _ tends).Keeps Z
  lifts {π} : (∀ s, Commute π (ρ s)) → (Native.Limit.mk _ _ _ _ tends).Lifts π
  odd {Z} : IsOdd ρ Z → 𝔤 Z ⊥ ≠ ∞ → 𝔤 (lim Z) (.span _ {ξ ∈ lim Z | ∀ c, w (ev (emb Y.flat.C _ (ev (ev (ev c))))) ξ = op (ev c) • ξ}) = 0

variable {ρ} in
abbrev TrueLimit.limit (L : TrueLimit ρ) : (Native.over ρ).Limit := ⟨_, _, _, _, L.tends⟩

set_option maxHeartbeats 800000 in
instance : Nonempty (TrueLimit ρ) := by
  obtain ⟨Φ, _, _, los, vec, onto, smul, natural⟩ := exists_ultra Y.C (regroup ^ 4)
  let Λ (κ) : Tests.Limit.Lim (fun _ : ℕ × ℕ × ℕ => Y.Cᵐᵒᵖ) tripleUltrafilter fun _ => 1⁻¹ :=
    { S := Y.flat.Cᵐᵒᵖ, Φ, κ, tendsto _ := by simpa only [inv_one, ENNReal.coe_one, one_mul] using los _ _ }
  obtain ⟨κ, sees, has⟩ := ((show Tendsto Λ atTop (Tests.Limit.big ..) from tendsto_comap_iff.2 tendsto_id).eventually (Native.over ρ).eventually_keeps).exists
  obtain ⟨w, e⟩ := Native.exists_terms (A := .over ρ) ρ (Λ κ)
  have t := has.tends e sees (j := groundFn Y) (fun _ => rfl) (u := w.comp (UltraPower.map late (UltraPower.map late (UltraPower.map late (groundFn Y)))).toRingHom)
    fun s => congrArg w (map_mk₃ ..)
  refine ⟨.of _ (_ ⧸ Native.nulls (A := .over ρ) ρ (Λ κ)), w, _, t, fun Z z => ?_, fun o fin _ => Native.le_limit sees (Native.gauge_nulls sees Y.C o.full fin) fin,
    fun c => let ⟨f, x, y⟩ := Native.exists_lift (A := .over ρ) (ρ := ρ) (L := Λ κ) e c; ⟨f, fun _ => x _, y⟩, fun {Z} o fin => ?_⟩
  · rw [← gauge_eq_Rk, ← Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _) Z, Gauge.map_bot, Submodule.ker_mkQ] at z
    exact (Submodule.mkQ_surjective _).forall.2 fun _ m => (Submodule.Quotient.mk_eq_zero _).2 (Gauge.closed_closure _ _ z m)
  let L := Native.Limit.mk _ _ _ _ t
  suffices ∀ O : Submodule L.R L.N, .span _ {ξ ∈ L.lim Z | ∀ c : Y.flat.C, w (ev (emb Y.flat.C Y.flat.Fn (ev (ev (ev c))))) ξ = (show L.R from op (ev c)) • ξ} = O →
    𝔤 (L.lim Z) O = 0 from this _ rfl
  intro O eq
  have one (v) (m : v ∈ Submodule.span Y.Cᵐᵒᵖ {ξ ∈ Z | ∀ c, ρ (emb Y.C _ c) ξ = op (ev c) • ξ}) : L.lim (Y.Cᵐᵒᵖ ∙ v) ≤ O := by
    induction m using Submodule.span_induction with
    | zero => rw [Submodule.span_zero_singleton, L.bot]; exact bot_le
    | add a b _ _ x y => exact (L.mono ((Submodule.span_singleton_le_iff_mem ..).2 (Submodule.add_mem_sup (Submodule.mem_span_singleton_self a)
        (Submodule.mem_span_singleton_self b)))).trans ((L.sup ..).trans_le (sup_le x y))
    | smul _ _ _ x => exact (L.mono (Submodule.span_singleton_smul_le ..)).trans x
    | mem v m =>
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨x, rfl⟩ := onto _ x
      choose c same using fun q => Submodule.mem_span_singleton.1 (x q).2
      have multiple := (natural _ _ (incl (V := (Native.over ρ).copies) fun _ => Y.Cᵐᵒᵖ ∙ v) x).trans
        ((congrArg _ (funext (same · |>.symm))).trans (smul (Native.over ρ).copies (c · |>.unop) fun _ => v).symm)
      refine Set.mem_of_eq_of_mem (s := (O : Set L.N)) ((congrArg (Native.nulls (A := .over ρ) ρ (Λ κ)).mkQ multiple).trans (map_smul ..)) (O.smul_mem _ (eq.le (Submodule.subset_span ⟨?_, ?_⟩)))
      · exact ⟨_, ⟨vec _ fun _ => ⟨v, m.1⟩, natural ..⟩, rfl⟩
      refine mk₃_surjective.forall.2 fun c => ?_
      rw [show ev (emb Y.flat.C Y.flat.Fn _) = _ from (renumber (F := Y.Fn) c).1, show (ev (mk₃ c) : Y.flat.C) = _ from (renumber (F := Y.Fn) c).2, ← map_smul]
      exact congr($(e _) _).trans (congrArg _ ((natural ..).trans ((congrArg _ (funext fun q => m.2 _)).trans (smul (Native.over ρ).copies _ fun _ => v).symm)))
  refine le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_)
  obtain ⟨U, le, fg, near⟩ := Rk.exists_fg_near (X := .span Y.Cᵐᵒᵖ {ξ ∈ Z | ∀ c, ρ (emb Y.C _ c) ξ = op (ev c) • ξ})
    (ne_top_of_le_ne_top (gauge_eq_Rk Z ⊥ ▸ fin) (Rk.mono_left (Submodule.span_le.2 fun _ => And.left))) pos.ne'
  rw [sup_bot_eq] at near
  refine (Gauge.anti_right _ (Submodule.fg_induction (motive := fun U _ => U ≤ _ → L.lim U ≤ O) (fun v l => one v (l (Submodule.mem_span_singleton_self v)))
    (fun _ _ _ _ x y l => (L.sup ..).trans_le (sup_le (x (le_sup_left.trans l)) (y (le_sup_right.trans l)))) U fg le)).trans ((L.gauge Z U).trans ?_)
  grw [gauge_eq_Rk, Rk.triangle Z _ U, o.spans, near, zero_add]

end FormsAsCovers.Summit.Diagonal
