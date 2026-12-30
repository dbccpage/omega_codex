import Gln.AnabelianGeometry.CoveringTowers.Action.Gerbe
import Gln.AnabelianGeometry.CoveringTowers.Action.Scalars
import Gln.AnabelianGeometry.CoveringTowers.Action.UnitCohomology

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

open Filter Topology

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

namespace Gerbe

variable (𝒢 : Gerbe X)

structure Choice (N : Subgroup X.group) where
  map (U U₀ : Cover X) (e : X.group) : (𝒢.complex U).module → (𝒢.complex U₀).module
  factor (U : Cover X) (e e' : X.group) : Iwasawa p (Layer U.subgroup)
  isMap : ∀ {U U₀ : Cover X} {e}, N ≤ U.subgroup → N ≤ U₀.subgroup → Carries e U.subgroup U₀.subgroup →
    𝒢.IsMap U U₀ e (map U U₀ e)
  mass : ∀ U e e', Iwasawa.augmentation p _ (factor U e e') = 1
  map_map : ∀ {U U₁ U₂ : Cover X} {e e'}, N ≤ U.subgroup → N ≤ U₁.subgroup → N ≤ U₂.subgroup →
    Carries e U₁.subgroup U₂.subgroup → Carries e' U.subgroup U₁.subgroup →
    ∀ v, map U₁ U₂ e (map U U₁ e' v) = factor U₂ e e' • map U U₂ (e * e') v
  push_factor : ∀ {U U₀ : Cover X}, N ≤ U.subgroup → U.subgroup ≤ U₀.subgroup →
    ∀ e e', push p U.subgroup U₀.subgroup 1 (factor U e e') = factor U₀ e e'
  factor_last : ∀ U {e e'}, e ∈ lastTerm X ∨ e' ∈ lastTerm X → factor U e e' = 1
  map_last : ∀ {U : Cover X}, N ≤ U.subgroup → ∀ x ∈ lastTerm X, ∀ v, map U U x v = v

theorem exists_isMap_quotient (N : Cover X) [N.subgroup.Normal] (q : X.group ⧸ lastTerm X) :
    ∃ φ, (∀ e : X.group, ↑e = q → 𝒢.IsMap N N e φ) ∧ (q = 1 → φ = id) := by
  by_cases hq : q = 1
  · exact ⟨id, fun e he => 𝒢.isMap_id (N.derived_le ((QuotientGroup.eq_one_iff e).1 (he.trans hq))),
      fun _ => rfl⟩
  obtain ⟨e₀, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨φ, hφ⟩ := 𝒢.exists_isMap (.of_normal N.subgroup e₀)
  refine ⟨φ, fun e he => ?_, fun h => (hq h).elim⟩
  simpa using 𝒢.comp hφ (𝒢.isMap_id (N.derived_le (QuotientGroup.eq.1 he.symm)))

theorem nonempty_choice (N : Cover X) [N.subgroup.Normal] : Nonempty (𝒢.Choice N.subgroup) := by
  choose a ha ha₁ using 𝒢.exists_isMap_quotient N
  replace ha (e : X.group) := ha e e rfl
  replace ha₁ := ha₁ 1 rfl
  choose c hc hac using fun e e' => 𝒢.exists_smul (ha (e * e')) (𝒢.comp (ha e) (ha e'))
  simp only [Function.comp_apply] at hac
  choose! f hf using fun (U : Cover X) (h : N.subgroup ≤ U.subgroup) => 𝒢.exists_isMap (.of_le h)
  have (U U₀ : Cover X) (e : X.group) (h : N.subgroup ≤ U.subgroup) (h₀ : N.subgroup ≤ U₀.subgroup)
      (he : Carries e U.subgroup U₀.subgroup) :
      ∃ ψ, 𝒢.IsMap U U₀ e ψ ∧ ∀ v, ψ (f U v) = f U₀ (a e v) :=
    (hf U h).exists_factor (θ := f U₀ ∘ a e) he (by simpa using 𝒢.comp (hf U₀ h₀) (ha e))
  choose! φ hφ hφf using this
  refine ⟨φ, fun U e e' => push p _ _ 1 (c e e'), hφ _ _ _, by simp [hc], ?_,
    fun h h₀ _ _ => push_push_one h₀ h _, fun U e e' h => ?_, fun {U} h x hx => ?_⟩
  · intro U U₁ U₂ e e' h h₁ h₂ he he'
    refine (hf U h).eq_of_comp (𝒢.comp (hφ _ _ _ h₁ h₂ he) (hφ _ _ _ h h₁ he'))
      (𝒢.smul _ (by simp [hc]) (hφ _ _ _ h h₂ (he.mul he'))) fun v => ?_
    rw [hφf _ _ _ h h₁ he', hφf _ _ _ h₁ h₂ he, hφf _ _ _ h h₂ (he.mul he'), hac,
      (hf U₂ h₂).map_smul]
  · suffices c e e' = 1 by rw [this, map_one]
    refine (ha (e * e')).cancel fun v => ?_
    rw [← hac]
    rcases h with h | h <;> simp [(QuotientGroup.eq_one_iff _).2 h, ha₁]
  · have hxU := U.derived_le hx
    refine (hf U h).eq_of_comp (hφ _ _ _ h h (.of_mem hxU)) (𝒢.isMap_id hxU) fun v => ?_
    rw [hφf _ _ _ h h (.of_mem hxU), (QuotientGroup.eq_one_iff _).2 hx, ha₁]
    rfl

theorem nonempty_choice_bot : Nonempty (𝒢.Choice ⊥) := by
  have C (n : ℕ) := (𝒢.nonempty_choice (Cover.frattini X n)).some
  obtain ⟨F, hF⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hle (U : Cover X) : ∀ᶠ n in F, (Cover.frattini X n).subgroup ≤ U.subgroup := by
    obtain ⟨n, hn⟩ := U.exists_frattini_le
    exact hF ((eventually_ge_atTop n).mono fun _ h => (Cover.frattini_antitone h).trans hn)
  choose! φ hφ hlim using fun (U U₀ : Cover X) e (he : Carries e U.subgroup U₀.subgroup) =>
    Gerbe.exists_tendsto F (((hle U).and (hle U₀)).mono fun n h => (C n).isMap h.1 h.2 he)
  choose c hc hclim using fun U e e' => exists_tendsto_mass F (.of_forall fun n => (C n).mass U e e')
  have hconst U U₀ e he v := hlim U U₀ e he (fun _ => v) v tendsto_const_nhds
  refine ⟨φ, c, fun _ _ => hφ _ _ _, hc, ?_, ?_, fun U e e' h => ?_, fun {U} _ x hx v => ?_⟩
  · intro U U₁ U₂ e e' _ _ _ he he' v
    refine tendsto_nhds_unique_of_eventuallyEq (hlim _ _ _ he _ _ (hconst _ _ _ he' v))
      ((hclim U₂ e e').smul (hconst _ _ _ (he.mul he') v)) ?_
    filter_upwards [hle U, hle U₁, hle U₂] with n h h₁ h₂ using (C n).map_map h h₁ h₂ he he' v
  · intro U U₀ _ h e e'
    exact tendsto_nhds_unique_of_eventuallyEq ((continuous_push.tendsto _).comp (hclim U e e'))
      (hclim U₀ e e') ((hle U).mono fun n hn => (C n).push_factor hn h e e')
  · exact tendsto_nhds_unique_of_eventuallyEq (hclim U e e') tendsto_const_nhds
      (.of_forall fun n => (C n).factor_last U h)
  · exact tendsto_nhds_unique_of_eventuallyEq (hconst _ _ _ (.of_mem (U.derived_le hx)) v)
      tendsto_const_nhds ((hle U).mono fun n hn => (C n).map_last hn x hx v)

variable {𝒢} in
theorem Choice.cocycle (C : 𝒢.Choice ⊥) (N : Cover X) [N.subgroup.Normal] (e e' e'' : X.group) :
    C.factor N e e' * C.factor N (e * e') e'' =
      push p N.subgroup N.subgroup e (C.factor N e' e'') * C.factor N e (e' * e'') := by
  have hmap e := C.isMap bot_le bot_le (.of_normal N.subgroup e)
  have hmul e e' := C.map_map bot_le bot_le bot_le (.of_normal N.subgroup e) (.of_normal N.subgroup e')
  refine (hmap (e * e' * e'')).cancel fun v => ?_
  rw [mul_smul, ← hmul, ← hmul, hmul e', (hmap e).map_smul, hmul, mul_smul, mul_assoc]

variable {𝒢} in
theorem Choice.exists_coboundary (C : 𝒢.Choice ⊥) (h : Standing ρ X) (hk : 2 ≤ k) :
    ∃ (m : ℤ_[p]) (b : X.group → Iwasawa p (Layer (lastTerm X))),
      (∀ e, Iwasawa.augmentation p _ (b e) = 1) ∧
      (∀ (U : Cover X) e e', push p _ U.subgroup 1 (b e * push p _ (lastTerm X) e (b e')) *
        C.factor U e e' = push p _ U.subgroup 1 (b (e * e'))) ∧
      ∀ v : lastTerm X, ∃ y, IsPower m (Layer.mk _ v) y ∧ b v = Iwasawa.of p y := by
  choose c hc using fun e e' => exists_of_iInf (fun U : Cover X => U.isClosed) (directed_cover X)
    (iInf_cover X) (C.factor · e e') fun _ _ hU => C.push_factor bot_le hU e e'
  have hext {a b : Iwasawa p (Layer (lastTerm X))} := ext_of_iInf (a := a) (b := b)
    (fun n => (Cover.frattini X n).isClosed) (directed_frattini X) Cover.iInf_frattini
  have hlast {e e'} (he : e ∈ lastTerm X ∨ e' ∈ lastTerm X) : c e e' = 1 :=
    hext fun n => by rw [hc, C.factor_last _ he, map_one]
  obtain ⟨m, b, hb, hbc, hbv⟩ := unit_twoCocycle h hk c
    (fun e e' => by rw [← C.mass (.top X) e e', ← hc, augmentation_push])
    (fun e e' e'' => hext fun n => by
      have hn := (Cover.frattini X n).derived_le
      rw [map_mul, map_mul, ← push_comm (.of_normal _ e) hn hn]
      simpa only [hc] using C.cocycle (Cover.frattini X n) e e' e'')
    fun v hv e => ⟨hlast (.inl hv), hlast (.inr hv)⟩
  exact ⟨m, b, hb, fun U e e' => by rw [← hc e e' U, ← map_mul, hbc], hbv⟩

variable [∀ U : Cover X, IsFree p (Layer U.subgroup)]

theorem exists_splitting_last (h : Standing ρ X) (hk : 2 ≤ k) : ∃ (m : ℤ_[p]) (S : 𝒢.Splitting),
    ∀ (U : Cover X) (x : U.subgroup), x.1 ∈ lastTerm X →
      ∀ v, S.map U U x v = Iwasawa.of p (IsFree.powerMap m (Layer.mk _ x)) • v := by
  obtain ⟨C⟩ := 𝒢.nonempty_choice_bot
  obtain ⟨m, b, hb, hbc, hbv⟩ := C.exists_coboundary h hk
  obtain ⟨φ, hφ⟩ : ∃ φ : ∀ U U₀ : Cover X, X.group → (𝒢.complex U).module → (𝒢.complex U₀).module,
      ∀ U U₀ e v, φ U U₀ e v = push p _ U₀.subgroup 1 (b e) • C.map U U₀ e v :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have hlast (U : Cover X) (x : U.subgroup) (hx : x.1 ∈ lastTerm X) (v) :
      φ U U x v = Iwasawa.of p (IsFree.powerMap m (Layer.mk _ x)) • v := by
    obtain ⟨y, hy, hby⟩ := hbv ⟨x.1, hx⟩
    have : Layer.inclusion U.derived_le y = IsFree.powerMap m (Layer.mk _ x) :=
      IsFree.ext_dual p fun φ => by rw [hy.map _ φ, IsFree.isPowerMap m φ, Layer.inclusion_mk]
    rw [hφ, C.map_last bot_le _ hx, hby, push_of, move_one U.derived_le, this]
  refine ⟨m, ⟨φ, fun {U U₀ e} he => ?_, fun {U U₁ U₂ e e'} he' he v => ?_⟩, hlast⟩
  · rw [funext (hφ U U₀ e)]
    exact 𝒢.smul _ ((augmentation_push _).trans (hb e)) (C.isMap bot_le bot_le he)
  · rw [hφ U U₂, ← hbc, map_mul, mul_smul, mul_smul, hφ U₁, hφ U, (C.isMap bot_le bot_le he').map_smul,
      C.map_map bot_le bot_le bot_le he' he, push_comm he' U₁.derived_le U₂.derived_le]

variable {𝒢} in
def Splitting.HasExponent (S : 𝒢.Splitting) (m : ℤ_[p]) : Prop :=
  ∀ (U : Cover X) (x : U.subgroup) v,
    S.map U U x v = Iwasawa.of p (IsFree.powerMap m (Layer.mk _ x)) • v

theorem exists_splitting (h : Standing ρ X) (hk : 2 ≤ k) :
    ∃ (m : ℤ_[p]) (S : 𝒢.Splitting), S.HasExponent m := by
  obtain ⟨m, S, hS⟩ := 𝒢.exists_splitting_last h hk
  have hmap (U : Cover X) (x) (hx : x ∈ U.subgroup) := 𝒢.smul
    (Iwasawa.of p (IsFree.powerMap m (Layer.mk U.subgroup ⟨x, hx⟩))) (Iwasawa.augmentation_of _)
    (𝒢.isMap_id hx)
  simp only [id] at hmap
  choose! w hw hSw using fun U x hx => 𝒢.exists_smul (hmap U x hx) (S.isMap (.of_mem hx))
  refine ⟨m, S, fun U x v => ?_⟩
  rw [hSw U x x.2, character_eq_one h w hw ?_ ?_ ?_ U x x.2, one_smul]
  · intro U x hx y hy
    refine (hmap U _ (mul_mem hx hy)).cancel fun v => ?_
    rw [← hSw, ← S.map_map (.of_mem hx) (.of_mem hy), hSw U x hx, hSw U y hy,
      ← MulMemClass.mk_mul_mk _ x y hx hy]
    simp only [map_mul, smul_smul]
    exact congrArg (· • v) (by ring)
  · intro U U₀ e he x hx
    refine (𝒢.comp (hmap U₀ _ (he x hx)) (S.isMap he)).cancel fun v => ?_
    rw [Function.comp_apply, ← hSw, S.map_map (.of_mem (he x hx)) he, inv_mul_cancel_right,
      ← S.map_map he (.of_mem hx), hSw U x hx, (S.isMap he).map_smul, (S.isMap he).map_smul, push_of,
      IsFree.map_powerMap, move_mk he]
  · intro U x hx
    refine (hmap U x (U.derived_le hx)).cancel fun v => ?_
    rw [← hSw, one_smul, ← hS U _ hx]

end Gerbe

end MainClauses.AnabelianReciprocity.Tower.Action
