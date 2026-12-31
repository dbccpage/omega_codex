import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.LatticeUltraproduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Model.Over GenericFibreTheory.Rational
open Transport.Frame (points toPoints)
open scoped ENNReal NNReal

local notation "I" => ℕ × ℕ × ℕ

variable {R V W : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

local notation "𝔤" => ParametrisedFamilies.gauge R

variable (R V) in
abbrev Hat : ModuleCat.{0} R := (toQuot R ⋙ points R).obj (.of R V)

def hat (f : V →ₗ[R] W) : Hat R V →ₗ[R] Hat R W := ((toQuot R ⋙ points R).map (ModuleCat.ofHom f)).hom

variable (R V) in
def toHat : V →ₗ[R] Hat R V := ((toPoints R).app (.of R V)).hom

theorem hat_toHat (f : V →ₗ[R] W) : toHat R W ∘ₗ f = hat f ∘ₗ toHat R V := congr($((toPoints R).naturality (ModuleCat.ofHom f)).hom)

theorem hat_comp {U : Type} [AddCommGroup U] [Module R U] (f : V →ₗ[R] W) (g : U →ₗ[R] V) : hat (f ∘ₗ g) = hat f ∘ₗ hat g :=
  congr($((toQuot R ⋙ points R).map_comp (ModuleCat.ofHom g) (ModuleCat.ofHom f)).hom)

theorem null_toHat : 𝔤 (toHat R V).ker ⊥ = 0 ∧ 𝔤 ⊤ (toHat R V).range = 0 := null_of_isIso ((toPoints R).app (.of R V)) inferInstance

variable (R V) in
def hatEnd : Module.End R V →+* Module.End R (Hat R V) := .mk' ⟨⟨hat, congr($((toQuot R ⋙ points R).map_id (.of R V)).hom)⟩, hat_comp⟩
  fun f g => congr($((toQuot R ⋙ points R).map_add (f := ModuleCat.ofHom f) (g := ModuleCat.ofHom g)).hom)

theorem isUnit_hat {f : Module.End R V} (k : 𝔤 f.ker ⊥ = 0) (c : 𝔤 ⊤ f.range = 0) : IsUnit (hatEnd R V f) := by
  have := mono_of_null (f := ModuleCat.ofHom f) k
  rw [← QuaternionForms.Gauge.top_bot_quotient, ParametrisedFamilies.gauge_bot] at c
  have := (ObjectProperty.SerreClassLocalization.epi_map_iff (toQuot R) (BigLength.null R) (ModuleCat.ofHom f)).2
    ((objectLength_congr (ModuleCat.cokernelIsoRangeQuotient _ ≪≫ Submodule.topEquiv.toModuleIso.symm)).trans c)
  have := isIso_of_mono_of_epi ((toQuot R).map (ModuleCat.ofHom f))
  exact (Module.End.isUnit_iff _).2 (ConcreteCategory.bijective_of_isIso ((points R).map ((toQuot R).map (ModuleCat.ofHom f))))

theorem null_hat {f : V →ₗ[R] W} (i : Function.Injective f) : 𝔤 (hat f).ker ⊥ = 0 := le_zero_iff.1 <| by
  grw [(𝔤).triangle _ ((toHat R V).range ⊓ (hat f).ker), (𝔤).inf_self, (𝔤).mono_left (le_top (a := (hat f).ker)), null_toHat.2, zero_add, ← Submodule.map_comap_eq,
    ← LinearMap.ker_comp, ← hat_toHat, (𝔤).map_bot, (𝔤).anti_right ((LinearMap.ker_eq_bot.2 i).trans_le bot_le), LinearMap.ker_comp, ← Submodule.comap_bot f, (𝔤).comap_le, null_toHat.1]

theorem map_closure {f : V →ₗ[R] W} {M N} (h : 𝔤 (.map f M) N = 0) : ((𝔤).closure M).map f ≤ (𝔤).closure N := by
  rwa [(𝔤).le_closure_iff, (𝔤).map_left, (𝔤).closure_left, ← (𝔤).map_left]

theorem gauge_ker {f : Module.End R V} {N} (l : .map f N ≤ N) (fin : 𝔤 N ⊥ ≠ ∞) : 𝔤 (N ⊓ f.ker) ⊥ = 𝔤 N (N.map f) :=
  (ENNReal.add_right_inj (ne_top_of_le_ne_top fin ((𝔤).mono_left l))).1 (by rw [(𝔤).map_add_ker, add_comm, (𝔤).add_of_le l bot_le])

variable {P E : Type} [Divisors P] [Ring E] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} (big : X.IsBig H)

local notation "𝐡" => Tests.Space.polar H

variable (Y H) in
def fat (g : Deg H) : AddSubgroup (I → Y.Ring) := .ofSub {b | Y.NearSection₂ H g b} ⟨0, .of_forall fun _ _ => zero_mem _⟩ fun a h b k => sub_eq_add_neg a b ▸ NearSection₂.sub h k

include big in
theorem IsAction.exists_wide {op : _ → E} (h : IsAction (fat Y H) op) (unit : ∀ τ, Y.IsDen H τ → IsUnit (op τ)) : ∃ w, IsAction (fun g : Deg H => Y.wide.sec g) w ∧
    ∀ ⦃a b : Deg H⦄ ⦃s τ β⦄, s ∈ Y.wideSec a → Y.seq τ ∈ Y.wideSec b → τ ∈ fat Y H b → β ∈ fat Y H (a + b) → s * Y.seq τ = Y.seq β → w s * op τ = op β := by
  have den {a b τ} (m : b ∈ fat Y H a) (k : Y.IsDen H τ) := h.mul (b := 0) m k.fat
  have eq {a a' b b'} (m : b ∈ fat Y H a) (n : b' ∈ fat Y H a') (e : Y.seq b = Y.seq b') : op b = op b' := by
    obtain ⟨⟨_, c, l⟩, _, c', l'⟩ := And.intro (Model.exists_convex_ge a) (Model.exists_convex_ge a')
    obtain ⟨τ, k, e⟩ := NearSection₂.exists_eq big (NearSection₂.le m (l.trans le_sup_left)) (NearSection₂.le n (l'.trans le_sup_right)) (Divisors.sup_mem c c') e
    exact (unit τ k).mul_right_cancel (by rw [← den m k, ← den n k, e])
  have key s : (∃ a : Deg H, s ∈ Y.wideSec a) → ∃ e : E, ∀ ⦃b c : Deg H⦄ ⦃τ β⦄, Y.seq τ ∈ Y.wideSec b → τ ∈ fat Y H b → β ∈ fat Y H c →
      s * Y.seq τ = Y.seq β → e * op τ = op β := fun ⟨a, m⟩ => by
    obtain ⟨σ, k, α, f, e⟩ := exists_den big m
    obtain ⟨⟨u, p, inv⟩, v, i⟩ := And.intro (k.exists_inv big) (unit σ k).exists_left_inv
    refine ⟨op α * v, fun b c τ β n t z o => ?_⟩
    obtain ⟨ρ, r, γ, g, x⟩ := exists_den big (zero_add b.1 ▸ mul_mem_wideSec p n)
    replace x : Y.seq (τ * ρ) = Y.seq (σ * γ) := by simp only [map_mul, ← x, ← mul_assoc, inv, one_mul]
    refine (unit ρ r).mul_right_cancel ?_
    rw [mul_assoc, ← den t r, eq (a' := 0 + b) (NearSection₂.den big t r) (k.fat.mul big g) x, h.mul (a := 0) k.fat g, mul_assoc, ← mul_assoc v, i, one_mul, ← h.mul f g, ← den z r]
    exact eq (a := a + b) (f.mul big g) (NearSection₂.den big z r) (by rw [map_mul, map_mul, ← e, ← o, mul_assoc, mul_assoc, ← map_mul, ← x, map_mul])
  choose! w k using key
  have on {a : Deg H} {s τ β} (m : s ∈ Y.wideSec a) (t : Y.IsDen H τ) (b : β ∈ fat Y H a) := k s ⟨a, m⟩ (b := 0) (t.fat.mem big (zero_mem (convex P).Convex)) t.fat b
  refine ⟨w, ⟨by simpa [h.one] using on (a := 0) (Y.wide.one le_rfl) (.one big) (IsDen.one big).fat, fun {a s t} m n => ?_, fun {a b s t} m n => ?_⟩,
    fun a _ s _ _ m => (k s ⟨a, m⟩ ·)⟩
  · obtain ⟨τ, o, e⟩ := exists_dens big (s := ![s, t]) (D := fun _ => a) (Fin.forall_fin_two.2 ⟨m, n⟩)
    obtain ⟨⟨α, p, x⟩, β, q, y⟩ := Fin.forall_fin_two.1 e
    exact (unit τ o).mul_right_cancel (by rw [add_mul, on m o p x, on n o q y, ← h.add p q, on (add_mem m n) o (p.add q) (by rw [map_add, ← x, ← y, add_mul]; rfl)])
  obtain ⟨τ, o, e⟩ := exists_dens big (s := ![t, s * t]) (D := ![b, a + b]) (Fin.forall_fin_two.2 ⟨n, mul_mem_wideSec m n⟩)
  obtain ⟨⟨α, p, x⟩, β, q, y⟩ := Fin.forall_fin_two.1 e
  exact (unit τ o).mul_right_cancel (by
    rw [mul_assoc, on n o p x, on (a := a + b) (mul_mem_wideSec m n) o q y, k s ⟨a, m⟩ (c := a + b) (x ▸ o.mul_mem big n) p q (by rw [← x, ← y, ← mul_assoc]; rfl)])

def AreSections (s : I → Y.Ring) : Prop := ∀ q, ∃ D, s q ∈ Y.all.sec D

structure IsLimit (op : (I → Y.Ring) → Module.End R V) (N : Deg H → Submodule R V) : Prop where
  one : op 1 = 1
  add {s t} : AreSections s → AreSections t → op (s + t) = op s + op t
  mul {s t} : AreSections s → AreSections t → op (s * t) = op s * op t
  keeps {a b : Deg H} {s} : AreSections s → (∀ᶠ q in tripleUltrafilter, s q ∈ Y.all.sec ↑(b - a)) → 𝔤 ((N a).map (op s)) (N b) = 0
  finite (n : ℕ) : 𝔤 (N (n • 𝐡)) ⊥ ≠ ∞
  injective {s} : AreSections s → (∀ q, IsUnit (s q)) → Function.Injective (op s)
  null {c : I → _} (a) : 𝔤 (N a) ⊥ ≠ ∞ → Tendsto (‖UltraPower.mk late <| c ·‖) tripleUltrafilter (𝓝 0) → 𝔤 ((N a).map (op (Y.const <| c ·))) ⊥ = 0

def plus (N : Deg H → Submodule R V) (a : Deg H) : Submodule R V := ⨅ δ > (0 : ℝ), (𝔤).closure (N (a + δ • 𝐡))

theorem closed_plus (N : Deg H → Submodule R V) (a) : (𝔤).Closed (plus N a) := .iInf fun _ => .iInf fun _ => (𝔤).closed_closure _

theorem plus_le (N : Deg H → Submodule R V) (a) {δ : ℝ} (p : 0 < δ) : plus N a ≤ (𝔤).closure (N (a + δ • 𝐡)) := iInf₂_le δ p

theorem areSections {D s} (h : Y.NearSection₂ H D s) : AreSections s := fun q => ⟨_, h.exists.choose_spec q⟩

namespace IsLimit

variable {op : (I → Y.Ring) → Module.End R V} {N : Deg H → Submodule R V} (h : IsLimit op N) {a b : Deg H} {s τ : I → Y.Ring}
include h

theorem action : IsAction (fat Y H) op := ⟨h.one, fun p q => h.add (areSections p) (areSections q), fun p q => h.mul (areSections p) (areSections q)⟩

theorem ne_top (a) : 𝔤 (N a) ⊥ ≠ ∞ := by
  obtain ⟨n, c⟩ := (Tests.Space.eventually_convex (-a)).exists
  obtain ⟨z, m, u⟩ := Y.exists_central c
  refine ne_top_of_le_ne_top (h.finite n) ?_
  grw [← (𝔤).map_eq (h.injective (s := fun _ => z) (fun _ => ⟨_, m⟩) fun _ => u), Submodule.map_bot, (𝔤).triangle _ (N (n • 𝐡)),
    h.keeps (fun _ => ⟨_, m⟩) (.of_forall fun _ => (sub_eq_add_neg (n • 𝐡) a).symm ▸ m), zero_add]

theorem finite_plus (a) : 𝔤 (plus N a) ⊥ ≠ ∞ := ne_top_of_le_ne_top (h.ne_top _) (((𝔤).mono_left (plus_le N a one_pos)).trans_eq ((𝔤).closure_left ..))

include big

theorem le_plus (a) : N a ≤ plus N a := le_iInf₂ fun δ p => (𝔤).le_closure_iff.2 <| by
  simpa [h.one, Module.End.one_eq_id] using h.keeps (s := 1) (a := a) (b := a + δ • 𝐡) (fun _ => ⟨_, Y.all.one le_rfl⟩)
    (.of_forall fun _ => (add_sub_cancel_left a _).symm ▸ Y.all.one (big.smul p).nonneg)

theorem keeps_plus (m : s ∈ fat Y H (b - a)) : (plus N a).map (op s) ≤ plus N b := le_iInf₂ fun δ p =>
  let ⟨ε, k⟩ := Eventually.exists m
  (Submodule.map_mono (plus_le N a (half_pos p))).trans (map_closure (h.keeps (areSections m) ((ε.2.2.eventually_le_const (half_pos p)).mono fun q l =>
    Y.sec_le ((add_le_add le_rfl (smul_le_smul_of_nonneg_right l big.nonneg)).trans_eq (by
      change b.1 - a.1 + _ = b.1 + δ • H.1 - (a.1 + (δ / 2) • H.1); module)) (k q))))

theorem keeps_den (m : Y.NearSection₂ H 0 s) (a) : (plus N a).map (op s) ≤ plus N a := h.keeps_plus big ((sub_self a).symm ▸ m)

theorem exists_unit (k : Y.IsDen H τ) : ∃ u, Y.NearSection₂ H 0 u ∧ Function.Injective (op u) ∧ ∀ a, 𝔤 ((plus N a).map (op u - op τ)) ⊥ = 0 := by
  obtain ⟨δ, m⟩ := Eventually.exists k.fat
  choose z n c l u using fun q => exists_completion (big.smul (δ.2.1 q)).convex (Y.sec_le (zero_add _).le (m q))
  have p q := add_zero (δ.1 q • H.1) ▸ Y.all.mul (n q) (Y.const_mem_sec (c q))
  have f : Y.NearSection₂ H 0 (τ + z * (Y.const <| c ·)) := .of big δ fun q => add_mem (m q) (Y.sec_le (zero_add _).ge (p q))
  refine ⟨_, f, h.injective (areSections f) u, fun a => le_zero_iff.1 ?_⟩
  grw [h.add (t := z * (Y.const <| c ·)) (areSections k.fat) fun q => ⟨_, p q⟩, add_sub_cancel_left, h.mul (fun q => ⟨_, n q⟩) fun q => ⟨_, Y.const_mem_sec _⟩, Module.End.mul_eq_comp, Submodule.map_comp,
    (𝔤).map_bot, (𝔤).anti_right bot_le, plus_le N a one_pos, (𝔤).map_left, (𝔤).closure_left, ← (𝔤).map_left]
  exact (h.null _ (h.ne_top _) (squeeze_zero (fun _ => norm_nonneg _) l (by
    simpa [← seq_apply, isUnit_iff_rank.1 k.unit] using (tendsto_mk₃ (Y.fn <| τ ·)).const_sub 1))).le

theorem onto (k : Y.IsDen H τ) (a) : 𝔤 (plus N a) ((plus N a).map (op τ)) = 0 := le_zero_iff.1 <| by
  obtain ⟨u, f, i, z⟩ := h.exists_unit big k
  grw [(𝔤).triangle _ ((plus N a).map (op u)), ← gauge_ker (h.keeps_den big f a) (h.finite_plus a), LinearMap.ker_eq_bot.2 i, inf_bot_eq, (𝔤).self, zero_add,
    ← sub_add_cancel (op u) (op τ), Submodule.map_add_le, (𝔤).sup_self, (𝔤).anti_right bot_le, z]

theorem keeps_fraction {g : Module.End R V} (k : Y.IsDen H τ) (m : s ∈ fat Y H (b - a)) (e : g * op τ = op s) : (plus N a).map g ≤ plus N b :=
  closed_plus N b (le_zero_iff.1 (by grw [← h.keeps_plus big m, ← e, Module.End.mul_eq_comp, Submodule.map_comp, (𝔤).map_le, h.onto big k]))

theorem exists_wide : ∃ (W : ModuleCat.{0} R) (w : _ → Module.End R W) (k : IsAction (fun g : Deg H => Y.wide.sec g) w) (ι : W →ₗ[R] Hat R V), 𝔤 ι.ker ⊥ = 0 ∧
    (∃ M, Keeps (Y.wide.deg H) k.hom M ∧ ∀ a, 𝔤 ((M a).map ι) ((plus N a).map (toHat R V)) = 0 ∧ (plus N a).map (toHat R V) ≤ (M a).map ι) ∧
    ∀ ⦃a : Deg H⦄ ⦃s τ β g⦄, s ∈ Y.wideSec a → Y.IsDen H τ → β ∈ fat Y H a → s * Y.seq τ = Y.seq β → g * op τ = op β → ι ∘ₗ w s = hat g ∘ₗ ι := by
  obtain ⟨U, eq⟩ : ∃ U, ⨆ a, plus N a = U := ⟨_, rfl⟩
  have le a : plus N a ≤ U := eq ▸ le_iSup ..
  have back a : ((plus N a).comap U.subtype).map U.subtype = plus N a := by simp [le]
  have key s : (∃ a, s ∈ fat Y H a) → ∃ f : Module.End R U, U.subtype ∘ₗ f = op s ∘ₗ U.subtype := fun ⟨a, m⟩ =>
    ⟨(op s).restrict (eq.ge.trans (iSup_le fun b => Submodule.map_le_iff_le_comap.1 ((h.keeps_plus big (b := a + b) (by simpa)).trans (le _)))), rfl⟩
  choose! f e using key
  replace e {a s} (m : s ∈ fat Y H a) := e s ⟨a, m⟩
  have val {a s} (m : s ∈ fat Y H a) v : (f s v).1 = op s v := congr($(e m) v)
  have map {a s} (m : s ∈ fat Y H a) b : (((plus N b).comap U.subtype).map (f s)).map U.subtype = (plus N b).map (op s) := by
    rw [← Submodule.map_comp, e m, Submodule.map_comp, back]
  have onto {τ} (k : Y.IsDen H τ) a : 𝔤 ((plus N a).comap U.subtype) (((plus N a).comap U.subtype).map (f τ)) = 0 := by
    rw [← (𝔤).map_eq U.subtype_injective, back, map (a := 0) k.fat, h.onto big k]
  have unit τ (k : Y.IsDen H τ) : IsUnit (hatEnd R U (f τ)) := by
    obtain ⟨u, -, i, z⟩ := h.exists_unit big k
    refine isUnit_hat (le_zero_iff.1 ?_) ?_
    · grw [← (𝔤).map_eq (f := op u ∘ₗ U.subtype) (i.comp U.subtype_injective), Submodule.map_bot, ← (𝔤).iSup_eq_zero.2 z, ← Submodule.map_iSup, eq]
      exact (𝔤).mono_left (Submodule.map_le_iff_le_comap.2 fun v (o : f τ v = 0) => ⟨v, v.2, by simp [← val (a := 0) k.fat, o]⟩)
    rw [← (𝔤).map_eq U.subtype_injective, Submodule.map_subtype_top]
    exact (congrArg (𝔤 · _) eq).symm.trans ((𝔤).iSup_eq_zero.2 fun a => le_zero_iff.1 (by grw [← back, (𝔤).map_le, ← onto k a, LinearMap.map_le_range]))
  obtain ⟨w, k, on⟩ := IsAction.exists_wide big (op := fun s => hatEnd R U (f s))
    ⟨(congrArg _ (by ext; simp [val (a := 0) (IsDen.one big).fat, h.one])).trans (map_one (hatEnd R U)),
      fun p q => (congrArg _ (by ext; simp [val p, val q, val (add_mem p q), h.action.add p q])).trans (map_add ..),
      fun {a b _ _} p q => (congrArg _ (by ext; simp [val p, val q, val (a := a + b) (NearSection₂.mul big p q), h.action.mul p q])).trans (map_mul ..)⟩ unit
  replace on {a : Deg H} {s τ β} (m : s ∈ Y.wideSec a) (t : Y.IsDen H τ) (b : β ∈ fat Y H a) : _ → w s ∘ₗ hat (f τ) = hat (f β) :=
    on (b := 0) m (t.fat.mem big (zero_mem (convex P).Convex)) t.fat (by simpa)
  have image a : (((plus N a).comap U.subtype).map (toHat R U)).map (hat U.subtype) = (plus N a).map (toHat R V) := by
    rw [← Submodule.map_comp, ← hat_toHat, Submodule.map_comp, back]
  refine ⟨Hat R U, w, k, hat U.subtype, null_hat U.subtype_injective, ⟨fun a => (𝔤).closure (((plus N a).comap U.subtype).map (toHat R U)),
    k.keeps.2 fun a b s m => Submodule.map_le_iff_le_comap.1 (map_closure (le_zero_iff.1 ?_)),
    fun a => ⟨(𝔤).le_closure_iff.1 (map_closure ((𝔤).eq_zero (image a).le)), (image a).ge.trans (Submodule.map_mono ((𝔤).le_closure _))⟩⟩, fun a s τ β g m t b x y => ?_⟩
  · obtain ⟨τ, t, β, n, x⟩ := exists_den big m
    grw [← onto t a, ← (𝔤).map_le (w s ∘ₗ toHat R U), ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_assoc, hat_toHat, ← LinearMap.comp_assoc, on m t n x,
      ← hat_toHat, Submodule.map_comp (f β)]
    exact (𝔤).anti_right (Submodule.map_mono (Submodule.map_le_iff_le_comap.1 ((map n a).trans_le (h.keeps_plus big n))))
  refine (LinearMap.cancel_right (g := hat (f τ)) ((Module.End.isUnit_iff _).1 (unit τ t)).2).1 ?_
  simp only [LinearMap.comp_assoc, on m t b x, ← hat_comp, e b, e (a := 0) t.fat, ← y]; rfl

end IsLimit

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
