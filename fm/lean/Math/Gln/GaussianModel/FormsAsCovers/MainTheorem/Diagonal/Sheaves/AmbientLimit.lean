import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.FiniteRelations

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Seeds PartialClassEmbedding PartialClassEmbedding.Test
open Tests.Limit (Lim)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
local notation "I" => ℕ × ℕ × ℕ

theorem gauge_share (K : Type) {F R V : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] [Ring R] [AddCommGroup V] [Module R V] (G : Gauge R) (ρ : F →+* Module.End R V)
    {Z : Submodule R V} (full : ∀ c, Z ≤ Z.comap (ρ (emb K F c))) (fin : G Z ⊥ ≠ ∞) (s : F) : G (Z ⊓ (ρ s).range) ⊥ ≤ ‖s‖ₑ * G Z ⊥ := by
  let : Module F V := .compHom _ ρ
  have : SMulCommClass F R V := ⟨fun s => (ρ s).map_smul⟩
  obtain ⟨w, e⟩ := OpField.regular s
  have k : _ ≤ G (Z.map (ρ (1 - s * w))) ⊥ := le_gauge_smul G (fun c => Submodule.map_le_iff_le_comap.2 (full c)) (1 - s * w)
  rw [rank_one_sub (by rw [← mul_assoc, e]), rank_mul_quasi e] at k
  refine ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top (a := .ofReal (1 - ‖s‖)) (by simp) fin) ?_
  rw [← add_mul, ← ofReal_norm, ← ENNReal.ofReal_add (sub_nonneg.2 (Laurent.rank_le_one s)) (norm_nonneg s), sub_add_cancel, ENNReal.ofReal_one, one_mul]
  grw [k, LinearMap.range_le_ker_iff.2 (show ρ (1 - s * w) * ρ s = 0 by rw [← map_mul, one_sub_mul, e, sub_self, map_zero]), G.map_add_ker]

theorem exists_dvd_both {F : Type} [OpField F] (a b : F) : ∃ c : F, c ∣ a ∧ c ∣ b ∧ ‖c‖ ≤ ‖a‖ + ‖b‖ := by
  obtain ⟨c, h, l⟩ := exists_principal ((Fᵐᵒᵖ ∙ a) ⊔ Fᵐᵒᵖ ∙ b)
  refine ⟨c, h _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self a)), h _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)),
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (l.trans ((Rk.sup_le_add ..).trans ?_))⟩
  rw [ENNReal.ofReal_add (norm_nonneg a) (norm_nonneg b)]; exact add_le_add (Rk_img a).le (Rk_img b).le

theorem range_le_of_dvd {F R V : Type} [Ring F] [Ring R] [AddCommGroup V] [Module R V] (ρ : F →+* Module.End R V) {a b : F} : a ∣ b → (ρ b).range ≤ (ρ a).range
  | ⟨c, e⟩ => e ▸ map_mul ρ a c ▸ LinearMap.range_comp_le_range ..

variable {P : Type} [Divisors P] {d : ℕ} (X : Model P d) {H : (convex P).Convex}

local notation "𝔽" => X.self.Fn
local notation "𝐡" => Tests.Space.polar H

def wild : UltraPower X.F tripleUltrafilter →+* X.self.flat.Fn := (UltraPower.mk tripleUltrafilter).liftOfSurjective (UltraPower.mk_surjective tripleUltrafilter)
  ⟨mk₃.comp (X.self.embed.toRingHom.compLeft I), fun z e => ((mk₃_eq_iff (a := (X.self.embed <| z ·)) (b := 0)).2
    (by simpa only [Pi.zero_apply, sub_zero, OpHom.rank_map] using tendsto_zero_iff_norm_tendsto_zero.1 ((UltraPower.mk_eq_zero tripleUltrafilter).1 e))).trans (map_zero _)⟩

structure Native where
  (R N : Type)
  [ring : Ring R]
  [algebra : Algebra ℚ R]
  [length : BigLength R]
  [group : AddCommGroup N]
  [module : Module R N]
  y : 𝔽 →+* Module.End R N

attribute [instance] Native.ring Native.algebra Native.length Native.group Native.module

variable {X}

theorem wild_mk (z : I → X.F) : wild X (.mk tripleUltrafilter z) = mk₃ (X.self.embed <| z ·) := RingHom.liftOfRightInverse_comp_apply ..

theorem wild_raise (s : 𝔽) : wild X (raise s) = termwise X s := by
  obtain ⟨z, rfl⟩ := mk₂_surjective s
  rw [raise_mk, wild_mk]; change _ = UltraPower.map late (UltraPower.map late _) (.mk late fun n => .mk late fun i => z (n, i))
  simp only [UltraPower.map_mk, Function.comp_def]; rfl

namespace Native
variable (A : Native X)

abbrev Sub := Submodule A.R A.N

def Full (Z : A.Sub) : Prop := ∀ c : X.self.C, Z ≤ Z.comap (A.y (emb _ _ c))

variable (H) in
theorem action : IsAction (fun g : Deg H => X.self.all.sec g) (A.y.comp X.self.fn) := .of _

structure Lattice (Z : Deg H → A.Sub) : Prop where
  maps ⦃a b : Deg H⦄ : ∀ s ∈ X.self.all.sec ↑(b - a), Z a ≤ (Z b).comap (A.y (X.self.fn s))
  finite (a) : 𝔤 (Z a) ⊥ ≠ ∞

variable {A} in
theorem Lattice.full {Z : Deg H → _} (h : A.Lattice Z) (a) : A.Full (Z a) := (UltraPower.mk_surjective late).forall.2 fun c =>
  Model.Over.fn_const (Y := X.self) c ▸ h.maps _ (Model.Over.const_mem_sub c a)

variable {A} in
theorem Lattice.keeps {Z} (h : A.Lattice Z) : Keeps (X.self.all.deg H) (A.action H).hom Z := (IsAction.keeps _).2 h.maps

variable [NeZero d]

structure Tends {R N : Type} [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup N] [Module R N] (w : X.self.flat.Fn →+* Module.End R N) (lim : A.Sub → Submodule R N) : Prop where
  sup (Z Z') : lim (Z ⊔ Z') = lim Z ⊔ lim Z'
  bot : lim ⊥ = ⊥
  map (s Z) : (lim Z).map (w (mk₃ fun _ => s)) = lim (Z.map (A.y s))
  maps {s : I → 𝔽} {Z Z'} : (∀ q, Z ≤ .comap (A.y (s q)) Z') → lim Z ≤ (lim Z').comap (w (mk₃ s))
  gauge (Z Z') : 𝔤 (lim Z) (lim Z') ≤ 𝔤 Z Z'
  has {H : (convex P).Convex} {T : Test (X.self.all.axes H)} {b Z η a} : T.IsPlain → A.Lattice Z → (∀ D, 𝔤 (Z D) ⊥ ≤ 𝔤 (lim (Z D)) ⊥) →
    T.Has (A.action H).hom (next d (next d b)) Z η a →
    T.Has ((IsAction.of w).res (X.self.constantSectionMap H)).hom b (lim <| Z ·) (next d b * (next d (next d b) * η)) a

structure Limit where
  (R N : Type)
  [ring : Ring R]
  [algebra : Algebra ℚ R]
  [length : BigLength R]
  [group : AddCommGroup N]
  [module : Module R N]
  w : X.self.flat.Fn →+* Module.End R N
  lim : A.Sub → Submodule R N
  tends : A.Tends w lim

attribute [instance] Limit.ring Limit.algebra Limit.length Limit.group Limit.module

namespace Limit
variable {A} (L : A.Limit) {Z Z' : A.Sub}

abbrev host : MatrixSequenceModule X := ⟨L.R, L.N, L.w.comp (wild X)⟩

def Keeps (Γ : A.Sub) : Prop := ∀ Z ≤ Γ, 𝔤 Z ⊥ ≤ 𝔤 (L.lim Z) ⊥

def Lifts (π : Module.End A.R A.N) : Prop := ∃ f : Module.End L.R L.N, (∀ s, Commute f (L.w s)) ∧ ∀ Z, (L.lim Z).map f = L.lim (Z.map π)

theorem sup (Z Z') : L.lim (Z ⊔ Z') = L.lim Z ⊔ L.lim Z' := L.tends.sup Z Z'
theorem bot : L.lim ⊥ = ⊥ := L.tends.bot
theorem map (s Z) : (L.lim Z).map (L.w (mk₃ fun _ => s)) = L.lim (Z.map (A.y s)) := L.tends.map s Z
theorem maps {s : I → 𝔽} : (∀ q, Z ≤ .comap (A.y (s q)) Z') → L.lim Z ≤ (L.lim Z').comap (L.w (mk₃ s)) := L.tends.maps
theorem gauge (Z Z') : 𝔤 (L.lim Z) (L.lim Z') ≤ 𝔤 Z Z' := L.tends.gauge Z Z'

@[gcongr] theorem mono (l : Z ≤ Z') : L.lim Z ≤ L.lim Z' := Monotone.of_map_sup L.sup l

theorem y_raise (s) : L.host.y (raise s) = L.w (termwise X s) := congrArg L.w (wild_raise s)

theorem gauge_bot (Z) : 𝔤 (L.lim Z) ⊥ ≤ 𝔤 Z ⊥ := L.bot ▸ L.gauge Z ⊥

theorem full (h : A.Full Z) : L.host.Full (L.lim Z) := (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun c => by
  rw [show emb _ _ (UltraPower.mk tripleUltrafilter c) = UltraPower.mk tripleUltrafilter (emb X.k X.F ∘ c) from UltraPower.map_mk .., RingHom.comp_apply, wild_mk]
  exact L.maps fun q => by
    convert h (.diag late (.diag late (c q))) using 3
    exact ((UltraPower.map_mk _ _).trans (congrArg (UltraPower.mk late) (funext fun _ => UltraPower.map_mk _ _))).symm

theorem null {s : I → 𝔽} (h : ∀ᶠ q in tripleUltrafilter, 𝔤 (Z.map (A.y (s q))) Z' = 0) : 𝔤 ((L.lim Z).map (L.w (mk₃ s))) (L.lim Z') = 0 := by
  classical
  have k := L.maps (s := fun q => if 𝔤 (Z.map (A.y (s q))) Z' = 0 then s q else 0) (Z := Z) (Z' := (𝔤).closure Z') fun q => by
    split; exacts [Submodule.map_le_iff_le_comap.1 ((Gauge.le_closure_iff _).2 ‹_›), by simp]
  rw [(mk₃_eq_iff (b := s)).2 (tendsto_const_nhds.congr' (h.mono fun q e => by simp only [e, ite_true, sub_self, norm_zero])), ← Submodule.map_le_iff_le_comap] at k
  grw [← le_zero_iff, k, L.gauge, Gauge.closure_self]

theorem isLimit {Z : Deg H → _} (k : A.Lattice Z) : IsLimit (L.w ∘ X.self.seq) (L.lim <| Z ·) := by
  refine ⟨map_one (L.w.comp X.self.seq), fun _ _ => map_add (L.w.comp X.self.seq) _ _, fun _ _ => map_mul (L.w.comp X.self.seq) _ _, fun {_ _ s} _ h => ?_,
    fun _ => ne_top_of_le_ne_top (k.finite _) (L.gauge_bot _), fun _ u => ((Module.End.isUnit_iff _).1 ((Pi.isUnit_iff.2 u).map (L.w.comp X.self.seq))).1, fun {c} _ _ t => ?_⟩
  · exact L.null (s := (X.self.fn <| s ·)) (h.mono fun _ m => Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 (k.maps _ m)))
  have e : X.self.seq (X.self.const <| c ·) = 0 := norm_eq_zero.1 (tendsto_nhds_unique (tendsto_mk₃ fun q => X.self.fn (X.self.const (c q)))
    (by simpa only [Model.Over.fn_const, OpHom.rank_map] using t))
  rw [Function.comp_apply, e, map_zero, Submodule.map_zero, Gauge.self]

end Limit

end Native

end FormsAsCovers.Summit.Diagonal
