import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.FubiniData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.LimitValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.InteriorLengths

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Fine

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Submodule Filter Summit.Robustness Summit.Robustness.Bridge Summit.Robustness.Middle
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (emb Consts)
open QuaternionForms (Gauge moveHom)
open Halves (aside)
open scoped ENNReal NNReal Grand.Volume

section
variable {I ι κ : Type} {R V Ψ : I → Type} (K : I → Type) [∀ q, Ring (R q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (R q) (V q)] [∀ q, OpField (Ψ q)] [∀ q, OpField (K q)]
  [∀ q, Consts (K q) (Ψ q)] (T : Bridge.Limit R) (ρ : ∀ q, Ψ q →+* Module.End (R q) (V q)) (𝒪 : ∀ q, Set (Ψ q))

abbrev beside (q) (ψ : Ψ q) := onColumns ι (ρ q) (moveHom aside ψ)

abbrev spread (U : ∀ q, Submodule (R q) (ι → V q)) (q) := ⨆ ψ ∈ 𝒪 q, (U q).map (beside ρ q ψ)

structure IsStable (U : ∀ q, Submodule (R q) (ι → V q)) : Prop where
  full (q a) : U q ≤ (U q).comap (beside ρ q (emb (K q) _ a))
  near : T.len (spread ρ 𝒪 U) U = 0

variable {K T ρ 𝒪} {U U' : ∀ q, Submodule (R q) (ι → V q)}

theorem len_trans (A B C : ∀ q, Submodule (R q) (V q)) : T.len A C ≤ T.len A B + T.len B C := (ultralimit_mono₂ fun _ => Gauge.triangle ..).trans ultralimit_add₂.le

theorem len_le {A A' B B' : ∀ q, Submodule (R q) (V q)} (a : ∀ q, A q ≤ A' q) (b : ∀ q, B' q ≤ B q) : T.len A B ≤ T.len A' B' := ultralimit_mono₂ fun q => Gauge.mono _ (a q) (b q)

theorem gauge_inner {S W : Type} [Ring S] [AddCommGroup W] [Module S W] (G : Gauge S) (f : Module.End S W) {A B U Z Z' : Submodule S W} (l : Z ≤ Z'.comap f) (k : G U A = 0) :
    G A (A ⊓ Z'.comap f ⊔ U) ≤ G (A.map f) (Z' ⊔ B.map f) + G B (Z ⊔ U) := calc
  _ ≤ G (A ⊓ A) (A ⊓ (Z'.comap f ⊔ A ⊓ U)) := G.mono (le_inf le_rfl le_rfl) ((inf_sup_assoc_of_le _ inf_le_left).ge.trans (sup_le_sup_left inf_le_right _))
  _ ≤ G A (Z'.comap f ⊔ U) := by
    grw [G.inf_inf, G.eq_zero le_rfl, zero_add, G.triangle A (Z'.comap f ⊔ U ⊓ U), G.sup_sup, G.inf_inf, k]; simp [G.eq_zero]
  _ ≤ _ := (G.triangle _ (Z'.comap f ⊔ B) _).trans (add_le_add ((G.anti_right fun x m => by
      obtain ⟨z, i, _, ⟨y, j, rfl⟩, e⟩ := Submodule.mem_sup.1 m
      exact Submodule.mem_sup.2 ⟨x - y, by simpa [← e], y, j, sub_add_cancel ..⟩).trans (G.map_left ..).ge)
    ((G.anti_right (sup_le le_sup_left (sup_le_sup_right l _))).trans ((G.sup_sup ..).trans (by rw [G.eq_zero le_rfl, zero_add]))))

namespace IsStable

theorem sup (h : IsStable K T ρ 𝒪 U) (k : IsStable K T ρ 𝒪 U') : IsStable K T ρ 𝒪 (U ⊔ U') :=
  ⟨fun q a => sup_le ((h.1 q a).trans (comap_mono le_sup_left)) ((k.1 q a).trans (comap_mono le_sup_right)), null_le h.2 k.2 fun q =>
    (Gauge.mono_left _ (by simp [spread, Submodule.map_sup, iSup_sup_eq])).trans (Gauge.sup_sup ..)⟩

theorem biSup {s : Set κ} {U : κ → ∀ q, Submodule (R q) (ι → V q)} (fin : s.Finite) (h : ∀ x, IsStable K T ρ 𝒪 (U x)) : IsStable K T ρ 𝒪 fun q => ⨆ x ∈ s, U x q := by
  induction s, fin using Set.Finite.induction_on with
  | empty => exact ⟨by simp, T.len_of_le (by simp [spread])⟩
  | insert _ _ ih => simpa only [iSup_insert] using! (h _).sup ih

variable {g : ∀ q, (ι → V q) →ₗ[R q] κ → V q} (h : IsStable K T ρ 𝒪 U) (comm : ∀ q ψ ξ, g q (beside ρ q ψ ξ) = beside ρ q ψ (g q ξ))
include h comm

theorem map : IsStable K T ρ 𝒪 fun q => (U q).map (g q) := by
  refine ⟨fun q a => map_le_iff_le_comap.2 fun ξ m => ⟨_, h.1 q a m, comm ..⟩, bot_unique ((ultralimit_mono₂ fun q =>
    (Gauge.mono_left _ (iSup₂_le fun ψ i => ?_)).trans (Gauge.map_le _ (g q) ..)).trans h.2.le)⟩
  rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩; exact ⟨_, mem_iSup_of_mem ψ (mem_iSup_of_mem i ⟨ξ, m, rfl⟩), comm ..⟩

theorem inf_comap {W} (k : IsStable K T ρ 𝒪 W) : IsStable K T ρ 𝒪 fun q => U q ⊓ Submodule.comap (g q) (W q) := by
  refine ⟨fun q a ξ m => ⟨h.1 q a m.1, Set.mem_of_eq_of_mem (s := (W q : Set (κ → V q))) (comm ..) (k.1 q a m.2)⟩, null_le h.2 k.2 fun q =>
    (Gauge.mono_left _ (iSup₂_le fun ψ i => ?_)).trans ((Gauge.inf_inf ..).trans (add_le_add le_rfl (Gauge.comap_le ..)))⟩
  rintro _ ⟨ξ, m, rfl⟩; exact ⟨mem_iSup_of_mem ψ (mem_iSup_of_mem i ⟨ξ, m.1, rfl⟩), Submodule.mem_comap.2 (mem_iSup_of_mem ψ (mem_iSup_of_mem i ⟨_, m.2, (comm ..).symm⟩))⟩

end IsStable
end

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P ι : Type} [Fintype ι] [Divisors P] {d N : ℕ}
  {X : Summit.Model P d} [Consts (Legs c) X.self.Fn] {far : Bool} {E : Scene c X N far} {T : ℚ} {m : ℝ≥0} (D : Input E T m) {Ψ K : E.I × ℕ → Type} [∀ q, OpField (Ψ q)] [∀ q, OpField (K q)]
  [∀ q, Consts (K q) (Ψ q)] (ρ : ∀ q, Ψ q →+* Module.End (E.R q) (D.V q)) (𝒲 : ∀ q, AddSubmonoid (Ψ q))

abbrev inner (j b) (α τ : ℚ) := D.lim (D.row τ) b ⊓ (D.lim (D.Z j (τ + α)) b).comap ((D.ambient b).act (c.Θ α))

abbrev slack (ϑ : ℕ → P → ℝ) (j b) (α τ : ℚ) (D₀ : P → ℝ) := E.T.len (D.turned ϑ α τ b) fun q => D.Z j (τ + α) b q ⊔ D.Γ b ((α : ℝ) • ϑ (E.clock.term q.1) + D₀) q

set_option maxHeartbeats 800000 in
theorem inner_le {ϑ j b D₀} {U : ∀ q, Submodule (E.R q) (D.V q)} {α τ : ℚ} (h : E.HasUnits ϑ) (pos : 0 ≤ α) (low : ∀ q, D.Γ b D₀ q ≤ D.row τ b q) (le : ∀ q, U q ≤ D.row τ b q) :
    E.T.G (D.lim (D.row τ) b) (inner D j b α τ ⊔ (D.lattices b).action.sub U) ≤
      slack D ϑ j b α τ D₀ + E.T.len (D.Γ b D₀) fun q => D.Z j τ b q ⊔ U q := by
  let z : Bridge.Terms E.f := ⟨(fun i => E.f (c.M.x (α • c.γ i)), c.Θ α), (UltraPower.map_mk ..).symm.trans (congrArg (UltraPower.map Variety.late E.f)
    (congrArg (UltraPower.mk Variety.late) (funext fun i => congrArg (fun y : Unit → ℚ => c.M.x (y () • c.γ i)) (Blur.True.approx_rat (fun _ => α) i).symm)))⟩
  have is {V : ∀ q, Submodule (E.R q) (D.V q)} (l : ∀ q, V q ≤ D.row τ b q) := (D.is_lim b τ l).map (S' := (D.lattices b).shadow (τ + α))
    (g := fun q => onValues E.S E.R D.V q (Bridge.Terms.seq E.f z (E.clock.term q.1))) (φ := (D.ambient b).act (Bridge.Terms.lim E.f z))
    ⟨bot_unique (ultralimit_le (h.le.mono fun q l => ((E.T.ℓ q).eq_zero (Submodule.map_le_iff_le_comap.2 fun ξ i => by
      have := (D.lattices b).maps (D := (α : ℝ) • E.Q (E.clock.idx q.1))
        (Exists.imp (fun _ => .imp_left (X.self.sec_le (smul_le_smul_of_nonneg_left l (Rat.cast_nonneg.2 pos)) ·)) (h.mem _ α)) ξ i
      rwa [← add_smul, ← Rat.cast_add, add_comm] at this)).le)),
      fun ξ _ => congr($((D.lattices b).ambient_act E.free.holds z) _).trans ((D.lattices b).action.hom_far _ ξ)⟩
  have rel t := D.is_lim b t (D.le t b · |>.1 j)
  have first := ((is fun _ => le_rfl).len ((rel _).sup (is low))).trans_le (len_le (A' := D.turned ϑ α τ b)
    (B' := fun q => D.Z j (τ + α) b q ⊔ D.Γ b ((α : ℝ) • ϑ (E.clock.term q.1) + D₀) q) (fun q => map_le_iff_le_comap.2 ((D.lattices b).maps (h.mem _ α))) fun q => sup_le_sup_left (by
      refine fun ξ i => ⟨_, by simpa using (D.lattices b).maps (h.mem (E.clock.term q.1) (-α)) ξ i, ?_⟩
      change (onValues E.S E.R D.V q (E.f _) * onValues E.S E.R D.V q (E.f _)) ξ = ξ
      rw [← map_mul, ← map_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, map_one, map_one]; rfl) _)
  exact (gauge_inner E.T.G ((D.ambient b).act (c.Θ α)) ((D.thick j b).thick.top (a := τ) (b := τ + α) (by rw [add_sub_cancel_left]; exact c.Θ_mem pos))
    (((D.is_lim b τ le).len (D.is_lim b τ fun _ => le_rfl)).trans (E.T.len_of_le le))).trans (add_le_add first ((D.is_lim b τ low).len ((rel τ).sup (D.is_lim b τ le))).le)

variable (K) in
structure IsThin (a b : E.β) (j : Bool) (α τ : ℚ) (r s : ℝ≥0) : Prop where
  comm (q ψ x) : Commute (onValues E.S E.R D.V q x) (ρ q (moveHom aside ψ))
  both (q x y) : ∀ ψ ∈ 𝒲 q, emb (K q) _ x * ψ * emb (K q) _ y ∈ 𝒲 q
  into (t) : E.T.len (fun q => ⨆ ψ ∈ 𝒲 q, (D.row t a q).map (ρ q (moveHom aside ψ))) (D.row t b) = 0
  whole (x : E.β) : (D.ambient x).IsThick E.T.G c.Y {0} m fun t => D.lim (D.row t) x
  small (ψ : ∀ q, 𝒲 q) (δ : ℝ≥0) : (∀ᶠ q in E.T.𝒰, 1 - δ ≤ ‖(ψ q).1‖) → ∃ U : ℚ → ∀ q, Submodule (E.R q) (D.V q),
    (∀ t q, U t q ≤ (D.row t a q).map (ρ q (moveHom aside (ψ q).1)) ∧ U t q ≤ D.row t b q) ∧ (D.ambient b).IsThick E.T.G c.Y {0} m (fun t => (D.lattices b).action.sub (U t)) ∧
      E.T.G (D.lim (D.row τ) b) (inner D j b α τ ⊔ (D.lattices b).action.sub (U τ)) ≤ r + δ * s

set_option maxHeartbeats 800000 in
theorem isThin_of {a b j ϑ D₀} {α τ : ℚ} {r x s : ℝ≥0} (comm : ∀ q ψ x, Commute (onValues E.S E.R D.V q x) (ρ q (moveHom aside ψ)))
    (both : ∀ q x y, ∀ ψ ∈ 𝒲 q, emb (K q) _ x * ψ * emb (K q) _ y ∈ 𝒲 q) (thick : ∀ a b (ψ : ∀ q, Ψ q), (∀ t q, (D.row t a q).map (ρ q (moveHom aside (ψ q))) ≤ D.row t b q) →
      (D.ambient b).IsThick E.T.G c.Y {0} m fun t => (D.lattices b).action.sub fun q => (D.row t a q).map (ρ q (moveHom aside (ψ q))))
    (units : E.HasUnits ϑ) (pos : 0 ≤ α) (low : ∀ q, D.Γ b D₀ q ≤ D.row τ b q) (flat : slack D ϑ j b α τ D₀ ≤ x)
    (good : ∀ᶠ q in E.T.𝒰, ∀ ψ ∈ 𝒲 q, (∀ t, (D.row t a q).map (ρ q (moveHom aside ψ)) ≤ D.row t b q) ∧
      ∀ δ : ℝ≥0, 1 - δ ≤ ‖ψ‖ → E.T.ℓ q (D.Γ b D₀ q) (D.Z j τ b q ⊔ (D.row τ a q).map (ρ q (moveHom aside ψ))) ≤ r + δ * s) : IsThin D K ρ 𝒲 a b j α τ (x + r) s := by
  refine ⟨comm, both, fun t => bot_unique (ultralimit_le (good.mono fun q l => (Gauge.eq_zero _ (iSup₂_le fun _ m => (l _ m).1 t)).le)), fun b => ?_, fun ψ δ large => ?_⟩
  · have key := thick b b 1
    simp only [Pi.one_apply, map_one, Module.End.one_eq_id, Submodule.map_id] at key
    exact key fun _ _ => le_rfl
  have all q : ∃ φ, (∀ t, (D.row t a q).map (ρ q (moveHom aside φ)) ≤ (D.row t a q).map (ρ q (moveHom aside (ψ q).1)) ∧ (D.row t a q).map (ρ q (moveHom aside φ)) ≤ D.row t b q) ∧
      ((∀ t, (D.row t a q).map (ρ q (moveHom aside (ψ q).1)) ≤ D.row t b q) → φ = (ψ q).1) := (Classical.em _).elim (fun l => ⟨_, fun t => ⟨le_rfl, l t⟩, fun _ => rfl⟩)
    fun (no : ¬∀ t, (D.row t a q).map (ρ q (moveHom aside (ψ q).1)) ≤ D.row t b q) => ⟨0, by simp only [map_zero, Submodule.map_zero, bot_le, and_self, implies_true], (no · |>.elim)⟩
  choose φ le same using all
  exact ⟨_, fun t q => le q t, thick a b φ fun t q => (le q t).2, (inner_le D units pos low (le · τ |>.2)).trans ((add_le_add flat (ultralimit_le ((good.and large).mono fun q k => by
    dsimp only; rw [same q (k.1 _ (ψ q).2).1]; exact (k.1 _ (ψ q).2).2 δ k.2))).trans (add_assoc (x : ℝ≥0∞) r (δ * s)).ge)⟩

theorem len_prod {ω b} {t : ℚ} (t0 : 0 ≤ t) {U : ∀ q, Submodule (E.R q) (ι → D.V q)} (based : IsBased E.k E.S E.T E.𝓔 (placed .univ) U)
    (le : ∀ q, U q ≤ Submodule.pi .univ fun _ => D.row ω b q) : E.T.len U (fun _ => ⊥) ≠ ∞ ∧
    E.T.len (E.clock.fst.row E.Q (lattice (S := (E.F · |>.whole)) (E.F · |>.gens) (D.times · |>.pi ι) .univ U) t) (fun _ => ⊥) =
      .ofReal (t ^ (2 * frank n - 2)) * E.T.len U fun _ => ⊥ := by
  have fin : E.T.len U (fun _ => ⊥) ≠ ∞ := ne_top_of_le_ne_top ((ultralimit_sum ..).trans_ne (ENNReal.sum_ne_top.2 fun _ _ => (D.lattices b).finite ω))
    (ultralimit_mono₂ fun q => ((E.T.ℓ q).mono (le _) (pi_univ_bot.trans_le bot_le)).trans ((E.T.ℓ q).pi ..).le)
  have k := based.isSteady E.F E.slopes fin (fun i => ne_top_of_le_ne_top ((ultralimit_sum ..).trans_ne (ENNReal.sum_ne_top.2 fun _ _ => D.each ω b i))
    (ultralimit_mono₂ fun n => ((E.T.ℓ (i, n)).mono (le _) (pi_univ_bot.trans_le bot_le)).trans ((E.T.ℓ (i, n)).pi ..).le)) (D.times · |>.pi ι)
    (fun q ψ => ⟨⟨⟨fun (a : ι → _ →+ D.V q) i => a i ψ, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩) fun _ _ _ => rfl
  have L := (k.spans E.nested E.free.convex E.free.volumes E.free.holds.nonneg E.free.relative.lattices.runs).lattices
  exact ⟨fin, (((k.volumes E.nested E.free.convex E.free.volumes).lattices (ENNReal.mul_ne_top (by simp) k.finite) E.free.holds.nonneg L.runs L.maps).2 t).trans
    (by simp [t0, mul_comm])⟩

omit [Fintype ι] in
theorem product_eq (U : ∀ q, Submodule (E.R q) (ι → D.V q)) (t : ℚ) (q) : E.clock.fst.row E.Q (lattice (S := (E.F · |>.whole)) (E.F · |>.gens) (D.times · |>.pi ι) .univ U) t q =
    product (E.S q.1) (E.F q.1).gens ((D.times q).pi ι).mul (U q) ((t : ℝ) • E.Q (E.clock.idx q.1)) := by
  simp only [product, ← (E.F q.1).eq]; rfl

variable {D} in
theorem top_mono (S : D.Sheet) (M q) {g g'} (l : (E.ρ q).deg g ≤ (E.ρ q).deg g') : ((S.carrier q).top (E.ω q) M).row g ≤ ((S.carrier q).top (E.ω q) M).row g' :=
  iSup₂_mono fun _ _ => Submodule.map_mono (iSup_mono fun _ => Times.prod_mono _ (by simpa only [map_sub, sub_le_sub_iff_right]))

variable {D} in
theorem bot_mono (S : D.Sheet) (q g) {A C C' : Set (Row (Bridge.Terms E.f) S.k ι)} (l : C ⊆ C') :
    ((S.carrier q).bot (E.ω q) ⟨0, A, C⟩).row g ≤ ((S.carrier q).bot (E.ω q) ⟨0, A, C'⟩).row g := sup_le_sup_right (biSup_mono l) _

variable {D ρ 𝒲} {a : E.β} {b : E.window} {j : Bool} {τ α : ℚ} {r s κ δ₂ : ℝ≥0} {S : D.Sheet} {M : Formal (Bridge.Terms E.f) S.k} (thin : IsThin D K ρ 𝒲 a b j α τ r s)
include thin

omit thin in
theorem mat_beside (comm : ∀ q ψ x, Commute (onValues E.S E.R D.V q x) (ρ q (moveHom aside ψ))) {J : Type} (q) (x : J → ι → _) (ψ ξ) :
    letI g := Bridge.mat fun o i => onValues E.S E.R D.V q (x o i); g (beside ρ q ψ ξ) = beside ρ q ψ (g ξ) := funext fun o => by
  change _ = ρ q _ (Bridge.mat _ ξ o)
  rw [Bridge.mat_apply, Bridge.mat_apply, map_sum]; exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (comm q ψ _).eq (ξ i)

omit thin in
set_option maxHeartbeats 1200000 in
theorem isStable_sheet {𝒪 b} (built : S.IsBuilt) (comm : ∀ q ψ x, Commute (onValues E.S E.R D.V q x) (ρ q (moveHom aside ψ))) (base : ∀ t (J : Type) [Fintype J],
    letI good (U : ∀ q, Submodule (E.R q) (D.V q)) := IsStable K E.T ρ 𝒪 fun q => .pi .univ fun _ : J => U q; good (D.row t b) ∧ (∀ q, D.Rel t b q ≤ ⊥) ∧ ∀ j, good (D.Z j t b))
    (J : Type) [Fintype J] : (∀ i, IsStable K E.T ρ 𝒪 (S.U b i)) ∧ IsStable K E.T ρ 𝒪 (fun q => .pi .univ fun _ : J => D.row S.ω b q) ∧
      IsStable K E.T ρ 𝒪 fun q => .pi .univ fun _ : J => S.nil b q := by
  have key {J U} (k : Formed E.S {U | ∃ t, U = D.row t ∨ U = D.Rel t ∨ ∃ j, U = D.Z j t} J U) : IsStable K E.T ρ 𝒪 (U b) := by
    induction k with
    | pi J m =>
      obtain ⟨t, rfl | rfl | ⟨j, rfl⟩⟩ := m
      exacts [(base t J).1, by simp only [fun q => bot_unique ((base t J).2.1 q), pi_univ_bot]; exact ⟨by simp, E.T.len_of_le (by simp [spread])⟩, (base t J).2.2 j]
    | sup _ _ x y => exact x.sup y
    | inf _ _ x y => exact x.inf_comap (g := fun _ => .id) (fun _ _ _ => rfl) y
    | map _ _ x => exact x.map fun q => mat_beside comm q _
    | inf_comap _ _ _ x y => exact x.inf_comap (fun q => mat_beside comm q _) y
  refine ⟨fun i => by obtain ⟨B⟩ := built; exact key (B.made i), (base _ J).1, ?_⟩
  convert ((base S.ω J).2.2 true).inf_comap (g := fun _ => .id) (fun _ _ _ => rfl) ((base S.ω J).2.2 false) using 2
  ext; simp [S.nil_eq, forall_and]

set_option maxHeartbeats 800000 in
theorem IsThin.rest (built : S.IsBuilt) (good : E.terms.Good M.gen) (src : ∀ x ∈ M.gen, x.src = none ∧ x.deg = 0) (rests : S.LengthBoundedModThick M j α τ κ δ₂) (ψ : ∀ q, 𝒲 q)
    {δ : ℝ≥0} (large : ∀ᶠ q in E.T.𝒰, 1 - δ ≤ ‖(ψ q).1‖) :
    E.T.len (S.upper M b) (S.lower M b) ≤ κ * (r + δ * s + δ₂) + E.T.len (fun q => (S.upper M a q).map (beside ρ q (ψ q))) (S.lower M b) := by
  classical
  obtain ⟨V, inside, thick, small⟩ := thin.small ψ δ large
  let U t x q := if x = b.1 then V t q else D.row t x q
  have le t x q : U t x q ≤ D.row t x q := by unfold U; split_ifs with e; exacts [e ▸ (inside t q).2, le_rfl]
  have key := (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)).trans (rests U (le _) fun x => by
    obtain rfl | ne := eq_or_ne x b.1
    exacts [by simpa only [Input.lim, U, ite_true] using thick, by simpa only [Input.lim, U, ne, ite_false] using thin.whole x])
  rw [Fintype.sum_eq_single b fun x ne => Gauge.eq_zero _ (le_sup_of_le_right (by simp only [Input.lim, U, Subtype.coe_ne_coe.2 ne, ite_false, le_rfl])),
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal] at key
  refine (len_trans ..).trans (add_le_add (key.trans ?_) ((len_trans _ (fun q => S.lower M b q ⊔ (S.upper M a q).map (beside ρ q (ψ q))) _).trans
    ((add_le_add (b := 0) ?_ (ultralimit_mono₂ fun q => by simpa using (E.T.ℓ q).sup_sup (S.lower M b q) _ (S.lower M b q) (S.lower M b q))).trans (zero_add _).le)))
  · gcongr
    simpa only [Input.lim, U, ite_true] using! small
  have top : E.T.len (fun q => Submodule.pi .univ fun _ => D.row S.ω a q) (S.U a none) = 0 := by
    obtain @⟨_, _, _, _, _, _, _, _, slow, size, B⟩ := built
    exact (Shadow.IsUltralimitOf.len (Input.Built.tend_pi (slow := slow) (s := size) (U := D.row _) fun _ => le_rfl) (B.tend_src none)).symm.trans (Gauge.eq_zero _ (Submodule.map_mono le_top))
  have := good.1.fintype
  refine (ultralimit_mono₂ fun q => (Gauge.sup_sup ..).trans ?_).trans ((ultralimit_sum ..).trans (Finset.sum_eq_zero (s := .univ) fun (x : M.gen) _ => null_le top
    (((D.lattices a).mat_terms E.free.holds (odd.trans even) (good.2 x x.2).2).1 S.ω) fun _ => le_rfl)).le
  rw [Gauge.eq_zero _ le_rfl, zero_add, Input.Sheet.on, iSup_subtype']
  refine (Gauge.iSup_le_sum ..).trans (Finset.sum_le_sum fun x _ => ?_)
  have sub : _ ≤ S.upper M a q := le_iSup₂_of_le x.1 x.2 le_rfl
  rw [(src x x.2).1] at sub
  rw [(src x x.2).2, zero_add]
  have comm := mat_beside thin.comm q (fun o i => QuaternionForms.move (odd.trans even) (Bridge.Terms.seq E.f (x.1.q o i) (E.clock.term q.1))) (ψ q)
  change _ ≤ _ + E.T.ℓ q (Submodule.map (Bridge.mat fun o i => onValues E.S E.R D.V q (QuaternionForms.move _ (Bridge.Terms.seq E.f (x.1.q o i) (E.clock.term q.1)))) _) _
  generalize Bridge.mat (fun o i => onValues E.S E.R D.V q (QuaternionForms.move (odd.trans even) (Bridge.Terms.seq E.f (x.1.q o i) (E.clock.term q.1)))) = g at sub comm
  refine (Gauge.mono _ (inf_le_left.trans ?_) (Submodule.map_mono sub)).trans ((Gauge.map_le ..).trans ((Gauge.inf_inf ..).trans (add_le_add_left (Gauge.map_le ..) _)))
  rintro _ ⟨ξ, m, rfl⟩
  choose v mem eq using fun i => (inside S.ω q).1 (show ξ i ∈ _ by simpa only [U, ite_true] using! m i trivial)
  exact ⟨g v, and_self_iff.2 ⟨v, fun i _ => mem i, rfl⟩, (comm v).symm.trans (congrArg g (funext eq))⟩

omit thin in
set_option maxHeartbeats 1600000 in
theorem eventually_shape {B : Formal c.R S.k} {R u} (built : S.IsBuilt) (fits : B.Fits (sections _) u) (core : B.IsCore R)
    (prod : S.IsProduct (E.terms.lift ⟨0, B.gen, R⟩)) (rests : S.LengthBoundedModThick (E.terms.lift ⟨0, B.gen, R⟩) j α τ κ δ₂) {t₀ t : ℚ} (t0 : 0 < t₀) (le : t₀ ≤ t) {x : ℝ}
    (lt : κ * (((t : ℝ) ^ (2 * frank n - 2) - (t₀ : ℝ) ^ (2 * frank n - 2)) * s + (t : ℝ) ^ (2 * frank n - 2) * (r + δ₂)) < x) : 
    ∃ ε > 0, ∀ ⦃𝒲⦄, IsThin D K ρ 𝒲 a b j α τ r s → ∀ ⦃𝒪⦄,
    (∀ q k, ∀ ψ ∈ 𝒪 q, emb (K q) _ k * ψ ∈ 𝒪 q) → (∀ b, (∀ i, IsStable K E.T ρ 𝒪 (S.U b i)) ∧ IsStable K E.T ρ 𝒪 (fun q => .pi .univ fun _ : B.Ω => D.row S.ω b q) ∧
      IsStable K E.T ρ 𝒪 fun q => .pi .univ fun _ : B.Ω => S.nil b q) → ∀ᶠ q in E.T.𝒰, ∀ ⦃g g'⦄, (E.ρ q).deg (degree E.ω E.base t₀ a q) ≤ (E.ρ q).deg (E.ψ q g) →
      E.ψ q g' = degree E.ω E.base t b.1 q → Nonempty (Shape (E.S q.1) E.k (K q) (E.F q.1).gens (E.ρ q).val (Whole.parts D S.ω q) (ρ q) (𝒲 q) (𝒪 q)
        ((t₀ : ℝ) • E.Q (E.clock.idx q.1)) ((t : ℝ) • E.Q (E.clock.idx q.1)) ε x (S.reading.mod E.terms B q) g g') := by
  obtain ⟨_, gen, rel⟩ := B
  obtain rfl := core.e
  set M := E.terms.lift ⟨0, gen, R⟩
  have rows {A} (l : A ⊆ gen ∪ rel) := E.terms.good_row (A := A) ⟨fits.finite.subset l, fun _ m => fits.row (l m)⟩
  have inside q : S.lower M b q ≤ .pi .univ fun _ => D.row S.ω b q := sup_le (S.on_le ..) (pi_mono fun _ _ => (S.nil_eq b q).trans_le (inf_le_left.trans ((D.le ..).1 _)))
  obtain ⟨L, len⟩ := ENNReal.exists_ne_top.1 ⟨_, ne_top_of_le_ne_top (len_prod D le_rfl (prod.based b).1 (S.on_le _ _)).1 (len_le (fun _ => le_rfl) fun _ => bot_le),
    Eq.refl (E.T.len (S.upper M b) (S.lower M b))⟩
  have large : E.T.len (S.top M t b) (S.bot M t b) ≤ .ofReal (t ^ (2 * frank n - 2) * L) := by
    obtain ⟨fin, low⟩ := len_prod D (t0.le.trans le) (prod.based b).2 inside
    obtain ⟨-, both⟩ := len_prod D (t0.le.trans le) ((prod.based b).2.sup (prod.based b).1) fun q => sup_le (inside q) (S.on_le ..)
    rw [← E.T.len_lim, (prod.same t b).1.eq (prod.same t b).2, E.T.len_lim, ENNReal.ofReal_mul' L.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← len,
      ← ENNReal.add_le_add_iff_left (low.trans_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin))]
    refine ultralimit_add₂.ge.trans (le_trans (ultralimit_mono₂ fun q => ?_) (both.trans (by rw [low, ← mul_add, ← ultralimit_add₂]; simp only [Limit.len, Gauge.sup_left, sup_bot_eq])).le)
    exact le_of_eq_of_le (by rw [Gauge.sup_left, sup_bot_eq]) (Gauge.mono_left _ (sup_le (Times.prod_mono _ le_rfl le_sup_left) (Times.prod_mono _ le_rfl le_sup_right)))
  have rank := E.free.volumes.lower t0
  have less : (t₀ : ℝ) ^ (2 * frank n - 2) ≤ t ^ (2 * frank n - 2) := by gcongr
  have y0 : 0 < (t₀ : ℝ) ^ (2 * frank n - 2) := by positivity
  generalize (t₀ : ℝ) ^ (2 * frank n - 2) = y at rank less y0 lt
  generalize (t : ℝ) ^ (2 * frank n - 2) = z at large less lt
  obtain ⟨γ, tiny, γ0, γ1⟩ := (Eventually.and (nhdsWithin_le_nhds ((show Continuous fun γ : ℝ => (z - y + γ) * (κ * (r + s + δ₂)) + (y - γ) * (κ * (r + γ * s + δ₂) + γ) + 6 * γ by
    fun_prop).tendsto 0 |>.eventually_le_const (u := x) (by linarith only [lt]))) (Ioo_mem_nhdsGT y0)).exists
  have p := ENNReal.ofReal_pos.2 γ0
  obtain ⟨ε, ε0, few⟩ := ENNReal.exists_nnreal_pos_mul_lt (len_prod D le_rfl (((D.based S.ω b).1.mono bot_le).pi M.Ω) fun _ => le_rfl).1 p.ne'
  refine ⟨ε, ε0, fun 𝒲 thin 𝒪 left stable => ?_⟩
  have rest := thin.rest (M := M) built (rows Set.subset_union_left) (Set.forall_mem_image.2 fun x m => ⟨core.src x m, (core.const x (.inl m)).1⟩) rests
  have most : L ≤ κ * (r + s + δ₂) := ENNReal.coe_le_coe.1 <| len ▸ by
    simpa [Limit.len, show ∀ q, beside (ι := M.Ω) ρ q 0 = 0 from fun _ => by rw [beside, map_zero, map_zero]] using rest 0 (δ := 1) (by simp)
  have on {A} (l : A ⊆ gen ∪ rel) b : IsStable K E.T ρ 𝒪 (S.on b (E.terms.row '' A) (S.U b)) :=
    .biSup (rows l).1 fun _ => (((stable b).1 _).map fun q => mat_beside thin.comm q _).inf_comap (g := fun _ => .id) (fun _ _ _ => rfl) (stable b).2.1
  have low : IsStable K E.T ρ 𝒪 (S.lower M b) := (on (core.le.trans Set.subset_union_right) b).sup (stable b).2.2
  let Y q := spread ρ (𝒲 ·) (S.upper M a) q ⊔ spread ρ 𝒪 (S.lower M b) q
  have full {𝒪 : ∀ q, Set (Ψ q)} {q k} (U : ∀ q, Submodule (E.R q) (M.Ω → D.V q)) (h : ∀ ψ ∈ 𝒪 q, k * ψ ∈ 𝒪 q) : spread ρ 𝒪 U q ≤ (spread ρ 𝒪 U q).comap (beside ρ q k) :=
    iSup₂_le fun ψ m => map_le_iff_le_comap.2 fun ξ i => Submodule.mem_comap.2 <| Submodule.mem_comap.2 <| mem_iSup_of_mem _ (mem_iSup_of_mem (h ψ m) ⟨ξ, i, by rw [beside, map_mul, map_mul]; rfl⟩)
  have short : ε * E.T.len Y (fun _ => ⊥) < .ofReal γ := by
    refine (mul_le_mul_right ((len_trans ..).trans (add_le_of_nonpos_left (null_le ((ultralimit_sum ..).trans (Finset.sum_eq_zero (s := .univ) fun (_ : M.Ω) _ => thin.into S.ω)) low.near
      fun q => ?_).le)) _).trans_lt few
    refine (Gauge.anti_right _ (sup_le le_rfl (inside q))).trans ((Gauge.sup_sup ..).trans (add_le_add_left ((Gauge.mono_left _ (iSup₂_le fun ψ m => ?_)).trans (Gauge.pi ..).le) _))
    rintro _ ⟨ξ, i, rfl⟩ o _; exact mem_iSup_of_mem ψ (mem_iSup_of_mem m ⟨_, S.on_le _ _ _ i o trivial, rfl⟩)
  obtain ⟨ω, eq⟩ : ∃ ω : ℝ, ω = L - (κ * (r + γ * s + δ₂) + γ) := ⟨_, rfl⟩
  have thick : ∀ᶠ q in E.T.𝒰, ∀ ψ : 𝒲 q, 1 - γ ≤ ‖ψ.1‖ → .ofReal ω ≤ E.T.ℓ q ((S.upper M a q).map (beside ρ q ψ)) (spread ρ 𝒪 (S.lower M b) q) := by
    by_contra! bad
    obtain ⟨ψ, bad⟩ := skolem.1 bad
    have ω0 : 0 < ω := bad.exists.elim fun _ h => ENNReal.ofReal_pos.1 h.2.pos
    lift γ to ℝ≥0 using γ0.le
    lift ω to ℝ≥0 using ω0.le
    have key := (rest ψ (bad.mono fun _ => And.left)).trans (add_le_add le_rfl ((len_trans ..).trans (add_le_add (ultralimit_le (bad.mono fun _ h => h.2.le)) low.near.le)))
    rw [len, add_zero, ENNReal.ofReal_coe_nnreal] at key
    linarith only [eq, γ0, show (L : ℝ) ≤ κ * (r + γ * s + δ₂) + ω from mod_cast key]
  have late {f : E.I × ℕ → ℝ≥0∞} {x} (l : ulim E.T.𝒰 f < x) : ∀ᶠ q in E.T.𝒰, f q < x := (tendsto_ultralimit₂ ..).eventually_lt_const l
  obtain ⟨fin, size⟩ := len_prod D (t0.le.trans le) (prod.based b).2 inside
  have z0 : 0 ≤ z * L := mul_nonneg (y0.le.trans less) L.2
  filter_upwards [thick, late (large.trans_lt (ENNReal.lt_add_right ENNReal.ofReal_ne_top p.ne')), late (((E.T.len_lim ..).symm.trans (prod.same t₀ a).1.2).trans_lt p),
    late (((E.T.len_lim ..).symm.trans (prod.same t b).2.1).trans_lt p), late (size.trans_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin)).lt_top,
    late (len_prod D le_rfl (prod.based a).1 (S.on_le _ _)).1.lt_top, (ENNReal.Tendsto.const_mul (tendsto_ultralimit₂ ..) (.inr ENNReal.coe_ne_top)).eventually_lt_const short,
    eventually_map.1 ((tendsto_ultralimit₂ ..).eventually_const_lt (lt_of_lt_of_le (a := .ofReal (y - γ)) (by simpa [ENNReal.ofReal_lt_ofReal_iff y0]) rank))]
    with q thick h₁ h₂ h₃ f₁ f₂ h₄ rank g g' src tgt
  have : Fintype M.gen := (rows Set.subset_union_left).1.fintype
  simp only [E.gauge, product_eq] at thick h₁ h₂ h₃ f₁ f₂ h₄
  refine ⟨{
    J := M.Ω, act := (D.times q).x, left := fun _ _ _ => (congrArg (((D.times q).mul ·) · _) ((E.F q.1).eq ..).symm).trans ((D.times q).x_mul ..)
    mul := ((D.times q).pi _).mul, mul_eq := fun _ _ _ => rfl, A := S.reading.top M q, C := S.reading.bot (E.terms.lift ⟨0, gen, rel⟩) q
    finite := fun _ => ((S.finite_free M q).map _).mono (S.top_le M q) _, comm := fun _ => rfl, eq := rfl
    W := S.upper M a q, Y := Y q, Y₀ := spread ρ 𝒪 (S.lower M b) q, low := S.lower M b q, δ := γ, r := .ofReal (y - γ), ω := .ofReal ω, η := .ofReal γ
    values := ⟨thin.both q, fun k => ⟨(on Set.subset_union_left a).full q k, full _ (left q k), sup_le ((full _ fun ψ m => by simpa using thin.both q k 1 ψ m).trans
      (comap_mono le_sup_left)) ((full _ (left q k)).trans (comap_mono le_sup_right))⟩, le_sup_right, ⟨f₂.ne, fun e => by simp [e, ε0.ne'] at h₄⟩,
      fun ψ m ξ i => mem_sup_left (mem_iSup_of_mem ψ (mem_iSup_of_mem m ⟨ξ, i, rfl⟩)), γ0, fun ψ m => thick ⟨ψ, m⟩⟩
    part := ⟨a, S.on_le _ _ q⟩, near := fun ψ m ξ i => mem_iSup_of_mem ψ (mem_iSup_of_mem m ⟨ξ, i, rfl⟩), full := (prod.based b).2.full q
    fin := ⟨f₁.ne, ENNReal.ofReal_ne_top, p.ne'⟩, rank := rank.trans_le (QuaternionForms.Rk.mono_left (span_mono ?_)), core := S.bot M t b q, inside := ?_, le := ?_ }⟩
  · rintro _ ⟨s, i, u, m, rfl⟩; exact ⟨s, i, u, m, ((E.F q.1).eq s u).symm⟩
  · exact (bot_mono S q _ (A := M.gen) (Set.image_mono core.le)).trans_eq (congrArg ((S.carrier q).bot (E.ω q) (E.terms.lift ⟨0, gen, rel⟩)).row tgt.symm)
  have sub : S.top M t₀ a q ≤ (S.reading.top M q).row g := top_mono S M q src
  rw [show (S.reading.top M q).row g' = S.top M t b q from congrArg (((S.carrier q).top (E.ω q) M).row) tgt, ENNReal.ofReal_coe_nnreal]
  refine (add_le_add h₁.le (add_le_add (add_le_add (add_le_add le_rfl (add_le_add_left ((Gauge.anti_right _ sub).trans h₂.le) _)) h₃.le) h₄.le)).trans ?_
  grw [← ENNReal.ofReal_mul (sub_nonneg.2 γ1.le), ← ENNReal.ofReal_add_le (q := x)]
  simp (disch := positivity) only [← ENNReal.ofReal_add]
  exact ENNReal.ofReal_le_ofReal (by
    rw [eq]; linarith only [tiny, mul_le_mul_of_nonneg_left (show (L : ℝ) ≤ κ * (r + s + δ₂) from most) (add_nonneg (sub_nonneg.2 less) γ0.le)])

end FormsAsCovers.Summit.Far.Fine
