import Gln.GaussianModel.Arakelov.Currents.CycleModels.IdealSectionsOnGrid
import Gln.GaussianModel.Arakelov.Currents.CycleModels.PureClosure
import Gln.GaussianModel.Arakelov.Currents.CycleModels.ThetaMultiplierComplex

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
namespace Arakelov.Current.Infinite
open Filter Topology Function Finset MulOpposite QuaternionForms GaussianFoundations.Laurent Locus
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs)
open Fintype (card)
variable {σ ι A F R E X X' α β ν : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [OpField F] [OpField R] [Algebra Qbar F]
  [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {Y : Locus σ ι A} {τ : Maass.Scale} [Divisible τ] {𝔓 : Infinite τ γ E} [Fintype α] [Fintype β]
  {Q : Grid X Y τ} {I : ν → τ → Ideal A} {c : ν → α → F} {U : Region X'}

@[simps] def spread (π : X' → β × α × X) : (β → α → X → E) →ₗ[(𝒪 E)ᵐᵒᵖ] X' → E := ⟨⟨fun w x => w (π x).1 (π x).2.1 (π x).2.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem spread_injective {π : X' → β × α × X} (h : Surjective π) : Injective (spread (E := E) π) := fun v w e =>
  funext₃ fun a b x => h.forall (p := fun p => v p.1 p.2.1 p.2.2 = w p.1 p.2.1 p.2.2) |>.2 (congrFun e) (a, b, x)

theorem IsFamily.commute {t f} (h : 𝔓.IsFamily U t f) (P : Sample X Y τ) {g} (m : g ∈ Y.tame τ) (x) : Commute (𝔓.value f (P.pt x)) (𝔓.act P g x) :=
  (𝔓.op_mul (h.mem P x).1 (P.hom_mem x m)).symm.trans (.trans (congrArg _ (by obtain ⟨g, -, -, rfl⟩ := m; exact (Commute.all _ fun i c => Y.ev (P.pt x i c) (g i)).map diag)) (𝔓.op_mul (P.hom_mem x m) (h.mem P x).1))

theorem exists_solutions (sees : Q.Sees) (legs : 𝔓.owner ⁻¹' Q.sample.legs ⊆ U.sites) (coef : Lies U.sites fun j a => 𝔓.coef (op (c j a))) {μ : Type} (s : β → ι → ℚ) (t : ℚ)
    {g : β → μ → X → E} (lies : Lies U.sites g) (comm : ∀ f, 𝔓.IsFamily U t f → ∀ i j x, Commute (𝔓.value f (Q.sample.pt x)) (g i j x)) :
    letI Z (s : β → ι → ℚ) := {k : β → α → X → E | (∀ i, k i ∈ 𝔓.sol Q I c (s i, 0)) ∧ ∀ j a x, ∑ i, g i j x * k i a x = 0}
    ∃ (κ : Type) (_ : Fintype κ) (p : κ → β × α × X) (w : κ → _), (∀ n, w n ∈ Z s) ∧ Lies U.sites w ∧ ∀ f, 𝔓.IsFamily U t f → ∀ k ∈ Z (s · - t • 1), ∀ i a x,
      𝔓.value f (Q.sample.pt x) * k i a x = ∑ n, w n i a x * (𝔓.value f (Q.sample.pt (p n).2.2) * spread p k n) := by
  classical
  choose κ fin x nodes using fun (_ : τ → Ideal A) i => sees (s i)
  choose u mem same interp using fun J i => 𝔓.interpolate (nodes J i) J
  have back J i (w : X → E) (h : ∀ y, w y = ∑ n, u J i n y * w (x J i n)) : w ∈ 𝔓.mark Q J (s i) := by
    rw [funext h, ← sum_fn]; exact sum_mem fun n _ => mul_mem_mark (mem J i n).1.1 _
  have interp J i f (F : 𝔓.IsFamily U t f) := interp J i ⟨U.sites, U.big, Eq⟩ t f legs ⟨F.1, F.2⟩
  let N := Σ i, α × κ ⊤ i
  let b (n : N) : β → α → X → E := fun i a y => if n.1 = i ∧ n.2.1 = a then u ⊤ n.1 n.2.2 y else 0
  let eqs (k : β → α → X → E) : μ × α × X ⊕ ν × β × X → E := Sum.elim (fun p => ∑ i, g i p.1 p.2.2 * k i p.2.1 p.2.2)
    fun p => 𝔓.row (c p.1) (k p.2.1) p.2.2 - ∑ n, u (I p.1) p.2.1 n p.2.2 * 𝔓.row (c p.1) (k p.2.1) (x _ _ n)
  have lin (d : N → E) y : eqs (fun i a y => ∑ n, b n i a y * d n) y = ∑ n, eqs (b n) y * d n := by
    induction (univ : Finset N) using Finset.cons_induction with
    | empty => cases y <;> simp [eqs, row_apply]
    | cons n s _ ih => rw [sum_cons, ← ih]; cases y <;> simp [-cons_eq_insert, eqs, row_apply, mul_add, sum_add_distrib, sub_mul, sum_mul, mul_assoc]; abel
  have all : Lies U.sites ((g, fun j a => 𝔓.coef (op (c j a))), fun p : Σ J i, κ J i => u p.1 p.2.1 p.2.2) :=
    lies_prod.2 ⟨lies_prod.2 ⟨lies, coef⟩, _, legs, countable _, fun _ e => funext fun _ => (mem ..).2.fixed e⟩
  have both : Lies U.sites (b, eqs ∘ b) := all.of fun π e => by
    have p J i n y : π • u J i n y = _ := congr(($e).2 ⟨J, i, n⟩ y)
    have q i j y : π • g i j y = g i j y := congr(($e).1.1 i j y)
    have r j a : π • 𝔓.coef (op (c j a)) = 𝔓.coef (op (c j a)) := congr(($e).1.2 j a)
    have k n i a y : π • b n i a y = b n i a y := by simp [b, p]
    exact Prod.ext (by ext; exact k ..) (funext₂ fun _ y => by cases y <;> simp [eqs, row_apply, smul_sum, smul_sub, p, q, r, k])
  obtain ⟨lb, le⟩ := lies_prod.1 both
  obtain ⟨e, l, mir⟩ := Region.exists_mirrors (U := ⟨U.sites, U.big, Eq⟩) (v := eqs ∘ b) fun n => ⟨le.apply n, by simp⟩
  refine ⟨N, inferInstance, fun n => (n.1, n.2.1, x _ _ n.2.2), fun m i a y => ∑ n, b n i a y * (1 - e) n m, fun m => ?_, (lies_prod.2 ⟨lb, l⟩).of fun π k => ?_, fun f F k h i a y => ?_⟩
  · have z y : eqs (fun i a y => ∑ n, b n i a y * (1 - e) n m) y = 0 :=
      (lin ..).trans (by simp [mul_sub, Matrix.one_apply, apply_ite 𝒪.val, sub_eq_zero]; rw [Fintype.sum_eq_single m (by simp +contextual)]; simpa using (mir.sum m y).symm)
    refine ⟨fun i => mem_sol.2 ⟨fun a => ?_, fun j => back _ i _ fun y => sub_eq_zero.1 (z (.inr (j, i, y)))⟩, fun j a y => z (.inl (j, a, y))⟩
    rw [integral_degree]
    refine (Submodule.span_le (p := 𝔓.mark Q ⊤ (s i) ⊓ whole X E)).2 (Set.range_subset_iff.2 fun n => ?_) ((range_comb (b · i a)).le ⟨((1 - e) · m), rfl⟩)
    by_cases h : n.1 = i ∧ n.2.1 = a
    · simpa [b, ← h.1, ← h.2] using (mem ⊤ n.1 n.2.2).1
    · simp [b, h, ← Pi.zero_def]
  · have p n i a y : π • b n i a y = b n i a y := congr(($k).1 n i a y)
    have q n m : π • (e n m : E) = e n m := congr((($k).2 n m : E))
    ext; simp [smul_sum, smul_sub, p, q, Matrix.one_apply, apply_ite 𝒪.val]
  let z i a y := 𝔓.value f (Q.sample.pt y) * k i a y
  have eq : z = fun i a y => ∑ n, b n i a y * z n.1 n.2.1 (x _ _ n.2.2) := funext₃ fun i a y => (interp ⊤ i f F _ ((mem_sol.1 (h.1 i)).1 a).1 y).trans <| by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single (α := β) i] <;> simp +contextual [b, z, Fintype.sum_prod_type]
  have zero := mir.zero (fun n => z n.1 n.2.1 (x _ _ n.2.2)) fun y => (lin ..).symm.trans <| by
    rw [← eq]
    obtain ⟨j, a, y⟩ | ⟨j, i, y⟩ := y
    · simp [eqs, z, ← (comm f F ..).left_comm, ← mul_sum, h.2, -Grid.sample_pt]
    have e y : 𝔓.row (c j) (z i) y = 𝔓.value f (Q.sample.pt y) * 𝔓.row (c j) (k i) y := by
      simp only [row_apply, Finset.sum_apply, mul_sum]; exact sum_congr rfl fun _ _ => (𝔓.commute ..).symm.left_comm _
    simpa only [eqs, Sum.elim_inr, e, sub_eq_zero] using interp _ i f F _ ((mem_sol.1 (h.1 i)).2 j) y
  refine (congrFun₃ eq i a y).trans ?_
  simp only [sum_mul, mul_assoc]; rw [sum_comm]; simp only [← mul_sum]; congr! 2 with n
  simp only [Matrix.sub_apply, 𝒪.coe_sub, sub_mul, sum_sub_distrib]
  rw [Fintype.sum_eq_single n fun _ k => by simp [k.symm]]; simpa [z, eq_sub_iff_add_eq] using zero n

variable (𝔓 Q I c) in
structure Ray (e : Site ↪ Site) where
  T : ((Y.along τ ray).tensor R).Mod (𝒪 E)ᵐᵒᵖ
  val {a : ℚ} : T a →ₗ[(𝒪 E)ᵐᵒᵖ] α → X → E
  injective {a : ℚ} : Injective (@val a)
  range (a : ℚ) : (@val a).range = 𝔓.sol Q I c (a • 1, 0)
  act {a b : ℚ} {f : Single A τ} (h : f ∈ (Y.along τ ray).deg (b - a)) (t : R) (m : T a) :
    val (T.act a b (f ⊗ₜ t) m) = ((𝔓.space Q.sample).pi α).form ⟨f, h.1⟩ (𝔓.consts e (op t) • val m)

theorem ray_eq (t : ℚ) : (t • .unit : MetrisedLineBundle σ ι) = (t • 1, 0) := by bundles

theorem nonempty_ray {e : Site ↪ Site} (off : ∀ j a, Lies (Set.range e)ᶜ (c j a)) : Nonempty (𝔓.Ray Q I c e) := by
  have stable : ((𝔓.space Q.sample).pi α).Stable (Y.along τ ray) fun t => 𝔓.sol Q I c (t • .unit) := ⟨And.left, fun m a v i => by
    simp only [add_smul]; exact stable_sol.mem m _ v i⟩
  exact ⟨stable.mod fun t _ => fixed_sol off t _, Submodule.subtype _, Subtype.ext, fun a => (Submodule.range_subtype _).trans (congrArg _ (ray_eq a)), stable.mod_act _⟩

namespace Ray
variable {e : Site ↪ Site} (ρ : 𝔓.Ray Q I c e)

theorem mem {a} (m : ρ.T a) : ρ.val m ∈ 𝔓.sol Q I c (a • 1, 0) := (ρ.range a).le ⟨m, rfl⟩

abbrev row (s : β → ℚ) : (∀ i, ρ.T (s i)) →ₗ[(𝒪 E)ᵐᵒᵖ] β → α → X → E := .piMap fun _ => ρ.val

theorem axis (a b j m) (k : a + 1 = b) : ρ.val (ρ.T.act a b (((Y.line τ).tensor R).form j) m) = ((𝔓.space Q.sample).pi α).axis j (ρ.val m) :=
  (ρ.act ((Y.line τ).maps j k) 1 m).trans (by simp)

variable (legs : 𝔓.owner ⁻¹' Q.sample.legs ⊆ U.sites) (consts : 𝔓.owner ⁻¹' .range e ⊆ U.sites)
include legs consts

theorem exists_mul {d f} (h : f ∈ ((Y.along τ ray).tensor R).deg d) : ∃ g : X → E, g ∈ Region.ring E ⟨U.sites, U.big, Eq⟩ ∧
    (∀ a b, d = b - a → ∀ m i y, ρ.val (ρ.T.act a b f m) i y = g y * ρ.val m i y) ∧ ∀ t f, 𝔓.IsFamily U t f → ∀ y, Commute (𝔓.value f (Q.sample.pt y)) (g y) := by
  have inside : 𝔓.Inside Q.sample ⟨U.sites, U.big, Eq⟩ := ⟨legs, congrArg _⟩
  induction h using Graded.tensor_induction with
  | tmul f h t =>
    refine ⟨_, mul_mem (inside.act h.1) (Region.const_mem ((𝔓.consts_lie e (op t)).mono consts)), fun _ _ k m i y => ?_, fun _ _ F y =>
      (F.commute _ h.1 y).mul_right (𝔓.commute _ (γ.const (RamanujanBound.copyAlong e t)))⟩
    rw [ρ.act (k ▸ h)]; simp [mul_assoc]
  | add _ _ h k p q =>
    obtain ⟨⟨_, a, p, u⟩, _, b, q, v⟩ := p, q
    exact ⟨_, add_mem a b, fun _ _ d m i y => by simp [ρ.T.act_add (d ▸ h) (d ▸ k), p _ _ d, q _ _ d, add_mul], fun t f F y => (u t f F y).add_right (v t f F y)⟩

theorem spreads (sees : Q.Sees) (coef : Lies U.sites fun j a => 𝔓.coef (op (c j a))) {π : X' → β × α × X} (rel : ∀ x y, U.rel x y → π x = π y) (P : Theta.Pres ((Y.line τ).tensor R)) {g}
    {s : ℚ → β → ℚ} (shift : ∀ d j, s d j = d + s 0 j) (maps : Theta.Maps ((Y.along τ ray).tensor R) P.src (s 0) g) {N : ℚ → Lat X' E}
    (near : ∀ᶠ d in 𝓝 0, ∀ k, Theta.mat ρ.T (d + P.src ·) (d + P.tgt ·) P.rel k = 0 → spread π (ρ.row _ (Theta.mat ρ.T _ (s d) g k)) ∈ N d) {k} (solves : Theta.mat ρ.T P.src P.tgt P.rel k = 0)
    {t} (same : s 0 = t) : spread π (ρ.row _ (Theta.mat ρ.T _ t g k)) ∈ Submodule.span (𝒪 E)ᵐᵒᵖ
      {v | v ∈ N 0 ∧ v ∈ U.ring E ∧ ∀ᶠ t in 𝓝[≥] 0, 𝔓.Spreads (Q.comap (π · |>.2.2)).sample U t v (N t)} := by
  subst same
  choose r lr er cr using fun i j => ρ.exists_mul legs consts (P.maps i j)
  choose u lu eu cu using fun i j => ρ.exists_mul legs consts (maps i j)
  let Z (d : ℚ) := {k : P.ι → α → X → E | (∀ i, k i ∈ 𝔓.sol Q I c ((d + P.src i) • 1, 0)) ∧ ∀ j a x, ∑ i, r i j x * k i a x = 0}
  let G (k : P.ι → α → X → E) := spread π fun j a y => ∑ i, u i j y * k i a y
  have mat {κ : Type} {s : P.ι → _} {b : κ → _} {m : Matrix _ _ _} {u : _ → _ → X → E} (h : ∀ i j v a y, ρ.val (ρ.T.act (s i) (b j) (m i j) v) a y = u i j y * ρ.val v a y) k j a y :
      ρ.val (Theta.mat ρ.T s b m k j) a y = ∑ i, u i j y * ρ.val (k i) a y := by simp [Theta.mat_apply, h]
  have near : ∀ᶠ d in 𝓝 0, ∀ k ∈ Z d, G k ∈ N d := near.mono fun d h k z => by
    choose m eq using fun i => (ρ.range _).ge (z.1 i)
    obtain rfl := funext eq
    simp only [G, ← mat (s := (d + P.src ·)) (b := s d) (fun i j => eu i j _ _ (by rw [shift d]; abel)) m]
    refine h m (funext fun j => (map_eq_zero_iff _ ρ.injective).1 (funext₂ fun a y => ?_))
    exact (mat (s := (d + P.src ·)) (b := (d + P.tgt ·)) (fun i j => er i j _ _ (by abel)) m j a y).trans (z.2 j a y)
  have lies {k} (h : Lies U.sites k) : G k ∈ U.ring E := ⟨(lies_prod.2 ⟨h, lies_pi.2 fun i => lies_pi.2 (lu i · |>.1)⟩).of fun g e => by
    have p i a y : g • k i a y = k i a y := congr(($e).1 i a y)
    have q i j y : g • u i j y = u i j y := congr(($e).2 i j y)
    ext; simp [G, smul_sum, p, q], fun x y r => by simp [G, rel x y r]⟩
  have key d : ∃ (κ : Type) (_ : Fintype κ) (p : κ → P.ι × α × X) (w : κ → _), (∀ n, w n ∈ Z d) ∧ Lies U.sites w ∧ ∀ f, 𝔓.IsFamily U d f → ∀ k ∈ Z 0, ∀ y,
      𝔓.value f (Q.sample.pt (π y).2.2) * G k y = ∑ n, G (w n) y * (𝔓.value f (Q.sample.pt (p n).2.2) * spread p k n) := by
    obtain ⟨κ, fin, p, w, z, l, eq⟩ := exists_solutions (I := I) sees legs coef (fun i => (d + P.src i) • 1) d (lies_pi.2 fun i => lies_pi.2 (lr i · |>.1)) fun f F i j => cr i j d f F
    refine ⟨κ, fin, p, w, z, l, fun f F k z y => ?_⟩
    simp only [G, spread_apply, mul_sum, (cu _ _ d f F _).left_comm]
    simp only [eq f F k (by simpa [Z, add_smul] using z) _ _ (π y).2.2, mul_sum, sum_mul, mul_assoc]; exact sum_comm
  have int {k} (z : k ∈ Z 0) i a y : 0 ≤ v (k i a y) := integral_degree.le ((mem_sol.1 (z.1 i)).1 a).2 y
  have z : (fun i => ρ.val (k i)) ∈ Z 0 := ⟨fun i => by simpa using ρ.mem (k i), fun j a y => (mat (fun i j => er i j _ _ rfl) k j a y).symm.trans (by simp [solves])⟩
  obtain ⟨κ, _, p, w, m, l, eq⟩ := key 0
  refine Submodule.span_mono (Set.range_subset_iff.2 fun n => ?_) ((range_comb (G <| w ·)).le ⟨fun n => .mk _ (int z (p n).1 (p n).2.1 (p n).2.2), funext fun y => .symm ?_⟩)
  · refine ⟨near.self_of_nhds _ (m n), lies (l.apply n), (near.filter_mono nhdsWithin_le_nhds).mono fun d h => ?_⟩
    obtain ⟨κ, fin, p, w, z, k, eq⟩ := key d
    exact ⟨κ, fin, fun j => Q.sample.pt (p j).2.2, (G <| w ·), fun j => .mk _ (int (m n) (p j).1 (p j).2.1 (p j).2.2), fun j => ⟨⟨_, legs, Q.sample.depends (p j).2.2⟩, h _ (z j),
      lies (k.apply j), (((l.apply n).apply _).apply _).apply _⟩, fun f F => eq f F _ (m n)⟩
  refine (mat (fun i j => eu i j _ _ rfl) k _ _ _).trans ?_
  simpa [G, comb_apply, value, show diag (τ := τ) (fun _ _ => 1) = 1 from diag.map_one] using
    eq 1 ⟨⟨∅, by simp, fun _ _ _ _ => rfl⟩, fun ε l => .of_forall fun _ _ => ⟨1, Sec.one.mono fun _ => by simp; positivity, by simp⟩⟩ _ z y

end Ray

variable (𝔓 Y) in
theorem exists_pure [Theta.Multipliers R] (w : ℕ) : ∃ (K : GaussianVarieties.Heart.Bundle R (card σ)) (n : ℕ), Theta.IsLinear K ∧ ∀ {X X' α ν : Type} [Fintype α] {Q : Grid X Y τ} (I) {c : ν → α → F}
    {e : Site ↪ Site} {U : Region X'} {π : X' → K.cx.V 1 × α × X} (o : ℚ), Q.Sees → Surjective π → (∀ x y, U.rel x y → π x = π y) → 𝔓.owner ⁻¹' Q.sample.legs ⊆ U.sites →
      𝔓.owner ⁻¹' .range e ⊆ U.sites → (Lies U.sites fun j a => 𝔓.coef (op (c j a))) → (∀ j a, Lies (Set.range e)ᶜ (c j a)) →
        letI S := (𝔓.space Q.sample).pi α; letI Θ := S.theta e (fun j => ⟨_, ((Y.frame τ).mem j).1⟩) K .unit (𝔓.sol Q I c)
        ∃ M : ℚ → _, 𝔓.IsToric (Q.comap (π · |>.2.2)).sample U w (fun t => (M t).map (spread π)) ∧ ∀ t, M t ≤ Θ ((o + t) • .unit) ∧
          (|t| ≤ w → (∀ k : ℤ, |k| ≤ n → koszulHomologySize Rk S.axis (𝔓.sol Q I c) .unit ((o + t + k) • .unit) = 0) → Rk (Θ ((o + t) • .unit)) (M t) = 0) := by
  obtain ⟨K, low, lin, H⟩ := exists_pureClosure_data R (card σ) w
  obtain ⟨C, n, cover⟩ := Theta.small_cover K low
  refine ⟨K, n, lin, fun {X X' α ν _ Q} I {c e U π} o sees onto rel legs consts coef off => ?_⟩
  let S := (𝔓.space Q.sample).pi α
  obtain ⟨ρ⟩ : Nonempty (𝔓.Ray Q I c e) := nonempty_ray off
  let x := (Y.line τ).tensor R
  have diff := Space.mat_eq (S := S) (e := e) (K := K) (T := ρ.T) (x := x) (z := fun j => ⟨_, ((Y.frame τ).mem j).1⟩) (c := Theta.Core.fresh R _) (fun _ => ρ.val)
    (fun a t m => (ρ.act (f := 1) (Graded.cast (Graded.one_mem _)) t m).trans (S.form_one ..)) ρ.axis 0
  obtain ⟨M, hom, probes, exact⟩ := H (Y.line τ) ρ.T o (Y.regular_line τ) rfl rfl fun a _ m z =>
    (map_eq_zero_iff _ ρ.injective).1 (S.faithful _ fun j => (ρ.axis _ _ j m rfl).symm.trans ((congrArg ρ.val (z j)).trans (map_zero _)))
  let J a := ρ.row (Theta.term x K a 1)
  have inj a : Injective (J a) := .piMap fun _ => ρ.injective
  let N a := ((M a).map (J a)).map (spread π)
  have theta a : S.theta e (fun j => ⟨_, ((Y.frame τ).mem j).1⟩) K .unit (𝔓.sol Q I c) (a • .unit) =
      (Theta.mat ρ.T (Theta.term x K a 1) (Theta.term x K a 0) ((Theta.Core.fresh R _).diff K x 0)).ker.map (J a) := by
    rw [Space.theta, Space.rows, show a • .unit + K.tw 1 • .unit = ((a + K.tw 1 • 1) • .unit : MetrisedLineBundle σ ι) by module, ray_eq, ← ρ.range, ← LinearMap.range_compLeft, ← Submodule.map_comap_eq]
    refine congrArg (Submodule.map (J a)) (Submodule.ext fun m => ?_)
    rw [LinearMap.mem_ker, ← map_eq_zero_iff (ρ.row _) (.piMap fun _ => ρ.injective)]; exact (funext (diff a m)).congr_left.symm
  refine ⟨fun t => (M (o + t)).map (J _), ⟨⟨legs, fun r => by unfold Grid.sample; simp [rel _ _ r]⟩, fun t => ?_, fun t => ?_, ⟨And.left, fun {d f} h t => ?_⟩, fun k l => ?_⟩, fun t =>
    ⟨by rw [theta]; exact Submodule.map_mono fun m i => (probes _ m i).1, fun l z => ?_⟩⟩
  · rintro _ ⟨_, ⟨m, i, rfl⟩, rfl⟩
    obtain ⟨P, g, k, solves, rfl, near⟩ := (probes _ m i).2
    have := ρ.spreads legs consts sees coef rel P (g := Theta.Pres.val g) (s := fun d => Theta.term x K (o + t + d) 1) (N := fun d => N (o + t + d)) (fun _ _ => by simp only [Theta.term]; abel)
      (by rw [add_zero]; exact Theta.Pres.maps_val g) (near.mono fun d h k z => ⟨_, ⟨_, h k z, rfl⟩, rfl⟩) solves (t := Theta.term x K (o + t) 1) (by rw [add_zero])
    simp only [add_zero, add_assoc] at this; exact this
  · classical
    obtain ⟨κ, _, p, nodes⟩ := sees ((o + t + K.tw 1 • 1) • 1)
    obtain ⟨u, m, eq, -⟩ := 𝔓.interpolate nodes ⊤
    let b (n : (K.cx.V 1 × α) × κ) y := if n.1 = ((π y).1, (π y).2.1) then u n.2 (π y).2.2 else 0
    refine ⟨.range b, Set.finite_range _, Set.range_subset_iff.2 fun n =>
      ⟨((m n.2).2.mono legs).of fun g e => by ext; simp [b, show ∀ y, g • u n.2 y = _ from congrFun e], fun x y r => by simp [b, rel x y r]⟩, ?_⟩
    rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
    have h j := (mem_sol.1 (ρ.mem (v j))).1
    exact (range_comb b).le ⟨fun n => .mk _ (integral_degree.le (h n.1.1 n.1.2).2 (p n.2)), funext fun y =>
      .trans (by rw [comb_apply, Fintype.sum_prod_type]; simp [b]) (eq _ (h (π y).1 (π y).2.1).1 (π y).2.2).symm⟩
  · rintro _ ⟨_, ⟨m, i, rfl⟩, rfl⟩
    have h : f ∈ (Y.along τ ray).deg (o + (t + d) - (o + t)) := Graded.cast h (by abel)
    refine ⟨_, ⟨_, hom _ _ (Theta.Pres.scalar _ _ _ ((Theta.tensorMonomials R (Y.along τ ray)).ring f) (Graded.tmul_mem h 1)) m i, rfl⟩,
      congrArg (spread π) (a₂ := fun j => S.form ⟨f, h.1⟩ (ρ.val (m j))) (funext fun j => ?_)⟩
    change ρ.val (Theta.mat ρ.T _ _ _ m j) = _
    rw [Theta.mat_apply, Fintype.sum_eq_single j fun _ n => by rw [Theta.Pres.val_scalar, Matrix.diagonal_apply_ne _ n, ρ.T.act_zero], Theta.Pres.val_scalar, Matrix.diagonal_apply_eq]
    exact (ρ.act (Graded.cast h (add_sub_add_right_eq_sub ..).symm) 1 _).trans (by simp [S])
  · refine (koszulHomologySize_congr _ (L := fun t => N (o + t)) (L' := N) (u' := 1) (a' := o + k) fun _ _ => congrArg N (add_assoc ..).symm).trans (isExact_iff.2 fun z m zero => ?_)
    choose y mem eq using fun V => show ∃ y ∈ M (x.from (o + k) V), spread π (J _ y) = z V from (Submodule.map_comp ..).ge (m V trivial)
    obtain rfl := funext eq
    have key (y : ∀ V, K.cx.V 1 → ρ.T (x.from (o + k) V + K.tw 1 • 1)) V : GaussianVarieties.Jets.kos (𝔓.space (Q.comap (π · |>.2.2)).sample).axis (fun V => spread π (J _ (y V))) V =
        spread π (J (x.from (o + k) V) fun i => ρ.T.koszul x.form (x.from (o + k) · + K.tw 1 • 1) (y · i) V) := funext fun p => by
      change _ = ρ.val (ρ.T.koszul x.form (x.from (o + k) · + K.tw 1 • 1) _ V) _ _
      simp only [GaussianVarieties.Jets.kos_apply, ρ.T.koszul_apply, map_sum, map_zsmul, Finset.sum_apply]
      exact sum_congr rfl fun j i => by rw [ρ.axis _ _ j _ (by rw [add_right_comm, ← Theta.from_erase x i])]; rfl
    obtain ⟨b, m, eq⟩ := (exact (o + k) (by simpa using mod_cast l)).2 y mem fun i => funext fun V =>
      congrFun ((map_eq_zero_iff _ (inj _)).1 ((map_eq_zero_iff _ (spread_injective onto)).1 ((key y V).symm.trans (congrFun zero V)))) i
    exact ⟨fun V => spread π (J _ (b V)), fun V _ => ⟨_, ⟨_, m V, rfl⟩, rfl⟩, funext fun V => (key b V).trans (congrArg (spread π <| J _ ·) (funext fun i => congrFun (eq i) V))⟩
  rw [theta, Rk.map_eq (inj _)]
  refine bot_unique ((Rk.anti_right (exact _ (by simpa)).1).trans ((cover x _ Rk ρ.T _).trans (mul_eq_zero_of_right _ (bot_unique (iSup₂_le ?_))).le))
  rintro _ ⟨_, rfl, k, l, rfl⟩
  refine ((homology_eq Rk (s := x.form) (z := S.axis) (fun _ => ρ.val) (fun _ => ρ.injective) ρ.range ρ.axis).trans (.trans ?_ (z k l))).le
  exact koszulHomologySize_congr _ fun _ _ => by simp only [← ray_eq]; congr 1; dsimp only [x]; module

end Arakelov.Current.Infinite
