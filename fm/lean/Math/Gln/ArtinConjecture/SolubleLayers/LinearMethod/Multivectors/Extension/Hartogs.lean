import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Extension.HartogsCodimension
noncomputable section
namespace ArtinSoluble.L.Multivectors.MultivectorExtension
open Filter Topology Chars
open Blk (H twist IsSec Off Frame)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]
  {β : Blocks N A K} {loc : ∀ v, (K v)ˣ →ₜ* G} {z : Chars G C → ∀ δ : Blocks N A K, Multi δ}

set_option maxHeartbeats 600000
namespace HartogsExtension₂
open Function
set_option linter.unusedSectionVars false

section
variable {X : Type} {F : PField p} [FiniteDimensional ℚ_[p] F] [HasQuad F] (M : Submonoid (X → C)) (U : Set X) {δ : X → Fˣ →ₜ* Aˣ} (S : Set (∀ x, H (δ x)))

inductive Gen : (∀ x, H (δ x)) → Prop
  | mem {s} : s ∈ S → Gen s
  | zero : Gen 0
  | add {s t} : Gen s → Gen t → Gen (s + t)
  | smul {a : X → A} {s t : ∀ x, H (δ x)} : UnifLim M U a → Gen s → (∀ x ∈ U, t x = a x • s x) → Gen t

variable {M U S}
theorem exists_den (hp : p ≠ 2) (fam : Blk.IsFam M U δ) {x₀} (m : x₀ ∈ U) (o : Off (δ x₀)) (hS : ∀ s ∈ S, IsSec M U s) (sp : Submodule.span A ((· x₀) '' S) = ⊤) :
    ∃ g : X → C, UnifLim M U g ∧ g x₀ ≠ 0 ∧ ∀ t : ∀ x, H (δ x), IsSec M U t → Gen M U S fun x => algebraMap C A (g x) • t x := by
  classical
  have hM := fam.bdd
  have al : ∀ {g : X → C}, UnifLim M U g → UnifLim M U fun x => algebraMap C A (g x) := .map (algebraMapCLM C A)
  obtain ⟨g, b, L, hg, g0, hb, hL, e⟩ := Blk.Red.exists_chart hp fam m o
  let Q : AddSubmonoid (∀ x, H (δ x)) := {
    carrier := {t | ∃ g : X → C, UnifLim M U g ∧ g x₀ ≠ 0 ∧ Gen M U S fun x => algebraMap C A (g x) • t x}
    zero_mem' := ⟨g, hg, g0, .smul (al hg) .zero fun _ _ => rfl⟩
    add_mem' := fun ⟨u, hu, u0, a⟩ ⟨v, hv, v0, b⟩ => ⟨_, hu.mul hM hv, mul_ne_zero u0 v0, by
      simp only [Pi.add_apply, smul_add, map_mul, mul_smul]; exact .add (.smul (al hv) a fun _ _ => smul_comm _ _ _) (.smul (al hu) b fun _ _ => rfl)⟩ }
  choose d hd d0 k using fun σ => nakayama hp m o Q (by rintro a ha s ⟨u, hu, u0, k⟩; exact ⟨u, hu, u0, .smul ha k fun _ _ => smul_comm _ _ _⟩)
    (by rintro v hv v0 s ⟨u, hu, u0, k⟩ t e; exact ⟨_, hu.mul hM hv, mul_ne_zero u0 v0, .smul (.const 1) k fun x m => by simp only [map_mul, mul_smul, e x m, one_smul]⟩)
    hS sp (fun s i => ⟨g, hg, g0, .smul (al hg) (.mem i) fun _ _ => rfl⟩) (hb σ)
  refine ⟨_, (UnifLim.prod hM .univ fun σ _ => hd σ).mul hM hg, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun σ _ => d0 σ) g0, fun t ht =>
    .smul (.const 1) (Finset.sum_induction (s := .univ) (fun σ x => algebraMap C A (∏ τ, d τ x) • L σ x (t x) • b σ x) (Gen M U S) (fun _ _ => .add) .zero fun σ _ =>
      .smul ((al (.prod hM {σ}ᶜ fun τ _ => hd τ)).mul hM (hL σ t ht)) (k σ) fun x _ => ?_) fun x m => ?_⟩
  · simp only [smul_smul, Fintype.prod_eq_prod_compl_mul σ, map_mul]; rw [mul_right_comm]
  · simp only [map_mul, mul_smul, e x m, one_smul, Finset.sum_apply, Finset.smul_sum]
end

variable (C β) in
abbrev Sec (v : V) (i : Fin N) : Type := ∀ ψ : Chars (K v)ˣ C, H (twist (β v i) (.id _) ψ)

variable (β loc) in
abbrev fib (χ : Chars G C) : Blocks N A K := fun v i => twist (β v i) (.id _) (χ.comp (loc v))

def val (Z : ∀ χ : Chars G C, Multi (fib β loc χ)) (s : ∀ a : Slot N K, Sec C β a.1 a.2.1) (χ : Chars G C) : A := Z χ fun a => s a (χ.comp (loc a.1))

variable {U : ∀ v, Set (Chars (K v)ˣ C)}

theorem spread (hp : p ≠ 2) (Z : ∀ χ : Chars G C, Multi (fib β loc χ)) (hU : ∀ v, Affinoid (U v)) {δ : ∀ v, Chars (K v)ˣ C} (m : ∀ v, δ v ∈ U v)
    (o : ∀ v i, Off (twist (β v i) (.id _) (δ v))) (S : ∀ v i, Set (Sec C β v i)) (hS : ∀ v i, ∀ s ∈ S v i, IsSec (monomials _ C) (U v) s)
    (sp : ∀ v i, Submodule.span A ((· (δ v)) '' S v i) = ⊤) (P : (Chars G C → A) → Prop) (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (mul : ∀ v (a : Chars (K v)ˣ C → A) f g, UnifLim (monomials _ C) (U v) a → P f → (∀ χ : Chars G C, (∀ v, χ.comp (loc v) ∈ U v) → g χ = a (χ.comp (loc v)) * f χ) → P g)
    (base : ∀ s : ∀ a : Slot N K, Sec C β a.1 a.2.1, (∀ a, s a ∈ S a.1 a.2.1) → P (val Z s)) :
    ∃ g : ∀ v, Chars (K v)ˣ C → C, (∀ v, Approx (U v) (g v)) ∧ (∀ v, g v (δ v) ≠ 0) ∧
      ∀ s : ∀ a : Slot N K, Sec C β a.1 a.2.1, (∀ a : Slot N K, IsSec (monomials (K a.1)ˣ C) (U a.1) (s a)) → P fun χ => (∏ v, g v (χ.comp (loc v))) • val Z s χ := by
  have := Classical.decEq (Slot N K)
  choose g hg g0 k using fun v i => exists_den hp (Blk.isFam_twist (hU v) (β v i) (.id _)) (m v) (o v i) (hS v i) (sp v i)
  refine ⟨fun v ψ => ∏ a : Fin N × Fin (half (K v)), g v a.1 ψ, fun v => (UnifLim.prod (hU v).unif _ fun _ _ => hg v _).approx, fun v => Finset.prod_ne_zero_iff.2 fun _ _ => g0 v _, fun t ht => ?_⟩
  obtain ⟨W, e⟩ : ∃ W : ∀ χ : Chars G C, MultilinearMap A (fun a : Slot N K => H (twist (β a.1 a.2.1) (.id _) (χ.comp (loc a.1)))) A,
    ∀ s χ, val Z s χ = W χ fun a => s a (χ.comp (loc a.1)) := ⟨Z, fun _ _ => rfl⟩
  refine (congrArg P (funext fun χ => ?_)).mp (update_induction_on_coordinates (P := fun s => P (val Z s)) (fun a => S a.1 a.2.1) (fun a ψ => algebraMap C A (g a.1 a.2.1 ψ) • t a ψ) base fun s a h => ?_)
  · rw [e, e, (W χ).map_smul_univ, ← map_prod, Fintype.prod_sigma, algebraMap_smul]
  have up : ∀ u χ, val Z (update s a u) χ = W χ (update (fun a => s a (χ.comp (loc a.1))) a (u (χ.comp (loc a.1)))) := fun u χ =>
    (e _ χ).trans (congrArg _ (funext (apply_update (fun (a : Slot N K) (u : Sec C β a.1 a.2.1) => u (χ.comp (loc a.1))) s a u)))
  suffices ∀ u, Gen (monomials _ C) (U a.1) (S a.1 a.2.1) u → P (val Z (update s a u)) from this _ (k _ _ _ (ht a))
  intro u k
  induction k with
  | mem i => exact h _ i
  | zero => exact (congrArg P (funext fun χ => by simp only [up, Pi.zero_apply, (W χ).map_update_zero])).mp zero
  | add _ _ a b => exact (congrArg P (funext fun χ => by simp only [up, Pi.add_apply, (W χ).map_update_add])).mp (add _ _ a b)
  | smul ha _ e ih => exact mul _ _ _ _ ha ih fun χ m => by rw [up, up, e _ (m _), (W χ).map_update_smul, smul_eq_mul]

variable (hp : p ≠ 2) (full : Blk.Full loc)
  (h : ∀ r : ℝ, r < 1 → ∀ χ₀ ∈ ball C (units loc) r, (∀ v, Good (blk β loc χ₀ v)) → HasChart β loc z (ball C (units loc) r) χ₀)
include hp full h

theorem extend (hU : ∀ v, Affinoid (U v)) : ∃ W : ∀ v, Set (Chars (K v)ˣ C), (∀ v, Affinoid (W v)) ∧ U ≤ W ∧
    (∀ χ : Chars G C, (∀ v, χ.comp (loc v) ∈ U v) → ∀ᶠ ψ : Chars G C in 𝓝 χ, ∀ v, ψ.comp (loc v) ∈ W v) ∧
    ∀ s : ∀ a : Slot N K, Sec C β a.1 a.2.1, (∀ a : Slot N K, IsSec (monomials (K a.1)ˣ C) (W a.1) (s a)) → ∃ F ∈ bh A {χ : Chars G C | ∀ v, χ.comp (loc v) ∈ U v},
      ∀ χ : Chars G C, (∀ v, χ.comp (loc v) ∈ U v) → Tendsto (val (fun χ => z χ (fib β loc χ)) s) (𝓝[goods C β loc] χ) (𝓝 (F χ)) := by
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨r, lt, nb, k⟩ := (thin β loc hp full).extend A (small loc hU)
  have hW := affinoid_image (C := C) loc lt
  have h := h r lt
  generalize ball C (units loc) r = Y at *
  refine ⟨_, fun v => (hU v).union (hW v), fun _ => Set.subset_union_left, fun χ m => mem_of_superset (nb χ m) fun ψ y _ => .inr ⟨ψ, y, rfl⟩, fun s hs =>
    (k (val (fun χ => z χ (fib β loc χ)) s) fun χ₀ y x => ?_).imp fun F ⟨M, a, b⟩ => ⟨⟨a, M, fun χ m => (b χ m).1⟩, fun χ m => (b χ m).2⟩⟩
  obtain ⟨b, S, hb, b0, hS, sp, base⟩ := h χ₀ y x
  have mem := fun v χ (y : χ ∈ Y) => Set.mem_image_of_mem (·.comp (loc v)) y
  obtain ⟨g, hg, g0, k⟩ := spread hp (fun χ => z χ (fib β loc χ)) hW (mem · χ₀ y) (fun v => (x v).1) S hS sp
    (fun f => ∃ a ∈ bh A Y, ∀ χ ∈ Y, χ ∈ goods C β loc → b χ ≠ 0 → a χ = b χ • f χ) ⟨0, zero_mem _, by simp⟩
    (fun _ _ ⟨_, i, a⟩ ⟨_, j, b⟩ => ⟨_, add_mem i j, fun χ y x n => by simp [a χ y x n, b χ y x n]⟩)
    (fun v _ _ _ i ⟨_, j, b⟩ e => ⟨_, mul_mem (comp_mem_bh_of_unifLim (hW v) (mem v) i) j, fun χ y x n => by simp [b χ y x n, e χ (mem · χ y)]⟩)
    fun s i => (base s i).imp fun F ⟨M, a, b⟩ => ⟨⟨a, M, fun χ m => (b χ m).1⟩, fun χ m => (b χ m).2⟩
  obtain ⟨a, ⟨ha, M, le⟩, e⟩ := k s fun a => (hs a).mono Set.subset_union_right
  exact ⟨a, fun χ => b χ * ∏ v, g v (χ.comp (loc v)), M, mul_ne_zero b0 (Finset.prod_ne_zero_iff.2 fun v _ => g0 v),
    fun X hX l => ⟨ha X hX l, (hb X hX l).mul hX (UnifLim.prod hX.unif _ fun v _ => ((comp_mem_bh_of_unifLim (hW v) (mem v) (hg v).unif).1 X hX l).unif).approx⟩,
    fun χ y => ⟨le χ y, fun x n => (e χ y x (left_ne_zero_of_mul n)).trans (smul_smul _ _ _)⟩⟩

theorem point (alt : ∀ χ δ, Alt (z χ δ)) (χ : Chars G C) : ∃ Z : Multi (fib β loc χ), Alt Z ∧ (χ ∈ goods C β loc → Z = z χ _) ∧ ((∀ v i, Off (fib β loc χ v i)) →
    ∀ U : ∀ v, Set (Chars (K v)ˣ C), (∀ᶠ ψ : Chars G C in 𝓝 χ, ∀ v, ψ.comp (loc v) ∈ U v) → ∀ s : ∀ a : Slot N K, Sec C β a.1 a.2.1, (∀ a : Slot N K, IsSec (monomials (K a.1)ˣ C) (U a.1) (s a)) →
      Tendsto (val (fun χ => z χ (fib β loc χ)) s) (𝓝[goods C β loc] χ) (𝓝 (Z fun a => s a (χ.comp (loc a.1))))) := by
  classical
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  by_cases o : ∀ v i, Off (fib β loc χ v i)
  swap; · exact ⟨0, fun _ _ _ _ _ _ _ => rfl, fun x => (o fun v => (x v).1).elim, o.elim⟩
  obtain ⟨W, hW, le, nb, ex⟩ := extend hp full h fun v => .singleton (χ.comp (loc v))
  have nb := nb χ fun _ => rfl
  have : ∀ v i (x : H (fib β loc χ v i)), ∃ s : Sec C β v i, IsSec (monomials _ C) (W v) s ∧ s (χ.comp (loc v)) = x := fun v i =>
    (Blk.isFam_twist (hW v) (β v i) (.id _)).exists_sec hp (le v rfl) (o v i).2
  choose sec hsec e using this
  have B := fun v i => ((o v i).nonempty_basis hp).some
  obtain ⟨Z, t⟩ : ∃ Z : Multi (fib β loc χ), ∀ τ : ∀ a : Slot N K, Emb p (K a.1),
      Tendsto (val (fun χ => z χ (fib β loc χ)) fun a => sec _ _ (B a.1 a.2.1 (τ a))) (𝓝[goods C β loc] χ) (𝓝 (Z fun a => B a.1 a.2.1 (τ a))) := by
    choose F _ t using fun τ : ∀ a : Slot N K, Emb p (K a.1) => ex (fun a => sec _ _ (B a.1 a.2.1 (τ a))) fun _ => hsec _ _ _
    refine ⟨∑ τ, (MultilinearMap.mkPiRing A (Slot N K) (F τ χ)).compLinearMap fun a => (B a.1 a.2.1).coord (τ a), fun τ => ?_⟩
    convert t τ χ fun _ => rfl using 2
    simp [Finsupp.single_apply, Fintype.prod_boole, -Sigma.forall, ← funext_iff]
  have ev : ∀ (Z : Multi (fib β loc χ)) (x : Position (fib β loc χ)), Z (fun a => sec _ _ (x a) (χ.comp (loc a.1))) = Z x := fun Z x => congrArg Z (funext fun _ => e _ _ _)
  have same : χ ∈ goods C β loc → Z = z χ _ := fun x => Module.Basis.ext_multilinear (fun a : Slot N K => B a.1 a.2.1) fun τ =>
    (tendsto_nhds_unique ((t τ).mono_left (pure_le_nhdsWithin x)) (tendsto_pure_nhds _ χ)).trans (ev _ _)
  refine (fun key => ⟨Z, ?_, same, fun _ => key⟩) fun U hU s hs => ?_
  swap
  · intro x v i j j' n eq
    have := (thin β loc hp full).neBot χ
    exact (ev Z x).symm.trans (tendsto_nhds_unique (key W nb (fun a => sec _ _ (x a)) fun _ => hsec _ _ _)
      (tendsto_const_nhds.congr fun ψ => (alt ψ (fib β loc ψ) _ v i j j' n (congrArg (sec v i · (ψ.comp (loc v))) eq)).symm))
  obtain ⟨Z', iff⟩ : ∃ Z' : ∀ χ : Chars G C, Multi (fib β loc χ), ∀ s, ContinuousWithinAt (val Z' s) (goods C β loc) χ ↔
      Tendsto (val (fun χ => z χ (fib β loc χ)) s) (𝓝[goods C β loc] χ) (𝓝 (Z fun a => s a (χ.comp (loc a.1)))) := ⟨update (fun χ => z χ (fib β loc χ)) χ Z, fun s => by
    rw [ContinuousWithinAt, val, update_self]
    refine tendsto_congr' (eventually_nhdsWithin_of_forall fun ψ x => ?_)
    unfold val
    rcases eq_or_ne ψ χ with rfl | n
    exacts [by rw [update_self, same x], by rw [update_of_ne n]]⟩
  have nb : ∀ᶠ ψ : Chars G C in 𝓝 χ, ∀ v, ψ.comp (loc v) ∈ U v ∩ W v := (hU.and nb).mono fun _ => forall_and.2
  have ct : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace C E] {v} {a : Chars (K v)ˣ C → E}, Approx (U v ∩ W v) a →
      ContinuousWithinAt (fun ψ : Chars G C => a (ψ.comp (loc v))) (goods C β loc) χ := fun {_ _ _ v _} k =>
    (k.tendsto (nb.mono fun _ m => m v) (nb.self_of_nhds v) fun u => (Polydisc.cont (loc v u)).tendsto χ).mono_left nhdsWithin_le_nhds
  obtain ⟨g, hg, g0, k⟩ := spread (U := fun v => U v ∩ W v) hp Z' (fun v => (hW v).mono Set.inter_subset_right) nb.self_of_nhds o (fun v i => .range fun σ => sec v i (B v i σ))
    (fun v i => Set.forall_mem_range.2 fun _ => (hsec v i _).mono Set.inter_subset_right) (fun v i => by simp only [← Set.range_comp', e]; exact (B v i).span_eq)
    (ContinuousWithinAt · (goods C β loc) χ) continuousWithinAt_const (fun _ _ => .add)
    (fun _ _ _ _ a c e => ((ct a.approx).mul c).congr_of_eventuallyEq (nhdsWithin_le_nhds (nb.mono e)) (e χ nb.self_of_nhds)) fun s m => by
      choose τ e using m
      obtain rfl := funext e
      exact (iff _).2 ((t τ).mono_right (congrArg 𝓝 (ev Z _)).ge)
  have c := tendsto_finset_prod .univ fun v _ => ct (hg v)
  have n := Finset.prod_ne_zero_iff.2 fun v (_ : v ∈ Finset.univ) => g0 v
  refine (iff s).1 (ContinuousWithinAt.congr_of_eventuallyEq ((c.inv₀ n).smul (k s fun a => (hs a).mono Set.inter_subset_left)) ?_ ?_)
  exacts [(c.eventually_ne n).mono fun _ n => (inv_smul_smul₀ n _).symm, (inv_smul_smul₀ n _).symm]
end HartogsExtension₂

theorem exists_analytic (hp : p ≠ 2) (full : Blk.Full loc) (alt : ∀ χ δ, Alt (z χ δ))
    (h : ∀ r : ℝ, r < 1 → ∀ χ₀ ∈ ball C (units loc) r, (∀ v, Good (blk β loc χ₀ v)) → HasChart β loc z (ball C (units loc) r) χ₀) :
    ∃ z' : Chars G C → ∀ δ : Blocks N A K, Multi δ, IsAnalytic β loc z' ∧
      ∀ χ, (∀ v, Good (blk β loc χ v)) → z' χ (blk β loc χ) = z χ (blk β loc χ) := by
  classical
  choose Z aZ same lim using HartogsExtension₂.point hp full h alt
  have ext : ∀ (δ : Blocks N A K) (Z : Multi δ), Alt Z → ∃ z : ∀ δ : Blocks N A K, Multi δ, (∀ δ, Alt (z δ)) ∧ z δ = Z := fun δ Z a =>
    ⟨Function.update (z 1) δ Z, (Function.forall_update_iff (z 1) fun _ z => Alt z).2 ⟨a, fun δ _ => alt 1 δ⟩, Function.update_self ..⟩
  choose z' az ez using fun χ => ext _ (Z χ) (aZ χ)
  refine ⟨z', ⟨az, fun U hU δ m o => ?_⟩,
    fun χ x => (ez χ).trans (same χ x)⟩
  obtain ⟨W, hW, le, nb, ex⟩ := HartogsExtension₂.extend hp full h hU
  let Y := {χ : Chars G C | ∀ v, χ.comp (loc v) ∈ U v}
  have bc := fun v a => HartogsExtension₂.comp_mem_bh_of_unifLim (A := A) (Y := Y) (f := a) (hU v) fun _ y => y v
  obtain ⟨g, hg, g0, k⟩ := HartogsExtension₂.spread hp Z hU m o (fun v _ => {s | IsSec (monomials _ C) (W v) s}) (fun v _ _ k => IsSec.mono k (le v))
    (fun v i => Submodule.eq_top_iff'.2 fun x => Submodule.subset_span ((Blk.isFam_twist (hW v) (β v i) (.id _)).exists_sec hp (le v (m v)) (o v i).2 x))
    (fun f => ∃ a ∈ HartogsExtension₂.bh A Y, ∀ χ ∈ Y, (∀ v i, Off (HartogsExtension₂.fib β loc χ v i)) → a χ = f χ) ⟨0, zero_mem _, fun _ _ _ => rfl⟩
    (fun _ _ ⟨_, i, a⟩ ⟨_, j, b⟩ => ⟨_, add_mem i j, fun χ y o => by simp [a χ y o, b χ y o]⟩)
    (fun v a _ _ i ⟨_, j, b⟩ e => ⟨_, mul_mem (bc v a i) j, fun χ y o => by simp [b χ y o, e χ y]⟩) fun s hs => (ex s hs).imp fun F => And.imp_right fun t χ y o =>
      let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
      tendsto_nhds_unique' ((HartogsExtension₂.thin β loc hp full).neBot χ) (t χ y) (lim χ o W (nb χ y) s hs)
  have : ∀ v, ∃ d : Chars (K v)ˣ C → C, Approx (U v) d ∧ d (δ v) ≠ 0 ∧ ∀ ψ ∈ U v, d ψ ≠ 0 → ∀ i, Off (twist (β v i) (.id _) ψ) := fun v => by
    choose d hd d0 k using fun i => HartogsExtension₂.exists_off hp (Blk.isFam_twist (hU v) (β v i) (.id _)) (m v) (o v i)
    exact ⟨_, (UnifLim.prod (hU v).unif .univ fun i _ => hd i).approx, Finset.prod_ne_zero_iff.2 fun i _ => d0 i, fun ψ m n i => k i ψ m (Finset.prod_ne_zero_iff.1 n i (Finset.mem_univ i))⟩
  choose d hd d0 off using this
  refine ⟨fun v ψ => d v ψ * g v ψ, fun v => ⟨(hd v).mul (hU v) (hg v), mul_ne_zero (d0 v) (g0 v), fun ψ m n => off v ψ m (left_ne_zero_of_mul n)⟩, fun s hs => ?_⟩
  obtain ⟨a, i, e⟩ := k s hs
  obtain ⟨hol, M, bd⟩ := mul_mem (prod_mem (t := .univ) fun v _ => bc v (fun ψ => algebraMap C A (d v ψ)) ((hd v).unif.map (algebraMapCLM C A))) i
  refine ⟨_, M, hol, fun χ y => ⟨bd χ y, ?_⟩⟩
  simp only [Pi.mul_apply, Finset.prod_apply, ← map_prod, ← Algebra.smul_def, Finset.prod_mul_distrib, mul_smul]
  by_cases n : ∏ v, d v (χ.comp (loc v)) = 0
  · rw [n, zero_smul, zero_smul]
  · rw [e χ y fun v => off v _ (y v) (Finset.prod_ne_zero_iff.1 n v (Finset.mem_univ v))]; simp only [HartogsExtension₂.val, ← ez]; rfl

end ArtinSoluble.L.Multivectors.MultivectorExtension
