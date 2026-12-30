import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Extension.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.HartogsCylinder
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.ArtinianPolynomials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.Tori
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.DiscIdentityTheorem
namespace ArtinSoluble.L.Multivectors.MultivectorExtension.HartogsExtension₂
open Filter Topology Chars Polydisc Function
open Blk (H twist IsSec Off)
set_option linter.unusedSectionVars false

theorem update_induction_on_coordinates {ι : Type} [Finite ι] [DecidableEq ι] {E : ι → Type} {P : (∀ i, E i) → Prop} (S : ∀ i, Set (E i)) (t : ∀ i, E i) (base : ∀ s, (∀ i, s i ∈ S i) → P s)
    (step : ∀ s i, (∀ x ∈ S i, P (update s i x)) → P (update s i (t i))) : P t := by
  have := Fintype.ofFinite ι
  suffices ∀ (I : Finset ι) (s : ∀ i, E i), (∀ i ∉ I, s i ∈ S i) → P (I.piecewise t s) by simpa using this .univ t (by simp)
  intro I
  induction I using Finset.induction with
  | empty => simpa using base
  | insert i I n ih =>
    intro s h
    rw [Finset.piecewise_insert]
    refine step _ i fun x m => ?_
    rw [Finset.update_piecewise_of_notMem _ _ _ n]
    exact ih _ ((forall_update_iff s fun j x => j ∉ I → x ∈ S j).2 ⟨fun _ => m, fun j a b => h j (by simp [a, b])⟩)

variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G X : Type} [CommGroup G] [TopologicalSpace G] [NontriviallyNormedField C] [NormedCommRing A] [NormedAlgebra C A]

variable (A) in
def bh (Y : Set (Chars G C)) : Subalgebra A (Chars G C → A) where
  carrier := {f | HolIn Y f ∧ ∃ M : ℝ, ∀ χ ∈ Y, ‖f χ‖ ≤ M}
  add_mem' := fun ⟨a, _, b⟩ ⟨c, _, d⟩ => ⟨fun U h l => (a U h l).add (c U h l), _, fun χ m => norm_add_le_of_le (b χ m) (d χ m)⟩
  mul_mem' := fun ⟨a, _, b⟩ ⟨c, _, d⟩ => ⟨fun U h l => (a U h l).mul h (c U h l), _, fun χ m => norm_mul_le_of_le (b χ m) (d χ m)⟩
  algebraMap_mem' a := ⟨fun _ _ _ => .const a, ‖a‖, fun _ _ => le_rfl⟩

theorem comp_mem_bh_of_unifLim [CommGroup X] [TopologicalSpace X] {U : Set (Chars X C)} (hU : Affinoid U) {φ : X →ₜ* G} {Y : Set (Chars G C)} (le : ∀ χ ∈ Y, χ.comp φ ∈ U)
    {f : Chars X C → A} (h : UnifLim (monomials X C) U f) : (fun χ => f (χ.comp φ)) ∈ bh A Y :=
  ⟨fun _ k l => by simpa using h.approx.affine k 1 φ fun χ m => by simpa using le χ (l m), (h.bdd hU.unif).imp fun _ k χ m => k _ (le χ m)⟩

variable [IsFiniteZpModule p G] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [FiniteDimensional C A] [IsLocalRing A] [IsScalarTower (PadicAlgCl p) C A]

section
variable {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {M : Submonoid (X → C)} {U : Set X} {δ : X → Kˣ →ₜ* Aˣ} {x₀ : X}

theorem exists_scalar (hM : UnifLim.Bdd M U) {u : X → A} (h : UnifLim M U u) (un : IsUnit (u x₀)) :
    ∃ (g : X → C) (w : X → A), UnifLim M U g ∧ UnifLim M U w ∧ g x₀ ≠ 0 ∧ ∀ x, algebraMap C A (g x) = w x * u x := by
  obtain ⟨f, hf⟩ := Blk.Red.exists_res C A
  have := IsArtinianRing.of_finite C A
  obtain ⟨n, z⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal A).1 this
  have r : UnifLim M U fun x => f (u x) := h.map f.toLinearMap.toContinuousLinearMap
  have r' : UnifLim M U fun x => algebraMap C A (f (u x)) := r.map (algebraMapCLM C A)
  refine ⟨_, _, r.pow hM n, .sum (.range n) fun i _ => (r'.pow hM i).mul hM ((r'.sub h).pow hM (n - 1 - i)), pow_ne_zero n ((hf _).1 un), fun x => ?_⟩
  have : (algebraMap C A (f (u x)) - u x) ^ n = 0 := z.le (Ideal.pow_mem_pow (by simp [hf]) n)
  simpa [this] using (geom_sum₂_mul (algebraMap C A (f (u x))) (algebraMap C A (f (u x)) - u x) n).symm

theorem exists_off (hp : p ≠ 2) (h : Blk.IsFam M U δ) (m : x₀ ∈ U) (o : Off (δ x₀)) : ∃ g : X → C, UnifLim M U g ∧ g x₀ ≠ 0 ∧ ∀ x ∈ U, g x ≠ 0 → Off (δ x) := by
  obtain ⟨R, η, u⟩ := h.exists_fn ⟨_, m⟩
  obtain ⟨f, hf⟩ := Blk.Red.exists_res C A
  obtain ⟨n, g, _, _, -, k⟩ := Blk.exists_charts hp η
  have k := fun x m => (k A _ _ (u x m) (R.lin x)).1
  obtain ⟨i, un⟩ : ∃ i, IsUnit (R.ev x₀ (g i)) := by_contra fun n => (IsLocalRing.maximalIdeal.isMaximal A).ne_top
    (top_unique (((k _ m).1 o).ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 (not_exists.1 n)))))
  exact ⟨_, (R.hol (g i)).map f.toLinearMap.toContinuousLinearMap, (hf _).1 un, fun x m n => (k x m).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) ((hf _).2 n))⟩

theorem nakayama (hp : p ≠ 2) (m : x₀ ∈ U) (o : Off (δ x₀)) (Q : AddSubmonoid (∀ x, H (δ x))) (smul : ∀ a : X → A, UnifLim M U a → ∀ s ∈ Q, (fun x => a x • s x) ∈ Q)
    (cancel : ∀ g : X → C, UnifLim M U g → g x₀ ≠ 0 → ∀ s ∈ Q, ∀ t : ∀ x, H (δ x), (∀ x ∈ U, algebraMap C A (g x) • t x = s x) → t ∈ Q)
    {S : Set (∀ x, H (δ x))} (hS : ∀ s ∈ S, IsSec M U s) (sp : Submodule.span A ((· x₀) '' S) = ⊤) (le : ∀ s ∈ S, s ∈ Q) {t} (ht : IsSec M U t) : t ∈ Q := by
  classical
  have hM := ht.isFam.bdd
  obtain ⟨g, b, L, hg, g0, hb, hL, e⟩ := Blk.Red.exists_chart hp ht.isFam m o
  suffices ∀ σ, b σ ∈ Q from cancel g hg g0 _ (sum_mem (t := .univ) fun σ _ => smul _ (hL σ t ht) _ (this σ)) t fun x m => by rw [e x m, Finset.sum_apply]
  have : ∀ v ∈ Submodule.span A ((· x₀) '' S), ∃ c ∈ Q, IsSec M U c ∧ c x₀ = v := fun v i => by
    induction i using Submodule.span_induction with
    | mem _ i => exact i.imp fun s i => ⟨le s i.1, hS s i.1, i.2⟩
    | zero => exact ⟨0, zero_mem _, ht.isFam.isSec_zero, rfl⟩
    | add _ _ _ _ a b => obtain ⟨s, i, a, rfl⟩ := a; obtain ⟨t, j, b, rfl⟩ := b; exact ⟨_, add_mem i j, a.add b, rfl⟩
    | smul c _ _ a => obtain ⟨s, i, a, rfl⟩ := a; exact ⟨_, smul _ (.const c) s i, a.smul (.const c), rfl⟩
  choose c cQ hc c0 using fun σ => this (-b σ x₀) (sp.ge trivial)
  let T := fun x => (Matrix.of fun σ τ => L τ x (b σ x + c σ x)) - g x • (1 : Matrix (Emb p K) (Emb p K) A)
  have hT : ∀ σ τ, UnifLim M U (T · σ τ) := fun σ τ => (hL τ _ ((hb σ).add (hc σ))).sub (hg.smul hM (.const _))
  have eT : ∀ x ∈ U, ∀ σ, algebraMap C A (g x) • c σ x = ∑ τ, T x σ τ • b τ x := fun x m σ => by
    simp only [T, Matrix.sub_apply, Matrix.of_apply, sub_smul, Finset.sum_sub_distrib, ← e x m]
    simp [Matrix.one_apply, ← Algebra.algebraMap_eq_smul_one (A := A)]
  have un : IsUnit (T x₀).det := (Matrix.isUnit_iff_isUnit_det _).1 (by
    convert (g0.isUnit.map (algebraMap C (Matrix (Emb p K) (Emb p K) A))).neg
    ext; simp [T, c0, Algebra.algebraMap_eq_smul_one])
  clear_value T
  have det : ∀ T : X → Matrix (Emb p K) (Emb p K) A, (∀ σ τ, UnifLim M U (T · σ τ)) → UnifLim M U fun x => (T x).det := fun T h => by
    simp only [Matrix.det_apply']; exact .sum _ fun _ _ => .mul hM (.const _) (.prod hM _ fun _ _ => h _ _)
  have adj : ∀ σ τ, UnifLim M U fun x => (T x).adjugate σ τ := fun σ τ => by
    simp only [Matrix.adjugate_apply]
    exact det _ fun i j => by simp only [Matrix.updateRow_apply]; split; exacts [.const _, hT i j]
  obtain ⟨d, w, hd, hw, d0, ed⟩ := exists_scalar (x₀ := x₀) hM (det T hT) un
  refine fun σ => cancel d hd d0 _ (smul w hw _ (sum_mem (t := .univ) fun τ _ => smul _ (adj σ τ) _ (smul (fun x => algebraMap C A (g x)) (hg.map (algebraMapCLM C A)) _ (cQ τ)))) _ fun x m => ?_
  rw [ed, mul_smul]; refine congrArg (w x • ·) ?_
  simp only [Finset.sum_apply, eT x m]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.one_apply]

theorem exists_sep (hp : p ≠ 2) {φ : Kˣ →ₜ* G} (full : ∀ l : Kˣ →ₜ* Multiplicative ℚ_[p], ∃ L : G →ₜ* Multiplicative ℚ_[p], ∀ u, L (φ u) = l u) :
    ∃ a b, Polydisc.Sep C (φ a) (φ b) ∧ Polydisc.Sep C (φ b) (φ a) := by
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have ex {a b : G} (l m : G →ₜ* Multiplicative ℚ_[p]) (h : (l b).toAdd * (m a).toAdd ≠ (l a).toAdd * (m b).toAdd) : Polydisc.Sep C a b := by
    obtain ⟨η, k⟩ := Chars.exists_char_padicLog_eq (l := fun g => algebraMap ℚ_[p] C ((l g).toAdd * (m a).toAdd - (l a).toAdd * (m g).toAdd))
      ((continuous_algebraMap _ _).comp (((continuous_toAdd.comp l.continuous).mul continuous_const).sub
        (continuous_const.mul (continuous_toAdd.comp m.continuous)))) fun _ _ => by simp; ring
    refine ⟨η, (k a).2 (by simp), fun f => ?_⟩
    obtain ⟨n, n0, e⟩ := f.exists_pow_eq_one
    have := (k (b ^ n)).1
    rw [map_pow, e, ← map_one η, (k 1).1, (algebraMap ℚ_[p] C).injective.eq_iff] at this
    simp only [map_one, map_pow, toAdd_one, toAdd_pow] at this
    exact h (mul_left_cancel₀ (Nat.cast_ne_zero.2 n0.ne') (by linear_combination -this))
  obtain ⟨o, ρ, e, e0, op, ρp, -, ρu⟩ := Blk.Red.exists_retr K
  obtain ⟨lg, u, n1, one⟩ : ∃ (lg : Kˣ →ₜ* Multiplicative ℤ_[p]) (u : Kˣ), ‖(u : K)‖ = 1 ∧ (lg u).toAdd = 1 := by
    obtain ⟨U⟩ := ArtinSoluble.C.Rec.LF.nonempty_unif p K
    obtain ⟨O⟩ := Blk.BlockVolumeForm.nonempty_ord (ϖ := .mk0 _ U.ne) U.lt.ne fun u : Kˣ => ArtinSoluble.C.Rec.LF.exists_zpow U.ne U.lt U.max u.ne_zero
    obtain ⟨lg, u, _, m, -, e, -⟩ := Blk.BlockVolumeForm.exists_logNorm_hom hp O
    have m : ‖(u : K) - 1‖ < ‖(1 : K)‖ := lt_of_lt_of_eq m norm_one.symm
    exact ⟨lg, u, by rw [← sub_add_cancel (u : K) 1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm m.ne, max_eq_right m.le, norm_one], e⟩
  obtain ⟨l, el⟩ := full o
  obtain ⟨m, em⟩ : ∃ m : G →ₜ* Multiplicative ℚ_[p], ∀ u, (m (φ u)).toAdd = (lg (ρ u)).toAdd :=
    full (.comp ⟨PadicInt.Coe.ringHom.toAddMonoidHom.toMultiplicative, continuous_subtype_val⟩ (lg.comp ρ))
  have : (l (φ Blk.primeUnit₂)).toAdd * (m (φ u)).toAdd ≠ (l (φ u)).toAdd * (m (φ Blk.primeUnit₂)).toAdd := by simp [el, em, ρp, ρu u n1, one, e0, op]
  exact ⟨_, _, ex l m this, ex l m this.symm⟩

theorem thin_off (η : Kˣ →ₜ* Aˣ) {φ : Kˣ →ₜ* G} {a b} (sep : Polydisc.Sep C (φ a) (φ b) ∧ Polydisc.Sep C (φ b) (φ a)) : Thin {χ : Chars G C | Off (twist η φ χ)} := fun U hU => by
  rcases U.eq_empty_or_nonempty with rfl | ne
  · exact ⟨∅, by simp⟩
  obtain ⟨R, δ, u⟩ := (Blk.isFam_twist hU η φ).exists_fn ne
  obtain ⟨f, hf⟩ := Blk.Red.exists_res C A
  let val := fun (κ : Kˣ → PadicAlgCl p) a => algebraMap _ C (κ a) / f (η a)
  have eq : ∀ {χ : Chars G C} {κ}, ¬ Blk.Avoids (twist η φ χ) κ → ∀ a, (χ (φ a) : C) = val κ a := fun n a =>
    eq_div_of_mul_eq ((hf _).1 (Units.isUnit _)) (by simpa [hf, IsScalarTower.algebraMap_apply (PadicAlgCl p) C A, sub_eq_zero, mul_comm] using mt (Blk.Avoids.of_isUnit (u := a)) n)
  have fin := Blk.finite_collisions δ
  refine ⟨_, ((fin.image fun m u => Blk.mono m u).union (fin.image fun m u => Blk.mono m u * Blk.absK u)).image fun κ => ((φ a, val κ a), φ b, val κ b),
    Set.forall_mem_image.2 fun _ _ => sep, fun χ i n => ?_⟩
  simp only [Set.mem_setOf, Off, Blk.AvoidsH0Collisions, Blk.AvoidsH2Collisions, not_and_or, not_forall] at n
  obtain ⟨m, h, n⟩ | ⟨m, h, n⟩ := n
  · exact ⟨_, ⟨_, .inl ⟨m, .inl ⟨h, fun k => n (k.map (u χ i) (R.lin χ))⟩, rfl⟩, rfl⟩, eq n a, eq n b⟩
  · exact ⟨_, ⟨_, .inr ⟨m, .inr ⟨h, fun k => n (k.map (u χ i) (R.lin χ))⟩, rfl⟩, rfl⟩, eq n a, eq n b⟩
end

variable {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)] (β : Blocks N A K) (loc : ∀ v, (K v)ˣ →ₜ* G)

variable (C) in
def goods : Set (Chars G C) := {χ | ∀ v, Good (blk β loc χ v)}

theorem thin (hp : p ≠ 2) (full : Blk.Full loc) : Thin (goods C β loc) := by
  classical
  refine .of_forall (Z := fun v => {χ | Good (blk β loc χ v)}) (fun v => ?_) fun _ => id
  obtain ⟨a, b, sep⟩ := exists_sep (C := C) (φ := loc v) hp fun l => (full (Pi.mulSingle v l)).imp fun _ h => by simpa using h v
  have pw : ∀ {a b : G} {n}, n ≠ 0 → Polydisc.Sep C a b → Polydisc.Sep C (a ^ n) (b ^ n) := fun n ⟨η, x, y⟩ => ⟨η, by simp [x, y, n]⟩
  obtain ⟨φ, e⟩ : ∃ φ : ℕ → (K v)ˣ →ₜ* G, ∀ n u, φ n u = loc v u ^ n := ⟨fun n => .comp ⟨powMonoidHom n, continuous_pow n⟩ (loc v), fun _ _ => rfl⟩
  obtain ⟨B, good⟩ : ∃ B, ∀ δ : Fin N → (K v)ˣ →ₜ* Aˣ, ((∀ i, Off (δ i)) ∧ ∀ k : Fin N → ℕ, k ≠ 0 → (∀ i, k i ≤ B) → Blk.AvoidsH2Collisions (∏ i, δ i ^ k i)) → Good δ := ⟨_, fun _ h => And.intro h.1 h.2⟩
  refine .of_forall (Z := Sum.elim (fun i => {χ | Off (twist (β v i) (loc v) χ)})
    fun k : Set.Ioc (0 : Fin N → ℕ) fun _ => B => {χ | Off (twist (∏ i, β v i ^ k.1 i) (φ (∑ i, k.1 i)) χ)}) ?_ fun χ h => good _ ⟨fun i => h (.inl i), fun k n le => ?_⟩
  · rintro (i | k)
    · exact thin_off _ sep
    · have n : ∑ i, k.1 i ≠ 0 := (Fintype.sum_pos k.2.1).ne'
      exact thin_off (a := a) (b := b) _ (by simpa only [e] using sep.imp (pw n) (pw n))
  convert (h (.inr ⟨k, bot_lt_iff_ne_bot.2 n, le⟩)).2
  ext u
  let ev : ((K v)ˣ →ₜ* Aˣ) →* A := ⟨⟨fun δ => δ u, rfl⟩, fun _ _ => rfl⟩
  have : ∀ η φ, ev (twist η φ χ) = ev η * algebraMap C A (χ (φ u)) := fun _ _ => rfl
  change ev (∏ i, twist (β v i) (loc v) χ ^ k i) = ev (twist (∏ i, β v i ^ k i) (φ (∑ i, k i)) χ)
  simp [this, e, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem affinoid_image {r : ℝ} (lt : r < 1) (v) : Affinoid ((·.comp (loc v)) '' ball C (units loc) r) := by
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  refine ⟨fun u => ⟨1, Set.forall_mem_image.2 fun χ _ => (Chars.norm_eq_one χ _).le⟩, fun ε hε => ?_⟩
  let D := (Subgroup.closure (units loc)).topologicalClosure
  have : IsFiniteZpModule p D := .subgroup _ (Subgroup.isClosed_topologicalClosure _)
  have := (affinoid_ball (C := C) (G := D) lt).equi ε hε
  rw [nhds_subtype, eventually_comap] at this
  filter_upwards [((loc v).continuous.tendsto' 1 1 (map_one (loc v))).eventually this,
    ((IsUltrametricDist.isOpen_sphere (0 : K v) one_ne_zero).preimage Units.continuous_val).mem_nhds (x := 1) (mem_sphere_zero_iff_norm.2 norm_one)]
  rintro u k n _ ⟨χ, m, rfl⟩
  have un : loc v u ∈ units loc := ⟨v, u, mem_sphere_zero_iff_norm.1 n, rfl⟩
  exact k ⟨_, subset_closure (Subgroup.subset_closure un)⟩ rfl (χ.comp ⟨D.subtype, continuous_subtype_val⟩) fun x _ => (ball_closure ((norm_nonneg _).trans (m _ un)) lt).ge m x.1 x.2

theorem small {U : ∀ v, Set (Chars (K v)ˣ C)} (hU : ∀ v, Affinoid (U v)) : ∀ x ∈ units loc, Polydisc.Small {χ : Chars G C | ∀ v, χ.comp (loc v) ∈ U v} x := by
  rintro _ ⟨v, u, n, rfl⟩
  have := FiniteDimensional.proper ℚ_[p] (K v)
  let f := unitSphereToUnits (K v)
  have c : Continuous f := Units.isEmbedding_val₀.continuous_iff.2 continuous_subtype_val
  obtain ⟨x, rfl⟩ : ∃ x, f x = u := ⟨⟨u, mem_sphere_zero_iff_norm.2 n⟩, Units.ext rfl⟩
  obtain ⟨m, k, m0⟩ := (((mapClusterPt_one_atTop_pow x).frequently ((c.tendsto' 1 1 f.map_one).eventually ((hU v).equi 2⁻¹ (by norm_num)))).and_eventually (eventually_ne_atTop 0)).exists
  exact ⟨m, m0, fun χ i => by simpa using k _ (i v)⟩

end ArtinSoluble.L.Multivectors.MultivectorExtension.HartogsExtension₂
