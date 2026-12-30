import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.UniversalCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SectionAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.LocalHolomorphy
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HolomorphicSections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.ConeExponentials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
open Filter Topology
open scoped Matrix
noncomputable section
open ArtinSoluble.L.Chars in
theorem ArtinSoluble.L.Edge.unifLim_iff {p c : ℕ} [Fact p.Prime] [NeZero c] {G C V : Type} [CommGroup G] [TopologicalSpace G] [NormedField C]
    [NormedAddCommGroup V] [NormedSpace C V] (E : Edge p G) {f : Chars G C → V} (U : Set (Chars G C)) :
    (∀ ε > 0, ∃ (a : G →₀ V) (k : ℕ), ∀ χ ∈ U ∩ E.nearSet C c, ‖f χ - (E.t χ ^ k)⁻¹ • poly a χ‖ ≤ ε) ↔
      UnifLim (E.laurent C) (U ∩ E.nearSet C c) f := by
  refine forall₂_congr fun ε _ => ⟨?_, ?_⟩
  · rintro ⟨a, k, h⟩
    refine ⟨_, ?_, h⟩
    clear h
    induction a using Finsupp.induction_linear with
    | zero => simpa using IsComb.single (E.laurent C).one_mem (0 : V)
    | add _ _ a b => simpa using a.add b
    | single g v => simpa [mul_smul] using IsComb.single (M := E.laurent C) ⟨g, k, rfl⟩ v
  rintro ⟨g, hg, h⟩
  suffices ∀ᶠ k in atTop, ∃ a, ∀ χ, E.t χ ≠ 0 → (E.t χ ^ k)⁻¹ • poly a χ = g χ from
    let ⟨k, a, e⟩ := this.exists; ⟨a, k, fun χ hχ => by rw [e χ (E.t_ne_zero hχ.2)]; exact h χ hχ⟩
  clear h
  induction hg with
  | add _ _ a b => exact (a.and b).mono fun k ⟨⟨a, ha⟩, b, hb⟩ => ⟨a + b, fun χ h => by simp [ha χ h, hb χ h]⟩
  | single h v =>
    obtain ⟨g, k, rfl⟩ := h
    have (j : ℕ) (g : G) : ∃ a, ∀ χ : Chars G C, poly a χ = (E.t χ ^ j * χ g) • v := by
      induction j generalizing g v with
      | zero => exact ⟨.single g v, by simp⟩
      | succ j ih =>
        choose a ha using ih
        exact ⟨a v (E.γ * g) + a (-v) g, fun χ => by simp only [poly_add, ha, t, map_mul, Units.val_mul]; module⟩
    refine (eventually_ge_atTop k).mono fun j hj => (this (j - k) g).imp fun a ha χ h => ?_
    rw [ha, smul_smul, pow_sub₀ _ h hj, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ h)]

namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {K' : PField p} [FiniteDimensional ℚ_[p] K'] {X Y C A A' G ι : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedAlgebra C A] [IsScalarTower (PadicAlgCl p) C A]
  [NormedCommRing A'] [NormedAlgebra (PadicAlgCl p) A'] [NormOneClass A'] [IsUltrametricDist A'] [CompleteSpace A']
  [NormedAlgebra C A'] [IsScalarTower (PadicAlgCl p) C A']
  {M : Submonoid (X → C)} {U : Set X} {F : Frame K} {σ : Emb p K} {k : Emb p K → ℕ} [CommGroup G] [TopologicalSpace G]

section
variable {δ δ' : X → Kˣ →ₜ* Aˣ} {s t : ∀ x, H (δ x)}

theorem isFam_twist {U : Set (Chars G C)} (h : Chars.Affinoid U) (η : Kˣ →ₜ* Aˣ) (φ : Kˣ →ₜ* G) :
    IsFam (Chars.monomials G C) U (twist η φ) := by
  refine ⟨h.unif, fun u => ((Chars.Approx.apply (φ u)).unif.smul h.unif (.const (η u : A))).congr fun _ _ => by simp [Algebra.smul_def, mul_comm], fun ε hε => ?_⟩
  have e := lt_min hε one_pos
  filter_upwards [((map_continuous φ).tendsto' 1 1 (map_one φ)).eventually (h.equi _ e),
    ((Units.continuous_val.comp (map_continuous η)).tendsto' 1 1 (by simp)).eventually (eventually_norm_sub_lt _ e)] with u a b χ hχ
  refine (Pow.mul_sub_one_le (y := algebraMap C A (χ (φ u))) (min_le_right ..) b.le ?_).trans (min_le_left ..)
  rw [← (algebraMap C A).map_one, ← map_sub, norm_algebraMap']; exact a χ hχ

theorem IsFam.isSec_zero (h : IsFam M U δ) : IsSec M U fun x => (0 : H (δ x)) := by
  obtain rfl | ne := U.eq_empty_or_nonempty
  · exact isSec_empty _
  obtain ⟨R, η, u⟩ := h.exists_fn ne
  exact u.isSec 0 fun _ _ => map_zero _
theorem IsFam.mul (h : IsFam M U δ) {f : Kˣ → A} (hf : Continuous f) (e : ∀ x u, (δ' x u : A) = δ x u * f u) : IsFam M U δ' := by
  refine ⟨h.bdd, fun u => by simpa only [e] using (h.hol u).mul h.bdd (.const (f u)), fun ε hε => ?_⟩
  have l := lt_min hε one_pos
  filter_upwards [h.equi _ l, (hf.tendsto 1).eventually (eventually_norm_sub_lt _ l)] with u a b x hx
  rw [← show 1 = f 1 by simpa using e x 1] at b
  exact e x u ▸ (Pow.mul_sub_one_le (min_le_right ..) (a x hx) b.le).trans (min_le_left ..)
theorem IsFam.of_mono (h : IsFam M U δ) (m) (e : ∀ x u, (δ' x u : A) = δ x u * algebraMap _ A (mono m u)) : IsFam M U δ' :=
  h.mul ((continuous_algebraMap _ A).comp (continuous_finsetProd .univ fun σ _ =>
    ((LocalCharacterWeights.continuous_emb σ).comp Units.continuous_val).zpow₀ (m σ) (by simp))) e
theorem Fn.IsUniversalCharacter₂.exists_up {R : Fn p A M U} {η} (u : R.IsUniversalCharacter₂ η δ) (e : ∀ x, Shift k (δ' x) (δ x)) : ∃ η', Shift k η' η ∧ R.IsUniversalCharacter₂ η' δ' :=
  (SecAux.exists_up η k).imp fun _ h => ⟨h, fun x hx => ⟨R.isHom x, fun v => by rw [h v, e x v, map_mul, R.lin, (u x hx).eq]⟩⟩

namespace IsSec
theorem isFam (h : IsSec M U s) : IsFam M U δ := by
  obtain ⟨S, _, _, _, _, _, e, B, η, c, b, he, h⟩ := h
  choose l n k _ using h
  refine ⟨b, fun u => (he _).congr fun x hx => (k x hx).eq u, fun ε hε => ?_⟩
  filter_upwards [((((Units.continuous_val.comp (map_continuous η)).tendsto 1).sub_const 1).norm.const_mul B).eventually_le_const
    (u := ε) (by simpa)] with u h x hx
  simpa [(k x hx).eq] using (n x hx _).trans h
theorem exists_fn (h : IsSec M U s) (ne : U.Nonempty) :
    ∃ (R : Fn p A M U) (η : Kˣ →ₜ* R.Rˣ) (u : R.IsUniversalCharacter₂ η δ) (c : H η), ∀ x hx, (u x hx).map c = s x :=
  let ⟨R, η, u⟩ := h.isFam.exists_fn ne; ⟨R, η, u, u.exists_cls h⟩
theorem congr (h : IsSec M U s) (e : ∀ x ∈ U, s x = t x) : IsSec M U t := by
  obtain rfl | ne := U.eq_empty_or_nonempty
  · exact isSec_empty _
  obtain ⟨R, ξ, u, c, hc⟩ := h.exists_fn ne
  exact u.isSec c fun x hx => (hc x hx).trans (e x hx)
theorem mono {V : Set X} (h : IsSec M U s) (e : V ⊆ U) : IsSec M V s := by
  obtain ⟨S, i1, i2, i3, i4, i5, f, B, η, c, b, he, h⟩ := h
  exact ⟨S, i1, i2, i3, i4, i5, f, B, η, c, fun m hm => (b m hm).imp fun _ h x hx => h x (e hx), fun r => (he r).mono e, fun x hx => h x (e hx)⟩
theorem add (h : IsSec M U s) (k : IsSec M U t) : IsSec M U fun x => s x + t x := by
  obtain rfl | ne := U.eq_empty_or_nonempty
  · exact isSec_empty _
  obtain ⟨R, ξ, u, c, hc⟩ := h.exists_fn ne
  obtain ⟨d, hd⟩ := u.exists_cls k
  exact u.isSec (c + d) fun x hx => by rw [map_add, hc x hx, hd x hx]
theorem _root_.ArtinSoluble.L.Blk.IsFam.isSec_sum (h : IsFam M U δ) (I : Finset ι) {s : ι → ∀ x, H (δ x)} (hs : ∀ i ∈ I, IsSec M U (s i)) :
    IsSec M U fun x => ∑ i ∈ I, s i x :=
  (Finset.sum_induction s (IsSec M U) (fun _ _ a b => a.add b) h.isSec_zero hs).congr fun _ _ => Finset.sum_apply ..
theorem smul {g : X → A} (k : UnifLim M U g) (h : IsSec M U s) : IsSec M U fun x => g x • s x := by
  obtain rfl | ne := U.eq_empty_or_nonempty
  · exact isSec_empty _
  obtain ⟨R, ξ, u, c, hc⟩ := h.exists_fn ne
  obtain ⟨r, hr⟩ := R.surj k
  exact u.isSec (r • c) fun x hx => by rw [map_smulₛₗ, hc x hx, hr x hx]
theorem comp {M' : Submonoid (Y → C)} {U' : Set Y} (hM : UnifLim.Bdd M' U') (h : IsSec M U s) (φ : Y → X) (hU : Set.MapsTo φ U' U)
    (hφ : ∀ m ∈ M, UnifLim M' U' fun y => m (φ y)) : IsSec M' U' fun y => s (φ y) := by
  obtain ⟨S, i1, i2, i3, i4, i5, f, B, η, c, b, he, h⟩ := h
  exact ⟨S, i1, i2, i3, i4, i5, fun y => f (φ y), B, η, c, hM, fun r => (he r).comp hM φ hU hφ, fun y hy => h _ (hU hy)⟩
theorem map (h : IsSec M U s) (f : A →ₐ[C] A') {η : X → Kˣ →ₜ* A'ˣ} (e : ∀ x, Spec (f : A →+* A') (δ x) (η x)) :
    IsSec M U fun x => (e x).map (s x) := by
  obtain rfl | ne := U.eq_empty_or_nonempty
  · exact isSec_empty _
  obtain ⟨R, ξ, u, c, hc⟩ := h.exists_fn ne
  have cf : Continuous f := (e ne.some).hom.cont
  obtain ⟨B, B0, hB⟩ := SemilinearMapClass.bound_of_continuous (f.restrictScalars (PadicAlgCl p)) cf
  exact ⟨R.R, R.ring, R.alg, R.one, R.ultra, R.complete, fun x => (f : A →+* A').comp (R.ev x), B, ξ, c, R.bdd,
    fun r => (R.hol r).map ⟨f.toLinearMap, cf⟩, fun x hx => ⟨fun a => by simp, fun r => (hB (R.ev x r)).trans (by grw [R.le_norm]),
    (e x).comp (u x hx), by rw [← (e x).map_map (u x hx) _ fun _ => rfl, hc x hx]⟩⟩
theorem shift (h : IsSec M U s) (F : Frame K) (e : ∀ x, Shift k (δ x) (δ' x)) : IsSec M U fun x => F.shift (e x) (s x) := by
  obtain rfl | ne := U.eq_empty_or_nonempty
  · exact isSec_empty _
  obtain ⟨R, ξ, u, c, hc⟩ := h.exists_fn ne
  obtain ⟨η, v⟩ := R.exists_is (h.isFam.of_mono (δ' := δ') (fun σ => -k σ) fun x u => by
    rw [e x u, mul_assoc, ← map_mul, Blk.mono, ← Finset.prod_mul_distrib]; simp)
  have q : Shift k ξ η := fun a => R.ext fun x hx => by rw [map_mul, R.lin, (u x hx).eq, (v x hx).eq, e x a]
  exact v.isSec (F.shift q c) fun x hx => by rw [F.map_shift _ (u x hx) (R.lin x) q (e x), hc x hx]
theorem pull (h : IsSec M U s) {η : X → K'ˣ →ₜ* Aˣ} {w} (e : ∀ x, Conj w (ofChar (δ x)) (ofChar (η x))) :
    IsSec M U fun x => (e x).pull (s x) := by
  obtain rfl | ne := U.eq_empty_or_nonempty
  · exact isSec_empty _
  obtain ⟨R, ξ, u, c, hc⟩ := h.exists_fn ne
  have m := (e ne.some).conj_mem
  have eq (x g) : (δ x (recip ⟨_, m g⟩) : A) = η x (recip g) := congrFun₂ ((e x).eq g) () ()
  obtain ⟨ζ, v⟩ := R.exists_is (δ := η) ⟨R.bdd, recip_surjective.forall.2 fun g => (h.isFam.hol _).congr fun x _ => eq x g, fun ε hε => by
    let f := recip.comp (e ne.some).mor.φ
    rw [← map_one (recip (K := K'))]
    exact isOpenMap_recip.nhds_le 1 ((((map_continuous f).tendsto' 1 1 (map_one f)).eventually (h.isFam.equi ε hε)).mono
      fun g h x hx => by rw [← eq]; exact h x hx)⟩
  have q : Conj w (ofChar ξ) (ofChar ζ) := ⟨m, fun g => Matrix.ext fun _ _ => R.ext fun x hx => by
    rw [ofChar_apply, ofChar_apply, (u x hx).eq, (v x hx).eq, eq]⟩
  exact v.isSec (q.pull c) fun x hx => by rw [← hc x hx]; exact (u x hx).over.map_pull (v x hx).over q (e x) c
end IsSec

variable (hp : p ≠ 2)
include hp

theorem IsFam.isSec_exp (h : IsFam M U δ) (F : Frame K) {n : ℕ} (w : ∀ x ∈ U, wt (δ x) σ = n) : IsSec M U fun x => F.exp (δ x) σ := by
  obtain rfl | n0 := n.eq_zero_or_pos
  · exact h.isSec_zero.congr fun x hx => (SecAux.exp_zero F hp (w x hx)).symm
  obtain rfl | ne := U.eq_empty_or_nonempty
  · exact isSec_empty _
  obtain ⟨R, η, u⟩ := h.exists_fn ne
  exact u.isSec _ fun x hx => F.map_exp hp _ (R.lin x) ⟨n, n0, R.ext fun x hx => by rw [← (u x hx).wt_eq (R.lin x), w x hx, map_natCast]⟩

theorem IsFam.exists_span (h : IsFam M U δ) : ∃ (N : ℕ) (s : Fin N → ∀ x, H (δ x)), (∀ i, IsSec M U (s i)) ∧
    ∀ x ∈ U, AvoidsH2Collisions (δ x) → Submodule.span A (Set.range (s · x)) = ⊤ := by
  obtain rfl | ne := U.eq_empty_or_nonempty
  · exact ⟨0, 0, by simp⟩
  obtain ⟨R, η, u⟩ := h.exists_fn ne
  obtain ⟨N, c, hc⟩ := SecAux.exists_span A hp η
  choose s hs e using u.exists_sec
  exact ⟨N, fun i => s (c i), fun _ => hs _, fun x hx o => by simpa only [e _ x hx] using hc _ _ (u x hx) (R.lin x) o⟩
theorem IsFam.exists_sec (h : IsFam M U δ) {x} (hx : x ∈ U) (o : AvoidsH2Collisions (δ x)) (v : H (δ x)) :
    ∃ s : ∀ x, H (δ x), IsSec M U s ∧ s x = v := by
  obtain ⟨N, s, hs, e⟩ := h.exists_span hp
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 ((e x hx o).ge (Submodule.mem_top (x := v)))
  exact ⟨_, h.isSec_sum .univ fun i _ => (hs i).smul (.const (a i)), ha⟩

theorem IsFam.exists_vol (h : IsFam M U δ) (B : Bd F) : ∃ (N : ℕ) (g : Fin N → X → A), (∀ i, UnifLim M U (g i)) ∧
    (∀ x ∈ U, Off (δ x) ↔ Ideal.span (Set.range (g · x)) = ⊤) ∧ ∀ s : Emb p K → ∀ x, H (δ x), (∀ σ, IsSec M U (s σ)) →
    ∀ i, ∃ v : X → A, UnifLim M U v ∧ ∀ x ∈ U, Off (δ x) → g i x * B.vol _ (s · x) = v x := by
  obtain rfl | ne := U.eq_empty_or_nonempty
  · exact ⟨0, 0, by simp⟩
  obtain ⟨R, η, u⟩ := h.exists_fn ne
  obtain ⟨N, g, _, _, -, hg⟩ := exists_charts hp η
  obtain ⟨N', g', v, hv⟩ := B.vol_mero η
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin N × Fin N')
  refine ⟨n, fun i x => R.ev x (g (e.symm i).1 * g' (e.symm i).2), fun _ => R.hol _, fun x hx => ?_, fun s hs i => ?_⟩
  · have : Ideal.span (.range fun i => R.ev x (g (e.symm i).1 * g' (e.symm i).2)) =
        Ideal.span (.range (R.ev x ∘ g)) * Ideal.span (.range (R.ev x ∘ g')) := by
      rw [Ideal.span_mul_span']; congr 1; ext; simp [Set.mem_mul, e.surjective.exists]
    have a := (hg A _ _ (u x hx) (R.lin x)).1
    rw [this]
    exact ⟨fun o => by rw [a.1 o, (hv (u x hx) (R.lin x) o.2).1, Ideal.mul_top],
      fun k => a.2 (top_unique (k.ge.trans (Ideal.mul_le_inf.trans inf_le_left)))⟩
  choose c hc using fun σ => u.exists_cls (hs σ)
  refine ⟨_, R.hol (g (e.symm i).1 * v (e.symm i).2 c), fun x hx o => ?_⟩
  simp only [map_mul, ← (hv (u x hx) (R.lin x) o.2).2, mul_assoc, Function.comp_def, hc _ x hx]

omit hp in
variable (C) in
theorem IsLocal.near_fn {E : Edge p G} {φ : Kˣ →ₜ* G} (h : IsLocal E φ) (η : Kˣ →ₜ* Aˣ) (c₀ : ℕ) : ∀ᶠ c in atTop,
    ∀ U ⊆ E.nearSet C (c + 1), Chars.Affinoid U → ∀ (R : Fn p A (E.laurent C) U) ξ, R.IsUniversalCharacter₂ ξ (twist η φ) → Near c₀ ξ := by
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨n, hn⟩ := StrictBoundaryNorm.near_twist (by simpa using (NeZero.ne (p : PadicAlgCl p)).isUnit.map (algebraMap _ A)) η c₀
  filter_upwards [E.eventually_near'.1 (h.strict C n),
    (Edge.HolNear.inv_sub_one (h.mem StrictBoundaryNorm.gen_lt) h.gen_ne (b := (1 : C)) (by simp)).eventually] with c st inv U hU a R ξ u
  obtain ⟨f, cf, hf⟩ := R.exists_hom (fun _ => .id A) .const fun ε hε => (tendsto_norm_zero.eventually_le_const hε).mono fun _ h _ _ => h
  obtain ⟨ζ, e⟩ : ∃ ζ : Kˣ →ₜ* R.Rˣ, ∀ d, (ξ d : R.R) = ζ d * f (η d) :=
    ⟨ξ / push f cf η, fun d => congrArg Units.val (div_mul_cancel (ξ d) (push f cf η d)).symm⟩
  have hζ (χ) (hχ : χ ∈ U) (d) : R.ev χ (ζ d - 1) = algebraMap C A (χ (φ d) - 1) := by
    simpa [e, hf _ χ hχ, mul_comm _ (η d : A)] using (u χ hχ).eq d
  obtain ⟨τ, hτ⟩ := R.surj (((inv.smul (.const (1 : A))).unif a).mono (Set.subset_inter le_rfl hU))
  replace hτ (χ) (hχ : χ ∈ U) : R.ev χ τ = algebraMap C A (tOf (χ.comp φ))⁻¹ := by simp [hτ χ hχ, Algebra.smul_def, StrictBoundaryNorm.tOf_eq]
  have key {χ} (hχ : χ ∈ U) {r x} (e : R.ev χ r = algebraMap C A x) (l : ‖x‖ ≤ ‖tOf (χ.comp φ)‖ ^ n) : ‖R.ev χ (τ ^ n * r)‖ ≤ 1 := by
    rw [map_mul, map_pow, e, hτ χ hχ, ← map_pow, ← map_mul, norm_algebraMap']
    simpa using inv_mul_le_one_of_le₀ l (by positivity)
  refine hn R.R f ζ ξ cf (fun d _ => e d) (StrictBoundaryNorm.near_of_norm (R.ext fun χ hχ => ?_)
    (R.norm_le fun χ hχ => key hχ (by simp) (st χ (hU hχ)).prime) fun d a b => R.norm_le fun χ hχ => key hχ (hζ χ hχ d) ((st χ (hU hχ)).ker d a b))
  rw [map_mul, StrictBoundaryNorm.tOf_eq, hζ χ hχ, hτ χ hχ, ← map_mul, map_one, ← (algebraMap C A).map_one]
  exact congrArg _ (inv_mul_cancel₀ (st χ (hU hχ)).scale.unit.ne_zero)

theorem IsLocal.holAt_coord {E : Edge p G} {φ : Kˣ →ₜ* G} (h : IsLocal E φ) (B : Bd₀ F) (η : Kˣ →ₜ* Aˣ) : ∃ c,
    ∀ U : Set (Chars G C), Chars.Affinoid U → ∀ s : ∀ χ, H (twist η φ χ), IsSec (Chars.monomials G C) U s →
    ∃ a : Emb p K → Chars G C → A, (∀ χ ∈ U ∩ E.nearSet C c, s χ = ∑ σ, a σ χ • B.h _ σ) ∧ ∀ σ, ∀ ε > 0,
      ∃ (b : G →₀ A) (k : ℕ), ∀ χ ∈ U ∩ E.nearSet C c, ‖a σ χ - (E.t χ ^ k)⁻¹ • Chars.poly b χ‖ ≤ ε := by
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨c, hc⟩ := (h.near_fn C η B.c).exists
  refine ⟨c + 1, fun U hU s hs => ?_⟩
  obtain e | ne := (U ∩ E.nearSet C (c + 1)).eq_empty_or_nonempty
  · rw [e]; simp
  obtain ⟨R, ξ, u, x, hx⟩ := (hs.comp (E.laurent_bdd hU) (fun χ => χ) Set.inter_subset_left
    (by rintro _ ⟨g, rfl⟩; exact ((Chars.Hol.apply g).holAt E (c + 1)).unif hU)).exists_fn ne
  have n := hc _ Set.inter_subset_right (hU.mono Set.inter_subset_left) R ξ u
  obtain ⟨b, hb⟩ := B.basis n
  refine ⟨fun σ χ => R.ev χ (b.repr x σ), fun χ hχ => ?_, fun σ => (E.unifLim_iff U).2 (R.hol _)⟩
  conv_lhs => rw [← hx χ hχ, ← b.sum_repr x]
  simp only [map_sum, map_smulₛₗ, hb, B.map_h _ n]
end

theorem SecAux.monomial_primeUnit (m : Emb p K → ℤ) : mono m primeUnit₂ = (p : PadicAlgCl p) ^ ∑ σ, m σ := by
  simp only [mono, primeUnit₂, Units.val_mk0, map_natCast]
  induction (Finset.univ : Finset (Emb p K)) using Finset.cons_induction <;> simp [zpow_add₀ (NeZero.ne (p : PadicAlgCl p)), *]
theorem SecAux.avoids_of {δ : Kˣ →ₜ* Aˣ} (h : ∀ j : ℤ, IsUnit (δ primeUnit₂ - algebraMap (PadicAlgCl p) A ((p : PadicAlgCl p) ^ j))) (m) :
    Avoids δ (mono m) ∧ Avoids δ (mono m * absK) :=
  ⟨.of_isUnit (u := primeUnit₂) (monomial_primeUnit m ▸ h _),
    .of_isUnit (u := primeUnit₂) (by rw [Pi.mul_apply, monomial_primeUnit, absK, ← zpow_add₀ (NeZero.ne _)]; exact h _)⟩
theorem SecAux.exists_form (hp : p ≠ 2) [Algebra A A'] {δ : Kˣ →ₜ* Aˣ} {η} (h : Spec (algebraMap A A') δ η) (l : IsLin p (algebraMap A A'))
    (o : AvoidsH2Collisions δ) (Λ : Module.Dual A (H δ)) : ∃ L : Module.Dual A' (H η), ∀ c, L (h.map c) = algebraMap A A' (Λ c) := by
  obtain ⟨e, he⟩ := h.exists_baseChange hp l (o.map h l)
  exact ⟨Module.Dual.baseChange A' Λ ∘ₗ e.symm.toLinearMap, fun c => by rw [← one_smul A' (h.map c), ← he]; simp [Algebra.smul_def]⟩

namespace IsGen
open Classical
variable {δ δ' : X → Kˣ →ₜ* Cˣ} (hp : p ≠ 2) (h : IsGen M U δ) {n : ℕ}
include h

theorem avoids {x} (hx : x ∈ U) (m) : Avoids (δ x) (mono m) ∧ Avoids (δ x) (mono m * absK) :=
  SecAux.avoids_of (fun j => (h.inv j).elim fun _ k => .of_mul_eq_one_right _ (k.2 x hx)) m
theorem off_univ {R : Fn p C M U} {η} (u : R.IsUniversalCharacter₂ η δ) : Off η :=
  have := SecAux.avoids_of (δ := η) fun j => (h.inv j).elim fun _ k => R.isUnit k.1 fun x hx => by
    rw [map_sub, R.lin, (u x hx).eq, k.2 x hx]
  ⟨fun m _ => (this m).1, fun m _ => (this m).2⟩
theorem of_mono (m) (e : ∀ x u, (δ' x u : C) = δ x u * algebraMap _ C (mono m u)) : IsGen M U δ' := by
  refine ⟨h.toIsFam.of_mono m e, fun j => ?_⟩
  obtain ⟨g, hg, k⟩ := h.inv (j - ∑ σ, m σ)
  have p0 := NeZero.ne (p : PadicAlgCl p)
  have := (map_ne_zero (algebraMap _ C)).2 (zpow_ne_zero (∑ σ, m σ) p0)
  refine ⟨_, hg.mul h.bdd (.const (algebraMap _ C (mono m primeUnit₂))⁻¹), fun x hx => ?_⟩
  rw [← k x hx, e, SecAux.monomial_primeUnit, zpow_sub₀ p0, map_div₀]
  field_simp
theorem up (e : ∀ x, Shift k (δ' x) (δ x)) : IsGen M U δ' := h.of_mono (k ·) fun x u => by simp [e x u, mono]

include hp

theorem vol (B : Bd F) {s : Emb p K → ∀ x, H (δ x)} (hs : ∀ σ, IsSec M U (s σ)) : UnifLim M U fun x => B.vol _ (s · x) := by
  obtain rfl | ne := U.eq_empty_or_nonempty
  · exact unifLim_empty _
  obtain ⟨R, η, u⟩ := h.exists_fn ne
  choose c hc using fun σ => u.exists_cls (hs σ)
  exact (R.hol (B.vol η c)).congr fun x hx => by simp only [← B.map_vol (u x hx) (R.lin x) (h.off_univ u).2, Function.comp_def, hc _ x hx]

theorem exists_dual {x} (hx : x ∈ U) (l : Module.Dual C (H (δ x))) :
    ∃ L : ∀ x, Module.Dual C (H (δ x)), L x = l ∧ ∀ s : ∀ x, H (δ x), IsSec M U s → UnifLim M U fun x => L x (s x) := by
  obtain ⟨R, η, u⟩ := h.exists_fn ⟨x, hx⟩
  have o := h.off_univ u
  have := o.projective hp
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : H η →ₗ[R.R] R.R, ∀ c, R.ev x (Λ c) = l ((u x hx).map c) := by
    let _ := (R.ev x).toAlgebra
    let f := l.comp (u x hx).map
    exact (Module.projective_lifting_property (Algebra.linearMap R.R C) ⟨f.toAddHom, f.map_smulₛₗ⟩
      fun c => ⟨_, R.ev_const x c⟩).imp fun _ => LinearMap.congr_fun
  have (y : X) (hy : y ∈ U) : ∃ L : Module.Dual C (H (δ y)), ∀ c, L ((u y hy).map c) = R.ev y (Λ c) :=
    letI := (R.ev y).toAlgebra
    SecAux.exists_form hp (u y hy) (R.lin y) o.2 Λ
  choose! L hL using this
  refine ⟨L, LinearMap.ext_on_range ((u x hx).span_eq_top hp (R.lin x) (o.2.map (u x hx) (R.lin x))) fun c => (hL x hx c).trans (hΛ c), fun s hs => ?_⟩
  obtain ⟨c, hc⟩ := u.exists_cls hs
  exact (R.hol (Λ c)).congr fun y hy => by rw [← hc y hy, hL y hy]

variable (F)

theorem exists_shift_eq (e : ∀ x, Shift k (δ' x) (δ x)) {s : ∀ x, H (δ x)} (hs : IsSec M U s) :
    ∃ t : ∀ x, H (δ' x), IsSec M U t ∧ ∀ x ∈ U, F.shift (e x) (t x) = wtPoly (δ x) k • s x := by
  obtain rfl | ne := U.eq_empty_or_nonempty
  · exact ⟨0, isSec_empty _, nofun⟩
  obtain ⟨R, η, u, c, hc⟩ := hs.exists_fn ne
  obtain ⟨η', q, v⟩ := u.exists_up e
  obtain ⟨d, hd⟩ := F.exists_shift_eq hp q c
  refine (v.exists_sec d).imp fun t => .imp_right fun ht x hx => ?_
  rw [← ht x hx, ← F.map_shift (u x hx) _ (R.lin x) q, hd]
  simp [hc x hx, wtPoly, (u x hx).wt_eq (R.lin x)]

theorem exists_exp (e : ∀ x, Shift (Pi.single σ n) (δ' x) (δ x)) {i : ℕ} (hi : i < n) :
    ∃ (t : ∀ x, H (δ' x)) (s : ∀ x, H (δ x)), IsSec M U t ∧ IsSec M U s ∧
      ∀ x ∈ U, F.shift (e x) (t x) = (wt (δ x) σ + i) • s x ∧ (wt (δ x) σ + i = 0 → t x = F.exp _ σ) := by
  obtain rfl | ne := U.eq_empty_or_nonempty
  · exact ⟨0, 0, isSec_empty _, isSec_empty _, nofun⟩
  obtain ⟨R, η, u⟩ := h.exists_fn ne
  obtain ⟨η', q, v⟩ := u.exists_up e
  obtain ⟨d, c, a, b⟩ := SecAux.exists_exp C F hp q (h.off_univ u) ((h.up e).off_univ v) hi
  obtain ⟨⟨t, st, ht⟩, s, ss, hs⟩ := And.intro (v.exists_sec d) (u.exists_sec c)
  refine ⟨t, s, st, ss, fun x hx => ?_⟩
  rw [← ht x hx, ← F.map_shift (u x hx) _ (R.lin x) q, a, map_smulₛₗ, hs x hx, (u x hx).wt_eq (R.lin x), ← map_natCast (R.ev x), ← map_add]
  exact ⟨rfl, b _ _ _ (R.lin x)⟩

theorem exists_basis_neg {x} (hx : x ∈ U) (w : ∀ σ, wt (δ x) σ = -k σ) : ∃ b : Module.Basis (Emb p K) C (H (δ x)),
    ∀ σ τ n η (e : Shift (Pi.single σ n) η (δ x)), τ ≠ σ → b τ ∈ LinearMap.range (F.shift e) :=
  SecAux.exists_basis_neg F hp w fun {j η} e m => by
    choose ξ q using fun x => SecAux.exists_up (δ x) j
    simpa only [Avoids, e _, q x _] using (h.up q).avoids hx m

end IsGen

end ArtinSoluble.L.Blk
