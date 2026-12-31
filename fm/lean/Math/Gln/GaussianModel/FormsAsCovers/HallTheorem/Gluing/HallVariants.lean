import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.SelfGluing
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Main
import Gln.GaussianModel.Ramanujan.LengthCategory.Ultraproduct

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall

open CategoryTheory Limits GaussianFoundations GaussianFoundations.Laurent RamanujanBound Filter Topology

universe u v

variable {R : Type} [OpField R] {C : Type u} [Category.{v} C] [Abelian C] [SemiLength C] {X Y : C} {S : Set Site} {ι J K : Type} [Finite ι] [Finite J]
  [Finite K] {ε : ℝ}

theorem Glue.exists_fresh_units (c : S.Countable) (μ : Type) [Fintype μ] [DecidableEq μ] [Nonempty μ] (b : ι → R) : ∃ e : μ → μ → R,
    (∀ i j, Lies Sᶜ (e i j)) ∧ (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧ ∑ i, e i i = 1 ∧ ∀ k l i, b i * e k l = e k l * b i := by
  obtain ⟨e, mul, sum, -⟩ := Laurent.exists_matrix_units (R := R) μ
  obtain ⟨T, t, l⟩ := exists_lies b
  obtain ⟨g, -, k⟩ := (Lies.of_fixed (x := (1 : R)) smul_one).exists_copy (c.union t) (Nominal.lies e)
  refine ⟨g • e, fun i j => ((k.apply i).apply j).mono (by simp), fun i j k l => ?_, by simp [← Finset.smul_sum, sum], fun i j n =>
    ((l.apply n).apart ((k.apply i).apply j) (Set.disjoint_compl_right_iff_subset.2 Set.subset_union_right)).commute⟩
  simp only [Pi.smul_apply, ← smul_mul', mul, smul_ite, smul_zero]

theorem hasSpectators_field : HasSpectators R := fun μ _ _ _ _ _ b => (Glue.exists_fresh_units Set.countable_empty μ b).imp fun _ => And.right

theorem exists_iso_of_len (ρ : R →+* End X) (ρ' : R →+* End Y) (e : len X = len Y) :
    ∃ (E : Hall.Extension.{max 1 u v} ℤ C) (τ : E.J.obj X ⟶ E.J.obj Y), IsIso τ ∧ ∀ x, E.J.map (act ρ x) ≫ τ = τ ≫ E.J.map (act ρ' x) := by
  obtain ⟨_, _, h⟩ := exists_genericMap_int ρ ρ'
  obtain ⟨E, τ, h⟩ := h.exists_self
  exact ⟨E, τ, h.isIso_of_spectators hasSpectators_field fun x => (rank_action ρ x).trans (e ▸ rank_action ρ' x).symm, h.comm⟩

def linearAt (ρ : R →+* End X) (ρ' : R →+* End Y) (φ : ι → (X ⟶ Y)) (L : List (R × ι × R)) : X ⟶ Y :=
  (L.map fun t => act ρ t.2.2 ≫ φ t.2.1 ≫ act ρ' t.1).sum

omit [SemiLength C] [Finite ι] in
theorem Affine.asHom_eval (E : Affine R ι) (ρ : R →+* End X) (φ : ι → (X ⟶ X)) : (E.eval ρ φ).asHom = act ρ E.const + linearAt ρ ρ φ E.terms := rfl

omit [SemiLength C] [Finite ι] in
theorem map_linearAt {D : Type*} [Category D] [Abelian D] (G : C ⥤ D) [G.Additive] (ρ : R →+* End X) (ρ' : R →+* End Y) (φ : ι → (X ⟶ Y)) (L) :
    G.map (linearAt ρ ρ' φ L) = linearAt (mapAction ρ G) (mapAction ρ' G) (fun i => G.map (φ i)) L := by
  induction L <;> simp_all [linearAt]

omit [SemiLength C] [Finite ι] in
theorem Affine.map_asHom {D : Type*} [Category D] [Abelian D] (G : C ⥤ D) [G.Additive] (E : Affine R ι) (ρ : R →+* End X) (φ : ι → (X ⟶ X)) :
    G.map (E.eval ρ φ).asHom = (E.eval (mapAction ρ G) fun i => G.map (φ i)).asHom := by
  rw [asHom_eval, asHom_eval, G.map_add, map_linearAt, act_mapAction]

variable [IsHard (lin R)]

theorem hall_two (ρ : R →+* End X) (ρ' : R →+* End Y) (e : len X = len Y) (c : S.Countable) {φ : ι → (X ⟶ Y)} (wild : ∀ i, ActsOn ρ ρ' S (φ i))
    (E : J → List (R × ι × R)) (solves : ∀ j, linearAt ρ ρ' φ (E j) = 0) (P : K → List (R × ι × R)) (pos : 0 < ε) :
    ∃ ψ : ι → R, (∀ j, ‖Affine.eval ⟨0, E j⟩ (.id R) ψ‖ ≤ ε) ∧ ∀ k, RamanujanBound.rank (linearAt ρ ρ' φ (P k)) ≤ len X * (‖Affine.eval ⟨0, P k⟩ (.id R) ψ‖ + ε) := by
  obtain z | large := (len_nonneg X).eq_or_lt
  · exact ⟨0, by simp [Affine.eval, pos.le], fun k => (rank_le_src _).trans (by simp [← z])⟩
  obtain ⟨G, τ, _, n⟩ := exists_iso_of_len ρ' ρ e.symm
  replace large : 0 < len (G.J.obj X) := by rwa [len_obj G.J.toFunctor, one_mul]
  have k (L) : (Affine.eval ⟨0, L⟩ (mapAction ρ G.J.toFunctor) fun i => G.J.map (φ i) ≫ τ).asHom = G.J.map (linearAt ρ ρ' φ L) ≫ τ := by
    rw [Affine.asHom_eval, map_zero, zero_add]
    induction L with
    | nil => simp [linearAt]
    | cons t L h => simpa [linearAt, n] using h
  refine (hall (mapAction ρ G.J.toFunctor) c (φ := fun i => G.J.map (φ i) ≫ τ) (fun i x l => ?_) (⟨0, E ·⟩) (fun j => (k _).trans (by simp [solves]))
    (⟨0, P ·⟩) pos).imp fun ψ => .imp_right fun h j => ?_
  · have : act ρ x ≫ φ i = φ i ≫ act ρ' x := wild i x l
    change G.J.map (act ρ x) ≫ _ = _ ≫ G.J.map (act ρ x)
    rw [← Functor.map_comp_assoc, this]; simp [n]
  · simpa only [k, rank_comp_mono, RamanujanBound.rank_map G.J.toFunctor, len_obj G.J.toFunctor, one_mul] using h j

theorem hall_two_hom (ρ : R →+* End X) (ρ' : R →+* End Y) (e : len X = len Y) (c : S.Countable) {φ : X ⟶ Y} (wild : ActsOn ρ ρ' S φ) (y x : J → R)
    (comm : ∀ j, act ρ (y j) ≫ φ = φ ≫ act ρ' (x j)) (p q : K → R) (pos : 0 < ε) :
    ∃ ψ : R, (∀ j, ‖ψ * y j - x j * ψ‖ ≤ ε) ∧ ∀ k, RamanujanBound.rank (act ρ (p k) ≫ φ ≫ act ρ' (q k)) ≤ len X * (‖q k * ψ * p k‖ + ε) := by
  obtain ⟨ψ, h⟩ := hall_two ρ ρ' e c (φ := fun _ : Unit => φ) (fun _ => wild) (fun j => [(1, (), y j), (-x j, (), 1)]) (by simp [linearAt, comm])
    (fun k => [(q k, (), p k)]) pos
  exact ⟨ψ (), by simpa [Affine.eval, linearAt, sub_eq_add_neg] using h⟩

theorem hall_near (E : J → Affine R ι) (P : K → Affine R ι) (pos : 0 < ε) : ∃ δ > 0, ∀ (C : Type u) [Category.{v} C] [Abelian C] [SemiLength C] (X : C)
    (ρ : R →+* End X) (S : Set Site) (φ : ι → End X), 0 < len X → S.Countable → (∀ i, ActsOn ρ ρ S (φ i)) →
    (∀ j, RamanujanBound.rank ((E j).eval ρ φ).asHom ≤ len X * δ) →
    ∃ ψ : ι → R, (∀ j, ‖(E j).eval (.id R) ψ‖ ≤ ε) ∧ ∀ k, RamanujanBound.rank ((P k).eval ρ φ).asHom ≤ len X * (‖(P k).eval (.id R) ψ‖ + ε) := by
  by_contra! h
  choose C _ _ L X ρ S φ big c wild small bad using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  obtain ⟨r, hr⟩ : ∃ r : Affine R ι → ℕ → ℝ, ∀ Q n, r Q n = (len (X n))⁻¹ * RamanujanBound.rank (Q.eval (ρ n) (φ n)).asHom := ⟨_, fun _ _ => rfl⟩
  suffices ∃ ψ : ι → R, (∀ j, ‖(E j).eval (.id R) ψ‖ ≤ ε) ∧ ∀ k, ∀ᶠ n in hyperfilter ℕ, r (P k) n < ‖(P k).eval (.id R) ψ‖ + ε by
    obtain ⟨ψ, a, b⟩ := this
    obtain ⟨n, b⟩ := (eventually_all.2 b).exists
    obtain ⟨k, l⟩ := bad n ψ a
    exact l.not_gt ((inv_mul_lt_iff₀ (big n)).1 (hr _ n ▸ b k))
  have zero (j) : Tendsto (r (E j)) (hyperfilter ℕ) (𝓝 0) := .mono_left (squeeze_zero (fun n => hr _ n ▸ mul_nonneg (by simp) (by simp))
    (fun n => hr _ n ▸ (inv_mul_le_iff₀ (big n)).2 (small n j)) tendsto_one_div_add_atTop_nhds_zero_nat) Nat.hyperfilter_le_atTop
  obtain ⟨L', one, hr⟩ : ∃ L' : ∀ n, SemiLength (C n), (∀ n, (L' n).len (X n) = 1) ∧ ∀ Q n, r Q n = @RamanujanBound.rank _ _ _ (L' n) _ _ (Q.eval (ρ n) (φ n)).asHom :=
    ⟨fun n => Glue.rescale (C n) (len (X n))⁻¹ (by simp), fun n => inv_mul_cancel₀ (big n).ne', hr⟩
  let Z : BddFamily (hyperfilter ℕ) C := ⟨X, isBdd_of_le fun n => (one n).le⟩
  let σ : R →+* End Z := .mk' ⟨⟨fun x => BddFamily.homMk fun n => ρ n x, BddFamily.hom_ext fun n => (ρ n).map_one⟩,
    fun x y => BddFamily.hom_ext fun n => (ρ n).map_mul x y⟩ fun x y => BddFamily.hom_ext fun n => (ρ n).map_add x y
  let f (i) : Z ⟶ Z := BddFamily.homMk fun n => φ n i
  have lim (Q : Affine R ι) : Tendsto (r Q) (hyperfilter ℕ) (𝓝 (RamanujanBound.rank (Q.eval (mapAction σ (NullSerreQuotient.Q _)) fun i => (NullSerreQuotient.Q _).map (f i)).asHom)) := by
    rw [← Affine.map_asHom, NullSerreQuotient.rank_map]
    exact (BddFamily.tendsto_rank _).congr fun n => (congrArg RamanujanBound.rank (Q.map_asHom (BddFamily.eval _ C n) σ f)).trans (hr Q n).symm
  have l : len Z = 1 := tendsto_nhds_unique Z.tendsto_len (tendsto_const_nhds.congr fun n => (one n).symm)
  obtain ⟨ψ, a, b⟩ := hall (mapAction σ (NullSerreQuotient.Q _)) (Set.countable_iUnion c) (φ := fun i => (NullSerreQuotient.Q _).map (f i))
    (fun i x l => ((NullSerreQuotient.Q _).map_comp (σ x) _).symm.trans (.trans (congrArg _ (BddFamily.hom_ext (g := f i ≫ σ x) fun n =>
      wild n i x (l.mono (Set.compl_subset_compl.2 (Set.subset_iUnion S n))))) ((NullSerreQuotient.Q _).map_comp (f i) (σ x))))
    E (fun j => rank_eq_zero_iff.1 (tendsto_nhds_unique (lim _) (zero j))) P (half_pos pos) (by simp [l])
  exact ⟨ψ, fun j => by linarith [a j], fun k => (lim _).eventually_lt_const ((b k).trans_lt (by rw [NullSerreQuotient.len_obj, l]; linarith))⟩

end FormsAsCovers.Hall
