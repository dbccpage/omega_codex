import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.Kummer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.MatrixNorm

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} (M : CompletedChartRing c)
def HasLevelActionData (T : Set X.Ω) (k : ℕ) : Prop := ∃ (G : Type) (_ : Group G) (_ : MulSemiringAction G M.A) (i : G →* c.G) (e : ℤ_[p]ˣ) (κ : G → ℤ_[p]) (χ : G →* ℤ_[p]ˣ) (H : Subgroup G) (𝒩 : Set (Subgroup G)),
  TateSenConditions p (⊤ : Subring M.A) κ χ k 0 H 𝒩 ∧ (∀ g (a : M.A), g • a = i g • a) ∧ (∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) ↔ ∃ g, i g = s) ∧ (∀ g, c.κ (i g) = e * κ g) ∧
  (∀ U ⊆ c.UnramifiedElements, U.Finite → ∃ N ∈ 𝒩, ∀ g ∈ N, (i g).1 ∈ X.PointwiseFixingSubgroup U) ∧ ∀ a : M.A, (∀ g : G, g • a = a) → ∀ δ > 0, ∃ f ∈ c.Rb, (∀ g, (i g).1 f = f) ∧ ‖a - M.j f‖ ≤ δ
theorem Rb_eq_of_Y_eq_of_Om_eq {c' : AnnulusChart X} (y : c'.Y = c.Y) (o : c'.UnramifiedElements = c.UnramifiedElements) : c'.Rb = c.Rb := by simp only [AnnulusChart.Rb, AnnulusChart.Bd, y, o]
def samePlacesChartRing {c' : AnnulusChart X} (y : c'.Y = c.Y) (o : c'.UnramifiedElements = c.UnramifiedElements) (le : c'.G ≤ c.G) : CompletedChartRing c' where
  A := M.A
  ac := MulSemiringAction.compHom M.A (Subgroup.inclusion le)
  e W := M.e ⟨W.1, y ▸ W.2⟩
  k := M.k
  j := M.j
  nm a r := (M.nm a r).trans ⟨fun h _ => h _, fun h V => h ⟨V.1, y.ge V.2⟩⟩
  eq s _ _ a h := M.eq (Subgroup.inclusion le s) _ _ a h
  ek _ := M.ek _
  ej f h _ := M.ej f (Rb_eq_of_Y_eq_of_Om_eq y o ▸ h) _
  de := Rb_eq_of_Y_eq_of_Om_eq y o ▸ M.de
theorem chartGroup_le_of_pow_parameter_eq {c' : AnnulusChart X} {e : ℕ} (h : ∀ m, c'.τ m ^ e = c.τ m) : c'.G ≤ c.G := fun s hs => mem_chartGroup_iff_fixes_coord.2 (by rw [← h 0, map_pow, mem_chartGroup_iff_fixes_coord.1 hs])
theorem kummerCocycle_eq_mul_of_pow_parameter_eq {c' : AnnulusChart X} {e : ℕ} (h : ∀ m, c'.τ m ^ e = c.τ m) {s : X.Au} (hs : s ∈ c'.G) : c.κ s = e * c'.κ s := kummerCocycle_unique c <| (Km_iff_apply_tau_eq_rootOfUnity_mul c).2 fun m => by
  have : ∀ (a : ℤ_[p]) (n : ℕ), rootOfUnityPadicPow X m (n * a) = rootOfUnityPadicPow X m a ^ n := fun a n => by
    induction n with
    | zero => simp [rootOfUnityPadicPow_zero]
    | succ n ih => simpa [ih, add_mul, pow_succ'] using rootOfUnityPadicPow_add_cyclotomicChar_mul (X := X) m (n * a) a 1
  rw [← h, map_pow, (Km_iff_apply_tau_eq_rootOfUnity_mul c').1 (kummerCocycle_spec c' hs), mul_pow, this, map_pow]
theorem level_of_root_chart (w : W0) (hp : p ≠ 2) {c' : AnnulusChart X} {e k : ℕ} (he : ¬ p ∣ e) (h : ∀ m, c'.τ m ^ e = c.τ m) (y : c'.Y = c.Y) (o : c'.UnramifiedElements = c.UnramifiedElements) {T T' : Set X.Ω}
    (ok : (samePlacesChartRing M y o (chartGroup_le_of_pow_parameter_eq h)).IsAdmissibleChartRing T' k 0) (q : ∀ s ∈ c.G, s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) ↔ s ∈ c'.G ∧ s ∈ X.PointwiseFixingSubgroup T') : HasLevelActionData M T k := by
  let M' := samePlacesChartRing M y o (chartGroup_le_of_pow_parameter_eq h)
  let i : (X.PointwiseFixingSubgroup T').subgroupOf c'.G →* c.G := (Subgroup.inclusion (chartGroup_le_of_pow_parameter_eq h)).comp (Subgroup.subtype _)
  obtain ⟨R, hR, ok⟩ := ok
  obtain ⟨h1, h2⟩ := ok _ (c.G.subtype.comp i) _ rfl (fun _ => rfl) rfl
  obtain ⟨h3, h4⟩ := w.cp p _ M'.A h1.one h1.iso R _ _ _ _ _ _ h1 (hR ▸ M'.de) h2
  have eu : IsUnit (e : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Fact.out : p.Prime).coprime_iff_not_dvd.2 he))
  refine ⟨(X.PointwiseFixingSubgroup T').subgroupOf c'.G, inferInstance, (inferInstance : MulSemiringAction _ M'.A), i, eu.unit, _, _, _, _, h3, fun _ _ => rfl,
    fun s => (q _ s.2).trans ⟨fun a => ⟨⟨⟨s, a.1⟩, a.2⟩, rfl⟩, fun ⟨g, a⟩ => a ▸ ⟨g.1.2, g.2⟩⟩, fun g => kummerCocycle_eq_mul_of_pow_parameter_eq h g.1.2, fun U u f => ?_, fun a ha δ d => ?_⟩
  · obtain ⟨V, s, st, b⟩ := ((w.ku p X hp c').2.1 U f).1
    exact ⟨_, ⟨V, b (o ▸ u), st, rfl⟩, fun g hg => Fx_le_Fx_of_subset s hg⟩
  · obtain ⟨x, ⟨hx, fx⟩, b⟩ := Metric.mem_closure_iff.1 (h4 ⊤ (.inr (.inr rfl)) ⟨trivial, fun g _ => ha g⟩) δ d
    rw [hR] at hx
    obtain ⟨f, hf, rfl⟩ := hx
    rw [Rb_eq_of_Y_eq_of_Om_eq y o] at hf
    exact ⟨f, hf, fun g => boundedUnramifiedMap_inj M w.gm hp (boundedUnramifiedSubring_smul (i g).2 hf) hf ((smul_j_eq_j_apply M (i g) hf).symm.trans (fx g trivial)), by rw [← dist_eq_norm]; exact b.le⟩
theorem level_empty_zero (w : W0) (hp : p ≠ 2) : HasLevelActionData M ∅ 0 :=
  level_of_root_chart M w hp (e := 1) (Fact.out : p.Prime).not_dvd_one (fun _ => pow_one _) rfl rfl (w.ti p X hp c _).1 fun s hs => by simp [hs]
theorem eventually_exists_finite_level (w : W0) (hp : p ≠ 2) {S : Set X.Ω} (o : S ⊆ c.UnramifiedElements) (f : S.Finite) : ∀ᶠ k in atTop, ∃ T ⊇ S, T.Finite ∧ T ⊆ c.UnramifiedElements ∧ HasLevelActionData M T k := by
  obtain ⟨U, s, st, u⟩ := ((w.ku p X hp c).2.1 S f).1
  obtain ⟨e, c', he, h, y, -, O, ab, -, t⟩ := w.ab p X hp c U (u o) st
  filter_upwards [(w.ti p X hp c' (samePlacesChartRing M y O (chartGroup_le_of_pow_parameter_eq h))).2 U (O ▸ u o) ⟨st.1, fun s hs => st.2 s (chartGroup_le_of_pow_parameter_eq h hs)⟩ ab] with k ⟨T, s', fT, oT, _, _, ok⟩
  exact ⟨insert (c'.τ 0) T, (s.trans s').trans (Set.subset_insert _ _), fT.insert _, Set.insert_subset (t 0) (O ▸ oT),
    level_of_root_chart M w hp he h y O ok fun s _ => by rw [Set.insert_union, mem_Fx_insert_iff, mem_chartGroup_iff_fixes_coord]⟩
variable {M} {T : Set X.Ω} {k : ℕ} (h : HasLevelActionData M T k)
include h
theorem HasLevelActionData.kn {s : c.G} (hs : s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) : ‖(c.κ s : ℚ_[p])‖ * p ^ k ≤ 1 := by
  obtain ⟨G, _, _, i, e, κ, χ, H, 𝒩, ts, -, r, ke, -⟩ := h
  obtain ⟨g, rfl⟩ := (r s).1 hs
  rw [ke, PadicInt.coe_mul, norm_mul, show ‖((e : ℤ_[p]) : ℚ_[p])‖ = 1 from PadicInt.norm_units e, one_mul]; exact ts.kn g
theorem HasLevelActionData.near {a : M.A} (ha : ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → s • a = a) {δ : ℝ} (d : 0 < δ) : ∃ f ∈ c.Rb, (∀ s ∈ c.G, s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → s f = f) ∧ ‖a - M.j f‖ ≤ δ := by
  obtain ⟨G, _, _, i, e, κ, χ, H, 𝒩, -, ac, r, -, -, q⟩ := h
  obtain ⟨f, hf, fx, b⟩ := q a (fun g => by rw [ac, ha _ ((r _).2 ⟨g, rfl⟩)]) δ d
  refine ⟨f, hf, fun s hs m => ?_, b⟩
  obtain ⟨g, e⟩ := (r ⟨s, hs⟩).1 m
  simpa [e] using fx g
theorem HasLevelActionData.uniq (h1 : H1) (hp : p ≠ 2) {a β : M.A} (q : ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → s • β = β ∧ s • a - a = (c.κ s : ℚ_[p]) • β) : β = 0 := by
  obtain ⟨G, _, _, i, e, κ, χ, H, 𝒩, ts, ac, r, ke, -⟩ := h
  have := (h1 p G M.A κ χ k H 𝒩 hp ts).1 a (((e : ℤ_[p]) : ℚ_[p]) • β) fun g => by
    obtain ⟨a, b⟩ := q _ ((r _).2 ⟨g, rfl⟩)
    rw [ac, ac, G_smul_padic_smul_comm, a, b, ke, smul_smul, mul_comm, PadicInt.coe_mul]; exact ⟨rfl, rfl⟩
  exact (smul_eq_zero.1 this).resolve_left (PadicInt.coe_ne_zero.2 e.ne_zero)
theorem HasLevelActionData.add (h1 : H1) (hp : p ≠ 2) (u : c.G → M.A) (δ : ℝ) (co : ∀ s t : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → t.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → u (s * t) = u s + s • u t)
    (cn : ∀ ε > 0, ∃ U ⊆ c.UnramifiedElements, U.Finite ∧ ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → s.1 ∈ X.PointwiseFixingSubgroup U → ‖u s‖ ≤ ε) (b : ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → ‖u s‖ ≤ δ) :
    ∃ a β, ‖a‖ ≤ p ^ 6 * δ ∧ ‖β‖ ≤ p ^ (k + 6) * δ ∧ ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → s • β = β ∧ u s = s • a - a + (c.κ s : ℚ_[p]) • β := by
  obtain ⟨G, _, _, i, e, κ, χ, H, 𝒩, ts, ac, r, ke, nb, -⟩ := h
  have m := fun g => (r _).2 ⟨g, rfl⟩
  have u1 : u 1 = 0 := by simpa using co 1 1 (one_mem _) (one_mem _)
  obtain ⟨a, β, na, nβ, q⟩ := (h1 p G M.A κ χ k H 𝒩 hp ts).2 (u ∘ i) δ (fun s t => by simp [co _ _ (m s) (m t), ac]) (fun ε hε => by
    obtain ⟨U, o, f, q⟩ := cn ε hε
    obtain ⟨N, hN, l⟩ := nb U o f
    exact ⟨N, hN, fun g hg => by simpa [u1] using q _ (m g) (l g hg)⟩) fun g => b _ (m g)
  refine ⟨a, (((e⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) • β, na, by rwa [norm_smul, show ‖(((e⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])‖ = 1 from PadicInt.norm_units _, one_mul], fun s hs => ?_⟩
  obtain ⟨g, rfl⟩ := (r s).1 hs
  rw [G_smul_padic_smul_comm, ← ac, ← ac, (q g).1, ke, smul_smul, ← PadicInt.coe_mul, mul_right_comm, Units.mul_inv, one_mul]
  exact ⟨rfl, (q g).2⟩
theorem HasLevelActionData.mul (tx : TateSenMatrices) (hp : p ≠ 2) {n : ℕ} (u : c.G → Matrix (Fin n) (Fin n) M.A) (δ : ℝ) (d0 : 0 ≤ δ) (d1 : δ * p ^ 12 ≤ 1)
    (co : ∀ s t : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → t.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → u (s * t) = u s * (u t).map (s • ·))
    (cn : ∀ ε > 0, ∃ U ⊆ c.UnramifiedElements, U.Finite ∧ ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → s.1 ∈ X.PointwiseFixingSubgroup U → ∀ i j, ‖(u s - 1) i j‖ ≤ ε) (b : ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → ∀ i j, ‖(u s - 1) i j‖ ≤ δ) :
    ∃ (d : (Matrix (Fin n) (Fin n) M.A)ˣ) (η : Matrix (Fin n) (Fin n) M.A), (∀ i j, ‖(d.1 - 1) i j‖ ≤ p ^ 6 * δ ∧ ‖η i j‖ ≤ p ^ (k + 6) * δ) ∧
      ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → η.map (s • ·) = η ∧ u s * d.1.map (s • ·) = d.1 * exp ((c.κ s : ℚ_[p]) • η) := by
  obtain ⟨G, _, _, i, e, κ, χ, H, 𝒩, ts, ac, r, ke, nb, -⟩ := h
  have m := fun g => (r _).2 ⟨g, rfl⟩
  have u1 : u 1 = 1 := sub_eq_zero.1 (Matrix.ext fun a b => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨U, -, -, q⟩ := cn ε hε
    simpa using q 1 (one_mem _) (one_mem _) a b))
  obtain ⟨d, θ, Θ, ⟨f, -, -, q⟩, nn⟩ := tx p G M.A κ χ k 0 H 𝒩 δ n (u ∘ i) hp ts d0 d1 (fun s t => by simp [co _ _ (m s) (m t), ac]) (fun a b ε hε => by
    obtain ⟨U, o, f, q⟩ := cn ε hε
    obtain ⟨N, hN, l⟩ := nb U o f
    exact ⟨N, hN, fun g hg => by simpa [u1] using q _ (m g) (l g hg) a b⟩) fun g => b _ (m g)
  refine ⟨d, (((e⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) • θ, fun a b => ⟨(nn a b).1, by
    rw [Matrix.smul_apply, norm_smul, show ‖(((e⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])‖ = 1 from PadicInt.norm_units _, one_mul]; exact (nn a b).2.1⟩, fun s hs => ?_⟩
  obtain ⟨g, rfl⟩ := (r s).1 hs
  have x1 : (χ g : ℤ_[p]) = 1 := by simpa [sub_eq_zero] using ((ts.rng _ _).1 ⟨g, rfl, rfl⟩).2
  refine ⟨Matrix.ext fun a b => ?_, ?_⟩
  · rw [Matrix.map_apply, Matrix.smul_apply, G_smul_padic_smul_comm, ← ac]; exact congrArg _ (congrFun (congrFun (f g).1 a) b)
  · rw [ke, smul_smul, ← PadicInt.coe_mul, mul_right_comm, Units.mul_inv, one_mul]
    simpa [ac] using q g 0 (by simp) (by simp [x1])
theorem HasLevelActionData.uq (uq : OperatorsCanonical) (hp : p ≠ 2) {n m : ℕ} (θ : Matrix (Fin n) (Fin n) M.A) (θ' : Matrix (Fin m) (Fin m) M.A) (b : Matrix (Fin n) (Fin m) M.A)
    (n1 : ∀ i j, ‖θ i j‖ * p ^ 5 ≤ p ^ k) (n2 : ∀ i j, ‖θ' i j‖ * p ^ 5 ≤ p ^ k) (q : ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → θ.map (s • ·) = θ ∧ θ'.map (s • ·) = θ' ∧
      exp ((c.κ s : ℚ_[p]) • θ) * b.map (s • ·) = b * exp ((c.κ s : ℚ_[p]) • θ')) : (∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → b.map (s • ·) = b) ∧ θ * b = b * θ' := by
  obtain ⟨G, _, _, i, e, κ, χ, H, 𝒩, ts, ac, r, ke, -⟩ := h
  have m := fun g => q _ ((r _).2 ⟨g, rfl⟩)
  have e1 : ‖((e : ℤ_[p]) : ℚ_[p])‖ = 1 := PadicInt.norm_units e
  obtain ⟨a1, a2, -⟩ := uq p G M.A κ χ k 0 H 𝒩 _ _ (((e : ℤ_[p]) : ℚ_[p]) • θ) 0 (((e : ℤ_[p]) : ℚ_[p]) • θ') 0 b hp ts (by
    rintro x (⟨a, b, rfl | rfl⟩ | ⟨a, b, rfl | rfl⟩)
    · exact ⟨by simpa [norm_smul, e1] using n1 a b, fun g => by rw [Matrix.smul_apply, ac, G_smul_padic_smul_comm]; exact congrArg _ (congrFun (congrFun (m g).1 a) b)⟩
    · simp
    · exact ⟨by simpa [norm_smul, e1] using n2 a b, fun g => by rw [Matrix.smul_apply, ac, G_smul_padic_smul_comm]; exact congrArg _ (congrFun (congrFun (m g).2.1 a) b)⟩
    · simp) fun g l _ _ => by simpa [ac, ke, smul_smul, mul_comm] using (m g).2.2
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := (r s).1 hs
    simpa [ac] using a1 g
  · rw [Matrix.smul_mul, Matrix.mul_smul] at a2
    exact smul_right_injective _ (PadicInt.coe_ne_zero.2 e.ne_zero) a2
end
end ProPGrothendieck.PadicSimpsonCocycles
