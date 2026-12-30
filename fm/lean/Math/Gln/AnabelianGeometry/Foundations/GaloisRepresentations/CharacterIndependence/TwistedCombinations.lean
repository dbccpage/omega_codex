import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterIndependence.FrobeniusElements
noncomputable section
open Classical Topology
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.ClosedSpanComparison
open HE FrobeniusDegreeDensity FrobeniusElementExistence₄
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A]
theorem lin (hp : Pts) (hc : Cheb) (hb : Base ka kb l) {a : A} (h : Nice ka A a) {ι : Type} [Fintype ι] (R : ι → LadicGaloisSystem l A) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∀ c : ι → PadicAlgCl l, (∀ z ∈ RationalPointsOfBasicOpen ka kb a n, ∀ g, Frb z n g → ∑ j, c j * ((R j).ρ g⁻¹).val.trace = 0) →
      ∀ g, Deg ka g n → ∑ j, c j * ((R j).ρ g⁻¹).val.trace = 0 := by
  let f : FractionFieldGaloisGroup A → ((j : ι) × Fin (R j).d × Fin (R j).d) → PadicAlgCl l := fun g x => ((R x.1).ρ g⁻¹).val x.2.1 x.2.2
  obtain ⟨V, hV, κ, u, hu⟩ := near (G0 A) f (continuous_pi fun x => ((R x.1).cont _ _).comp continuous_inv)
  obtain ⟨E, hE, hV⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hV
  obtain ⟨n₀, h0⟩ := hc ka kb l A a E.fixingSubgroup hb h E.fixingSubgroup_isOpen
  refine ⟨n₀, fun n hn c H g hg => ?_⟩
  have hd : ∀ k, Deg ka (g * (u k).1) n := fun k => deg_mul hg (deg_zero.2 (u k).2)
  choose z hz g' h1 h2 using fun k => h0 n _ hn (hd k)
  have h3 := hu (fun k => ⟨(g * (u k).1)⁻¹ * g' k, geo_of (hd k) (deg_of hp hb h (hz k).1 (h1 k))⟩) (fun k => hV (h2 k)) 1 (one_mem _)
  have h4 : ∀ v ∈ Submodule.span (PadicAlgCl l) (Set.range fun k => f ((u k).1 * ((g * (u k).1)⁻¹ * g' k))),
      ∑ j, c j * (Matrix.of (fun s t => v ⟨j, s, t⟩) * ((R j).ρ g⁻¹).val).trace = 0 := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [← H _ (hz k) _ (h1 k)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (g' k)⁻¹ = ((u k).1 * ((g * (u k).1)⁻¹ * g' k))⁻¹ * g⁻¹ := by group
      rw [this, map_mul]; rfl
    | zero => 
      refine Finset.sum_eq_zero fun j _ => ?_
      show c j * (0 * ((R j).ρ g⁻¹).val).trace = 0
      simp
    | add x y _ _ hx hy =>
      show ∑ j, c j * ((Matrix.of (fun s t => x ⟨j, s, t⟩) + Matrix.of (fun s t => y ⟨j, s, t⟩)) * ((R j).ρ g⁻¹).val).trace = 0
      simp only [add_mul, Matrix.trace_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul r x _ hx =>
      show ∑ j, c j * ((r • Matrix.of (fun s t => x ⟨j, s, t⟩)) * ((R j).ρ g⁻¹).val).trace = 0
      simp only [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum, hx, mul_zero]
  rw [← h4 _ h3]
  refine Finset.sum_congr rfl fun j _ => ?_
  show _ = c j * (((R j).ρ 1⁻¹).val * _).trace
  simp
theorem span_cl {K G : Type} [NormedField K] [TopologicalSpace G] {d : ℕ} (f : G → Matrix (Fin d) (Fin d) K) (hf : Continuous f)
    (S : Submodule K (Matrix (Fin d) (Fin d) K)) : IsClosed {g | f g ∈ S} := by
  have : {g | f g ∈ S} = ⋂ φ : S.dualAnnihilator, {g | φ.1 (f g) = 0} := by
    ext g
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Subtype.forall]
    exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S (f g)).symm
  rw [this]
  refine isClosed_iInter fun φ => isClosed_eq ?_ continuous_const
  have : (fun g => φ.1 (f g)) = fun g => ∑ i, ∑ j, f g i j * φ.1 (Matrix.single i j 1) := by
    ext g
    conv_lhs => rw [Matrix.matrix_eq_sum_single (f g)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this]; fun_prop
omit [Algebra ka A] in
theorem deg_mul' {g h : FractionFieldGaloisGroup A} {n m : ℕ} (hg : Deg ka g n) (hh : Deg ka h m) : Deg ka (h * g) (n + m) := add_comm m n ▸ deg_mul hh hg
variable (ka A) in
def InverseDegreeSubmonoid : Submonoid (FractionFieldGaloisGroup A × Multiplicative ℕ) where
  carrier := {x | Deg ka x.1⁻¹ x.2.toAdd}
  mul_mem' := fun {a b} ha hb => by
    show Deg ka (a.1 * b.1)⁻¹ _
    rw [mul_inv_rev]; exact deg_mul' ha hb
  one_mem' := deg_zero.2 fun _ _ => rfl
def tw (R : LadicGaloisSystem l A) (ga : PadicAlgCl l) : InverseDegreeSubmonoid ka A →* Matrix (Fin R.d) (Fin R.d) (PadicAlgCl l) where
  toFun x := ga ^ x.1.2.toAdd • (R.ρ x.1.1).val
  map_one' := by simp
  map_mul' x y := by simp [pow_add, smul_smul, mul_comm]
theorem key (hp : Pts) (hc : Cheb) (hb : Base ka kb l) {a : A} (h : Nice ka A a) {ι : Type} [Fintype ι] (R : ι → LadicGaloisSystem l A) (c ga : ι → PadicAlgCl l)
    (hs : ∀ j, (R j).Simple) (hg : ∀ j, ga j ≠ 0)
    (H : ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, ∀ g, Frb z n g → ∑ j, c j * ga j ^ n * ((R j).ρ g⁻¹).val.trace = 0) (i : ι) :
    ∑ j with ∀ g n, Deg ka g n → ga j ^ n * ((R j).ρ g⁻¹).val.trace = ga i ^ n * ((R i).ρ g⁻¹).val.trace, c j = 0 := by
  obtain ⟨n₀, h0⟩ := lin hp hc hb h R
  obtain ⟨m, hm, F, hF⟩ := ex_deg hp hb h
  have := hb.1
  have := MonoidCharacterIndependence.ind (fun j => (R j).d) (fun j => tw (ka := ka) (R j) (ga j)) (fun j => (hs j).1) (fun j => ?_) c
    ⟨((F ^ (n₀ + 1))⁻¹, .ofAdd (m * (n₀ + 1))), deg_pow hF (n₀ + 1)⟩ i ?_ ?_
  · rw [← this]
    refine Finset.sum_congr (Finset.filter_congr fun j _ => ⟨fun h w => ?_, fun h g n hg => ?_⟩) fun _ _ => rfl
    · simpa [tw] using h _ _ w.2
    · simpa [tw] using h ⟨(g⁻¹, .ofAdd n), hg⟩
  · rw [eq_top_iff, ← (hs j).2, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    have := (span_cl (fun g => ((R j).ρ g⁻¹).val) (continuous_matrix fun s t => ((R j).cont _ _).comp continuous_inv)
      (Submodule.span _ (Set.range (tw (ka := ka) (R j) (ga j))))).closure_subset_iff.2 ?_ (dense hm hF g⁻¹)
    · simpa using this
    · rintro g ⟨n, hn⟩
      exact (Submodule.smul_mem_iff _ (pow_ne_zero n (hg j))).1 (Submodule.subset_span (Set.mem_range_self (f := tw (ka := ka) (R j) (ga j)) ⟨(g⁻¹, .ofAdd n), hn⟩))
  · exact (Units.isUnit _).smul (Units.mk0 _ (pow_ne_zero _ (hg i)))
  · intro w
    generalize hw : w * _ = x
    have hx : n₀ + 1 ≤ x.1.2.toAdd := by
      rw [← hw]; show _ ≤ w.1.2.toAdd + m * (n₀ + 1); nlinarith
    have := h0 _ (by omega) _ (H x.1.2.toAdd (by omega)) _ x.2
    simpa [tw, mul_assoc] using this
def cmp {B : Type} [CommRing B] [IsDomain B] (R : LadicGaloisSystem l A) (r : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A) (hr : Continuous r) : LadicGaloisSystem l B :=
  ⟨R.d, R.ρ.comp r, fun i j => (R.cont i j).comp hr, R.fin.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.ClosedSpanComparison
