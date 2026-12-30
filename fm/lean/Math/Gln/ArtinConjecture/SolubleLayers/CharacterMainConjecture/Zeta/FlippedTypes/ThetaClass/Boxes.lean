import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.Coordinates
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.OrdinaryPlaces
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Statement

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.ThetaClass
open NumberField IsDedekindDomain Filter Topology Matrix
open Z.K hiding Pl emb psi
variable {k F n : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Fintype n] [DecidableEq n]
  {p : ℕ} [Fact p.Prime] (β : Module.Basis n k F) (X : CMTypeData k p)
open Classical ComplexEmbedding
open Katz (pe padicEmb_eq_padicEmbHom padicEmbHom_algebraMap padicEmbHom_unit_ne_zero)

theorem dist_mem {μ : Z.K.AdelicDistribution k p n} (h : Z.K.IsDist μ) {R : Subring ℂ_[p]} (cl : IsClosed (R : Set ℂ_[p])) (le : Witt p ≤ R) {f}
    (c : Continuous f) (s : HasCompactSupport f) (m : ∀ x, f x ∈ R) : μ f ∈ R := by
  refine cl.closure_subset ((mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε pos => ?_)
  obtain ⟨N, o, hN⟩ : ∃ N : AddSubgroup ℂ_[p], IsOpen (N : Set ℂ_[p]) ∧ ∀ x ∈ N, ‖x‖ ≤ ε :=
    ⟨_, (IsUltrametricDist.closedBall_openAddSubgroup ℂ_[p] pos).isOpen, fun _ => mem_closedBall_zero_iff.1⟩
  have := QuotientAddGroup.discreteTopology o
  obtain ⟨π, cπ, sπ, e⟩ : ∃ π : _ → _ ⧸ N, Continuous π ∧ HasCompactSupport π ∧ ∀ x, π x = f x :=
    ⟨_, QuotientAddGroup.continuous_mk.comp c, s.comp_left rfl, fun _ => rfl⟩
  have := ((sπ.isCompact_range cπ).finite_of_discrete.diff (t := {0})).fintype
  choose y hy using fun a : ↥(Set.range π \ {0}) => a.2.1
  let g (a : ↥(Set.range π \ {0})) := (fun b => if a.1 = b then (1 : ℂ_[p]) else 0) ∘ π
  have cg (a) : Continuous (g a) := continuous_of_discreteTopology.comp cπ
  have sg (a) : HasCompactSupport (g a) := sπ.comp_left (if_neg a.2.2)
  refine ⟨μ (∑ a, f (y a) • g a), ?_, ?_⟩
  · simp only [map_sum, map_smul]
    exact R.sum_mem fun a _ => R.mul_mem (m _) (le (h.witt _ (cg a) (sg a) fun _ => ite_mem.2 (by simp)))
  rw [mem_closedBall_iff_norm, ← map_sub]
  refine h.bound _ (.sub (Finset.sum_induction _ Continuous (fun _ _ => .add) continuous_zero fun a _ => (cg a).const_smul (f _)) c)
    (.sub (Finset.sum_induction _ HasCompactSupport (fun _ _ => .add) .zero fun a _ => (sg a).mul_left) s) _ fun x =>
      hN _ (QuotientAddGroup.eq_iff_sub_mem.1 ?_)
  rw [Finset.sum_apply, ← e]
  by_cases z : π x = 0
  · rw [Finset.sum_eq_zero fun a _ => by simp [g, z, show a.1 ≠ 0 from a.2.2], z]; rfl
  · rw [Fintype.sum_eq_single (⟨π x, ⟨x, rfl⟩, z⟩ : ↥(Set.range π \ {0})) fun a n => by simp [g, show a.1 ≠ π x from fun q => n (Subtype.ext q)]]
    simp [g, ← e, hy]

theorem conj_conj (σ : k →+* ℂ) : conjugate (conjugate σ) = σ := star_star σ

theorem conj_not (σ : X.Φ) : conjugate σ.1 ∉ X.Φ := by simp [X.type]

def mono {R : Type} [CommRing R] (e : n → (k →+* ℂ) → ℕ) (Y : n → (k →+* ℂ) → R) : R := ∏ i, ∏ σ, Y i σ ^ e i σ

theorem mono_add {R : Type} [CommRing R] (e e' : n → (k →+* ℂ) → ℕ) (Y : _ → _ → R) : mono (e + e') Y = mono e Y * mono e' Y := by
  simp [mono, pow_add, Finset.prod_mul_distrib]

theorem mono_split {R : Type} [CommRing R] (e) (Y : n → _ → R) :
    mono e Y = ∏ a : n × X.Φ, Y a.1 a.2.1 ^ e a.1 a.2 * Y a.1 (conjugate a.2.1) ^ e a.1 (conjugate a.2.1) := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [X.Φ.prod_coe_sort fun σ => Y i σ ^ e i σ * Y i (conjugate σ) ^ e i (conjugate σ), Finset.prod_mul_distrib, ← X.Φ.prod_mul_prod_compl]
  exact congrArg _ (Finset.prod_bijective conjugate star_involutive.bijective (by simp [X.type]) (by simp [conj_conj]))

def poly {R : Type} [CommRing R] (h : ℂ →+* R) (e : (F →+* ℂ) → ℕ) (Y : n → (k →+* ℂ) → R) : R :=
  ∏ τ : F →+* ℂ, (∑ i, h (τ (if res k τ ∈ X.Φ then β.traceDual i else β i)) * Y i (res k τ)) ^ e τ

theorem poly_scale {R : Type} [CommRing R] (h : ℂ →+* R) (e Y) (ω : _ → R) :
    poly β X h e (fun i σ => Y i σ * ω σ) = poly β X h e Y * ∏ τ, ω (res k τ) ^ e τ := by
  simp only [poly, ← mul_assoc, ← Finset.sum_mul, mul_pow, Finset.prod_mul_distrib]

theorem expand (e : (F →+* ℂ) → ℕ) : ∃ (I : Type) (_ : Fintype I) (c : I → ℂ) (ex : I → n → (k →+* ℂ) → ℕ),
    (∀ {R : Type} [CommRing R] (h : ℂ →+* R) Y, ∑ q, h (c q) * mono (ex q) Y = poly β X h e Y) ∧
    (∀ q (ω : _ → ℂ_[p]), mono (ex q) (fun _ => ω) = ∏ τ, ω (res k τ) ^ e τ) ∧
    ∀ s : Finset (k →+* ℂ), (∀ τ, e τ ≠ 0 → res k τ ∈ s) → ∀ q (Y : _ → _ → ℂ_[p]), ∏ i, ∏ σ ∈ s, Y i σ ^ ex q i σ = mono (ex q) Y := by
  let ex (q : (Σ τ, Fin (e τ)) → n) (i : n) (σ : k →+* ℂ) : ℕ := ∑ a, if q a = i then if res k a.1 = σ then 1 else 0 else 0
  have key {R : Type} [CommRing R] (s : Finset (k →+* ℂ)) (h : ∀ τ, e τ ≠ 0 → res k τ ∈ s) (q) (Y : _ → _ → R) :
      ∏ i, ∏ σ ∈ s, Y i σ ^ ex q i σ = ∏ a, Y (q a) (res k a.1) := by
    simp only [ex, ← Finset.prod_pow_eq_pow_sum, Finset.prod_comm (s := s)]
    exact Finset.prod_comm.trans (Finset.prod_congr rfl fun a _ => by simp [h _ a.2.pos.ne'])
  have m {R : Type} [CommRing R] (q) (Y : _ → _ → R) : mono (ex q) Y = _ := key .univ (by simp) q Y
  refine ⟨_, inferInstance, fun q : (Σ τ, Fin (e τ)) → n => ∏ a, (a.1 : F →+* ℂ) (if res k a.1 ∈ X.Φ then β.traceDual (q a) else β (q a)), ex,
    fun h Y => ?_, by simp [m, Fintype.prod_sigma], fun s h q Y => by rw [key s h, m]⟩
  simp only [m, map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (a : Σ τ, Fin (e τ)) i => h (a.1 (if res k a.1 ∈ X.Φ then β.traceDual i else β i)) * Y i (res k a.1)]
  exact (Fintype.prod_sigma _).trans (Finset.prod_congr rfl fun τ _ => .trans (by rfl) (Fin.prod_const _ _))

def boxScalingFactor (σ : k →+* ℂ) : ℂ_[p] := if σ ∈ X.Φ then (pe X σ X.b)⁻¹ else pe X σ X.b

def osc (σ : k →+* ℂ) : ℂ_[p] := if h : σ ∈ X.Φ then (X.Ω ⟨σ, h⟩)⁻¹ else X.ι (2 * Real.pi * Complex.I) / X.Ω ⟨_, (X.type σ).2 h⟩

theorem per_eq (e : n → _) : X.per e * mono e (fun _ => boxScalingFactor X) = X.per (n := n) 0 * mono e fun _ => osc X := by
  simp only [CMTypeData.per, mono_split X, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  have := padicEmbHom_unit_ne_zero X a.2 X.b
  have := padicEmbHom_unit_ne_zero X (conjugate a.2.1) X.b
  simp only [boxScalingFactor, osc, conj_not, a.2.2, ↓reduceIte, ↓reduceDIte, conj_conj, padicEmb_eq_padicEmbHom, Pi.zero_apply, Subtype.coe_eta, div_eq_mul_inv, mul_inv]
  generalize (X.Ω a.2)⁻¹ = w
  simp only [mul_pow, inv_pow, pow_succ, pow_zero]; field_simp

theorem padicEmbedding_congr {σ w} (h : Induces X.ι σ w) {x y : Af k} (e : Ad.ev w x = Ad.ev w y) : pe X σ x = pe X σ y := by
  obtain ⟨f, -, -, -, c⟩ := padicEmb_spec h
  rw [← padicEmb_eq_padicEmbHom, c, c]; exact congrArg f e

theorem sum_repr (τ : F →+* ℂ) (x : F) : ∑ i, τ (β i) * res k τ (β.repr x i) = τ x := by
  conv_rhs => rw [← β.sum_repr x]
  simp only [map_sum, Algebra.smul_def, map_mul, RingHom.comp_apply, mul_comm]

theorem sum_basis_mul_coordinate (b : (Af k)ˣ) (τ : F →+* ℂ) (x : F) : ∑ i, X.ι (τ (β i)) * (pe X (res k τ) (scaledAdelicCoordinates β b x i) * (pe X (res k τ) b)⁻¹) = X.ι (τ x) := by
  rw [← sum_repr β τ x, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [scaledAdelicCoordinates, AddMonoidHom.mk'_apply, map_mul, map_mul, padicEmbHom_algebraMap, mul_right_comm, mul_inv_cancel₀ (padicEmbHom_unit_ne_zero X _ b), one_mul]

variable {P : Set (Pl k)} {e₁ e₂ : (F →+* ℂ) → ℕ} {g₁ g₂ : F × F → ℂ} {U : Set (n → Af k)} {f : (n → Af k) → ℂ_[p]}

set_option maxHeartbeats 600000 in
theorem exists_boxes (he₁ : ∀ τ, e₁ τ ≠ 0 → ∃ w ∈ X.mixed, Induces X.ι (res k τ) w)
    (he₂ : ∀ τ, e₂ τ ≠ 0 → ∀ w, Induces X.ι (res k τ) w → w ∉ X.mixed ∧ (w ∈ P ↔ res k τ ∈ X.Φ))
    (b₁ : Bdd P X.mixed g₁) (b₂ : Bdd P X.mixedᶜ g₂) (p₁ : ∃ M ≠ 0, ∀ z z', Cong P X.mixed M z z' → g₁ z = g₁ z')
    (p₂ : ∃ M ≠ 0, ∀ z z', Cong P X.mixedᶜ M z z' → g₂ z = g₂ z')
    (hU : ∀ᶠ m : ℕ in big, ∀ z, g₂ z ≠ 0 → box X.mixedᶜ (cd β X.b P z) (m : k) ⊆ U) (cf : Continuous f)
    (hf : ∀ z, f (cd β X.b P z) = if cd β X.b P z ∈ box X.mixed 0 1 then X.ι (g₂ z * ∏ τ, τ (if res k τ ∈ X.Φ then z.2 else z.1) ^ e₂ τ) else 0)
    (W : ((n → Af k) → ℂ_[p]) → ℂ_[p]) (V : (n → Af k) → ℕ → (n → (k →+* ℂ) → ℕ) → ℂ_[p])
    (lin : ∀ (A : Type) [Fintype A] (a : A → ℂ_[p]) (g : A → _), (∀ q, Continuous (g q) ∧ HasCompactSupport (g q)) → W (∑ q, a q • g q) = ∑ q, a q * W (g q))
    (hW : ∀ (A A' : Type) [Fintype A] [Fintype A'] (a : A → ℂ_[p]) (a' : A' → ℂ_[p]) (x : A → _) (e : A' → _) (m : ℕ) g, m ≠ 0 →
      Continuous g ∧ HasCompactSupport g → (∀ q, box .univ (x q) (m : k) ⊆ U) →
      (∀ z, ∑ q, (box X.mixed (x q) (m : k)).indicator (fun _ => a q) (cd β X.b P z) = X.ι (g₁ z)) → (∀ q q', X.test (x q) m (e q') = g) →
      (∀ Y : _ → _ → ℂ_[p], ∑ q, a' q * ∏ i, ∏ σ with ∃ w ∈ X.mixed, Induces X.ι σ w, Y i σ ^ e q i σ = poly β X X.ι e₁ fun i σ => Y i σ * boxScalingFactor X σ) →
      W g = ∑ q, ∑ q', a q * a' q' * (X.per (e q') * V (x q) m (e q'))) :
    ∃ (A A' : Type) (_ : Fintype A) (_ : Fintype A') (a : A → ℂ) (a' : A' → ℂ) (x : A → _) (e : A' → _) (m : ℕ), m ≠ 0 ∧
      (∀ q, box .univ (x q) (m : k) ⊆ U) ∧ (∀ z, ∑ q, (box .univ (x q) (m : k)).indicator (fun _ => a q) (cd β X.b P z) = g₁ z * g₂ z) ∧
      (∀ Y, ∑ q, a' q * mono (e q) Y = poly β X (.id ℂ) (e₁ + e₂) Y) ∧
      W f = X.per (n := n) 0 * (∏ τ, osc X (res k τ) ^ (e₁ + e₂) τ) * ∑ q, ∑ q', X.ι (a q * a' q') * V (x q) m (e q') := by
  obtain ⟨_, M₁, p₁⟩ := p₁
  obtain ⟨_, M₂, p₂⟩ := p₂
  obtain ⟨m, m0, hU, ⟨s₁, -, d₁⟩, s₂, ne, d₂⟩ := (big_ne.and (hU.and ((b₁.decomp β X.b M₁ p₁).and (b₂.decomp β X.b M₂ p₂)))).exists
  obtain ⟨I₁, _, c₁, x₁, q₁, h₁, r₁⟩ := expand β X e₁
  obtain ⟨I₂, _, c₂, x₂, q₂, h₂, r₂⟩ := expand β X e₂
  replace r₁ := r₁ {σ | ∃ w ∈ X.mixed, Induces X.ι σ w} fun τ h => Finset.mem_filter.2 ⟨Finset.mem_univ _, he₁ τ h⟩
  replace r₂ := r₂ {σ | ∀ w ∈ X.mixed, ¬ Induces X.ι σ w} fun τ h => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun w a b => (he₂ τ h w b).1 a⟩
  have off {s t : Finset (k →+* ℂ)} {e} (h : ∀ Y : n → _ → ℂ_[p], ∏ i, ∏ σ ∈ s, Y i σ ^ e i σ = mono e Y) (d : ∀ σ ∈ s, σ ∉ t) (Y : n → _ → ℂ_[p]) :
      ∏ i, ∏ σ ∈ t, Y i σ ^ e i σ = 1 := by
    simpa +contextual [mono, d] using (h fun i σ => if σ ∈ t then Y i σ else 1).symm
  have ev (z) : poly β X X.ι e₂ (fun i σ => pe X σ (cd β X.b P z i) * boxScalingFactor X σ) = X.ι (∏ τ, τ (if res k τ ∈ X.Φ then z.2 else z.1) ^ e₂ τ) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun τ _ => ?_
    by_cases h : e₂ τ = 0; simp [h]
    obtain ⟨w, ind, -⟩ := existsUnique_induces X.ι (res k τ)
    simp only [padicEmbedding_congr X ind (ev_mixedCoordinates ..), (he₂ τ h w ind).2, boxScalingFactor, map_pow]
    split_ifs
    · rw [sum_basis_mul_coordinate]
    · rw [← sum_basis_mul_coordinate β X X.b⁻¹ τ z.1, map_units_inv, inv_inv]
  have dense := denseRange_coordinates_places β X.b P
  generalize cd β X.b P = ζ at *
  obtain ⟨x, hx, hx'⟩ : ∃ x : s₂ × s₁ → _, (∀ q, box X.mixed (x q) (m : k) = box X.mixed (ζ q.2) m) ∧ ∀ q, box X.mixedᶜ (x q) (m : k) = box X.mixedᶜ (ζ q.1) m := by
    refine ⟨fun q => idem X.mixed • ζ q.2 + idem X.mixedᶜ • ζ q.1, fun q => ?_, fun q => ?_⟩ <;> ext y <;> simp +contextual [mem_box, Ad.ev_idem]
  have all (q y) : y ∈ box .univ (x q) (m : k) ↔ y ∈ box X.mixedᶜ (ζ q.1) (m : k) ∧ y ∈ box X.mixed (ζ q.2) (m : k) := by
    simp only [← hx, ← hx', mem_box, ← forall_and, ← or_imp, Set.mem_compl_iff, em', Set.mem_univ]
  have sub (q) : box .univ (x q) (m : k) ⊆ U := fun y h => hU _ (ne _ q.1.2) ((all q y).1 h).1
  refine ⟨s₂ × s₁, I₂ × I₁, inferInstance, inferInstance, fun q => g₂ q.1 * g₁ q.2, fun q => c₂ q.1 * c₁ q.2, x, fun q => x₂ q.1 + x₁ q.2, m, m0, sub,
    fun z => ?_, fun Y => ?_, ?_⟩
  · rw [mul_comm, ← d₁ z, ← d₂ z, Finset.sum_mul_sum, Fintype.sum_prod_type]; simp only [Set.indicator_apply, all, ite_zero_mul_ite_zero]
  · rw [show poly β X _ (e₁ + e₂) Y = poly β X (.id ℂ) e₂ Y * poly β X (.id ℂ) e₁ Y by
      rw [mul_comm]; simp only [poly, Pi.add_apply, pow_add, Finset.prod_mul_distrib], ← q₁, ← q₂, Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [mono_add, RingHom.id_apply, mul_mul_mul_comm (c₂ _) (c₁ _)]
  have ct (q : s₂ × I₂) := X.continuous_test (ζ q.1) m0 (x₂ q.2)
  have : f = ∑ q : s₂ × I₂, (X.ι (g₂ q.1) * X.ι (c₂ q.2) * ∏ τ, boxScalingFactor X (res k τ) ^ e₂ τ) • X.test (ζ q.1) m (x₂ q.2) := by
    refine dense.equalizer cf (by rw [Finset.sum_fn]; exact continuous_finset_sum _ fun q _ => continuous_const.mul (ct q).1) (funext fun z => ?_)
    simp only [Function.comp_apply, hf, Finset.sum_apply, Pi.smul_apply, CMTypeData.test, Set.indicator_apply, Set.mem_inter_iff, r₂, padicEmb_eq_padicEmbHom]
    split_ifs with h; swap; simp [h]
    rw [map_mul, ← ev, poly_scale, ← q₂, ← d₂ z, map_sum, Finset.sum_mul _ _ (∏ _, _), Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
    simp only [h, and_true, smul_eq_mul]; split_ifs; ring; simp
  rw [this, lin _ _ _ ct]
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => .trans (Finset.sum_congr rfl fun r _ => ?_) Finset.sum_comm
  rw [hW s₁ I₁ (fun q => X.ι (g₁ q)) (fun r => X.ι (c₁ r) * ∏ τ, boxScalingFactor X (res k τ) ^ e₁ τ) (fun t => x (q, t)) (fun t => x₂ r + x₁ t) m _ m0 (ct (q, r))
    (fun _ => sub _) (fun z => by simp only [hx, ← d₁ z, map_sum, apply_ite X.ι, map_zero, Set.indicator_apply]) (fun t t' => ?_) fun Y => ?_]
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    have := per_eq X (x₂ r + x₁ t')
    simp only [mono_add, h₁, h₂] at this
    simp only [map_mul, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    linear_combination X.ι (g₂ q) * X.ι (c₂ r) * X.ι (g₁ t) * X.ι (c₁ t') * V (x (q, t)) m (x₂ r + x₁ t') * this
  · simp only [CMTypeData.test, hx', Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    exact congrArg _ (funext fun y => by rw [off (r₁ t') (by simp only [Finset.mem_filter]; exact fun σ ⟨_, w, a, b⟩ h => h.2 w a b), mul_one])
  · rw [poly_scale, ← q₁, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, r₁]
    rw [off (r₂ r) (by simp)]; ring

end ArtinSoluble.C.Zeta.Flip.ThetaClass
