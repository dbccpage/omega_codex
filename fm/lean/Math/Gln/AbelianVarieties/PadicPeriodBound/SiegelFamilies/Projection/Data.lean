import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Projection.ReducedFibres
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.Fields

open MvPolynomial Topology
open Filter hiding map map_map map_injective
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.I
abbrev PP (n : ℕ) (R : Type) [CommRing R] := Polynomial (MP (Fin n) R)

@[ext] structure ProjectionData₂ (R σ : Type) [CommRing R] (n m : ℕ) where
  s : Fin m → MP σ R
  lam : σ → R
  t : Fin n → MP σ R
  a : MP σ R
  d : MP (Fin n) R
  A : PP n R
  U : PP n R
  W : PP n R
  P : σ → PP n R
  Q : σ → σ → PP n R

namespace ProjectionData₂
variable {R R' σ : Type} [CommRing R] [CommRing R'] [Fintype σ] {n m : ℕ} (D : ProjectionData₂ R σ n m) (π : σ → σ → σ)
def mp (φ : R →+* R') : ProjectionData₂ R' σ n m := ⟨fun k => map φ (D.s k), fun i => φ (D.lam i), fun i => map φ (D.t i), map φ D.a, map φ D.d,
  D.A.map (map φ), D.U.map (map φ), D.W.map (map φ), fun i => (D.P i).map (map φ), fun i j => (D.Q i j).map (map φ)⟩
def y (j : R →+* R') (x : σ → R') : MP (Fin n) R →+* R' := eval₂Hom j fun i => eval₂ j x (D.t i)
def ev (j : R →+* R') (x : σ → R') (B : PP n R) : R' := B.eval₂ (D.y j x) (eval₂ j x D.a)
def E (j : R →+* R') (x : σ → R') : Option (σ ⊕ σ) → R'
  | none => D.ev j x D.A
  | some (.inl i) => D.y j x D.d * x i - D.ev j x (D.P i)
  | some (.inr β) => ∑ δ, D.ev j x (D.Q β δ) * x (π β δ) - D.y j x D.d
def G : Option (Fin m) → MP σ R
  | none => lf D.lam - 1
  | some k => D.s k
structure Alg : Prop where
  mo : D.A.Monic
  et : D.U * D.A + D.W * D.A.derivative = Polynomial.C D.d
  eq : ∀ o, D.E π C X o ∈ Ideal.span (Set.range D.G)

variable {A : Type} [CommRing A]
theorem hom_y (j : R →+* R') (x) (f : R' →+* A) : f.comp (D.y j x) = D.y (f.comp j) (f ∘ x) := by
  refine ringHom_ext (fun r => ?_) fun i => ?_ <;> simp [y, eval₂_comp_left]
theorem hom_ev (j : R →+* R') (x) (f : R' →+* A) (B) : f (D.ev j x B) = D.ev (f.comp j) (f ∘ x) B := by
  rw [ev, Polynomial.hom_eval₂, hom_y, eval₂_comp_left, ev]
theorem hom_E (j : R →+* R') (x) (f : R' →+* A) (o) : f (D.E π j x o) = D.E π (f.comp j) (f ∘ x) o := by
  rcases o with _ | i | β <;> simp [E, hom_ev, ← hom_y]
theorem mp_y (φ : R →+* R') (j : R' →+* A) (x) : ((D.mp φ).y j x).comp (map φ) = D.y (j.comp φ) x := by
  refine ringHom_ext (fun r => ?_) fun i => ?_ <;> simp [y, mp, eval₂_map]
theorem mp_ev (φ : R →+* R') (j : R' →+* A) (x B) : (D.mp φ).ev j x (B.map (map φ)) = D.ev (j.comp φ) x B := by
  rw [ev, Polynomial.eval₂_map, mp_y, ev, mp, eval₂_map]
theorem mp_E (φ : R →+* R') (j : R' →+* A) (x o) : (D.mp φ).E π j x o = D.E π (j.comp φ) x o := by
  rcases o with _ | i | β <;> simp only [E, ← mp_ev, ← mp_y] <;> rfl
theorem map_E (φ : R →+* R') (o) : map φ (D.E π C X o) = (D.mp φ).E π C X o := by
  rw [hom_E, mp_E]
  congr 1
  · ext1 r; simp
  · ext1 i; simp
theorem map_G (φ : R →+* R') (o) : map φ (D.G o) = (D.mp φ).G o := by
  rcases o with _ | k <;> simp [G, mp, lf]
variable {D π}
theorem Alg.mp (h : D.Alg π) (φ : R →+* R') : (D.mp φ).Alg π := by
  refine ⟨h.mo.map _, ?_, fun o => ?_⟩
  · simpa [ProjectionData₂.mp, Polynomial.derivative_map] using congrArg (Polynomial.map (map φ)) h.et
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (h.eq o)
    rw [← map_E, ← hc, map_sum]
    exact sum_mem fun k _ => by rw [smul_eq_mul, map_mul, map_G]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
theorem Alg.pt (h : D.Alg π) (j : R →+* A) (x : σ → A) (h0 : ∀ k, eval₂ j x (D.s k) = 0) (h1 : ∑ i, j (D.lam i) * x i = 1) (o) : D.E π j x o = 0 := by
  have : Ideal.span (Set.range D.G) ≤ RingHom.ker (eval₂Hom j x) := Ideal.span_le.2 (by
    rintro _ ⟨_ | k, rfl⟩ <;> simp [G, h0, eval2_linearForm_eq_sum, h1])
  have := RingHom.mem_ker.1 (this (h.eq o))
  rw [hom_E] at this
  convert this using 2
  · ext1 r; simp
  · ext1 i; simp

section
variable {α : Type} {H : Filter α} {S : α → Type} [∀ c, CommRing (S c)] {j : ∀ c, S c →+* R}
theorem ev_mv (h : ∀ r, ∀ᶠ c in H, r ∈ (j c).range) {τ : Type} (f : MP τ R) : ∀ᶠ c in H, f ∈ (map (j c)).range := by
  induction f using MvPolynomial.induction_on with
  | C r => exact (h r).mono fun c ⟨x, e⟩ => ⟨C x, by rw [map_C, e]⟩
  | add p q hp hq => exact (hp.and hq).mono fun c h => add_mem h.1 h.2
  | mul_X p i hp => exact hp.mono fun c h => mul_mem h ⟨X i, map_X _ _⟩
theorem eventually_mem_range_polynomial_map (h : ∀ r, ∀ᶠ c in H, r ∈ (j c).range) (f : Polynomial R) : ∀ᶠ c in H, f ∈ (Polynomial.mapRingHom (j c)).range := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => exact (hp.and hq).mono fun c h => add_mem h.1 h.2
  | monomial k r => exact (h r).mono fun c ⟨x, e⟩ => ⟨Polynomial.monomial k x, by simp [e]⟩
theorem Alg.lift (hD : D.Alg π) (h : ∀ r, ∀ᶠ c in H, r ∈ (j c).range) (inj : ∀ c, Function.Injective (j c)) :
    ∀ᶠ c in H, ∃ D' : ProjectionData₂ (S c) σ n m, D'.mp (j c) = D ∧ D'.Alg π := by
  choose g hg using fun o => (Submodule.mem_span_range_iff_exists_fun _).1 (hD.eq o)
  have p := eventually_mem_range_polynomial_map (ev_mv h (τ := Fin n))
  filter_upwards [eventually_all.2 fun k => ev_mv h (D.s k), eventually_all.2 fun k => h (D.lam k), eventually_all.2 fun k => ev_mv h (D.t k),
    ev_mv h D.a, ev_mv h D.d, p D.A, p D.U, p D.W, eventually_all.2 fun k => p (D.P k), eventually_all.2 fun k => eventually_all.2 fun k' => p (D.Q k k'),
    eventually_all.2 fun k => eventually_all.2 fun k' => ev_mv h (g k k')] with c h1 h2 h3 ⟨a, h4⟩ ⟨d, h5⟩ ⟨A, h6⟩ ⟨U, h7⟩ ⟨W, h8⟩ h9 h10 h11
  choose s h1 using h1
  choose lam h2 using h2
  choose t h3 using h3
  choose P h9 using h9
  choose Q h10 using h10
  choose g' h11 using h11
  have e : (ProjectionData₂.mk s lam t a d A U W P Q).mp (j c) = D :=
    ProjectionData₂.ext (funext h1) (funext h2) (funext h3) h4 h5 h6 h7 h8 (funext h9) (funext₂ h10)
  refine ⟨_, e, ?_⟩
  generalize ProjectionData₂.mk s lam t a d A U W P Q = D' at e
  subst e
  have i2 := map_injective (σ := Fin n) _ (inj c)
  refine ⟨Polynomial.monic_of_injective i2 hD.mo, Polynomial.map_injective _ i2 ?_, fun o => ?_⟩
  · simpa [ProjectionData₂.mp, Polynomial.derivative_map] using hD.et
  · refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨g' o, map_injective _ (inj c) ?_⟩
    simp only [map_E, ← hg, map_sum, smul_eq_mul, map_mul, h11, map_G]
end

variable {F : Type} [NormedField F] (D)
def nz {F : Type} [Field F] (j : R →+* F) (x : σ → F) : σ → F := (∑ i, j (D.lam i) * x i)⁻¹ • x
def PolynomialPointCondition (j : R →+* F) (x : σ → F) (B : PP n R) : Prop := ∀ k, ‖D.y j (D.nz j x) (B.coeff k)‖ ≤ 1
structure IsNormalisedPoint (j : R →+* F) (x : σ → F) : Prop where
  l : ∑ i, j (D.lam i) * x i ≠ 0
  d : ‖D.y j (D.nz j x) D.d‖ = 1
  ip : D.PolynomialPointCondition j x D.A ∧ D.PolynomialPointCondition j x D.W ∧ (∀ i, D.PolynomialPointCondition j x (D.P i)) ∧ ∀ β δ, D.PolynomialPointCondition j x (D.Q β δ)
theorem projectionData_map_matrix_condition_iff (φ : R →+* R') (j : R' →+* F) (x B) : (D.mp φ).PolynomialPointCondition j x (B.map (map φ)) ↔ D.PolynomialPointCondition (j.comp φ) x B := by
  simp only [PolynomialPointCondition, ← mp_y, Polynomial.coeff_map]; rfl
theorem projectionData_map_point_condition_iff (φ : R →+* R') (j : R' →+* F) (x) : (D.mp φ).IsNormalisedPoint j x ↔ D.IsNormalisedPoint (j.comp φ) x := by
  have e : (D.mp φ).y j ((D.mp φ).nz j x) (D.mp φ).d = D.y (j.comp φ) (D.nz (j.comp φ) x) D.d := by rw [← mp_y]; rfl
  constructor <;> rintro ⟨a, b, c⟩
  · exact ⟨a, e ▸ b, by simp only [← projectionData_map_matrix_condition_iff]; exact c⟩
  · exact ⟨a, e ▸ b, by simp only [← projectionData_map_matrix_condition_iff] at c; exact c⟩
variable {D}
theorem IsNormalisedPoint.near [IsUltrametricDist F] {α : Type} {H : Filter α} {ψ : α → R →+* F} {ι : R →+* F} {x : σ → F}
    (h : ∀ r, Tendsto (fun a => ψ a r) H (𝓝 (ι r))) (hD : D.IsNormalisedPoint ι x) : ∀ᶠ a in H, D.IsNormalisedPoint (ψ a) x := by
  have l := tendsto_finsetSum Finset.univ fun i _ => (h (D.lam i)).mul_const (x i)
  have y : ∀ q, Tendsto (fun a => D.y (ψ a) (D.nz (ψ a) x) q) H (𝓝 (D.y ι (D.nz ι x) q)) :=
    tend_mv h fun i => tend_mv h (fun i => (l.inv₀ hD.l).mul_const (x i)) _
  have ip : ∀ B, D.PolynomialPointCondition ι x B → ∀ᶠ a in H, D.PolynomialPointCondition (ψ a) x B := fun B hB => by
    filter_upwards [(eventually_all_finset B.support).2 fun k _ => (y (B.coeff k)).eventually
      ((IsUltrametricDist.isOpen_closedBall (0 : F) one_ne_zero).mem_nhds (mem_closedBall_zero_iff.2 (hB k)))] with a ha k
    by_cases e : k ∈ B.support
    · exact mem_closedBall_zero_iff.1 (ha k e)
    · simp [Polynomial.notMem_support_iff.1 e]
  filter_upwards [l.eventually_ne hD.l, (y D.d).eventually ((IsUltrametricDist.isOpen_sphere (x := (0 : F)) one_ne_zero).mem_nhds
    (mem_sphere_zero_iff_norm.2 hD.d)), ip _ hD.ip.1, ip _ hD.ip.2.1, eventually_all.2 fun i => ip _ (hD.ip.2.2.1 i),
    eventually_all.2 fun i => eventually_all.2 fun k => ip _ (hD.ip.2.2.2 i k)] with a h1 h2 h3 h4 h5 h6
  exact ⟨h1, mem_sphere_zero_iff_norm.1 h2, h3, h4, h5, h6⟩

theorem exists_numberField_denominator_of_finite (c : Set Qb) (hc : c.Finite) {b₀ : ℕ} (hb : b₀ ≠ 0) : ∃ (K : IntermediateField ℚ ℂ) (b : ℕ), FiniteDimensional ℚ K ∧ b ≠ 0 ∧ b₀ ∣ b ∧
    ∀ x ∈ c, x.1 ∈ IntegersAwayFrom₂ K b := by
  have f : Finite (Subtype.val '' c : Set ℂ) := hc.image _
  have := hc.fintype
  have fd := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := (Subtype.val '' c : Set ℂ)) (by rintro _ ⟨x, -, rfl⟩; exact x.2)
  choose M M0 hM using fun x : c => Z.clear _ x.1.1 (IntermediateField.subset_adjoin ℚ (Subtype.val '' c : Set ℂ) ⟨_, x.2, rfl⟩)
  have ne : b₀ * ∏ x, M x ≠ 0 := mul_ne_zero hb (Finset.prod_ne_zero_iff.2 fun x _ => M0 x)
  exact ⟨_, _, fd, ne, dvd_mul_right _ _, fun x hx => hM ⟨x, hx⟩ _ ne ((Finset.dvd_prod_of_mem _ (Finset.mem_univ _)).mul_left _)⟩

theorem descend {p : ℕ} [Fact p.Prime] (io : ℂ ≃+* ℂ_[p]) {D : ProjectionData₂ ℂ_[p] σ n m} (hD : D.Alg π) {x} (hN : D.IsNormalisedPoint (RingHom.id _) x) (s : Fin m → MP σ Qb)
    (hs : ∀ k, D.s k = map (io.toRingHom.comp (algebraMap Qb ℂ)) (s k)) (c₀ : Set Qb) (hc : c₀.Finite) {b₀ : ℕ} (hb : b₀ ≠ 0) :
    ∃ (K : IntermediateField ℚ ℂ) (b : ℕ) (D' : ProjectionData₂ (IntegersAwayFrom₂ K b) σ n m), FiniteDimensional ℚ K ∧ b ≠ 0 ∧ b₀ ∣ b ∧ (∀ x ∈ c₀, x.1 ∈ IntegersAwayFrom₂ K b) ∧
      D'.Alg π ∧ D'.IsNormalisedPoint (io.toRingHom.comp (IntegersAwayFrom₂ K b).subtype) x ∧ ∀ k, map (IntegersAwayFrom₂ K b).subtype (D'.s k) = map (algebraMap Qb ℂ) (s k) := by
  classical
  obtain ⟨c, D₀, rfl, h₀⟩ := (hD.lift (H := atTop) (j := fun c : Finset ℂ_[p] => (Subring.closure (c : Set ℂ_[p])).subtype)
    (fun r => (eventually_ge_atTop {r}).mono fun c hc => ⟨⟨r, Subring.subset_closure (hc (Finset.mem_singleton_self r))⟩, rfl⟩)
    fun _ => Subtype.val_injective).exists
  letI := (io.toRingHom.comp (algebraMap Qb ℂ)).toAlgebra
  have : IsAlgClosed Qb := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨G, nb, h1, h2⟩ := spec (k := Qb) ((Z.dense p io).mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)) c
  obtain ⟨φ, k1, k2⟩ := ((((D₀.projectionData_map_point_condition_iff _ _ x).1 hN).near (ψ := fun φ => (algebraMap Qb ℂ_[p]).comp φ) h1).and h2).exists
  obtain ⟨K, b, fd, b0, b1, hK⟩ := exists_numberField_denominator_of_finite (c₀ ∪ Set.range fun r : c => φ ⟨r, Subring.subset_closure r.2⟩) (hc.union (Set.finite_range _)) hb
  have mem : ∀ r, ((algebraMap Qb ℂ).comp φ) r ∈ IntegersAwayFrom₂ K b := by
    rintro ⟨r, hr⟩
    induction hr using Subring.closure_induction with
    | mem r hr => exact hK _ (.inr ⟨⟨r, hr⟩, rfl⟩)
    | zero => exact (map_zero ((algebraMap Qb ℂ).comp φ)).symm ▸ zero_mem _
    | one => exact (map_one ((algebraMap Qb ℂ).comp φ)).symm ▸ one_mem _
    | add x y hx hy a b => exact (map_add ((algebraMap Qb ℂ).comp φ) ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ add_mem a b
    | neg x hx a => exact (map_neg ((algebraMap Qb ℂ).comp φ) ⟨x, hx⟩).symm ▸ neg_mem a
    | mul x y hx hy a b => exact (map_mul ((algebraMap Qb ℂ).comp φ) ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ mul_mem a b
  refine ⟨K, b, D₀.mp (RingHom.codRestrict _ _ mem), fd, b0, b1, fun x hx => hK x (.inl hx), h₀.mp _, (D₀.projectionData_map_point_condition_iff _ _ x).2 k1, fun k => ?_⟩
  ext d
  have := congrArg (fun f => f.coeff d) (hs k)
  simp only [ProjectionData₂.mp, coeff_map] at this ⊢
  exact congrArg (algebraMap Qb ℂ) (k2 _ _ this)

end ProjectionData₂
end MumfordTateTateForms.LG.LevelRing.I
