import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TateAlgebra
import Gln.ForMathlib.Compatibility.MemLp
open Filter Topology
namespace ArtinSoluble.L.Chars.Polydisc
open Tate CommGroup
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {ι G C : Type} {n : ℕ} [CommGroup G] [TopologicalSpace G] [NontriviallyNormedField C] [IsUltrametricDist C]
  {g : Fin n → G} {ρ : Fin n → ℝ} {χ χ₀ η : Chars G C} {X X' Y U : Set (Chars G C)} {f : Chars G C → C} {a b : G}

def tors (χ : Chars G C) : torsion G →* Cˣ := χ.toMonoidHom.comp (torsion G).subtype
variable (g ρ χ₀) in
def disc : Set (Chars G C) := {χ | tors χ = tors χ₀ ∧ ∀ i, ‖(χ (g i) : C) - 1‖ ≤ ρ i}

variable (C g) in
structure Coord : Prop where
  free : ∀ (χ₀ : Chars G C) (b : Fin n → C), (∀ i, ‖b i - 1‖ < 1) → ∃ χ, tors χ = tors χ₀ ∧ ∀ i, (χ (g i) : C) = b i
  dense : Dense (Subgroup.closure (↑(torsion G) ∪ Set.range g) : Set G)

variable (C a b) in
def Sep : Prop := ∃ η : Chars G C, η a = 1 ∧ ¬ IsOfFinOrder (η b)

def Thin (X : Set (Chars G C)) : Prop := ∀ U, Affinoid U → ∃ s : Set ((G × C) × G × C), s.Finite ∧ (∀ x ∈ s, Sep C x.1.1 x.2.1 ∧ Sep C x.2.1 x.1.1) ∧
  ∀ χ ∈ U, χ ∉ X → ∃ x ∈ s, (χ x.1.1 : C) = x.1.2 ∧ (χ x.2.1 : C) = x.2.2

theorem Thin.of_forall [Finite ι] {Z : ι → Set (Chars G C)} (h : ∀ i, Thin (Z i)) (le : ∀ χ, (∀ i, χ ∈ Z i) → χ ∈ X) : Thin X := fun U hU => by
  choose s fin sep k using fun i => h i U hU
  exact ⟨_, Set.finite_iUnion fin, fun x m => (Set.mem_iUnion.1 m).elim (sep · x), fun χ m n =>
    (not_forall.1 (mt (le χ) n)).elim fun i n => (k i χ m n).imp fun _ => And.imp_left (Set.mem_iUnion_of_mem i)⟩

theorem cont (a : G) : Continuous fun χ : Chars G C => (χ a : C) := Units.continuous_val.comp (continuous_eval_const a)
theorem lim {V : Type} [NormedAddCommGroup V] [NormedSpace C V] {f : Chars G C → V} (h : Approx U f) (m : U ∈ 𝓝 χ) : Tendsto f (𝓝[X] χ) (𝓝 (f χ)) :=
  (h.tendsto (χ := id) m (mem_of_mem_nhds m) fun a => (cont a).tendsto χ).mono_left nhdsWithin_le_nhds

variable [IsFiniteZpModule p G] [NormedAlgebra ℚ_[p] C] [CompleteSpace C] [IsAlgClosed C]
include hp

open Classical in
theorem hol_ind (τ : torsion G →* Cˣ) : Approx U fun χ => if tors χ = τ then (1 : C) else 0 := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  have := Fintype.ofFinite (torsion G)
  refine (UnifLim.sum .univ fun (t : torsion G) _ => .of_comb (.single (M := monomials G C) ⟨t, rfl⟩ ((τ t : C)⁻¹ * (Fintype.card (torsion G) : C)⁻¹))).approx.congr fun χ _ => ?_
  have e : (Units.coeHom C).comp (tors χ / τ) = 1 ↔ tors χ = τ := by simp [DFunLike.ext_iff, div_eq_one_iff_eq, Units.val_inj]
  have : ∑ t : torsion G, (χ t : C) * (τ t : C)⁻¹ = _ := .trans (by simp [tors, div_eq_mul_inv]) (sum_hom_units ((Units.coeHom C).comp (tors χ / τ)))
  simp only [smul_eq_mul, ← mul_assoc, ← Finset.sum_mul, this, e]
  split_ifs
  exacts [mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), by rw [Nat.cast_zero, zero_mul]]

theorem glue (hU : Affinoid U) (h : ∀ χ₀, Approx {χ ∈ U | tors χ = tors χ₀} f) : Approx U f := by
  classical
  have := Fintype.ofFinite (torsion G →* Cˣ)
  refine UnifLim.approx (.of_approx 1 fun ε hε => ?_)
  choose a k using fun τ => h (Function.invFun tors τ) ε hε
  exact ⟨_, .sum .univ fun τ _ => ((hol_ind τ).mul hU (Hol.poly (a τ) U hU)).unif, fun χ m => by simpa using k (tors χ) χ ⟨m, (Function.invFun_eq ⟨χ, rfl⟩).symm⟩⟩

theorem tendsto_pow (η : Chars G C) : Tendsto (fun k : ℕ => η ^ p ^ k) atTop (𝓝 1) := by
  obtain ⟨r, -, lt, m⟩ := exists_ball η
  rw [((ContinuousMap.isInducing_postcomp (X := G) ⟨_, Units.continuous_val⟩ (Units.isEmbedding_val₀ (G₀ := C)).isInducing).comp
    (ContinuousMonoidHom.isInducing_toContinuousMap G Cˣ)).tendsto_nhds_iff, ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  exact fun ε hε => (eventually_pow_mem_ball p C (.univ : Set G) lt (half_pos hε)).mono fun k h x => (dist_eq_norm' _ _).trans_lt ((h η m x trivial).trans_lt (half_lt_self hε))

variable (C a) in
theorem root_le {m : ℕ} (m0 : m ≠ 0) : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ χ : Chars G C, ‖(χ (a ^ m) : C) - 1‖ ≤ 2⁻¹ → ‖(χ a : C) - 1‖ ≤ r := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  have : NeZero m := ⟨m0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C m
  have e := Polynomial.X_pow_sub_one_eq_prod (Nat.pos_of_ne_zero m0) hζ
  generalize Polynomial.nthRootsFinset m (1 : C) = S at e
  have t : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, (t.pow S.card).eventually_const_lt (u := 2⁻¹) (by norm_num),
    S.eventually_all.2 fun z _ => eventually_imp_distrib_left.2 (t.eventually_const_le (u := ‖z - 1‖))] with r hr big k χ h
  obtain ⟨z, i, le⟩ : ∃ z ∈ S, ‖χ a - z‖ ≤ r := by
    contrapose! big
    rw [show (χ (a ^ m) : C) - 1 = ∏ z ∈ S, (χ a - z) by simpa [Polynomial.eval_prod] using congrArg (Polynomial.eval (χ a : C)) e, norm_prod] at h
    exact (Finset.prod_const r).ge.trans ((Finset.prod_le_prod₀ (fun _ _ => hr.1.le) fun z i => (big z i).le).trans h)
  have lt := norm_sub_one_lt χ a
  simp only [← dist_eq_norm] at le k lt ⊢
  exact (dist_triangle_max _ z _).trans (max_le le (k z i ((dist_triangle_max _ (χ a : C) _).trans_lt (max_lt ((dist_comm _ _).trans_lt (le.trans_lt hr.2)) lt))))

variable (C g) in
theorem exists_mem_ball_of_norm_sub_one_le (I : Set (Fin n)) (lt : ∀ i, ρ i < 1) :
    ∃ r < 1, ∀ χ : Chars G C, (∀ i ∈ I, ‖(χ (g i) : C) - 1‖ ≤ ρ i) → χ ∈ ball C (closure (Subgroup.closure (↑(torsion G) ∪ g '' I) : Set G)) r := by
  obtain ⟨r, t, k, hr⟩ := ((eventually_all.2 fun t : torsion G => root_le C t.1 (IsOfFinOrder.orderOf_pos t.2).ne').and
    ((eventually_all.2 fun i => eventually_mem_set.2 (Ioo_mem_nhdsLT (lt i))).and (Ioo_mem_nhdsLT zero_lt_one))).exists
  refine ⟨r, hr.2, fun χ h => ?_⟩
  rw [ball_closure hr.1.le hr.2]
  rintro x (m | ⟨i, m, rfl⟩)
  exacts [t ⟨x, m⟩ χ (by rw [pow_orderOf_eq_one]; simp), (h i m).trans (k i).1.le]

section
variable (hg : Coord C g) (hρ : ∀ i, IsRad C (ρ i))
include hρ

theorem disc_nhds (m : χ ∈ disc g ρ χ₀) : disc g ρ χ₀ ∈ 𝓝 χ := by
  have := (lim (X := .univ) (χ := χ) (hol_ind (tors χ₀)) univ_mem).eventually_ne (b₂ := 0) (by simp [m.1])
  refine Eventually.and (by simpa using this) (eventually_all.2 fun i => ?_)
  simpa [dist_eq_norm] using ((cont (g i)).tendsto χ).eventually_mem ((IsUltrametricDist.isOpen_closedBall 1 (hρ i).pos.ne').mem_nhds (mem_closedBall_iff_norm.2 (m.2 i)))

theorem disc_mul (h : η ∈ disc g ρ 1) (m : χ ∈ disc g ρ χ₀) : η * χ ∈ disc g ρ χ₀ :=
  ⟨(congrArg₂ (· * ·) h.1 m.1).trans (one_mul (tors χ₀)), fun i => mul_mem_ball (D := {g i}) (hρ i).lt (fun _ e => e ▸ h.2 i) (fun _ e => e ▸ m.2 i) _ rfl⟩

include hg
theorem disc_aff (χ₀ : Chars G C) : Affinoid (disc g ρ χ₀) :=
  have ⟨_, lt, k⟩ := exists_mem_ball_of_norm_sub_one_le C g .univ fun i => (hρ i).lt
  (affinoid_ball lt).mono fun χ m x _ => k χ (fun i _ => m.2 i) x (by rw [Set.image_univ]; exact hg.dense x)

theorem poly_dense (h : Approx (disc g ρ χ₀) f) {t : Fin n → Chars G C → C} {ϖ : Fin n → C} (e : ∀ i (χ : Chars G C), (χ (g i) : C) = 1 + ϖ i * t i χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin n) C, ∀ χ ∈ disc g ρ χ₀, ‖f χ - P.eval (t · χ)‖ ≤ ε := by
  obtain ⟨u, hu, k⟩ := h.unif ε hε
  suffices ∃ P : MvPolynomial (Fin n) C, ∀ χ ∈ disc g ρ χ₀, ‖u χ - P.eval (t · χ)‖ ≤ ε from
    this.imp fun P l χ m => by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (k χ m) (l χ m))
  clear k
  induction hu with
  | add _ _ a b => exact a.elim fun P a => b.elim fun Q b => ⟨P + Q, fun χ m => by
      simpa [add_sub_add_comm] using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a χ m) (b χ m))⟩
  | single m v =>
    obtain ⟨x, rfl⟩ := m
    obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt hε ‖v‖
    have := hg.dense x
    rw [← closure_submonoidClosure_eq_closure_subgroupClosure, mem_closure_iff_frequently] at this
    obtain ⟨y, m, k⟩ := (this.and_eventually (((continuous_div_left' x).tendsto' x 1 (div_self' x)).eventually ((disc_aff hg hρ χ₀).equi δ δ0))).exists
    obtain ⟨P, eP⟩ : ∃ P : MvPolynomial (Fin n) C, ∀ χ ∈ disc g ρ χ₀, P.eval (t · χ) = χ y := by
      clear k
      induction m using Submonoid.closure_induction with
      | one => exact ⟨1, by simp⟩
      | mul _ _ _ _ a b => exact a.elim fun P a => b.elim fun Q b => ⟨P * Q, fun χ m => by simp [a χ m, b χ m]⟩
      | mem y m =>
        obtain m | ⟨i, rfl⟩ := m
        exacts [⟨.C (χ₀ y), fun χ k => by simp [show χ y = χ₀ y from DFunLike.congr_fun k.1 ⟨y, m⟩]⟩, ⟨1 + .C (ϖ i) * .X i, by simp [e]⟩]
    refine ⟨P * .C v, fun χ m => le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (k χ m) (norm_nonneg v)).trans lt.le)⟩
    simp [eP χ m, ← sub_mul, div_sub_one, Chars.norm_eq_one, mul_comm ‖v‖]

theorem main (χ₀ : Chars G C) : TateAlg.Good (pt (U := disc g ρ χ₀)) ∧ ∀ {ι : Type} [Finite ι] (f : ι → tateAlg (disc g ρ χ₀)), ∃ χ, ∀ i ψ, ‖pt ψ (f i)‖ ≤ ‖pt χ (f i)‖ := by
  choose ϖ hϖ using fun i => (hρ i).ex
  have h0 : ∀ i, ϖ i ≠ 0 := fun i => norm_pos_iff.1 ((hρ i).pos.trans_eq (hϖ i).symm)
  have hU := disc_aff hg hρ χ₀
  refine (TateAlg.main (pt (U := disc g ρ χ₀)) (fun i => res ((Approx.const (ϖ i)⁻¹).mul hU ((Approx.apply (g i)).sub (.const 1))))
    (fun f h => Subtype.ext (funext h)) (fun f => ?_) (fun χ i => ?_) (fun t ht => ?_) (fun f ε hε => ?_) fun F hF => ?_).imp_right And.left
  · obtain ⟨f, h, rfl⟩ := exists_res hU f
    exact (h.unif.bdd hU.unif).imp fun _ h χ => h _ χ.2
  · rw [pt_res, norm_mul, norm_inv, hϖ]; exact inv_mul_le_one_of_le₀ (χ.2.2 i) (hρ i).pos.le
  · have le (i) : ‖ϖ i * t i + 1 - 1‖ ≤ ρ i := by simpa using norm_mul_le_of_le (hϖ i).le (ht i)
    obtain ⟨χ, e, h⟩ := hg.free χ₀ _ fun i => (le i).trans_lt (hρ i).lt
    exact ⟨⟨χ, e, fun i => h i ▸ le i⟩, fun i => by simp [h, h0]⟩
  · obtain ⟨f, h, rfl⟩ := exists_res hU f
    exact (poly_dense hg hρ h (ϖ := ϖ) (t := fun i χ => (ϖ i)⁻¹ * (χ (g i) - 1)) (by simp [h0]) hε).imp fun P k χ => by rw [MvPolynomial.comp_aeval_apply]; exact k χ χ.2
  · obtain ⟨F, rfl⟩ := Subtype.val_injective.surjective_comp_right F
    refine ⟨res (f := F) (UnifLim.approx (.of_approx 1 fun ε hε => ?_)), fun _ => rfl⟩
    obtain ⟨f, k⟩ := hF ε hε
    obtain ⟨f, h, rfl⟩ := exists_res hU f
    exact ⟨f, h.unif, fun χ hχ => (k ⟨χ, hχ⟩).trans (one_mul ε).ge⟩

theorem relPrime (ab : Sep C a b) (ba : Sep C b a) (α β : C) :
    IsRelPrime (res (U := disc g ρ χ₀) ((Approx.apply a).sub (.const α))) (res ((Approx.apply b).sub (.const β))) := fun d du dv => by
  have gd := (main hg hρ χ₀).1
  have := gd.domain; have := gd.ufd
  have hU := disc_aff hg hρ χ₀
  obtain ⟨d, hd, rfl⟩ := exists_res hU d
  refine gd.isUnit fun χ (z : d χ = 0) => ?_
  have small : ∀ {a b : G}, Sep C a b → ∃ η : Chars G C, (∀ k : ℤ, η ^ k ∈ disc g ρ 1) ∧ η a = 1 ∧ ¬ IsOfFinOrder (η b) := fun ⟨η, e, n⟩ => by
    obtain ⟨k, m⟩ := ((tendsto_pow η).eventually_mem (disc_nhds (g := g) (χ₀ := 1) hρ ⟨rfl, fun i => by simpa using (hρ i).pos.le⟩)).exists
    refine ⟨η ^ p ^ k, fun l => ⟨MonoidHom.ext fun t => ?_, fun i => zpow_mem_ball (D := {g i}) (hρ i).lt (fun _ e => e ▸ m.2 i) l _ rfl⟩, by simp [e], by simp [n, hp.out.ne_zero]⟩
    exact (Chars.zpow_apply _ l t.1).trans ((congrArg (· ^ l) (DFunLike.congr_fun m.1 t)).trans (one_zpow l))
  have u0 : res (U := disc g ρ χ₀) ((Approx.apply a).sub (.const α)) ≠ 0 := fun e => by
    obtain ⟨η, m, -, n⟩ := small ba
    have : η a = 1 := by simpa using (congrArg (pt ⟨_, disc_mul hρ (m 1) χ.2⟩) e).trans (congrArg (pt χ) e).symm
    exact n (this ▸ .one)
  obtain ⟨η, m, e, n⟩ := small ab
  have tr : ∀ (k : ℤ) {f : Chars G C → C}, Approx (disc g ρ χ₀) f → Approx (disc g ρ χ₀) fun χ => f (η ^ k * χ) := fun k _ h => h.affine hU _ (.id G) fun _ => disc_mul hρ (m k)
  obtain ⟨u, hu, eu⟩ := of_dvd hU du
  obtain ⟨v, -, ev⟩ := of_dvd hU dv
  have dk : ∀ k, res (tr k hd) ∣ res ((Approx.apply a).sub (.const α)) := fun k => ⟨res (tr k hu), Subtype.ext (funext fun ψ =>
    Eq.trans (by simp [res, e]) (eu _ (disc_mul hρ (m k) ψ.2)))⟩
  choose q irr dq using fun k => WfDvdMonoid.exists_irreducible_factor (a := res (tr k hd))
    (fun h => (h.map (pt ⟨_, disc_mul hρ (m (-k)) χ.2⟩)).ne_zero (by simpa using z)) (ne_zero_of_dvd_ne_zero u0 (dk k))
  choose r mem as using fun k => UniqueFactorizationMonoid.exists_mem_factors_of_dvd u0 (irr k) ((dq k).trans (dk k))
  obtain ⟨k, l, lt, eq⟩ := (Multiset.finite_toSet _).exists_lt_map_eq_of_forall_mem (f := r) mem
  refine (irr k).not_isUnit (gd.isUnit fun ψ z => ?_)
  have : ∀ l, q k ∣ res (tr l hd) → ((η ^ l * ψ.1) b : C) = β := fun l h => by
    have := map_dvd (pt ψ) h
    rw [z, zero_dvd_iff] at this
    exact sub_eq_zero.1 ((ev _ (disc_mul hρ (m l) ψ.2)).trans (mul_eq_zero_of_left this _))
  exact lt.ne (injective_zpow_iff_not_isOfFinOrder.2 n (by simpa using Units.ext ((this k (dq k)).trans (this l ((as k).dvd.trans (eq ▸ (as l).symm.dvd.trans (dq l)))).symm)))

theorem Thin.big (h : Thin X) (χ₀ : Chars G C) : Big (pt (U := disc g ρ χ₀)) (Subtype.val ⁻¹' X) :=
  have ⟨_, fin, sep, k⟩ := h _ (disc_aff hg hρ χ₀)
  .of_relPrime fin.toFinset (fun x => res ((Approx.apply x.1.1).sub (.const x.1.2))) (fun x => res ((Approx.apply x.2.1).sub (.const x.2.2))) fun χ n =>
    (k χ χ.2 n).imp fun x e => ⟨fin.mem_toFinset.2 e.1, relPrime hg hρ (sep x e.1).1 (sep x e.1).2 _ _, sub_eq_zero.2 e.2.1, sub_eq_zero.2 e.2.2⟩
end

theorem Thin.neBot_of (h : Thin X) (hU : Affinoid U) (m : U ∈ 𝓝 χ) : (𝓝[X] χ).NeBot := by
  obtain ⟨s, fin, sep, k⟩ := h U hU
  suffices Dense {ψ : Chars G C | ∀ x ∈ s, (ψ x.2.1 : C) ≠ x.2.2} from frequently_mem_iff_neBot.1 <| ((mem_closure_iff_frequently.1 (this χ)).and_eventually m).mono
    fun ψ h => by_contra fun n => (k ψ h.2 n).elim fun x e => h.1 x e.1 e.2.2
  clear k
  induction s, fin using Set.Finite.induction_on with
  | empty => simp
  | @insert x s _ _ ih =>
    simp only [Set.forall_mem_insert] at sep ⊢
    obtain ⟨η, -, n⟩ := sep.1.1
    refine Dense.inter_of_isOpen_left (fun ψ => ?_) (ih sep.2) (isOpen_ne.preimage (cont x.2.1))
    refine (ne_or_eq (ψ x.2.1 : C) x.2.2).elim (fun n => subset_closure n) fun e => ?_
    exact mem_closure_of_tendsto (f := fun k : ℕ => ψ * η ^ p ^ k) (b := atTop) (by simpa using (tendsto_pow η).const_mul ψ) (.of_forall fun k z =>
      n (isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos hp.out.pos k, Units.ext (by simpa [← e] using z)⟩))

theorem exists_radii (I : Set (Fin n)) {s : ℝ} (hs : IsRad C s) (hU : Affinoid U) (le : ∀ χ ∈ U, ∀ i ∈ I, ‖(χ (g i) : C) - 1‖ ≤ s) :
    ∃ ρ : Fin n → ℝ, (∀ i, IsRad C (ρ i)) ∧ (∀ χ ∈ U, ∀ i, ‖(χ (g i) : C) - 1‖ ≤ ρ i) ∧ ∀ χ₀ : Chars G C, ∀ χ ∈ disc g ρ χ₀, ∀ i ∈ I, ‖(χ (g i) : C) - 1‖ ≤ s := by
  classical
  obtain ⟨r, hr, k⟩ := exists_subset hU
  exact ⟨fun i => if i ∈ I then s else r, fun i => by beta_reduce; split <;> assumption, fun χ m i => by beta_reduce; split; exacts [le χ m i ‹_›, k m _ trivial],
    fun _ _ m i j => (m.2 i).trans_eq (if_pos j)⟩

theorem cylinder (hg : Coord C g) (hX : Thin X) {I : Set (Fin n)} {s : ℝ} (hs : IsRad C s) (eY : Y = {χ | ∀ i ∈ I, ‖(χ (g i) : C) - 1‖ ≤ s})
    (h : ∀ χ₀ ∈ Y, χ₀ ∈ X → ∃ (a b : Chars G C → C) (M : ℝ), b χ₀ ≠ 0 ∧ (∀ U, Affinoid U → U ⊆ Y → Approx U a ∧ Approx U b) ∧
      ∀ χ ∈ Y, ‖a χ‖ ≤ M ∧ (χ ∈ X → b χ ≠ 0 → a χ = b χ * f χ)) :
    ∃ (F : Chars G C → C) (M : ℝ), (∀ U, Affinoid U → U ⊆ Y → Approx U F) ∧ ∀ χ ∈ Y, ‖F χ‖ ≤ M ∧ Tendsto f (𝓝[X] χ) (𝓝 (F χ)) := by
  have rad : ∀ U, Affinoid U → U ⊆ Y → ∃ ρ : Fin n → ℝ, (∀ i, IsRad C (ρ i)) ∧ (∀ χ ∈ U, ∀ i, ‖(χ (g i) : C) - 1‖ ≤ ρ i) ∧ ∀ χ₀, disc g ρ χ₀ ⊆ Y := by
    subst eY; exact fun U => exists_radii I hs
  have piece : ∀ {ρ}, (∀ i, IsRad C (ρ i)) → ∀ {χ₀}, disc g ρ χ₀ ⊆ Y → Approx (disc g ρ χ₀) (extendFrom X f) ∧ ∀ χ ∈ disc g ρ χ₀, Tendsto f (𝓝[X] χ) (𝓝 (extendFrom X f χ)) := fun {ρ} hρ χ₀ le => by
    have hU := disc_aff hg hρ χ₀
    obtain ⟨q, k⟩ := (hX.big hg hρ χ₀).hartogs (main hg hρ χ₀).1 (f := fun χ => f χ) fun χ m => by
      obtain ⟨a, b, _, n, ap, e⟩ := h χ (le χ.2) m
      obtain ⟨ha, hb⟩ := ap _ hU le
      exact ⟨res hb * res ha, res hb * res hb, mul_ne_zero n n, fun ψ m => (mul_assoc _ _ _).trans (mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun n => ((e ψ (le ψ.2)).2 m n).symm))⟩
    obtain ⟨q, hq, rfl⟩ := exists_res hU q
    have t : ∀ χ ∈ disc g ρ χ₀, Tendsto f (𝓝[X] χ) (𝓝 (q χ)) := fun χ m => (lim hq (disc_nhds hρ m)).congr'
      (eventually_nhdsWithin_iff.2 (mem_of_superset (disc_nhds hρ m) fun ψ m => k ⟨ψ, m⟩))
    exact ⟨hq.congr fun χ m => (extendFrom_eq (mem_closure_iff_nhdsWithin_neBot.2 (hX.neBot_of hU (disc_nhds hρ m))) (t χ m)).symm, fun χ m => tendsto_extendFrom ⟨_, t χ m⟩⟩
  suffices ∀ τ, ∃ M, ∀ χ ∈ Y, tors χ = τ → ‖extendFrom X f χ‖ ≤ M by
    choose M k using this
    obtain ⟨B, le⟩ := Finite.exists_le M
    refine ⟨extendFrom X f, B, fun U hU sub => glue hU fun χ₀ => ?_, fun χ m => ⟨(k _ χ m rfl).trans (le _), ?_⟩⟩
    · obtain ⟨ρ, hρ, a, b⟩ := rad U hU sub; exact (piece hρ (b χ₀)).1.mono fun χ m => ⟨m.2, a χ m.1⟩
    · obtain ⟨ρ, hρ, a, b⟩ := rad _ (.singleton χ) (by simpa using m); exact (piece hρ (b χ)).2 χ ⟨rfl, a χ rfl⟩
  intro τ
  by_cases ex : ∃ χ ∈ Y, tors χ = τ
  swap; · exact ⟨0, fun χ m e => (ex ⟨χ, m, e⟩).elim⟩
  obtain ⟨χ₀, y₀, x₀, rfl⟩ : ∃ χ ∈ Y, χ ∈ X ∧ tors χ = τ := by
    obtain ⟨χ, m, rfl⟩ := ex
    obtain ⟨ρ, hρ, a, b⟩ := rad _ (.singleton χ) (by simpa using m)
    have nb := disc_nhds (χ₀ := χ) hρ ⟨rfl, a χ rfl⟩
    exact ((hX.neBot_of (disc_aff hg hρ χ) nb).nonempty_of_mem (inter_mem_nhdsWithin X nb)).imp fun ψ m => ⟨b χ m.2, m.1, m.2.1⟩
  obtain ⟨a, b, M, n, ap, e⟩ := h χ₀ y₀ x₀
  refine ⟨M / ‖b χ₀‖, fun χ m eq => (le_div_iff₀' (norm_pos_iff.2 n)).2 ?_⟩
  obtain ⟨ρ, hρ, mem, le⟩ := rad _ ((Affinoid.singleton χ₀).union (.singleton χ)) (Set.pair_subset y₀ m)
  have hU := disc_aff hg hρ χ₀
  have hb := (ap _ hU (le χ₀)).2
  obtain ⟨hF, t⟩ := piece hρ (le χ₀)
  obtain ⟨ψ, mx⟩ := (main hg hρ χ₀).2 (cond · (res hb) (res hF))
  have nb := disc_nhds hρ ψ.2
  have := hX.neBot_of hU nb
  refine (mul_le_mul (mx true ⟨χ₀, rfl, mem _ (.inl rfl)⟩) (mx false ⟨χ, eq, mem _ (.inr rfl)⟩) (norm_nonneg _) (norm_nonneg _)).trans
    (le_of_tendsto ((lim hb nb).norm.mul (t ψ ψ.2).norm) (eventually_nhdsWithin_iff.2 (mem_of_superset nb fun φ i x => le_trans ?_ (e φ (le _ i)).1)))
  by_cases z : b φ = 0
  exacts [by simp [z], by rw [(e φ (le _ i)).2 x z, norm_mul]]

end ArtinSoluble.L.Chars.Polydisc
