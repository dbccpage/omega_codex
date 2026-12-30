import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Lemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Divisibility
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Descent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Stalks
noncomputable section
open Filter Topology
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap)
namespace ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
open C.Rec Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {R S I : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] {Ω : Geo p} {N : ℕ}
variable (𝔅 : FarguesFontaineRing Λ) (C : Cell F R I) (Z : Set (Pt p R)) (D : Set (Pt p S)) (f : R →ₐ[ℂ_[p]] S) (β : Bool → Hol Λ.B1.D →ₐ[ℂ_[p]] S) (M : ℝ)

structure Pair : Prop where
  space : IsSpace D
  maps : Set.MapsTo (Pt.comap f) D Z
  spec : ∀ s, Set.MapsTo (Pt.comap (β s)) D (spec _)
  coprime : ∀ {Ω : Geo p} (χ : S →ₐ[ℂ_[p]] Ω), .of χ ∈ D → ∀ s, Coprime 𝔅 M (𝔅.one (χ.comp (β s))) (𝔅.ent ((χ.comp f).comp C.c))

def Rel (φ : R →ₐ[ℂ_[p]] Ω) (χ : S →ₐ[ℂ_[p]] Ω) : Prop := C.E Ω (χ.comp f) φ ∧ ∀ i, ∃ r ∈ 𝔅.W Ω,
  𝔅.one (χ.comp (β (C.sgn i))) * 𝔅.ent (φ.comp (C.v i)) - 𝔅.one (χ.comp (β !C.sgn i)) * 𝔅.ent ((χ.comp f).comp (C.v i)) =
    𝔅.ent ((χ.comp f).comp C.c) * r

variable {𝔅 C Z D f β M}

theorem Cell.IsCellOnStratum.closed' (h : C.IsCellOnStratum 𝔅 Z) {f g : R →ₐ[ℂ_[p]] S} (hf : Set.MapsTo (Pt.comap f) D Z) (hg : Set.MapsTo (Pt.comap g) D Z) :
    ClosedCond D fun Ω φ => C.E Ω (φ.comp f) (φ.comp g) := by
  obtain ⟨A, a, b⟩ := h.closed
  refine ⟨_, a.preimage (Pt.continuous_comap (productMap f g)), fun Ω φ m => ?_⟩
  have := b Ω (φ.comp (productMap f g))
  simp only [times, Set.mem_setOf_eq, Pt.comap_of, AlgHom.comp_assoc, Algebra.TensorProduct.productMap_left,
    Algebra.TensorProduct.productMap_right] at this
  exact this ⟨hf m, hg m⟩

theorem descend_sum {G : Type} [NormedAddCommGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {ρ : AddChar G (S →ₐ[ℂ_[p]] S)}
    (cov : IsCover ρ.toMonoidHom f D Z) {k ω} (cl : deRhamComplex.Closed D k ω) : ∃ ε > 0, ∀ (ι : Type) [Fintype ι] (d : ι → G),
    (∀ a, ∃ e : Equiv.Perm ι, ∀ j, ‖a + d j - d (e j)‖ < ε) → ∃ ω', deRhamComplex.Closed Z k ω' ∧ deRhamComplex.Exact D k (∑ j, AlexanderSpanierDeRhamCochain.map (ρ (d j)) ω - AlexanderSpanierDeRhamCochain.map f ω') := by
  have pr (a : G) : IsProper (ρ a) D D := proper_of_group ρ.toMonoidHom cov.stable (.ofAdd a)
  obtain ⟨ε, hε, sm⟩ := (Metric.eventually_nhds_iff (x := (0 : G)) (p := fun a => deRhamComplex.Exact D k (AlexanderSpanierDeRhamCochain.map (ρ a) ω - ω))).1
    (cov.toIsAction.smooth cov.top cl)
  refine ⟨ε, hε, fun ι _ d net => cov.descend (closed_sum fun j _ => cl.map (pr (d j))) fun γ => ?_⟩
  obtain ⟨e, he⟩ := net γ.toAdd
  rw [map_sum, ← Equiv.sum_comp e fun j => AlexanderSpanierDeRhamCochain.map (ρ (d j)) ω, ← Finset.sum_sub_distrib]
  refine exact_sum fun j _ => ?_
  have := (sm ((dist_zero_right _).trans_lt (he j))).map (pr (d (e j)))
  rwa [map_sub, map_char, add_sub_cancel, ← map_char] at this

namespace Pair
variable (P : Pair 𝔅 C Z D f β M) (h : C.IsCellOnStratum 𝔅 Z) {φ φ' : R →ₐ[ℂ_[p]] Ω} {χ : S →ₐ[ℂ_[p]] Ω}
include P h

theorem lift (m : .of χ ∈ D) : ∃ φ, .of φ ∈ Z ∧ Rel 𝔅 C f β φ χ ∧ ∀ i, h.size i (.of φ) ≤ M ^ 2 * h.size i (.of (χ.comp f)) := by
  have z : .of (χ.comp f) ∈ Z := P.maps m
  choose v a le e using fun i => (P.coprime χ m (C.sgn i)).move (P.coprime χ m !C.sgn i) (h.v_mem z i)
  obtain ⟨φ, z', E, hv⟩ := h.lift _ z v a fun i j hi hj =>
    (P.coprime χ m false).mul (P.coprime χ m true) (h.v_mem z i) (a j) (by simpa [hi] using e i) (by simpa [hj] using e j)
  refine ⟨φ, z', ⟨E, fun i => hv i ▸ e i⟩, fun i => ?_⟩
  rw [h.size_of z, h.size_of z', hv, C.same E, ← mul_div_assoc]
  gcongr; exact le i

theorem tr (m : .of χ ∈ D) (z : .of φ ∈ Z) (r : Rel 𝔅 C f β φ χ) (k) : Rel 𝔅 C f β (φ.comp (C.tr k)) χ := by
  obtain ⟨-, E, e⟩ := h.tr φ z k
  refine ⟨(C.equiv Ω).trans r.1 E, fun i => ?_⟩
  obtain ⟨s, a, b⟩ := r.2 i
  refine ⟨_, add_mem a (Submodule.smul_mem _ (k i) (P.coprime χ m (C.sgn i)).mem), ?_⟩
  rw [e, C.same r.1, Algebra.smul_def, Algebra.smul_def]
  linear_combination b

theorem orbit (m : .of χ ∈ D) (z : .of φ ∈ Z) (z' : .of φ' ∈ Z) (r : Rel 𝔅 C f β φ χ) (r' : Rel 𝔅 C f β φ' χ) : ∃! k, φ.comp (C.tr k) = φ' := by
  choose k hk using fun i => (P.coprime χ m _).unique (r.2 i) (r'.2 i)
  rw [← C.same r.1] at hk
  refine ⟨k, h.inj _ _ (h.tr φ z k).1 z' ((C.equiv Ω).trans ((C.equiv Ω).symm (P.tr h m z r k).1) r'.1) fun i => by rw [(h.tr φ z k).2.2, hk], ?_⟩
  rintro l rfl
  exact funext fun i => smul_left_injective K (h.c_ne φ z) (add_left_cancel (((h.tr φ z l).2.2 i).symm.trans (hk i)))

theorem gap (m : .of χ ∈ D) (z : .of φ ∈ Z) (r : Rel 𝔅 C f β φ χ) {t t' : ℝ} (lt : t < t') (gap : ∀ k : K, ‖k‖ < t' → ‖k‖ ≤ t) {i}
    (a : M ^ 2 * h.size i (.of φ) ≤ t) (b : h.size i (.of (χ.comp f)) < t') : h.size i (.of (χ.comp f)) ≤ t := by
  have z' : .of (χ.comp f) ∈ Z := P.maps m
  obtain ⟨v, -, le, e⟩ := (P.coprime χ m !C.sgn i).move (P.coprime χ m (C.sgn i)) (h.v_mem z i)
  obtain ⟨s, hs, e'⟩ := r.2 i
  obtain ⟨k, hk⟩ := (P.coprime χ m _).unique (w := 𝔅.ent ((χ.comp f).comp (C.v i))) e ⟨-s, neg_mem hs, by linear_combination -e'⟩
  have n := norm_shift (h.c_ne _ z') hk
  rw [← h.size_of z'] at n
  rw [h.size_of z, C.same r.1, ← mul_div_assoc] at a
  have a := (div_le_div_of_nonneg_right le (norm_nonneg _)).trans a
  exact n.1.trans (max_le a (gap k (n.2.trans_lt (max_lt (a.trans_lt lt) b))))

theorem exists_cover {t : ℝ} (big : ∀ y ∈ D, ∀ i, M ^ 2 * h.size i (y.comap f) ≤ t) (G : AddSubgroup (I → K)) [CompactSpace G]
    (hG : ∀ k, k ∈ G ↔ ∀ i, ‖k i‖ ≤ t) : ∃ W : Set (Pt p (R ⊗[ℂ_[p]] S)),
    (∀ {Ω : Geo p} (ψ : R ⊗[ℂ_[p]] S →ₐ[ℂ_[p]] Ω), Pt.of ψ ∈ W ↔ (.of (ψ.comp includeLeft) ∈ h.box (.Iic t) ∧ .of (ψ.comp includeRight) ∈ D) ∧
      Rel 𝔅 C f β (ψ.comp includeLeft) (ψ.comp includeRight)) ∧
    IsCover (((onLeft R S).compAddChar C.tr).compAddMonoidHom G.subtype).toMonoidHom includeRight W D := by
  have sp := (h.space.closedIn (h.closedIn_box t)).times P.space
  obtain ⟨A, cl, hA⟩ : ClosedCond (times (h.box (.Iic t)) D) fun Ω ψ => Rel 𝔅 C f β (ψ.comp includeLeft) (ψ.comp includeRight) :=
    (h.closed' (D := times (h.box (.Iic t)) D) (f := includeRight.comp f) (g := includeLeft) (fun _ m => P.maps m.2) fun _ m => m.1.1).and <|
      .all fun i => closedCond_dvd 𝔅 sp (b := includeRight.comp (β (C.sgn i))) (b' := includeRight.comp (β !C.sgn i))
        (c := includeRight.comp (f.comp C.c)) (v := includeLeft.comp (C.v i)) (v' := includeRight.comp (f.comp (C.v i)))
        (fun _ m => P.spec _ m.2) (fun _ m => P.spec _ m.2) (fun _ m => h.c_maps (P.maps m.2)) (fun _ m => h.v_maps i m.1.1)
        (fun _ m => h.v_maps i (P.maps m.2)) fun _ ψ m => h.c_ne ((ψ.comp includeRight).comp f) (P.maps m.2)
  let W := times (h.box (.Iic t)) D ∩ A
  have mem {Ω : Geo p} (ψ : R ⊗[ℂ_[p]] S →ₐ[ℂ_[p]] Ω) : Pt.of ψ ∈ W ↔ (.of (ψ.comp includeLeft) ∈ h.box (.Iic t) ∧ .of (ψ.comp includeRight) ∈ D) ∧
      Rel 𝔅 C f β (ψ.comp includeLeft) (ψ.comp includeRight) := and_congr_right (hA Ω ψ)
  have lift (Ω : Geo p) (χ : S →ₐ[ℂ_[p]] Ω) (m : .of χ ∈ D) : ∃ ψ : R ⊗[ℂ_[p]] S →ₐ[ℂ_[p]] Ω, .of ψ ∈ W ∧ ψ.comp includeRight = χ := by
    obtain ⟨φ, a, b, c⟩ := P.lift h m
    refine ⟨productMap φ χ, ?_⟩
    rw [mem, Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]
    exact ⟨⟨⟨⟨a, fun i => (c i).trans (big _ m i)⟩, m⟩, b⟩, rfl⟩
  have cont : Cont W _ := Cont.tensor h.cont fun _ m => m.1.1.1
  have val : Continuous fun γ : Multiplicative G => γ.toAdd.1 := continuous_subtype_val
  refine ⟨W, mem, ⟨fun γ x m => ?_, fun V sub c s ε hε => (val.tendsto 1).eventually (cont V sub c s ε hε)⟩, sp.closedIn ⟨A, cl, rfl⟩, P.space,
    fun _ m => m.1.2, fun _ => onLeft_right _, fun V sub c => ?_, fun V sub c => ?_, lift, fun Ω ψ ψ' m m' e => ?_⟩
  · obtain ⟨Ω, ψ, rfl⟩ := x.exists_geo
    obtain ⟨⟨a, b⟩, r⟩ := (mem ψ).1 m
    refine (mem (ψ.comp (onLeft R S (C.tr γ.toAdd.1)))).2 ?_
    rw [ψ.comp_assoc _ includeRight, onLeft_right]
    exact ⟨⟨⟨(h.tr _ a.1 γ.toAdd.1).1, fun i => (h.size_tr a.1 γ.toAdd.1 i).1.trans (max_le (a.2 i) ((hG _).1 γ.toAdd.2 i))⟩, b⟩, P.tr h b a.1 r _⟩
  · have := isCompact_iff_compactSpace.1 c
    convert (c.isClosed.preimage ((cont.joint sub c).comp (val.prodMap continuous_id))).isCompact.image continuous_fst
    exact Set.ext fun γ => ⟨fun ⟨x, a, b⟩ => ⟨(γ, ⟨x, a⟩), b, rfl⟩, fun ⟨z, a, b⟩ => b ▸ ⟨z.2, z.2.2, a⟩⟩
  · obtain ⟨V', a, b, H⟩ := h.bdd' (P.maps.mono_left sub).image_subset (c.image (Pt.continuous_comap f)) t
    refine ⟨times V' V ∩ A, fun x m => ⟨⟨a m.1.1, sub m.1.2⟩, m.2⟩, (compact_times b c).inter_right cl, fun y m => ?_⟩
    obtain ⟨Ω, χ, rfl⟩ := y.exists_geo
    obtain ⟨ψ, w, rfl⟩ := lift Ω χ (sub m)
    exact ⟨.of ψ, ⟨⟨H ((ψ.comp includeRight).comp f) (ψ.comp includeLeft) ⟨_, m, rfl⟩ w.1.1 ((mem ψ).1 w).2.1, m⟩, w.2⟩, rfl⟩
  · obtain ⟨⟨a, b⟩, r⟩ := (mem ψ).1 m
    obtain ⟨⟨a', -⟩, r'⟩ := (mem ψ').1 m'
    obtain ⟨k, hk, un⟩ := P.orbit h b a.1 a'.1 r (e ▸ r')
    rw [← hk] at a'
    exact ⟨.ofAdd ⟨k, (hG k).2 fun i => (h.size_tr a.1 k i).2.trans (max_le (a.2 i) (a'.2 i))⟩,
      Algebra.TensorProduct.ext hk ((congrArg ψ.comp (onLeft_right (C.tr k))).trans e),
      fun γ e => Subtype.ext (un γ.toAdd.1 (congrArg (·.comp includeLeft) e))⟩

set_option maxHeartbeats 600000 in
theorem exists_move [Fintype I] {t t' T : ℝ} (pr : IsProper f D (h.box (.Iio t'))) (lt : t < t') (gap : ∀ k : K, ‖k‖ < t' → ‖k‖ ≤ t)
    (pos : 0 < T) (big : M ^ 2 * t' ≤ T) {k ω} (hω : deRhamComplex.Closed Z k ω) {V} (sub : V ⊆ Z) (c : IsCompact V) (null : deRhamComplex.NullOn (Z \ V) ω)
    (small : ∀ x ∈ V, ∀ i, M ^ 2 * h.size i x ≤ t) : ∃ ε > 0, ∀ (ι : Type) [Fintype ι] (d : ι → I → K), (∀ j i, ‖d j i‖ ≤ T) →
    (∀ a : I → K, (∀ i, ‖a i‖ ≤ T) → ∃ e : Equiv.Perm ι, ∀ j i, ‖a i + d j i - d (e j) i‖ < ε) → ∃ ω', deRhamComplex.Closed D k ω' ∧
    ∀ (σ : S →ₐ[ℂ_[p]] R) (u : Kˣ), σ.comp f = .id _ _ → Set.MapsTo (Pt.comap σ) (h.box (.Iio t')) D →
      (∀ {Ω : Geo p} (φ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → 𝔅.one ((φ.comp σ).comp (β false)) = u.1 • 𝔅.one ((φ.comp σ).comp (β true))) →
      (∀ i, ‖(bif C.sgn i then u else u⁻¹).1‖ * t' ≤ T) →
      deRhamComplex.Exact (h.box (.Iio t')) k (∑ j, AlexanderSpanierDeRhamCochain.map (C.θ u) (AlexanderSpanierDeRhamCochain.map (C.tr (d j)) ω) - AlexanderSpanierDeRhamCochain.map σ ω') := by
  have := LF.proper p K
  obtain ⟨G, _, hG⟩ : ∃ G : AddSubgroup (I → K), CompactSpace G ∧ ∀ k, k ∈ G ↔ ∀ i, ‖k i‖ ≤ T :=
    ⟨(IsUltrametricDist.closedBall_openAddSubgroup _ pos).1, isCompact_iff_compactSpace.1 (isCompact_closedBall _ _),
      fun _ => mem_closedBall_zero_iff.trans (pi_norm_le_iff_of_nonneg pos.le)⟩
  obtain ⟨W, mem, cov⟩ := P.exists_cover h (fun y m i => (mul_le_mul_of_nonneg_left (le_of_lt ((pr.maps m).2 i)) (sq_nonneg M)).trans big) G hG
  have maps : Set.MapsTo (Pt.comap includeLeft) W Z := fun x m => by obtain ⟨Ω, ψ, rfl⟩ := x.exists_geo; exact ((mem ψ).1 m).1.1.1
  have cl : deRhamComplex.Closed W k (AlexanderSpanierDeRhamCochain.map (includeLeft : R →ₐ[ℂ_[p]] R ⊗[ℂ_[p]] S) ω) := by
    have co := Cx.Cocycle.map ⟨hω.deg, hω.reg, hω.closed⟩ maps
    obtain ⟨V', a, b, H⟩ := h.bdd' sub c t
    refine ⟨⟨co.deg, co.reg, _, Set.inter_subset_left, cov.isProper.compact _ Set.inter_subset_left
      (pr.compact V' (fun x m => ⟨(a m).1, fun i => lt_of_le_of_lt ((a m).2 i) lt⟩) b), fun x ⟨m, n⟩ =>
        AlexanderSpanierDeRhamCochain.null_map (null _ ⟨maps m, fun v => n ⟨m, cov.maps m, ?_⟩⟩)⟩, co.closed⟩
    obtain ⟨Ω, ψ, rfl⟩ := x.exists_geo
    obtain ⟨⟨a, b⟩, r⟩ := (mem ψ).1 m
    exact H (ψ.comp includeLeft) ((ψ.comp includeRight).comp f) v
      ⟨P.maps b, fun i => P.gap h b a.1 r lt gap (small _ v i) ((pr.maps b).2 i)⟩ ((C.equiv Ω).symm r.1)
  obtain ⟨ε, hε, H⟩ := descend_sum cov cl
  refine ⟨ε, hε, fun ι _ d hd net => ?_⟩
  obtain ⟨ω', a, b⟩ := H ι (fun j => ⟨d j, (hG _).2 (hd j)⟩) fun γ => (net γ.1 ((hG _).1 γ.2)).imp fun e he j =>
    (pi_norm_lt_iff (x := γ.1 + d j - d (e j)) hε).2 (he j)
  refine ⟨ω', a, fun σ u e m one le => ?_⟩
  have ps : IsProper (productMap (C.θ u) σ) (h.box (.Iio t')) W := by
    refine proper_section (g := includeRight.comp f) (by rwa [← AlgHom.comp_assoc, Algebra.TensorProduct.productMap_right]) (fun x v => ?_)
      fun x m => pr.maps (cov.maps m)
    obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
    obtain ⟨z, E, hv⟩ := h.θ φ v.1 u
    rw [Pt.comap_of, mem, φ.comp_assoc, φ.comp_assoc, Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right, Rel,
      φ.comp_assoc σ f, e, φ.comp_id]
    refine ⟨⟨⟨z, fun i => (h.size_θ v.1 u i).trans_le ((mul_le_mul_of_nonneg_left (le_of_lt (v.2 i)) (norm_nonneg _)).trans (le i))⟩, m v⟩, E,
      fun i => ⟨0, zero_mem _, ?_⟩⟩
    rw [hv]
    cases C.sgn i <;> simp [one φ v.1]
  have b := b.map ps
  rw [map_sub, map_sum, AlexanderSpanierDeRhamCochain.map_map _ _ ω', Algebra.TensorProduct.productMap_right] at b
  refine (congrArg (deRhamComplex.Exact _ k <| · - _) (Finset.sum_congr rfl fun j _ => ?_)).mp b
  rw [AlexanderSpanierDeRhamCochain.map_map, AlexanderSpanierDeRhamCochain.map_map, AlexanderSpanierDeRhamCochain.map_map]
  exact congrArg (AlexanderSpanierDeRhamCochain.map · ω) (by ext; simp)

end Pair
end ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
