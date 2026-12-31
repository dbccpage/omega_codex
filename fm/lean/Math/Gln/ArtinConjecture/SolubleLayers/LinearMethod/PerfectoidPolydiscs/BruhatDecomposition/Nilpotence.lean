import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Correspondence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Path
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.ExtensionOfScalars
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.SoftComplexes.Leray
noncomputable section
open Filter Topology
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap)
namespace ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
open C.Rec Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {R S I : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] {Ω : Geo p} {N : ℕ}
variable {𝔅 : FarguesFontaineRing Λ} {Z : Set (Pt p R)} {k : ℤ} {ω : AlexanderSpanierDeRhamCochain p R} {u : Kˣ} [Fintype I]

def pull : (R →ₐ[ℂ_[p]] R) →* Module.End ℂ_[p] (AlexanderSpanierDeRhamCochain p R) :=
  ⟨⟨fun g => (AlexanderSpanierDeRhamCochain.map g).toLinearMap, LinearMap.ext AlexanderSpanierDeRhamCochain.map_id⟩, fun _ _ => LinearMap.ext fun _ => (AlexanderSpanierDeRhamCochain.map_map _ _ _).symm⟩
@[simp] theorem pull_apply (g : R →ₐ[ℂ_[p]] R) (φ) : pull g φ = AlexanderSpanierDeRhamCochain.map g φ := rfl

structure Keeps (Z : Set (Pt p R)) (T : Module.End ℂ_[p] (AlexanderSpanierDeRhamCochain p R)) : Prop where
  d : ∀ φ, deRhamComplex.d (T φ) = T (deRhamComplex.d φ)
  chain : ∀ {k φ}, deRhamComplex.Chain Z k φ → deRhamComplex.Chain Z k (T φ)
  null : ∀ {φ}, deRhamComplex.NullOn Z φ → deRhamComplex.NullOn Z (T φ)

variable (Z) in
def keeps : Subalgebra ℂ_[p] (Module.End ℂ_[p] (AlexanderSpanierDeRhamCochain p R)) where
  carrier := {T | Keeps Z T}
  algebraMap_mem' c := ⟨AlexanderSpanierDeRhamCochain.D.map_smul c, fun h => ⟨AlexanderSpanierDeRhamCochain.deg_smul h.1 c, fun x m => AlexanderSpanierDeRhamCochain.reg_smul (h.2 x m) c,
    h.3.imp fun _ s => ⟨s.1, s.2.1, fun x m => AlexanderSpanierDeRhamCochain.null_smul (s.2.2 x m) c⟩⟩, fun h x m => AlexanderSpanierDeRhamCochain.null_smul (h x m) c⟩
  add_mem' a b := ⟨fun φ => by simp only [LinearMap.add_apply, map_add, a.d, b.d], fun h => SoftComplexes.chain_add (a.chain h) (b.chain h),
    fun h x m => add_mem (a.null h x m) (b.null h x m)⟩
  mul_mem' a b := ⟨fun φ => by simp only [Module.End.mul_apply, a.d, b.d], fun h => a.chain (b.chain h), fun h => a.null (b.null h)⟩

theorem keeps_pull {g : R →ₐ[ℂ_[p]] R} (h : IsProper g Z Z) : pull g ∈ keeps Z :=
  ⟨AlexanderSpanierDeRhamCochain.D_map g, fun ⟨a, b, V, s, c, n⟩ => ⟨AlexanderSpanierDeRhamCochain.deg_map a, fun _ m => AlexanderSpanierDeRhamCochain.reg_map (b _ (h.maps m)), _, Set.inter_subset_left, h.compact V s c,
    fun _ m => AlexanderSpanierDeRhamCochain.null_map (n _ ⟨h.maps m.1, fun v => m.2 ⟨m.1, v⟩⟩)⟩, fun n _ m => AlexanderSpanierDeRhamCochain.null_map (n _ (h.maps m))⟩
theorem Keeps.closed {T} (t : Keeps Z T) (h : deRhamComplex.Closed Z k ω) : deRhamComplex.Closed Z k (T ω) := ⟨t.chain h.1, t.d ω ▸ t.null h.2⟩
theorem Keeps.exact {T} (t : Keeps Z T) (h : deRhamComplex.Exact Z k ω) : deRhamComplex.Exact Z k (T ω) :=
  let ⟨b, c, n⟩ := h.2; ⟨(t.closed (isSoft_deRham.closed h)).deg, T b, t.chain c, by rw [t.d, ← map_sub]; exact t.null n⟩

theorem mul_right {κ l} (h : deRhamComplex.Closed Z k ω) (co : deRhamComplex.Cocycle Z l κ) :
    deRhamComplex.Closed Z (k + l) (ω * κ) ∧ (deRhamComplex.Exact Z k ω → deRhamComplex.Exact Z (k + l) (ω * κ)) := by
  have e := Cx.Cocycle.comm ⟨h.deg, h.reg, h.closed⟩ co (h.supp.imp fun _ s => ⟨s.1, s.2.1, fun x m => .inl (s.2.2 x m)⟩)
  rw [← sub_add_cancel (ω * κ) ((-1 : ℂ_[p]) ^ (k * l) • (κ * ω))]
  rw [add_comm k] at e ⊢
  exact ⟨(isSoft_deRham.closed e).add ((co.mul_closed h).smul _), fun h => e.add ((co.mul_exact h).smul _)⟩

theorem exists_large {P : ℝ → Prop} (h : ∀ᶠ t in atTop, P t) : ∃ τ : Kˣ, P ‖τ.1‖ := by
  obtain ⟨π⟩ := LF.nonempty_unif p K
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ (norm_pos_iff.2 π.ne)).2 π.lt)).eventually h).exists
  exact ⟨(Units.mk0 _ π.ne)⁻¹ ^ n, by simpa using hn⟩

namespace Cell
variable (C : Cell F R I)

def op (u : Kˣ) : Module.End ℂ_[p] (AlexanderSpanierDeRhamCochain p R) := Multivectors.PS.md u ^ (∑ i, bif C.sgn i then 1 else -1 : ℤ) • pull (C.θ u) - 1

theorem op_apply (φ) : C.op u φ = Multivectors.PS.md u ^ (∑ i, bif C.sgn i then 1 else -1 : ℤ) • AlexanderSpanierDeRhamCochain.map (C.θ u) φ - φ := rfl

def mean : AddMonoidAlgebra ℂ_[p] (I → K) →ₐ[ℂ_[p]] Module.End ℂ_[p] (AlexanderSpanierDeRhamCochain p R) := AddMonoidAlgebra.lift _ _ _ (pull.comp C.tr.toMonoidHom)
def aug : AddMonoidAlgebra ℂ_[p] (I → K) →ₐ[ℂ_[p]] ℂ_[p] := AddMonoidAlgebra.lift _ _ _ 1

theorem mean_single (a c) : C.mean (.single a c) = c • pull (C.tr a) := AddMonoidAlgebra.lift_single _ _ _
theorem aug_single (a : I → K) (c : ℂ_[p]) : aug (.single a c) = c := by simp [aug]

def fibre (φ : Hol (EntryDisc F) →ₐ[ℂ_[p]] Ω) : Cell F (R ⊗[ℂ_[p]] Ω) I where
  c := includeRight.comp φ
  v i := includeLeft.comp (C.v i)
  sgn := C.sgn
  tr := (onLeft R Ω).compAddChar C.tr
  θ := (onLeft R Ω).comp C.θ
  E Ω' ψ ψ' := C.E Ω' (ψ.comp includeLeft) (ψ'.comp includeLeft) ∧ ψ'.comp includeRight = ψ.comp includeRight
  equiv Ω' := ⟨fun _ => ⟨(C.equiv Ω').refl _, rfl⟩, fun h => ⟨(C.equiv Ω').symm h.1, h.2.symm⟩, fun a b => ⟨(C.equiv Ω').trans a.1 b.1, b.2.trans a.2⟩⟩
  same h := congrArg (·.comp φ) h.2
  tr_c a := congrArg (·.comp φ) (onLeft_right (C.tr a))
  θ_c u := congrArg (·.comp φ) (onLeft_right (C.θ u))
  θ_tr u a := (C.θ_tr u a).imp fun _ h => ((onLeft R Ω).map_mul _ _).symm.trans ((congrArg _ h).trans ((onLeft R Ω).map_mul _ _))

theorem mem_geoFibre {e : S →ₐ[ℂ_[p]] R} {φ : S →ₐ[ℂ_[p]] Ω} {Ω' : Geo p} (ψ : R ⊗[ℂ_[p]] Ω →ₐ[ℂ_[p]] Ω') : .of ψ ∈ geoFibre e Z φ ↔
    (.of (ψ.comp includeLeft) ∈ Z ∧ Pt.of (ψ.comp includeRight) = .of (.id ℂ_[p] Ω)) ∧ (ψ.comp includeLeft).comp e = (ψ.comp includeRight).comp φ :=
  and_congr_right' (by simp [AlgHom.ext_iff, sub_eq_zero])

namespace IsCellOnStratum
variable {C} (h : C.IsCellOnStratum 𝔅 Z)
include h

set_option maxHeartbeats 800000 in
theorem step {Κ D b} (P : IsPath 𝔅 Z C.c u Κ D b) (hω : deRhamComplex.Closed Z k ω) (Q : Submodule ℂ_[p] (AlexanderSpanierDeRhamCochain p R)) (q1 : ∀ φ, deRhamComplex.Exact Z k φ → φ ∈ Q)
    (q2 : ∀ u a, AlexanderSpanierDeRhamCochain.map (C.θ u) (AlexanderSpanierDeRhamCochain.map (C.tr a) ω) - AlexanderSpanierDeRhamCochain.map (C.θ u) ω ∈ Q)
    (q3 : ∀ ψ, deRhamComplex.Closed Z (k - 1) ψ → ∀ κ ∈ Κ, deRhamComplex.Cocycle Z 1 κ → ψ * κ ∈ Q) : C.op u ω ∈ Q := by
  classical
  obtain ⟨M, hM⟩ := P.coprime
  obtain ⟨π⟩ := LF.nonempty_unif p K
  have pos (a : Kˣ) := norm_pos_iff.2 a.ne_zero
  have π0 := norm_pos_iff.2 π.ne
  have lt (a : Kˣ) : ‖a.1‖ < ‖a.1‖ / ‖π.π‖ := (lt_div_iff₀ π0).2 (mul_lt_of_lt_one_right (pos a) π.lt)
  have gap (a : Kˣ) (x : K) (c : ‖x‖ < ‖a.1‖ / ‖π.π‖) : ‖x‖ ≤ ‖a.1‖ := not_lt.1 fun n => by
    have := π.max (a / x) (by rwa [norm_div, div_lt_one ((pos a).trans n)])
    rw [norm_div, div_le_comm₀ ((pos a).trans n) π0] at this
    exact this.not_gt c
  obtain ⟨V, sub, cV, null⟩ := hω.supp
  choose r hr using fun i => cV.bddAbove_image ((h.exists_size i).choose_spec.1.mono sub)
  replace hr x (m : x ∈ V) i : h.size i x ≤ r i := hr i ⟨x, m, rfl⟩
  let U (s : Bool) := bif s then u else 1
  let w s i := bif C.sgn i then U s else (U s)⁻¹
  have ev (f : Bool → I → ℝ) := eventually_all.2 fun s => eventually_all.2 fun i => eventually_ge_atTop (f s i)
  obtain ⟨τ, τ1, τ2⟩ := exists_large (K := K) ((ev fun _ i => M ^ 2 * r i).and (ev fun s i => r i / ‖(w s i).1‖))
  have nw s i : ‖(w s i * τ).1‖ = ‖(w s i).1‖ * ‖τ.1‖ := norm_mul _ _
  replace τ2 s i : r i ≤ ‖(w s i * τ).1‖ := nw s i ▸ (div_le_iff₀' (pos _)).1 (τ2 s i)
  obtain ⟨A, A1, A2⟩ := exists_large (K := K) ((eventually_ge_atTop (M ^ 2 * (‖τ.1‖ / ‖π.π‖))).and (ev fun s i => ‖(w s i).1‖ * (‖τ.1‖ / ‖π.π‖)))
  have op := h.openIn_box (‖τ.1‖ / ‖π.π‖)
  set O := h.box (.Iio (‖τ.1‖ / ‖π.π‖))
  have bs : Set.MapsTo (Pt.comap b) Z (spec _) := fun x m => by simpa [Pt.comap_comap] using P.maps (P.start m)
  have pair : Pair 𝔅 C Z (above includeLeft D O) includeLeft (fun s => bif s then includeLeft.comp b else includeRight) M := by
    refine ⟨fun x m => ?_, fun _ m => m.2.1, Bool.forall_bool.2 ⟨fun _ m => P.maps m.1, fun _ m => bs m.2.1⟩,
      fun {Ω} χ m => Bool.forall_bool.2 ⟨hM Ω χ m.1, ?_⟩⟩
    · obtain ⟨W, a, c, n⟩ := h.space.openIn op _ m.2
      exact ⟨above includeLeft D W, fun _ m => ⟨m.1, a m.2⟩, P.proper.compact W (fun _ m => (a m).1) c,
        inter_mem (mem_of_superset self_mem_nhdsWithin Set.inter_subset_left)
          ((Pt.continuous_comap _).continuousWithinAt.tendsto_nhdsWithin (fun _ m => And.right m) n)⟩
    · have := hM Ω ((χ.comp includeLeft).comp (productMap (.id _ _) b)) (P.start m.2.1)
      rwa [AlgHom.comp_assoc _ (productMap _ _), AlgHom.comp_assoc _ (productMap _ _), Algebra.TensorProduct.productMap_left,
        Algebra.TensorProduct.productMap_right] at this
  obtain ⟨δ, δ0, move⟩ := pair.exists_move h ⟨fun _ m => m.2, fun W a c => by
      convert P.proper.compact W (fun _ m => (a m).1) c using 1
      exact Set.ext fun _ => ⟨fun m => ⟨m.1.1, m.2⟩, fun m => ⟨⟨m.1, a m.2⟩, m.2⟩⟩⟩ (lt τ) (gap τ) (pos A) A1 hω sub cV null
    fun x m i => (mul_le_mul_of_nonneg_left (hr x m i) (sq_nonneg M)).trans (τ1 true i)
  obtain ⟨ε, ε1, ε2, ε3⟩ : ∃ ε : Kˣ, ‖ε.1‖ < δ ∧ ‖ε.1‖ ≤ ‖A.1‖ ∧ ∀ s i, ‖ε.1‖ ≤ ‖(w s i * τ).1‖ := by
    obtain ⟨a, ha⟩ := exists_large (K := K) (tendsto_inv_atTop_zero.eventually ((eventually_lt_nhds δ0).and ((eventually_le_nhds (pos A)).and
      (eventually_all.2 fun s => eventually_all.2 fun i => eventually_le_nhds (pos (w s i * τ))))))
    exact ⟨a⁻¹, by rwa [Units.val_inv_eq_inv_val, norm_inv]⟩
  obtain ⟨ι, _, d, d1, d2, d3⟩ := exists_net ε2
  obtain ⟨ω', cl, sec⟩ := move (I → ι) (d ∘ ·) (fun _ _ => d1 _) fun a ha => by
    choose e he using fun i => d2 _ (ha i)
    exact ⟨.piCongrRight e, fun j i => (he i (j i)).trans_lt ε1⟩
  have key s : ∃ α, deRhamComplex.NullOn (Z \ O) α ∧ deRhamComplex.Exact O k (α - AlexanderSpanierDeRhamCochain.map (productMap (.id _ _) (bif s then b.comp (dilationPullback Λ u) else b)) ω') ∧
      α - ((∏ i, Multivectors.PS.md (w s i)) * ∏ _ : I, Multivectors.PS.md (τ / ε)) • AlexanderSpanierDeRhamCochain.map (C.θ (U s)) ω ∈ Q := by
    let J := Fintype.piFinset fun i => Finset.univ.filter (‖d ·‖ ≤ ‖(w s i * τ).1‖)
    have side j x (m : x ∈ Z) (n : ¬ (j ∈ J ↔ x ∈ O)) : AlexanderSpanierDeRhamCochain.map (C.θ (U s)) (AlexanderSpanierDeRhamCochain.map (C.tr (d ∘ j)) ω) ∈ deRhamComplex.null x := by
      have m' := (h.proper_θ (U s)).maps m
      refine AlexanderSpanierDeRhamCochain.null_map (AlexanderSpanierDeRhamCochain.null_map (null _ ⟨(h.proper_tr _).maps m', fun v => n ?_⟩))
      refine Fintype.mem_piFinset.trans ((forall_congr' fun i => ?_).trans (and_iff_right m).symm)
      have v := (hr _ v i).trans (τ2 s i)
      rw [Finset.mem_filter_univ]
      refine ⟨fun c => ?_, fun c => gap _ _ ((h.size_tr m' (d ∘ j) i).2.trans_lt (max_lt ?_ (v.trans_lt (lt _))))⟩
      · have := (h.size_tr ((h.proper_tr (d ∘ j)).maps m') (-(d ∘ j)) i).1.trans (max_le v ((norm_neg _).trans_le c))
        rw [Pt.comap_comap _ (C.tr _), show (C.tr _).comp (C.tr _) = _ from (C.tr.map_add_eq_mul _ _).symm, add_neg_cancel, C.tr.map_zero_eq_one, nw] at this
        exact (le_of_mul_le_mul_left ((h.size_θ m (U s) i).ge.trans this) (pos _)).trans_lt (lt τ)
      · rw [h.size_θ m, nw, mul_div_assoc]; exact mul_lt_mul_of_pos_left c (pos _)
    refine ⟨∑ j ∈ J, AlexanderSpanierDeRhamCochain.map (C.θ (U s)) (AlexanderSpanierDeRhamCochain.map (C.tr (d ∘ j)) ω), fun x m => sum_mem fun j hj => side j x m.1 fun e => m.2 (e.1 hj), ?_, ?_⟩
    · have a := sec (productMap (.id _ _) (bif s then b.comp (dilationPullback Λ u) else b)) (U s) (Algebra.TensorProduct.productMap_left _ _)
        (fun x m => ⟨by cases s; exacts [P.start m.1, P.stop m.1], by simpa [O, Pt.comap_comap] using m⟩) (fun {Ω} φ m => by
          simp only [cond_true, cond_false, φ.comp_assoc]
          rw [← AlgHom.comp_assoc (productMap _ _), Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]
          cases s
          exacts [(one_smul K _).symm, (𝔅.isSec_one Ω).smul (φ.comp b) (bs m) u]) (A2 s)
      have c : deRhamComplex.Exact O k (∑ j ∈ Jᶜ, AlexanderSpanierDeRhamCochain.map (C.θ (U s)) (AlexanderSpanierDeRhamCochain.map (C.tr (d ∘ j)) ω)) := exact_sum fun j hj =>
        ⟨((hω.map (h.proper_tr _)).map (h.proper_θ _)).deg, 0, Cx.Closed.zero.1, fun x m => by
          rw [map_zero, sub_zero]; exact side j x m.1 fun e => Finset.mem_compl.1 hj (e.2 m)⟩
      convert a.sub c using 1
      rw [← J.sum_add_sum_compl]; abel
    · convert Q.sum_mem fun j (_ : j ∈ J) => q2 (U s) (d ∘ j) using 1
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ_[p], Fintype.card_piFinset, Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine congrArg (fun c : ℂ_[p] => _ - c • AlexanderSpanierDeRhamCochain.map (C.θ (U s)) ω) (Finset.prod_congr rfl fun i _ => ?_)
      rw [d3 _ (ε3 s i) (nw s i ▸ (mul_lt_mul_of_pos_left (lt τ) (pos _)).le.trans (A2 s i)), mul_div_assoc, map_mul]
  obtain ⟨α, a1, a2, a3⟩ := key true
  obtain ⟨β, b1, b2, b3⟩ := key false
  obtain ⟨L, _, ψ, κ, hψ, ex⟩ := P.homotopy O op k ω' cl
  have ext l : ∃ γ ∈ Q, deRhamComplex.NullOn (Z \ O) γ ∧ deRhamComplex.Exact O k (ψ l * κ l - γ) := by
    obtain ⟨γ, c, e, n⟩ := isSoft_deRham.exists_extend op (hψ l).1.1
    refine ⟨γ * κ l, q3 γ (isSoft_deRham.closed_extend (fun _ m => And.left m) ⟨c, fun x m => ?_⟩ n) _ (hψ l).2.2 (hψ l).2.1,
      fun x m => AlexanderSpanierDeRhamCochain.null_mul (n x m) _, ?_⟩
    · simpa using sub_mem ((hψ l).1.2 x m) (isSoft_deRham.d_null _ _ (e x m))
    · rw [← sub_mul]
      exact ⟨by simpa using AlexanderSpanierDeRhamCochain.deg_mul (sub_mem (hψ l).1.deg c.deg) (hψ l).2.1.deg, 0, Cx.Closed.zero.1,
        fun x m => by simpa using AlexanderSpanierDeRhamCochain.null_mul (e x m) (κ l)⟩
  choose γ g1 g2 g3 using ext
  have : α - β - ∑ l, γ l ∈ Q := by
    refine q1 _ (isSoft_deRham.exact_extend op ?_ fun x m => sub_mem (sub_mem (a1 x m) (b1 x m)) (sum_mem fun l _ => g2 l x m))
    convert ((a2.sub b2).add ex).add (exact_sum (s := .univ) fun l _ => g3 l) using 1
    rw [Finset.sum_sub_distrib, cond_true, cond_false]; abel
  have e s : ∏ i, Multivectors.PS.md (w s i) = Multivectors.PS.md (U s) ^ (∑ i, bif C.sgn i then 1 else -1 : ℤ) := by
    induction (Finset.univ : Finset I) using Finset.induction with
    | empty => simp
    | insert i t n ih => rw [Finset.prod_insert n, Finset.sum_insert n, zpow_add₀ (Multivectors.PS.modulus_ne_zero₂ _), ih]; cases c : C.sgn i <;> simp [w, c]
  simp only [e, U, cond_true, cond_false, map_one, one_zpow, show AlexanderSpanierDeRhamCochain.map (1 : R →ₐ[ℂ_[p]] R) ω = ω from AlexanderSpanierDeRhamCochain.map_id ω] at a3 b3
  refine (Q.smul_mem_iff (s := ∏ _ : I, Multivectors.PS.md (τ / ε)) (Finset.prod_ne_zero_iff.2 fun _ _ => Multivectors.PS.modulus_ne_zero₂ _)).1 ?_
  convert add_mem (sub_mem ((Q.sub_mem_iff_left (sum_mem fun l _ => g1 l)).1 this) a3) b3 using 1
  rw [op_apply]; module

theorem keeps_mean (a) : C.mean a ∈ keeps Z := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b x y => rw [map_add]; exact add_mem x y
  | single a c => rw [mean_single]; exact Subalgebra.smul_mem _ (keeps_pull (h.proper_tr a)) c

theorem keeps_op : C.op u ∈ keeps Z := sub_mem (Subalgebra.smul_mem _ (keeps_pull (h.proper_θ u)) _) (one_mem _)

set_option maxHeartbeats 400000 in
theorem nilpotent {Κ D b} (P : IsPath 𝔅 Z C.c u Κ D b) (fx : ∀ κ ∈ Κ, AlexanderSpanierDeRhamCochain.map (C.θ u) κ = κ ∧ ∀ a, AlexanderSpanierDeRhamCochain.map (C.tr a) κ = κ) {n : ℕ} (lt : k < n)
    (hω : deRhamComplex.Closed Z k ω) : ∃ a, aug a = 1 ∧ deRhamComplex.Exact Z k (C.mean a ((C.op u ^ n) ω)) := by
  let Q k : Submodule ℂ_[p] (AlexanderSpanierDeRhamCochain p R) := .span _ {φ | deRhamComplex.Exact Z k φ ∨ ∃ a ψ, deRhamComplex.Closed Z k ψ ∧ AlexanderSpanierDeRhamCochain.map (C.tr a) ψ - ψ = φ}
  have q1 {k φ} (e : deRhamComplex.Exact Z k φ) : φ ∈ Q k := Submodule.subset_span (.inl e)
  have q2 {k ψ} a (c : deRhamComplex.Closed Z k ψ) : AlexanderSpanierDeRhamCochain.map (C.tr a) ψ - ψ ∈ Q k := Submodule.subset_span (.inr ⟨a, ψ, c, rfl⟩)
  have qθ k u : Q k ≤ (Q k).comap (pull (C.θ u)) := Submodule.span_le.2 <| by
    rintro _ (e | ⟨a, ψ, c, rfl⟩)
    · exact q1 (e.map (h.proper_θ u))
    · obtain ⟨a', e⟩ := C.θ_tr u a
      simpa [AlexanderSpanierDeRhamCochain.map_map, e] using q2 a' (c.map (h.proper_θ u))
  have qop {k} n := Module.End.pow_apply_mem_of_forall_mem (f' := C.op u) (p := Q k) n fun φ m => sub_mem (Submodule.smul_mem (Q k) _ (qθ k u m)) m
  have : (C.op u ^ n) ω ∈ Q k := by
    induction n generalizing k ω with
    | zero => simp [show ω = 0 from (isSoft_deRham.deg_neg k lt).le hω.deg]
    | succ n ih =>
      rw [pow_succ]
      refine h.step P hω ((Q k).comap (C.op u ^ n)) (fun _ e => qop n _ (q1 e)) (fun u a => qop n _ (by simpa using qθ k u (q2 a hω))) fun ψ c κ m co => ?_
      have e : Commute (C.op u) (LinearMap.mulRight ℂ_[p] κ) := LinearMap.ext fun φ => by simp [op_apply, (fx κ m).1, sub_mul]
      have le : Q (k - 1) ≤ (Q k).comap (LinearMap.mulRight ℂ_[p] κ) := Submodule.span_le.2 <| by
        rintro _ (e | ⟨a, ψ, c, rfl⟩)
        · simpa using q1 ((mul_right (isSoft_deRham.closed e) co).2 e)
        · simpa [sub_mul, (fx κ m).2] using q2 a (mul_right c co).1
      exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (LinearMap.congr_fun (e.pow_left n).eq ψ) (le (ih (by omega) c)))
  generalize (C.op u ^ n) ω = φ at this
  induction this using Submodule.span_induction with
  | zero => exact ⟨1, map_one _, by simpa using .zero⟩
  | smul c φ _ ih => exact ih.imp fun a e => ⟨e.1, by simpa using e.2.smul c⟩
  | add φ ψ _ _ x y =>
    obtain ⟨a, a1, a2⟩ := x; obtain ⟨b, b1, b2⟩ := y
    refine ⟨a * b, by simp [a1, b1], ?_⟩
    rw [map_add]
    exact .add (by rw [mul_comm, map_mul, Module.End.mul_apply]; exact Keeps.exact (h.keeps_mean b) a2)
      (by rw [map_mul, Module.End.mul_apply]; exact Keeps.exact (h.keeps_mean a) b2)
  | mem φ m =>
    rcases m with e | ⟨a, ψ, c, rfl⟩
    · exact ⟨1, map_one _, by simpa⟩
    have := LF.proper p K
    have : LocallyCompactSpace (Multiplicative (I → K)) := inferInstanceAs (LocallyCompactSpace (I → K))
    have sm : ∀ᶠ a in 𝓝 ((0 : K) • a), deRhamComplex.Exact Z k (AlexanderSpanierDeRhamCochain.map (C.tr a) ψ - ψ) := by
      rw [zero_smul]; exact IsAction.smooth (ρ := C.tr.toMonoidHom) ⟨fun _ => (h.proper_tr _).maps, h.cont⟩ h.space c
    obtain ⟨m, hm⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (LF.norm_p_lt p K)).smul_const a).eventually sm).exists
    refine ⟨∑ j ∈ .range (p ^ m), .single (j • a) (p ^ m : ℂ_[p])⁻¹, by simp [aug_single, hp.out.ne_zero], ?_⟩
    simp only [map_sum, mean_single, ← Finset.smul_sum, LinearMap.smul_apply]
    refine .smul ?_ _
    rw [LinearMap.sum_apply]
    simp only [pull_apply, map_sub, map_char, ← succ_nsmul]
    rwa [Finset.sum_range_sub fun j => AlexanderSpanierDeRhamCochain.map (C.tr (j • a)) ψ, zero_smul, C.tr.map_zero_eq_one, ← pull_apply 1, map_one,
      ← Nat.cast_smul_eq_nsmul K, Nat.cast_pow]

end IsCellOnStratum
end Cell
end ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
