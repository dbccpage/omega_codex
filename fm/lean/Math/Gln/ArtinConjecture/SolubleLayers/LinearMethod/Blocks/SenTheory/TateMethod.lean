import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SenTheory.TateOperators
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Sen
open Tilt
open scoped Classical
variable (p : ℕ) [hp : Fact p.Prime] (R G Q : Type) [NormedCommRing R] [NormedAlgebra (Qp p) R] [Group G] [TopologicalSpace G]
  [NormedCommRing Q] [Algebra R Q]

structure Fib where
  κ : G →ₜ* Weil p
  emb : IsOpenEmbedding κ
  deg : ∀ g, deg (κ g) = 0
  ρ : G → Q →A[R] Q
  one : ∀ x, ρ 1 x = x
  mul : ∀ g h x, ρ (g * h) x = ρ g (ρ h x)
  cont : ∀ x, Continuous (ρ · x)
  norm_ρ : ∀ g x, ‖ρ g x‖ ≤ ‖x‖
  j : Qp p →+* Q
  norm_j : ∀ a, ‖j a‖ ≤ p * ‖a‖
  ρ_j : ∀ g a, ρ g (j a) = j (gal (κ g) a)
  const : ∀ a, (∀ g, gal (κ g) a = a) → j a = algebraMap R Q (algebraMap _ R a)
  ind : ∀ S : Submodule R Q, IsClosed (S : Set Q) → (∀ a, j a ∈ S) → ∀ x, x ∈ S
  ev : Q →A[R] R
  ev_j : ∀ a, ev (j a) = algebraMap _ R a
  univ : ∀ (T : Qp p →+ Qp p), ∀ C ≥ 0, (∀ a, ‖T a‖ ≤ C * ‖a‖) → (∀ b, (∀ g, gal (κ g) b = b) → ∀ a, T (b * a) = b * T a) →
    ∃ Y : Q →L[R] Q, (∀ x, ‖Y x‖ ≤ p * C * ‖x‖) ∧ ∀ a, Y (j a) = j (T a)

namespace Fib
variable {p R G Q} (F : Fib p R G Q) {x : Q} {s : Set G} {V : Subgroup G}

def sm (s : Set G) : Submodule R Q := (Submodule.span R (F.j '' {a | ∀ g ∈ s, gal (F.κ g) a = a})).topologicalClosure

theorem map_eq_of_eq_on_fixed (m : x ∈ F.sm s) (f g : Q →L[R] Q) (h : ∀ a, (∀ g ∈ s, gal (F.κ g) a = a) → f (F.j a) = g (F.j a)) : f x = g x :=
  ContinuousLinearMap.eqOn_closure_span (Set.forall_mem_image.2 h) m

theorem rep_apply_eq_self_of_mem (m : x ∈ F.sm s) {g} (hg : g ∈ s) : F.ρ g x = x :=
  F.map_eq_of_eq_on_fixed m (F.ρ g).toContinuousLinearMap (.id _ _) fun a h => (F.ρ_j g a).trans (congrArg F.j (h g hg))

theorem ev_fix (a : Qp p) : ∀ᶠ g in 𝓝 1, gal (F.κ g) a = a :=
  ((map_continuous (gal.comp F.κ)).tendsto' 1 1 (map_one _)).eventually (near_fix a)

theorem dense_smooth : Dense {x : Q | ∀ᶠ g in 𝓝 1, F.ρ g x = x} :=
  F.ind (Submodule.topologicalClosure ⟨⟨⟨{x : Q | ∀ᶠ g in 𝓝 1, F.ρ g x = x}, fun a b => (a.and b).mono fun g h => by rw [map_add, h.1, h.2]⟩, by simp⟩,
    fun r x a => Eventually.mono a fun g h => by rw [map_smul, h]⟩) isClosed_closure fun a => subset_closure ((F.ev_fix a).mono fun g h => by rw [F.ρ_j, h])

def N (V : Subgroup G) : Set G := {g | g ∈ V ∧ cyc (F.κ g) = 1}

theorem normal {γ n : G} (h : γ ∈ V) (k : n ∈ F.N V) : ∃ m ∈ F.N V, n * γ = γ * m :=
  ⟨γ⁻¹ * (n * γ), ⟨mul_mem (inv_mem h) (mul_mem k.1 h), by simp [k.2]⟩, by simp⟩

variable [IsBoundedSMul R Q]

theorem exists_idem [CompactSpace G] {U : Subgroup G} [Fintype (G ⧸ U)] (cl : IsClosed (U : Set G)) : ∃ e : Q, (∀ u ∈ U, F.ρ u e = e) ∧
    ∑ q : G ⧸ U, F.ρ q.out e = 1 ∧ (∀ g, F.ev (F.ρ g e) = if g ∈ U then 1 else 0) ∧
    ∀ a, (∀ u ∈ U, gal (F.κ u) a = a) → e * F.j a = F.ev (F.j a) • e := by
  obtain ⟨φ, hφ⟩ : ∃ φ : G →ₜ* Γ p, ∀ g, gal (F.κ g) = φ g := ⟨gal.comp F.κ, fun _ => rfl⟩
  obtain ⟨ι, _, x, y, f, d⟩ := exists_dual φ (fun a b e => F.emb.injective (gal_injective (by rwa [hφ, hφ]))) cl
  let c := (algebraMap R Q).comp (algebraMap (Qp p) R)
  have rc : ∀ g a, F.ρ g (c a) = c a := fun g a => (F.ρ g).commutes _
  have fe : ∀ u ∈ U, F.ρ u (∑ i, c (x i) * F.j (y i)) = ∑ i, c (x i) * F.j (y i) := fun u m => by simp only [map_sum, map_mul, rc, F.ρ_j, hφ, f _ u m]
  have D : ∀ (k : Qp p →+* Q) (z : G → Q) z0, (∀ u ∈ U, z u = z0) → ∑ i, k (x i) * ∑ q : G ⧸ U, k (φ q.out (y i)) * z q.out = z0 := fun k z z0 h => by
    obtain ⟨u, m, e⟩ := sum_ite_out U z
    simp only [Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, d, apply_ite k, map_one, map_zero, ite_mul, one_mul, zero_mul, e, h u m]
  have T : ∀ a, (∀ u ∈ U, φ u a = a) → ∑ q : G ⧸ U, F.j (φ q.out a) * F.ρ q.out (∑ i, c (x i) * F.j (y i)) = c a := fun a h => by
    rw [← D c (fun g => c (φ g a)) (c a) fun u m => congrArg c (h u m)]
    simp only [map_sum, map_mul, rc, F.ρ_j, hφ, mul_comm (F.j (φ _ a)), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : F.j _ = c _ := F.const (∑ q : G ⧸ U, φ q.out (y i * a)) fun g => by
      simpa only [map_mul φ, AlgEquiv.mul_apply, hφ, map_sum] using sum_out (U := U) (fun g => φ g (y i * a)) (fun g u m => by simp [f i u m, h u m]) g
    simp only [map_sum, map_mul] at this
    simp only [mul_assoc, ← Finset.mul_sum, this]
  refine ⟨_, fe, by simpa only [map_one, one_mul] using T 1 (by simp), fun g => ?_, ?_⟩
  · simpa [F.ρ_j, F.ev_j, hφ, c, AlgHomClass.commutes] using congrArg (algebraMap _ R) (d g)
  generalize ∑ i, c (x i) * F.j (y i) = e at *
  have : ∀ a, (∀ u ∈ U, φ u a = a) → F.j a * e = (∑ i, F.j (x i) * c (y i)) * c a := fun a h => by
    have := fun i => T (y i * a) fun u m => by rw [map_mul, f i u m, h u m]
    simp only [map_mul, mul_assoc] at this
    rw [← D F.j (fun g => F.j (φ g a) * F.ρ g e) (F.j a * e) fun u m => by simp only [h u m, fe u m]]
    simp only [this, Finset.sum_mul, mul_assoc]
  have e1 := this 1 (by simp)
  simp only [map_one, one_mul, mul_one, hφ] at e1 ⊢
  exact fun a h => by rw [mul_comm, this a h, ← e1, F.ev_j, Algebra.smul_def, mul_comm]; rfl

variable [IsUltrametricDist Q] [CompleteSpace Q]

attribute [local irreducible] Haar.mean Sen.inv in
theorem descent (o : IsOpen (V : Set G)) :
    (∀ c : G → Q, Continuous c → (∀ n ∈ F.N V, ∀ g, c (n * g) = c n + F.ρ n (c g)) → ∃ y, ∀ n ∈ F.N V, c n = F.ρ n y - y) ∧
    (∀ x, (∀ n ∈ F.N V, F.ρ n x = x) → x ∈ F.sm (F.N V)) ∧ ∃ C ≥ 0, ∀ᶠ γ in 𝓝 1, ∃ Y : Q →L[R] Q, (∀ x, ‖Y x‖ ≤ C * ‖x‖) ∧ (∀ x, Y x ∈ F.sm (F.N V)) ∧
      ∀ x ∈ F.sm (F.N V), Y (F.ρ γ x) = F.ρ γ (Y x) ∧ x - (F.ρ γ (Y x) - Y x) ∈ F.sm (insert γ (F.N V)) := by
  have oW : IsOpen (V.map F.κ.toMonoidHom : Set (Weil p)) := F.emb.isOpenMap _ o
  let H := cycKer p ⊓ V.map F.κ.toMonoidHom
  have : CompactSpace H := isCompact_iff_compactSpace.1 (compact_cycKer.inter_right (Subgroup.isClosed_of_isOpen _ oW))
  have toH : ∀ n ∈ F.N V, F.κ n ∈ H := fun n h => ⟨mem_cycKer.2 ⟨F.deg n, h.2⟩, n, h.1, rfl⟩
  have ex : ∀ h : H, ∃ n ∈ F.N V, F.κ n = h := by rintro ⟨_, a, n, b, rfl⟩; exact ⟨n, ⟨b, (mem_cycKer.1 a).2⟩, rfl⟩
  choose ν mν eν using ex
  have cν : Continuous ν := F.emb.continuous_iff.2 (continuous_subtype_val.congr fun h => (eν h).symm)
  have fx : ∀ a, (∀ n ∈ F.N V, gal (F.κ n) a = a) → ∀ w ∈ H, gal w a = a := fun a h w m => by simpa only [eν] using h _ (mν ⟨w, m⟩)
  have mem : ∀ (s : Set G) a, (∀ g ∈ s, gal (F.κ g) a = a) → F.j a ∈ F.sm s := fun s a h => subset_closure (Submodule.subset_span ⟨a, h, rfl⟩)
  obtain ⟨μ⟩ := haar_alg (H := H) inf_le_left
  obtain ⟨P, eP, nP, fP, P1, lP⟩ := exists_proj μ
  let m : Haar (fun (h : H) (x : Q) => F.ρ (ν h) x) (p * 2) :=
    { μ with
      y := fun k q => F.j (μ.y k q)
      norm_le := fun k q => (F.norm_j _).trans (by grw [μ.norm_le])
      act := fun k g q => by rw [μ.act, F.ρ_j, eν]
      fibre := fun k q => by rw [← map_sum, μ.fibre]
      sum_zero := by rw [← map_sum, μ.sum_zero, map_one] }
  refine ⟨fun c cc h => ⟨-m.mean (c ∘ ν), fun n hn => ?_⟩, fun x h => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, ν k = n := ⟨⟨_, toH n hn⟩, F.emb.injective (eν _)⟩
    rw [map_neg, neg_sub_neg]
    exact m.cocycle (cc.comp cν) (F.ρ (ν k)) (map_continuous _) k (map_mul _) fun g =>
      (congrArg c (F.emb.injective (by simp [eν]))).trans (h _ hn (ν g))
  · have C := fun x => (F.cont x).comp' cν
    let L : Q →ₗ[R] Q := ⟨⟨fun x => m.mean fun g => F.ρ (ν g) x, fun a b => by simp only [map_add, m.mean_add (C a) (C b)]⟩, fun r a => by
      have := m.mean_linear (M' := Q) (C a) (AddMonoidHom.mulLeft (algebraMap R Q r)) (continuous_const_mul _) fun a b => mul_left_comm _ a b
      simp only [map_smul]; simpa only [Algebra.smul_def, AddMonoidHom.coe_mulLeft, RingHom.id_apply] using this⟩
    have e : L x = x := by simpa [sub_eq_zero, L] using m.norm_mean_sub_le (C x) (e := 0) (m := x) fun g => by simp [h _ (mν g)]
    refine e ▸ F.ind ((F.sm _).comap L) (isClosed_closure.preimage (AddMonoidHomClass.continuous_of_bound L _ fun x =>
      m.norm_mean_le (C x) fun g => F.norm_ρ _ x)) (fun a => ?_) x
    refine isClosed_closure.mem_of_tendsto (m.tendsto_mean (C _)) ((eP a).mono fun k e => ?_)
    have := mem _ _ fun n h => fP a _ (toH n h)
    simp only [e, map_sum, map_mul, F.ρ_j, eν] at this ⊢
    exact this
  obtain ⟨C, C0, hC⟩ := norm_inv_le oW
  refine ⟨p * (C * 2), by positivity, ?_⟩
  filter_upwards [((map_continuous F.κ).tendsto' 1 1 (map_one _)).eventually hC, o.mem_nhds V.one_mem] with γ b hγ
  obtain ⟨Y, nY, eY⟩ := F.univ ((inv (gal (F.κ γ))).comp P) (C * 2) (by positivity) (fun a => (b _ (fP a)).trans (by grw [nP, mul_assoc]))
    fun b h a => by simp only [AddMonoidHom.comp_apply, lP b (fx b fun n _ => h n), inv_mul _ (h γ)]
  obtain ⟨S, hS⟩ : ∃ S : Subfield (Qp p), ∀ {a}, a ∈ S ↔ ∀ n ∈ F.N V, gal (F.κ n) a = a :=
    ⟨⨅ n ∈ F.N V, RingHom.eqLocusField (gal (F.κ n) : Qp p →+* Qp p) (.id _), by simp only [Subfield.mem_iInf]; exact .rfl⟩
  have st : Set.MapsTo (gal (F.κ γ)) S S := fun a h => hS.2 fun n hn => by
    obtain ⟨k, hk, e⟩ := F.normal hγ hn
    simpa [hS.1 h k hk] using congr(gal (F.κ $e) a)
  have E : ∀ a ∈ S, Y (F.j a) = F.j (inv (gal (F.κ γ)) a) := fun a h => by
    rw [eY, AddMonoidHom.comp_apply, show P a = a by simpa [P1] using lP a (fx a (hS.1 h)) 1]
  let r := (F.ρ γ).toContinuousLinearMap
  refine ⟨Y, nY, F.ind ((F.sm _).comap Y.toLinearMap) (isClosed_closure.preimage Y.continuous) fun a => ?_, fun x hx =>
    ⟨F.map_eq_of_eq_on_fixed hx (Y ∘L r) (r ∘L Y) fun a h => ?_, Submodule.topologicalClosure_minimal _ (t := (F.sm _).comap (1 - (r ∘L Y - Y)).toLinearMap)
      (Submodule.span_le.2 (Set.forall_mem_image.2 fun a h => ?_)) (isClosed_closure.preimage (1 - (r ∘L Y - Y)).continuous) hx⟩⟩
  · change Y _ ∈ F.sm _
    rw [eY]; exact mem _ _ (hS.1 (inv_stable _ st (hS.2 fun n h => fP a _ (toH n h))))
  · change Y (F.ρ γ _) = F.ρ γ (Y _)
    rw [E a (hS.2 h), F.ρ_j, F.ρ_j, E _ (st (hS.2 h))]
    exact congrArg F.j (by simpa only [pow_one] using Sen.inv_pow (gal (F.κ γ)) 1 a)
  · change F.j a - (F.ρ γ (Y (F.j a)) - Y (F.j a)) ∈ F.sm _
    have i := inv_stable _ st (hS.2 h)
    rw [E a (hS.2 h), F.ρ_j, ← map_sub, ← map_sub]
    exact mem _ _ (Set.forall_mem_insert.2 ⟨fix_inv _ a, hS.1 (sub_mem (hS.2 h) (sub_mem (st i) i))⟩)

theorem decompletion_mod_invariants [CompleteSpace R] (o : IsOpen (V : Set G)) {a : G → R} (t : Tendsto a (𝓝 1) (𝓝 1)) : ∀ᶠ γ in 𝓝 1, ∀ x, (∀ n ∈ F.N V, F.ρ n x = x) →
    (F.ρ γ (a γ • F.ρ γ x - x) = a γ • F.ρ γ x - x → x ∈ F.sm (insert γ (F.N V))) ∧
    ∃ y ∈ F.sm (F.N V), x - (a γ • F.ρ γ y - y) ∈ F.sm (insert γ (F.N V)) := by
  obtain ⟨-, S, C, C0, h⟩ := F.descent o
  filter_upwards [h, o.mem_nhds V.one_mem, t (Units.nhds 1),
    ((((NormedRing.inverse_continuousAt 1).tendsto.comp t).sub_const 1).norm.mul_const C).eventually_lt_const (u := 1) (by simp)]
    with γ ⟨Y, n, f, k⟩ hγ u l x hx
  have i := Ring.inverse_mul_cancel _ u
  rw [Function.comp_apply] at l
  generalize Ring.inverse (a γ) = b at i l
  have c : ∀ z, ContractingWith (NNReal.mk (‖b - 1‖ * C) (by positivity)) fun y => z + (b - 1) • Y y := fun z => ⟨l, .of_dist_le_mul fun u v => by
    rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← smul_sub, ← map_sub]; grw [norm_smul_le, n]; exact (mul_assoc ..).ge⟩
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨e1, m⟩ := k x (S x hx)
    have e2 := (k _ (S (F.ρ γ x) fun n hn => by obtain ⟨m, hm, e⟩ := F.normal hγ hn; rw [← F.mul, e, F.mul, hx m hm])).1
    have e3 := F.rep_apply_eq_self_of_mem m (.inl rfl)
    have e4 := congr(b • Y $e)
    have : F.ρ γ x - x = 0 := (c 0).fixedPoint_unique' (by
      simp only [Function.IsFixedPt, map_sub, map_smul, smul_sub, smul_smul, i, e1, e2] at e3 e4 ⊢
      linear_combination (norm := module) -e3 - e4) (by simp [Function.IsFixedPt])
    rwa [← e1, ← map_sub, this, map_zero, sub_zero] at m
  · obtain ⟨z, e⟩ : ∃ z, x + (b - 1) • Y z = z := ⟨_, (c x).fixedPoint_isFixedPt⟩
    refine ⟨b • Y z, Submodule.smul_mem _ _ (f z), ?_⟩
    convert (k z (e ▸ add_mem (S x hx) (Submodule.smul_mem _ _ (f z)))).2 using 1
    rw [map_smul, smul_smul, mul_comm, i]; linear_combination (norm := module) e

end Fib
end ArtinSoluble.L.Blk.Sen
