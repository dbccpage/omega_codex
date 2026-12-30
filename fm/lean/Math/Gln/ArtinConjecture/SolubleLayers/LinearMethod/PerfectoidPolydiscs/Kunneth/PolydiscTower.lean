import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Kunneth.FibreFunctions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {x : Pt p R} {r ρ ρ' ε : ℝ}
variable {ι X : Type} {t : ι → AddChar (PInvertedNaturals p) S} {s : Set ι}

theorem PerfectoidKunneth.exists_radius (c : IsCompact Z) {a : R} (h : ∀ x ∈ Z, x a < 1) : ∀ᶠ ρ in 𝓝[<] 1, ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ x ∈ Z, x a < ρ :=
  Eventually.and (Ioo_mem_nhdsLT one_pos) (eventually_nhdsWithin_of_eventually_nhds (c.eventually_forall_of_forall_eventually fun x m =>
    (Pt.continuous_val a).snd'.continuousAt.eventually_lt continuousAt_fst (h x m)))

theorem IsPerfDisc.isSpace {t} (h : IsPerfDisc f t Z' Z) : IsSpace Z' := fun y m => by
  have M : Set.MapsTo (Pt.comap f) Z' Z := Set.mapsTo_iff_image_subset.2 h.image.le
  obtain ⟨K, a, b, c⟩ := h.base _ (M m)
  obtain ⟨ρ, u, v⟩ := exists_between (h.lt y m)
  refine ⟨_, fun _ m => m.1.1, h.compact K a b ρ ⟨(y.nonneg _).trans_lt u, v⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (Pt.continuous_comap f).continuousWithinAt.tendsto_nhdsWithin M c,
    (Pt.continuous_val _).continuousWithinAt.eventually_le_const u] with z a b c using ⟨⟨a, b⟩, c⟩

namespace IsPerfPoly

theorem isIso (h : IsPerfPoly f t ∅ Z' Z) : IsIso f Z' Z := by
  have M : Set.MapsTo (Pt.comap f) Z' Z := Set.mapsTo_iff_image_subset.2 h.image.le
  have d := h.dense f.range (by simp) (by simp)
  refine ⟨⟨M, fun V a c => by simpa using h.compact V a c (1 / 2) (by norm_num)⟩, ⟨M, fun y m z n e => ?_, h.image.ge⟩, fun y m a ε e0 => ?_⟩
  · refine Pt.ext fun a => eq_of_forall_dist_le fun ε e0 => ?_
    obtain ⟨b, ⟨c, k⟩, u, v⟩ := d y m z n a _ (half_pos e0)
    have : y b = z b := k ▸ DFunLike.congr_fun e c
    have A := abs_le.1 (abs_sub_map_le_sub y a b)
    have B := abs_le.1 (abs_sub_map_le_sub z a b)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨_, ⟨c, rfl⟩, u, -⟩ := d y m y m a ε e0
    exact ⟨c, 1, by simpa using u⟩

theorem step {i} (h : IsPerfPoly f t (insert i s) Z' Z) (n : i ∉ s) : ∃ (T : Type) (_ : CommRing T) (_ : Algebra ℂ_[p] T) (f₁ : R →ₐ[ℂ_[p]] T)
    (g : T →ₐ[ℂ_[p]] S) (u : AddChar (PInvertedNaturals p) T) (W : _), g.comp f₁ = f ∧ (∀ a, g (u a) = t i a) ∧ IsPerfDisc f₁ u W Z ∧ IsPerfPoly g t s Z' W := by
  classical
  obtain ⟨T, _, _, f, g, u, rfl, e, gen⟩ : ∃ (T : Type) (_ : CommRing T) (_ : Algebra ℂ_[p] T) (f₁ : R →ₐ[ℂ_[p]] T) (g : T →ₐ[ℂ_[p]] S) (u : AddChar (PInvertedNaturals p) T),
      g.comp f₁ = f ∧ (∀ a, g (u a) = t i a) ∧ ∀ B : Subalgebra ℂ_[p] T, (∀ a, f₁ a ∈ B) → (∀ a, u a ∈ B) → ∀ a, a ∈ B := by
    refine ⟨Algebra.adjoin ℂ_[p] (.range f ∪ .range (t i)), inferInstance, inferInstance, f.codRestrict _ fun a => Algebra.subset_adjoin (by simp), Subalgebra.val _,
      ⟨fun a => ⟨t i a, Algebra.subset_adjoin (by simp)⟩, Subtype.ext (t i).map_zero_eq_one, fun a b => Subtype.ext ((t i).map_add_eq_mul a b)⟩,
      rfl, fun _ => rfl, fun B a b x => Algebra.adjoin_le ?_ (Algebra.adjoin_adjoin_coe_preimage.ge (show x ∈ ⊤ from trivial))⟩
    rintro ⟨x, _⟩ (⟨c, rfl : _ = x⟩ | ⟨c, rfl : _ = x⟩)
    exacts [a c, b c]
  have D : IsPerfDisc f u (Pt.comap g '' Z') Z := by
    refine ⟨h.base, (Set.image_image ..).trans h.image, Set.forall_mem_image.2 fun y m => by simpa [e] using h.lt y m i, fun V a c ρ l => ?_,
      fun B a b _ _ _ _ x ε e0 => ⟨x, gen B a (b) x, by simpa⟩, Set.forall_mem_image.2 fun y m => ?_⟩
    · refine (congrArg IsCompact (Set.ext fun y => ⟨?_, ?_⟩)).mp ((h.compact V a c ρ l).image (Pt.continuous_comap g))
      · rintro ⟨y, m, rfl⟩; exact ⟨⟨⟨y, m.1.1, rfl⟩, m.1.2⟩, by simpa [e] using m.2 i⟩
      rintro ⟨⟨⟨y, m, rfl⟩, v⟩, k⟩
      obtain ⟨Ω, ψ, rfl⟩ := y.exists_geo
      obtain ⟨φ, m', a, b⟩ := h.full Ω ψ (fun _ => ψ.toMonoidHom.compAddChar (t i)) m fun _ => h.lt _ m i (.inl rfl)
      have E : (Pt.of φ).comap g = (Pt.of ψ).comap g := Pt.ext fun x => congrArg norm
        (gen (AlgHom.equalizer (φ.comp g) (ψ.comp g)) (DFunLike.congr_fun a) (by simp [e, b]) x)
      exact ⟨_, ⟨⟨m', by rwa [← E] at v⟩, fun j m => by simpa [b j m, e] using k⟩, E⟩
    · obtain ⟨Ω, ψ, rfl⟩ := y.exists_geo
      refine ⟨Ω, ψ.comp g, rfl, fun τ l => ?_⟩
      obtain ⟨φ, m', a, b⟩ := h.full Ω ψ (fun _ => τ) m fun _ => l
      exact ⟨φ.comp g, ⟨_, m', rfl⟩, a, by simp [e, b]⟩
  refine ⟨T, _, _, f, g, u, _, rfl, e, D, D.isSpace, rfl, fun y m j k => h.lt y m j (.inr k), fun V a c ρ l => ?_,
    fun B a b => h.dense B (fun _ => a _) (Set.forall_mem_insert.2 ⟨fun c => e c ▸ a _, b⟩), fun Ω ψ τ m l => ?_⟩
  · obtain ⟨σ, ⟨s1, s2⟩, s3⟩ := ((PerfectoidKunneth.exists_radius c fun y m => D.lt y (a m)).and (Ioo_mem_nhdsLT l.2)).exists
    refine (congrArg IsCompact (Set.ext fun y => ?_)).mp ((h.compact _ ((Set.image_mono a).trans D.image.le) (c.image (Pt.continuous_comap f)) σ s1).inter_right
      ((c.isClosed.preimage (Pt.continuous_comap g)).inter (isClosed_biInter (s := s) fun j _ => isClosed_le (Pt.continuous_val (t j 1)) (continuous_const (y := ρ)))))
    exact ⟨fun m => ⟨⟨m.1.1.1, m.2.1⟩, by simpa using m.2.2⟩, fun m => ⟨⟨⟨m.1.1, _, m.1.2, rfl⟩,
      Set.forall_mem_insert.2 ⟨e 1 ▸ (s2 _ m.1.2).le, fun j k => (m.2 j k).trans s3.1.le⟩⟩, m.1.2, Set.mem_iInter₂.2 m.2⟩⟩
  · obtain ⟨φ, m', a, b⟩ := h.full Ω ψ (fun j => if j ∈ s then τ j else ψ.toMonoidHom.compAddChar (t i)) m fun j => by
      split_ifs; exacts [l j, h.lt _ m i (.inl rfl)]
    exact ⟨φ, m', AlgHom.ext (gen (AlgHom.equalizer (φ.comp g) (ψ.comp g)) (DFunLike.congr_fun a) (by simp [e, b, n])), fun j k => by simp [b, k]⟩

instance _root_.ArtinSoluble.L.BerkovichSpaces.PerfectoidKunneth.subsingleton : Subsingleton (Pt p ℂ_[p]) := ⟨fun x y => Pt.ext fun c => (x.const c).trans (y.const c).symm⟩

end IsPerfPoly

namespace PerfectoidKunneth
variable [Fintype ι] (D : Disc p ι X)

def coord (i : ι) : AddChar (PInvertedNaturals p) (Hol D) := ⟨Hol.coord D i, by ext; simp, fun a b => by ext; simp [AddChar.map_add_eq_mul]⟩

theorem poly_spec : IsPerfPoly (Algebra.ofId _ _) (coord D) .univ (spec D) {.of (.id ℂ_[p] ℂ_[p])} := by
  obtain ⟨τ, e⟩ := exists_char (p := p) 0 (0 : ℂ_[p])
  obtain ⟨φ, o, -⟩ := existsUnique_point D (fun _ => τ) (by simp [← addChar_root_pow τ 0, e])
  refine ⟨fun _ _ => ⟨_, le_rfl, isCompact_singleton, self_mem_nhdsWithin⟩,
    Set.ext fun _ => iff_of_true ⟨_, o.1, Subsingleton.elim _ _⟩ (Subsingleton.elim (α := Pt p ℂ_[p]) _ _),
    fun y m i _ => BerkovichPoints.coord_lt m i, fun V _ c ρ l => ?_, fun B _ b y m z n a ε e0 => ?_, fun Ω ψ τ _ l => ?_⟩
  · refine (congrArg IsCompact (Set.ext fun y => ?_)).mp ((isCompact_ball D l.2).inter_right (c.isClosed.preimage (Pt.continuous_comap (Algebra.ofId _ _))))
    rw [Set.mem_inter_iff, mem_ball_iff D l]; simp only [Set.mem_univ, true_implies]; exact and_right_comm
  · have k (y) (m : y ∈ spec D) : ∀ᶠ s in atTop, y (a - ∑ e ∈ s, D.coeff (Hol.ev D · a) e • ∏ i, Hol.coord D i (e i)) < ε := by
      obtain ⟨Ω, ψ, rfl⟩ := y.exists_geo
      filter_upwards [Metric.tendsto_nhds.1 (BerkovichPoints.hasSum_point m a) ε e0] with s h
      simpa [dist_eq_norm'] using h
    obtain ⟨s, h⟩ := ((k y m).and (k z n)).exists
    exact ⟨_, sum_mem fun e _ => B.smul_mem (prod_mem fun i _ => b i trivial (e i)) _, h⟩
  · obtain ⟨φ, h, -⟩ := existsUnique_point D τ l
    exact ⟨φ, h.1, Subsingleton.elim _ _, fun i _ => h.2 i⟩

open Algebra.TensorProduct in
theorem poly_times (hZ : IsSpace Z) :
    IsPerfPoly includeLeft (fun i => (includeRight (R := ℂ_[p]) (A := R)).toMonoidHom.compAddChar (coord D i)) .univ (times Z (spec D)) Z := by
  have mem {Ω : Geo p} {φ : R →ₐ[ℂ_[p]] Ω} {ψ : Hol D →ₐ[ℂ_[p]] Ω} (a : .of φ ∈ Z) (b : .of ψ ∈ spec D) : .of (productMap φ ψ) ∈ times Z (spec D) := by
    simp [times, Pt.comap_of, a, b]
  refine ⟨hZ, (Set.image_subset_iff.2 fun _ m => m.1).antisymm fun x m => ?_, fun y m i _ => BerkovichPoints.coord_lt m.2 i, fun V a c ρ l => ?_,
    fun B u v y m z n a ε e0 => ?_, fun Ω ψ τ m l => ?_⟩
  · obtain ⟨Ω, ψ, rfl⟩ := x.exists_geo
    obtain ⟨τ, e⟩ := exists_char (p := p) 0 (0 : Ω)
    obtain ⟨φ, h, -⟩ := existsUnique_point D (fun _ => τ) (by simp [← addChar_root_pow τ 0, e])
    exact ⟨_, mem m h.1, by simp [Pt.comap_of]⟩
  · refine (congrArg IsCompact (Set.ext fun y => ?_)).mp (BerkovichPoints.isCompact_times c (isCompact_ball D l.2))
    rw [times, Set.mem_setOf, mem_ball_iff D l]
    exact ⟨fun m => ⟨⟨⟨a m.1, m.2.1⟩, m.1⟩, fun i _ => m.2.2 i⟩, fun m => ⟨m.1.2, m.1.1.2, fun i => m.2 i trivial⟩⟩
  · induction a using TensorProduct.induction_on with
    | zero => exact ⟨0, by simpa⟩
    | add a b h k =>
      obtain ⟨⟨a, h⟩, b, k⟩ := And.intro h k
      refine ⟨a + b, add_mem h.1 k.1, ?_⟩
      rw [add_sub_add_comm]; exact ⟨(y.add_le _ _).trans_lt (max_lt h.2.1 k.2.1), (z.add_le _ _).trans_lt (max_lt h.2.2 k.2.2)⟩
    | tmul a b =>
      obtain ⟨δ, d0, d⟩ := exists_pos_mul_lt e0 (max (y (a ⊗ₜ 1)) (z (a ⊗ₜ 1)))
      obtain ⟨c, k⟩ := (poly_spec D).dense (B.comap includeRight) (Subalgebra.algebraMap_mem _) v _ m.2 _ n.2 b δ d0
      refine ⟨a ⊗ₜ c, by simpa using B.mul_mem (u a) k.1, ?_⟩
      rw [← TensorProduct.tmul_sub, show a ⊗ₜ[ℂ_[p]] (b - c) = a ⊗ₜ 1 * 1 ⊗ₜ (b - c) by simp, map_mul, map_mul]
      exact ⟨(mul_le_mul (le_max_left _ _) k.2.1.le (y.nonneg _) (by simp)).trans_lt d, (mul_le_mul (le_max_right _ _) k.2.2.le (z.nonneg _) (by simp)).trans_lt d⟩
  · obtain ⟨φ, h, -⟩ := existsUnique_point D τ l
    exact ⟨_, mem (φ := ψ.comp includeLeft) m.1 h.1, productMap_left _ _, fun i _ a => (productMap_right_apply _ _ _).trans (h.2 i a)⟩

end ArtinSoluble.L.BerkovichSpaces.PerfectoidKunneth
