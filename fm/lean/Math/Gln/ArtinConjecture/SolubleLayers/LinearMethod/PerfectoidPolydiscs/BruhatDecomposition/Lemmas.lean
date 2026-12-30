import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeRhamCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.PrincipalSeries.Modulus
noncomputable section
open Filter Topology
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap)
namespace ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
open C.Rec Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {R S I : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] {Ω : Geo p} {N : ℕ}
variable {𝔅 : FarguesFontaineRing Λ} {Z V : Set (Pt p R)} {Z' : Set (Pt p S)} {f : R →ₐ[ℂ_[p]] S}

theorem ClosedCond.and {P Q} (h : ClosedCond Z P) (h' : ClosedCond Z Q) : ClosedCond Z fun Ω φ => P Ω φ ∧ Q Ω φ :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, a.inter c, fun Ω φ m => and_congr (b Ω φ m) (d Ω φ m)⟩

theorem ClosedCond.all {P : I → _} (h : ∀ i, ClosedCond Z (P i)) : ClosedCond Z fun Ω φ => ∀ i, P i Ω φ := by
  choose A a b using h
  exact ⟨_, isClosed_iInter a, fun Ω φ m => Set.mem_iInter.trans (forall_congr' fun i => b i Ω φ m)⟩

theorem ClosedCond.eq (a b : R) : ClosedCond Z fun _ φ => φ a = φ b :=
  ⟨{x | x (a - b) = 0}, isClosed_eq (by fun_prop) (by fun_prop), by simp [sub_eq_zero]⟩

theorem exists_bound (h : IsCompact V) (a : R) : ∃ B > 0, ∀ x ∈ V, x a ≤ B :=
  let ⟨B, pos, le⟩ := (h.image (Pt.continuous_val a)).isBounded.exists_pos_norm_le
  ⟨B, pos, fun x hx => (le_abs_self _).trans (le _ ⟨x, hx, rfl⟩)⟩

theorem compact_times (h : IsCompact Z) (h' : IsCompact Z') : IsCompact (times Z Z') := by
  have (s : R ⊗[ℂ_[p]] S) : ∃ B, ∀ x ∈ times Z Z', x s ≤ B := by
    induction s with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb => exact ha.elim fun A ha => hb.elim fun B hb => ⟨max A B, fun x m => (x.add_le _ _).trans (max_le_max (ha x m) (hb x m))⟩
    | tmul a b =>
      obtain ⟨A, pos, ha⟩ := exists_bound h a
      obtain ⟨B, -, hb⟩ := exists_bound h' b
      exact ⟨A * B, fun x m => by simpa [← map_mul] using mul_le_mul (ha _ m.1) (hb _ m.2) (Pt.nonneg _ _) pos.le⟩
  choose B hB using this
  exact (Pt.isCompact_le B).of_isClosed_subset ((h.isClosed.preimage (Pt.continuous_comap _)).inter (h'.isClosed.preimage (Pt.continuous_comap _)))
    fun x m s => hB s x m

theorem proper_section {g : S →ₐ[ℂ_[p]] R} (e : f.comp g = .id _ _) (hf : Set.MapsTo (Pt.comap f) Z' Z) (hg : Set.MapsTo (Pt.comap g) Z Z') :
    IsProper f Z' Z := by
  have e (y : Pt p S) : (y.comap f).comap g = y := by rw [Pt.comap_comap, e]; rfl
  refine ⟨hf, fun V sub c => ?_⟩
  convert (c.inter_right (t := {x : Pt p R | (x.comap g).comap f = x}) 
    (isClosed_eq ((Pt.continuous_comap f).comp (Pt.continuous_comap g)) continuous_id)).image (Pt.continuous_comap g)
  refine Set.ext fun y => ⟨fun h => ⟨_, ⟨h.2, by simp [e]⟩, e y⟩, ?_⟩
  rintro ⟨x, ⟨a, b : _ = _⟩, rfl⟩
  exact ⟨hg (sub a), by simpa [b]⟩

theorem closed_sum {ι : Type} {s : Finset ι} {φ : ι → AlexanderSpanierDeRhamCochain p R} {k} (h : ∀ i ∈ s, deRhamComplex.Closed Z k (φ i)) : deRhamComplex.Closed Z k (∑ i ∈ s, φ i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) .zero h
theorem exact_sum {ι : Type} {s : Finset ι} {φ : ι → AlexanderSpanierDeRhamCochain p R} {k} (h : ∀ i ∈ s, deRhamComplex.Exact Z k (φ i)) : deRhamComplex.Exact Z k (∑ i ∈ s, φ i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) .zero h

section cont
variable {G : Type} [AddCommGroup G] [TopologicalSpace G] (ρ : AddChar G (R →ₐ[ℂ_[p]] R))

variable (Z) in
def Cont : Prop := ∀ V ⊆ Z, IsCompact V → ∀ s, ∀ ε > 0, ∀ᶠ k in 𝓝 0, ∀ x ∈ V, x (ρ k s - s) < ε

variable (R S) in
def onLeft : (R →ₐ[ℂ_[p]] R) →* R ⊗[ℂ_[p]] S →ₐ[ℂ_[p]] R ⊗[ℂ_[p]] S :=
  ⟨⟨(Algebra.TensorProduct.map · (.id _ _)), by ext <;> simp⟩, fun _ _ => by ext <;> simp⟩
@[simp] theorem onLeft_tmul (g : R →ₐ[ℂ_[p]] R) (a b) : onLeft R S g (a ⊗ₜ b) = g a ⊗ₜ b := rfl
theorem onLeft_right (g : R →ₐ[ℂ_[p]] R) : (onLeft R S g).comp includeRight = includeRight := by ext; simp

theorem map_char (a b : G) (φ) : AlexanderSpanierDeRhamCochain.map (ρ a) (AlexanderSpanierDeRhamCochain.map (ρ b) φ) = AlexanderSpanierDeRhamCochain.map (ρ (a + b)) φ := by rw [AlexanderSpanierDeRhamCochain.map_map, ρ.map_add_eq_mul]; rfl

variable {ρ}
theorem Cont.tensor (h : Cont Z ρ) {W : Set (Pt p (R ⊗[ℂ_[p]] S))} (m : Set.MapsTo (Pt.comap includeLeft) W Z) :
    Cont W ((onLeft R S).compAddChar ρ) := fun V sub c s ε hε => by
  induction s with
  | zero => simp [hε]
  | add a b ha hb =>
    filter_upwards [ha, hb] with k ha hb x m
    rw [map_add, add_sub_add_comm]; exact (x.add_le _ _).trans_lt (max_lt (ha x m) (hb x m))
  | tmul a b =>
    obtain ⟨B, pos, hB⟩ := exists_bound c (1 ⊗ₜ b)
    filter_upwards [h _ (m.mono_left sub).image_subset (c.image (Pt.continuous_comap _)) a _ (div_pos hε pos)] with k hk x m
    simpa [← map_mul, ← TensorProduct.sub_tmul] using (mul_le_mul_of_nonneg_left (hB x m) (Pt.nonneg _ _)).trans_lt ((lt_div_iff₀ pos).1 (hk _ ⟨x, m, rfl⟩))

theorem Cont.joint [IsTopologicalAddGroup G] (h : Cont Z ρ) (sub : V ⊆ Z) (c : IsCompact V) : Continuous fun z : G × V => z.2.1.comap (ρ z.1) := by
  refine continuous_induced_rng.2 (continuous_pi fun s => continuous_iff_continuousAt.2 fun z => ?_)
  refine (((Pt.continuous_val (ρ z.1 s)).comp (continuous_subtype_val.comp continuous_snd)).tendsto z).congr_dist
    (Metric.tendsto_nhds.2 fun ε hε => ?_)
  filter_upwards [(Continuous.tendsto' (f := fun y : G × V => y.1 - z.1) (by fun_prop) z 0 (sub_self _)).eventually (h V sub c (ρ z.1 s) ε hε)] with y hy
  have := (abs_sub_map_le_sub y.2.1 _ _).trans_lt (hy _ y.2.2)
  rw [← AlgHom.mul_apply, ← ρ.map_add_eq_mul, sub_add_cancel, abs_sub_comm] at this
  simpa [Real.dist_eq] using this
end cont

theorem proper_of_group {Γ : Type} [Group Γ] (ρ : Γ →* R →ₐ[ℂ_[p]] R) (h : ∀ γ, Set.MapsTo (Pt.comap (ρ γ)) Z Z) (γ) : IsProper (ρ γ) Z Z :=
  proper_section (g := ρ γ⁻¹) (map_mul_eq_one ρ (mul_inv_cancel γ)) (h _) (h _)

theorem exists_net {ε A : Kˣ} (le : ‖ε.1‖ ≤ ‖A.1‖) : ∃ (ι : Type) (_ : Fintype ι) (d : ι → K), (∀ j, ‖d j‖ ≤ ‖A.1‖) ∧
    (∀ k : K, ‖k‖ ≤ ‖A.1‖ → ∃ e : Equiv.Perm ι, ∀ j, ‖k + d j - d (e j)‖ ≤ ‖ε.1‖) ∧
    ∀ t : Kˣ, ‖ε.1‖ ≤ ‖t.1‖ → ‖t.1‖ ≤ ‖A.1‖ → (Finset.univ.filter (‖d ·‖ ≤ ‖t.1‖)).card = Multivectors.PS.md (t / ε) := by
  have idx (t : Kˣ) (h : ‖ε.1‖ ≤ ‖t.1‖) : ((Multivectors.PS.ball ε.1).relIndex (Multivectors.PS.ball t.1) : ℂ_[p]) = Multivectors.PS.md (t / ε) := by
    have := Multivectors.PS.relIndex_ball t (u := ε / t) (by rw [Units.val_div_eq_div_val, norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _))
    rwa [mul_div_cancel, ← map_inv, inv_div] at this
  let H := (Multivectors.PS.ball ε.1).addSubgroupOf (Multivectors.PS.ball A.1)
  have : H.FiniteIndex := ⟨Nat.cast_ne_zero.1 ((idx A le).trans_ne (Multivectors.PS.modulus_ne_zero₂ _))⟩
  have := Fintype.ofFinite (_ ⧸ H)
  refine ⟨_ ⧸ H, this, (·.out.1), (·.out.2), fun k hk => ?_, fun t h1 h2 => ?_⟩
  · lift k to Multivectors.PS.ball A.1 using hk
    exact ⟨.addLeft k, fun j => (QuotientAddGroup.eq_iff_sub_mem (N := H) (x := k + j.out) (y := ((k : _ ⧸ H) + j).out)).1 (by simp)⟩
  · have e := AddSubgroup.relIndex_ker (K := (Multivectors.PS.ball t.1).addSubgroupOf (Multivectors.PS.ball A.1)) (QuotientAddGroup.mk' H)
    rw [QuotientAddGroup.ker_mk', AddSubgroup.relIndex_addSubgroupOf fun _ h => Multivectors.PS.mem_ball.2 ((Multivectors.PS.mem_ball.1 h).trans h2)] at e
    rw [← idx t h1, e, ← Nat.subtype_card _ fun j => ?_]
    have := SetLike.ext_iff.1 (AddSubgroup.comap_map_eq_self (f := QuotientAddGroup.mk' H) (H := (Multivectors.PS.ball t.1).addSubgroupOf (Multivectors.PS.ball A.1))
      (by rw [QuotientAddGroup.ker_mk']; exact fun _ h => le_trans h h1)) j.out
    rw [AddSubgroup.mem_comap, QuotientAddGroup.mk'_apply, QuotientAddGroup.out_eq'] at this
    rw [this, Finset.mem_filter_univ]; rfl

namespace Coprime
variable {M : ℝ} {b b' c v v' w w' x : 𝔅.B Ω} (h : Coprime 𝔅 M b c)
include h

theorem move (h' : Coprime 𝔅 M b' c) (hv : v' ∈ 𝔅.W Ω ^ F.a) : ∃ v ∈ 𝔅.W Ω ^ F.a, ‖v‖ ≤ M ^ 2 * ‖v'‖ ∧ ∃ r ∈ 𝔅.W Ω, b * v - b' * v' = c * r := by
  obtain ⟨v, a, le, e⟩ := h.solve (b' * v') (by rw [pow_succ']; exact Submodule.mul_mem_mul h'.mem hv)
  exact ⟨v, a, le.trans (by rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_mul_le_of_le h'.le le_rfl) ((norm_nonneg _).trans h.le)), e⟩

theorem unique : (∃ r ∈ 𝔅.W Ω, b * v - x = c * r) → (∃ r ∈ 𝔅.W Ω, b * w - x = c * r) → ∃ k : K, w = v + k • c := by
  rintro ⟨r, hr, e⟩ ⟨s, hs, e'⟩
  obtain ⟨_, m, e⟩ := h.cancel 0 (w - v) (s - r) (by simpa using sub_mem hs hr) (by linear_combination e' - e)
  obtain ⟨k, rfl⟩ := Submodule.mem_one.1 m
  exact ⟨k, by rw [Algebra.smul_def]; linear_combination e⟩

theorem mul (h' : Coprime 𝔅 M b' c) (hv : v' ∈ 𝔅.W Ω ^ F.a) (hw : w ∈ 𝔅.W Ω ^ F.a) : (∃ r ∈ 𝔅.W Ω, b * v - b' * v' = c * r) →
    (∃ r ∈ 𝔅.W Ω, b' * w - b * w' = c * r) → ∃ r ∈ 𝔅.W Ω ^ F.a, v * w - v' * w' = c * r := by
  rintro ⟨r, hr, e⟩ ⟨s, hs, e'⟩
  obtain ⟨t, m, e⟩ := h.cancel (F.a + 1) (b' * (v * w - v' * w')) ((w * r + v' * s) * b')
    (by rw [pow_succ, pow_succ]; exact Submodule.mul_mem_mul (add_mem (Submodule.mul_mem_mul hw hr) (Submodule.mul_mem_mul hv hs)) h'.mem)
    (by linear_combination b' * w * e + b' * v' * e')
  exact h'.cancel _ _ t m e
end Coprime

theorem norm_shift {v w c : 𝔅.B Ω} {k : K} (c0 : c ≠ 0) (e : w = v + k • c) :
    ‖w‖ / ‖c‖ ≤ max (‖v‖ / ‖c‖) ‖k‖ ∧ ‖k‖ ≤ max (‖v‖ / ‖c‖) (‖w‖ / ‖c‖) := by
  have pos := norm_pos_iff.2 c0
  rw [← mul_div_cancel_right₀ ‖k‖ pos.ne', ← norm_smul]
  simp only [max_div_div_right pos.le, div_le_div_iff_of_pos_right pos]
  exact ⟨e ▸ IsUltrametricDist.norm_add_le_max _ _, by simpa [e] using IsUltrametricDist.norm_add_le_max (-v) w⟩

namespace Cell.IsCellOnStratum
variable {C : Cell F R I} (h : C.IsCellOnStratum 𝔅 Z) {x : Pt p R}
include h

theorem v_mem {φ : R →ₐ[ℂ_[p]] Ω} (m : .of φ ∈ Z) (i) : 𝔅.ent (φ.comp (C.v i)) ∈ 𝔅.W Ω ^ F.a := (𝔅.isSec_ent Ω).bij.mapsTo (h.v_maps i m)

theorem proper_tr (k) : IsProper (C.tr k) Z Z :=
  proper_of_group C.tr.toMonoidHom (fun k x m => by obtain ⟨Ω, φ, rfl⟩ := x.exists_geo; exact (h.tr φ m _).1) (.ofAdd k)
theorem proper_θ (u) : IsProper (C.θ u) Z Z :=
  proper_of_group C.θ (fun k x m => by obtain ⟨Ω, φ, rfl⟩ := x.exists_geo; exact (h.θ φ m _).1) u

theorem exists_size (i : I) : ∃ n : Pt p R → ℝ, ContinuousOn n Z ∧ ∀ {Ω : Geo p} {φ : R →ₐ[ℂ_[p]] Ω}, .of φ ∈ Z →
    n (.of φ) = ‖𝔅.ent (φ.comp (C.v i))‖ / ‖𝔅.ent (φ.comp C.c)‖ := by
  obtain ⟨n, a, b⟩ := 𝔅.cont R Empty Unit Empty.elim (fun _ => C.v i) (.X (.inr ())) Z nofun fun _ => h.v_maps i
  obtain ⟨n', a', b'⟩ := 𝔅.cont R Empty Unit Empty.elim (fun _ => C.c) (.X (.inr ())) Z nofun fun _ => h.c_maps
  refine ⟨n / n', a.div a' fun x m => ?_, fun m => by simp [b _ _ m, b' _ _ m]⟩
  obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
  simp [b' _ _ m, h.c_ne φ m]

def size (i : I) : Pt p R → ℝ := (h.exists_size i).choose

theorem size_of {φ : R →ₐ[ℂ_[p]] Ω} (m : .of φ ∈ Z) (i) : h.size i (.of φ) = ‖𝔅.ent (φ.comp (C.v i))‖ / ‖𝔅.ent (φ.comp C.c)‖ :=
  (h.exists_size i).choose_spec.2 m

theorem size_tr (m : x ∈ Z) (k i) :
    h.size i (x.comap (C.tr k)) ≤ max (h.size i x) ‖k i‖ ∧ ‖k i‖ ≤ max (h.size i x) (h.size i (x.comap (C.tr k))) := by
  obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
  rw [Pt.comap_of, h.size_of m, h.size_of (h.tr φ m k).1]
  exact norm_shift (h.c_ne φ m) ((h.tr φ m k).2.2 i) |>.imp (by rw [C.same (h.tr φ m k).2.1]; exact id) (by rw [C.same (h.tr φ m k).2.1]; exact id)

theorem size_θ (m : x ∈ Z) (u i) : h.size i (x.comap (C.θ u)) = ‖(bif C.sgn i then u else u⁻¹).1‖ * h.size i x := by
  obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
  obtain ⟨a, b, c⟩ := h.θ φ m u
  rw [Pt.comap_of, h.size_of m, h.size_of a, C.same b, c, norm_smul, mul_div_assoc]

def box (s : Set ℝ) : Set (Pt p R) := {x ∈ Z | ∀ i, h.size i x ∈ s}

theorem closedIn_box (t : ℝ) : ClosedIn (h.box (.Iic t)) Z := by
  obtain ⟨A, a, e⟩ := continuousOn_iff_isClosed.1 (continuousOn_pi.2 fun i => (h.exists_size i).choose_spec.1) (.Iic fun _ => t) isClosed_Iic
  exact ⟨A, a, by rw [Set.inter_comm, ← e, Set.inter_comm]; rfl⟩

theorem openIn_box [Finite I] (t : ℝ) : OpenIn (h.box (.Iio t)) Z := by
  obtain ⟨A, a, e⟩ := continuousOn_iff'.1 (continuousOn_pi.2 fun i => (h.exists_size i).choose_spec.1) _
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Iio (a := t))
  exact ⟨A, a, by rw [Set.inter_comm, ← e, Set.inter_comm]; exact Set.ext fun _ => and_congr_right' Set.mem_univ_pi.symm⟩

theorem bdd' (sub : V ⊆ Z) (c : IsCompact V) (t : ℝ) : ∃ V' ⊆ h.box (.Iic t), IsCompact V' ∧ ∀ {Ω : Geo p} (φ ψ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ V →
    .of ψ ∈ h.box (.Iic t) → C.E Ω φ ψ → .of ψ ∈ V' := by
  obtain ⟨V', a, b, H⟩ := h.bdd V sub c t
  obtain ⟨A, cl, e⟩ := h.closedIn_box t
  refine ⟨V' ∩ A, e ▸ Set.inter_subset_inter_left _ a, b.inter_right cl, fun φ ψ m m' E => ⟨H φ ψ m m'.1 E fun i => ?_, (e.le m').2⟩⟩
  rw [← div_le_iff₀ (norm_pos_iff.2 (h.c_ne ψ m'.1)), ← h.size_of m'.1]; exact m'.2 i

end Cell.IsCellOnStratum
end ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
