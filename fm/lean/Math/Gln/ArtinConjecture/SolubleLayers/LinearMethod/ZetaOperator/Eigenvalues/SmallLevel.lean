import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.Basic
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.ZetaEigenvalues
open Z.K (cob cob_add cob_smul cob_zero cob_apply map_cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  {R δ δ' : Type} [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] {X : Frame Q K 𝒦} {𝒱 : Weight N} {U U₁ : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {h₁ : IsNeat U₁} {ϰ : U →* ℂ_[p]ˣ}
  {S : Set (RamanujanSelberg.Pl K)} {χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ} {χ₀ : (FiniteAdeles₈ K)ˣ →* ℂ} {Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p]} {A : Type} [AddCommGroup A]
  {L L₁ L' : Level K N R δ}
open AdelicRules
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem finite_out (hU : IsNeat U) {h : FiniteAdelicGeneralLinear₂ K N → A} (c : HasCompactSupport h) : {x : FiniteAdelicGeneralLinear₂ K N ⧸ U | h x.out ≠ 0}.Finite :=
  have := QuotientGroup.discreteTopology hU.isOpen
  (c.image (QuotientGroup.continuous_mk (N := U))).finite_of_discrete.subset fun x n => ⟨_, subset_closure n, x.out_eq⟩

def hL (T : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ U)) : (FiniteAdelicGeneralLinear₂ K N → Matrix δ δ R) →ₗ[R] AdelicCochain K N R δ →ₗ[R] AdelicCochain K N R δ := by
  refine .mk₂ R (fun h η s a => ∑ x ∈ T, η s (a * x.out) ᵥ* h x.out) ?_ ?_ ?_ ?_ <;> intros <;> funext s a <;>
    simp only [Pi.add_apply, Pi.smul_apply, add_vecMul, vecMul_add, Finset.sum_add_distrib, smul_vecMul, vecMul_smul, Finset.smul_sum]

theorem hecke_eq (hU : IsNeat U) {h : FiniteAdelicGeneralLinear₂ K N → Matrix δ δ R} (c : HasCompactSupport h) : ∀ᶠ T : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ U) in atTop, hecke U h = hL T h :=
  (eventually_ge_atTop (finite_out hU c).toFinset).mono fun T le => by
    funext η s a
    exact finsum_eq_sum_of_support_subset _ fun x n => le ((Set.Finite.mem_toFinset _).2 fun e => n (by simp [e]))

theorem finsum_one {f : FiniteAdelicGeneralLinear₂ K N → A} {c} (h : ∀ u : U, f u = c) (z : ∀ x ∉ U, f x = 0) : ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ U, f x.out = c := by
  have m (x : FiniteAdelicGeneralLinear₂ K N ⧸ U) : x.out ∈ U ↔ QuotientGroup.mk 1 = x := by simpa using (QuotientGroup.eq (s := U) (a := 1) (b := x.out)).symm
  rw [finsum_eq_single _ (QuotientGroup.mk 1) fun x n => z _ ((m x).not.2 n.symm)]
  exact h ⟨_, (m _).2 rfl⟩

theorem finite_rel (hU : IsNeat U) (h₁ : IsNeat U₁) : Finite (U ⧸ U₁.subgroupOf U) :=
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.compact
  Subgroup.quotient_finite_of_isOpen _ (h₁.isOpen.preimage continuous_subtype_val)

theorem finsum_le (hU : IsNeat U) (h₁ : IsNeat U₁) (le : U₁ ≤ U) (f : FiniteAdelicGeneralLinear₂ K N → A) (c : HasCompactSupport f) (h : ∀ x (u : U), f (x * u) = f x) :
    ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ U₁, f x.out = U₁.relIndex U • ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ U, f x.out := by
  have := @Fintype.ofFinite _ (finite_rel hU h₁)
  rw [finsum_eq_of_bijective (g := fun y => f y.1.out) _ (Subgroup.quotientEquivProdOfLE le).bijective,
    finsum_curry _ (((finite_out hU c).prod Set.finite_univ).subset fun _ n => ⟨n, trivial⟩), smul_finsum' _ (finite_out hU c)]
  · simp [finsum_eq_sum_of_fintype, Subgroup.relIndex, Subgroup.index]
  · refine QuotientGroup.forall_mk.2 fun x => ?_
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U x
    obtain ⟨u₁, e₁⟩ := QuotientGroup.mk_out_eq_mul U₁ x
    exact ((congrArg f e₁).trans (h x ⟨_, le u₁.2⟩)).trans ((congrArg f e).trans (h x u)).symm

open Classical in
variable (L) in
def one (a : FiniteAdelicGeneralLinear₂ K N) : Matrix δ δ R := if h : a ∈ L.U then L.σ ⟨a, h⟩⁻¹ else 0

theorem one_mem (u : L.U) : one L u = L.σ u⁻¹ := dif_pos u.2

theorem isCor_one : IsCor L L (one L) := ⟨.intro L.neat.compact fun _ n => dif_neg n, fun u u' x => by
  by_cases h : x ∈ L.U
  · lift x to L.U using h
    rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, one_mem, one_mem, ← map_mul, ← map_mul]; congr 1; group
  · simp [one, h, mul_mem_cancel_left u.2, mul_mem_cancel_right u'.2]⟩

theorem hecke_one {η} (h : L.IsCo η) : hecke L.U (one L) η = η := funext₂ fun s a =>
  finsum_one (f := fun x => η s (a * x) ᵥ* one L x) (fun u => by simp [one_mem, h.right, ← map_mul]) fun x n => by simp [one, n]

def Sub (L₁ L : Level K N R δ) : Prop := ∀ u₁ : L₁.U, ∃ u : L.U, u₁.1 = u.1 ∧ L₁.σ u₁ = L.σ u

theorem Sub.le (h : Sub L₁ L) : L₁.U ≤ L.U := fun x m => by obtain ⟨u, rfl : x = u, -⟩ := h ⟨x, m⟩; exact u.2

theorem Sub.hecke (h : Sub L₁ L) {c η} (hc : IsCor L' L c) (hη : L.IsCo η) : hecke L₁.U c η = L₁.U.relIndex L.U • hecke L.U c η := funext₂ fun s a =>
  finsum_le L.neat L₁.neat h.le (fun x => η s (a * x) ᵥ* c x) (hc.compact.mono fun x n e => n (by simp [e])) fun x u => by
    rw [← mul_assoc, hη.right, ← hc.eqv 1 u x]; simp

theorem Sub.cap (h : Sub L₁ L) {f κ η} (hf : IsFund f) (hκ : IsKer L' L (top K N) κ) (c : cob κ = 0) (hη : L.IsCo η) (z : cob η = 0) :
    cap (f L₁.U) κ η - L₁.U.relIndex L.U • cap (f L.U) κ η ∈ bd L' := by
  obtain ⟨D, hD⟩ := IsCor.cap_hecke (L := L') (L' := L₁) (L'' := L) (h := one L) (k := κ)
    ⟨isCor_one.compact, fun u₁ => by obtain ⟨u, a, b⟩ := h u₁; rw [a, b]; exact isCor_one.eqv u⟩
    ⟨hκ.deg, hκ.rel, hκ.left, fun v u₁ => by obtain ⟨u, a, b⟩ := h u₁; rw [a, b]; exact hκ.right v u⟩ c hf
  obtain ⟨m, e⟩ := hD η hη
  rw [z, map_zero, add_zero] at e
  refine ⟨_, m, e.symm.trans (congrArg₂ (· - ·) (by rw [hecke_one hη]) (.trans (congrArg (Op.cap _ · η) ?_) congr($(map_nsmul (capBilinearMap₂ (f L.U)) (L₁.U.relIndex L.U) κ) η)))⟩
  funext t a a'
  have i (u : L.U) : one L u.1⁻¹ * κ t a (a' * u) = κ t a a' := by rw [← Subgroup.coe_inv, one_mem]; simpa using hκ.right 1 u t a a'
  have o (x) (n : x ∉ L.U) : one L x⁻¹ * κ t a (a' * x) = 0 := by simp [one, n]
  refine (finsum_le L.neat L₁.neat h.le _ (.intro L.neat.compact o) fun x u => ?_).trans (congrArg (L₁.U.relIndex L.U • ·) (finsum_one i o))
  by_cases n : x ∈ L.U
  · lift x to L.U using n
    rw [← Subgroup.coe_mul, i, i]
  · rw [o x n, o _ ((mul_mem_cancel_right u.2).not.2 n)]

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def stab (f : G → A) : Subgroup G where
  carrier := {u | ∀ x, f (u * x) = f x ∧ f (x * u) = f x}
  one_mem' := by simp
  mul_mem' a b x := ⟨by rw [mul_assoc, (a _).1, (b _).1], by rw [← mul_assoc, (b _).2, (a _).2]⟩
  inv_mem' a x := ⟨by rw [← (a _).1, mul_inv_cancel_left], by rw [← (a _).2, inv_mul_cancel_right]⟩

theorem isOpen_stab {f : G → A} (h : IsCc f) : IsOpen (stab f : Set G) := by
  have key (m : G × G → G) (c : Continuous m) (e : ∀ x, m (1, x) = x) : ∀ᶠ u in 𝓝 1, ∀ x, f x ≠ 0 → f (m (u, x)) = f x := by
    refine (h.compact.eventually_forall_of_forall_eventually (P := fun u x => f (m (u, x)) = f x) fun x _ => ?_).mono fun u k x n => k x (subset_closure n)
    filter_upwards [(h.smooth.comp_continuous c).eventually_eq (1, x), (h.smooth.comp_continuous continuous_snd).eventually_eq ((1 : G), x)] with y a b
    simp_all
  have := (key _ continuous_mul one_mul).and (key _ (continuous_snd.fun_mul continuous_fst) mul_one)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [this, (continuous_inv.tendsto' 1 1 inv_one).eventually this] with u a b x
  have := a.1 x; have := a.2 x; have c := b.1 (u * x); have d := b.2 (x * u)
  simp only [inv_mul_cancel_left, mul_inv_cancel_right] at c d
  clear a b; grind
end

theorem χ_tame (h : X.IsSmoothHeckeCharacter χ χ₀) (sub : S ⊆ tame p K) (y) : toChar χ (part S y) = Q.ι (χ₀ (part S y)) := by
  have (v : P) : X.π v (pr S y.val) = 1 := by rw [X.π_eq, ← ev_apply, ev_adelicProj, if_neg fun m => pl_not_mem_tame X v (sub m), map_one]
  simpa [this] using h.eq (part S y)

theorem smoothPart_comp_inclusion_eq (h : X.IsSmoothHeckeCharacter χ χ₀) (v x) : (sm (χ.comp (X.inc v)) x : ℂ_[p]) = Q.ι (χ₀ (X.inc v x)) := by
  have := h.eq (X.inc v x)
  rw [Fintype.prod_sigma, Fintype.prod_eq_single v fun u n => by
    simp only [X.π_eq, X.inc_eq, ← ev_apply, ev_idele_ne (X.pl.injective.ne n)]; simp] at this
  have e : X.π v (X.inc v x) = x := by rw [X.π_eq, X.inc_eq, ← ev_apply, ev_idele]; exact (X.iso v).apply_symm_apply _
  simp only [e, ← algHom_apply] at this
  exact (Units.mul_inv_eq_iff_eq_mul _).2 this

theorem norm_det {a : FiniteAdelicGeneralLinear₂ K N} (h : ∀ w, cpt w a ∈ RamanujanSelberg.KO w N) (w) : ‖a.det.val w‖ = 1 := by
  obtain ⟨g, e⟩ := h w
  have l (x : w.adicCompletionIntegers K) : ‖x.1‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.2 x.2
  rw [← ev_apply, ev_det, ← e, ← GeneralLinearGroup.val_det_apply, GeneralLinearGroup.map_det]
  generalize GeneralLinearGroup.det g = u
  have : ‖u.1.1‖ * ‖u⁻¹.1.1‖ = 1 := by rw [← norm_mul, ← MulMemClass.coe_mul, u.mul_inv]; simp
  exact (l _).antisymm (this.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (l _)))

variable (p S χ₀ ϰ U₁) in
structure Small : Prop where
  neat : IsNeat U₁
  le : ∀ u ∈ U₁, ∃ h : u ∈ U, ϰ ⟨u, h⟩ = 1 ∧ χ₀ u.det = 1
  prod : ∀ T : Set (RamanujanSelberg.Pl K), ∀ u ∈ U₁, part T u ∈ U₁
  full : ∀ u ∈ U, (∀ T : Set (RamanujanSelberg.Pl K), nebentypusIndicator U ϰ (part T u) = 1) → part (tame p K \ S) u ∈ U₁

theorem Small.neb (h : Small p U₁ ϰ S χ₀) {u} (m : u ∈ U₁) : nebentypusIndicator U ϰ u = 1 := by obtain ⟨m, e, -⟩ := h.le u m; simp [nebentypusIndicator_of_mem₂ m, e]

theorem nebentypusIndicator_part_tame_sdiff_eq_one (std : (X.level 𝒱 hU ϰ).IsStd p S ϰ) {a : FiniteAdelicGeneralLinear₂ K N} (h : ∀ w, cpt w a ∈ RamanujanSelberg.KO w N) (T : Set (RamanujanSelberg.Pl K)) :
    nebentypusIndicator U ϰ (part T (part (tame p K \ S) a)) = 1 := by
  obtain ⟨u : U, e : u.1 = _, k : ϰ u = 1⟩ := std.full (part T a) fun w => by rw [cpt_part]; split_ifs; exacts [h w, Subgroup.one_mem _]
  rw [part_part, Set.inter_comm, ← part_part, ← e, nebentypusIndicator_of_mem₂ u.2]; simp [k]

theorem mem_of_nebentypusIndicator_ne_zero {a} (h : nebentypusIndicator U ϰ a ≠ 0) : a ∈ U := not_imp_comm.1 nebentypusIndicator_of_not_mem h

theorem exists_small {S₀} (std : (X.level 𝒱 hU ϰ).IsStd p S₀ ϰ) (fin : S₀.Finite) (sub : S ⊆ S₀) (h : X.IsSmoothHeckeCharacter χ χ₀) (tw : IsTwist p S (toChar χ))
    (cc : ∀ v, IsCc (Φ v)) : ∃ U₁, Small p U₁ ϰ S χ₀ ∧ ∀ u ∈ U₁, ∀ v, GeneralLinearGroup.map (X.π v) u ∈ stab (Φ v) := by
  let O := ϰ.ker.map U.subtype ⊓ (χ₀.comp GeneralLinearGroup.det).ker ⊓ ⨅ v, (stab (Φ v)).comap (GeneralLinearGroup.map (X.π v))
  have oO : IsOpen (O : Set (FiniteAdelicGeneralLinear₂ K N)) := ((hU.isOpen.isOpenMap_subtype_val _ (std.smooth {1})).inter
    ((h.smooth {1}).preimage GeneralLinearGroup.continuous_det)).inter <| by
      change IsOpen ((⨅ v, _ : Subgroup (FiniteAdelicGeneralLinear₂ K N)) : Set (FiniteAdelicGeneralLinear₂ K N))
      rw [Subgroup.coe_iInf]
      exact isOpen_iInter_of_finite fun v => (isOpen_stab (cc v)).preimage (Continuous.units_map _ (continuous_id.matrix_map (X.cont v)))
  obtain ⟨V, hV⟩ : ∃ V : Subgroup (FiniteAdelicGeneralLinear₂ K N), ∀ u, u ∈ V ↔ ∀ T : Set (RamanujanSelberg.Pl K), part T u ∈ O := ⟨⨅ T : Set (RamanujanSelberg.Pl K), O.comap (part T), by simp⟩
  have le (u) (m : u ∈ V) : u ∈ O := by simpa using (hV u).1 m .univ
  have leU : V ≤ U := fun u m => Subgroup.map_subtype_le _ (le u m).1.1
  have full (u) (m : u ∈ U) (n : ∀ T : Set (RamanujanSelberg.Pl K), nebentypusIndicator U ϰ (part T u) = 1) : part (tame p K \ S) u ∈ V := (hV _).2 fun T => by
    rw [part_part]
    have m' : part (T ∩ (tame p K \ S)) u ∈ U := std.prod _ u m
    refine ⟨⟨⟨⟨_, m'⟩, by simpa using (nebentypusIndicator_of_mem₂ m').symm.trans (n _), rfl⟩, Q.ι.injective ?_⟩, Subgroup.mem_iInf.2 fun v => by simp [map_part, pl_not_mem_tame]⟩
    rw [MonoidHom.comp_apply, Set.inter_comm, ← part_part, det_part, ← χ_tame h Set.diff_subset, map_one]
    exact tw.unr _ (norm_det (std.le _ (std.prod _ u m)))
  have oV : IsOpen (V : Set (FiniteAdelicGeneralLinear₂ K N)) := V.isOpen_of_mem_nhds (g := 1) <| by
    have f : (tame p K \ S₀)ᶜ.Finite := by rw [Set.compl_diff, ← X.range_place]; exact fin.union (Set.finite_range _)
    filter_upwards [hU.isOpen.mem_nhds U.one_mem, f.finite_subsets.eventually_all.2 fun T _ =>
      ((continuous_part T).tendsto' 1 1 (map_one _)).eventually_mem (oO.mem_nhds O.one_mem)] with u m e
    rw [← part_mul_compl (tame p K \ S₀) u]
    refine V.mul_mem ?_ ((hV _).2 fun T => by rw [part_part]; exact e _ Set.inter_subset_right)
    have := full _ (std.prod _ u m) (nebentypusIndicator_part_tame_sdiff_eq_one std (std.le u m))
    rwa [part_part, Set.inter_eq_right.2 (Set.diff_subset_diff_right sub)] at this
  refine ⟨V, ⟨⟨oV, hU.compact.of_isClosed_subset (V.isClosed_of_isOpen oV) leU, fun γ a m => hU.free γ a (leU m)⟩, fun u m => ?_,
    fun T u m => (hV _).2 fun T' => by rw [part_part]; exact (hV u).1 m _, full⟩, fun u m => Subgroup.mem_iInf.1 (le u m).2⟩
  obtain ⟨⟨⟨u, k, rfl⟩, c⟩, -⟩ := le u m
  exact ⟨u.2, k, c⟩

end ArtinSoluble.L.Op.ZetaEigenvalues
