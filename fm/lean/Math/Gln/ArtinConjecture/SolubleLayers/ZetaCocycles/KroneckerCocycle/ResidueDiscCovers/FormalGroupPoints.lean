import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.TorsionLevels
noncomputable section
open Filter Topology ArtinSoluble.C.Rec ArtinSoluble.C.Rec.Disc
open scoped Nat
namespace ArtinSoluble.Z.K.ResidueDiscCover
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {ι G V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [T2Space V]

namespace Frame

theorem adic_extend {R : Type} [CommRing R] (I : Ideal R) [c : IsAdicComplete I R] (A : Subring R) (θ : A →+* R)
    (d : ∀ f (n : ℕ), ∃ a ∈ A, f - a ∈ I ^ n) (h : ∀ n : ℕ, ∃ K : ℕ, ∀ a : A, a.1 ∈ I ^ K → θ a ∈ I ^ n) :
    ∃ Θ : R →+* R, (∀ a : A, Θ a = θ a) ∧ ∀ n : ℕ, ∃ K : ℕ, ∀ a ∈ I ^ K, Θ a ∈ I ^ n := by
  let : WithIdeal R := ⟨I⟩
  obtain ⟨_, _⟩ := (IsAdic.isAdicComplete_iff (I := I) rfl).1 c
  have B := I.hasBasis_nhds_zero_adic
  have u : IsUniformInducing A.subtype := ⟨rfl⟩
  have : IsUniformAddGroup A := u.isUniformAddGroup _
  have dr : DenseRange A.subtype := fun f => (mem_closure_iff_nhds_basis (I.hasBasis_nhds_adic f)).2 fun n _ =>
    (d f n).imp fun a h => ⟨⟨⟨a, h.1⟩, rfl⟩, a - f, sub_mem_comm_iff.1 h.2, by simp⟩
  have uc : UniformContinuous θ := uniformContinuous_of_tendsto_zero <| by
    rw [nhds_subtype]
    exact ((B.comap _).tendsto_iff B).2 fun n _ => (h n).imp fun _ h => ⟨trivial, h⟩
  let Θ := IsDenseInducing.extendRingHom u dr uc
  exact ⟨Θ, uniformly_extend_of_ind u dr uc, fun n => ((B.tendsto_iff B).1
    ((uniformContinuous_uniformly_extend u dr uc).continuous.tendsto' 0 0 Θ.map_zero) n trivial).imp fun _ h => h.2⟩

theorem exists_map {D : Disc p ι G} (Θ : D.int →+* D.int) (c : ∀ z (h : z ∈ padicComplexIntegers₄ p), (Θ ⟨_, const_mem h⟩).1 = fun _ => z)
    (h : ∀ n : ℕ, ∃ K : ℕ, ∀ a ∈ D.defIdeal (padicComplexIntegers₄ p) ^ K, Θ a ∈ D.defIdeal (padicComplexIntegers₄ p) ^ n) (x) : ∃ y, ∀ f, (Θ f).1 x = f.1 y := by
  let e (x) : D.int →+* ℂ_[p] := (Pi.evalRingHom _ x).comp D.int.subtype
  have sm (x) {ε} (h : 0 < ε) := Ser.eventually_small (padicComplexIntegers₄ p) D (D.rad_lt x) h
  obtain ⟨y, hy⟩ := D.surj (fun i => ⟨fun a => e x (Θ (D.var _ i a)), by
      rw [show D.var (padicComplexIntegers₄ p) i 0 = 1 from Subtype.ext (funext fun _ => AddChar.map_zero_eq_one _), map_one, map_one],
      fun a b => by rw [Symb.var_add, map_mul, map_mul]⟩) fun i => by
    obtain ⟨n, hn⟩ := (sm x one_pos).exists
    obtain ⟨K, h⟩ := h n
    have : ‖e x (Θ (D.var _ i 1 ^ K))‖ < 1 := hn _ (h _ (Ideal.pow_mem_pow (Ideal.subset_span (.inr ⟨i, rfl⟩)) K)) x le_rfl
    rw [map_pow, map_pow, norm_pow] at this
    exact not_le.1 fun l => this.not_ge (one_le_pow₀ l)
  have P (g) (m : g ∈ D.poly (padicComplexIntegers₄ p)) : ∃ m, e x (Θ ⟨g, m⟩) = g y := by
    refine Ser.poly_ind (P := fun g => ∃ m, e x (Θ ⟨g, m⟩) = g y) (fun r m a => ?_) (fun f g ⟨m, a⟩ ⟨m', b⟩ =>
      ⟨add_mem m m', (((e x).comp Θ).map_add ⟨f, m⟩ ⟨g, m'⟩).trans (congrArg₂ _ a b)⟩) m
    have k : r • D.mon a ∈ D.int := mul_mem (const_mem m) (mon_mem a)
    use k
    rw [show (⟨_, k⟩ : D.int) = ⟨_, const_mem m⟩ * ∏ i, D.var _ i (a i) by ext; simp [var, mon], map_mul, map_mul, map_prod, map_prod]
    exact congrArg₂ _ (congrFun (c r m) x) (by rw [mon, hy]; rfl)
  refine ⟨y, fun f => eq_of_forall_dist_le fun ε ε0 => ?_⟩
  obtain ⟨n, a, b⟩ := ((sm x ε0).and (sm y ε0)).exists
  obtain ⟨K, h⟩ := h n
  obtain ⟨g, m, i⟩ := exists_poly f (n + K)
  have E : (Θ g).1 x = g.1 y := (P _ m).2
  simpa [E, dist_eq_norm] using (Ser.sub_lt' (a _ (h _ (Ideal.pow_le_pow_right (by omega) i)) x le_rfl) (b _ (Ideal.pow_le_pow_right (by omega) i) y le_rfl)).le

variable {S : Frame p ι G V} {𝒰 : Subalgebra ℂ_[p] (G → ℂ_[p])} {ρ ε : ℝ}

theorem Lvl.sys_iff (L : Lvl S 𝒰) : S.D.IsSys L.t ↔
    S.D.defIdeal _ ≤ (Ideal.span (insert (p : S.D.int) (Set.range fun i => ⟨_, L.int _ (L.par i).1⟩))).radical :=
  isSys_iff fun i => ⟨_, L.int _ (L.par i).1⟩

theorem Lvl.le_rad (L : Lvl S 𝒰) (s : S.D.IsSys L.t) {I : Ideal S.D.int} (a : (p : S.D.int) ∈ I.radical)
    (b : ∀ i, ⟨_, L.int _ (L.par i).1⟩ ∈ I.radical) : S.D.defIdeal _ ≤ I.radical :=
  (L.sys_iff.1 s).trans (Ideal.radical_le_radical_iff.2 (Ideal.span_le.2 (Set.insert_subset a (Set.range_subset_iff.2 b))))

theorem Lvl.fibre (L : Lvl S 𝒰) (s : S.D.IsSys L.t) {c : ι → ℂ_[p]} (h : ∀ i, ‖c i‖ < 1) (ε0 : 0 < ε) :
    ∃ I : Submodule S.D.int (G → ℂ_[p]), (∀ i, (L.t i - fun _ => c i) ∈ I) ∧ (∀ f ∈ S.D.int, (∀ x, ‖f x‖ ≤ ε) → f ∈ I) ∧
      ∀ z, (fun _ => z) ∈ I → ‖z‖ ≤ ε := by
  let C (i) : S.D.int := ⟨_, const_mem (h i).le⟩
  let P (i) : S.D.int := ⟨_, L.int _ (L.par i).1⟩ - C i
  have s := (isSys_iff P).2 <| L.le_rad s (Ideal.le_radical (Ideal.subset_span (.inl rfl))) fun i => by
    refine (Submodule.sub_mem_iff_left _ (y := C i) ?_).1 (Ideal.le_radical (Ideal.subset_span (.inr ⟨i, rfl⟩)))
    obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one (Ser.norm_p_pos (p := p)) (h i)
    exact ⟨n, Ideal.mem_of_dvd _ ⟨⟨fun _ => c i ^ n / p, const_mem (by simpa using div_le_one_of_le₀ l.le (norm_nonneg _))⟩,
      Subtype.ext (funext fun _ => (mul_div_cancel₀ _ ReciprocityFractions.p_ne).symm)⟩ (Ideal.subset_span (Set.mem_insert (p : S.D.int) _))⟩
  have pos : 0 < ‖S.D.inv fun i => (P i).1‖ := not_le.1 fun z => by
    obtain ⟨r, -, m⟩ := (s.norm_le_iff (ReciprocityFractions.cmem 1) 0).1 (by rwa [S.D.mul_const, one_smul, norm_zero])
    rw [zero_smul, sub_zero] at m
    obtain ⟨u, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (s.mem_span_int (one_mem _) m)
    refine ((pi_norm_lt_iff one_pos).2 h).not_ge ?_
    rw [← norm_one (α := ℂ_[p]), ← Pi.one_apply (M := fun _ => ℂ_[p]) (0 : G), ← e, Finset.sum_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ =>
      Symb.mul_le (Symb.le_one (u i).2 0) (by simpa [P, C, (L.par i).2] using norm_le_pi_norm c i)
  have z := s.mul_inv
  generalize S.D.inv (fun i => (P i).1) = α at pos z
  refine ⟨Submodule.map (Algebra.linearMap S.D.int _) (Symb.ann S.D α (mul_pos ε0 pos).le), fun i => ⟨P i, Symb.mem_ann.2 ?_, rfl⟩,
    fun f m b => ⟨⟨f, m⟩, Symb.mem_ann.2 (Disc.norm_mul_le (mem_hol m) b _), rfl⟩, fun z ⟨f, m, (e : f.1 = _)⟩ => ?_⟩
  · rw [z, norm_zero]; positivity
  have := Symb.mem_ann.1 m
  rw [e, S.D.mul_const, norm_smul] at this
  exact le_of_mul_le_mul_right this pos

structure Exhaust (L : ℕ → Lvl S 𝒰) : Prop where
  approx : ∀ f ∈ 𝒰, f ∈ S.D.int → ∀ ε > 0, ∀ᶠ N in atTop, ∃ g ∈ (L N).R, ∀ x, ‖f x - g x‖ ≤ ε
  onto : ∀ f ∈ S.D.int, S.D.Approx {g | g ∈ 𝒰 ∧ g ∈ S.D.int} f

theorem def_fg : (S.D.defIdeal (padicComplexIntegers₄ p)).FG := Submodule.fg_span ((Set.finite_range _).insert _)

namespace Exhaust
variable {L : ℕ → Lvl S 𝒰} (E : Exhaust L)
include E

theorem sys : ∀ᶠ N in atTop, S.D.IsSys (L N).t := by
  obtain ⟨ε, ε0, H⟩ := Ser.exists_mem_pow (padicComplexIntegers₄ p) S.D one_half_pos one_half_lt_one 2
  choose f m c using fun i => E.onto _ (T_mem i 1) _ one_half_lt_one ε ε0
  filter_upwards [eventually_all.2 fun i => E.approx _ (m i).1 (m i).2 ε ε0] with N h
  generalize L N = L at h
  refine L.sys_iff.2 (le_trans (Submodule.le_of_le_smul_of_le_jacobson_bot def_fg (IsAdicComplete.le_jacobson_bot (S.D.defIdeal (padicComplexIntegers₄ p))) ?_) Ideal.le_radical)
  refine Ideal.span_le.2 (Set.insert_subset (Ideal.mem_sup_left (Ideal.subset_span (.inl rfl))) (Set.range_subset_iff.2 fun i => ?_))
  obtain ⟨g, m, l⟩ := h i
  obtain ⟨u, m, e⟩ := L.span g m
  rw [smul_eq_mul, ← sq]
  refine Submodule.mem_sup.2 ⟨∑ j, ⟨_, L.int _ (m j)⟩ * ⟨_, L.int _ (L.par j).1⟩,
    sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (.inr ⟨j, rfl⟩)), _, H _ fun x b => ?_, add_sub_cancel _ _⟩
  convert Ser.sub_le' (Ser.add_le' (c i x b) (l x)) (Ser.add_le' (c i 0 (by simp [S.rad_zero])) (l 0)) using 2
  simp [var, ← e, norm_le_zero_iff.1 ((ReciprocityFractions.le_rad 0 i).trans S.rad_zero.le)]; ring

variable (θ : 𝒰 →ₐ[ℂ_[p]] G → ℂ_[p]) (hol : ∀ f, θ f ∈ S.D.hol) (bd : ∀ (f : 𝒰) (r : ℝ), (∀ x, ‖f.1 x‖ ≤ r) → ∀ x, ‖θ f x‖ ≤ r)
  (zero : ∀ f, θ f 0 = f.1 0)
include hol bd zero

theorem cont (l : ρ < 1) (ε0 : 0 < ε) :
    ∃ K : ℕ, ∀ (f : 𝒰) (m : f.1 ∈ S.D.int), ⟨_, m⟩ ∈ S.D.defIdeal (padicComplexIntegers₄ p) ^ K → ∀ x, S.D.rad x ≤ ρ → ‖θ f x‖ ≤ ε := by
  have one (f : 𝒰) (m : f.1 ∈ S.D.int) := bd f 1 (Symb.le_one m)
  let t (N i) : 𝒰 := ⟨_, ((L N).good _ ((L N).par i).1).1⟩
  have ti (N i) : (t N i).1 ∈ S.D.int := (L N).int _ ((L N).par i).1
  choose B B1 hB using fun N i => exists_bound_lt (mem_int.2 ⟨hol _, one _ (ti N i)⟩) (x₀ := 0) (by simp [zero, t, ((L N).par i).2]) l
  obtain ⟨N₀, s₀⟩ := E.sys.exists
  have T {b : ℝ} (h : b < 1) : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ_[p], ‖z‖ ≤ b → ‖z ^ n‖ ≤ ε :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_right b 0) (max_lt h one_pos)).eventually_le_const ε0).mono fun n h z l =>
      (norm_pow z n).trans_le ((pow_le_pow_left₀ (norm_nonneg _) (le_max_of_le_left l) n).trans h)
  obtain ⟨n, np, nt⟩ := ((T (ReciprocityFractions.p_lt (p := p))).and (eventually_all.2 fun i => T (B1 N₀ i))).exists
  obtain ⟨K, hK⟩ := Ideal.exists_pow_le_of_le_radical_of_fg ((L N₀).le_rad s₀
    (I := .span (insert ((p : S.D.int) ^ n) (Set.range fun i => ⟨_, ti N₀ i⟩ ^ n))) ⟨n, Ideal.subset_span (.inl rfl)⟩
    fun i => ⟨n, Ideal.subset_span (.inr ⟨i, rfl⟩)⟩) def_fg
  refine ⟨K, fun f m k x hx => ?_⟩
  obtain ⟨N, s, af, at'⟩ := (E.sys.and ((E.approx _ f.2 m ε ε0).and (eventually_all.2 fun i => E.approx _ (t N₀ i).2 (ti N₀ i) ε ε0))).exists
  have lt (i : ι) := (hB N i x hx).trans_lt (B1 N i)
  obtain ⟨I, I1, I2, I3⟩ := (L N).fibre s lt ε0
  have A (n : ℕ) : ∀ (g : 𝒰) (z : ℂ_[p]), g.1 ∈ (L N).R → ‖z‖ ≤ 1 → ‖fun i => θ (t N i) x‖ ^ n * ‖z‖ ≤ ε → (fun y => (g.1 y - θ g x) * z) ∈ I := by
    induction n with
    | zero =>
      intro g z m z1 l
      have := sub_mem ((L N).int _ m) (const_mem (one g ((L N).int _ m) x))
      exact I2 _ (mul_mem this (const_mem z1)) fun y => Symb.mul_le (Symb.le_one this y) (by simpa using l)
    | succ n ih =>
      intro g z mg z1 l
      obtain ⟨u, m, e⟩ := (L N).span _ mg
      lift u to ι → 𝒰 using fun i => ((L N).good _ (m i)).1
      obtain ⟨c, rfl⟩ : ∃ c, g = algebraMap ℂ_[p] _ c + ∑ i, u i * t N i := ⟨g.1 0, by ext; simp [t, ← e]⟩
      convert sum_mem fun i (_ : i ∈ Finset.univ) => add_mem (I.smul_mem ⟨_, mul_mem ((L N).int _ (m i)) (const_mem z1)⟩ (I1 i))
        (ih _ (θ (t N i) x * z) (m i) (Symb.mul_le (lt i).le z1) (le_trans (by
          rw [pow_succ, mul_assoc, norm_mul]; gcongr; exact norm_le_pi_norm (fun i => θ (t N i) x) i) l)) using 1
      ext y
      rw [map_add, θ.commutes]
      simp [Subring.smul_def]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by simp only [t]; ring
  have C (f : 𝒰) (i : f.1 ∈ S.D.int) : (∃ g ∈ (L N).R, ∀ x, ‖f.1 x - g x‖ ≤ ε) → (f.1 - fun _ => θ f x) ∈ I := by
    rintro ⟨g, m, l⟩
    lift g to 𝒰 using ((L N).good _ m).1
    obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one ε0 ((pi_norm_lt_iff one_pos).2 lt)
    have := sub_mem i ((L N).int _ m)
    convert add_mem (A n g 1 m (by simp) (by simpa using h.le)) (sub_mem (I2 _ this l)
      (I2 _ (const_mem (one (f - g) this x)) fun _ => bd (f - g) ε l x)) using 1
    ext; simp; ring
  let J : Ideal S.D.int := I.comap (Algebra.linearMap S.D.int _)
  have : f.1 ∈ I := (Ideal.span_le (I := J)).2 (Set.insert_subset (I2 _ ((p : S.D.int) ^ n).2 fun _ => np _ le_rfl) (Set.range_subset_iff.2 fun i =>
    let c : S.D.int := ⟨_, const_mem (one _ (ti N₀ i) x)⟩
    (Submodule.sub_mem_iff_left J (y := c ^ n) (I2 _ (c ^ n).2 fun _ => nt i _ (hB _ i x hx))).1
      (J.mem_of_dvd (sub_dvd_pow_sub_pow _ _ _) (C _ (ti N₀ i) (at' i))))) (hK k)
  exact I3 _ ((I.sub_mem_iff_right this).1 (C f m af))

theorem exists_mor : ∃ ψ, S.D.IsMor S.D ⊤ ψ ∧ ∀ f : 𝒰, f.1 ∈ S.D.int → ∀ x, θ f x = f.1 (ψ x) := by
  let A := 𝒰.toSubring.comap S.D.int.subtype
  let j : A →+* 𝒰 := (S.D.int.subtype.comp A.subtype).codRestrict 𝒰 (·.2)
  choose ε ε0 H using Ser.exists_mem_pow (padicComplexIntegers₄ p) S.D one_half_pos one_half_lt_one
  obtain ⟨Θ, e, c⟩ := adic_extend (S.D.defIdeal (padicComplexIntegers₄ p)) A ((θ.toRingHom.comp j).codRestrict S.D.int fun f =>
      mem_int.2 ⟨hol _, bd (j f) 1 (Symb.le_one f.1.2)⟩)
    (fun f n => let ⟨g, m, l⟩ := E.onto _ f.2 _ one_half_lt_one _ (ε0 n); ⟨⟨g, m.2⟩, m.1, H n _ l⟩)
    fun n => (E.cont θ hol bd zero one_half_lt_one (ε0 n)).imp fun K h a m => H n _ (h (j a) a.1.2 m)
  have e (f : 𝒰) (m : f.1 ∈ S.D.int) : (Θ ⟨_, m⟩).1 = θ f := congrArg Subtype.val (e ⟨⟨_, m⟩, f.2⟩)
  choose ψ h using exists_map Θ (fun z h => (e (algebraMap _ _ z) (const_mem h)).trans (θ.commutes z)) c
  refine ⟨ψ, fun i a => ?_, fun f m x => by rw [← e f m, h]⟩
  have := mem_hol (Θ (S.D.var _ i a)).2
  rwa [funext fun x => h x (S.D.var _ i a)] at this

end Exhaust
end Frame
end ArtinSoluble.Z.K.ResidueDiscCover
