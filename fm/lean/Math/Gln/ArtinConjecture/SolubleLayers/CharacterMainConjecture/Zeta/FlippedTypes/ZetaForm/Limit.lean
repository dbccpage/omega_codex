import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.PointsOnArcs
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.Join
open Z Mix Filter Topology Ultra Iwasawa IsUltrametricDist
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {T : Set (Place p)}

theorem mem_fixed (fixed : IsFixedField K.toSubgroup) (x : 𝔾 p) : toAbsoluteGalois p x ∈ fixedGrp K ↔ x ∈ K := by
  have := K.toSubgroup.mul_mem_cancel_right (fixed (x⁻¹ * ofAbsGaloisRat p (toAbsoluteGalois p x)) (by simp)) (y := x)
  rwa [mul_inv_cancel_left] at this

theorem isOpen_fixed (fixed : IsFixedField K.toSubgroup) : IsOpen (fixedGrp K : Set GQ) := by
  rw [← ((map_continuous (toAbsoluteGalois p)).isClosedMap.isQuotientMap (map_continuous _) (toAbsGaloisRat_surjective (p := p))).isOpen_preimage,
    show toAbsoluteGalois p ⁻¹' fixedGrp K = K from Set.ext (mem_fixed fixed)]
  exact K.isOpen

theorem fieldSeq (fixed : IsFixedField K.toSubgroup) : IsFieldSeq K.toSubgroup fun _ => fixedGrp K := fun s =>
  (mem_fixed fixed _).symm.trans (toGQ_ofSeq_mem_iff_eventually ⟨_, isOpen_fixed fixed⟩ s)

theorem ev_isLev (fixed : IsFixedField K.toSubgroup) (hT : IsLevel K T) {S} (h : IsSetSeq T S) : ∀ᶠ m in NatHyperfilter, IsLev p (fixedGrp K) (S m) := by
  filter_upwards [h.isFinPl (fieldSeq fixed) hT.toIsPrimeSet, los_eventually_forall (Q := fun _ (v : QPlace) => v.char = p) (P := fun m v => v ∈ S m)
    fun v e => (h v).1 (hT.pPlaces_subset ((Place.char_ofSeq _).trans (Filter.Germ.coe_eq.2 e)))] with m a b using ⟨a, b⟩

def small {A : Type} [CommRing A] (f : A →+* 𝕌 p) (le : ∀ x, ‖f x‖ ≤ 1) {r : ℝ} (h : 0 < r) : Ideal A where
  carrier := {x | ‖f x‖ < r}
  zero_mem' := by simpa
  add_mem' a b := by rw [Set.mem_setOf, map_add]; exact (norm_add_le_max _ _).trans_lt (max_lt a b)
  smul_mem' c x a := by rw [Set.mem_setOf, smul_eq_mul, map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (le c)).trans_lt a

section
variable {G : ℕ → Subgroup GQ} {S : ℕ → Set QPlace} {μ : ℕ → (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}

theorem isFn₂ {G S} {f g : GQ → ℂ_[p]} (a : IsFn G S f) (b : IsFn G S g) {F : ℂ_[p] × ℂ_[p] → ℂ_[p]} (c : Continuous F) : IsFn G S fun x => F (f x, g x) :=
  ⟨c.comp_continuousOn (a.cont.prodMk b.cont), fun _ x _ y _ z => by rw [a.comm _ x _ y _ z, b.comm _ x _ y _ z],
    fun _ x _ y _ z w => by rw [a.unr _ x _ y _ z w, b.unr _ x _ y _ z w]⟩

theorem isFn_char {G S} {f : GQ → ℂ_[p]} (a : Z.IsChar G S f) : IsFn G S f :=
  ⟨a.cont, fun _ x _ y _ z => by rw [a.mul _ x _ (mul_mem y z), a.mul _ x _ (mul_mem z y), a.mul _ y _ z, a.mul _ z _ y]; ring,
    fun _ x _ y _ z w => by rw [a.mul _ y _ z, a.unr _ x _ z w, mul_one]⟩

variable (K G S μ) in
def graph : Submodule (𝕌 p) ((K.toSubgroup → 𝕌 p) × 𝕌 p) where
  carrier := {x | ∃ f, IsFnSeq x.1 f ∧ (∀ᶠ m in NatHyperfilter, IsFn (G m) (S m) (f m)) ∧ HasLim (fun m => μ m (f m)) x.2}
  zero_mem' := ⟨0, fun _ _ => .zero, .of_forall fun _ => ⟨continuousOn_const, by simp, by simp⟩, by simpa using .zero⟩
  add_mem' := fun ⟨f, a, b, c⟩ ⟨f', a', b', c'⟩ =>
    ⟨f + f', fun s h => (a s h).add (a' s h), (b.and b').mono fun _ h => isFn₂ h.1 h.2 continuous_add, by simpa using c.add c'⟩
  smul_mem' := fun r _ ⟨f, a, b, c⟩ => let ⟨u, hu⟩ := exists_seq r
    ⟨fun m => u m • f m, fun s h => hu.mul (a s h), b.mono fun m h => isFn₂ h h (F := fun x => u m * x.1) (by fun_prop), by simpa using hu.mul c⟩

theorem ev_le (hG : IsFieldSeq K.toSubgroup G) {φ : K.toSubgroup → 𝕌 p} {f} (h : IsFnSeq φ f) {r : ℝ} (lt : ∀ g, ‖φ g‖ < r) :
    ∀ᶠ m in NatHyperfilter, ∀ x ∈ G m, ‖f m x‖ ≤ r := los_eventually_forall fun s hs => ((h s ((hG s).2 hs)).eventually_lt (lt _)).mono fun _ => le_of_lt

variable {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W]

open Classical in
theorem exists_limit [IsFiniteZpModule p (Cl K.toSubgroup T)] (hG : IsFieldSeq K.toSubgroup G) (hT : IsLevel K T) (hS : IsSetSeq T S) {R : Subring ℂ_[p]}
    (hW : ∀ c : ℕ → R, ∃ b, HasLim (fun m => (c m : ℂ_[p])) (algebraMap W (𝕌 p) b))
    (hμ : ∀ᶠ m in NatHyperfilter, ∀ f, IsFn (G m) (S m) f → (∀ r : ℝ, (∀ x ∈ G m, ‖f x‖ ≤ r) → ‖μ m f‖ ≤ r) ∧ ((∀ x ∈ G m, f x ∈ R) → μ m f ∈ R)) :
    ∃ θ, ∀ (χ : Twist K) f, IsPt T χ → IsFnSeq (fun g => Mix.emb (χ g : Qp p)) f → (∀ᶠ m in NatHyperfilter, IsFn (G m) (S m) (f m)) →
      HasLim (fun m => μ m (f m)) (ev T W χ θ) := by
  have bd : ∀ {x}, x ∈ graph K G S μ → ∀ r : ℝ, (∀ g, ‖x.1 g‖ < r) → ‖x.2‖ ≤ r := fun ⟨f, a, b, c⟩ r h =>
    c.norm_le (by filter_upwards [hμ, b, ev_le hG a h] with m x y z using (x _ y).1 r z)
  have ex : ∀ (U : OpenSubgroup (Cl K.toSubgroup T)) (c : _ ⧸ U.toSubgroup), ∃ a,
      (fun g => if QuotientGroup.mk (toCl _ T g) = c then 1 else 0, algebraMap W (𝕌 p) a) ∈ graph K G S μ := fun U c => by
    have l : ∀ F : _ ⧸ U.toSubgroup → 𝕌 p, IsLimFn T fun g : K.toSubgroup => F (QuotientGroup.mk (toCl _ T g)) := fun F =>
      have := QuotientGroup.discreteTopology U.isOpen
      ⟨⟨fun g a b => by simp only [map_mul, mul_comm], fun w hw g i hi => by rw [map_mul, toCl_inertia hw hi, mul_one]⟩,
        continuous_of_discreteTopology.comp (QuotientGroup.continuous_mk.comp (map_continuous (toCl _ T)))⟩
    obtain ⟨f, a, b, v⟩ := (l fun x => if x = c then 1 else 0).exists_seq' hG hS (fun g _ => if QuotientGroup.mk (toCl _ T g) = c then 1 else 0)
      fun g => by split_ifs; exacts [.one, .zero]
    obtain ⟨x, hx⟩ := hW fun m => if h : μ m (f m) ∈ R then ⟨_, h⟩ else 0
    refine ⟨x, f, a, b, hx.congr ((hμ.and b).mono fun m h => ?_)⟩
    rw [dif_pos ((h.1 _ h.2).2 fun x _ => by obtain ⟨g, e⟩ := v m x; rw [e]; split_ifs <;> simp)]
  choose a ha using ex
  have := fun U : OpenSubgroup (Cl K.toSubgroup T) => Fintype.ofFinite (_ ⧸ U.toSubgroup)
  have sum : ∀ (U : OpenSubgroup (Cl K.toSubgroup T)) (F : _ ⧸ U.toSubgroup → 𝕌 p),
      (fun g => F (QuotientGroup.mk (toCl _ T g)), ∑ c, F c * algebraMap W _ (a U c)) ∈ graph K G S μ := fun U F => by
    convert Submodule.sum_mem _ (t := .univ) fun c _ => Submodule.smul_mem _ (F c) (ha U c) using 1
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  obtain ⟨θ, hθ⟩ : ∃ θ : Iwasawa W (Cl K.toSubgroup T), ∀ U, proj U θ = ∑ c, MonoidAlgebra.single c (a U c) := by
    refine ⟨Iwasawa.mk (fun U => ∑ c, MonoidAlgebra.single c (a U c)) fun U V le => ?_, by simp⟩
    let t := QuotientGroup.map U.toSubgroup V.toSubgroup (.id _) le
    have e : ∀ c r, transition W le (MonoidAlgebra.single c r) = MonoidAlgebra.single (t c) r := by rintro ⟨g⟩ r; exact transition_single W le g r
    ext d
    suffices ∑ c, (if t c = d then 1 else 0) * a U c = a V d by simpa [e, Finsupp.single_apply] using this
    refine FaithfulSMul.algebraMap_injective W (𝕌 p) (eq_of_forall_dist_le fun r r0 => ?_)
    simp only [dist_eq_norm, map_sum, map_mul, apply_ite (algebraMap W (𝕌 p)), map_one, map_zero]
    exact bd (sub_mem (sum U fun c => if t c = d then 1 else 0) (ha V d)) r fun g => by
      simpa [show ∀ g, t (QuotientGroup.mk g) = QuotientGroup.mk g from fun _ => rfl] using r0
  refine ⟨θ, fun χ f hχ h1 h2 => ?_⟩
  obtain ⟨e1, e2, -⟩ := PointsOnArcs.spec W hχ hT
  obtain ⟨ψ, hψ⟩ := PointsOnArcs.descend hχ
  generalize ev T W χ = E at e1 e2
  replace e1 : ∀ g, E (of W (toCl _ T g)) = Mix.emb (χ g : Qp p) := e1
  simp only [← e1] at h1
  obtain ⟨y, hy⟩ := exists_hasLim (a := fun m => μ m (f m)) (C := 2)
    (by filter_upwards [hμ, h2, ev_le hG h1 fun _ => (e2 _).trans_lt one_lt_two] with m x y z using (x _ y).1 _ z)
  suffices y = E θ from this ▸ hy
  refine eq_of_forall_dist_le fun r r0 => ?_
  obtain ⟨⟨U, _⟩, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {x | ‖(ψ x : Qp p) - 1‖ < r})
    (isOpen_lt (by fun_prop) continuous_const) (by simpa using r0)
  have sm : RingHom.ker (proj (A := W) U) ≤ small E.toRingHom e2 r0 := by
    rw [ker_proj (p := p), augIdeal, Ideal.span_le]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨g, rfl⟩ := toCl_surjective _ _ u
    change ‖E _‖ < r
    rw [map_sub, map_one, e1, PointsOnArcs.emb_sub, ← hψ]; exact hU hu
  have cl : ∀ x y, proj U x = proj U y → ‖E x - E y‖ < r := fun x y h => by rw [← map_sub]; exact sm (by simp [h])
  refine (IsUltrametricDist.dist_triangle_max _ (E (∑ c, of W c.out * algebraMap W _ (a U c))) _).trans (max_le ?_ ?_) <;> rw [dist_eq_norm]
  · simp only [map_sum, map_mul, E.commutes]
    exact bd (sub_mem (show (_, y) ∈ graph K G S μ from ⟨f, h1, h2, hy⟩) (sum U fun c => E (of W c.out))) r fun g => cl _ _ (by simp)
  · exact (cl _ _ (by simp [hθ])).le
end

theorem hasLim_pair {ι : Type} [Fintype ι] {n : ι → ℕ} (α : ∀ i, Rec.M p (Fin (n i))) {μ : ℕ → (∀ i, Rec.Pole p (Fin (n i))) → ℂ_[p]} {ν : _ → 𝕌 p}
    (b : ∀ᶠ m in NatHyperfilter, ∀ a, ‖μ m a‖ ≤ 2) (h : ∀ a, HasLim (μ · a) (ν a)) : HasLim (fun m => Flip.pair (μ m) α) (Flip.pair (R := 𝕌 p) ν α) := by
  classical
  have t : Tendsto (fun a : ∀ i, Rec.Pole p (Fin (n i)) => ∏ i, α i (a i)) cofinite (𝓝 0) := by
    rw [← coprodᵢ_cofinite]
    refine tendsto_iSup.2 fun i => ?_
    simp only [Fintype.prod_eq_mul_prod_compl i]
    refine (((zero_at_infty (α i)).mono_left (cocompact_eq_cofinite _).ge).comp tendsto_comap).zero_mul_isBoundedUnder_le
      (isBoundedUnder_of ⟨∏ j ∈ {i}ᶜ, ‖α j‖, fun a => (norm_prod _ _).trans_le ?_⟩)
    gcongr with j; exact (α j).toBCF.norm_coe_le_norm _
  refine .of_approx fun e e0 => ?_
  have fin := eventually_cofinite.1 (Metric.tendsto_nhds.1 t _ (half_pos e0))
  have key : ∀ {R : Type} [NormedField R] [NormedAlgebra ℂ_[p] R] [CompleteSpace R] [IsUltrametricDist R] (ν : _ → R), (∀ a, ‖ν a‖ ≤ 2) →
      ‖Flip.pair ν α - ∑ a ∈ fin.toFinset, (∏ i, α i (a i)) • ν a‖ ≤ e := fun ν b => by
    rw [Flip.pair, ← (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (t.zero_smul_isBoundedUnder_le (g := ν) (isBoundedUnder_of ⟨2, b⟩))).sum_add_tsum_compl (s := fin.toFinset), add_sub_cancel_left]
    refine norm_tsum_le_of_forall_le_of_nonneg e0.le fun a => ?_
    have : ‖∏ i, α i (a.1 i)‖ < e / 2 := by simpa using a.2
    rw [norm_smul]; nlinarith [b a, norm_nonneg (ν a)]
  exact ⟨_, _, .sum fin.toFinset fun a _ => (HasLim.const (∏ i, α i (a i))).mul (h a),
    key ν fun a => (h a).norm_le (b.mono fun _ h => h a), b.mono fun m => key (μ m)⟩

theorem ev_loc {χ : Twist K} {k S χ'} (h : IsAlgSeq B T χ k S χ') (g : GQ) :
    ∀ᶠ m in NatHyperfilter, ∀ s : B.locSub g K, χ' m (B.loc g s) = ((χ ⟨B.dec g s, s.2⟩ : Qp p) : ℂ_[p]) := by
  let c := fun s : B.locSub g K => ((χ ⟨B.dec g s, s.2⟩ : Qp p) : ℂ_[p])
  have cc : Continuous c := (UniformSpace.Completion.continuous_coe _).comp (Units.continuous_val.comp
    ((map_continuous χ).comp (((map_continuous (B.dec g)).comp continuous_subtype_val).subtype_mk _)))
  have c0 : ∀ s, c s ≠ 0 := fun s => (map_ne_zero (algebraMap (Qp p) ℂ_[p])).2 (Units.ne_zero _)
  have : CompactSpace (B.locSub g K) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (B.isOpen_locSub g K)).isCompact
  have key : ∀ (s : ℕ → B.locSub g K) x, Tendsto s NatHyperfilter (𝓝 x) → Tendsto (fun m => χ' m (B.loc g (s m))) NatHyperfilter (𝓝 (c x)) := fun s x t => by
    have e : ofSeq p (fun m => B.loc g (s m)) = B.dec g x :=
      (Place.ofAbsGaloisRat_toGQ_of_mem_decomposition (v := B.inducedPlace g) (Z.ofSeq_mem_D (.of_forall fun m => (B.mem_D_inducedPlace g).2 ⟨s m, rfl⟩))).symm.trans
        (congrArg (ofAbsGaloisRat p) (tendsto_nhds_unique (by rw [toAbsGaloisRat_ofSeq]; exact ((hyperfilter ℕ).map fun m => B.loc g (s m)).le_nhds_lim) ((((map_continuous (B.locHom g)).comp continuous_subtype_val).tendsto x).comp t)))
    have := h.lim (fun m => B.loc g (s m)) (e ▸ x.2)
    simp only [e] at this
    exact hasLim_const_iff.1 this
  obtain ⟨n, n0, χ₀, e⟩ := h.const
  have e0 : ∀ x, c x ^ n = χ₀ (B.loc g x) := fun x =>
    tendsto_nhds_unique_of_eventuallyEq ((key _ x tendsto_const_nhds).pow n) tendsto_const_nhds (e.mono fun _ h => h _ x.2)
  refine los fun s => ?_
  obtain ⟨x, t⟩ : ∃ x, Tendsto s NatHyperfilter (𝓝 x) := ⟨_, ((hyperfilter ℕ).map s).le_nhds_lim⟩
  have l := (key s x t).div ((cc.tendsto x).comp t) (c0 x)
  rw [div_self (c0 x)] at l
  filter_upwards [e, (tendsto_finsetSum (Finset.range n) fun i _ => l.pow i).eventually_ne (b₂ := 0) (by simpa using n0.ne')] with m a b
  refine (div_eq_one_iff_eq (c0 (s m))).1 (sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum_mul _ n).trans ?_)).resolve_left b))
  rw [Pi.div_apply, Function.comp_apply, div_pow, a (B.loc g (s m)) (s m).2, ← e0, div_self (pow_ne_zero _ (c0 _)), sub_self]

end ArtinSoluble.C.Zeta.Flip.Join
