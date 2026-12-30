import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.Par
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc Function Topology
variable {p N M : ℕ} {K R R' H : Type} [Group H] [Field K] [NumberField K] [CommRing R] [CommRing R'] {X : Side p K} {S T Q : Set (Pl K)}
  {B : Blk N M K} {v : Pl K} {b b' : GA K N} {g g' : GA K M} {t u : Fin N → (Af K)ˣ}

theorem exists_iso {V V' : Rep.{0} R H} (f : V →ₗ[R] V') (bij : Bijective f) (h : ∀ g v, f (V.ρ g v) = V'.ρ g (f v)) : ∃ e : V ≅ V', ∀ v, e.hom.hom v = f v :=
  ⟨Rep.mkIso (.mk (.ofBijective f bij) fun g => LinearMap.ext (h g)), fun _ => rfl⟩

def linEquiv {V V' : Rep.{0} R H} (e : V ≅ V') : V ≃ₗ[R] V' :=
  ⟨e.hom.hom.toLinearMap, e.inv.hom, fun x => congr(($e.hom_inv_id).hom x), fun x => congr(($e.inv_hom_id).hom x)⟩

theorem isMod_tensor {V V' : Rep.{0} R (GA K N)} (h : IsMod T V) (h' : IsMod Q V') (le : T ∪ Q ⊆ S) : IsMod S (V ⊗ V') := by
  have := h.free; have := h'.free
  rw [Set.union_subset_iff, ← Set.inter_eq_left, ← Set.inter_eq_left] at le
  refine ⟨fun z => ?_, inferInstanceAs (Module.Free R (TensorProduct R V V')), fun g => congrArg₂ TensorProduct.map ?_ ?_⟩
  · refine TensorProduct.induction_on (motive := fun z => ∀ᶠ g in 𝓝 1, TensorProduct.map (V.ρ g) (V'.ρ g) z = z) z (by simp) (fun x y => ?_) fun x y a b => ?_
    · filter_upwards [h.smooth x, h'.smooth y] with g a b; simp [a, b]
    · filter_upwards [a, b] with g a b; simp [a, b]
  · rw [← h.at_, part_part, le.1, h.at_]
  · rw [← h'.at_, part_part, le.2, h'.at_]

theorem isSm_of_basis_eventually_fixed [TopologicalSpace H] {V : Rep.{0} R H} {ι : Type} (b : Module.Basis ι R V) (h : ∀ i, ∀ᶠ g in 𝓝 1, V.ρ g (b i) = b i) : IsSmoothRep V := fun v =>
  ((b.repr v).support.eventually_all.2 fun i _ => h i).mono fun g e =>
    LinearMap.eqOn_span (g := .id) (Set.forall_mem_image.2 e) (b.mem_span_repr_support v)

theorem conj_nhds (a : GA K N) : Filter.Tendsto (a * · * a⁻¹) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)

theorem isMod_lat : IsMod Q (lat N R Q) := by
  have mem {a : GA K N} : a ∈ sph N Q ↔ ∀ v ∈ Q, evG v a ∈ Loc.maxCompact _ _ := by simp only [sph, Subgroup.mem_iInf]; rfl
  refine ⟨isSm_of_basis_eventually_fixed Finsupp.basisSingleOne (QuotientGroup.forall_mk.2 fun a => ?_), inferInstanceAs (Module.Free R (_ →₀ R)),
    fun g => congrArg (Finsupp.lmapDomain R R) (funext (QuotientGroup.forall_mk.2 fun a => QuotientGroup.eq.2 (mem.2 fun v h => ?_)))⟩
  · filter_upwards [conj_nhds a⁻¹ ((isOpen_cong (p := 1)).mem_nhds (one_mem _))] with g h
    refine Finsupp.mapDomain_single.trans (congrArg (Finsupp.single · 1) (QuotientGroup.eq.2 (mem.2 fun v _ => ?_)).symm)
    have := mem_cong_one.1 (show a⁻¹ * (g * a) ∈ cong 1 K N by simpa [mul_assoc] using h)
    exact Loc.IwahoriGroup₂.mem_maxCompact'.2 fun i j => ⟨Valued.toNormedField.norm_le_one_iff.2 (this.1 i j v), Valued.toNormedField.norm_le_one_iff.2 (this.2 i j v)⟩
  · simp [h, mul_assoc]

variable {𝔅 : Set (GA K N × H × R)} {V : Rep.{0} R H}

theorem isSmoothRep_ind_obj : IsSmoothRep ((ind 𝔅).obj V) := fun f =>
  ((continuous_inv.tendsto' 1 1 inv_one).eventually f.2.2.1).mono fun _ h => Subtype.ext (funext h)

theorem apply_part (off : ∀ b, (part Tᶜ b, 1, 1) ∈ 𝔅) {f} (h : f ∈ indSub 𝔅 V) (a) : f (part T a) = f a := by
  simpa [part_mul_compl] using (h.1 _ (off a) (part T a)).symm

theorem isMod_ind (off : ∀ (f : indSub 𝔅 V) a, f.1 (part T a) = f.1 a) (free : Module.Free R ((ind 𝔅).obj V)) : IsMod T ((ind 𝔅).obj V) :=
  ⟨isSmoothRep_ind_obj, free, fun g => LinearMap.ext fun f => Subtype.ext (funext fun a => show f.1 (_ * a) = f.1 (_ * a) by
    rw [← off, ← off f (g⁻¹ * a)]; simp [part_part])⟩

theorem exists_sum {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt T J) : ∃ C : Set (GA K N), ∀ (R : Type) [CommRing R] (W : Rep.{0} R J), IsSmoothRep W →
    ∃ e : (compactInductionFunctor R T J).obj W ≃ₗ[R] C →₀ W, ∀ f c, e f c = f.1 c := by
  obtain ⟨L, π, op, hπ⟩ : ∃ (L : Subgroup (GA K N)) (π : L →ₜ* J), IsOpen (L : Set (GA K N)) ∧ ∀ a (j : J), part T a = j ↔ ∃ m, π ⟨a, m⟩ = j :=
    ⟨J.comap (part T), ⟨(part T).subgroupComap J, ((continuous_part T).comp continuous_subtype_val).subtype_mk _⟩, h.isOpen,
      fun a j => ⟨fun e => ⟨show part T a ∈ J from e ▸ j.2, Subtype.ext e⟩, fun e => congrArg Subtype.val e.2⟩⟩
  obtain ⟨C, bij, -⟩ := L.exists_isComplement_left 1
  rw [Subgroup.isComplement_subgroup_right_iff_bijective] at bij
  have := QuotientGroup.discreteTopology op
  refine ⟨C, fun R _ W sm => ?_⟩
  have fin (f : (compactInductionFunctor R T J).obj W) : (support fun c : C => f.1 c).Finite := by
    obtain ⟨D, k, z⟩ := f.2.2.2
    exact ((k.image (QuotientGroup.continuous_mk (N := L))).finite_of_discrete.preimage bij.1.injOn).subset fun c =>
      not_imp_comm.1 fun n => z c fun b m d => n ⟨_, d, QuotientGroup.mk_mul_of_mem _ ((hπ ..).1 m.1).1⟩
  let e : (compactInductionFunctor R T J).obj W →ₗ[R] C →₀ W := ⟨⟨fun f => .ofSupportFinite _ (fin f), fun _ _ => Finsupp.ext fun _ => rfl⟩, fun _ _ => Finsupp.ext fun _ => rfl⟩
  refine ⟨.ofBijective e ⟨(injective_iff_map_eq_zero e).2 fun f z => Subtype.ext (funext fun a => ?_), fun x => ?_⟩, fun _ _ => rfl⟩
  · obtain ⟨c, k⟩ := bij.2 a
    have := f.2.1 (a⁻¹ * c, π ⟨_, QuotientGroup.eq.1 k.symm⟩, 1) ⟨(hπ ..).2 ⟨QuotientGroup.eq.1 k.symm, rfl⟩, rfl⟩ a
    simpa [show f.1 c = 0 from congr($z c)] using this.symm
  refine Finsupp.induction_linear (motive := (· ∈ LinearMap.range e)) x (zero_mem _) (fun _ _ => add_mem) fun c w => ?_
  obtain ⟨F, ins, off⟩ : ∃ F : GA K N → W, (∀ l : L, F l = W.ρ (π l) w) ∧ ∀ a ∉ L, F a = 0 :=
    ⟨fun a => if m : a ∈ L then W.ρ (π ⟨a, m⟩) w else 0, fun l => dif_pos l.2, fun _ n => dif_neg n⟩
  have left (l : L) (a) : F (l * a) = W.ρ (π l) (F a) := by
    by_cases m : a ∈ L
    · lift a to L using m; rw [← L.coe_mul, ins, ins]; simp
    · rw [off a m, off _ (by rwa [mul_mem_cancel_left l.2]), map_zero]
  have one : F 1 = w := by simpa using ins 1
  have right : ∀ᶠ x in 𝓝 1, ∀ a, F (a * x) = F a := by
    refine (op.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : L)).ge (Filter.mem_map.2 ?_)
    filter_upwards [((map_continuous π).tendsto' 1 1 (map_one π)).eventually (sm w)] with (l : L) e a
    by_cases m : a ∈ L
    · lift a to L using m; rw [left, ins, e, ins]
    · rw [off a m, off _ (by rwa [L.mul_mem_cancel_right l.2])]
  refine ⟨⟨fun a => F (a⁻¹ * c), ?_, ?_, {c.1}, isCompact_singleton, fun a n => off _ fun m => n (_, π ⟨_, m⟩, 1) ⟨(hπ ..).2 ⟨m, rfl⟩, rfl⟩ (by simp)⟩,
    Finsupp.ext fun d => show F (d.1⁻¹ * c) = _ from ?_⟩
  · rintro ⟨l, j, r⟩ ⟨e, rfl : r = 1⟩ a
    obtain ⟨m, rfl⟩ := (hπ l j).1 e
    simp [← left, mul_assoc]
  · exact (((conj_nhds c.1⁻¹).comp (continuous_inv.tendsto' 1 1 inv_one)).eventually right).mono fun x e a => by simpa [mul_assoc] using e (a⁻¹ * c)
  · rcases eq_or_ne d c with rfl | ne
    · simpa
    · rw [Finsupp.single_eq_of_ne ne]; exact off _ fun m => ne (bij.1 (QuotientGroup.eq.2 m))

end ArtinAllFields.EF.Sh.Par
