import Gln.GaussianModel.AllRanks.Heights.FarHeight.BoundedModel
import Gln.GaussianModel.AllRanks.Line.GenericFarLine
import Gln.GaussianModel.AllRanks.Line.RankTransfer
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps
noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far Scalar NumberField Function

namespace Theta
variable {k : Lin} [Tensor k] [Complete k] [IsRich k] {G : HaarGroup} {P P' : Type} [MulAction G P] [Points G P] [MulAction G P'] [Points G P']
  {C : Maass.Curve k G P} {C' : Maass.Curve k G P'} {T U : Frame k G P}

theorem exists_frame_preimage (T : Frame k G P) (a : Auto k) : ∃ U, T.IsCopy U ∧ U.unit = T.unit ∧ ∀ E, U.K E = a.1.preimage (T.K E) := by
  obtain ⟨S, s, o⟩ := Site.exists_large (eventually_on a.1.graph)
  have e (X) : a.1.preimage X = a⁻¹.1.image X := by rw [Lin.Map.image, Auto.graph_inv, Lin.Sub.relImage_relSymm, Lin.Map.preimage]
  have r (X) := a⁻¹.1.rk_image_eq X (Auto.bijective _).1
  refine ⟨⟨fun E => a.1.preimage (T.K E), T.width, T.unit, S ∪ T.sites, T.unit_pos, s.union T.countable,
    fun E => (On _).relPreimage (On.inl o) (On.inr (T.on_K E)), fun E => by rw [e, r, T.rk_K], fun _ _ => by rw [T.K_sup, Lin.Map.preimage_inf]⟩,
    .of_iso (Q := ⊤) (Θ := a.1.graph.relSymm ⊓ (T.K 0).comap .fst) rfl (Class.top _) ⟨?_, ?_, ?_, ?_⟩ fun E => ?_, rfl, fun _ => rfl⟩ <;> ext x
  all_goals first | rw [Lin.Sub.mem_map_fst] | rw [Lin.Sub.mem_map_snd] | rw [mem_comap_inl] | rw [mem_comap_inr] | skip
  all_goals simp +contextual [(Auto.bijective a).2 x, map_eq_zero_iff _ (Auto.bijective a).1, eq_comm (a := (0 : Unit → k.M)) (b := x)]
  exact (T.K_le E ·)

theorem exists_sub_isCopy (m : T ∈ C.frames) (m' : U ∈ C.frames) (l : T.width ≤ U.width) : ∃ E, (U.sub E).IsCopy T :=
  have ⟨ψ, e⟩ := exists_profile_mass G (sub_nonneg.2 l)
  have ⟨x⟩ := Points.nonempty G (P := P)
  ⟨ψ.about x, C.isCopy (C.sub_mem m' _) m (by simp [e])⟩

theorem isAffine_of_full [AddCommGroup P] [Translates G P] (f : C.IsFull) (h : ∀ w, ∃ U ∈ C.frames, w ≤ U.width ∧ ∀ b, U.plus b ∈ C.frames) :
    C.IsAffine := ⟨fun {T} m b =>
  have ⟨_, n, l, h⟩ := h T.width
  have ⟨E, c⟩ := exists_sub_isCopy m n l
  f _ (C.sub_mem (h b) (E.plus (-b))) _ (c.relabel (·.plus b) (by simp) (by simpa using c.width) (by simp) fun _ => rfl)⟩

theorem exists_ext_of_full (f : C'.IsFull) (i : P →[G] P') (j : Injective i)
    (h : ∀ w, ∃ U ∈ C.frames, w ≤ U.width ∧ ∃ U' ∈ C'.frames, U'.width = U.width ∧ ∀ E, U'.K (E.push i j) = U.K E) :
    ∃ e : C.Ext C', e.emb = .id k ∧ e.pt = i := by
  have (T) (m : T ∈ C.frames) : ∃ T' ∈ C'.frames, T'.restrict i j = T := by
    obtain ⟨U, n, l, U', n', w, e⟩ := h T.width
    obtain ⟨E, c⟩ := exists_sub_isCopy m n l
    obtain ⟨T', ⟨V, a, b⟩, r⟩ := C'.exists_extend i j (C'.sub_mem n' (E.push i j)) (U := T)
      (c.relabel id rfl (by simpa [w] using c.width) (by simp [← e]) fun _ => rfl)
    exact ⟨T', f _ a _ b, r⟩
  have : Nonempty (Frame k G P') := (C'.unbounded 0).nonempty
  choose! F m e using ‹∀ T ∈ C.frames, _›
  exact ⟨⟨.id k, i, j, F, m _, e _⟩, rfl, rfl⟩

def length (m : ℕ →₀ ℤ) : ℝ := ∑ j ∈ m.support, |(m j : ℝ)|

theorem length_nonneg (m) : 0 ≤ length m := by unfold length; positivity
@[simp] theorem length_neg (m) : length (-m) = length m := by simp [length]

theorem length_add_le (m m') : length (m + m') ≤ length m + length m' := by
  have e (a : ℕ →₀ ℤ) (l : a.support ⊆ m.support ∪ m'.support) : length a = _ := Finset.sum_subset l (by simp +contextual)
  rw [e m (by simp), e m' (by simp), e _ Finsupp.support_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by simpa using abs_add_le ..

variable {n : ℕ} [HasField n]

abbrev Pts (n : ℕ) := (Fin n → 𝔸) × Offsets (ℕ →₀ ℤ)

@[simp] theorem integral_posPart_prof_eq_mass [NeZero n] (E : Divisor (FarGroup n) (Fin n → 𝔸)) : ∫ x, max (E.divisorProfile x) 0 = E.mass := by simp [mass_shift]

end Theta

namespace FarHeight
open Theta
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] (H : FarHeight W n)

def offsetOf : (ℕ →₀ ℤ) →ₗ[ℤ] ∀ k, H.K k := Finsupp.linearCombination ℤ H.offset

theorem offsetOf_apply (m k) : H.offsetOf m k = ∑ j ∈ m.support, m j • H.offset j k := by
  simp [offsetOf, Finsupp.linearCombination_apply, Finsupp.sum]

theorem isOffset_offsetOf (m) : H.IsOffset (H.offsetOf m) (2 + length m) := by
  have p := length_nonneg m
  refine ⟨by linarith, ((eventually_all_finset m.support).2 fun j _ => H.offset_mem j).mono fun k h => ?_⟩
  rw [offsetOf_apply]
  refine ⟨sum_mem fun j i => zsmul_mem (h j i).1 _, ?_⟩
  grw [house_sum_le_sum_house, add_comm, add_mul, Real.exp_add, ← Real.add_one_le_exp (length m * _), ← le_add_of_nonneg_right zero_le_one,
    ← le_mul_of_one_le_right p (H.one_le_excess k), length, Finset.sum_mul]
  exact Finset.sum_le_sum fun j i => by grw [zsmul_eq_mul, house_mul_le, house_intCast, Int.cast_abs, (h j i).2]

theorem eventually_indep (K) (c : IsCompact K) (β : ℕ →₀ ℚ) : ∀ᶠ k in H.𝒰, ∀ t, address (H.pt k).g t ∈ K →
    (H.pt k).site t + Finsupp.linearCombination ℚ (fun j => H.e k (H.offset j k)) β = 0 → t = 0 ∧ β = 0 := by
  obtain rfl | ne := eq_or_ne β 0
  · exact (H.tendsto.eventually (eventually_injOn W (c.insert 0))).mono fun k h t m e =>
      ⟨h (.inr m) (.inl (map_zero _)) (by simpa [site_eq] using e), rfl⟩
  obtain ⟨J, l⟩ := β.support.exists_nat_subset_range
  obtain ⟨⟨N, z⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun j : Fin J => β j
  choose m e using h
  replace z := nonZeroDivisors.ne_zero z
  simp only [algebraMap_int_eq, eq_intCast] at e
  obtain ⟨j, i⟩ := Finsupp.support_nonempty_iff.2 ne
  refine (H.offset_indep (m := m) (fun h => ?_) (c.image (continuous_zsmul (-N)))).mono fun k h t a s => (h (-N • t) ?_ ((H.e k).injective ?_)).elim
  · exact Finsupp.mem_support_iff.1 i (by simpa [h, z] using e ⟨j, by simpa using l i⟩)
  · exact ⟨_, a, by rw [map_zsmul, address_eq]⟩
  rw [Finsupp.linearCombination_apply_of_mem_supported _ ((Finsupp.mem_supported ℚ β).2 (Finset.coe_subset.2 l)), Finset.sum_range] at s
  rw [map_zsmul, map_zsmul, ← site_eq, eq_neg_of_add_eq_zero_left s, neg_smul_neg, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, ← smul_assoc, ← e, Int.cast_smul_eq_zsmul]

variable [NeZero n]

def sites := FarSites.offsets τ (𝒰 := H.𝒰) H.pt (fun k => Finsupp.linearCombination ℚ fun j => H.e k (H.offset j k))
  ((tendsto_lattice W).comp H.tendsto) H.eventually_indep

variable (n) in
def _root_.Grand.Theta.toRat : Pts n →[FarGroup n] (Fin n → 𝔸) × Offsets (ℕ →₀ ℚ) :=
  ⟨fun y => (y.1, toOffsets (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ) (toOffsets.symm y.2))), fun _ _ => rfl⟩

theorem _root_.Grand.Theta.about_offsets {B : Type} [AddCommGroup B] [DecidableEq (Offsets B)] (ψ : Profile (FarGroup n)) (y z : (Fin n → 𝔸) × Offsets B) :
    ψ.about y z = if z.2 = y.2 then ψ.about y.1 z.1 else 0 := by
  split_ifs with e
  · rw [about_shift, ← Translates.about_smul ψ _ y]; exact congrArg _ (Prod.ext (by simp) e)
  · exact by_contra fun h => have ⟨_, _, k⟩ := Divisor.about_pos.1 (Divisor.apply_pos.2 h); e (congrArg Prod.snd k).symm

theorem sites_model (w : Pos) (ψ : Profile (FarGroup n)) (y : Pts n) (k) : H.sites.model k (H.frame w k).toActs w (ψ.about (toRat n y)) w =
    H.monomial w (H.offsetOf (toOffsets.symm y.2)) ((ψ.about y.1).divisorProfile, w) k := by
  classical
  have a (t β) : ψ.about (toRat n y) (H.sites.addr k (t, β)) = if β = toOffsets.symm (toRat n y).2 then ψ.about y.1 (address (H.pt k).g t) else 0 := by
    rw [about_offsets]; exact if_congr .rfl rfl rfl
  have : H.sites.vectors k (ψ.about (toRat n y)) = (vectors (H.pt k).g (ψ.about y.1).divisorProfile).map (.sectL _ (toOffsets.symm (toRat n y).2)) := by
    ext ⟨t, β⟩; rw [FarSites.mem_vectors, Divisor.apply_pos, a]; simp [eq_comm (a := β), and_comm]
  rw [FarSites.model, this, RankTwoForms.Planes.Acts.model_finsetMap, monomial]
  refine RankTwoForms.Planes.Acts.model_congr _ (fun t _ => ?_) fun t _ => by rw [Embedding.sectL_apply, a, ite_eq_left rfl]; rfl
  rw [map_add, ← site_eq, add_comm, offsetOf_apply]
  rw [show toOffsets.symm (toRat n y).2 = (toOffsets.symm y.2).mapRange ((↑) : ℤ → ℚ) rfl from rfl]
  simp [sites, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, FarPoint.site, Fintype.linearCombination_apply, Rat.smul_def]
  rfl

variable [Integers.Large L] [IsRich L]

theorem exists_line : ∃ (C : Maass.Curve H.world (FarGroup n) (Pts n)) (T : Pos → Frame H.world (FarGroup n) (Pts n)), C.IsLine ∧ C.IsAffine ∧ C.IsFull ∧
    ∀ w, T w ∈ C.frames ∧ (T w).width = w ∧ (T w).unit = w.1⁻¹ ∧
      ∀ (ψ : Profile (FarGroup n)) y, (T w).K (ψ.about y) = H.kernel w (H.offsetOf (toOffsets.symm y.2)) ((ψ.about y.1).divisorProfile, w) := by
  have pos (k) := density_pos (H.pt k).g
  let C₁ := H.sites.line (fun _ => W.ordinary) pos
  have inj : Injective (toRat n) := injective_id.prodMap (Finsupp.mapRange_injective ((↑) : ℤ → ℚ) rfl Int.cast_injective)
  have (w : Pos) : ∃ U ∈ C₁.frames, ∃ T : Frame H.world (FarGroup n) (Pts n), (U.restrict _ inj).HasValue H.incl.invOn.toPPoint T ∧ T.width = w ∧
      T.unit = w.1⁻¹ ∧ ∀ (ψ : Profile (FarGroup n)) y, T.K (ψ.about y) = H.kernel w (H.offsetOf (toOffsets.symm y.2)) ((ψ.about y.1).divisorProfile, w) := by
    obtain ⟨a, e⟩ := Auto.exists_graph (G := ulim H.𝒰 fun k => (H.change w k).1.graph) <| by
      constructor <;> simp only [← ultralimit_map₂, ← ultralimit_comap, (Auto.graphIso _).source, (Auto.graphIso _).target, (Auto.graphIso _).kernel,
        (Auto.graphIso _).slack] <;> simp
    obtain ⟨U, c, u, k⟩ := exists_frame_preimage (H.sites.frame (fun k => (H.frame w k).ordinary) w.2) a
    have key (ψ : Profile (FarGroup n)) (y) :
        (U.restrict _ inj).K (ψ.about y) = H.incl (H.kernel w (H.offsetOf (toOffsets.symm y.2)) ((ψ.about y.1).divisorProfile, w)) := by
      rw [Frame.restrict_K, Divisor.push_about, k, FarSites.frame_K, Lin.Map.preimage, e, ← ultralimit_relPreimage,
        H.limit.to_iff.1 ((H.isOffset_offsetOf _).to_kernel ..)]
      exact congrArg _ (funext fun k => by rw [term, ← sites_model]; rfl)
    have mem (E) : H.incl.range ((U.restrict _ inj).K E) :=
      have o (y) : (U.restrict _ inj).Over H.incl.range y := fun ψ => key ψ y ▸ H.incl.range_self _
      (o 0).K fun y _ => o y
    exact ⟨U, H.sites.isFull _ pos _ (H.sites.frame_mem _ w.2 pos fun k => (levels W).scale_width (mul_pos w.2 (pos k))) _ c,
      ⟨fun E => H.incl.invOn ((U.restrict _ inj).K E), U.width, U.unit, U.sites, U.unit_pos, U.countable,
        fun E => H.incl.invOn.toPPoint.on (mem E) (U.on_K _), fun E => (H.incl.invOn.rk_eq (mem E)).trans (Frame.rk_K ..),
        fun E E' => by rw [Frame.K_sup, H.incl.invOn.map_inf (mem E) (mem E')]⟩,
      ⟨mem, rfl, rfl, rfl, fun _ => rfl⟩, c.width, u, fun ψ y => by simp only [key, SitedFieldEmbedding.invOn_apply]⟩
  choose U m T v h using this
  have wide (w : ℝ) : ∃ p : Pos, w ≤ (T p).width := ⟨⟨max w 1, by positivity⟩, by rw [(h _).1]; exact le_max_left ..⟩
  obtain ⟨C, line, full, k⟩ := Curve.IsLine.specialise (C := C₁.restrict _ inj) H.incl.invOn.toPPoint fun w =>
    have ⟨p, l⟩ := wide w; ⟨_, ⟨_, m p, rfl⟩, l.trans (v p).width.le, _, v p⟩
  have mem (p) := (k _ ⟨_, m p, rfl⟩ _ (v p)).1
  refine ⟨C, T, line, isAffine_of_full full fun w => ?_, full, fun p => ⟨mem p, h p⟩⟩
  obtain ⟨p, l⟩ := wide w
  refine ⟨_, mem p, l, fun b => ?_⟩
  have add (y) : toRat n (y + b) = toRat n y + toRat n b := Prod.ext rfl (map_add (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)) y.2 b.2)
  have e (E) : (((U p).plus (toRat n b)).restrict _ inj).K E = ((U p).restrict _ inj).K (E.plus b) := congrArg (U p).K <| .symm <|
    Divisor.push_eq _ _ ((add_right_surjective b).forall.2 fun y => by simp [add]) fun y h =>
      Divisor.plus_apply.trans (Divisor.push_apply_of_notMem _ _ _ fun ⟨z, e⟩ => h ⟨z + b, by simp [add, e]⟩)
  exact (k _ ⟨_, Curve.IsAffine.plus_mem (m p) (toRat n b), rfl⟩ ((T p).plus b)
    ⟨fun E => e E ▸ (v p).mem _, (v p).width, (v p).unit, (v p).sites, fun E => e E ▸ (v p).K _⟩).1

@[irreducible] def line : Maass.Curve H.world (FarGroup n) (Pts n) := H.exists_line.choose

@[irreducible] def lineFrame : Pos → Frame H.world (FarGroup n) (Pts n) := H.exists_line.choose_spec.choose

unseal line lineFrame
variable (w : Pos) (ψ : Profile (FarGroup n))

instance : H.line.IsLine := H.exists_line.choose_spec.choose_spec.1
instance : H.line.IsAffine := H.exists_line.choose_spec.choose_spec.2.1
theorem isFull_line : H.line.IsFull := H.exists_line.choose_spec.choose_spec.2.2.1
theorem lineFrame_mem : H.lineFrame w ∈ H.line.frames := (H.exists_line.choose_spec.choose_spec.2.2.2 w).1
@[simp] theorem lineFrame_width : (H.lineFrame w).width = w := (H.exists_line.choose_spec.choose_spec.2.2.2 w).2.1
@[simp] theorem lineFrame_unit : (H.lineFrame w).unit = w.1⁻¹ := (H.exists_line.choose_spec.choose_spec.2.2.2 w).2.2.1

theorem lineFrame_K (y) : (H.lineFrame w).K (ψ.about y) = H.kernel w (H.offsetOf (toOffsets.symm y.2)) ((ψ.about y.1).divisorProfile, w) :=
  (H.exists_line.choose_spec.choose_spec.2.2.2 w).2.2.2 ψ y

seal line lineFrame

theorem lineFrame_K_zero : (H.lineFrame w).K (ψ.about 0) = H.model w ((ψ.about 0).divisorProfile, w) := by simp [lineFrame_K, model]

theorem exists_lineExt : ∃ e : H.isGeneric.line.Ext H.line, e.emb = .id _ ∧ ∀ u, e.pt u = (u, 0) := by
  refine (exists_ext_of_full H.isFull_line ⟨(·, 0), fun _ _ => rfl⟩ (Prod.mk_left_injective 0) fun w => ?_).imp fun e h => ⟨h.1, fun u => by rw [h.2]; rfl⟩
  refine ⟨_, H.isGeneric.frame_mem ⟨max w 1, by positivity⟩, by simp, _, H.lineFrame_mem ⟨max w 1, by positivity⟩, by simp, fun E => ?_⟩
  obtain ⟨ψ, rfl⟩ := Divisor.exists_about (E := E) (x := 0) fun u _ => ⟨shift u, by simp⟩
  rw [Divisor.push_about, IsGeneric.frame_K]; exact H.lineFrame_K_zero ..

end FarHeight
end Grand
