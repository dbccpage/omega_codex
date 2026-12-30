import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Operators
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DerivedInvariantsMain
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.RankOneChains
open Matrix Ch ArtinAllFields.Cx
variable {p n q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  {X : Side p K} {S : Set (Pl K)} (H : Hyp n R X S)
open scoped TensorProduct

theorem coef_comp {W W' : Type} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W'] {π : Submodule R (GA K n → W)}
    {π' : Submodule R' (GA K n → W')} {w : W → W'} (w0 : w 0 = 0) (h : ∀ f ∈ π, w ∘ f ∈ π') {U f} : f ∈ coef S U π → w ∘ f ∈ coef S U π' :=
  fun ⟨a, b, c, C, k, e⟩ => ⟨fun x => h _ (a x), fun u h a => congrArg w (b u h a), c.mono fun _ h a => congrArg w (h a), C, k, fun a h => by simp [e a h, w0]⟩

theorem isChange_low {H' : Hyp n R' X S} {φ : R →+* R'} (w : H.W →ₛₗ[φ] H'.W) (e : H'.𝓘 = H.𝓘) (h : ∀ f ∈ H.π, w ∘ f ∈ H'.π) : IsChange w H.low H'.low :=
  ⟨rfl, fun _ _ => rfl, fun _ _ m => coef_comp (U := cong p K n) (S := S) w.map_zero h m, fun _ _ h a m => (congrArg w (mem_vanish.1 h a (e ▸ m))).trans w.map_zero⟩

theorem isChange_up : IsChange (H.upW q) H.low (H.ext q).low := isChange_low H (H.upW q) rfl fun f h =>
  Submodule.subset_span (R := Cyc R q) (M := GA K n → Cyc R q ⊗[R] H.W) (Set.mem_image_of_mem (fun (f : GA K n → H.W) a => (1 : Cyc R q) ⊗ₜ[R] f a) h)

variable (q) in
abbrev up : H.low.Ch →ₛₗ[algebraMap R (Cyc R q)] (H.ext q).low.Ch := change (H.upW q) _ _

theorem isDifferentialGraded_low_chains : IsDifferentialGraded R H.low.Ch := X.valid_sys.isDifferentialGraded₂
theorem isHom_up : IsHom 0 (up q H) := (isChange_up H).isHom X.valid_sys X.valid_sys
theorem up_mem {i x} (m : x ∈ DifferentialGrading.X i) : up q H x ∈ DifferentialGrading.X i := by simpa using (isHom_up (q := q) H).deg m

theorem baseChange_up [NeZero q] : Submodule.span (Cyc R q) (.range (up q H)) = ⊤ ∧ ∀ (Y : Type) [AddCommGroup Y] [Module (Cyc R q) Y]
    (f : H.low.Ch →ₛₗ[algebraMap R (Cyc R q)] Y), ∃ F : (H.ext q).low.Ch →ₗ[Cyc R q] Y, ∀ x, F (up q H x) = f x := by
  have b : Module.Basis (Multiplicative (ZMod q)) R (Cyc R q) := MonoidAlgebra.basis _ R
  have c := isChange_up (q := q) H
  obtain ⟨w, w1, w2⟩ : ∃ w : _ → (H.ext q).W →+ H.W, (∀ i (a : Cyc R q) x, w i (a • H.upW q x) = b.repr a i • x) ∧ ∀ y, ∑ i, b i • H.upW q (w i y) = y := by
    show ∃ w : _ → Cyc R q ⊗[R] H.W →+ H.W, (∀ i (a : Cyc R q) (x : H.W), w i (a • (1 : Cyc R q) ⊗ₜ[R] x) = b.repr a i • x) ∧
      ∀ y, ∑ i, b i • (1 : Cyc R q) ⊗ₜ[R] w i y = y
    refine ⟨fun i => (TensorProduct.lift (LinearMap.lsmul R H.W ∘ₗ b.coord i)).toAddMonoidHom, by simp [TensorProduct.smul_tmul'], fun y => ?_⟩
    induction y with
    | zero => simp
    | tmul a x => simp [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
    | add x y h k => simp only [map_add, TensorProduct.tmul_add, smul_add, Finset.sum_add_distrib, h, k]
  have mem {s f} (m : f ∈ (H.ext q).low.sub s) (i) : w i ∘ f ∈ H.low.sub s := coef_comp (π := (H.ext q).π) (map_zero _) (fun f h => by
    obtain ⟨k, a, g, rfl⟩ := (Submodule.mem_span_set' (R := Cyc R q) (m := f) (s := (H.upW q ∘ ·) '' H.π)).1 h
    choose g' m e using fun j => (g j).2
    convert H.π.sum_mem (t := .univ) fun j _ => H.π.smul_mem (b.repr (a j) i) (m j) using 1
    ext x; simp [← e, w1]) m
  have dec (f : GA K n → (H.ext q).W) : ∑ i, b i • (H.upW q ∘ w i ∘ f) = f := funext fun x => by simpa using w2 (f x)
  have sum {Y : Type} [AddCommGroup Y] {s} {η : _ → Y} (add : ∀ f ∈ (H.ext q).low.sub s, ∀ g ∈ (H.ext q).low.sub s, η (f + g) = η f + η g)
      {f} (m : f ∈ (H.ext q).low.sub s) (a : _ → Cyc R q) : η (∑ i, a i • (H.upW q ∘ w i ∘ f)) = ∑ i, η (a i • (H.upW q ∘ w i ∘ f)) := by
    simpa only [AddMonoidHom.mk'_apply, Submodule.coe_sum] using map_sum (AddMonoidHom.mk' (fun f : (H.ext q).low.sub s => η f) fun f g => add f f.2 g g.2)
      (fun i => ⟨_, Submodule.smul_mem _ (a i) (c.sub s _ (mem m i))⟩) .univ
  refine ⟨Submodule.eq_top_iff'.2 fun x => ?_, fun Y _ _ F => ?_⟩
  · refine Sys.Ch.ind (fun s f m => ?_) (fun _ _ => add_mem) x
    have l := (H.ext q).low.isCo_of.lin s
    rw [← dec f, sum l.add m]
    exact sum_mem fun i _ => l.smul (b i) _ (c.sub s _ (mem m i)) ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, c.of (mem m i)⟩)
  have o := H.low.isCo_of
  obtain ⟨η, hη⟩ : ∃ η : List (SubspaceFlagVertex K n) → (GA K n → (H.ext q).W) → Y, ∀ s f, η s f = ∑ i, b i • F (H.low.of s (w i ∘ f)) := ⟨_, fun _ _ => rfl⟩
  have add (s f) (m : f ∈ (H.ext q).low.sub s) (g) (k : g ∈ (H.ext q).low.sub s) : η s (f + g) = η s f + η s g := by
    simp only [hη, map_comp_add, (o.lin s).add _ (mem m _) _ (mem k _), map_add, smul_add, Finset.sum_add_distrib]
  have ev {s f} (m : f ∈ H.low.sub s) (a : Cyc R q) : η s (a • (H.upW q ∘ f)) = a • F (H.low.of s f) := by
    have e (i) : w i ∘ (a • (H.upW q ∘ f)) = b.repr a i • f := funext fun _ => w1 ..
    simp only [hη, e, (o.lin s).smul _ f m, map_smulₛₗ, smul_smul, ← Finset.sum_smul, mul_comm (b _), ← Algebra.smul_def, b.sum_repr]
  have co : (H.ext q).low.IsCo η := ⟨by simp [hη], fun s => ⟨add s, fun a f m => by
      conv_lhs => rw [← dec f]
      simp only [hη s f, Finset.smul_sum, smul_smul, sum (add s) m, ev (mem m _)]⟩,
    fun s f _ z => (hη s f).trans (Finset.sum_eq_zero fun i _ => by
      rw [H.low.of_null (s := s) (a := w i ∘ f) fun a m => (congrArg (w i) (z a m)).trans (map_zero _), map_zero, smul_zero]),
    fun γ s f m k => by rw [hη, hη]; exact Finset.sum_congr rfl fun i _ => congrArg (b i • F ·) (o.inv γ s _ (mem m i) (mem k i))⟩
  exact ⟨Sys.desc _ η, fun x => Sys.Ch.ind (fun s f m => by rw [c.of m, co.desc_of (c.sub s f m)]; simpa only [one_smul] using ev m 1) (by simp +contextual) x⟩

section
variable {τ : Chr q K} {ω : Fix R q (X.one S (univ R τ)).Ch}

theorem times_apply {i : ℤ} {x} (m : x ∈ DifferentialGrading.X i) (k) : H.times τ ω x k = (i.negOnePow : ℤ) ^ k • (up q H x ⊗ₜ[Cyc R q] ω k) := by
  rw [Hyp.times, Sys.scale_apply _ m, pow_mul', ← Int.coe_negOnePow, ← Int.cast_pow, Int.cast_smul_eq_zsmul, map_zsmul]; rfl

theorem times_zero : ∀ x, H.times τ ω x 0 = up q H x ⊗ₜ[Cyc R q] ω 0 :=
  (isDifferentialGraded_low_chains H).induct (fun _ _ m => by rw [times_apply H m, pow_zero, one_smul]) (by simp +contextual only [Hyp.times, map_add, TensorProduct.add_tmul, implies_true])

variable (ω) in
theorem linear_times : IsLinearMap R (H.times τ ω) :=
  ⟨fun x y => funext fun k => show _ = H.times τ ω x k + H.times τ ω y k by simp only [Hyp.times, map_add, TensorProduct.add_tmul],
    fun a x => funext fun k => show _ = algebraMap R (Cyc R q) a • H.times τ ω x k by simp only [Hyp.times, map_smulₛₗ]; rfl⟩

theorem isHom_times {e : ℤ} (m : ω ∈ DifferentialGrading.X e) (c : d ω = 0) : IsHom e (H.times τ ω) := by
  refine ⟨fun i x h => Fix.mem_iff.2 fun k => ?_, KunnethModels.ind (isDifferentialGraded_low_chains H) (fun i x h => funext fun k => ?_) (by simp +contextual [(linear_times H ω).1])⟩
  · rw [times_apply H h]; exact zsmul_mem (KunnethModels.tmul_mem (up_mem H h) (Fix.mem_iff.1 m k) (add_assoc ..).symm) _
  have dt (y : (X.one S (univ R τ)).Ch) := d_tmul (isDifferentialGraded_low_chains (H.ext q)) X.valid_sys.isDifferentialGraded₂ (up_mem H h) y
  have z : TensorProduct.mk (Cyc R q) _ _ (up q H x) (d ω k) = 0 := by rw [c]; exact map_zero _
  rw [times_apply H ((isDifferentialGraded_low_chains H).d_mem h), Int.negOnePow_sub]
  cases k <;> simp only [Fix.d_zero, Fix.d_succ, times_apply H h, map_zsmul, map_add, dt, (isHom_up H).comm, Units.val_mul, Int.coe_negOnePow_natCast,
    Int.negOnePow_one, Units.val_neg, Units.val_one, mul_pow] at z ⊢ <;> simp only [TensorProduct.mk_apply] at z
  · simp [z]
  rw [smul_comm (per R q _), ← TensorProduct.tmul_smul (per R q _), eq_neg_of_add_eq_zero_right z]
  rcases neg_one_pow_eq_or ℤ i with e | e <;> rw [e] <;> module
end

theorem split_tensor [NeZero q] {M J : Type} [AddCommGroup M] [DifferentialGrading M] [Module (Cyc R q) M] [Module R M] [IsScalarTower R (Cyc R q) M] [Fintype J]
    (hM : IsDifferentialGraded (Cyc R q) M) {φ : J → M →ₗ[R] R} {e : J → M} {k : J → ℤ} (φs : ∀ j (a : Cyc R q) x, φ j (a • x) = Cyc.aug R q a * φ j x)
    (φd : ∀ j x, φ j (d x) = 0) (φ0 : ∀ j i, ∀ x ∈ DifferentialGrading.X i, k j ≠ i → φ j x = 0) (sp : Htpy R 0 id fun x => ∑ j, φ j x • e j) :
    ∃ (Φ : J → (H.ext q).low.Ch ⊗[Cyc R q] M →ₛₗ[(Cyc.aug R q).toRingHom] H.low.Ch) (G : (H.ext q).low.Ch ⊗[Cyc R q] M →+ (H.ext q).low.Ch ⊗[Cyc R q] M),
      (∀ j, IsHom (-k j) (Φ j)) ∧ Deg 1 G ∧ (∀ (a : R) x, G (algebraMap R (Cyc R q) a • x) = algebraMap R (Cyc R q) a • G x) ∧
      ∀ x, x - ∑ j, up q H (Φ j x) ⊗ₜ e j = d (G x) + G (d x) := by
  obtain ⟨gen, lift⟩ := baseChange_up (q := q) H
  have hE := isDifferentialGraded_low_chains H
  have hN := (isDifferentialGraded_low_chains (H.ext q)).tensor hM
  have dt {i : ℕ} {x} (m : x ∈ DifferentialGrading.X i) (y : M) : d (up q H x ⊗ₜ[Cyc R q] y) = up q H (d x) ⊗ₜ y + (-1 : ℤ) ^ i • (up q H x ⊗ₜ[Cyc R q] d y) := by
    rw [d_tmul (isDifferentialGraded_low_chains _) hM (up_mem H m), (isHom_up H).comm]
  have ind {P : (H.ext q).low.Ch ⊗[Cyc R q] M → Prop} (of : ∀ (i : ℕ) (j : ℤ), ∀ x ∈ DifferentialGrading.X i, ∀ y ∈ DifferentialGrading.X j, P (up q H x ⊗ₜ y))
      (add : ∀ x y, P x → P y → P (x + y)) (z) : P z := by
    have z0 : P 0 := by simpa using of 0 0 0 (zero_mem _) 0 (zero_mem _)
    refine z.induction_on z0 (fun x => ?_) add
    induction Submodule.eq_top_iff'.1 gen x using Submodule.span_induction with
    | zero => simpa
    | add x x' _ _ a b => exact fun y => by rw [TensorProduct.add_tmul]; exact add _ _ (a y) (b y)
    | smul a x _ h => exact fun y => by rw [TensorProduct.smul_tmul]; exact h _
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h; revert x
      exact KunnethModels.ind hE (fun i x m => hM.induct (of i · x m) fun _ _ => by rw [TensorProduct.tmul_add]; exact add _ _)
        fun _ _ a b y => by rw [map_add, TensorProduct.add_tmul]; exact add _ _ (a y) (b y)
  obtain ⟨F, hF⟩ := lift (M →ₗ[Cyc R q] M ⊗[R] H.low.Ch) ⟨⟨fun x => (TensorProduct.AlgebraTensorModule.mk R (Cyc R q) M _).flip x, by simp⟩,
    fun a x => LinearMap.ext fun y => (TensorProduct.tmul_smul a y x).trans (algebraMap_smul (Cyc R q) a _).symm⟩
  have mk {Y : Type} [AddCommGroup Y] [DifferentialGrading Y] (b : H.low.Ch → M → Y) (e : ℤ) (b1 : ∀ y x x', b (x + x') y = b x y + b x' y)
      (b2 : ∀ y y' x, b x (y + y') = b x y + b x y') (b3 : ∀ (a : R) y x, b x (a • y) = b (a • x) y)
      (dg : ∀ i j : ℤ, ∀ x ∈ DifferentialGrading.X (M := H.low.Ch) i, ∀ y ∈ DifferentialGrading.X (M := M) j, b x y ∈ DifferentialGrading.X (M := Y) (i + j + e)) :
      ∃ G : (H.ext q).low.Ch ⊗[Cyc R q] M →+ Y, Deg e G ∧ ∀ x y, G (up q H x ⊗ₜ y) = b x y := by
    obtain ⟨G, hG⟩ : ∃ G : (H.ext q).low.Ch ⊗[Cyc R q] M →+ Y, ∀ x y, G (up q H x ⊗ₜ y) = b x y :=
      ⟨(TensorProduct.liftAddHom (.mk' (fun y => .mk' (b · y) (b1 y)) fun y y' => AddMonoidHom.ext (b2 y y')) b3).comp (TensorProduct.lift F).toAddMonoidHom,
        fun _ _ => by simp [hF]; rfl⟩
    refine ⟨G, fun l z m => ?_, hG⟩
    rw [← hN.part_self m]; clear m; revert z
    refine ind (fun i j x mx y my => ?_) fun _ _ => by simp only [map_add]; exact add_mem
    rw [hN.part_apply l (KunnethModels.tmul_mem (up_mem H mx) my rfl)]
    split_ifs with c
    · rw [hG, ← c]; exact dg _ _ x mx y my
    · simp
  have sm (a : R) (x) (y : M) : up q H (a • x) ⊗ₜ[Cyc R q] y = up q H x ⊗ₜ (a • y) := by rw [map_smulₛₗ, TensorProduct.smul_tmul, algebraMap_smul]
  choose Φ Φd hΦ using fun j => mk (fun x y => φ j y • x) (-k j) (by simp) (by simp [add_smul]) (by simp [smul_smul, mul_comm]) fun i l x mx y my => by
    by_cases c : k j = l
    · simpa [c] using hE.smul_mem (φ j y) mx
    · simp [φ0 j l y my c]
  obtain ⟨h, hd, sp⟩ := sp
  obtain ⟨G, Gd, hG⟩ := mk (fun x y => up q H (Fix.sgn R _ x) ⊗ₜ[Cyc R q] h y) 1 (by simp [TensorProduct.add_tmul]) (by simp [TensorProduct.tmul_add])
    (fun _ _ _ => by simp only [h.map_smul, (Fix.sgn R H.low.Ch).map_smul, sm])
    fun i j x mx y my => KunnethModels.tmul_mem (up_mem H (Fix.sgn_apply hE mx ▸ zsmul_mem mx _)) (hd my) (by ring)
  refine ⟨fun j => ⟨(Φ j).toAddHom, fun a => ind (fun _ _ x _ y _ => ?_) (by simp +contextual)⟩, G,
    fun j => ⟨Φd j, ind (P := fun z => d (Φ j z) = Φ j (d z)) (fun _ _ x m y _ => by simp [dt m, hΦ, φd]) (by simp +contextual)⟩, Gd,
    fun a => ind (fun _ _ x _ y _ => ?_) (by simp +contextual), ind (fun i _ x m y _ => ?_) fun x y a b => ?_⟩
  · show Φ j _ = Cyc.aug R q a • Φ j _
    rw [← TensorProduct.tmul_smul, hΦ, hΦ, φs, mul_smul]
  · rw [← TensorProduct.tmul_smul, hG, hG, ← TensorProduct.tmul_smul, algebraMap_smul, algebraMap_smul, h.map_smul]
  · show _ - ∑ j, up q H (Φ j _) ⊗ₜ[Cyc R q] e j = _
    simp only [hΦ, sm, ← TensorProduct.tmul_sum, ← TensorProduct.tmul_sub]
    rw [show y - ∑ j, φ j y • e j = _ from sp y]
    simp only [dt m, map_add, map_zsmul, hG, Fix.sgn_apply hE m, Fix.sgn_apply hE (hE.d_mem m), ← TensorProduct.smul_tmul', TensorProduct.tmul_add,
      Int.negOnePow_sub, Units.val_mul, Int.coe_negOnePow_natCast, Int.negOnePow_one, Units.val_neg, Units.val_one]
    rcases neg_one_pow_eq_or ℤ i with e | e <;> rw [e] <;> module
  · simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
    rw [add_sub_add_comm, a, b, add_add_add_comm]

end ArtinAllFields.Zeta.RankOneChains
