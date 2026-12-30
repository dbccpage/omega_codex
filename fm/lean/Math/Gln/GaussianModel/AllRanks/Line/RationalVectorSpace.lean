import Gln.GaussianModel.AllRanks.Line.VirtualPointSums

noncomputable section
namespace Grand.Line
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Function

variable {k : Lin} [Tensor k] [Complete k] [IsRich k] {G : HaarGroup} {P ι : Type} [Finite ι] [MulAction G P] [Points G P] {C : Maass.Curve k G P} [C.IsLine]
  {b : Origin C} {T U : Frame k G P} {e : G ≃ₜ* G}

theorem Pt.smul_of_isInfty {x : Pt b.toBig} (h : b.u.IsInfty x.point) (g : G) : g • x = x := Pt.ext fun _ _ Y => h.tr g (b.field Y)

variable (b) in
def Vec : Type := {f // ∃ x : Pt b.toBig, ¬b.u.IsInfty x.point ∧ x.K = f}

namespace Vec
variable (x y z : Vec b)

def pt : Pt b.toBig := x.2.choose
def mk (x : Pt b.toBig) (h : ¬b.u.IsInfty x.point) : Vec b := ⟨_, x, h, rfl⟩

theorem finite : ¬b.u.IsInfty x.pt.point := x.2.choose_spec.1

@[simp] theorem mk_pt (x : Pt b.toBig) (h) : (mk x h).pt = x :=
  let ⟨T, m, l⟩ := C.unbounded 1; Pt.eq_of_K m (one_pos.trans_le l) (congrFun₂ (mk x h).2.choose_spec.2 T)

theorem ext {x y : Vec b} (h : x.pt = y.pt) : x = y := Subtype.ext (x.2.choose_spec.2.symm.trans ((congrArg Pt.K h).trans y.2.choose_spec.2))

instance instSMulCarrier : SMul G (Vec b) := ⟨fun g x => mk (g • x.pt) fun h => x.finite (by rwa [← Pt.smul_of_isInfty h g⁻¹, inv_smul_smul] at h)⟩

@[simp] theorem smul_pt (g : G) : (g • x).pt = g • x.pt := mk_pt ..

instance instMulActionCarrier : MulAction G (Vec b) := Injective.mulAction pt (fun _ _ => Vec.ext) fun _ _ => smul_pt ..

variable (b) in
def of : P →[G] Vec b := ⟨fun y => mk _ (Pt.finite_actual _ y), fun g y => Vec.ext (by simp)⟩

@[simp] theorem of_pt (y) : (of b y).pt = .actual _ y := mk_pt _ (Pt.finite_actual _ y)

theorem of_injective : Injective (of b) := fun _ _ e => Pt.actual_injective b.toBig (by simpa using congrArg pt e)

instance instZero : Zero (Vec b) := ⟨of b b.o⟩

theorem zero_pt : (0 : Vec b).pt = .actual _ b.o := of_pt _
theorem smul_zero_pt (g : G) : (g • 0 : Vec b).pt = .actual _ (g • b.o) := by simp [zero_pt]

theorem val_base (g : G) (Y : b.Ω'.Sub ι) : b.u.val (g • b.u.base) Y = b.e.emb ((g • 0 : Vec b).pt.val Y) := by rw [smul_zero_pt, Pt.emb_actual, map_smul, b.base_eq]

variable {x y} in
theorem smul_eq {g : G} (h : b.u.Moves g x.pt.point y.pt.point) : g • x = y := ext ((smul_pt ..).trans (Pt.smul_eq h))

theorem smul_injective : Injective fun g : G => g • x := fun g h e => inv_mul_eq_one.1 <| by_contra fun n =>
  x.finite <| b.u.isInfty_of_moves x.pt.extends n fun _ _ Y _ => congrArg (Pt.val · Y) <|
    (congrArg pt (show x = (g⁻¹ * h) • x by simp [mul_smul, ← show g • x = h • x from e])).trans (smul_pt ..)

theorem tendsto_excess₂ {g : ℕ → G} (t : Tendsto (g · • b.o) atTop (far G P)) (X Y : b.Ω'.Sub ι) :
    Tendsto (fun n => exc ((g n • x).pt.val X) ((g n • x).pt.val Y)) atTop (𝓝 (exc X Y)) := by
  refine tendsto_order.2 ⟨fun c l => by_contra fun bad => ?_, fun c l => .of_forall fun _ => (Spec.excess_spec_le ..).trans_lt l⟩
  obtain ⟨ψ, one, -⟩ := exists_profile_nhds (univ_mem (f := 𝓝 (1 : G)))
  obtain ⟨N, h⟩ := b.u.card_special (b.field X) (b.field Y) one (sub_pos.2 l)
  obtain ⟨y, a, d⟩ := ψ.exists_disjoint_cells (p := fun y => ∃ u : G, u • b.o = y ∧ ¬c < exc ((u • x).pt.val X) ((u • x).pt.val Y))
    (t.frequently ((not_eventually.1 bad).mono fun n h => ⟨g n, rfl, h⟩))
  choose u e a using a
  obtain ⟨i, h⟩ := h (back _) (fun i => (u i • x).pt.point) (fun _ => Pt.extends _) fun i j n w (m : _ = _) s => by
    have r : w • y i = y j := by rw [← e, ← e, ← mul_smul, x.smul_injective ((mul_smul ..).trans (smul_eq s))]
    have a := ψ.le_about w (y i); have c := ψ.le_about 1 (y j)
    rw [r, m] at a; rw [one_smul, one.self_of_nhds] at c
    obtain z | z := Divisor.disjoint_def.1 (d (Fin.val_injective.ne n)) (y j) <;> linarith
  exact a i (by simpa using h)

theorem rk_le {X Y Z : b.Ω'.Sub ι} {c : ℝ} (h : ∀ g : G, rk ((g • 0 : Vec b).pt.val X ⊔ (g • 0 : Vec b).pt.val Y ⊔ (g • 0 : Vec b).pt.val Z) ≤ c) :
    rk (x.pt.val X ⊔ x.pt.val Y ⊔ x.pt.val Z) ≤ c := by
  grw [x.pt.val.sup_le, x.pt.val.rk_sup_le]
  exact rk_le_of_orbit (y := b.u.base) b.u (b.field X) (b.field Y) (b.field Z) fun g => by simpa only [val_base, ← b.e.emb.map_sup, b.e.emb.rk_eq] using h g

variable [full : Fact C.IsFull]

theorem exists_shifts (m : T ∈ C.frames) : ∃ U ∈ C.frames, x.pt.Shifts b.o T U :=
  let ⟨U, ⟨V, u, c⟩, h⟩ := Pt.exists_shifts x.finite b.o m; ⟨U, full.out V u U c, h⟩

theorem exists_translation : ∃ τ : Maass.PPoint b.u.field b.Ω', τ.Fixes b.u.const ∧ ∀ T ∈ C.frames, ∀ U ∈ C.frames, x.pt.Shifts b.o T U →
    ∀ ψ : Profile G, τ ((b.e.frame T).K (ψ.about b.u.pt)) = (b.e.frame U).K (ψ.about b.u.pt) := by
  obtain ⟨g, t⟩ := exists_tendsto_far G b.o
  have (x : Vec b) : ∃ j : SitedFieldEmbedding b.Ω' (FieldUltrapower (hyperfilter ℕ) k), ∀ {ι : Type} [Finite ι] (Y : b.Ω'.Sub ι), j Y = ulim _ fun n => (g n • x).pt.val Y :=
    ⟨(limitEmb _ (fun n => (g n • x).pt.point) fun _ _ X Y _ _ => (x.tendsto_excess₂ t X Y).mono_left Nat.hyperfilter_le_atTop).after (.id _) fun _ _ => b.field, fun _ => rfl⟩
  obtain ⟨j, e⟩ := this x; obtain ⟨i, e'⟩ := this 0
  have K {T U} (m : T ∈ C.frames) (u : U ∈ C.frames) (h : x.pt.Shifts b.o T U) (ψ : Profile G) :
      j ((b.e.frame T).K (ψ.about b.u.pt)) = i ((b.e.frame U).K (ψ.about b.u.pt)) := by
    rw [e, e']; congr 1; ext1 n
    change (g n • x).pt.K T ψ = (g n • 0 : Vec b).pt.K U ψ
    rw [smul_zero_pt, smul_pt, Pt.actual_K u, x.pt.smul_K m, ← h.K, Divisor.about_about]
  have c {ι : Type} [Finite ι] {Y : b.Ω'.Sub ι} (c : b.u.const Y) : j Y = i Y := by rw [e, e', ← emb_back _ c]; simp only [Pt.val_emb]
  obtain ⟨T, m, l⟩ := C.unbounded 1
  obtain ⟨U, u, h⟩ := x.exists_shifts m
  have mem : b.u.field ≤ i.range.preimage j := Curve.Ground.adjoin_le_of_frame (b.mem m) (b.e.width_eq m ▸ one_pos.trans_le l)
    (fun _ _ Y h => ⟨Y, trivial, (c h).symm⟩) fun ψ => ⟨_, trivial, (K m u h ψ).symm⟩
  have inv {ι : Type} [Finite ι] {Y Z : b.Ω'.Sub ι} (h : j Y = i Z) : i.invOn (j Y) = Z := h ▸ (i.toPartialFieldEmb ⊤).symm_apply_apply (X := Z) trivial
  exact ⟨i.invOn.toPPoint.comp (j.toPoint.toPPoint _) fun _ _ _ h => mem h, ⟨b.u.const_le, fun h => inv (c h)⟩, fun _ m _ u h ψ => inv (K m u h ψ)⟩

def translation : Maass.PPoint b.u.field b.Ω' := x.exists_translation.choose

theorem comp_K (p : Pt b.toBig) (m : T ∈ C.frames) (u : U ∈ C.frames) (h : x.pt.Shifts b.o T U) (ψ) : (p.comp x.translation x.exists_translation.choose_spec.1).K T ψ = p.K U ψ :=
  congrArg (p.val ·) (x.exists_translation.choose_spec.2 T m U u h ψ)

theorem val_translation (g : G) (Y : b.Ω'.Sub ι) : (g • 0 : Vec b).pt.val (x.translation Y) = (g • x).pt.val Y := by
  obtain ⟨T, m, l⟩ := C.unbounded 1
  obtain ⟨U, u, h⟩ := x.exists_shifts m
  rw [x.smul_pt]
  exact congr(Pt.val $(Pt.eq_of_K (y := g • x.pt) m (one_pos.trans_le l) fun ψ => (x.comp_K (g • 0 : Vec b).pt m u h ψ).trans <| by
    rw [smul_zero_pt, Pt.actual_K u, x.pt.smul_K m, ← h.K, Divisor.about_about]) Y)

theorem isSum_comp (p : Pt b.toBig) : b.u.IsSum p.point x.pt.point (p.comp x.translation x.exists_translation.choose_spec.1).point :=
  b.u.isSum_of_values (x.pt.point.push b.e.emb) x.translation ⟨b.u.const_le, fun c => (congrArg _ (x.pt.extends.eq c)).trans (emb_back _ c)⟩
    fun _ _ Y _ => ⟨⟨b.const _, (p.val_emb _).symm⟩, ⟨b.field _, rfl⟩, fun g => by rw [val_base, val_translation, smul_pt]; rfl⟩

variable [Divisible G]

instance instAdd : Add (Vec b) := ⟨fun x y => mk _ (((y.isSum_comp x.pt).isInfty_iff y.pt.extends y.finite).not.2 x.finite)⟩

theorem add_pt : (x + y).pt = x.pt.comp y.translation y.exists_translation.choose_spec.1 := mk_pt ..
theorem add_val (Y : b.Ω'.Sub ι) : (x + y).pt.val Y = x.pt.val (y.translation Y) := by rw [add_pt]; rfl
theorem isSum : b.u.IsSum x.pt.point y.pt.point (x + y).pt.point := by rw [add_pt]; exact y.isSum_comp _

variable {x y z}

theorem add_K (m : T ∈ C.frames) (u : U ∈ C.frames) (h : y.pt.Shifts b.o T U) (x : Vec b) (ψ) : (x + y).pt.K T ψ = x.pt.K U ψ := by
  rw [add_pt, y.comp_K _ m u h]

theorem add_eq (h : b.u.IsSum x.pt.point y.pt.point z.pt.point) : x + y = z := Vec.ext (Pt.ext fun _ _ Y => (isSum x y).unique h y.pt.extends y.finite (b.field Y))

theorem smul_zero_add (g : G) (x : Vec b) : g • 0 + x = g • x := Vec.ext (Pt.ext fun _ _ Y => by rw [add_val, val_translation])

def Scales (f : G → G) (x y : Vec b) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y Z : b.Ω'.Sub ι⦄, (∀ g : G, b.u.val (g • b.u.base) Z = b.u.val (f g • b.u.base) Y) → y.pt.val Y = x.pt.val Z

omit full [Divisible G] in
theorem exists_scales (h : b.C'.HasDilates e) (x : Vec b) : (∃ y, Scales e x y) ∧
    ∀ {ι : Type} [Finite ι] (Y : b.Ω'.Sub ι), ∃ Z, ∀ g : G, b.u.val (g • b.u.base) Z = b.u.val (e g • b.u.base) Y := by
  obtain ⟨τ, f, t⟩ := b.u.exists_endo h b.u.rational_base b.u.rational_base
  obtain ⟨τ', -, t'⟩ := b.u.exists_endo h.symm b.u.rational_base b.u.rational_base
  have eq {ι : Type} [Finite ι] {Y Z : b.Ω'.Sub ι} (h : ∀ g : G, b.u.val (g • b.u.base) Z = b.u.val (e g • b.u.base) Y) : τ Y = Z :=
    eq_of_orbit b.u (b.field _) (b.field _) fun g => ((t (b.field Y)).2.2.2 g).trans (h g).symm
  refine ⟨⟨mk (x.pt.comp _ f) fun i => x.finite fun ι _ Y y => ?_, fun _ _ _ _ h => by rw [mk_pt]; exact congrArg (x.pt.val ·) (eq h)⟩,
    fun Y => ⟨τ Y, (t (b.field Y)).2.2.2⟩⟩
  rw [← eq (Y := τ' Y) (Z := Y) (by simp [(t' y).2.2.2]), (t (b.field _)).2.2.1, ← f.eq (b.u.const_infty (b.field _))]; exact i ι _ (b.field _)

omit full in
theorem exists_zsmul (n : ℤ) (x : Vec b) : (∃ y, Scales (· ^ n) x y) ∧
    ∀ {ι : Type} [Finite ι] (Y : b.Ω'.Sub ι), ∃ Z, ∀ g : G, b.u.val (g • b.u.base) Z = b.u.val (g ^ n • b.u.base) Y := by
  obtain rfl | z := eq_or_ne n 0
  · have c {ι : Type} [Finite ι] (Y : b.Ω'.Sub ι) (g : G) : b.u.val (g • b.u.base) (b.e.emb ((0 : Vec b).pt.val Y)) = b.u.val (g ^ (0 : ℤ) • b.u.base) Y := by
      rw [b.u.val_const _ (b.const _), val_base, zpow_zero, one_smul]
    exact ⟨⟨0, fun _ _ Y Z h => by rw [eq_of_orbit b.u (b.field Z) (b.field _) fun g => (h g).trans (c Y g).symm, Pt.val_emb]⟩, fun Y => ⟨_, c Y⟩⟩
  obtain ⟨e, m, pow⟩ := Divisible.out (G := G) z
  simpa only [funext pow] using exists_scales (.of_pow m pow) x

def times (n : ℤ) (x : Vec b) : Vec b := (exists_zsmul n x).1.choose

omit full in
theorem scales_times (n : ℤ) (x : Vec b) : Scales (· ^ n) x (times n x) := (exists_zsmul n x).1.choose_spec

omit full in
theorem times_eq {n : ℤ} (h : Scales (· ^ n) x y) : times n x = y :=
  Vec.ext (Pt.ext fun _ _ Y => let ⟨_, e⟩ := (exists_zsmul n x).2 Y; (scales_times n x e).trans (h e).symm)

omit full in
theorem times_one (x : Vec b) : times 1 x = x := Vec.ext (Pt.ext fun _ _ _ => scales_times 1 x (by simp))

theorem times_add (m n : ℤ) (x : Vec b) : times m x + times n x = times (m + n) x := add_eq fun ι _ X Y Z c _ _ _ l => by
  obtain ⟨X, a⟩ := (exists_zsmul m x).2 X; obtain ⟨Y, a'⟩ := (exists_zsmul n x).2 Y; obtain ⟨Z, a''⟩ := (exists_zsmul (m + n) x).2 Z
  simp only [Point.toPPoint_apply, scales_times _ x a, scales_times _ x a', scales_times _ x a'']
  grw [x.pt.val.sup_le, x.pt.val.rk_sup_le]
  exact rk_le_of_orbit (y := b.u.base) b.u (b.field X) (b.field Y) (b.field Z) fun g => by rw [a, a', a'', zpow_add]; exact l ..

instance instNeg : Neg (Vec b) := ⟨times (-1)⟩

instance instAddCommGroup : AddCommGroup (Vec b) where
  toAddGroup := .ofLeftAxioms (fun x y z => by
    obtain ⟨T, m, l⟩ := C.unbounded 1
    obtain ⟨U, u, h⟩ := z.exists_shifts m
    obtain ⟨V, v, h'⟩ := y.exists_shifts u
    refine Vec.ext (Pt.eq_of_K m (one_pos.trans_le l) fun ψ => ?_)
    rw [add_K m u h, add_K u v h', add_K m v ⟨h'.1.trans h.1, h'.2.trans h.2, h'.3.trans h.3, fun ψ => by rw [add_K m u h, h'.K]⟩])
    (fun x => by simpa only [one_smul] using smul_zero_add 1 x) fun x => ((congrArg _ (times_one x).symm).trans (times_add (-1) 1 x)).trans <|
      Vec.ext <| Pt.ext fun _ _ Y => (scales_times 0 x (Z := b.e.emb ((0 : Vec b).pt.val Y)) fun g => by
        simp only [b.u.val_const _ (b.const _), val_base (g ^ (0 : ℤ))]; simp).trans (Pt.val_emb ..)
  add_comm x y := add_eq (isSum y x).symm

theorem times_eq_zsmul (n : ℤ) (x : Vec b) : times n x = n • x := by
  simpa [times_one] using map_zsmul (AddMonoidHom.mk' (times · x) fun m n => (times_add m n x).symm) n 1

theorem bijective_zsmul {n : ℤ} (z : n ≠ 0) : Bijective fun x : Vec b => n • x := by
  obtain ⟨e, m, pow⟩ := Divisible.out (G := G) z
  have inv := exists_scales (b := b) (Curve.HasDilates.of_pow m pow).symm
  simp only [← times_eq_zsmul]
  refine ⟨fun x y h => Vec.ext (Pt.ext fun _ _ Z => ?_), fun y => (inv y).1.imp fun x h => times_eq fun _ _ Y Z a => (h fun g => by simp [a, ← pow]).symm⟩
  obtain ⟨Y, a⟩ := (inv x).2 Z
  rw [← scales_times n x (Y := Y) (by simp [a, ← pow]), ← scales_times n y (Y := Y) (by simp [a, ← pow])]; exact congr((pt $h).val Y)

theorem nonempty_module : Nonempty (Module ℚ (Vec b)) :=
  let f : ℤ →+* Subring.center (Module.End ℤ (Vec b)) := Int.castRingHom _
  ⟨.compHom _ ((Subring.subtype _).comp (IsLocalization.lift (M := nonZeroDivisors ℤ) (S := ℚ) (g := f) fun n => by
    obtain ⟨u, e⟩ := (Module.End.isUnit_iff (f n).1).2 (bijective_zsmul (nonZeroDivisors.ne_zero n.2))
    exact isUnit_iff_exists_inv.2 ⟨⟨↑u⁻¹, Set.units_inv_mem_center (e ▸ (f n).2)⟩, Subtype.ext (u.mul_inv_of_eq e)⟩))⟩

instance : Module ℚ (Vec b) := nonempty_module.some

instance : Translates G (Vec b) := ⟨fun g x => (smul_zero_add g x).symm, smul_injective 0⟩

theorem qsmul_K {a : ℚ} (h : ∀ g, e g ^ (a.den : ℤ) = g ^ a.num) (m : T ∈ C.frames) (u : U ∈ C.frames) (d : KernelsCorrespond e b.o b.o T U) (x : Vec b) (ψ : Profile G) :
    (a • x).pt.K T (ψ.image e) = x.pt.K U ψ := by
  obtain ⟨f, p, pow⟩ := Divisible.out (G := G) (m := a.den) (by simp)
  obtain ⟨W, w⟩ := (exists_scales (Curve.HasDilates.of_pow p pow).symm x).2 ((b.e.frame T).K ((ψ.image e).about b.u.pt))
  refine (scales_times a.den (a • x) (Y := W) fun g => by simp only [w, ← pow, f.symm_apply_apply]).symm.trans (.trans ?_ (scales_times a.num x (Y := W) fun g => ?_))
  · simp only [times_eq_zsmul, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]; simp
  simp only [w, ← h, ← pow, f.symm_apply_apply]
  rw [b.u.val_K _ (b.mem m), b.u.val_K _ (b.mem u), ← Divisor.about_about, ← Divisor.about_about, b.base_eq, b.e.K_about m, b.e.K_about u, d.K]
  congr 3; ext; simp

end Vec
end Grand.Line
