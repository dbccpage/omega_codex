import Gln.GaussianModel.AllRanks.Units.RationalLineHeight
import Gln.GaussianModel.MaassForms.Curve.Level

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Maass Function HaarGroup Pointwise

namespace Relabel
variable {G : HaarGroup} {P : Type} [MulAction G P] (e : G ≃ₜ* G) {t : ℝ} (p : 0 < t)

variable (P) in
def Pts (_ : G ≃ₜ* G) := P

def pts : P ≃ Pts P e := .refl P

instance : MulAction G (Pts P e) := .compHom P (e.symm : G →* G)

theorem smul_pts (g : G) (y : P) : g • pts e y = pts e (e.symm g • y) := rfl

theorem tendsto_far_of {Q : Type} [MulAction G Q] (f : P ≃ Q) (a : G → G) (c : Continuous a) (h : ∀ g y, g • f y = f (a g • y)) : Tendsto f (far G P) (far G Q) :=
  fun _ ⟨_, _, k, fin, l⟩ => ⟨_, _, k.image c, fin.image f.symm, fun _ m => let ⟨g, i, x, j, e⟩ := l m
    ⟨_, ⟨g, i, rfl⟩, _, ⟨x, j, rfl⟩, f.injective (by simpa [← h] using e)⟩⟩

theorem tendsto_pts : Tendsto (pts e) (far G P) (far G (Pts P e)) := tendsto_far_of _ _ (map_continuous e.symm) (smul_pts e)

theorem tendsto_symm : Tendsto (pts e).symm (far G (Pts P e)) (far G P) :=
  tendsto_far_of _ _ (map_continuous e) fun g y => congrArg (· • (pts e).symm y) (e.symm_apply_apply g).symm

variable (P) in
def quotient : (Level.ofEquiv e t p).Quotient (Pts P e) P := ⟨pts e, Equiv.surjective _, fun y _ => congrArg (· • y) (e.symm_apply_apply _).symm,
  fun h => ⟨1, trivial, by simp, by simpa using h⟩, fun _ h _ => by simpa using h⟩

variable [Points G P]

instance : Points G (Pts P e) where
  free := ((map_continuous e.symm).tendsto' 1 1 (by simp)).eventually (LocallyFree.free (P := P)) |>.mono fun g h x k => by simpa using h ((pts e).symm x) k
  nonempty := Points.nonempty G (P := P)
  unbounded x := (tendsto_pts e).frequently ((Points.unbounded ((pts e).symm x)).mono fun _ ⟨g, h⟩ => ⟨e g, (congrArg (· • (pts e).symm x) (e.symm_apply_apply g)).trans h⟩)

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [World L] {C : Curve Ω G P} (v : C.Var) {T : Frame Ω G P} {ι : Type} [Finite ι] {A : Ω.Sub ι} {s δ : ℝ}

abbrev frame (T : Frame Ω G P) := (quotient P e p).frame T

theorem K_about (T : Frame Ω G P) (ψ : Profile G) (y) : (frame e p T).K (ψ.about (pts e y)) = T.K (((Level.ofEquiv e t p).profile ψ).about y) :=
  ((quotient P e p).maps T y).K ψ

theorem over_iff {N y} : (frame e p T).Over N (pts e y) ↔ T.Over N y := by
  simp only [Frame.Over, K_about]; exact ((Level.surjective_ofEquiv e t p).forall (p := fun ψ => N (T.K (ψ.about y)))).symm

def var : ((quotient P e p).curve C).Var where
  const := v.const
  base := pts e v.base
  rich := v.rich
  wide w := let ⟨T, m, l, o⟩ := v.wide (w * _); ⟨_, ⟨T, m, rfl⟩, (le_div_iff₀ (Level.scale_pos _)).2 l, (over_iff e p).2 o⟩
  pt := pts e v.pt
  generic ι _ U ψ X m c := by
    choose T mem eq using fun i => (m i).1
    obtain rfl := funext eq
    have k (y) : Frame.block (fun i => frame e p (T i)) ψ y = Frame.block T (fun i => (Level.ofEquiv e t p).profile (ψ i)) ((pts e).symm y) :=
      congrArg Lin.Sub.pi (funext fun i => K_about e p (T i) (ψ i) _)
    simp only [k]
    exact (v.generic ι T _ X (fun i => ⟨mem i, (over_iff e p).1 (m i).2⟩) c).comp (tendsto_symm e)

theorem mem (m : T ∈ v.frames) : frame e p T ∈ (var e p v).frames := ⟨⟨T, m.1, rfl⟩, (over_iff e p).2 m.2⟩

theorem rational {y} (r : v.Rational y) : (var e p v).Rational (pts e y) := by
  rintro _ ⟨⟨T, m, rfl⟩, o⟩; exact (over_iff e p).2 (r T ⟨m, (over_iff e p).1 o⟩)

def back : (var e p v).Hom v (.ofEquiv e t p) := ⟨(SitedFieldEmbedding.id Ω).toPartialFieldEmb _, id, fun w => let ⟨T, m, l, o⟩ := v.wide (w * _)
  ⟨_, mem e p v ⟨m, o⟩, T, ⟨m, o⟩, (le_div_iff₀ (Level.scale_pos _)).2 l, (quotient P e p).maps T v.pt⟩⟩

theorem profile_profile (ψ) : (Level.ofEquiv e t p).profile ((Level.ofEquiv e.symm t⁻¹ (inv_pos.2 p)).profile ψ) = ψ := by ext; simp [p.ne']

def forth : v.Hom (var e p v) (.ofEquiv e.symm t⁻¹ (inv_pos.2 p)) := ⟨(SitedFieldEmbedding.id Ω).toPartialFieldEmb _, id, fun w => let ⟨T, m, l, o⟩ := v.wide w
  ⟨T, ⟨m, o⟩, _, mem e p v ⟨m, o⟩, l, by
    rw [Level.scale_eq _ (r := (Level.ofEquiv e t p).scale⁻¹) fun ψ => by rw [eq_inv_mul_iff_mul_eq₀ (Level.scale_pos _).ne', ← Level.mass_profile, profile_profile]]
    exact div_eq_inv_mul .., fun ψ => ((K_about e p T _ v.pt).trans (by rw [profile_profile]; rfl)).symm⟩⟩

theorem field_iff : (var e p v).field A ↔ v.field A := ⟨(back e p v).field, (forth e p v).field⟩

theorem val_eq (a : v.field A) (y) : (var e p v).val (pts e y) A = v.val y A := by
  obtain ⟨T, m, l, o⟩ := v.wide 1
  exact ((back e p v).val_eq (y := pts e y) ((SitedFieldEmbedding.id Ω).toPartialFieldEmb _) (fun _ _ _ _ => rfl) (mem e p v ⟨m, o⟩) ⟨m, o⟩ (div_pos (by linarith) (Level.scale_pos _))
    ((quotient P e p).maps T v.pt) ((quotient P e p).maps T y) ((field_iff e p v).2 a)).symm

variable {v} (H : General v L)

def general : General (var e p v) L where
  toMean := ⟨fun f => H.Le fun y => f (pts e y), H.filter.map (pts e), H.le_const, H.le_of_const, H.le_mono, H.le_add, H.le_mul, H.le_closed⟩
  emb := H.emb
  surjective := H.surjective
  le_far := (tendsto_pts e).mono_left H.le_far
  rational := eventually_map.2 (H.rational.mono fun _ => rational e p v)

theorem size_iff : (general e p H).Size A s δ ↔ H.Size A s δ := by
  have k (a : v.field A) (Λ r) : (general e p H).Le ((general e p H).tilt Λ A) r = H.Le (H.tilt Λ A) r :=
    congrArg (H.Le · r) (funext fun y => congrArg (fun X => tiltHt Λ (H.emb X)) (val_eq e p v a y))
  exact ⟨fun h => have a := (field_iff e p v).1 h.field; ⟨a, fun Λ l => k a .. ▸ h.le Λ l⟩, fun h => ⟨(field_iff e p v).2 h.field, fun Λ l => (k h.field ..).mpr (h.le Λ l)⟩⟩

variable {H}

theorem hasShifts (h : H.HasShifts) : (general e p H).HasShifts := by
  obtain ⟨c, s, l, h⟩ := h
  refine ⟨fun y => c ((pts e).symm y), s, l, eventually_map.2 (h.mono fun y ⟨τ, h⟩ => ⟨⟨τ.emb.restrict fun _ _ _ => (field_iff e p v).1, τ.const, fun w => ?_⟩,
    fun ι _ X => ⟨(@h ι _ X).1, fun a => ?_, fun _ _ z => (size_iff e p H).2 ((@h ι _ X).2.2 ((size_iff e p H).1 z))⟩⟩)⟩
  · obtain ⟨T, m, T', m', l, k⟩ := τ.wide (w * (Level.ofEquiv e t p).scale)
    refine ⟨_, mem e p v m, _, mem e p v m', (le_div_iff₀ (Level.scale_pos _)).2 l, by simp [k.width], fun ψ => ?_⟩
    exact (congrArg _ (K_about e p T ψ v.pt)).trans (((k.K _).trans (by simp)).trans (K_about e p T' _ v.pt).symm)
  replace a := (field_iff e p v).1 a
  exact (val_eq e p v (τ.field a) y).trans (((@h ι _ X).2.1 a).trans (val_eq e p v a _).symm)

theorem isTheta {σ ρ Θ} (h : H.IsTheta σ ρ s Θ) : (general e p H).IsTheta (fun g => t⁻¹ * σ (e.symm g)) (fun g => ρ (e.symm g)) s Θ where
  field j := (field_iff e p v).2 (h.field j)
  divisor ε q := (h.divisor.eventually (div_pos q (Level.ofEquiv e.symm t⁻¹ (inv_pos.2 p)).scale_pos) q).mono fun j d => ⟨(field_iff e p v).2 (h.field j), by
    obtain ⟨ψ, ψ', rfl, -⟩ := d.exists_profiles
    convert! d.hom (ρ := forth e p v) ⟨rational e p v v.rational_base, fun _ a => val_eq e p v a _⟩ (h.field j) using 1
    exacts [by ext; simp [mul_sub], (mul_div_cancel₀ _ (Level.scale_pos _).ne').symm]⟩
  values {K} c d ε q := (h.values (c.image (map_continuous e.symm)) (Set.disjoint_left.2 <| Set.forall_mem_image.2 fun g m => notMem_tsupport_iff_eventuallyEq.2 <|
    (((map_continuous e).tendsto' _ g (by simp)).eventually (notMem_tsupport_iff_eventuallyEq.1 (d.notMem_of_mem_left m))).mono (by simp [p.ne'])) ε q).mono
    fun j k u m => (congrArg (fun X => relDisc (H.emb X) _) (val_eq e p v (h.field j) _)).trans_le (k _ ⟨u, m, rfl⟩)
  cauchy ε q := (h.cauchy ε q).mono fun _ => (size_iff e p H).2
  size ε q := (h.size ε q).mono fun _ => (size_iff e p H).2

end Relabel

namespace Base
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var} {φ : Flow v}
  {e : G ≃ₜ* G} {t : ℝ} {p : 0 < t} {γ : v.Hom v (.ofEquiv e t p)}

variable (φ γ) in
structure Flow.IsSymmetry : Prop where
  frame {T} : T ∈ v.frames → ∃ T' ∈ v.frames, (Level.ofEquiv e t p).Maps (γ.emb ·) T v.pt T' v.pt
  comm {s : ℝ} {X : Ω.Sub Unit} : 0 < s → v.field X → γ.emb (φ.emb s X) = φ.emb s (γ.emb X)
  neutral {ι : Type} [Finite ι] {X : Ω.Sub ι} : φ.neutral X → γ.emb X = X
  takes : γ.Takes v.base v.base
  onto {X : Ω.Sub Unit} : v.field X → ∃ Y, v.field Y ∧ γ.emb Y = X

theorem View.maps_relabel (h : View φ) (g : φ.IsSymmetry γ) {s : ℝ} (q : 0 < s) {T} (m : T ∈ v.frames) : ∃ T' ∈ (Relabel.var e p h.var).frames,
    (Level.ofEquiv (.refl G) s q).Maps (fun X => h.hom.emb (γ.emb (φ.emb s X))) T v.pt T' (Relabel.var e p h.var).pt := by
  obtain ⟨U, u, a⟩ := g.frame m
  obtain ⟨V, n, b⟩ := h.exists_frame q u
  refine ⟨_, Relabel.mem e p h.var n, ?_, fun ψ => .trans ?_ (Relabel.K_about e p V _ h.var.pt).symm⟩
  · rw [Level.Quotient.frame_width, b.width, a.width, mul_left_comm, mul_div_cancel_left₀ _ (Level.scale_pos _).ne']
  · rw [g.comm q (v.field_K m ψ), a.K, b.K]; congr 2; ext; simp [mul_left_comm]

@[reducible] def View.relabel (h : View φ) (g : φ.IsSymmetry γ) : View φ where
  height := Relabel.general e p h.height
  hom := ⟨h.hom.emb.comp γ.emb fun _ _ _ => γ.field, fun c => h.hom.const (γ.const c), fun w => by
    obtain ⟨T, m, l, o⟩ := v.wide w
    obtain ⟨U, u, k⟩ := h.maps_relabel g one_pos ⟨m, o⟩
    refine ⟨T, ⟨m, o⟩, U, u, l, by rw [k.width, Level.scale_ofEquiv _ _ _ (.id _), Level.scale_refl], fun ψ => ?_⟩
    exact (congrArg (fun X => h.hom.emb (γ.emb X)) (φ.emb_one (v.field_K ⟨m, o⟩ ψ))).symm.trans (k.K ψ)⟩
  neutral n := (congrArg (fun X => Neutral (h.height.emb (h.hom.emb X))) (g.neutral n)).mpr (h.neutral n)
  exists_frame q _ := h.maps_relabel g q

end Base

open 𝔸 Matrix

variable {n : ℕ} {Ω L : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [World L] {P : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P] {C : Curve Ω (FarGroup n) P}
  {v : C.Var} {φ : Base.Flow v} {e : FarGroup n ≃ₜ* FarGroup n} {t : ℝ} {p : 0 < t} {g : GL (Fin n) 𝔸}

theorem Relabel.hasThetas {H : General v L} {ρ} (h : H.HasThetas ρ) (eq : ∀ u, e.symm (shift u) = shift (g.1 *ᵥ u)) :
    (general e p H).HasThetas fun φ => ρ (t • g • φ) where
  shifts := hasShifts e p h.shifts
  absorbs {N} z := by
    obtain ⟨M, z, l⟩ := (divisible_ne_zero.and (eventually_subset_lattice ((isCompact_lattice (ι := Fin n) (q := (N : ℚ)⁻¹)).image
      (f := fun y => finite (g.1 *ᵥ 𝔸.vec 0 y)) (by fun_prop)))).exists
    obtain ⟨c, k, a⟩ := h.absorbs z
    refine ⟨max c 0 * (1 + ‖realMap g.1‖) ^ k, k, fun u m f s pos le => ?_⟩
    have b := a (g.1 *ᵥ u) (l _ ⟨_, m, by ext; simp [finite, mulVec, dotProduct, Prod.snd_sum, 𝔸.vec]⟩) (f := fun y => f (pts e y)) (fun _ => pos _) le
    rw [← eq] at b
    refine Mean.Le.trans (M := H.toMean) b (mul_le_mul_of_nonneg_right ?_ (le.nonneg pos))
    rw [mul_assoc, ← mul_pow, real_mulVec]; gcongr; simp
    nlinarith [(realMap g.1).le_opNorm (real u), norm_nonneg (realMap g.1), norm_nonneg (real u)]
  theta {σ} c z := by
    obtain ⟨s, h⟩ := h.theta (σ := t • g • σ) ((c.comp_homeomorph (𝔸.mulEquiv g⁻¹).toHomeomorph).comp_left (g := (t * ·)) (mul_zero t))
      ((MeasureTheory.integral_smul t _).trans (by rw [Test.integral_act, z]; simp))
    refine ⟨s, fun r q => (h r q).imp fun Θ h => ?_⟩
    convert isTheta e p h using 2 with u u <;> obtain ⟨u, rfl⟩ := shift.surjective u
    · simp [eq, mul_left_comm r, p.ne']
    · congr 1; ext x; simp [eq, mulVec_add, mul_left_comm]

@[reducible] def Lens.relabel (h : Lens φ) {γ : v.Hom v (.ofEquiv e t p)} (s : φ.IsSymmetry γ) (eq : ∀ u, e.symm (shift u) = shift (g.1 *ᵥ u)) (f : Operator n)
    (act : ∀ φ, f φ = t • g • φ) : Lens φ where
  toView := h.toView.relabel s
  ρ := h.ρ.comp f
  thetas := (congrArg _ (funext fun φ => congrArg h.ρ.rho (act φ))).mpr (Relabel.hasThetas h.thetas eq)
  free _ _ k := e.symm.injective (h.free k)
  takes := ⟨Relabel.rational e p _ h.takes.rational, fun A a => (Relabel.val_eq e p _ (h.hom.field (γ.field a)) _).trans
    ((h.takes.val_eq _ (γ.field a)).trans (congrArg _ (s.takes.val_eq A a)))⟩
  tame X a ε q := by
    obtain ⟨Y, c, d, k⟩ := h.tame _ (γ.field a) ε q
    obtain ⟨Y, y, rfl⟩ := s.onto k.bdl.1
    exact ⟨Y, c, γ.emb.dist_eq y a ▸ d, (γ.subbundle_emb_iff y).1 k.bdl, fun q => (Relabel.size_iff e p _).2 (show h.height.Size (h.hom.emb (γ.emb _)) .. from s.comm q y ▸ k.size q)⟩

end Grand
