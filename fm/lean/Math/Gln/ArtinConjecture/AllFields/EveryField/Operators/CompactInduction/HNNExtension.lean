import Gln.ArtinConjecture.AllFields.EveryField.Operators.CompactInduction.Telescopes
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactSection
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Op.Th
open Function Topology
variable {G R W Y X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup Y] [Module R Y]
  {Q : Subgroup G} (σ : Representation R Q W) (H : Subgroup Q)

structure Mem (f : G → W) : Prop where
  eqv : ∀ q ∈ H, ∀ g, σ q (f (g * q)) = f g
  lc : IsLocallyConstant f
  cpt : ∃ C, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ q ∈ H, g * q.1 ∈ C

def fns : Submodule R (G → W) where
  carrier := {f | Mem σ H f}
  zero_mem' := ⟨by simp, .zero, ∅, by simp⟩
  add_mem' {f f'} := fun ⟨a, b, C, c, s⟩ ⟨a', b', C', c', s'⟩ => ⟨fun q m g => by simp [a q m, a' q m], b.add b', _, c.union c', fun g n =>
    (support_add f f' n).elim (fun n => (s g n).imp fun _ => .imp_right .inl) fun n => (s' g n).imp fun _ => .imp_right .inr⟩
  smul_mem' r f := fun ⟨a, b, C, c, s⟩ => ⟨fun q m g => by simp [a q m], b.comp (r • ·), C, c, fun g n => s g fun z => n (by simp [z])⟩

def rep : Representation R G (fns σ H) where
  toFun x := (LinearMap.funLeft R W (x⁻¹ * ·)).restrict fun f ⟨a, b, C, c, s⟩ => ⟨fun q m g => by simpa [mul_assoc] using a q m (x⁻¹ * g),
    b.comp_continuous (continuous_const_mul _), _, c.image (continuous_const_mul x), fun g n => (s _ n).imp fun q => .imp_right fun m => ⟨_, m, by simp [mul_assoc]⟩⟩
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (by simp))
  map_mul' _ _ := LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (by simp [mul_assoc]))

@[simp] theorem rep_apply (x f g) : (rep σ H x f).1 g = f.1 (x⁻¹ * g) := rfl

def loc (f : G → W) (g : G) (x : Q ⧸ H) : W := σ x.out (f (g * x.out))

def hk (t : Q) (f : G → W) (g : G) : W := ∑ᶠ x ∈ {x : Q ⧸ H | ∃ h ∈ H, x = ↑(h * t)}, loc σ H f g x

variable (X) in
def chn [MulAction Q X] : Representation R Q (X →₀ W) where
  toFun q := Finsupp.lmapDomain W R (q • ·) ∘ₗ Finsupp.mapRange.linearMap (σ q)
  map_one' := by ext : 2; simp
  map_mul' _ _ := by ext : 2; simp [mul_smul]

@[simp] theorem chn_single_eq_single_smul [MulAction Q X] (q x w) : chn X σ q (.single x w) = .single (q • x) (σ q w) := by simp [chn]
theorem chn_apply_smul [MulAction Q X] (q v x) : chn X σ q v (q • x) = σ q (v x) := Finsupp.mapDomain_apply_of_injective (MulAction.injective q) _ x

variable {σ H} {f : G → W}

theorem finite_image {f : G → X} (lc : IsLocallyConstant f) {C} (c : IsCompact C) : (f '' C).Finite := by
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  exact (c.image lc.continuous).finite_of_discrete

theorem Mem.smooth (h : Mem σ H f) : ∀ᶠ x in 𝓝 1, ∀ g, f (x * g) = f g := by
  obtain ⟨a, b, C, c, s⟩ := h
  have h1 : ∀ᶠ x in 𝓝 (1 : G), ∀ g ∈ C, f (x * g) = f g := c.eventually_forall_of_forall_eventually fun g _ => by
    filter_upwards [(b.comp_continuous continuous_mul).eventually_eq (1, g), (b.comp_continuous continuous_snd).eventually_eq ((1 : G), g)]
    simp +contextual
  have h2 : ∀ᶠ x in 𝓝 (1 : G), ∀ g, f g ≠ 0 → f (x * g) = f g := h1.mono fun x hx g n => by
    obtain ⟨q, m, k⟩ := s g n
    rw [← a q m, mul_assoc, hx _ k, a q m]
  filter_upwards [h2, (continuous_inv.tendsto' (1 : G) 1 inv_one).eventually h2] with x p q g
  by_contra n
  exact n (p g fun z => n (by simpa using (q (x * g) (z ▸ n)).symm))

theorem Mem.right (h : Mem σ H f) : ∃ V ∈ 𝓝 (1 : G), ∀ x, (∀ q ∈ H, q.1⁻¹ * x * q.1 ∈ V) → ∀ g, f (g * x) = f g := by
  obtain ⟨a, b, C, c, s⟩ := h
  have h1 : ∀ᶠ x in 𝓝 (1 : G), ∀ g ∈ C, f (g * x) = f g := c.eventually_forall_of_forall_eventually fun g _ => by
    filter_upwards [(b.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (1, g), (b.comp_continuous continuous_snd).eventually_eq ((1 : G), g)]
    simp +contextual
  have h2 (x) (hx : ∀ q ∈ H, ∀ g ∈ C, f (g * (q.1⁻¹ * x * q.1)) = f g) (g) (n : f g ≠ 0) : f (g * x) = f g := by
    obtain ⟨q, m, k⟩ := s g n
    rw [← a q m, ← a q m g, ← hx q m _ k]; simp [mul_assoc]
  refine ⟨_, h1.and ((continuous_inv.tendsto' (1 : G) 1 inv_one).eventually h1), fun x hx g => by_contra fun n => ?_⟩
  refine n (h2 x (fun q m => (hx q m).1) g fun z => n ?_)
  simpa using (h2 x⁻¹ (fun q m => by simpa [mul_assoc] using (hx q m).2) (g * x) (z ▸ n)).symm

theorem Mem.loc_mk (h : Mem σ H f) (g) (q : Q) : loc σ H f g q = σ q (f (g * q)) := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul H q
  simp [loc, e, ← mul_assoc, h.eqv k k.2]

theorem exists_stages (cl : IsClosed (Q : Set G)) (op : IsOpen (H : Set Q)) :
    ∃ e : fns σ H ≃ₗ[R] fns (chn (Q ⧸ H) σ) ⊤, ∀ f g x, (e f).1 g x = loc σ H f g x := by
  have ap (F : fns (chn (Q ⧸ H) σ) ⊤) (g) (q : Q) : F.1 g q = σ q (F.1 (g * q) (1 : Q)) := by
    rw [← chn_apply_smul, F.2.eqv q trivial]; simp
  have mem (F : fns (chn (Q ⧸ H) σ) ⊤) : Mem σ H fun g => F.1 g (1 : Q) := by
    obtain ⟨C, c, s⟩ := F.2.cpt
    refine ⟨fun q m g => (ap ..).symm.trans (congrArg _ (QuotientGroup.eq.2 (by simpa))), F.2.lc.comp (· ((1 : Q) : Q ⧸ H)), _,
      c.mul ((((finite_image F.2.lc c).biUnion fun v _ => v.support.finite_toSet).image fun x => x.out.1).isCompact), fun g n => ?_⟩
    obtain ⟨q, -, m⟩ := s g fun z => n (by simp [z])
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul H q⁻¹
    refine ⟨k, k.2, _, m, _, ⟨(q⁻¹ : Q), Set.mem_biUnion ⟨_, m, rfl⟩ (Finsupp.mem_support_iff.2 fun z => n ?_), rfl⟩, by simp [e, mul_assoc]⟩
    rw [ap] at z; simpa using congrArg (σ q) z
  let L : fns (chn (Q ⧸ H) σ) ⊤ →ₗ[R] fns σ H := ⟨⟨fun F => ⟨_, mem F⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have key (F : fns (chn (Q ⧸ H) σ) ⊤) (g x) : F.1 g x = loc σ H (L F) g x := (congrArg _ x.out_eq'.symm).trans (ap F g x.out)
  suffices bij : Bijective L from ⟨(LinearEquiv.ofBijective L bij).symm, fun f g x => by rw [key]; simp⟩
  refine ⟨fun F F' e => by ext g x; rw [key, key, e], fun ⟨f, (h : Mem σ H f)⟩ => ?_⟩
  obtain ⟨C, c, s⟩ := h.cpt
  have := QuotientGroup.discreteTopology op
  have this (g) : ∃ v : Q ⧸ H →₀ W, ∀ q : Q, v q = σ q (f (g * q)) := by
    refine ⟨.ofSupportFinite (loc σ H f g) ?_, h.loc_mk g⟩
    refine ((((Homeomorph.mulLeft g).isClosedEmbedding.comp cl.isClosedEmbedding_subtypeVal).isCompact_preimage c).image
      (QuotientGroup.continuous_mk (N := H))).finite_of_discrete.subset fun x n => ?_
    obtain ⟨q, m, k⟩ := s (g * x.out) fun z => n (by simp [loc, z])
    exact ⟨x.out * q, by rw [mul_assoc] at k; exact k, (QuotientGroup.mk_mul_of_mem _ m).trans x.out_eq'⟩
  choose F e using this
  refine ⟨⟨F, fun q _ g => Finsupp.ext ((MulAction.surjective q).forall.2 (QuotientGroup.forall_mk.2 fun x => ?_)),
    ArtinAllFields.Cx.Ind.lc_of_smooth (h.smooth.mono fun x k g => Finsupp.ext (QuotientGroup.forall_mk.2 fun q => by rw [e, e, mul_assoc, k])), C, c, fun g n => ?_⟩,
    Subtype.ext (funext fun g => (e g 1).trans (by simp))⟩
  · rw [chn_apply_smul]; simp [e, mul_assoc]
  · obtain ⟨x, n⟩ := QuotientGroup.exists_mk.1 (Finsupp.ne_iff.1 n)
    obtain ⟨q, -, k⟩ := s (g * x) fun z => n (by simp [e, z])
    exact ⟨x * q, trivial, by rw [mul_assoc] at k; exact k⟩

theorem isLocallyConstant_chn (sm : ∀ᶠ q in 𝓝 1, σ q = 1) (op : IsOpen (H : Set Q)) (v) : IsLocallyConstant (chn (Q ⧸ H) σ · v) := by
  have := QuotientGroup.discreteTopology op
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]; exact .const _
  | add x y a b => simp only [map_add]; exact a.add b
  | single x w =>
    simp only [chn_single_eq_single_smul]
    exact ((IsLocallyConstant.iff_continuous fun q : Q => q • x).2 (continuous_id.smul continuous_const)).comp₂
      (ArtinAllFields.Cx.Ind.lc_of_smooth (f := (σ · w)) (sm.mono fun q e a => by simp [e])) _

theorem exists_map {l : G → Q} (c : Continuous l) (mul : ∀ g (q : Q), l (g * q) = l g * q) {σ' : Representation R Q Y}
    (lc : ∀ v, IsLocallyConstant (σ · v)) (lc' : ∀ v, IsLocallyConstant (σ' · v)) (s : W →ₗ[R] Y) :
    ∃ S : fns σ ⊤ →ₗ[R] fns σ' ⊤, ∀ F g, σ' (l g) ((S F).1 g) = s (σ (l g) (F.1 g)) := by
  refine ⟨(LinearMap.pi fun g => σ' (l g)⁻¹ ∘ₗ s ∘ₗ σ (l g) ∘ₗ .proj g).restrict fun F ⟨a, b, C, k, z⟩ =>
    ⟨fun q m g => by simp [mul, a q m], ?_, C, k, fun g n => z g fun e => n (by simp [e])⟩, fun F g => σ'.self_inv_apply _ _⟩
  exact Sh.Par.lc_apply (F := fun g => σ' (l g)⁻¹) (fun v => (lc' v).comp_continuous c.inv)
    ((Sh.Par.lc_apply (F := fun g => σ (l g)) (fun v => (lc v).comp_continuous c) b).comp s)

structure AscendingHNNTelescope (H H' : Subgroup Q) (t : Q) : Prop where
  le : H ≤ H'
  mem : t ∈ H'
  up : ∀ q ∈ H, t * q * t⁻¹ ∈ H
  gen : ∀ q ∈ H', ∃ (z : ℤ) (n : ℕ), t ^ n * (q * t ^ z) * (t ^ n)⁻¹ ∈ H
  ht : ∃ h : Q →* Multiplicative ℤ, (∀ q ∈ H, h q = 1) ∧ h t ≠ 1

variable {H' : Subgroup Q} {t : Q}

theorem AscendingHNNTelescope.forest (h : AscendingHNNTelescope H H' t) : ∃ φ : Q ⧸ H → Q ⧸ H, (∀ n (q : Q), φ^[n] q = ↑(q * (t ^ n)⁻¹)) ∧
    IsTelescope₂ (Finsupp.lmapDomain W R φ) (Finsupp.lmapDomain W R (Subgroup.quotientMapOfLE h.le)) := by
  obtain ⟨φ, e⟩ : ∃ φ : Q ⧸ H → Q ⧸ H, ∀ q : Q, φ q = ↑(q * t⁻¹) := ⟨fun x => ↑(x.out * t⁻¹), fun q => by
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul H q
    exact (QuotientGroup.eq.2 (by simpa [e, mul_assoc] using h.up k k.2)).symm⟩
  have it (n) (q : Q) : φ^[n] q = ↑(q * (t ^ n)⁻¹) := by
    induction n generalizing q with
    | zero => simp
    | succ n ih => simp [e, ih, pow_succ, mul_assoc]
  obtain ⟨c, ker, ne⟩ := h.ht
  have out (q : Q) : c (q : Q ⧸ H).out = c q := by
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul H q
    simp [e, ker k k.2]
  refine ⟨φ, it, isTelescope_forest _ _ (QuotientGroup.forall_mk.2 fun q => ⟨q, rfl⟩) (QuotientGroup.forall_mk.2 fun q => ?_)
    (QuotientGroup.forall_mk.2 fun x => QuotientGroup.forall_mk.2 fun y k => ?_) (fun x => -(c x.out).toAdd * (c t).toAdd) (QuotientGroup.forall_mk.2 fun q => ?_)⟩
  · rw [e]; exact QuotientGroup.mk_mul_of_mem _ (inv_mem h.mem)
  · obtain ⟨z, n, m⟩ := h.gen (x⁻¹ * y) (QuotientGroup.eq.1 k)
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, z = a - b := ⟨z.toNat, (-z).toNat, by omega⟩
    have : φ^[n] x = ↑(y * t ^ (a - b : ℤ) * (t ^ n)⁻¹) := by rw [it, QuotientGroup.eq]; simpa [mul_assoc] using m
    refine ⟨a + n, b + n, ?_⟩
    rw [iterate_add_apply, this, it, it]; congr 1; group
  · have := mul_self_pos.2 (show (c t).toAdd ≠ 0 from ne)
    simp only [e, out, map_mul, map_inv, toAdd_mul, toAdd_inv]; linarith

set_option maxHeartbeats 600000 in
theorem AscendingHNNTelescope.tel (h : AscendingHNNTelescope H H' t) {s} (sec : ArtinAllFields.Cx.Ind.IsSec Q s) (cl : IsClosed (Q : Set G)) (op : IsOpen (H : Set Q)) (sm : ∀ᶠ q in 𝓝 1, σ q = 1) :
    ∃ (U : Module.End R (fns σ H)) (Φ : fns σ H →ₗ[R] fns σ H'), IsTelescope₂ U Φ ∧ (∀ g a, U (rep σ H g a) = rep σ H g (U a)) ∧
      (∀ g a, Φ (rep σ H g a) = rep σ H' g (Φ a)) ∧ ∀ n f, ((U ^ n) f).1 = hk σ H (t ^ n) f := by
  obtain ⟨l, c, mul⟩ : ∃ l : G → Q, Continuous l ∧ ∀ g (q : Q), l (g * q) = l g * q :=
    ⟨fun a => ⟨_, sec.mem a⟩, (sec.cont.inv.mul continuous_id).subtype_mk _, fun g q => by simp [Subtype.ext_iff, sec.inv g _ q.2, mul_assoc]⟩
  have op' := Subgroup.isOpen_mono h.le op
  choose e he using fun H => exists_stages (σ := σ) (H := H) cl
  obtain ⟨E, hE⟩ : ∃ E : ∀ H : Subgroup Q, IsOpen (H : Set Q) → G → fns σ H →ₗ[R] Q ⧸ H →₀ W, ∀ H o g f, E H o g f = chn _ σ (l g) ((e H o f).1 g) :=
    ⟨fun H o g => chn _ σ (l g) ∘ₗ LinearMap.proj g ∘ₗ (fns (chn (Q ⧸ H) σ) ⊤).subtype ∘ₗ (e H o).toLinearMap, fun _ _ _ _ => rfl⟩
  have inj {H} (o) {f f'} (k : ∀ g, (e H o f).1 g = (e H o f').1 g) : f = f' := (e H o).injective (Subtype.ext (funext k))
  have inj' {H} (o) {f f'} (k : ∀ g, E H o g f = E H o g f') : f = f' := inj o fun g => ((chn _ σ).apply_bijective (l g)).1 (by rw [← hE, ← hE, k])
  have ex {H H' : Subgroup Q} (o o') (s : (Q ⧸ H →₀ W) →ₗ[R] Q ⧸ H' →₀ W) : ∃ S : fns σ H →ₗ[R] fns σ H', ∀ g f, E H' o' g (S f) = s (E H o g f) := by
    obtain ⟨S, k⟩ := exists_map c mul (isLocallyConstant_chn sm o) (isLocallyConstant_chn sm o') s
    exact ⟨(e H' o').symm.toLinearMap ∘ₗ S ∘ₗ (e H o).toLinearMap, fun g f => by simp [hE, k]⟩
  have left {H} (o x f g) : (e H o (rep σ H x f)).1 g = (e H o f).1 (x⁻¹ * g) := by ext; simp [he, loc, mul_assoc]
  have dom {H H' : Subgroup Q} {o o'} {φ : Q ⧸ H → Q ⧸ H'} {g f f'} (k : E H' o' g f' = Finsupp.lmapDomain W R φ (E H o g f))
      (eqv : ∀ (q : Q) x, φ (q • x) = q • φ x) : (e H' o' f').1 g = ((e H o f).1 g).mapDomain φ := by
    refine ((chn _ σ).apply_bijective (l g)).1 ?_
    have : Finsupp.lmapDomain W R φ ∘ₗ chn _ σ (l g) = chn _ σ (l g) ∘ₗ Finsupp.lmapDomain W R φ := by ext : 2; simp [eqv]
    rw [← hE, k, hE]; exact LinearMap.congr_fun this _
  obtain ⟨φ, it, r₀, s₀, e₁, e₂, e₃⟩ := h.forest (R := R) (W := W)
  obtain ⟨U, hU⟩ := ex op op (Finsupp.lmapDomain W R φ)
  obtain ⟨Φ, hΦ⟩ := ex op op' (Finsupp.lmapDomain W R (Subgroup.quotientMapOfLE h.le))
  obtain ⟨r, hr⟩ := ex op op r₀
  obtain ⟨s, hs⟩ := ex op' op s₀
  have dU (g f) := dom (hU g f) fun q => QuotientGroup.forall_mk.2 fun x => by simp [show ∀ q : Q, φ q = _ from it 1, mul_assoc]
  have dΦ (g f) := dom (hΦ g f) fun q => QuotientGroup.forall_mk.2 fun x => rfl
  refine ⟨U, Φ, ⟨r, s, fun a => inj' op fun g => by rw [hr, map_sub, hU, e₁], fun v => inj' op' fun g => by rw [hΦ, hs, e₂],
    fun a => inj' op fun g => by rw [map_add, map_sub, hU, hr, hs, hΦ, e₃]⟩, fun x a => inj op fun g => by rw [dU, left, left, dU],
    fun x a => inj op' fun g => by rw [dΦ, left, left, dΦ], fun n f => funext fun g => ?_⟩
  have : (e H op ((U ^ n) f)).1 g = ((e H op f).1 g).mapDomain φ^[n] := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, dU, ih, iterate_succ', Finsupp.mapDomain_comp]
  have fib : ∀ x, (∃ h ∈ H, x = ((h * t ^ n : Q) : Q ⧸ H)) ↔ φ^[n] x = (1 : Q) := QuotientGroup.forall_mk.2 fun q =>
    ⟨fun ⟨h, m, k⟩ => by simpa [k, it, QuotientGroup.eq], fun k => ⟨q * (t ^ n)⁻¹, by simpa [it, QuotientGroup.eq] using k.symm, by simp⟩⟩
  refine .trans (by rw [he, Mem.loc_mk ((U ^ n) f).2]; simp) ((DFunLike.congr_fun this ((1 : Q) : Q ⧸ H)).trans ?_)
  simp only [hk, fib, ← he H op]
  generalize (e H op f).1 g = v
  rw [Finsupp.mapDomain, Finsupp.sum_apply, finsum_cond_eq_sum_of_cond_iff (t := {x ∈ v.support | φ^[n] x = (1 : Q)}) _ fun n => by simp [n]]
  simp [Finsupp.sum, Finset.sum_filter, Finsupp.single_apply]

end ArtinAllFields.EF.Op.Th
