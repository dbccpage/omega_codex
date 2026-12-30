import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Inflation.DirectLimit
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.Frame
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bounds.Basic
noncomputable section
namespace ArtinSoluble.R
open DiscreteCohomology Setting
variable {p : ℕ} [Fact p.Prime] {D : Setting p} [D.Strict] {A : Type} [CommRing A] {T : D.Tower} {lam : ℤ_[p]ˣ}

namespace Setting.Tower
def dir (T : D.Tower) {n : ℕ} : Dir (D.Adm n) where
  set := {L : D.Adm n | ∀ w : Place p, w ∈ T.Φ → w.Unram D.K.toSubgroup L.L.U.toSubgroup}
  nonempty := let ⟨B, h, _⟩ := exists_bot { T with n := n }; ⟨⟨B, B, h.bottom.hasBottom⟩, h.unram⟩
  directed {L L'} h h' := ⟨L ⊔ L', fun w hw _ hg => ⟨h w hw hg, h' w hw hg⟩, le_sup_left, le_sup_right⟩

theorem mem_dir {L : D.Adm T.n} : L ∈ T.dir.set ↔ T.Mem L.L := (mem_iff.trans (and_iff_right L.adm)).symm
abbrev Over.adm {B L : D.Layer} (h : T.Over B L) : D.Adm T.n := ⟨L, B, h.hasBottom⟩
abbrev Bot.adm {B : D.Layer} (h : T.Bot B) : D.Adm T.n := h.over.adm
theorem Over.mem_dir {B : D.Layer} {L : D.Adm T.n} (h : T.Over B L.L) : L ∈ T.dir.set := Tower.mem_dir.2 h.mem
theorem Over.le' {B L : D.Adm T.n} (h : T.Over B.L L.L) : B ≤ L := h.le
theorem Over.sup {B : D.Layer} {L L' : D.Adm T.n} (h : T.Over B L.L) (h' : T.Over B L'.L) : T.Over B (L ⊔ L').L := by
  have := h.inf h'; rwa [inf_idem] at this

theorem Bot.exists_ge {B : D.Layer} (hB : T.Bot B) {L : D.Adm T.n} (hL : L ∈ T.dir.set) :
    ∃ B' L' : D.Adm T.n, T.Ext (pPlaces p) B B'.L ∧ T.Over B'.L L'.L ∧ L ≤ L' :=
  let ⟨_, e, o⟩ := (mem_dir.1 hL).exists_over hB
  ⟨e.bot.adm, o.adm, e, o, Adm.le_def.2 inf_le_left⟩
end Setting.Tower

structure Cplx.ModP {G : Type} [Group G] (F : Frame G) (p : ℕ) (X : Cplx A G F.ι) : Prop where
  fix0 : ∀ L, ∀ g ∈ F.grp L, ∀ x, X.C0.ρ L g x = x
  fix1 : ∀ L, ∀ g ∈ F.grp L, ∀ x, X.C1.ρ L g x = x
  tors0 : ∀ L (x : X.C0.obj L), p • x = 0
  tors1 : ∀ L (x : X.C1.obj L), p • x = 0
  desc0 : X.C0.Descends F
  desc1 : X.C1.Descends F
  desc2 : X.C2.Descends F

theorem Sys.tensor_kills {G ι E : Type} [Group G] [Preorder ι] [AddCommGroup E] [Module A E] (M : Sys A G ι) {𝔫 : Ideal A}
    (hE : Module.IsTorsionBySet A E 𝔫) {a : A} (ha : a ∈ 𝔫) (L) (x : (M.tensor E).obj L) : a • x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m e => rw [← TensorProduct.tmul_smul, @hE e ⟨a, ha⟩, TensorProduct.tmul_zero]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

theorem Bounds.torsion_quot (𝔫 : Ideal A) : Module.IsTorsionBySet A (A ⧸ 𝔫) 𝔫 :=
  (Module.isTorsionBySet_quotient_iff _ _).2 fun x _ h => 𝔫.mul_mem_right x h

theorem Cplx.Good.tensor_modP_of_isTorsionBySet {G E : Type} [Group G] [AddCommGroup E] [Module A E] {F : Frame G} {X : Cplx A G F.ι} {𝔫 : Ideal A}
    (h : X.Good F 𝔫) {p : ℕ} (hp : (p : A) ∈ 𝔫) (hE : Module.IsTorsionBySet A E 𝔫) : (X.tensor E).ModP F p := by
  have f {M : Sys A G F.ι} (h : M.Good F 𝔫) (L g) (hg : g ∈ F.grp L) (x) : (M.tensor E).ρ L g x = x := by
    change (M.ρ L g).rTensor E x = x
    rw [show M.ρ L g = .id from LinearMap.ext (h.fix L g hg)]; simp
  have t (M : Sys A G F.ι) (L) (x : (M.tensor E).obj L) : p • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul A]; exact M.tensor_kills hE hp L x
  exact ⟨f h.g0, f h.g1, t _, t _, h.g0.descends E hE, h.g1.descends E hE, h.g2.descends E hE⟩

theorem Sys.Hom.ker_inv {G : Type} [Group G] {F : Frame G} {M N : Sys A G F.ι} (f : M.Hom N) (hM : M.Descends F)
    (hN : N.Descends F) {B L} (l : B ≤ L) (b : F.Bot B L) (x : f.ker.obj L) (hx : ∀ g ∈ F.grp B, f.ker.ρ L g x = x) :
    ∃ y, f.ker.res l y = x := by
  obtain ⟨y, hy⟩ := hM.inv l b x.1 fun g hg => congrArg Subtype.val (hx g hg)
  exact ⟨⟨y, hN.inj l b (by rw [← f.app_res, hy, map_zero]; exact x.2)⟩, Subtype.ext hy⟩

theorem Sys.isModule_lim (M : Sys A D.GK (D.Adm T.n)) (fix : ∀ L : D.Adm T.n, ∀ g ∈ L.L.sub, ∀ x, M.ρ L g x = x)
    {k : ℕ} (tors : ∀ L (x : M.obj L), p ^ k • x = 0) : T.IsModule (M.limρ T.dir) :=
  ⟨fun v => Sys.lim_induction v fun L _ x => ⟨k, by rw [← map_nsmul, tors, map_zero]⟩,
    fun v => Sys.lim_induction v fun L hL x => ⟨L.L, Tower.mem_dir.1 hL, fun g hg => by rw [M.limρ_of hL, fix L g hg]⟩⟩

namespace Cplx

def RestrictionInjectiveOnH0 {G ι : Type} [Group G] [Preorder ι] (X : Cplx A G ι) : Prop := ∀ ⦃L L'⦄ (l : L ≤ L'), Function.Injective (X.d0.ker.res l)

theorem RestrictionInjectiveOnH0.of_injective {G ι : Type} [Group G] [Preorder ι] {X : Cplx A G ι} (h : X.RestrictionInjectiveOnH0) {T : Dir ι} {L} (hL : L ∈ T.set) :
    Function.Injective (X.d0.ker.of T L) := (injective_iff_map_eq_zero _).2 fun _ hx =>
  let ⟨_, _, l, e⟩ := (X.d0.ker.of_eq_zero hL).1 hx
  h l (e.trans (map_zero _).symm)

theorem ModP.inj0 {n : ℕ} {X : Cplx A D.GK (D.Adm n)} (hX : X.ModP (D.frame n lam) p) {k Ω : Type} [AddCommGroup k] [Module A k]
    {act : D.GK → Ω → Ω} {dom : Ω → Prop} {ok} (t : Realises (D.frame n lam) X.d0.ker (fun _ x => x = 0) k act (fun _ => dom) ok) :
    X.RestrictionInjectiveOnH0 := by
  intro L L' l
  refine (injective_iff_map_eq_zero _).2 fun x hx => by_contra fun h0 => ?_
  obtain ⟨B, hB⟩ := L.adm
  obtain ⟨B', hB'⟩ := L'.adm
  obtain ⟨a, ha, ha0, hfix⟩ := Bounds.exists_fixed (ρ := X.d0.ker.ρ L) (L := L.L) (fun v => Subtype.ext (hX.tors0 L v.1)) B
    (LinearMap.ker (X.d0.ker.res l)) (fun g _ v (hv : _ = _) => by rw [LinearMap.mem_ker, X.d0.ker.res_ρ, hv, map_zero]) hx h0
    fun g hg => Subtype.ext (hX.fix0 L g hg x.1)
  have hB'' := hB.inf hB'
  rw [inf_eq_right.2 (Adm.le_def.1 l)] at hB''
  let b : D.Adm n := ⟨B, B, hB.bottom.hasBottom⟩
  let b' : D.Adm n := ⟨B ⊓ B', _, hB''.bottom.hasBottom⟩
  have bb : b ≤ b' := Adm.le_def.2 inf_le_left
  obtain ⟨y, rfl⟩ := X.d0.ker_inv (F := D.frame n lam) hX.desc0 hX.desc1 (B := b) hB.le hB a hfix
  have : X.d0.ker.res bb y = 0 := Subtype.ext (hX.desc0.inj (B := b') (L := L') hB''.le hB''
    (((X.C0.res_res _ _ _).trans ((X.C0.res_res _ _ _).symm.trans (congrArg Subtype.val ha))).trans (map_zero _).symm))
  refine ha0 ?_
  rw [(t.null_iff (B := b) hB.bottom.hasBottom y).2 fun ω hω => by
    rw [← t.j_res bb hB.bottom.hasBottom hB''.bottom.hasBottom y ω hω, this, map_zero]; rfl, map_zero]

variable {X Y : Cplx A D.GK (D.Adm T.n)} {B B' L L' : D.Adm T.n} {h h' : D.GK → X.V T.dir} {z z' : X.d1.ker.obj B}

theorem ModP.isModule (hX : X.ModP (D.frame T.n lam) p) : T.IsModule (X.ρV T.dir) :=
  Sys.isModule_lim _ (fun L g hg x => Subtype.ext (hX.fix0 L g hg x.1)) (k := 1) fun L x => by
    rw [pow_one]; exact Subtype.ext (hX.tors0 L x.1)

theorem ModP.of_mem_Z0 (hX : X.ModP (D.frame T.n lam) p) (hL : L ∈ T.dir.set) (x) :
    X.d0.ker.of T.dir L x ∈ Z0 (X.ρV T.dir) L.L.U := fun g hg =>
  (X.d0.ker.limρ_of hL g x).trans (congrArg _ (Subtype.ext (hX.fix0 L g hg x.1)))

theorem ModP.exists_of_Z0 (hX : X.ModP (D.frame T.n lam) p) (hi : X.RestrictionInjectiveOnH0) {B : D.Layer} (hB : T.Bot B) {v}
    (hv : v ∈ Z0 (X.ρV T.dir) B.U) : ∃ B' : D.Adm T.n, T.Ext (pPlaces p) B B'.L ∧ ∃ x, X.d0.ker.of T.dir B' x = v := by
  obtain ⟨L, hL, x, rfl⟩ := X.d0.ker.exists_of v
  obtain ⟨B', L', e, o, l⟩ := hB.exists_ge hL
  rw [← X.d0.ker.of_res hL o.mem_dir l] at hv ⊢
  obtain ⟨y, hy⟩ := X.d0.ker_inv (F := D.frame T.n lam) hX.desc0 hX.desc1 o.le' o.hasBottom (X.d0.ker.res l x) fun g hg =>
    hi.of_injective o.mem_dir ((X.d0.ker.limρ_of o.mem_dir g _).symm.trans (hv g (e.le hg)))
  exact ⟨B', e, y, by rw [← hy, X.d0.ker.of_res e.bot.over.mem_dir o.mem_dir]⟩

def InflAt (o : T.Over B.L L.L) (h : D.GK → X.V T.dir) (z : X.d1.ker.obj B) : Prop :=
  ∃ a : X.C0.obj L, X.d0.app L a = X.C1.res o.le' z.1 ∧
    ∀ g : D.GK, (g : 𝔾 p) ∈ B.L.U → X.d0.kerι.lim T.dir (h g) = X.C0.of T.dir L (X.C0.ρ L g a - a)

local notation "INFL" X:max => Cplx.Infl (F := Setting.frame D (Tower.n T) lam) X (Tower.dir T)

theorem InflAt.infl (o : T.Over B.L L.L) (r : InflAt o h z) : (INFL X) B h z := ⟨L, o.mem_dir, o.hasBottom, o.le', r⟩
theorem Infl.exists_at (r : (INFL X) B h z) : ∃ (L : D.Adm T.n) (o : T.Over B.L L.L), InflAt o h z :=
  let ⟨L, hL, b, _, r⟩ := r
  ⟨L, ⟨⟨b.bottom, fun w hw _ hg => b.le (hL w hw hg)⟩, b.le, b.unram⟩, r⟩

theorem InflAt.res {o : T.Over B.L L.L} (r : InflAt o h z) (o' : T.Over B'.L L'.L) (b : B ≤ B') (l : L ≤ L') :
    InflAt o' h (X.d1.ker.res b z) := by
  obtain ⟨a, h1, h2⟩ := r
  refine ⟨X.C0.res l a, ?_, fun g hg => ?_⟩
  · rw [X.d0.app_res, h1, X.C1.res_res]; exact (X.C1.res_res _ _ _).symm
  · rw [h2 g (b hg), ← X.C0.res_ρ, ← map_sub, X.C0.of_res o.mem_dir o'.mem_dir]
theorem InflAt.mono {o : T.Over B.L L.L} (r : InflAt o h z) (o' : T.Over B.L L'.L) (l : L ≤ L') : InflAt o' h z :=
  X.d1.ker.res_refl z ▸ r.res o' le_rfl l

namespace Infl
theorem bot (r : (INFL X) B h z) : T.Bot B.L := let ⟨_, o, _⟩ := r.exists_at; o.bot
theorem congr (r : (INFL X) B h z) (e : ∀ g : D.GK, (g : 𝔾 p) ∈ B.L.U → h g = h' g) : (INFL X) B h' z :=
  let ⟨_, o, a, h1, h2⟩ := r.exists_at
  InflAt.infl o ⟨a, h1, fun g hg => e g hg ▸ h2 g hg⟩
theorem res (r : (INFL X) B h z) (hB : T.Bot B'.L) (l : B ≤ B') : (INFL X) B' h (X.d1.ker.res l z) :=
  let ⟨L, o, r⟩ := r.exists_at
  (r.res (L' := L ⊔ B') (o.mono hB l) l le_sup_left).infl
theorem add (r : (INFL X) B h z) (r' : (INFL X) B h' z') : (INFL X) B (h + h') (z + z') := by
  obtain ⟨L, o, r⟩ := r.exists_at
  obtain ⟨L', o', r'⟩ := r'.exists_at
  obtain ⟨a, h1, h2⟩ := r.mono (o.sup o') le_sup_left
  obtain ⟨a', h3, h4⟩ := r'.mono (o.sup o') le_sup_right
  exact InflAt.infl (o.sup o') ⟨a + a', by simp [h1, h3], fun g hg => by
    simp only [Pi.add_apply, map_add, h2 g hg, h4 g hg, map_sub]; abel⟩
theorem smul (c : A) (r : (INFL X) B h z) : (INFL X) B (c • h) (c • z) :=
  let ⟨_, o, a, h1, h2⟩ := r.exists_at
  InflAt.infl o ⟨c • a, by simp [h1], fun g hg => by simp [h2 g hg, smul_sub]⟩
theorem sub (r : (INFL X) B h z) (r' : (INFL X) B h' z') : (INFL X) B (h - h') (z - z') := by
  simpa [sub_eq_add_neg] using r.add (r'.smul (-1))
theorem conj (r : (INFL X) B h z) (g : D.GK) :
    (INFL X) B (fun x => X.ρV T.dir g (h (g⁻¹ * x * g))) (X.d1.ker.ρ B g z) := by
  obtain ⟨L, o, a, h1, h2⟩ := r.exists_at
  refine InflAt.infl o ⟨X.C0.ρ L g a, by rw [X.d0.app_ρ, h1, ← X.C1.res_ρ]; rfl, fun x hx => ?_⟩
  rw [Sys.Hom.lim_ρ, h2 (g⁻¹ * x * g) (Subgroup.Normal.conj_mem' (H := B.L.sub) inferInstance x hx g), X.C0.limρ_of o.mem_dir]
  simp
theorem map (r : (INFL X) B h z) (f : X.Hom Y) : (INFL Y) B (fun g => f.z0.lim T.dir (h g)) (f.z1.app B z) := by
  obtain ⟨L, o, a, h1, h2⟩ := r.exists_at
  have (v : X.V T.dir) : Y.d0.kerι.lim T.dir (f.z0.lim T.dir v) = f.f0.lim T.dir (X.d0.kerι.lim T.dir v) :=
    Sys.lim_induction v fun L hL x => by simp only [Sys.Hom.lim_of _ hL]; rfl
  refine InflAt.infl o ⟨f.f0.app L a, by rw [f.comm0, h1, f.f1.app_res]; rfl, fun g hg => ?_⟩
  rw [this, h2 g hg, f.f0.lim_of o.mem_dir, map_sub, f.f0.app_ρ]
theorem cocycle (hX : X.ModP (D.frame T.n lam) p) (r : (INFL X) B h z) : h ∈ Z1p (X.ρV T.dir) B.L.U := by
  obtain ⟨L, o, a, -, h2⟩ := r.exists_at
  refine o.mem_Z1p_of_cocycle (fun g hg => X.d0.kerι_injective ?_) fun g g' hg hg' => X.d0.kerι_injective ?_
  · simp [h2 g (o.le hg), hX.fix0 L g hg]
  · rw [map_add, Sys.Hom.lim_ρ, h2 g hg, h2 g' hg', h2 (g * g') (B.L.U.mul_mem hg hg'), X.C0.limρ_of o.mem_dir]; simp

theorem mem_B1 (hX : X.ModP (D.frame T.n lam) p) (r : (INFL X) B h z) (hz : ∃ y, X.d0.app B y = z.1) :
    h ∈ B1 (X.ρV T.dir) B.L.U := by
  obtain ⟨L, o, a, h1, h2⟩ := r.exists_at
  obtain ⟨y, hy⟩ := hz
  refine ⟨X.d0.ker.of T.dir L ⟨a - X.C0.res o.le' y, by simp [X.d0.app_res, hy, h1]⟩, fun g hg => X.d0.kerι_injective ?_⟩
  rw [map_sub, Sys.Hom.lim_ρ, X.d0.kerι_of o.mem_dir, X.C0.limρ_of o.mem_dir, h2 g hg]
  simp [← X.C0.res_ρ, hX.fix0 B g hg]

theorem null_of_zero (hX : X.ModP (D.frame T.n lam) p) (hi : X.RestrictionInjectiveOnH0) (r : (INFL X) B 0 z) : ∃ y, X.d0.app B y = z.1 := by
  obtain ⟨L, o, a, h1, h2⟩ := r.exists_at
  obtain ⟨y, rfl⟩ := hX.desc0.inv o.le' o.hasBottom a fun g hg => by
    have : (⟨X.C0.ρ L g a - a, by simp [X.d0.app_ρ, h1, ← X.C1.res_ρ, hX.fix1 B g hg]⟩ : X.d0.ker.obj L) = 0 :=
      hi.of_injective o.mem_dir (X.d0.kerι_injective (by rw [X.d0.kerι_of o.mem_dir, ← h2 g hg, map_zero]; rfl))
    exact sub_eq_zero.1 (congrArg Subtype.val this)
  exact ⟨y, hX.desc1.inj o.le' o.hasBottom (by rw [← X.d0.app_res, h1])⟩

theorem inflated_mem_range_lim (r : (INFL X) B h z) : X.C1.of T.dir B z.1 ∈ LinearMap.range (X.d0.lim T.dir) :=
  let ⟨L, o, a, h1, _⟩ := r.exists_at
  ⟨X.C0.of T.dir L a, by rw [X.d0.lim_of o.mem_dir, h1, X.C1.of_res o.bot.over.mem_dir o.mem_dir]⟩
end Infl

theorem infl_coboundary (o : T.Over B.L L.L) (x : X.d0.ker.obj L) :
    (INFL X) B (fun g => X.ρV T.dir g (X.d0.ker.of T.dir L x) - X.d0.ker.of T.dir L x) 0 :=
  InflAt.infl o ⟨x.1, by simp, fun g _ => by
    rw [map_sub, Sys.Hom.lim_ρ, X.d0.kerι_of o.mem_dir, X.C0.limρ_of o.mem_dir, map_sub]⟩

theorem Infl.null (hX : X.ModP (D.frame T.n lam) p) (hi : X.RestrictionInjectiveOnH0) (r : (INFL X) B h z) (hh : h ∈ B1 (X.ρV T.dir) B.L.U) :
    ∃ (B' : D.Adm T.n) (l : B ≤ B'), T.Ext (pPlaces p) B.L B'.L ∧ ∃ y, X.d0.app B' y = (X.d1.ker.res l z).1 := by
  obtain ⟨v, hv⟩ := hh
  obtain ⟨L, hL, x, rfl⟩ := X.d0.ker.exists_of v
  obtain ⟨B', L', e, o, l⟩ := r.bot.exists_ge hL
  have := (r.res e.bot e.le).sub (infl_coboundary o (X.d0.ker.res l x))
  rw [sub_zero, X.d0.ker.of_res hL o.mem_dir] at this
  exact ⟨B', e.le, e, (this.congr (h' := 0) fun g hg => sub_eq_zero.2 (hv g (e.le hg))).null_of_zero hX hi⟩

theorem ModP.exists_infl_of_over (hX : X.ModP (D.frame T.n lam) p) (hi : X.RestrictionInjectiveOnH0) (o : T.Over B.L L.L)
    (hh : h ∈ Z1p (X.ρV T.dir) B.L.U) (hv : ∀ g : D.GK, (g : 𝔾 p) ∈ B.L.U → ∃ x, X.d0.ker.of T.dir L x = h g) :
    ∃ z, (INFL X) B h z := by
  obtain ⟨L', l, o', h0⟩ : ∃ L' : D.Adm T.n, L ≤ L' ∧ T.Over B.L L'.L ∧ ∀ g : D.GK, (g : 𝔾 p) ∈ L'.L.U → h g = 0 :=
    let ⟨_, l, o', h0⟩ := hX.isModule.exists_over o (Z1p_anti o.le hh); ⟨o'.adm, l, o', h0⟩
  have hv' (g : D.GK) (hg : (g : 𝔾 p) ∈ B.L.U) : ∃ x, X.d0.ker.of T.dir L' x = h g :=
    let ⟨x, e⟩ := hv g hg; ⟨_, (X.d0.ker.of_res o.mem_dir o'.mem_dir l x).trans e⟩
  choose! c hc using hv'
  have inj := hi.of_injective o'.mem_dir
  obtain ⟨a, ha⟩ := hX.desc0.h1 (B := B) o'.hasBottom (fun g => (c g).1)
    (fun g hg => congrArg Subtype.val (@inj (c g) 0 (by rw [hc g (o'.le hg), h0 g hg, map_zero])))
    (fun g hg g' hg' => congrArg Subtype.val (@inj (c (g * g')) (c g + X.d0.ker.ρ L' g (c g')) (by
      rw [map_add, ← X.d0.ker.limρ_of o'.mem_dir, hc g hg, hc g' hg', hc (g * g') (B.L.U.mul_mem hg hg'), hh.1.2 g g' hg hg'])))
  obtain ⟨z, hz⟩ := X.d1.ker_inv (F := D.frame T.n lam) hX.desc1 hX.desc2 o'.le' o'.hasBottom ⟨X.d0.app L' a, X.dd a⟩ fun g hg =>
    Subtype.ext (show X.C1.ρ L' g (X.d0.app L' a) = X.d0.app L' a by
      rw [← X.d0.app_ρ, ← sub_eq_zero, ← map_sub, ← ha g hg]; exact (c g).2)
  exact ⟨z, InflAt.infl o' ⟨a, (congrArg Subtype.val hz).symm, fun g hg => by rw [← hc g hg, X.d0.kerι_of o'.mem_dir, ha g hg]⟩⟩

theorem ModP.exists_infl (hX : X.ModP (D.frame T.n lam) p) (hi : X.RestrictionInjectiveOnH0) {B : D.Layer} (hB : T.Bot B)
    (hh : h ∈ Z1p (X.ρV T.dir) B.U) : ∃ B' : D.Adm T.n, T.Ext (pPlaces p) B B'.L ∧ ∃ z, (INFL X) B' h z := by
  classical
  obtain ⟨L₁, l₁, -, h0⟩ := hX.isModule.exists_over hB.over hh
  obtain ⟨L, hL, hs⟩ := X.d0.ker.exists_of_finset (Finset.univ.image fun γ => h (L₁.lift γ))
  obtain ⟨B', L', e, o, l⟩ := hB.exists_ge hL
  refine ⟨B', e, hX.exists_infl_of_over hi o (Z1p_anti e.le hh) fun g hg => ?_⟩
  obtain ⟨x, hx⟩ := hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ (L₁.toGal g)))
  have hu := L₁.toGal_eq.1 (L₁.toGal_lift (L₁.toGal g)).symm
  refine ⟨_, (X.d0.ker.of_res hL o.mem_dir l x).trans (hx.trans ?_)⟩
  simpa [h0 (g⁻¹ * L₁.lift (L₁.toGal g)) hu] using hh.1.2 g (g⁻¹ * L₁.lift (L₁.toGal g)) (e.le hg) (l₁ hu)

theorem ModP.infl_onto (hX : X.ModP (D.frame T.n lam) p) (ha : X.Acyclic T.dir) (hB : T.Bot B.L) (z : X.d1.ker.obj B) :
    ∃ (B' : D.Adm T.n) (l : B ≤ B'), T.Ext (pPlaces p) B.L B'.L ∧ ∃ h, (INFL X) B' h (X.d1.ker.res l z) := by
  obtain ⟨L, hL, l, y, hy⟩ := ha B hB.over.mem_dir z.1 z.2
  obtain ⟨B', L', e, o, l'⟩ := hB.exists_ge hL
  have h1 : X.d0.app L' (X.C0.res l' y) = X.C1.res o.le' (X.C1.res (L := B) e.le z.1) := by
    rw [X.d0.app_res, hy, X.C1.res_res, X.C1.res_res]
  generalize X.C0.res l' y = a at h1
  have (g : D.GK) (hg : (g : 𝔾 p) ∈ B'.L.U) : ∃ v, X.d0.kerι.lim T.dir v = X.C0.of T.dir L' (X.C0.ρ L' g a - a) :=
    ⟨_, X.d0.kerι_of o.mem_dir ⟨X.C0.ρ L' g a - a, by
      rw [LinearMap.mem_ker, map_sub, X.d0.app_ρ, h1, ← X.C1.res_ρ, hX.fix1 B' g hg, sub_self]⟩⟩
  choose! h hh using this
  exact ⟨B', e.le, e, h, InflAt.infl o ⟨a, h1, hh⟩⟩

end Cplx
end ArtinSoluble.R
