import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.GlobalArgument
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.LocalCharacters
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Inflation.SpectralSequence
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Exponent
namespace ArtinSoluble.R.Local
open DiscreteCohomology Setting
variable {p : ℕ} [Fact p.Prime] {D : Setting p} [D.Strict] {A : Type} [CommRing A] {𝔫 : Ideal A} {T : D.Tower} {lam : ℤ_[p]ˣ}

theorem side_stable (D : Setting p) [D.Strict] (t : Bool) : IsStable D.K (D.strictAt t) :=
  (Setting.Strict.isPrimeSet D t).stable

theorem mem_K1_of_mem_D {t : Bool} {v : Place p} (hv : v ∈ (D.strictAt t)) {g : D.GK} (hg : (g : 𝔾 p) ∈ v.D) :
    (g : 𝔾 p) ∈ D.K1 := D.K1_split v ((Setting.Strict.subset D t) hv) ⟨hg, D.K_le_F g.2⟩

theorem locDom_iff {n : ℕ} {t : Bool} {B : D.Adm n} {v : Place p} {g : D.GK} :
    (D.frame n lam).LocDom t B (v, g) ↔ v ∈ (D.strictAt t) ∧ (g : 𝔾 p) ∈ v.D ⊓ B.L.U :=
  and_congr_right fun hv => ⟨fun h => ⟨Place.mem_D.2 h.1, h.2.1⟩,
    fun h => ⟨Place.mem_D.1 h.1, B.L.mem_sub_inf_basisVectorStabilizer.2 ⟨h.2, mem_K1_of_mem_D hv h.1⟩⟩⟩

variable {X Y : Cplx A D.GK (D.Adm T.n)} {loc : X.Hom Y} {t : Bool} {TX : GlobalTruth (D.frame T.n lam) X (A ⧸ 𝔫)}
  (TY : LocalTruth (D.frame T.n lam) t loc TX) {B : D.Adm T.n}
include TY

theorem loc_onto (hp : (p : A) ∈ 𝔫) (hB : T.Bot B.L) (z : Y.d1.ker.obj B) :
    ∃ (B' : D.Adm T.n) (l : B ≤ B'), T.Ext (pPlaces p) B.L B'.L ∧ ∃ x y,
      Y.d0.app B' y = (Y.d1.ker.res l z - loc.z1.app B' x).1 := by
  have b := hB.over.hasBottom
  obtain ⟨ch, inv⟩ := TY.t1.condition_apply_j b z
  have dom := fun {v g} hv hg => (locDom_iff (lam := lam) (t := t) (B := B) (v := v) (g := g)).2 ⟨hv, hg⟩
  obtain ⟨B', e, ψ, hψ, H⟩ := exists_global_char A (k := A ⧸ 𝔫)
    (fun x => (Nat.cast_smul_eq_nsmul A p x).symm.trans (Bounds.torsion_quot 𝔫 (x := x) (a := ⟨_, hp⟩))) hB
    (Setting.Strict.subset D t) (side_stable D t) (fun v g => TY.t1.j B z (v, g))
    (fun v hv a b ha hb => (ch v hv).mul a (dom hv ha).2 b (dom hv hb).2)
    (fun v hv => let ⟨U, hU, h⟩ := (ch v hv).smooth; Filter.mem_of_superset hU fun a hu ha => h a (dom hv ha).2 hu)
    fun v hv a g ha hg h1 => inv (v, a) (dom hv ha) g (B.L.mem_sub_inf_basisVectorStabilizer.2 ⟨hg, h1⟩)
  have b' := e.bot.over.hasBottom
  have m := fun {g} => (B'.mem_sub_inf_basisVectorStabilizer (g := g)).1
  obtain ⟨U, hU⟩ := hψ.1.1
  obtain ⟨x, hx⟩ := TX.t1.surj (B := e.bot.adm) b' ψ ⟨⟨fun g hg h hh => hψ.1.2 g h (m hg) (m hh),
    _, (U.isOpen.preimage continuous_subtype_val).mem_nhds U.one_mem, fun g hg h => by
      simpa [Z1.map_one hψ.1] using hU 1 g (Subgroup.one_mem _) (m hg) h⟩, fun g hg ⟨w, hw, h⟩ => hψ.2 w hw g h (m hg)⟩
  have l : B ≤ e.bot.adm := e.le
  refine ⟨e.bot.adm, l, e, x, (TY.t1.null_iff (B := e.bot.adm) b' _).2 ?_⟩
  rintro ⟨v, g⟩ h
  rw [map_sub, Pi.sub_apply, TY.t1.j_res l b b' z _ h, TY.loc1 (B := e.bot.adm) b' x _ h, hx _ h.2.2, sub_eq_zero]
  obtain ⟨hv, hg⟩ := locDom_iff.1 h
  exact (H v hv g ⟨hg.1, e.le hg.2⟩).symm

theorem core (hX : X.ModP (D.frame T.n lam) p) (hY : Y.ModP (D.frame T.n lam) p) (ha : X.Acyclic T.dir)
    (hl : lam ≠ -1) (h𝔫 : 𝔫 ≠ ⊤) (I : Iota T lam 𝔫 (X.ρV T.dir))
    (hI : ∀ (B : D.Adm T.n) h z, Cplx.Infl (F := D.frame T.n lam) X T.dir B h z → I.rel B.L h (TX.t1.j B z))
    {e} {B₀ : D.Layer} (h₀ : T.Bot B₀) (F : ∀ B ≤ B₀, T.Bot B → I.Full e B) :
    Core T B₀ (D.strictAt t) (X.ρV T.dir) (Y.ρV T.dir) (loc.z0.lim T.dir) := by
  have iX := hX.inj0 TX.t0
  have iY := hY.inj0 TY.t0
  have F' : ∀ {B}, B ≤ B₀ → ∀ B', T.Ext (pPlaces p) B B' → I.Full e B' := fun l B' x => F B' (x.le.trans l) x.bot
  refine ⟨h₀, fun m => ?_, hY.isModule.fixed, Iota.act_K1 hl h₀ (F' le_rfl), ?_, ?_, ?_⟩
  · obtain ⟨L, -, x, rfl⟩ := Sys.exists_of _ m
    rw [← map_nsmul, show p • x = 0 from Subtype.ext (hY.tors0 L x.1), map_zero]
  · intro B hB _ y hy
    obtain ⟨B₁, e₁, z, r⟩ := hY.exists_infl iY hB hy
    obtain ⟨B₂, l₂, e₂, x, a, h⟩ := loc_onto TY I.p_mem e₁.bot z
    obtain ⟨B₃, l₃, e₃, k, r'⟩ := hX.infl_onto ha e₂.bot x
    refine ⟨_, (e₁.trans e₂).trans e₃, k, r'.cocycle hX,
      (((r.res e₂.bot l₂).res e₃.bot l₃).sub (r'.map loc)).mem_B1 hY ⟨Y.C0.res l₃ a, ?_⟩⟩
    rw [loc.z1.app_res, ← map_sub, Y.d0.app_res, h]; rfl
  · intro B hB lB h hh
    have key : ∀ {B' : D.Adm T.n} {z}, T.Ext (pPlaces p) B B'.L → Cplx.Infl (F := D.frame T.n lam) X T.dir B' h z →
        ((∃ y, Y.d0.app B' y = (loc.z1.app B' z).1) ↔
          ∀ v ∈ (D.strictAt t), ∀ g : D.GK, (g : 𝔾 p) ∈ v.D ⊓ B.U → h g = 0) := by
      intro B' z x r
      have b := x.bot.over.hasBottom
      have KF := fun {v} (hv : v ∈ (D.strictAt t)) =>
        Iota.vanish_iff_of_mem_D hl x.bot (F' (x.le.trans lB)) (hI _ _ _ r) ((Setting.Strict.subset D t) hv)
      have cj : ∀ (g : D.GK) {v : Place p} {a : D.GK}, v ∈ (D.strictAt t) → (a : 𝔾 p) ∈ v.D ⊓ B'.L.U →
          (g : 𝔾 p) • v ∈ (D.strictAt t) ∧ ((g * a * g⁻¹ : D.GK) : 𝔾 p) ∈ ((g : 𝔾 p) • v).D ⊓ B'.L.U :=
        fun g _ _ hv ha => ⟨side_stable D t _ g.2 _ hv, Place.conj_mem_D_smul.2 ha.1, B'.L.conj_mem _ (D.setting_le_conjugationFixedField g.2) _ ha.2⟩
      refine (TY.t1.null_iff b _).trans ⟨fun H v hv a ha => ?_, fun H ⟨v, a⟩ d => ?_⟩
      · rw [← x.D_eq ((Setting.Strict.subset D t) hv)] at ha
        have d := fun g => (locDom_iff (lam := lam)).2 (cj g hv ha)
        simpa using (KF hv a ha.1 ha.2).2 (fun g => (TY.loc1 b z _ (d g)).symm.trans (H _ (d g))) 1
      · obtain ⟨hv, ha⟩ := locDom_iff.1 d
        rw [TY.loc1 b z _ d]
        simpa using (KF hv a ha.1 ha.2).1 (fun g => H _ (cj g hv ha).1 _ ⟨(cj g hv ha).2.1, x.le (cj g hv ha).2.2⟩) 1
    constructor
    · rintro ⟨B₁, e₁, H⟩
      obtain ⟨B₂, e₂, z, r⟩ := hX.exists_infl iX e₁.bot (Z1p_anti e₁.le hh)
      obtain ⟨B₃, l, e₃, H'⟩ := (r.map loc).null hY iY (B1_anti e₂.le H)
      exact (key ((e₁.trans e₂).trans e₃) (r.res e₃.bot l)).1 (by rwa [loc.z1.app_res])
    · intro H
      obtain ⟨B₁, e₁, z, r⟩ := hX.exists_infl iX hB hh
      exact ⟨_, e₁, (r.map loc).mem_B1 hY ((key e₁ r).2 H)⟩
  · intro a fa a0
    obtain ⟨B₁, e₁, x, rfl⟩ := hY.exists_of_Z0 iY h₀ (Z0_anti B₀.le_Kω fa)
    have b₁ := e₁.bot.over.hasBottom
    obtain ⟨v, hv, hx⟩ : ∃ v ∈ (D.strictAt t), TY.t0.j B₁ x v ≠ 0 := by
      by_contra! H
      exact a0 (by rw [(TY.t0.null_iff b₁ x).2 H, map_zero])
    refine ⟨v, (Setting.Strict.subset D t) hv, fun B hB b fb g hg H => hx ?_⟩
    obtain ⟨B₂, e₂, y, rfl⟩ := hY.exists_of_Z0 iY (hB.inf e₁.bot) (v := b) fun g hg => fb g hg.1
    have b₂ := e₂.bot.over.hasBottom
    have l : B₁ ≤ B₂ := e₂.le.trans inf_le_right
    have m₂ := e₂.bot.over.mem_dir
    have : Y.d0.ker.ρ B₂ g y - y = Y.d0.ker.res l x := iY.of_injective m₂ (by
      rw [map_sub, ← Sys.limρ_of _ m₂, Sys.of_res _ e₁.bot.over.mem_dir m₂]; exact H)
    rw [← TY.t0.j_res l b₁ b₂ x v hv, ← this, map_sub, Pi.sub_apply, sub_eq_zero]
    have hlam : B₂.L.IsLam lam g g := by rw [Iota.lam_eq_one hl h₀ (F' le_rfl) h𝔫]; exact B₂.L.isLam_one g
    exact Eq.trans (congrArg _ (Place.mem_D.1 hg).symm)
      (TY.t0.j_ρ b₂ g (D.mem_K1.1 (mem_K1_of_mem_D hv hg)).2 g hlam y v hv)

end ArtinSoluble.R.Local
