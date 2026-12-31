import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TorusMap.Specialization
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TorusMap.Levels
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S T : F.Lev}

theorem Dom.le (h : Dom n A S T) : S ≤ T := let ⟨_, a, b, _⟩ := h; a.trans b

theorem Dom.of_infOrder (h : Ready (n + 1) (.std F A) S) (le : S ≤ T) (hi : S.InfOrder S T) : Dom n A S T :=
  ⟨S, le_rfl, le, h, fun _ a b => (b a).elim, hi⟩

theorem exists_larger_level_frobenius_infOrder (S B : F.Lev) : BaseChange₃.HoldsAtLargerLevel S fun T _ => T.InfOrder S B := Tr.exists_larger_level_infOrder S B

theorem fresh_infOrder (hS : S.Full) : {w | ∃ g : F.G, ↑g ∈ w.D ∧ ¬ IsOfFinOrder (S.toCl g)} ∈ BaseChange₃.fresh F := Tr.fresh_inf hS

theorem exists_level_dom (h : Ready (n + 1) (.std F A) S) {B : F.Lev} (le : S ≤ B) (hB : B.IsDeep) {Φ : F.Lev → Prop}
    (hΦ : ∀ V, B ≤ V → V.IsDeep → BaseChange₃.HoldsAtLargerLevel V fun T _ => Φ T) : BaseChange₃.HoldsAtLargerLevel B fun T _ => Dom n A S T ∧ Φ T := by
  intro 𝒬 q
  have : BaseChange₃.HoldsAtLargerLevel S fun V _ => V.InfOrder S B ∧ Ready (n + 1) (.std F A) V := (exists_larger_level_frobenius_infOrder S B).bind BaseChange₃.fresh_deep fun U l d i =>
    (EisensteinLadder.exists_larger_level_ready_std h.base (h.deep.of_deepLE ⟨l, fun w a b => (d w a b).1⟩)).mono Filter.univ_mem fun V l _ r =>
      ⟨fun w a b => Tr.inf_mono l (i w a b), r⟩
  obtain ⟨V, l, new, i, r⟩ := this _ (Filter.inter_mem q (fresh_infOrder h.full))
  obtain ⟨T, lT, new', hT⟩ := hΦ (V ⊔ B) le_sup_right (fun w m => m.elim (r.deep w) (hB w)) _ (Filter.inter_mem q (fresh_infOrder r.full))
  exact ⟨T, le_sup_right.trans lT,
    fun w a b => (em (w ∈ V)).elim (fun v => (new w v fun s => b (le s)).1) fun v => (new' w a (·.elim v b)).1,
    ⟨V, l, le_sup_left.trans lT, r, fun w a b => (new w a b).2,
      fun w a v => (em (w ∈ B)).elim (fun b => i w b fun s => v (l s)) fun b => (new' w a (·.elim v b)).2⟩, hT⟩

theorem Dom.exists_lower (H : Hyp Th n) (h : Dom n A S T) (σ : Site Th n A S) (τ : Site Th n A T) :
    ∃ π : τ.𝒜.A →ₐ[O] σ.𝒜.A, IsLocalHom π.toRingHom ∧ τ.𝒜.P.map π = σ.𝒜.P ∧
      (∀ f m, Fam.Ok Th f S T → τ.Ord m f → σ.Ord m f) ∧
      ∀ {c}, Mode Th n c → ∀ {ι : Type} [Fintype ι] (G : ι → Coef p n) (f : ι → Fam F O n) (m e : ℕ),
        (∀ i, Fam.Ok Th (f i) S T) → (∀ i, τ.Ord m (f i)) →
        ∀ s, τ.IsSym e c (τ.form m G f) s → σ.IsSym e c (σ.form m G f) (π s) := by
  obtain ⟨V, l, l', r, i, i'⟩ := h
  obtain ⟨ν⟩ := Site.nonempty H r
  obtain ⟨π, loc, eq⟩ := Tr.exists_hom ν.𝒜 (InitialPoints₂.locPt σ.𝒜 l)
  obtain ⟨π', loc', eq'⟩ := Tr.exists_hom τ.𝒜 (InitialPoints₂.locPt ν.𝒜 l')
  have sub {f : Fam F O n} (h : Fam.Ok Th f S T) {U W} (a : S ≤ U) (b : W ≤ T) : Fam.Ok Th f U W :=
    ⟨fun X c d => h.map X (a.trans c) (d.trans b), fun X c d => h.adm X (a.trans c) (d.trans b),
      fun X Y c e d => h.lower X Y (a.trans c) e (d.trans b)⟩
  have key {ι : Type} [Fintype ι] (f : ι → Fam F O n) (m) (ok : ∀ i, Fam.Ok Th (f i) S T) (ord : ∀ i, τ.Ord m (f i)) :
      (∀ i, σ.Ord m (f i)) ∧ ∀ {c G e r}, Mode Th n c → τ.IsSym e c (τ.form m G f) r → σ.IsSym e c (σ.form m G f) (π (π' r)) :=
    have a := Tr.lower_step H ν τ l' loc' eq' i' (fun i => sub (ok i) l le_rfl) ord
    have b := Tr.lower_step H σ ν l loc eq i (fun i => sub (ok i) le_rfl l') a.1
    ⟨b.1, fun mode s => b.2 mode (a.2 mode s)⟩
  exact ⟨π.comp π', RingHom.isLocalHom_comp π.toRingHom π'.toRingHom, by rw [← eq, ← eq']; rfl,
    fun f m ok ord => (key (fun _ => f) m (fun _ => ok) fun _ => ord).1 (), fun mode _ _ G f m e ok ord s => (key f m ok ord).2 mode⟩

theorem Dom.exists_lower_top (H : Hyp Th n) (h : Dom n A S T) (σ : Site Th n A S) (τ : Site Th n A T) :
    ∃ π : τ.𝒜.A →ₐ[O] σ.𝒜.A, IsLocalHom π.toRingHom ∧ τ.𝒜.P.map π = σ.𝒜.P ∧
      ∀ {c}, Mode Th n c → ∀ (f : Fam F O n) (m : ℕ), Fam.Ok Th f T T → τ.Ord m f →
        ∀ x : Pt O (T.Tor (n + 2)) σ.Γ.X, OnChain Th x → T.Unr S x → x.pull (S.toTor T _ le_rfl) = σ.Γ.x →
          σ.t ^ m ∣ f T σ.Γ.X x ∧ ∀ s, τ.IsSym 0 c (τ.Γ.lead m (τ.val f)) s → σ.IsSym 0 c (σ.Γ.lead m (f T σ.Γ.X x)) (π s) := by
  obtain ⟨π, loc, eq⟩ := Tr.exists_hom τ.𝒜 (InitialPoints₂.locPt σ.𝒜 h.le)
  refine ⟨π, loc, eq, fun mode f m ok ord x hx unr ex => ?_⟩
  have a := Tr.lower_at H σ τ h.le loc eq hx unr ex (φ := fun _ : Unit => f) le_rfl (fun _ => ok) fun _ => ord
  exact ⟨a.1 (), fun s hs => by simpa using a.2 (G := 1) (e := 0) (r := s) mode (by simpa [Site.form] using hs)⟩

end ArtinAllFields.EisensteinLadder
