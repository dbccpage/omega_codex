import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.DescentLevel
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Order
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinLadder.Desc
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} [IsLocalRing R] {x : Pt O (S.Tor (n + 1)) R} {z : Sd F O n}
  {Ω : Type} [Field Ω] {ι : R →+* Ω} {ψ : F.G → ZMod p}

theorem pow_mem_step (h : F.IsStep F' ψ) {g : 𝔾 p} (hg : g ∈ F.G) : g ^ p ∈ F'.G := by
  have : (⟨g, hg⟩ : F.G) ^ p ∈ h.toHom.ker := by
    rw [MonoidHom.mem_ker, map_pow]; apply Multiplicative.toAdd.injective; simp
  rwa [h.ker_toHom] at this

theorem unram_step (h : F.IsStep F' ψ) (m : ψ ∈ T.homs (ZMod p)) : UnramOutside F.G F'.G T.set :=
  fun w hw g hg => (h.ker ⟨g, hg.2⟩).2 ((T.mem_homs_zmod.1 m).2.2 w hw _ hg.1)

theorem layer_step (T : F.Lev) (h : F.IsStep F' ψ) : Layer T 0 F' := .step .refl h (by simp [Purged])

theorem off_step (h : F.IsStep F' ψ) (m : ψ ∈ S.homs (ZMod p)) (hU : (S.above h.le).HasSplitArtinAndInjectiveUnits) (root : ∀ a : R, a ^ p = 1 → a = 1) (off : Off x) :
    Off (x.pull ((S.above h.le).toTor S _ h.le)) := by
  refine fun j e => off j (famIdeal_eq_bot.2 fun a ha => ?_)
  obtain ⟨b, hb⟩ : ∃ b, (S.above h.le).mapH S h.le b = a ^ p := by
    obtain ⟨g, hg, rfl⟩ := S.exists_prod_loc a
    refine ⟨∏ v : S.primes, (S.above h.le).loc v.1.place (g v ^ p), ?_⟩
    rw [map_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun v _ => (levelNormHom_loc (S.above h.le) S _ (S.mem_primes.1 v.2) (pow_mem_step h (hg v).2)).trans
      (map_pow (S.locHom v.1.place) ⟨g v, hg v⟩ p)
  obtain ⟨ψ', a₁, a₂⟩ : ∃ ψ' ∈ S.homs (ZMod (p ^ 1)), ∀ g : F.G, ↑g ∈ F'.G ↔ ψ' g = 0 := by rw [pow_one]; exact ⟨ψ, m, h.ker⟩
  obtain ⟨c, hc, nm⟩ := BaseChange₃.exists_unit_norm h.le hU a₁ a₂ (x := b) (hb ▸ pow_mem ha p)
  have := famIdeal_eq_bot.1 e c hc
  simp only [Pt.chr_pull, torMap_emb, nm, hb, map_pow, Finset.prod_pow] at this
  exact Units.ext (root _ (congrArg Units.val this))

open Classical in
theorem flag_any {ρ} (gen : IsGeneric Th x ι ρ) {w : Place p} (hw : w ∈ pPlaces p) (g : Fin (n + 1) → F.G) (hg : ∀ i, ↑(g i) ∈ w.D) :
    (List.ofFn fun i => ρ (g i) - algebraMap Ω _ (ι (x.chr (S.emb (side (decide (w ∈ E.P)) i) (S.loc w (g i)))))).prod = 0 := by
  obtain ⟨m, e⟩ : ∃ m : F.G, m.1 • w = (F.prime w).place := ⟨⟨_, F.mover_mem w⟩, F.mover_smul w⟩
  have st (m : F.G) {w : Place p} : w ∈ E.P → m.1 • w ∈ E.P := by
    rintro ⟨g, hg, rfl⟩; exact ⟨_, mul_mem (F.le m.2) hg, mul_smul _ _ _⟩
  have u : up (F.prime w) = decide (w ∈ E.P) := by
    rw [up, ← e, decide_eq_decide]; exact ⟨fun h => by simpa using st m⁻¹ h, st m⟩
  have := gen.flag (F.prime w) (by rw [Wild, ← e]; exact Place.smul_mem_pPlaces.2 hw) fun i =>
    ⟨m * g i * m⁻¹, by rw [Dec, ← e]; exact Place.conj_mem_D_smul.2 (hg i)⟩
  let φ : Mat n Ω ≃+* Mat n Ω := MulSemiringAction.toRingEquiv _ _ (ConjAct.toConjAct (ρ.toHomUnits m))
  have hφ (a) : φ a = ρ m * a * ρ m⁻¹ := rfl
  apply φ.injective
  rw [map_zero, ← this, map_list_prod, List.map_ofFn]
  congr 2; ext1 i
  simp only [Function.comp, map_sub, locChr, ← e, u, Subgroup.coe_mul, Subgroup.coe_inv, S.loc_smul m.2, map_mul]
  rw [hφ, hφ, ← Algebra.commutes, mul_assoc (algebraMap _ _ _), ← map_mul ρ m m⁻¹]; simp

variable (Th x ι T ψ) in
structure Above (ρ : F'.G →* Mat n Ω) : Prop where
  step : F.IsStep F' ψ
  mem : ψ ∈ T.homs (ZMod p)
  fresh : ψ ∉ S.homs (ZMod p)
  spans : Submodule.span Ω (Set.range ρ) = ⊤
  hecke : ∀ w (g : F'.G), FrobIs T w g → (ρ g).charpolyRev = (Th.hecke x (F.prime w)).map ι
  loc : ∀ w ∈ S, ∀ g : F'.G, ↑g ∈ w.D → (ρ g).charpolyRev = (S.locPoly x w g).map ι
  flag : ∀ v : F.Prime, Wild v → ∀ g : Fin (n + 1) → F'.G, (∀ i, ↑(g i) ∈ v.place.D) →
    (List.ofFn fun i => ρ (g i) - algebraMap Ω _ (ι (x.chr (S.emb (side (up v) i) (S.loc v.place (g i)))))).prod = 0

theorem exists_above (P : Th.ComplexesTheorems) (P₂ : Th.BaseChangeTheorems) (hS : z.IsAt S) {η} {T' : F'.Lev} (h : z.GoodStep S η T T' ψ)
    (gal : GalAt Th ((z.res h.has.step.le).pt T')) (on : Th.IsPointOfSheet x) (c : x.centre = z.pt S) (off : Off x) (inj : Function.Injective ι)
    (root : ∀ a : Ω, a ^ p = 1 → a = 1) : ∃ ρ : F'.G →* Mat n Ω, Above T Th x ι ψ ρ := by
  have st := h.has.step
  obtain rfl : T.above st.le = T' := SetLike.coe_injective h.has.set_eq
  obtain ⟨x, on', c', un, rfl, low⟩ := exists_raise P P₂.levels h.le hS h.below on c
  have c₂ : (x.pull ((T.above st.le).toTor T _ st.le)).centre = (z.res st.le).pt _ := by
    rw [Pt.centre_pull, c', Sd.pt_res h.below.has st.le h.has.set_eq]
  obtain ⟨on₂, hk⟩ := P₂.baseChange h.has x on' (c' ▸ h.transverse) _ rfl (c₂ ▸ h.above.seed)
  obtain ⟨ρ, gen, -⟩ := exists_generic P h.above.toIsChainPt gal on₂ c₂.le (off_step st h.has.mem (P.hypU h.has.large')
    (fun a e => inj (by rw [map_one]; exact root _ (by rw [← map_pow, e, map_one])))
    (off_raise (P.hypU hS.large) (P.hypU h.has.large) h.le un off)) inj
  have ch {w} (hw : w ∈ S) (g : F'.G) (i) := (chr_toTor (x := x) (S' := T.above st.le) st.le (h.le hw) g.2 i).trans
    (chr_toTor le_rfl hw (st.le g.2) i).symm
  refine ⟨ρ, st, h.has.mem, h.fresh, gen.spans, fun w g fr => ?_, fun w hw g hg => ?_, fun v hv g hg => ?_⟩
  · obtain ⟨sp, hw, φ, hφ, e⟩ := fr.layer (S' := T.above st.le) (layer_step T st) (unram_step st h.has.mem) g.2 le_rfl
    rw [← low.hecke on' w hw, ← hk w hw sp, ← gen.hecke w hw ⟨φ, hφ.1⟩ hφ, ← mul_inv_cancel_left g ⟨φ, hφ.1⟩, map_mul,
      gen.ker (g⁻¹ * ⟨φ, hφ.1⟩) e, mul_one]
  · rw [gen.loc w (h.le hw) g hg]; simp only [locPoly, ch hw]
  · simpa only [ch (S.isLevel.pPlaces_subset hv), up] using flag_any gen hv g hg

variable {ρ : F'.G →* Mat n Ω}

theorem Above.pKer_le (h : Above T Th x ι ψ ρ) : pKer T ≤ F'.G :=
  ((layer_step T h.step).pKer_eq (unram_step h.step h.mem)).ge.trans EisensteinLadder.pKer_le

theorem Above.bridge (h : Above T Th x ι ψ ρ) {F₂ : Fld E} {T₂ ψ₂} {ρ₂ : F₂.G →* Mat n Ω} (h₂ : Above T₂ Th x ι ψ₂ ρ₂) {w : Place p}
    (dis : ∀ v ∈ T.add w, v ∈ T₂ → v ∈ S) (van : BaseChange₃.Van ψ₂ w) {g : F'.G} (fr : FrobIs S w g) :
    (ρ g).charpolyRev = (Th.hecke x (F.prime w)).map ι := by
  obtain ⟨hw, φ, hφ, e⟩ := fr
  obtain ⟨a, ha, b, hb, e⟩ := exists_mul_of_mem_pKer (fun v m => dis v (T.le_add w m)) e
  obtain ⟨v, -, fr⟩ := exists_frobIs (T ⊔ T₂) (g := g.1 * a) (F.G.mul_mem (h.step.le g.2) (EisensteinLadder.pKer_le ha))
  have m : φ ∈ F₂.G := (h₂.step.ker ⟨φ, hφ.1⟩).2 (van _ hφ.mem_D)
  rw [h.hecke v g ((fr.anti le_sup_left).iff.2 (by simpa using ha)), ← h₂.hecke w ⟨φ, m⟩ ⟨fun m => hw (dis w (T.mem_add_self w) m), φ, hφ, by simp⟩,
    h₂.hecke v ⟨φ, m⟩ ((fr.anti le_sup_right).iff.2 (by simpa [mul_assoc, e] using hb))]

theorem Above.descend [CharZero Ω] (h : Above T Th x ι ψ ρ) (root : ∀ a : Ω, a ^ p = 1 → a = 1)
    (reg : ∀ w ∈ S, ∃ g : F.G, ↑g ∈ w.D ∧ Function.Injective fun i => ι (x.chr (S.emb i (S.loc w g))))
    (hk : ∀ w (g : F'.G), FrobIs S w g → (ρ g).charpolyRev = (Th.hecke x (F.prime w)).map ι) : ∃ σ, IsGeneric Th x ι σ := by
  have st := h.step
  have ker (k : F'.G) (m : ↑k ∈ pKer S) : ρ k = 1 := by
    have : Matrix.traceLinearMap _ Ω Ω ∘ₗ LinearMap.mulRight Ω (ρ k) = Matrix.traceLinearMap _ Ω Ω := LinearMap.ext_on_range h.spans fun g => by
      obtain ⟨w, -, fr⟩ := exists_frobIs S (g := g) (st.le g.2)
      simpa using trace_eq ((hk w (g * k) (fr.iff.2 (by simpa using m))).trans (hk w g fr).symm)
    exact Matrix.ext_iff_trace_mul_left.2 fun a => by simpa using LinearMap.congr_fun this a
  obtain ⟨w, hw, ram⟩ : ∃ w ∉ S, ¬ w.Unram F.G F'.G := by
    by_contra! k
    exact h.fresh (S.mem_homs_zmod.2 ⟨st.map_mul, (T.mem_homs_zmod.1 h.mem).2.1, fun w hw g m => (st.ker g).1 (k w hw ⟨m, g.2⟩)⟩)
  have lift (g : F.G) : ∃ g' : F'.G, g.1⁻¹ * g' ∈ pKer S := by
    obtain ⟨g', m, e⟩ := exists_lift_of_ram st hw ram g.2
    exact ⟨⟨g', m⟩, e⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : F.G →* Mat n Ω, ∀ (g : F.G) (g' : F'.G), g.1⁻¹ * g' ∈ pKer S → σ g = ρ g' := by
    choose l hl using lift
    have e (g : F.G) (g' : F'.G) (m : g.1⁻¹ * g' ∈ pKer S) : ρ (l g) = ρ g' := by
      rw [← mul_inv_cancel_left (l g) g', map_mul, ker ((l g)⁻¹ * g') (by simpa [mul_assoc] using mul_mem (inv_mem (hl g)) m), mul_one]
    refine ⟨⟨⟨fun g => ρ (l g), (e 1 1 (by simp)).trans ρ.map_one⟩, fun a b => (e (a * b) (l a * l b) ?_).trans (ρ.map_mul _ _)⟩, e⟩
    simpa [mul_assoc] using mul_mem (conj_mem_pKer (inv_mem b.2) (hl a)) (hl b)
  have ext (g : F.G) (m : ↑g ∈ F'.G) : σ g = ρ ⟨g, m⟩ := hσ _ _ (by simp)
  let D (w : Place p) := w.D.subgroupOf F.G
  let D' (w) := (F'.G.subgroupOf F.G).subgroupOf (D w)
  have : (F'.G.subgroupOf F.G).Normal := st.ker_toHom ▸ inferInstance
  let δ (w i) : D w →* Ω := (ι.toMonoidHom.comp (Units.coeHom R)).comp
    (.mk' (fun g => x.chr (S.emb i (S.loc w g.1))) fun a b => by rw [← map_mul, ← map_mul, ← S.loc_mul (a := a.1.1) (b := b.1.1) ⟨a.2, a.1.2⟩ ⟨b.2, b.1.2⟩]; rfl)
  have pw (w) (g : D w) : g ^ p ∈ D' w := pow_mem_step st g.1.2
  have cp {w} (hw : w ∈ S) (g : D' w) : (σ g.1.1).charpolyRev = ∏ i, (1 - Polynomial.C (δ w i g) * Polynomial.X) := by
    rw [(congrArg Matrix.charpolyRev (ext g.1.1 g.2)).trans (h.loc w hw ⟨g.1.1.1, g.2⟩ g.1.2)]; simp [locPoly, Polynomial.map_prod, δ]
  have reg' {w} (hw : w ∈ S) : ∃ g : D' w, Function.Injective fun i => δ w i g := by
    obtain ⟨g, m, inj⟩ := reg w hw
    refine ⟨⟨_, pw w ⟨g, m⟩⟩, fun i j e => inj (eq_of_div_eq_one (root (δ w i ⟨g, m⟩ / δ w j ⟨g, m⟩) ?_))⟩
    rw [div_pow, ← map_pow, ← map_pow]; exact (div_eq_one_iff_eq ((Group.isUnit _).map (δ w j)).ne_zero).2 e
  have key {w} (hw : w ∈ S) (π : Equiv.Perm (Fin (n + 1))) (fl : HasFlag (fun g : D' w => σ g.1.1) fun i g => δ w (π i) g) :=
    HasFlag.of_normal (σ.comp (D w).subtype) (fun i => δ w (π i)) (D' w) (pw w) root fl (by
      obtain ⟨g, inj⟩ := reg' hw
      exact ⟨g, g.2, inj.comp π.injective, (rev_iff.1 (cp hw g)).trans (Equiv.prod_comp π _).symm⟩)
  refine ⟨σ, top_unique (h.spans.ge.trans (Submodule.span_mono ?_)), fun g m => (hσ g 1 (by simpa using m)).trans ρ.map_one,
    fun w hw φ hφ => ?_, fun w hw g hg => ?_, fun v hv => (key (S.isLevel.pPlaces_subset hv) (side (up v)) fun g => ?_).1⟩
  · rintro _ ⟨g, rfl⟩; exact ⟨⟨g, st.le g.2⟩, ext _ g.2⟩
  · obtain ⟨g, m⟩ := lift φ
    rw [hσ φ g m, hk w g ⟨hw, φ, hφ, by simpa using inv_mem m⟩]
  · obtain ⟨π, fl⟩ := exists_hasFlag ((σ.comp (D w).subtype).comp (D' w).subtype) (fun i => (δ w i).comp (D' w).subtype)
      (fun g => (trace_eq ((cp hw g).trans (rev_diagonal _).symm)).trans (Matrix.trace_diagonal _)) (reg' hw)
    refine (rev_iff.2 (((key hw π fl).2 ⟨g, hg⟩).trans (Equiv.prod_comp π fun i => Polynomial.X - Polynomial.C (δ w i ⟨g, hg⟩)))).trans ?_
    simp [locPoly, Polynomial.map_prod, δ]
  · refine .trans ?_ (h.flag v hv (fun i => ⟨(g i).1.1, (g i).2⟩) fun i => (g i).1.2)
    congr 2; ext1 i; exact congrArg (· - _) (ext _ (g i).2)

theorem step (P : Th.ComplexesTheorems) (P₂ : Th.BaseChangeTheorems) {η : F.Prime → 𝔾 p → ZMod p} (hS : z.IsAt S) (hη : ∀ v ∈ S.primes, IsLocClass F v.place (η v))
    (gal : ∀ {F' : Fld E} (T : F.Lev) (T' : F'.Lev) (ψ) (h : z.GoodStep S η T T' ψ), GalAt Th ((z.res h.has.step.le).pt T')) :
    GalAt Th (z.pt S) := by
  refine galAt_of P hS.toIsChainPt fun R _ _ _ _ x on c off pr => ?_
  have inj := IsFractionRing.injective R (FractionRing R)
  have root := frac_root (pow_injective Fact.out F.odd pr)
  have := charZero Fact.out pr
  generalize algebraMap R (FractionRing R) = ι at inj ⊢
  have ex (B : F.Lev) : ∃ (F' : Fld E) (T ψ : _) (ρ : F'.G →* _), Above T Th x ι ψ ρ ∧ (∀ v ∈ B, v ∈ T → v ∈ S) ∧ ∀ w ∈ B, w ∉ S → BaseChange₃.Van ψ w := by
    have fr : B.setᶜ ∈ BaseChange₃.fresh F := Filter.mem_generate_of_mem ⟨.univ, B.set, isOpen_univ, fun g m => subset_closure ⟨trivial, m.2⟩,
      B.isLevel.finite, fun _ _ _ _ _ _ _ _ m => m⟩
    obtain ⟨ψ, van, k⟩ := hS.exists_goodStep hη B (.refl S) hS.subset fr
    obtain ⟨F', T, T', -, dis, good⟩ := k 0 (zero_mem _) fun _ _ _ _ => rfl
    rw [add_zero] at good
    obtain ⟨ρ, h⟩ := exists_above P P₂ hS good (gal _ _ _ good) on c off inj root
    exact ⟨F', T, ψ, ρ, h, fun v a b => by_contra fun c => dis v b c a, van⟩
  obtain ⟨F', T, ψ, ρ, h, -⟩ := ex S
  refine h.descend root (fun w hw => ?_) fun w g fr => ?_
  · obtain ⟨g, hg, reg⟩ := hS.subset hw
    exact ⟨g, hg, inj.comp (exists_distinct hS.has c hw hg reg)⟩
  · obtain ⟨F₂, T₂, ψ₂, ρ₂, h₂, dis, van⟩ := ex (T.add w)
    exact h.bridge h₂ dis (van w (T.mem_add_self w) fr.1) fr

end ArtinAllFields.EisensteinLadder.Desc
